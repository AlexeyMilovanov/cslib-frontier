/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.ModuleEncryption
public import CslibFrontier.Computability.PolyTime.Int.DotProduct
public import CslibFrontier.Computability.PolyTime.Int.Negacyclic
import CslibFrontier.Crypto.Computational.SIS.Native
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.ZMod.DotProduct
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.RealizePPT

/-!
# Native realization of existing Module-LWE key generation and decryption

One total word implementation realizes `moduleLWEKeyGen` in the existing
`ModuleLWE.encodeSample` codec, and one total word implementation realizes
`moduleLWEDecrypt` over existing ciphertext matrices and secret integer lists.
Both dimensions are unary runtime inputs; the modulus and coefficients are binary.
Runtime charges all input words, including discarded data. Canonical interpretation
requires a positive modulus.

## Main results

* `exists_computableInPolyTime_moduleLWEKeyGen`: a single native implementation for all
  dimensions, positive moduli, structured matrices and signed integer secret/error lifts.
* `exists_computableInPolyTime_moduleLWEDecrypt`: a single native implementation for all
  dimensions, positive moduli, signed integer secrets and structured ciphertexts.

This is original implementation algebra. It supplies neither native matrix sampling nor a
malformed-input rejection policy, encryption implementation or security theorem.
-/

public section

open scoped Matrix

namespace Cslib.Crypto

open Turing.MultiTapeTM Mathlib.Tactic.Matrix

/-- Unary module dimensions `(rank, deg)` for Module-LWE key generation and decryption. -/
private structure LweDims where
  /-- Module rank `k` (unary). -/
  rank : ℕ
  /-- Polynomial degree `n` (unary). -/
  deg : ℕ

/-- Encoding of `LweDims` matching `encProd encUnary encUnary`. -/
private enc_structure encLweDims : LweDims where
  rank : encUnary, deg : encUnary

/-- Module dimensions and binary modulus `((rank, deg), modulus)`. -/
private structure LweModParams where
  /-- Unary module dimensions `(k, n)`. -/
  dims : LweDims
  /-- Binary modulus `q`. -/
  modulus : ℕ

/-- Encoding of `LweModParams` matching `encProd (encProd encUnary encUnary) encNat`. -/
private enc_structure encLweModParams : LweModParams where
  dims : encLweDims, modulus : encNat

/-- Encoded raw word payloads `(matrixWord, secretWord, errorWord)` for key generation. -/
private structure KeyGenPayloads where
  /-- Encoded public matrix `A`. -/
  matrixWord : List Bool
  /-- Encoded integer secret vector `s`. -/
  secretWord : List Bool
  /-- Encoded integer error vector `e`. -/
  errorWord : List Bool

/-- Encoding of `KeyGenPayloads` matching `encProd encBits (encProd encBits encBits)`. -/
private enc_structure encKeyGenPayloads : KeyGenPayloads where
  matrixWord : encBits, secretWord : encBits, errorWord : encBits

/-- Internal input `(params, payloads)` for Module-LWE key generation. -/
private structure KeyGenInput where
  /-- Module dimensions and binary modulus. -/
  params : LweModParams
  /-- Raw encoded matrix, secret, and error words. -/
  payloads : KeyGenPayloads

/-- Encoding of `KeyGenInput` matching `encProd encLweModParams encKeyGenPayloads`. -/
private enc_structure keyGenInputEncoding : KeyGenInput where
  params : encLweModParams, payloads : encKeyGenPayloads

/-- Unary length and binary modulus `(len, modulus)` shared by inner coefficient helpers. -/
private structure LenMod where
  /-- Unary dimension or degree. -/
  len : ℕ
  /-- Binary modulus `q`. -/
  modulus : ℕ

/-- Encoding of `LenMod` matching `encProd encUnary encNat`. -/
private enc_structure encLenMod : LenMod where
  len : encUnary, modulus : encNat

/-- Internal input for `keyGenCoefficients`. -/
private structure KeyGenCoeffIn where
  /-- Total dimension `d = k * n` and binary modulus `q`. -/
  shape : LenMod
  /-- Decoded matrix rows. -/
  rows : List (List ℕ)
  /-- Decoded integer secret vector. -/
  secret : List ℤ
  /-- Decoded integer error vector. -/
  err : List ℤ

/-- Encoding of `KeyGenCoeffIn` matching `encProd (encProd encUnary encNat)` paired with
`encProd (encList (encList encNat)) (encProd (encList encIntBin) (encList encIntBin))`. -/
private enc_structure encKeyGenCoeffIn : KeyGenCoeffIn where
  shape : encLenMod,
  rows : (encList (encList encNat)),
  secret : (encList encIntBin),
  err : (encList encIntBin)

private def keyGenCoefficients (d q : ℕ) (rows : List (List ℕ)) (s e : List ℤ) : List ℕ :=
  (List.range d).map fun i =>
    ((ListMatrix.dotProduct d ((rows.getD i []).map (fun x : ℕ => (x : ℤ))) s +
      e.getD i 0) % (q : ℤ)).toNat

private theorem keyGenCoefficients_polyTime :
    ComputableInPolyTime
      (fun a : KeyGenCoeffIn =>
        keyGenCoefficients a.shape.len a.shape.modulus a.rows a.secret a.err)
      encKeyGenCoeffIn (encList encNat) := by
  have _ := ComputableInPolyTime.intBin_natCast
  realize_ppt [keyGenCoefficients]

private def keyGenWords (a : KeyGenInput) : List Bool :=
  encProd encBits (encList encNat) (a.payloads.matrixWord,
    keyGenCoefficients (a.params.dims.rank * a.params.dims.deg) a.params.modulus
      ((Decoder.list (Decoder.list Decoder.nat)).decode a.payloads.matrixWord)
      ((Decoder.list Decoder.intBin).decode a.payloads.secretWord)
      ((Decoder.list Decoder.intBin).decode a.payloads.errorWord))

private theorem keyGenWords_polyTime :
    ComputableInPolyTime keyGenWords keyGenInputEncoding encBits := by
  have _ := (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime
  have _ := (Decoder.list Decoder.intBin).computableInPolyTime
  have _ : ComputableInPolyTime
      (fun a : KeyGenInput =>
        keyGenCoefficients (a.params.dims.rank * a.params.dims.deg) a.params.modulus
          ((Decoder.list (Decoder.list Decoder.nat)).decode a.payloads.matrixWord)
          ((Decoder.list Decoder.intBin).decode a.payloads.secretWord)
          ((Decoder.list Decoder.intBin).decode a.payloads.errorWord))
      keyGenInputEncoding (encList encNat) :=
    keyGenCoefficients_polyTime.comp
      (by realize_ppt : ComputableInPolyTime
        (fun a : KeyGenInput =>
          KeyGenCoeffIn.mk ⟨a.params.dims.rank * a.params.dims.deg, a.params.modulus⟩
            ((Decoder.list (Decoder.list Decoder.nat)).decode a.payloads.matrixWord)
            ((Decoder.list Decoder.intBin).decode a.payloads.secretWord)
            ((Decoder.list Decoder.intBin).decode a.payloads.errorWord))
        keyGenInputEncoding encKeyGenCoeffIn)
  realize_ppt [keyGenWords]

private theorem keyGenCoefficients_ofFn {d q : ℕ} (hq : 0 < q)
    (A : _root_.Matrix (Fin d) (Fin d) (ZMod q)) (s e : Fin d → ℤ) :
    keyGenCoefficients d q (List.ofFn fun i => List.ofFn fun j => (A i j).val)
      (List.ofFn s) (List.ofFn e) =
    List.ofFn (fun i => ((A *ᵥ (Int.cast ∘ s)) i + (e i : ZMod q)).val) := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [keyGenCoefficients, List.map_range_eq_ofFn]
  congr 1 with i : 1
  simp only [List.getD_ofFn, List.map_ofFn, Function.comp_def]
  have h := ListMatrix.intCast_dotProduct_matrix_ofFn A s i
  simp only [List.getD_ofFn, ZMod.cast_eq_val, Function.comp_def] at h
  rw [← h, ← Int.cast_add]
  have hv := congrArg Int.toNat (ZMod.val_intCast (n := q)
    (ListMatrix.dotProduct d (List.ofFn fun j => ((A i j).val : ℤ)) (List.ofFn s) + e i))
  simpa only [Int.toNat_natCast] using hv.symm

private theorem keyGenWords_encode {k n q : ℕ} (hq : 0 < q)
    (A : _root_.Matrix (Fin k) (Fin k) (Fin n → ZMod q))
    (s e : Fin k → Fin n → ℤ) :
    keyGenWords ⟨⟨⟨k, n⟩, q⟩, ⟨ModuleSIS.encodeMatrix A,
      ModuleSIS.encodeVec s, ModuleSIS.encodeVec e⟩⟩ =
      ModuleLWE.encodeSample
        (moduleLWEKeyGen A (fun j i => (s j i : ZMod q)) (fun j i => (e j i : ZMod q))) := by
  simp only [keyGenWords, ModuleSIS.encodeMatrix, ModuleSIS.encodeVec,
    SIS.encodeMatrix, SIS.encodeVec, Decoder.decode_enc]
  rw [keyGenCoefficients_ofFn hq]
  simp only [ModuleLWE.encodeSample, moduleLWEKeyGen_eq_sample,
    ModuleLWE.flattenPolyVec_sample, ← intCast_comp_flattenPolyVec]
  rfl

/-- A single total native function realizes existing deterministic Module-LWE key generation
in its existing expanded-matrix/public-sample codec. Dimensions are unary; the modulus and
all coefficient words are binary. The certificate charges the full raw input. No sampling
or canonicality test is included; semantic equality holds for canonical inputs and `q > 0`. -/
theorem exists_computableInPolyTime_moduleLWEKeyGen :
    ∃ run : (((ℕ × ℕ) × ℕ) × List Bool × List Bool × List Bool) → List Bool,
      ComputableInPolyTime run
        (encProd (encProd (encProd encUnary encUnary) encNat)
          (encProd encBits (encProd encBits encBits))) encBits ∧
      ∀ (k n q : ℕ) (_hq : 0 < q)
        (A : _root_.Matrix (Fin k) (Fin k) (Fin n → ZMod q))
        (s e : Fin k → Fin n → ℤ),
        run (((k, n), q), (ModuleSIS.encodeMatrix A,
          (ModuleSIS.encodeVec s, ModuleSIS.encodeVec e))) =
          ModuleLWE.encodeSample
            (moduleLWEKeyGen A (fun j i => (s j i : ZMod q))
              (fun j i => (e j i : ZMod q))) :=
  ⟨fun (((k, n), q), m, s, e) => keyGenWords ⟨⟨⟨k, n⟩, q⟩, ⟨m, s, e⟩⟩,
    keyGenWords_polyTime.comp (ComputableInPolyTime.of_eq fun _ => rfl),
    fun _ _ _ hq A s e => keyGenWords_encode hq A s e⟩

/-- Encoded raw word payloads `(secretWord, ctWord)` for decryption. -/
private structure DecryptPayloads where
  /-- Encoded integer secret vector `s`. -/
  secretWord : List Bool
  /-- Encoded extended ciphertext matrix. -/
  ctWord : List Bool

/-- Encoding of `DecryptPayloads` matching `encProd encBits encBits`. -/
private enc_structure encDecryptPayloads : DecryptPayloads where
  secretWord : encBits, ctWord : encBits

/-- Internal input `(params, payloads)` for Module-LWE decryption. -/
private structure DecryptInput where
  /-- Module dimensions and binary modulus. -/
  params : LweModParams
  /-- Raw encoded secret and ciphertext words. -/
  payloads : DecryptPayloads

/-- Encoding of `DecryptInput` matching `encProd encLweModParams encDecryptPayloads`. -/
private enc_structure decryptInputEncoding : DecryptInput where
  params : encLweModParams, payloads : encDecryptPayloads

/-- Internal decoded input `(params, ctRows, secretInts)` for `decryptProducts` and `decryptBits`.
-/
private structure DecryptBitsIn where
  /-- Module dimensions and binary modulus. -/
  params : LweModParams
  /-- Decoded ciphertext matrix rows. -/
  ctRows : List (List ℕ)
  /-- Decoded integer secret vector. -/
  secretInts : List ℤ

/-- Encoding of `DecryptBitsIn` matching `encProd encLweModParams` paired with
`encProd (encList (encList encNat)) (encList encIntBin)`. -/
private enc_structure encDecryptBitsIn : DecryptBitsIn where
  params : encLweModParams,
  ctRows : (encList (encList encNat)),
  secretInts : (encList encIntBin)

private def decryptSecretCoeffs (n q : ℕ) (s_ints : List ℤ) (j : ℕ) : List ℕ :=
  (List.range n).map fun l => ((s_ints.getD (j * n + l) 0) % (q : ℤ)).toNat

private theorem decryptSecretCoeffs_polyTime :
    ComputableInPolyTime
      (fun p : (LenMod × List ℤ) × ℕ =>
        decryptSecretCoeffs p.1.1.len p.1.1.modulus p.1.2 p.2)
      (encProd (encProd encLenMod (encList encIntBin)) encUnary)
      (encList encNat) := by
  realize_ppt [decryptSecretCoeffs]

private def decryptProducts (k n q : ℕ) (ct_rows : List (List ℕ)) (s_ints : List ℤ) :
    List (List ℕ) :=
  (List.range k).map fun j =>
    negacyclicMulResidues n q (ct_rows.getD (j + 1) []) (decryptSecretCoeffs n q s_ints j)

private theorem decryptProducts_polyTime :
    ComputableInPolyTime
      (fun a : DecryptBitsIn =>
        decryptProducts a.params.dims.rank a.params.dims.deg a.params.modulus
          a.ctRows a.secretInts)
      encDecryptBitsIn (encList (encList encNat)) := by
  have _ : ComputableInPolyTime
      (fun a : DecryptBitsIn × ℕ =>
        decryptSecretCoeffs a.1.params.dims.deg a.1.params.modulus a.1.secretInts a.2)
      (encProd encDecryptBitsIn encUnary) (encList encNat) :=
    decryptSecretCoeffs_polyTime.comp
      (by realize_ppt : ComputableInPolyTime
        (fun a : DecryptBitsIn × ℕ =>
          ((⟨a.1.params.dims.deg, a.1.params.modulus⟩, a.1.secretInts), a.2))
        (encProd encDecryptBitsIn encUnary)
        (encProd (encProd encLenMod (encList encIntBin)) encUnary))
  realize_ppt [decryptProducts]

private def columnSum (prods : List (List ℕ)) (i : ℕ) : ℕ :=
  (prods.map fun row => row.getD i 0).sum

private theorem columnSum_polyTime :
    ComputableInPolyTime (fun p : List (List ℕ) × ℕ => columnSum p.1 p.2)
      (encProd (encList (encList encNat)) encUnary) encNat := by
  realize_ppt [columnSum]

private def decryptedBit (q v_i sum_i : ℕ) : Bool :=
  let diff := (((v_i : ℤ) - (sum_i : ℤ)) % (q : ℤ)).toNat
  decide (q / 4 < if diff ≤ q / 2 then diff else q - diff)

private theorem decryptedBit_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => decryptedBit p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encNat) encNat) encBool := by
  have _ := ComputableInPolyTime.intBin_natCast
  realize_ppt [decryptedBit]

/-- Header `(shape, vRow)` of the precomputed decryption environment. -/
private structure DecryptEnvHdr where
  /-- Polynomial degree `n` and binary modulus `q`. -/
  shape : LenMod
  /-- Row `0` of the extended ciphertext (`v`). -/
  vRow : List ℕ

/-- Encoding of `DecryptEnvHdr` matching `encProd encLenMod (encList encNat)`. -/
private enc_structure encDecryptEnvHdr : DecryptEnvHdr where
  shape : encLenMod, vRow : (encList encNat)

/-- Precomputed decryption environment `(hdr, prods)`. -/
private structure DecryptEnv where
  /-- Degree, modulus, and `v` row. -/
  hdr : DecryptEnvHdr
  /-- Negacyclic product rows `u_j * s_j mod q`. -/
  prods : List (List ℕ)

/-- Encoding of `DecryptEnv` matching `encProd encDecryptEnvHdr (encList (encList encNat))`. -/
private enc_structure decryptEnvEncoding : DecryptEnv where
  hdr : encDecryptEnvHdr, prods : (encList (encList encNat))

private def makeDecryptEnv (a : DecryptBitsIn) : DecryptEnv :=
  ⟨⟨⟨a.params.dims.deg, a.params.modulus⟩, a.ctRows.getD 0 []⟩,
    decryptProducts a.params.dims.rank a.params.dims.deg a.params.modulus a.ctRows a.secretInts⟩

private theorem makeDecryptEnv_polyTime :
    ComputableInPolyTime makeDecryptEnv encDecryptBitsIn decryptEnvEncoding := by
  have _ := decryptProducts_polyTime
  realize_ppt [makeDecryptEnv]

private def decryptBitsFromEnv (e : DecryptEnv) : List Bool :=
  (List.range e.hdr.shape.len).map fun i =>
    decryptedBit e.hdr.shape.modulus (e.hdr.vRow.getD i 0) (columnSum e.prods i)

private theorem decryptBitsFromEnv_polyTime :
    ComputableInPolyTime decryptBitsFromEnv decryptEnvEncoding encBits := by
  have _ := decryptedBit_polyTime
  have _ := columnSum_polyTime
  realize_ppt [decryptBitsFromEnv]

private def decryptBits (k n q : ℕ) (ct_rows : List (List ℕ)) (s_ints : List ℤ) : List Bool :=
  decryptBitsFromEnv (makeDecryptEnv ⟨⟨⟨k, n⟩, q⟩, ct_rows, s_ints⟩)

private theorem decryptBits_def (k n q : ℕ) (ct_rows : List (List ℕ)) (s_ints : List ℤ) :
    decryptBits k n q ct_rows s_ints =
      (List.range n).map fun i =>
        decryptedBit q ((ct_rows.getD 0 []).getD i 0)
          (columnSum (decryptProducts k n q ct_rows s_ints) i) :=
  rfl

private theorem decryptBits_polyTime :
    ComputableInPolyTime
      (fun a : DecryptBitsIn =>
        decryptBits a.params.dims.rank a.params.dims.deg a.params.modulus
          a.ctRows a.secretInts)
      encDecryptBitsIn encBits := by
  have h := decryptBitsFromEnv_polyTime.comp makeDecryptEnv_polyTime
  simpa only [Function.comp_def, decryptBits] using h

private def decryptWords (a : DecryptInput) : List Bool :=
  decryptBits a.params.dims.rank a.params.dims.deg a.params.modulus
    ((Decoder.list (Decoder.list Decoder.nat)).decode a.payloads.ctWord)
    ((Decoder.list Decoder.intBin).decode a.payloads.secretWord)

private theorem decryptWords_polyTime :
    ComputableInPolyTime decryptWords decryptInputEncoding encBits := by
  have _ := (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime
  have _ := (Decoder.list Decoder.intBin).computableInPolyTime
  exact decryptBits_polyTime.comp
    (by realize_ppt : ComputableInPolyTime
      (fun a : DecryptInput =>
        DecryptBitsIn.mk a.params
          ((Decoder.list (Decoder.list Decoder.nat)).decode a.payloads.ctWord)
          ((Decoder.list Decoder.intBin).decode a.payloads.secretWord))
      decryptInputEncoding encDecryptBitsIn)

private theorem valMinAbs_natAbs {q : ℕ} (hq : 0 < q) (x : ZMod q) :
    x.valMinAbs.natAbs = if x.val ≤ q / 2 then x.val else q - x.val := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [ZMod.valMinAbs_def_pos]
  split_ifs with h
  · exact Int.natAbs_natCast x.val
  · have heq : ((x.val : ℤ) - q) = - ((q - x.val : ℕ) : ℤ) := by
      have hlt := ZMod.val_lt x
      omega
    rw [heq, Int.natAbs_neg, Int.natAbs_natCast]

private theorem zmod_val_intCast {q : ℕ} (hq : 0 < q) (z : ℤ) :
    (z : ZMod q).val = (z % (q : ℤ)).toNat := by
  let : NeZero q := ⟨hq.ne'⟩
  have hv := congrArg Int.toNat (ZMod.val_intCast (n := q) z)
  simpa only [Int.toNat_natCast] using hv

private theorem decryptSecretCoeffs_ofFn {k n q : ℕ} (hq : 0 < q)
    (s : Fin k → Fin n → ℤ) (j : Fin k) :
    decryptSecretCoeffs n q (List.ofFn (flattenPolyVec s)) j.val =
      List.ofFn fun l : Fin n => (s j l : ZMod q).val := by
  unfold decryptSecretCoeffs
  rw [List.map_range_eq_ofFn]
  congr 1 with l : 1
  have hidx : (finProdFinEquiv (j, l)).val = j.val * n + l.val := by
    simp [finProdFinEquiv, mul_comm, add_comm]
  rw [← hidx, List.getD_ofFn, flattenPolyVec_apply, zmod_val_intCast hq]

private theorem decryptProducts_ofFn {k n q : ℕ} (hq : 0 < q)
    (s : Fin k → Fin n → ℤ) (ct : ModuleLWECiphertext k n q) :
    decryptProducts k n q
      (List.ofFn fun i : Fin (k + 1) => List.ofFn fun j : Fin n => (extendCiphertext ct i j).val)
      (List.ofFn (flattenPolyVec s)) =
      List.ofFn fun j : Fin k => List.ofFn fun l : Fin n =>
        (negacyclicMul (ct.1 j) (fun l => (s j l : ZMod q)) l).val := by
  unfold decryptProducts
  rw [List.map_range_eq_ofFn]
  congr 1 with j : 1
  have hu : (List.ofFn fun i : Fin (k + 1) => List.ofFn fun j : Fin n =>
      (extendCiphertext ct i j).val).getD (j.val + 1) [] =
      List.ofFn fun l : Fin n => (ct.1 j l).val := by
    rw [← Fin.val_succ, List.getD_ofFn]
    rfl
  rw [hu, decryptSecretCoeffs_ofFn hq s j]
  exact negacyclicMulResidues_ofFn hq (ct.1 j) (fun l => (s j l : ZMod q))

private theorem columnSum_decryptProducts_ofFn {k n q : ℕ} (hq : 0 < q)
    (s : Fin k → Fin n → ℤ) (ct : ModuleLWECiphertext k n q) (i : Fin n) :
    ((columnSum (decryptProducts k n q
      (List.ofFn fun i : Fin (k + 1) => List.ofFn fun j : Fin n => (extendCiphertext ct i j).val)
      (List.ofFn (flattenPolyVec s))) i.val : ZMod q)) =
      (innerPoly ct.1 (fun j l => (s j l : ZMod q))) i := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [decryptProducts_ofFn hq s ct]
  unfold columnSum innerPoly
  simp only [List.map_ofFn, Function.comp_def, List.getD_ofFn, List.sum_ofFn, Nat.cast_sum,
    ZMod.natCast_zmod_val, Finset.sum_apply]

private theorem decryptBits_ofFn {k n q : ℕ} (hq : 0 < q)
    (s : Fin k → Fin n → ℤ) (ct : ModuleLWECiphertext k n q) :
    decryptBits k n q
      (List.ofFn fun i : Fin (k + 1) => List.ofFn fun j : Fin n => (extendCiphertext ct i j).val)
      (List.ofFn (flattenPolyVec s)) =
      List.ofFn (moduleLWEDecrypt (fun j i => (s j i : ZMod q)) ct) := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [decryptBits_def, List.map_range_eq_ofFn]
  congr 1 with i : 1
  have hv : (List.ofFn fun i : Fin (k + 1) => List.ofFn fun j : Fin n =>
      (extendCiphertext ct i j).val).getD 0 [] =
      List.ofFn fun l : Fin n => (ct.2 l).val := by
    change (List.ofFn _).getD (0 : Fin (k + 1)).val [] = _
    rw [List.getD_ofFn]
    rfl
  simp only [hv, List.getD_ofFn]
  unfold decryptedBit
  set sum_i := columnSum (decryptProducts k n q
    (List.ofFn fun i : Fin (k + 1) => List.ofFn fun j : Fin n => (extendCiphertext ct i j).val)
    (List.ofFn (flattenPolyVec s))) i.val
  set w := ct.2 - innerPoly ct.1 (fun j l => (s j l : ZMod q))
  have hdiff_cast : ((((ct.2 i).val : ℤ) - (sum_i : ℤ) : ZMod q)) = w i := by
    push_cast
    rw [ZMod.natCast_zmod_val, columnSum_decryptProducts_ofFn hq s ct i]
    rfl
  have hdiff_nat : ((((ct.2 i).val : ℤ) - (sum_i : ℤ)) % (q : ℤ)).toNat = (w i).val := by
    rw [← zmod_val_intCast hq, Int.cast_sub, hdiff_cast]
  dsimp only
  rw [hdiff_nat, ← valMinAbs_natAbs hq (w i)]
  rfl

private theorem decryptWords_encode {k n q : ℕ} (hq : 0 < q)
    (s : Fin k → Fin n → ℤ) (ct : ModuleLWECiphertext k n q) :
    decryptWords ⟨⟨⟨k, n⟩, q⟩, ⟨ModuleSIS.encodeVec s,
      SIS.encodeMatrix (extendCiphertext ct)⟩⟩ =
      List.ofFn (moduleLWEDecrypt (fun j i => (s j i : ZMod q)) ct) := by
  simp only [decryptWords, ModuleSIS.encodeVec, SIS.encodeMatrix,
    SIS.encodeVec, Decoder.decode_enc]
  exact decryptBits_ofFn hq s ct

/-- A single total native function realizes existing deterministic Module-LWE decryption
over unary rank/degree, binary modulus and complete existing secret/ciphertext words,
agreeing with `moduleLWEDecrypt` on canonical inputs. -/
theorem exists_computableInPolyTime_moduleLWEDecrypt :
    ∃ run : (((ℕ × ℕ) × ℕ) × List Bool × List Bool) → List Bool,
      ComputableInPolyTime run
        (encProd (encProd (encProd encUnary encUnary) encNat)
          (encProd encBits encBits)) encBits ∧
      ∀ (k n q : ℕ) (_hq : 0 < q)
        (s : Fin k → Fin n → ℤ)
        (ct : ModuleLWECiphertext k n q),
        run (((k, n), q), (ModuleSIS.encodeVec s,
          SIS.encodeMatrix (extendCiphertext ct))) =
          List.ofFn (moduleLWEDecrypt (fun j i => (s j i : ZMod q)) ct) :=
  ⟨fun (((k, n), q), s, ct) => decryptWords ⟨⟨⟨k, n⟩, q⟩, ⟨s, ct⟩⟩,
    decryptWords_polyTime.comp (ComputableInPolyTime.of_eq fun _ => rfl),
    fun _ _ _ hq s ct => decryptWords_encode hq s ct⟩

/-! ### Total execution on off-canonical, zero-modulus and malformed inputs -/

/-- At modulus zero, the total runtime function remains defined, producing `false` for every
output bit without asserting quotient-ring semantics. -/
example : decryptWords ⟨⟨⟨1, 2⟩, 0⟩, ⟨[], []⟩⟩ = [false, false] := by
  simp only [decryptWords, Decoder.list, frames_nil, List.map_nil]
  decide

/-- Empty ciphertext and secret words are total: missing rows and coefficients pad with default
values, yielding a total boolean list of length `n`. -/
example : decryptWords ⟨⟨⟨2, 3⟩, 29⟩, ⟨[], []⟩⟩ = [false, false, false] := by
  simp only [decryptWords, Decoder.list, frames_nil, List.map_nil]
  decide

/-- Excess rows and secret entries are ignored while charging complete input length: a secret
list with 4 entries when only `k * n = 2` are needed, and a ciphertext matrix with 3 rows when
only `k + 1 = 2` are needed. -/
example :
    decryptWords ⟨⟨⟨1, 2⟩, 29⟩,
      ⟨encList encIntBin [1, -1, 5, 10],
        encList (encList encNat) [[7, 8], [3, 4], [99, 100]]⟩⟩ =
      [false, false] := by
  simp only [decryptWords, Decoder.decode_enc]
  decide

/-- Incomplete framing and malformed words do not crash: raw bitstreams with irregular frame
delimiters decode via total fallbacks and produce valid output lists of length `n`. -/
example : (frames [true]).map decodeIntBin = [0] := by
  simp [frames, undelimit, dropDelimited, decodeIntBin, Decoder.nat, ofBits]

example :
    decryptWords ⟨⟨⟨1, 2⟩, 29⟩, ⟨[true], [true]⟩⟩ = [false, false] := by
  have hf : frames [true] = [[]] := by
    rw [frames_of_ne_nil (by decide)]
    simp [undelimit, dropDelimited]
  have hs : (Decoder.list Decoder.intBin).decode [true] = [0] := by
    simp [Decoder.list, Decoder.intBin, hf, decodeIntBin, Decoder.nat, ofBits]
  have hct : (Decoder.list (Decoder.list Decoder.nat)).decode [true] = [[]] := by
    simp [Decoder.list, hf]
  simp only [decryptWords, hs, hct]
  decide

end Cslib.Crypto
