/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ParityCheck
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# McEliece and Niederreiter Code-Based Encryption: Algebraic Core

This module formalizes the fixed-ring algebraic core of the McEliece (DSN Progress Report 1978)
and Niederreiter (Problems of Control and Information Theory 1986) code-based public-key
encryption schemes, together with the one-way algebraic reduction from McEliece to Niederreiter
(Li–Deng–Wang, IEEE Trans. Inf. Theory 1994), over an arbitrary commutative ring `F`
(`[CommRing F]`, or `[Field F]` only for singular determinant kernels).

Given a `(k, n)` generator matrix `G` and `(r, n)` parity-check matrix `H` satisfying `G * Hᵀ = 0`,
scramblers `S`, `M` with unit determinant, and a coordinate permutation `P : Equiv.Perm (Fin n)`:

* `mcEliecePubKey S G P := S * G * P.permMatrix F` masks `G`, with `mcElieceEncrypt G' m e :=
  m ᵥ* G' + e` and `mcElieceDecrypt S P decode c := (decode (c ∘ P)).map (· ᵥ* S⁻¹)`.
* `niederreiterPubKey M H P := M * H * P.permMatrix F` masks `H`, with syndrome encryption
  `Cslib.Code.syndrome H' e` and `niederreiterDecrypt M P synDecode s :=
  (synDecode (M⁻¹ *ᵥ s)).map (· ∘ P.symm)`.

Because `P.permMatrix F` preserves Hamming weight and satisfies
`P.permMatrix F * (P.permMatrix F)ᵀ = 1`, orthogonality `G' * H'ᵀ = 0` holds, McEliece decryption
inverts errors of weight `≤ t`, Niederreiter decryption acts as a bounded syndrome decoder for `H'`,
and any syndrome oracle for `H'` reduces McEliece decryption to linear recovery whenever `G'` has a
right inverse (`mcEliece_recover_of_rightInverse`). Conversely, errors beyond radius `t` hitting a
coset of weight `≤ t` cause silent mis-decryption (`mcElieceDecrypt_encrypt` on a colliding
ciphertext), and a singular scrambler `S.det = 0` collapses distinct messages to equal ciphertexts
(`mcEliece_collision_of_det_eq_zero`).

## Scope

This module captures only the exact linear-algebraic encoding, permutation/scrambler invariance,
bounded-distance correctness, one-way McEliece-to-Niederreiter algebraic reduction, and
coset/determinant boundary behaviors. The converse direction (recovering `e = c - m ᵥ* G'` from a
McEliece decryption oracle on Niederreiter preimages `H' *ᵥ c = s`), Goppa-code
indistinguishability, NP-completeness / syndrome-decoding hardness, probabilistic uniform error
sampling, IND-CPA/IND-CCA security reductions, and strict-PPT bitstring encodings are out of scope.
It reuses `Cslib.Code.syndrome` and `Cslib.Code.parityCheckCode` from
`CslibFrontier/Foundations/Data/Code/` together with Mathlib's `hammingNorm`
(`Mathlib.InformationTheory.Hamming`).

## Main definitions

* `Cslib.Crypto.Protocols.McEliece.IsBoundedDecoder`: bounded-distance generator decoder up to
  Hamming weight `t`.
* `Cslib.Crypto.Protocols.McEliece.IsSyndromeDecoder`: bounded-weight syndrome decoder for `H`.
* `Cslib.Crypto.Protocols.McEliece.mcEliecePubKey`,
  `Cslib.Crypto.Protocols.McEliece.mcElieceEncrypt`,
  `Cslib.Crypto.Protocols.McEliece.mcElieceDecrypt`: McEliece key masking, encryption, and
  decryption.
* `Cslib.Crypto.Protocols.McEliece.niederreiterPubKey`,
  `Cslib.Crypto.Protocols.McEliece.niederreiterDecrypt`: Niederreiter key masking and
  decryption.

## Main results

* `Cslib.Crypto.Protocols.McEliece.mcEliecePubKey_mul_niederreiterPubKey_transpose`,
  `Cslib.Crypto.Protocols.McEliece.vecMul_mem_parityCheckCode`: orthogonality `G' * H'ᵀ = 0`
  (including masked public keys) and membership in `Cslib.Code.parityCheckCode H'`.
* `Cslib.Crypto.Protocols.McEliece.mcElieceDecrypt_encrypt`: algebraic completeness of McEliece
  decryption for errors of weight `≤ t`.
* `Cslib.Crypto.Protocols.McEliece.niederreiterDecrypt_isSyndromeDecoder`: algebraic completeness
  of Niederreiter decryption as a bounded syndrome decoder for `H'`.
* `Cslib.Crypto.Protocols.McEliece.syndrome_mcElieceEncrypt`,
  `Cslib.Crypto.Protocols.McEliece.mcEliecePubKey_mul_rightInverse`,
  `Cslib.Crypto.Protocols.McEliece.mcEliece_recover_of_rightInverse`,
  `Cslib.Crypto.Protocols.McEliece.vecMul_mcEliecePubKey_injective`: one-way algebraic reduction
  from McEliece to Niederreiter decryption and uniqueness under injective `G`.
* `Cslib.Crypto.Protocols.McEliece.mcEliece_collision_of_det_eq_zero`: singular-scrambler plaintext
  collision boundary.

## References

* R. J. McEliece, *A public-key cryptosystem based on algebraic coding theory*, DSN Progress Report
  (1978)
* H. Niederreiter, *Knapsack-type cryptosystems and algebraic coding theory*, Problems of
  Control and Information Theory (1986)
* Y. X. Li, R. H. Deng, and X. M. Wang, *On the equivalence of McEliece's and Niederreiter's
  public-key cryptosystems*, IEEE Transactions on Information Theory (1994)
-/

public section

namespace Cslib.Crypto.Protocols.McEliece

open Matrix

section Definitions

variable {k r n : ℕ} {F : Type*} [CommRing F]

/-- Bounded-distance decoder for a generator matrix `G` up to Hamming weight `t`. -/
@[expose] def IsBoundedDecoder [DecidableEq F] (G : Matrix (Fin k) (Fin n) F) (t : ℕ)
    (decode : (Fin n → F) → Option (Fin k → F)) : Prop :=
  ∀ m e, hammingNorm e ≤ t → decode (m ᵥ* G + e) = some m

/-- Bounded-weight syndrome decoder for a parity-check matrix `H` up to Hamming weight `t`. -/
@[expose] def IsSyndromeDecoder [DecidableEq F] (H : Matrix (Fin r) (Fin n) F) (t : ℕ)
    (synDecode : (Fin r → F) → Option (Fin n → F)) : Prop :=
  ∀ e, hammingNorm e ≤ t → synDecode (Cslib.Code.syndrome H e) = some e

/-- McEliece masked public generator matrix `S * G * P.permMatrix F`. -/
@[expose] def mcEliecePubKey (S : Matrix (Fin k) (Fin k) F) (G : Matrix (Fin k) (Fin n) F)
    (P : Equiv.Perm (Fin n)) : Matrix (Fin k) (Fin n) F :=
  S * G * P.permMatrix F

/-- McEliece encryption `m ᵥ* G' + e`. -/
@[expose] def mcElieceEncrypt (G' : Matrix (Fin k) (Fin n) F) (m : Fin k → F) (e : Fin n → F) :
    Fin n → F :=
  m ᵥ* G' + e

/-- McEliece decryption: unpermute by `P`, run `decode`, and unscramble by `S⁻¹`. -/
@[expose] noncomputable def mcElieceDecrypt (S : Matrix (Fin k) (Fin k) F) (P : Equiv.Perm (Fin n))
    (decode : (Fin n → F) → Option (Fin k → F)) (c : Fin n → F) : Option (Fin k → F) :=
  (decode (c ∘ P)).map (· ᵥ* S⁻¹)

/-- Niederreiter masked public parity-check matrix `M * H * P.permMatrix F`. -/
@[expose] def niederreiterPubKey (M : Matrix (Fin r) (Fin r) F) (H : Matrix (Fin r) (Fin n) F)
    (P : Equiv.Perm (Fin n)) : Matrix (Fin r) (Fin n) F :=
  M * H * P.permMatrix F

/-- Niederreiter decryption: invert `M` on the syndrome, syndrome-decode, and unpermute by
`P.symm`. -/
@[expose] noncomputable def niederreiterDecrypt (M : Matrix (Fin r) (Fin r) F)
    (P : Equiv.Perm (Fin n)) (synDecode : (Fin r → F) → Option (Fin n → F))
    (s : Fin r → F) : Option (Fin n → F) :=
  (synDecode (M⁻¹ *ᵥ s)).map (· ∘ P.symm)

end Definitions

section Helpers

/-- Permuting coordinates produces an orthogonal matrix:
`P.permMatrix F * (P.permMatrix F)ᵀ = 1`. -/
theorem permMatrix_mul_transpose {n : ℕ} (F : Type*) [CommRing F]
    (P : Equiv.Perm (Fin n)) : P.permMatrix F * (P.permMatrix F)ᵀ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

end Helpers

section AlgebraicCore

/-- Composing with a permutation on a finite index type preserves Hamming weight. -/
theorem hammingNorm_comp_perm {ι F : Type*} [Fintype ι] [Zero F] [DecidableEq F]
    (e : ι → F) (P : Equiv.Perm ι) : hammingNorm (e ∘ P) = hammingNorm e := by
  simp only [hammingNorm, Finset.card_filter, Function.comp_apply]
  exact Equiv.sum_comp P fun i => if e i ≠ 0 then 1 else 0

variable {k r n : ℕ} {F : Type*} [CommRing F]

/-- Masking preserves orthogonality: `G * Hᵀ = 0` implies `G' * H'ᵀ = 0`. -/
theorem mcEliecePubKey_mul_niederreiterPubKey_transpose
    (S : Matrix (Fin k) (Fin k) F) (M : Matrix (Fin r) (Fin r) F)
    (G : Matrix (Fin k) (Fin n) F) (H : Matrix (Fin r) (Fin n) F) (P : Equiv.Perm (Fin n))
    (hGH : G * Hᵀ = 0) :
    mcEliecePubKey S G P * (niederreiterPubKey M H P)ᵀ = 0 := by
  calc mcEliecePubKey S G P * (niederreiterPubKey M H P)ᵀ
      = S * G * (P.permMatrix F * (P.permMatrix F)ᵀ) * Hᵀ * Mᵀ := by
          simp only [mcEliecePubKey, niederreiterPubKey, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = S * (G * Hᵀ) * Mᵀ := by
          rw [permMatrix_mul_transpose F P, Matrix.mul_one, Matrix.mul_assoc S G Hᵀ]
    _ = 0 := by rw [hGH, Matrix.mul_zero, Matrix.zero_mul]

/-- Every codeword of `G'` lies in `Cslib.Code.parityCheckCode H'` when `G' * H'ᵀ = 0`. -/
theorem vecMul_mem_parityCheckCode
    {G' : Matrix (Fin k) (Fin n) F} {H' : Matrix (Fin r) (Fin n) F}
    (hGH : G' * H'ᵀ = 0) (m : Fin k → F) :
    m ᵥ* G' ∈ Cslib.Code.parityCheckCode H' := by
  rw [Cslib.Code.mem_parityCheckCode, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hGH,
    Matrix.vecMul_zero]

/-- **McEliece completeness:** bounded-distance decoding recovers `m` whenever `IsUnit S.det` and
`hammingNorm e ≤ t`. -/
theorem mcElieceDecrypt_encrypt [DecidableEq F] {S : Matrix (Fin k) (Fin k) F}
    {G : Matrix (Fin k) (Fin n) F} {P : Equiv.Perm (Fin n)} {t : ℕ}
    {decode : (Fin n → F) → Option (Fin k → F)} {m : Fin k → F} {e : Fin n → F}
    (hS : IsUnit S.det) (hdec : IsBoundedDecoder G t decode) (he : hammingNorm e ≤ t) :
    mcElieceDecrypt S P decode (mcElieceEncrypt (mcEliecePubKey S G P) m e) = some m := by
  have hc : (mcElieceEncrypt (mcEliecePubKey S G P) m e) ∘ P = (m ᵥ* S) ᵥ* G + (e ∘ P) := by
    ext i
    simp only [Function.comp_apply, Pi.add_apply, mcElieceEncrypt, mcEliecePubKey,
      ← Matrix.vecMul_vecMul, Matrix.vecMul_permMatrix, Equiv.symm_apply_apply]
  have hwt : hammingNorm (e ∘ P) ≤ t := by
    rwa [hammingNorm_comp_perm]
  rw [mcElieceDecrypt, hc, hdec (m ᵥ* S) (e ∘ P) hwt, Option.map_some, Matrix.vecMul_vecMul,
    Matrix.mul_nonsing_inv S hS, Matrix.vecMul_one]

/-- **Niederreiter completeness:** `niederreiterDecrypt M P synDecode` is a bounded-weight syndrome
decoder for the masked matrix `niederreiterPubKey M H P` whenever `IsUnit M.det`. -/
theorem niederreiterDecrypt_isSyndromeDecoder [DecidableEq F] {M : Matrix (Fin r) (Fin r) F}
    {H : Matrix (Fin r) (Fin n) F} {P : Equiv.Perm (Fin n)} {t : ℕ}
    {synDecode : (Fin r → F) → Option (Fin n → F)}
    (hM : IsUnit M.det) (hdec : IsSyndromeDecoder H t synDecode) :
    IsSyndromeDecoder (niederreiterPubKey M H P) t (niederreiterDecrypt M P synDecode) := by
  intro e he
  have hs : M⁻¹ *ᵥ Cslib.Code.syndrome (niederreiterPubKey M H P) e =
      Cslib.Code.syndrome H (e ∘ P) := by
    rw [Cslib.Code.syndrome_eq, Cslib.Code.syndrome_eq, niederreiterPubKey, Matrix.mul_assoc,
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc M⁻¹ M _, Matrix.nonsing_inv_mul M hM,
      Matrix.one_mul, ← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec]
  have hwt : hammingNorm (e ∘ P) ≤ t := by
    rwa [hammingNorm_comp_perm]
  rw [niederreiterDecrypt, hs, hdec (e ∘ P) hwt, Option.map_some]
  congr 1
  ext i
  simp

/-- Applying an orthogonal parity-check matrix `H'` (`G' * H'ᵀ = 0`) to a McEliece ciphertext
annihilates the codeword and yields the syndrome of the error `e`. -/
theorem syndrome_mcElieceEncrypt
    {G' : Matrix (Fin k) (Fin n) F} {H' : Matrix (Fin r) (Fin n) F}
    (hGH : G' * H'ᵀ = 0) (m : Fin k → F) (e : Fin n → F) :
    Cslib.Code.syndrome H' (mcElieceEncrypt G' m e) = Cslib.Code.syndrome H' e := by
  have hmem := vecMul_mem_parityCheckCode hGH m
  rw [Cslib.Code.mem_parityCheckCode] at hmem
  rw [Cslib.Code.syndrome_eq, Cslib.Code.syndrome_eq, mcElieceEncrypt, Matrix.mulVec_add, hmem,
    zero_add]

/-- A right inverse `R₀` of `G` (`G * R₀ = 1`) and unit-determinant scrambler `S` yield a right
inverse `(P.permMatrix F)ᵀ * R₀ * S⁻¹` of `mcEliecePubKey S G P`. -/
theorem mcEliecePubKey_mul_rightInverse
    (S : Matrix (Fin k) (Fin k) F) (G : Matrix (Fin k) (Fin n) F) (P : Equiv.Perm (Fin n))
    (R₀ : Matrix (Fin n) (Fin k) F) (hR : G * R₀ = 1) (hS : IsUnit S.det) :
    mcEliecePubKey S G P * ((P.permMatrix F)ᵀ * R₀ * S⁻¹) = 1 := by
  calc mcEliecePubKey S G P * ((P.permMatrix F)ᵀ * R₀ * S⁻¹)
      = S * G * (P.permMatrix F * (P.permMatrix F)ᵀ) * R₀ * S⁻¹ := by
          simp only [mcEliecePubKey, Matrix.mul_assoc]
    _ = S * (G * R₀) * S⁻¹ := by
          rw [permMatrix_mul_transpose F P, Matrix.mul_one, Matrix.mul_assoc S G R₀]
    _ = 1 := by
          rw [hR, Matrix.mul_one, Matrix.mul_nonsing_inv S hS]

/-- **McEliece-to-Niederreiter reduction:** any bounded-weight syndrome oracle for `H'` (with
`G' * H'ᵀ = 0`) together with any right inverse `R'` of `G'` recovers `m` from every McEliece
ciphertext `mcElieceEncrypt G' m e` of error weight `≤ t`. -/
theorem mcEliece_recover_of_rightInverse [DecidableEq F]
    {G' : Matrix (Fin k) (Fin n) F} {R' : Matrix (Fin n) (Fin k) F}
    {H' : Matrix (Fin r) (Fin n) F} {t : ℕ}
    {oracle : (Fin r → F) → Option (Fin n → F)} {m : Fin k → F} {e : Fin n → F}
    (hR : G' * R' = 1) (hGH : G' * H'ᵀ = 0)
    (hora : IsSyndromeDecoder H' t oracle) (he : hammingNorm e ≤ t) :
    (oracle (Cslib.Code.syndrome H' (mcElieceEncrypt G' m e))).map
        (fun e' => (mcElieceEncrypt G' m e - e') ᵥ* R') =
      some m := by
  rw [syndrome_mcElieceEncrypt hGH m e, hora e he, Option.map_some]
  simp only [mcElieceEncrypt, add_sub_cancel_right, Matrix.vecMul_vecMul, hR, Matrix.vecMul_one]

/-- When `G` is injective on row multiplication and `IsUnit S.det`, the masked generator
`mcEliecePubKey S G P` is injective on plaintexts. -/
theorem vecMul_mcEliecePubKey_injective
    {S : Matrix (Fin k) (Fin k) F} {G : Matrix (Fin k) (Fin n) F} {P : Equiv.Perm (Fin n)}
    (hG : Function.Injective (fun v : Fin k → F => v ᵥ* G)) (hS : IsUnit S.det) :
    Function.Injective (fun v : Fin k → F => v ᵥ* mcEliecePubKey S G P) := by
  intro m₁ m₂ heq
  have h1 : (m₁ ᵥ* S) ᵥ* G = (m₂ ᵥ* S) ᵥ* G := by
    have hp : ((m₁ ᵥ* S) ᵥ* G) ᵥ* P.permMatrix F = ((m₂ ᵥ* S) ᵥ* G) ᵥ* P.permMatrix F := by
      simpa only [mcEliecePubKey, Matrix.vecMul_vecMul] using heq
    have hcomp := congrArg (· ∘ P) hp
    simpa only [Function.comp_def, Matrix.vecMul_permMatrix, Equiv.symm_apply_apply] using hcomp
  have hS_eq : m₁ ᵥ* S = m₂ ᵥ* S := hG h1
  have hinv := congrArg (· ᵥ* S⁻¹) hS_eq
  simpa only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv S hS, Matrix.vecMul_one] using hinv

/-- **Singular-scrambler collision boundary:** over a field `F`, a scrambler `S` with `S.det = 0`
collides distinct plaintexts `m₁ ≠ m₂` to identical McEliece ciphertexts for any `G`, `P`, `e`. -/
theorem mcEliece_collision_of_det_eq_zero {F : Type*} [Field F] {k n : ℕ}
    {S : Matrix (Fin k) (Fin k) F} (G : Matrix (Fin k) (Fin n) F) (P : Equiv.Perm (Fin n))
    (e : Fin n → F) (hdet : S.det = 0) :
    ∃ m₁ m₂ : Fin k → F, m₁ ≠ m₂ ∧
      mcElieceEncrypt (mcEliecePubKey S G P) m₁ e =
        mcElieceEncrypt (mcEliecePubKey S G P) m₂ e := by
  have hker : ∃ m : Fin k → F, m ≠ 0 ∧ Sᵀ *ᵥ m = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mpr
    rw [Matrix.det_transpose]
    exact hdet
  obtain ⟨m, hm0, hmS⟩ := hker
  refine ⟨m, 0, hm0, ?_⟩
  have hvec : m ᵥ* S = 0 := by
    rw [← Matrix.mulVec_transpose]
    exact hmS
  simp only [mcElieceEncrypt, mcEliecePubKey, ← Matrix.vecMul_vecMul, hvec, Matrix.zero_vecMul]

end AlgebraicCore

end Cslib.Crypto.Protocols.McEliece
