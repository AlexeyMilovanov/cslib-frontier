/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.McEliece.FiniteOW
public import CslibFrontier.Crypto.Protocols.McEliece.Samplers
public import CslibFrontier.Crypto.Computational.Encryption.OneWay
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-level McEliece and Niederreiter OW-CPA equivalence

This module implements the uniform strict-PPT word-level Li–Deng–Wang (1994) OW-CPA equivalence
over `List Bool` ciphertexts and keys using the dual-code linear algebra and `FiniteCode` package
in `CslibFrontier.Crypto.Protocols.McEliece.FiniteOW`.

## Main definitions

* `Cslib.Crypto.Protocols.McEliece.WordCodeParams`: asymptotic polynomial-time decodable family
  of orthogonal GF(2) generator/parity-check code parameters.
* `Cslib.Crypto.Protocols.McEliece.mcElieceWordPKE`,
  `Cslib.Crypto.Protocols.McEliece.niederreiterWordPKE`: strict-PPT word-level McEliece and
  Niederreiter PKEs using the certified samplers from `Samplers.lean` and
  `Cslib.Probability.sampleSubsetProgram`.
* `Cslib.Crypto.Protocols.McEliece.WordMcElieceOWCPA`,
  `Cslib.Crypto.Protocols.McEliece.WordNiederreiterOWCPA`: asymptotic uniform strict-PPT OW-CPA
  security predicates (`mcElieceWordOWAdvantage`, `niederreiterWordOWAdvantage`).
* `Cslib.Crypto.Protocols.McEliece.mcElieceToNiederreiterWord`,
  `Cslib.Crypto.Protocols.McEliece.niederreiterToMcElieceWord`: certified strict-PPT word-level
  OW-CPA reductions in both directions.

## Main results

* `Cslib.Crypto.Protocols.McEliece.mcElieceWordPKE_correct`,
  `Cslib.Crypto.Protocols.McEliece.niederreiterWordPKE_correct`: word-level decryption
  completeness theorems.
* `Cslib.Crypto.Protocols.McEliece.isPPTOn_mcElieceWordKeyGen`,
  `Cslib.Crypto.Protocols.McEliece.isPPTOn_mcElieceWordEncrypt`,
  `Cslib.Crypto.Protocols.McEliece.computableInPolyTime_mcElieceWordDecrypt`,
  `Cslib.Crypto.Protocols.McEliece.isPPTOn_niederreiterWordKeyGen`,
  `Cslib.Crypto.Protocols.McEliece.isPPTOn_niederreiterWordEncrypt`,
  `Cslib.Crypto.Protocols.McEliece.computableInPolyTime_niederreiterWordDecrypt`,
  `Cslib.Crypto.Protocols.McEliece.isPPTOn_mcElieceToNiederreiterWord`,
  `Cslib.Crypto.Protocols.McEliece.isPPTOn_niederreiterToMcElieceWord`: uniform strict-PPT and
  polynomial-time certificates.
* `Cslib.Crypto.Protocols.McEliece.owAdvantage_niederreiter_le_mcElieceWord`,
  `Cslib.Crypto.Protocols.McEliece.owAdvantage_mcEliece_le_niederreiterWord`: concrete TV-distance
  advantage bounds via `CloseTo`.
* `Cslib.Crypto.Protocols.McEliece.wordNiederreiterOWCPA_of_wordMcElieceOWCPA`,
  `Cslib.Crypto.Protocols.McEliece.wordMcElieceOWCPA_of_wordNiederreiterOWCPA`,
  `Cslib.Crypto.Protocols.McEliece.wordMcElieceOWCPA_iff_wordNiederreiterOWCPA`: asymptotic
  word-level OW-CPA equivalence (`WordMcElieceOWCPA params ↔ WordNiederreiterOWCPA params`).

## Security scope

Only OW-CPA (one-wayness under chosen-plaintext attack) for a given code family `params` is
claimed or proved; IND-CPA, CCA2 (e.g., Fujisaki–Okamoto), and pseudorandomness/key
indistinguishability of structured Goppa matrices are outside scope. Three model boundaries apply
relative to textbook presentations:

1. **Fixed code per security parameter:** `mcElieceWordKeyGen` and `niederreiterWordKeyGen` mask
   a single deterministic code `(params.code κ)` per security parameter `κ` (sampling only
   `(S, P)` or `(M, P)`), rather than sampling a fresh secret code per key.
2. **Uniform strict PPT adversaries:** `WordMcElieceOWCPA` and `WordNiederreiterOWCPA` quantify
   over uniform strict-PPT adversaries (`IsPPTOn`) rather than algorithms whose runtime bound may
   fail with negligible probability.
3. **Approximate uniform samplers:** `sampleGLBits`, `samplePermList`, and `sampleSubsetProgram`
   are within `2⁻ᵏ` total variation distance of exact uniform rather than exact uniform.

## References

* `[LiDengWang1994]` Y.-X. Li, R. H. Deng, and X.-M. Wang, *On the Equivalence of McEliece's and
  Niederreiter's Public-Key Cryptosystems*, IEEE Transactions on Information Theory 40(1),
  pp. 271–273, 1994, doi:10.1109/18.272496 (bibliographic metadata verified; internal section and
  theorem locators unverified pending primary-text inspection).
* `[BonehShoup2023]` D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, v0.6,
  Section 12.6, Attack Game 12.6 and Definition 12.5, p. 495.
-/

public section

namespace Cslib.Crypto.Protocols.McEliece

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Cslib.BitString Cslib.BitString.LinearHash
open scoped ENNReal NNReal

/-! ### 1. Word-level code parameters and polytime projections -/

section Params

/-- Asymptotic family of polynomial-time decodable GF(2) code parameters `(k, r, n, t)` for
word-level McEliece and Niederreiter schemes, specifying a single deterministic code `code κ`
per security parameter `κ` (key generation masks `code κ` with fresh `(S, P)` or `(M, P)`). -/
structure WordCodeParams where
  /-- Code message dimension `k(κ)`. -/
  dim : ℕ → ℕ
  /-- Code co-dimension `r(κ) = n(κ) - k(κ)`. -/
  codim : ℕ → ℕ
  /-- Block length `n(κ)`. -/
  blockLen : ℕ → ℕ
  /-- Error Hamming weight `t(κ)`. -/
  weight : ℕ → ℕ
  /-- Exact algebraic `[n(κ), k(κ), ≥ 2t(κ)+1]` code package at security parameter `κ`. -/
  code : ∀ κ, FiniteCode (dim κ) (codim κ) (blockLen κ)
  weight_le : ∀ κ, weight κ ≤ (code κ).t
  weight_le_blockLen : ∀ κ, weight κ ≤ blockLen κ
  /-- Encoded generator matrix `matToBits (code κ).G`. -/
  genMatWord : ℕ → List Bool
  /-- Encoded parity-check matrix `matToBits (code κ).H`. -/
  parityMatWord : ℕ → List Bool
  /-- Polynomial-time bounded-distance word decoder matching `(code κ).decode`. -/
  decodeWord : ℕ → List Bool → Option (List Bool)
  /-- Polynomial-time bounded-weight syndrome decoder matching `(code κ).synDecode`. -/
  synDecodeWord : ℕ → List Bool → Option (List Bool)
  dim_poly : ComputableInPolyTime dim encUnary encUnary
  blockLen_poly : ComputableInPolyTime blockLen encUnary encUnary
  weight_poly : ComputableInPolyTime weight encUnary encUnary
  genMatWord_poly : ComputableInPolyTime genMatWord encUnary encBits
  parityMatWord_poly : ComputableInPolyTime parityMatWord encUnary encBits
  decodeWord_poly : ComputableInPolyTime (fun p : ℕ × List Bool => decodeWord p.1 p.2)
    (encProd encUnary encBits) (encSilentOption encBits)
  synDecodeWord_poly : ComputableInPolyTime (fun p : ℕ × List Bool => synDecodeWord p.1 p.2)
    (encProd encUnary encBits) (encSilentOption encBits)
  genMatWord_eq : ∀ κ, genMatWord κ = matToBits (code κ).G
  parityMatWord_eq : ∀ κ, parityMatWord κ = matToBits (code κ).H
  decodeWord_eq : ∀ (κ : ℕ) (y : Fin (blockLen κ) → ZMod 2),
    (decodeWord κ (Cslib.BitString.zmodToBits y)).map (Cslib.BitString.bitsToZMod (dim κ)) =
      (code κ).decode y
  synDecodeWord_eq : ∀ (κ : ℕ) (s : Fin (codim κ) → ZMod 2),
    (synDecodeWord κ (Cslib.BitString.zmodToBits s)).map
        (Cslib.BitString.bitsToZMod (blockLen κ)) = (code κ).synDecode s

/-- Derived polynomial-time computability of `params.codim = params.blockLen - params.dim`. -/
theorem WordCodeParams.codim_poly (params : WordCodeParams) :
    ComputableInPolyTime params.codim encUnary encUnary := by
  have hcod : params.codim = fun κ => params.blockLen κ - params.dim κ := funext fun κ => by
    have := (params.code κ).dim_add; omega
  rw [hcod]
  exact params.blockLen_poly.unary_sub' params.dim_poly

section PolyProps

variable {α : Type} {input : α ↪ List Bool} (params : WordCodeParams)

@[fun_prop]
private theorem computableInPolyTime_wordDim {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => params.dim (f a)) input encUnary :=
  params.dim_poly.comp hf

@[fun_prop]
private theorem computableInPolyTime_wordCodim {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => params.codim (f a)) input encUnary :=
  params.codim_poly.comp hf

@[fun_prop]
private theorem computableInPolyTime_wordBlockLen {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => params.blockLen (f a)) input encUnary :=
  params.blockLen_poly.comp hf

@[fun_prop]
private theorem computableInPolyTime_wordWeight {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => params.weight (f a)) input encUnary :=
  params.weight_poly.comp hf

@[fun_prop]
private theorem computableInPolyTime_wordGenMat {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => params.genMatWord (f a)) input encBits :=
  params.genMatWord_poly.comp hf

@[fun_prop]
private theorem computableInPolyTime_wordParityMat {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => params.parityMatWord (f a)) input encBits :=
  params.parityMatWord_poly.comp hf

@[fun_prop]
private theorem computableInPolyTime_wordDecode {f : α → ℕ} {w : α → List Bool}
    (hf : ComputableInPolyTime f input encUnary) (hw : ComputableInPolyTime w input encBits) :
    ComputableInPolyTime (fun a => params.decodeWord (f a) (w a)) input (encSilentOption encBits) :=
  params.decodeWord_poly.comp (hf.prod hw)

@[fun_prop]
private theorem computableInPolyTime_wordSynDecode {f : α → ℕ} {w : α → List Bool}
    (hf : ComputableInPolyTime f input encUnary) (hw : ComputableInPolyTime w input encBits) :
    ComputableInPolyTime (fun a => params.synDecodeWord (f a) (w a)) input
      (encSilentOption encBits) :=
  params.synDecodeWord_poly.comp (hf.prod hw)

@[fun_prop]
private theorem computableInPolyTime_wordReplicateFalse {len : α → ℕ}
    (hlen : ComputableInPolyTime len input encUnary) :
    ComputableInPolyTime (fun a => List.replicate (len a) false) input encBits :=
  (ComputableInPolyTime.bitsReplicate false).comp hlen

end PolyProps

end Params

/-! ### 2. Bitstring / GF(2) helper lemmas -/

section Helpers

private theorem bitsToZMod_wordHash {r c : ℕ} {Mbits vbits : List Bool}
    (hv : vbits.length = c) :
    Cslib.BitString.bitsToZMod r (wordHash r Mbits vbits) =
      Matrix.mulVec (matFromBits r c Mbits) (Cslib.BitString.bitsToZMod c vbits) := by
  rw [wordHash_eq hv, Cslib.BitString.bitsToZMod_zmodToBits]

private theorem bitsToZMod_vecMatBits {r c : ℕ} {Gbits mbits : List Bool}
    (hm : mbits.length = r) :
    Cslib.BitString.bitsToZMod c (vecMatBits r c Gbits mbits) =
      Matrix.vecMul (Cslib.BitString.bitsToZMod r mbits) (matFromBits r c Gbits) := by
  rw [vecMatBits_eq hm, Cslib.BitString.bitsToZMod_zmodToBits]

private theorem bitsToZMod_injective {n : ℕ} {u v : List Bool}
    (hu : u.length = n) (hv : v.length = n)
    (h : Cslib.BitString.bitsToZMod n u = Cslib.BitString.bitsToZMod n v) : u = v := by
  rw [← Cslib.BitString.zmodToBits_bitsToZMod hu, ← Cslib.BitString.zmodToBits_bitsToZMod hv, h]

private theorem zmodToBits_injective {n : ℕ} :
    Function.Injective (@Cslib.BitString.zmodToBits n) := by
  intro u v huv
  have h := congrArg (Cslib.BitString.bitsToZMod n) huv
  simpa only [Cslib.BitString.bitsToZMod_zmodToBits] using h

private theorem zmod2_add_eq_sub {n : ℕ} (x y : Fin n → ZMod 2) : x + y = x - y := by
  ext i
  have h : ∀ a b : ZMod 2, a + b = a - b := by decide
  exact h (x i) (y i)

private theorem matFromBits_rightInverseBits_eq_inv {m : ℕ} {Mbits : List Bool}
    (hunit : IsUnit (matFromBits m m Mbits).det) :
    matFromBits m m (rightInverseBits m m Mbits) = (matFromBits m m Mbits)⁻¹ := by
  have hM_mul : matFromBits m m Mbits * (matFromBits m m Mbits)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hunit
  have hrank : (matFromBits m m Mbits).rank = m := by
    refine le_antisymm ((matFromBits m m Mbits).rank_le_card_height.trans (by simp)) ?_
    have hle := Matrix.rank_mul_le_left (matFromBits m m Mbits) (matFromBits m m Mbits)⁻¹
    simpa [hM_mul, Matrix.rank_one] using hle
  have hR := rightInverseBits_spec hrank
  calc matFromBits m m (rightInverseBits m m Mbits)
      = 1 * matFromBits m m (rightInverseBits m m Mbits) := (Matrix.one_mul _).symm
    _ = ((matFromBits m m Mbits)⁻¹ * matFromBits m m Mbits) *
          matFromBits m m (rightInverseBits m m Mbits) := by
        rw [Matrix.nonsing_inv_mul _ hunit]
    _ = (matFromBits m m Mbits)⁻¹ := by rw [Matrix.mul_assoc, hR, Matrix.mul_one]

private theorem length_mulBinary_one (r m c : ℕ) (A B : List Bool) :
    (Cslib.Matrix.mulBinary r m c 1 A B).length = r * c := by
  simp [Cslib.Matrix.mulBinary]

private theorem matFromBits_mulBinary (r m c : ℕ) (A B : List Bool) :
    matFromBits r c (Cslib.Matrix.mulBinary r m c 1 A B) =
      matFromBits r m A * matFromBits m c B :=
  Cslib.Matrix.ofBinary_mulBinary r m c 1 A B

private theorem mulBinary_reindex_eq {r m n : ℕ} (h : m = r) (Mbits Hbits : List Bool) :
    matFromBits r n (Cslib.Matrix.mulBinary r m n 1 Mbits Hbits) =
      matFromBits r r Mbits *
        Matrix.reindex (finCongr h) (Equiv.refl (Fin n)) (matFromBits m n Hbits) := by
  subst h
  simp [matFromBits_mulBinary]

private theorem permMatBits_permOfEquiv {n : ℕ} (P : Equiv.Perm (Fin n)) :
    permMatBits n (permOfEquiv P) = matToBits (P.permMatrix (ZMod 2)) := by
  rw [← matFromBits_permMatBits P, matToBits_matFromBits (length_permMatBits n (permOfEquiv P))]

private theorem listRow_zero_append {m : ℕ} {a b : List Bool} (ha : a.length = m) :
    listRow m 0 (a ++ b) = a := by
  refine List.ext_getElem (by rw [length_listRow, ha]) fun i hi₁ hi₂ => ?_
  have h : (listRow m 0 (a ++ b)).getD i false = a.getD i false := by
    rw [getD_listRow (width := m) (row := 0) (word := a ++ b) (by omega), zero_mul, zero_add]
    simp [List.getD, List.getElem?_append_left hi₂]
  dsimp only [List.getD] at h
  rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
    Option.getD_some, Option.getD_some] at h
  exact h

private theorem sliceBits_append {m p : ℕ} {a b : List Bool} (ha : a.length = m)
    (hb : b.length = p) :
    (List.range p).map (fun i => (a ++ b).getD (m + i) false) = b := by
  apply List.ext_getElem
  · simp [hb]
  · intro i _ hi2
    simp only [List.getElem_map, List.getElem_range, List.getD]
    rw [List.getElem?_append_right (by omega), ha, Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem hi2, Option.getD_some]

private theorem bitsToZMod_wordHash_perm {n : ℕ} {c : List Bool} (hc : c.length = n)
    (P : Equiv.Perm (Fin n)) :
    Cslib.BitString.bitsToZMod n (wordHash n (permMatBits n (permOfEquiv P)) c) =
      Cslib.BitString.bitsToZMod n c ∘ P := by
  rw [bitsToZMod_wordHash hc, matFromBits_permMatBits, Matrix.permMatrix_mulVec]

private theorem eval_sampleList_eq_uniform_zmodToBits (k : ℕ) :
    ProbComp.eval (Cslib.BitString.sampleList k) =
      (PMF.uniformOfFintype (Fin k → ZMod 2)).map Cslib.BitString.zmodToBits := by
  rw [Cslib.BitString.eval_sampleList, Cslib.BitString.uniformList]
  let e : (Fin k → ZMod 2) ≃ Cslib.BitString k := Equiv.piCongrRight fun _ => bitEquiv
  have hunif : PMF.uniformOfFintype (Cslib.BitString k) =
      (PMF.uniformOfFintype (Fin k → ZMod 2)).map e := by
    ext b
    rw [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_eq_single (e.symm b)]
    · simp [PMF.uniformOfFintype_apply, Fintype.card_congr e]
    · intro x hx
      rw [ite_eq_right]
      intro h
      exact absurd (e.eq_symm_apply.mpr h.symm) hx
  rw [hunif, PMF.map_comp]
  rfl

private theorem eval_sampleList_bind {α : Type*} (k : ℕ) (f : List Bool → PMF α) :
    (ProbComp.eval (Cslib.BitString.sampleList k)).bind f =
      (PMF.uniformOfFintype (Fin k → ZMod 2)).bind (fun x => f (Cslib.BitString.zmodToBits x)) := by
  rw [eval_sampleList_eq_uniform_zmodToBits, PMF.bind_map]
  rfl

private theorem computableInPolyTime_bitsSlice {α : Type} {input : α ↪ List Bool}
    {off len : α → ℕ} {w : α → List Bool}
    (hoff : ComputableInPolyTime off input encUnary)
    (hlen : ComputableInPolyTime len input encUnary)
    (hw : ComputableInPolyTime w input encBits) :
    ComputableInPolyTime
      (fun a => (List.range (len a)).map fun i => (w a).getD (off a + i) false) input encBits := by
  realize_ppt

private theorem uniformOfFintype_vec_zero {k : ℕ} :
    (PMF.uniformOfFintype (Fin k → ZMod 2)).toOuterMeasure {0} = (2⁻¹ : ℝ≥0∞) ^ k := by
  rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]

end Helpers

/-! ### 3. Word-level McEliece and Niederreiter PKEs -/

section WordSchemes

/-- Word-level McEliece key generation: mask the deterministic code `(params.code κ).G` with
fresh `S ← GL_k(𝔽₂)` (`4κ` trials) and permutation `P ← Sₙ` (`κ` batches), outputting masked
public generator `S * G * P_mat` and packed inverse secret `(S⁻¹, P_mat)`. -/
@[expose] noncomputable def mcElieceWordKeyGen (params : WordCodeParams) (κ : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let k := params.dim κ
  let n := params.blockLen κ
  let Sbits ← sampleGLBits k (4 * κ)
  let Plist ← samplePermList n κ
  let PmatBits := permMatBits n Plist
  let pk := Cslib.Matrix.mulBinary k k n 1 Sbits
    (Cslib.Matrix.mulBinary k n n 1 (params.genMatWord κ) PmatBits)
  let sk := rightInverseBits k k Sbits ++ PmatBits
  return (pk, sk)

/-- Word-level McEliece encryption: sample fixed-weight error `e` of Hamming weight `t` via
`sampleSubsetProgram n t (n + κ)` and return `m ᵥ* G' + e`. -/
@[expose] noncomputable def mcElieceWordEncrypt (params : WordCodeParams) (κ : ℕ)
    (pk m : List Bool) : ProbComp (List Bool) := do
  let k := params.dim κ
  let n := params.blockLen κ
  let t := params.weight κ
  let e ← sampleSubsetProgram n t (n + κ)
  return vecXorBits (vecMatBits k n pk m) e

/-- Word-level McEliece decryption: unpack `(S⁻¹, P_mat)` from `sk`, unpermute `c ∘ P = P_mat *ᵥ c`,
decode `G`, normalize to length `k`, and multiply by `S⁻¹`. -/
@[expose] def mcElieceWordDecrypt (params : WordCodeParams) (κ : ℕ) (sk c : List Bool) :
    Option (List Bool) :=
  let k := params.dim κ
  let n := params.blockLen κ
  let SinvBits := listRow (k * k) 0 sk
  let PmatBits := (List.range (n * n)).map fun i => sk.getD (k * k + i) false
  (params.decodeWord κ (wordHash n PmatBits c)).map fun u =>
    vecMatBits k k SinvBits (listRow k 0 u)

/-- Word-level McEliece PKE scheme at security parameter `κ`. -/
@[expose] noncomputable def mcElieceWordPKE (params : WordCodeParams) (κ : ℕ) :
    PKE (List Bool) (List Bool) (List Bool) (List Bool) where
  keyGen := mcElieceWordKeyGen params κ
  encrypt := mcElieceWordEncrypt params κ
  decrypt := mcElieceWordDecrypt params κ

/-- Word-level Niederreiter key generation: mask the deterministic code `(params.code κ).H` with
fresh `M ← GL_r(𝔽₂)` (`4κ` trials) and permutation `P ← Sₙ` (`κ` batches), outputting masked
parity-check matrix `M * H * P_mat` and packed secret `(M⁻¹, P_mat)`. -/
@[expose] noncomputable def niederreiterWordKeyGen (params : WordCodeParams) (κ : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let r := params.codim κ
  let n := params.blockLen κ
  let Mbits ← sampleGLBits r (4 * κ)
  let Plist ← samplePermList n κ
  let PmatBits := permMatBits n Plist
  let pk := Cslib.Matrix.mulBinary r r n 1 Mbits
    (Cslib.Matrix.mulBinary r n n 1 (params.parityMatWord κ) PmatBits)
  let sk := rightInverseBits r r Mbits ++ PmatBits
  return (pk, sk)

/-- Word-level Niederreiter encryption: syndrome `H' *ᵥ e`. -/
@[expose] def niederreiterWordEncrypt (params : WordCodeParams) (κ : ℕ) (pk e : List Bool) :
    ProbComp (List Bool) :=
  pure (wordHash (params.codim κ) pk e)

/-- Word-level Niederreiter decryption: unpack `(M⁻¹, P_mat)` from `sk`, syndrome-decode `M⁻¹ *ᵥ s`,
normalize to length `n`, and unpermute via `e = u ᵥ* P_mat = u ∘ P.symm`. -/
@[expose] def niederreiterWordDecrypt (params : WordCodeParams) (κ : ℕ) (sk s : List Bool) :
    Option (List Bool) :=
  let r := params.codim κ
  let n := params.blockLen κ
  let MinvBits := listRow (r * r) 0 sk
  let PmatBits := (List.range (n * n)).map fun i => sk.getD (r * r + i) false
  (params.synDecodeWord κ (wordHash r MinvBits s)).map fun u =>
    vecMatBits n n PmatBits (listRow n 0 u)

/-- Word-level Niederreiter PKE scheme at security parameter `κ`. -/
@[expose] noncomputable def niederreiterWordPKE (params : WordCodeParams) (κ : ℕ) :
    PKE (List Bool) (List Bool) (List Bool) (List Bool) where
  keyGen := niederreiterWordKeyGen params κ
  encrypt := niederreiterWordEncrypt params κ
  decrypt := niederreiterWordDecrypt params κ

private theorem mem_support_wordKeyGen {d n : ℕ} (κ : ℕ)
    (mat : Matrix (Fin d) (Fin n) (ZMod 2)) (matWord : List Bool)
    (hmat : matWord = matToBits mat) {keys : List Bool × List Bool}
    (hkey : keys ∈ (ProbComp.eval (do
      let Sbits ← sampleGLBits d (4 * κ)
      let Plist ← samplePermList n κ
      let Pmat := permMatBits n Plist
      let pk := Cslib.Matrix.mulBinary d d n 1 Sbits
        (Cslib.Matrix.mulBinary d n n 1 matWord Pmat)
      let sk := rightInverseBits d d Sbits ++ Pmat
      return (pk, sk))).support) :
    ∃ (A : GL (Fin d) (ZMod 2)) (P : Equiv.Perm (Fin n)),
      keys.1 = matToBits (A.val * mat * P.permMatrix (ZMod 2)) ∧
      keys.2 = rightInverseBits d d (matToBits A.val) ++ permMatBits n (permOfEquiv P) := by
  supp_cases hkey with ⟨Sbits, hS, Plist, hP, hkey⟩
  rcases mem_support_sampleGLBits hS with ⟨hSlen, _, hunit⟩
  rcases mem_support_samplePermList hP with ⟨P, rfl⟩
  have hS_unit : IsUnit (matFromBits d d Sbits) := (Matrix.isUnit_iff_isUnit_det _).mpr hunit
  let S : GL (Fin d) (ZMod 2) := hS_unit.unit
  have hS_eq : Sbits = matToBits S.val := (matToBits_matFromBits hSlen).symm
  refine ⟨S, P, ?_, ?_⟩
  · rw [Prod.ext_iff] at hkey
    rw [hkey.1, hS_eq, hmat, permMatBits_permOfEquiv,
      ← matToBits_matFromBits (length_mulBinary_one ..)]
    simp only [matFromBits_mulBinary, matFromBits_matToBits, Matrix.mul_assoc]
  · rw [Prod.ext_iff] at hkey
    rw [hkey.2, hS_eq]

private theorem mem_support_mcElieceWordKeyGen {params : WordCodeParams} {κ : ℕ}
    {keys : List Bool × List Bool}
    (hkey : keys ∈ (ProbComp.eval (mcElieceWordKeyGen params κ)).support) :
    ∃ (S : GL (Fin (params.dim κ)) (ZMod 2)) (P : Equiv.Perm (Fin (params.blockLen κ))),
      keys.1 = matToBits (mcEliecePubKey S.val (params.code κ).G P) ∧
      keys.2 = rightInverseBits (params.dim κ) (params.dim κ) (matToBits S.val) ++
        permMatBits (params.blockLen κ) (permOfEquiv P) := by
  simpa only [mcEliecePubKey] using mem_support_wordKeyGen κ (params.code κ).G
    (params.genMatWord κ) (params.genMatWord_eq κ) hkey

private theorem mem_support_niederreiterWordKeyGen {params : WordCodeParams} {κ : ℕ}
    {keys : List Bool × List Bool}
    (hkey : keys ∈ (ProbComp.eval (niederreiterWordKeyGen params κ)).support) :
    ∃ (M : GL (Fin (params.codim κ)) (ZMod 2)) (P : Equiv.Perm (Fin (params.blockLen κ))),
      keys.1 = matToBits (niederreiterPubKey M.val (params.code κ).H P) ∧
      keys.2 = rightInverseBits (params.codim κ) (params.codim κ) (matToBits M.val) ++
        permMatBits (params.blockLen κ) (permOfEquiv P) := by
  simpa only [niederreiterPubKey] using mem_support_wordKeyGen κ (params.code κ).H
    (params.parityMatWord κ) (params.parityMatWord_eq κ) hkey

/-- Word-level McEliece decryption correctness for every message bitstring of length `dim κ`. -/
theorem mcElieceWordPKE_correct (params : WordCodeParams) (κ : ℕ)
    {keys : List Bool × List Bool}
    (hkey : keys ∈ (ProbComp.eval (mcElieceWordPKE params κ).keyGen).support)
    {m c : List Bool} (hm : m.length = params.dim κ)
    (hc : c ∈ (ProbComp.eval ((mcElieceWordPKE params κ).encrypt keys.1 m)).support) :
    (mcElieceWordPKE params κ).decrypt keys.2 c = some m := by
  rcases mem_support_mcElieceWordKeyGen hkey with ⟨S, P, hpk, hsk⟩
  dsimp only [mcElieceWordPKE, mcElieceWordEncrypt] at hc
  supp_cases hc with ⟨ebits, he, rfl⟩
  obtain ⟨hen, _, hew⟩ := mem_support_sampleSubsetProgram_bits (params.weight_le_blockLen κ) he
  let mv := Cslib.BitString.bitsToZMod (params.dim κ) m
  let ev := Cslib.BitString.bitsToZMod (params.blockLen κ) ebits
  have hSdet : IsUnit S.val.det := (Matrix.isUnit_iff_isUnit_det S.val).mp S.isUnit
  have hc_len :
      (vecXorBits (vecMatBits (params.dim κ) (params.blockLen κ) keys.1 m) ebits).length =
        params.blockLen κ := by
    simp [length_vecXorBits, length_vecMatBits, hen]
  have hc_vec : Cslib.BitString.bitsToZMod (params.blockLen κ)
      (vecXorBits (vecMatBits (params.dim κ) (params.blockLen κ) keys.1 m) ebits) =
      mcElieceEncrypt (mcEliecePubKey S.val (params.code κ).G P) mv ev := by
    rw [hpk, bitsToZMod_vecXorBits (length_vecMatBits _ _ _ m) hen,
      bitsToZMod_vecMatBits hm, matFromBits_matToBits, mcElieceEncrypt]
  have hSinv : matFromBits (params.dim κ) (params.dim κ)
      (listRow (params.dim κ * params.dim κ) 0 keys.2) = S.val⁻¹ := by
    rw [hsk, listRow_zero_append (length_rightInverseBits _ _ (matToBits S.val))]
    simpa [matFromBits_matToBits] using matFromBits_rightInverseBits_eq_inv
      (m := params.dim κ) (Mbits := matToBits S.val) (by simpa [matFromBits_matToBits] using hSdet)
  have hPmat : (List.range (params.blockLen κ * params.blockLen κ)).map
      (fun i => keys.2.getD (params.dim κ * params.dim κ + i) false) =
      permMatBits (params.blockLen κ) (permOfEquiv P) := by
    rw [hsk]
    exact sliceBits_append (length_rightInverseBits _ _ _) (length_permMatBits _ _)
  have hc_perm : Cslib.BitString.bitsToZMod (params.blockLen κ) (wordHash (params.blockLen κ)
      (permMatBits (params.blockLen κ) (permOfEquiv P))
      (vecXorBits (vecMatBits (params.dim κ) (params.blockLen κ) keys.1 m) ebits)) =
      Matrix.vecMul (Matrix.vecMul mv S.val) (params.code κ).G + (ev ∘ P) := by
    rw [bitsToZMod_wordHash_perm hc_len P, hc_vec]
    ext i
    simp [mcElieceEncrypt, mcEliecePubKey, ← Matrix.vecMul_vecMul, Matrix.vecMul_permMatrix]
  have hwt : hammingNorm (ev ∘ P) ≤ (params.code κ).t := by
    rw [hammingNorm_comp_perm, hew]; exact params.weight_le κ
  have hdec_map : (params.decodeWord κ (wordHash (params.blockLen κ)
      (permMatBits (params.blockLen κ) (permOfEquiv P))
      (vecXorBits (vecMatBits (params.dim κ) (params.blockLen κ) keys.1 m) ebits))).map
      (Cslib.BitString.bitsToZMod (params.dim κ)) = some (Matrix.vecMul mv S.val) := by
    rw [← Cslib.BitString.zmodToBits_bitsToZMod (k := params.blockLen κ) (length_wordHash _ _ _),
      hc_perm, params.decodeWord_eq κ]
    exact (params.code κ).hdec (Matrix.vecMul mv S.val) (ev ∘ P) hwt
  rcases Option.map_eq_some_iff.mp hdec_map with ⟨u, hu, hu_vec⟩
  simp only [mcElieceWordPKE, mcElieceWordDecrypt, hPmat, hu, Option.map_some]
  congr 1
  apply bitsToZMod_injective (n := params.dim κ) (length_vecMatBits _ _ _ _) hm
  rw [bitsToZMod_vecMatBits (length_listRow (params.dim κ) 0 u), hSinv,
    ← Cslib.BitString.zmodToBits_bitsToZMod_eq_listRow, Cslib.BitString.bitsToZMod_zmodToBits,
    hu_vec, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv S.val hSdet, Matrix.vecMul_one]

/-- Word-level Niederreiter decryption correctness for every supported keypair and weight-`≤ t`
error bitstring of length `blockLen κ`. -/
theorem niederreiterWordPKE_correct (params : WordCodeParams) (κ : ℕ)
    {keys : List Bool × List Bool}
    (hkey : keys ∈ (ProbComp.eval (niederreiterWordPKE params κ).keyGen).support)
    {ebits : List Bool} (helen : ebits.length = params.blockLen κ)
    (hewt : hammingNorm (Cslib.BitString.bitsToZMod (params.blockLen κ) ebits) ≤
      (params.code κ).t) :
    (niederreiterWordPKE params κ).decrypt keys.2
        (wordHash (params.codim κ) keys.1 ebits) = some ebits := by
  rcases mem_support_niederreiterWordKeyGen hkey with ⟨M, P, hpk, hsk⟩
  let ev := Cslib.BitString.bitsToZMod (params.blockLen κ) ebits
  have hMdet : IsUnit M.val.det := (Matrix.isUnit_iff_isUnit_det M.val).mp M.isUnit
  have hMinv : matFromBits (params.codim κ) (params.codim κ)
      (listRow (params.codim κ * params.codim κ) 0 keys.2) = M.val⁻¹ := by
    rw [hsk, listRow_zero_append (length_rightInverseBits _ _ (matToBits M.val))]
    simpa [matFromBits_matToBits] using matFromBits_rightInverseBits_eq_inv
      (m := params.codim κ) (Mbits := matToBits M.val)
      (by simpa [matFromBits_matToBits] using hMdet)
  have hPmat : (List.range (params.blockLen κ * params.blockLen κ)).map
      (fun i => keys.2.getD (params.codim κ * params.codim κ + i) false) =
      permMatBits (params.blockLen κ) (permOfEquiv P) := by
    rw [hsk]
    exact sliceBits_append (length_rightInverseBits _ _ _) (length_permMatBits _ _)
  have hsyn_eq : Cslib.BitString.bitsToZMod (params.codim κ) (wordHash (params.codim κ)
      (listRow (params.codim κ * params.codim κ) 0 keys.2)
      (wordHash (params.codim κ) keys.1 ebits)) =
      Cslib.Code.syndrome (params.code κ).H (ev ∘ P) := by
    rw [bitsToZMod_wordHash (length_wordHash _ _ _), hMinv, hpk,
      bitsToZMod_wordHash helen, matFromBits_matToBits, niederreiterPubKey,
      Matrix.mulVec_mulVec, Matrix.mul_assoc M.val _ _, ← Matrix.mul_assoc M.val⁻¹ M.val _,
      Matrix.nonsing_inv_mul _ hMdet, Matrix.one_mul, ← Matrix.mulVec_mulVec,
      Matrix.permMatrix_mulVec, ← Cslib.Code.syndrome_eq]
  have hwt : hammingNorm (ev ∘ P) ≤ (params.code κ).t := by
    rwa [hammingNorm_comp_perm]
  have hdec : (params.synDecodeWord κ (wordHash (params.codim κ)
      (listRow (params.codim κ * params.codim κ) 0 keys.2)
      (wordHash (params.codim κ) keys.1 ebits))).map
      (Cslib.BitString.bitsToZMod (params.blockLen κ)) = some (ev ∘ P) := by
    rw [← Cslib.BitString.zmodToBits_bitsToZMod (k := params.codim κ) (length_wordHash _ _ _),
      hsyn_eq, params.synDecodeWord_eq κ]
    exact (params.code κ).hsyn (ev ∘ P) hwt
  rcases Option.map_eq_some_iff.mp hdec with ⟨u, hu, hu_vec⟩
  simp only [niederreiterWordPKE, niederreiterWordDecrypt, hu, Option.map_some, hPmat]
  congr 1
  apply bitsToZMod_injective (n := params.blockLen κ) (length_vecMatBits _ _ _ _) helen
  rw [bitsToZMod_vecMatBits (length_listRow (params.blockLen κ) 0 u), matFromBits_permMatBits,
    ← Cslib.BitString.zmodToBits_bitsToZMod_eq_listRow, Cslib.BitString.bitsToZMod_zmodToBits,
    hu_vec, Matrix.vecMul_permMatrix]
  ext i; simp [ev]

/-! #### Strict-PPT and polytime certificates for word schemes -/

@[fun_prop]
theorem isPPTOn_mcElieceWordKeyGen (params : WordCodeParams) :
    IsPPTOn encUnary (encProd encBits encBits) (mcElieceWordKeyGen params) := by
  unfold mcElieceWordKeyGen
  ppt

@[fun_prop]
theorem isPPTOn_mcElieceWordEncrypt (params : WordCodeParams) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun ⟨κ, pk, m⟩ => mcElieceWordEncrypt params κ pk m) := by
  unfold mcElieceWordEncrypt
  have hs := isPPTOn_sampleSubsetProgram
    (m := fun p : ℕ × List Bool × List Bool => params.blockLen p.1)
    (n := fun p : ℕ × List Bool × List Bool => params.weight p.1)
    (width := fun p : ℕ × List Bool × List Bool => params.blockLen p.1 + p.1)
    (input := encKeyedInput encBits) (by fun_prop) (by fun_prop) (by fun_prop)
  exact (hs.map_with (f := fun p e =>
    vecXorBits (vecMatBits (params.dim p.1) (params.blockLen p.1) p.2.1 p.2.2) e)
    (by fun_prop)).congr fun ⟨_, _, _⟩ => by simp [bind_pure_comp]

private theorem computableInPolyTime_skInv {d : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => listRow (d p.1 * d p.1) 0 p.2.1)
      (encKeyedInput encBits) encBits :=
  ComputableInPolyTime.bitsRowWithInput (by fun_prop) (ComputableInPolyTime.const 0) (by fun_prop)

private theorem computableInPolyTime_skPerm {d b : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hb : ComputableInPolyTime b encUnary encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        (List.range (b p.1 * b p.1)).map fun i => p.2.1.getD (d p.1 * d p.1 + i) false)
      (encKeyedInput encBits) encBits :=
  computableInPolyTime_bitsSlice (by fun_prop) (by fun_prop) (by fun_prop)

private theorem computableInPolyTime_wordPostDecrypt {inRows outDim : ℕ → ℕ}
    (hin : ComputableInPolyTime inRows encUnary encUnary)
    (hout : ComputableInPolyTime outDim encUnary encUnary)
    {dec : ℕ → List Bool → Option (List Bool)}
    (hdec : ComputableInPolyTime (fun p : ℕ × List Bool => dec p.1 p.2)
      (encProd encUnary encBits) (encSilentOption encBits))
    {inMat postMat : ℕ × List Bool × List Bool → List Bool}
    (hinMat : ComputableInPolyTime inMat (encKeyedInput encBits) encBits)
    (hpost : ComputableInPolyTime postMat (encKeyedInput encBits) encBits) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        (dec p.1 (wordHash (inRows p.1) (inMat p) p.2.2)).map fun u =>
          vecMatBits (outDim p.1) (outDim p.1) (postMat p) (listRow (outDim p.1) 0 u))
      (encKeyedInput encBits) (encSilentOption encBits) := by
  realize_ppt

@[fun_prop]
theorem computableInPolyTime_mcElieceWordDecrypt (params : WordCodeParams) :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      mcElieceWordDecrypt params p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encSilentOption encBits) := by
  unfold mcElieceWordDecrypt
  exact computableInPolyTime_wordPostDecrypt params.blockLen_poly params.dim_poly
    params.decodeWord_poly (computableInPolyTime_skPerm params.dim_poly params.blockLen_poly)
    (computableInPolyTime_skInv params.dim_poly)

@[fun_prop]
theorem isPPTOn_niederreiterWordKeyGen (params : WordCodeParams) :
    IsPPTOn encUnary (encProd encBits encBits) (niederreiterWordKeyGen params) := by
  unfold niederreiterWordKeyGen
  ppt

@[fun_prop]
theorem isPPTOn_niederreiterWordEncrypt (params : WordCodeParams) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun ⟨κ, pk, e⟩ => niederreiterWordEncrypt params κ pk e) := by
  unfold niederreiterWordEncrypt
  ppt

@[fun_prop]
theorem computableInPolyTime_niederreiterWordDecrypt (params : WordCodeParams) :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      niederreiterWordDecrypt params p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encSilentOption encBits) := by
  unfold niederreiterWordDecrypt
  exact computableInPolyTime_wordPostDecrypt params.codim_poly params.blockLen_poly
    params.synDecodeWord_poly (computableInPolyTime_skInv params.codim_poly)
    (computableInPolyTime_skPerm params.codim_poly params.blockLen_poly)

end WordSchemes

/-! ### 4. Word-level OW-CPA games and certified PPT reductions -/

section WordReductions

/-- Word-level McEliece OW-CPA experiment at security parameter `κ`. -/
@[expose] noncomputable def mcElieceWordOWExperiment (params : WordCodeParams) (κ : ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp (List Bool)) : ProbComp Bool :=
  PKE.owExperiment (mcElieceWordPKE params κ) (Cslib.BitString.sampleList (params.dim κ)) (A κ)

/-- Word-level McEliece OW-CPA advantage at security parameter `κ`. -/
@[expose] noncomputable def mcElieceWordOWAdvantage (params : WordCodeParams) (κ : ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp (List Bool)) : ℝ≥0 :=
  PKE.owAdvantage (mcElieceWordPKE params κ) (Cslib.BitString.sampleList (params.dim κ)) (A κ)

/-- Word-level McEliece OW-CPA security ([BonehShoup2023] Section 12.6, Attack Game 12.6 and
Definition 12.5, p. 495): every uniform strict-PPT adversary succeeds with negligible
probability. Deviates from textbook McEliece OW-CPA in three respects: (1) `mcElieceWordKeyGen`
masks a single deterministic code `(params.code κ)` per security parameter `κ` (sampling only
`(S, P)` rather than a fresh secret code per key); (2) adversaries are uniform **strict** PPT
(`IsPPTOn`), rather than efficient algorithms whose runtime bound may fail with negligible
probability; and (3) the `sampleGLBits` / `samplePermList` / `sampleSubsetProgram` samplers are
within `2⁻ᵏ` total variation distance of exact uniform rather than exact uniform. -/
@[expose] def WordMcElieceOWCPA (params : WordCodeParams) : Prop :=
  ∀ A : ℕ → List Bool → List Bool → ProbComp (List Bool),
    IsPPTOn (encKeyedInput encBits) encBits (fun ⟨κ, pk, ct⟩ => A κ pk ct) →
    Negligible (fun κ => mcElieceWordOWAdvantage params κ A)

/-- Word-level Niederreiter OW-CPA experiment at security parameter `κ`. -/
@[expose] noncomputable def niederreiterWordOWExperiment (params : WordCodeParams) (κ : ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp (List Bool)) : ProbComp Bool :=
  PKE.owExperiment (niederreiterWordPKE params κ)
    (sampleSubsetProgram (params.blockLen κ) (params.weight κ) (params.blockLen κ + κ)) (A κ)

/-- Word-level Niederreiter OW-CPA advantage at security parameter `κ`. -/
@[expose] noncomputable def niederreiterWordOWAdvantage (params : WordCodeParams) (κ : ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp (List Bool)) : ℝ≥0 :=
  PKE.owAdvantage (niederreiterWordPKE params κ)
    (sampleSubsetProgram (params.blockLen κ) (params.weight κ) (params.blockLen κ + κ)) (A κ)

/-- Word-level Niederreiter OW-CPA security ([BonehShoup2023] Section 12.6, Attack Game 12.6 and
Definition 12.5, p. 495): every uniform strict-PPT adversary succeeds with negligible
probability. Deviates from textbook Niederreiter OW-CPA in the same three respects as
`WordMcElieceOWCPA`: (1) `niederreiterWordKeyGen` masks a single deterministic code
`(params.code κ)` per security parameter `κ` (sampling only `(M, P)` rather than a fresh secret
code per key); (2) uniform **strict** PPT adversaries (`IsPPTOn`); and (3) `2⁻ᵏ`-close-to-uniform
samplers. -/
@[expose] def WordNiederreiterOWCPA (params : WordCodeParams) : Prop :=
  ∀ A : ℕ → List Bool → List Bool → ProbComp (List Bool),
    IsPPTOn (encKeyedInput encBits) encBits (fun ⟨κ, pk, ct⟩ => A κ pk ct) →
    Negligible (fun κ => niederreiterWordOWAdvantage params κ A)

/-- Certified word-level McEliece-to-Niederreiter OW-CPA reduction (returns an out-of-length
rejection word `List.replicate (k + 1) false` on invalid adversary output). -/
@[expose] noncomputable def mcElieceToNiederreiterWord (params : WordCodeParams)
    (A_N : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    ℕ → List Bool → List Bool → ProbComp (List Bool) :=
  fun κ G'bits ybits => do
    let k := params.dim κ
    let r := params.codim κ
    let n := params.blockLen κ
    let M'bits ← sampleGLBits r (4 * κ)
    let H₀bits := dualMatrixBits k n G'bits
    let H''bits := Cslib.Matrix.mulBinary r (n - k) n 1 M'bits H₀bits
    let sbits := wordHash r H''bits ybits
    let e'bits ← A_N κ H''bits sbits
    let R₀bits := rightInverseBits k n G'bits
    let s'bits := wordHash r H''bits e'bits
    return if e'bits.length == n then
      (if s'bits == sbits then vecMatBits n k R₀bits (vecXorBits ybits e'bits)
       else List.replicate (k + 1) false)
    else List.replicate (k + 1) false

/-- Uniform strict-PPT certificate for `mcElieceToNiederreiterWord params A_N`. -/
@[fun_prop]
theorem isPPTOn_mcElieceToNiederreiterWord (params : WordCodeParams)
    {A_N : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hA : IsPPTOn (encKeyedInput encBits) encBits (fun ⟨κ, pk, ct⟩ => A_N κ pk ct)) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun ⟨κ, pk, ct⟩ => mcElieceToNiederreiterWord params A_N κ pk ct) := by
  unfold mcElieceToNiederreiterWord
  realize_ppt

/-- Certified word-level Niederreiter-to-McEliece OW-CPA reduction (returns an out-of-length
rejection word `List.replicate (n + 1) false` on wrong-length adversary output). -/
@[expose] noncomputable def niederreiterToMcElieceWord (params : WordCodeParams)
    (A_M : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    ℕ → List Bool → List Bool → ProbComp (List Bool) :=
  fun κ H'bits sbits => do
    let k := params.dim κ
    let r := params.codim κ
    let n := params.blockLen κ
    let S'bits ← sampleGLBits k (4 * κ)
    let u ← Cslib.BitString.sampleList k
    let G₀bits := dualMatrixBits r n H'bits
    let G''bits := Cslib.Matrix.mulBinary k (n - r) n 1 S'bits G₀bits
    let c₀bits := preimageBits r n H'bits sbits
    let ybits := vecXorBits (vecMatBits k n G''bits u) c₀bits
    let m'bits ← A_M κ G''bits ybits
    return if m'bits.length == k then vecXorBits ybits (vecMatBits k n G''bits m'bits)
      else List.replicate (n + 1) false

/-- Uniform strict-PPT certificate for `niederreiterToMcElieceWord params A_M`. -/
@[fun_prop]
theorem isPPTOn_niederreiterToMcElieceWord (params : WordCodeParams)
    {A_M : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hA : IsPPTOn (encKeyedInput encBits) encBits (fun ⟨κ, pk, ct⟩ => A_M κ pk ct)) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun ⟨κ, pk, ct⟩ => niederreiterToMcElieceWord params A_M κ pk ct) := by
  let enc1 := encProd (encKeyedInput encBits) encBits
  let enc2 := encProd enc1 encBits
  let G'' : (ℕ × List Bool × List Bool) × List Bool → List Bool := fun p =>
    Cslib.Matrix.mulBinary (params.dim p.1.1) (params.blockLen p.1.1 - params.codim p.1.1)
      (params.blockLen p.1.1) 1 p.2
      (dualMatrixBits (params.codim p.1.1) (params.blockLen p.1.1) p.1.2.1)
  let y : ((ℕ × List Bool × List Bool) × List Bool) × List Bool → List Bool := fun q =>
    vecXorBits (vecMatBits (params.dim q.1.1.1) (params.blockLen q.1.1.1) (G'' q.1) q.2)
      (preimageBits (params.codim q.1.1.1) (params.blockLen q.1.1.1) q.1.1.2.1 q.1.1.2.2)
  have hS : IsPPTOn (encKeyedInput encBits) encBits
      (fun x : ℕ × List Bool × List Bool => sampleGLBits (params.dim x.1) (4 * x.1)) := by
    realize_ppt
  have hu : IsPPTOn enc1 encBits
      (fun p : (ℕ × List Bool × List Bool) × List Bool =>
        Cslib.BitString.sampleList (params.dim p.1.1)) := by
    realize_ppt
  have hG'' : ComputableInPolyTime G'' enc1 encBits := by
    dsimp only [G'']
    realize_ppt
  have hy : ComputableInPolyTime y enc2 encBits := by
    dsimp only [y]
    realize_ppt
  have hcall : IsPPTOn enc2 encBits (fun q => A_M q.1.1.1 (G'' q.1) (y q)) := by
    have harg : ComputableInPolyTime
        (fun q : ((ℕ × List Bool × List Bool) × List Bool) × List Bool =>
          (q.1.1.1, G'' q.1, y q)) enc2 (encKeyedInput encBits) := by
      realize_ppt
    exact hA.preprocess harg
  let ret : (((ℕ × List Bool × List Bool) × List Bool) × List Bool) → List Bool → List Bool :=
    fun q m'bits =>
      if m'bits.length == params.dim q.1.1.1 then
        vecXorBits (y q)
          (vecMatBits (params.dim q.1.1.1) (params.blockLen q.1.1.1) (G'' q.1) m'bits)
      else List.replicate (params.blockLen q.1.1.1 + 1) false
  have hret : ComputableInPolyTime (fun r => ret r.1 r.2) (encProd enc2 encBits) encBits := by
    dsimp only [ret]
    realize_ppt
  have hpost : IsPPTOn enc2 encBits
      (fun q => (A_M q.1.1.1 (G'' q.1) (y q)).bind fun m'bits => pure (ret q m'bits)) :=
    hcall.bind_with (second := fun q m'bits => pure (ret q m'bits)) hret.isPPTOn
  exact IsPPTOn.bind_with hS (IsPPTOn.bind_with hu hpost)

end WordReductions

/-! ### 5. Statistical-distance bridge (`CloseTo`) to ideal games -/

section TVBridge

private noncomputable def idealMcElieceWordOWPMF (params : WordCodeParams) (κ : ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp (List Bool)) : PMF Bool :=
  (PMF.uniformOfFintype (GL (Fin (params.dim κ)) (ZMod 2))).bind fun S =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin (params.blockLen κ)))).bind fun P =>
      (PMF.uniformOfFintype (Fin (params.dim κ) → ZMod 2)).bind fun m =>
        (uniformWeightVecPMF (params.blockLen κ) (params.weight κ)
            (params.weight_le_blockLen κ)).bind fun e =>
          let pk := matToBits (mcEliecePubKey S.val (params.code κ).G P)
          let c := Cslib.BitString.zmodToBits
            (mcElieceEncrypt (mcEliecePubKey S.val (params.code κ).G P) m e)
          (ProbComp.eval (A κ pk c)).bind fun m' =>
            PMF.pure (decide (m' = Cslib.BitString.zmodToBits m))

private noncomputable def idealNiederreiterWordOWPMF (params : WordCodeParams) (κ : ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp (List Bool)) : PMF Bool :=
  (PMF.uniformOfFintype (GL (Fin (params.codim κ)) (ZMod 2))).bind fun M =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin (params.blockLen κ)))).bind fun P =>
      (uniformWeightVecPMF (params.blockLen κ) (params.weight κ)
          (params.weight_le_blockLen κ)).bind fun e =>
        let pk := matToBits (niederreiterPubKey M.val (params.code κ).H P)
        let s := Cslib.BitString.zmodToBits
          (Cslib.Code.syndrome (niederreiterPubKey M.val (params.code κ).H P) e)
        (ProbComp.eval (A κ pk s)).bind fun e' =>
          PMF.pure (decide (e' = Cslib.BitString.zmodToBits e))

private theorem map_map_eq_self_of_support {α β : Type*} (p : PMF α) (f : α → β) (g : β → α)
    (h : ∀ x ∈ p.support, g (f x) = x) :
    (p.map f).map g = p := by
  classical
  rw [PMF.map_comp]
  ext w
  rw [PMF.map_apply]
  trans ∑' x : α, if w = x then p x else 0
  · refine tsum_congr fun x => ?_
    by_cases hx : x ∈ p.support
    · simp [h x hx]
    · simp only [PMF.mem_support_iff, not_not] at hx
      simp [hx]
  · rw [tsum_eq_single w fun x hx => ite_eq_right_iff.mpr fun h => absurd h.symm hx]
    simp

private theorem closeTo_sampleGLBits_inv_two_pow (m κ : ℕ) :
    CloseTo (ProbComp.eval (sampleGLBits m (4 * κ)))
      ((PMF.uniformOfFintype (GL (Fin m) (ZMod 2))).map fun S => matToBits S.val)
      ((2⁻¹ : ℝ≥0∞) ^ κ) := by
  have hmap := (closeTo_sampleGLBits_uniform m (4 * κ)).map matToBits
  have hcomp := map_map_eq_self_of_support (ProbComp.eval (sampleGLBits m (4 * κ)))
    (matFromBits m m) matToBits fun x hx => matToBits_matFromBits (mem_support_sampleGLBits hx).1
  rw [hcomp, PMF.map_comp] at hmap
  exact hmap.mono (three_quarters_pow_four_mul_le_inv_two_pow κ)

private theorem closeTo_samplePermList_inv_two_pow (n κ : ℕ) :
    CloseTo (ProbComp.eval (samplePermList n κ))
      ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).map permOfEquiv) ((2⁻¹ : ℝ≥0∞) ^ κ) := by
  have hmap := (closeTo_samplePermList_uniform n κ).map permOfEquiv
  have hcomp := map_map_eq_self_of_support (ProbComp.eval (samplePermList n κ))
    (permFromList n) permOfEquiv fun x hx => by
      rcases mem_support_samplePermList hx with ⟨π, rfl⟩
      rw [permFromList_permOfEquiv]
  rw [hcomp] at hmap
  exact hmap

private theorem closeTo_sampleSubsetProgram_inv_two_pow {n t : ℕ} (ht : t ≤ n) (κ : ℕ) :
    CloseTo (ProbComp.eval (sampleSubsetProgram n t (n + κ)))
      ((uniformWeightVecPMF n t ht).map Cslib.BitString.zmodToBits) ((2⁻¹ : ℝ≥0∞) ^ κ) := by
  have hmap := (closeTo_sampleSubsetProgram_uniform (width := n + κ) ht).map
    Cslib.BitString.zmodToBits
  have hcomp := map_map_eq_self_of_support (ProbComp.eval (sampleSubsetProgram n t (n + κ)))
    (Cslib.BitString.bitsToZMod n) Cslib.BitString.zmodToBits fun x hx =>
      Cslib.BitString.zmodToBits_bitsToZMod (mem_support_sampleSubsetProgram_bits ht hx).1
  rw [hcomp] at hmap
  refine hmap.mono ((ENNReal.ofReal_le_ofReal (choose_div_two_pow_add_le n t κ)).trans_eq ?_)
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat]

private theorem mcElieceWord_pk_eq (params : WordCodeParams) (κ : ℕ)
    (S : GL (Fin (params.dim κ)) (ZMod 2)) (P : Equiv.Perm (Fin (params.blockLen κ))) :
    Cslib.Matrix.mulBinary (params.dim κ) (params.dim κ) (params.blockLen κ) 1 (matToBits S.val)
      (Cslib.Matrix.mulBinary (params.dim κ) (params.blockLen κ) (params.blockLen κ) 1
        (params.genMatWord κ) (permMatBits (params.blockLen κ) (permOfEquiv P))) =
      matToBits (mcEliecePubKey S.val (params.code κ).G P) := by
  rw [params.genMatWord_eq κ, permMatBits_permOfEquiv,
    ← matToBits_matFromBits (length_mulBinary_one ..)]
  simp only [matFromBits_mulBinary, matFromBits_matToBits, mcEliecePubKey, Matrix.mul_assoc]

private theorem mcElieceWord_c_eq (params : WordCodeParams) (κ : ℕ)
    (pk : Matrix (Fin (params.dim κ)) (Fin (params.blockLen κ)) (ZMod 2))
    (m : Fin (params.dim κ) → ZMod 2) (e : Fin (params.blockLen κ) → ZMod 2) :
    vecXorBits (vecMatBits (params.dim κ) (params.blockLen κ) (matToBits pk)
        (Cslib.BitString.zmodToBits m))
      (Cslib.BitString.zmodToBits e) = Cslib.BitString.zmodToBits (mcElieceEncrypt pk m e) := by
  have hc_len : (vecXorBits
      (vecMatBits (params.dim κ) (params.blockLen κ) (matToBits pk) (Cslib.BitString.zmodToBits m))
      (Cslib.BitString.zmodToBits e)).length = params.blockLen κ := by
    simp only [length_vecXorBits, length_vecMatBits, Cslib.BitString.length_zmodToBits, min_self]
  rw [← Cslib.BitString.zmodToBits_bitsToZMod hc_len,
    bitsToZMod_vecXorBits (length_vecMatBits _ _ _ _) (Cslib.BitString.length_zmodToBits e),
    bitsToZMod_vecMatBits (Cslib.BitString.length_zmodToBits m), matFromBits_matToBits,
    Cslib.BitString.bitsToZMod_zmodToBits, Cslib.BitString.bitsToZMod_zmodToBits, mcElieceEncrypt]

private theorem closeTo_mcElieceWordOW_ideal (params : WordCodeParams) (κ : ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    CloseTo (ProbComp.eval (mcElieceWordOWExperiment params κ A))
      (idealMcElieceWordOWPMF params κ A) (3 * (2⁻¹ : ℝ≥0∞) ^ κ) := by
  set k := params.dim κ
  set n := params.blockLen κ
  set t := params.weight κ
  have hstep1 : ProbComp.eval (mcElieceWordOWExperiment params κ A) =
      (ProbComp.eval (sampleGLBits k (4 * κ))).bind fun Sbits =>
        (ProbComp.eval (samplePermList n κ)).bind fun Plist =>
          (PMF.uniformOfFintype (Fin k → ZMod 2)).bind fun m =>
            (ProbComp.eval (sampleSubsetProgram n t (n + κ))).bind fun ebits =>
              let pk := Cslib.Matrix.mulBinary k k n 1 Sbits
                (Cslib.Matrix.mulBinary k n n 1 (params.genMatWord κ) (permMatBits n Plist))
              let c := vecXorBits (vecMatBits k n pk (Cslib.BitString.zmodToBits m)) ebits
              (ProbComp.eval (A κ pk c)).bind fun m' =>
                PMF.pure (decide (m' = Cslib.BitString.zmodToBits m)) := by
    simp only [mcElieceWordOWExperiment, PKE.owExperiment, mcElieceWordPKE,
      mcElieceWordKeyGen, mcElieceWordEncrypt, eval_sampleList_eq_uniform_zmodToBits, pmf_norm]
    rfl
  have hideal : idealMcElieceWordOWPMF params κ A =
      ((PMF.uniformOfFintype (GL (Fin k) (ZMod 2))).map fun S => matToBits S.val).bind fun Sbits =>
        ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).map permOfEquiv).bind fun Plist =>
          (PMF.uniformOfFintype (Fin k → ZMod 2)).bind fun m =>
            ((uniformWeightVecPMF n t (params.weight_le_blockLen κ)).map
                Cslib.BitString.zmodToBits).bind
              fun ebits =>
                let pk := Cslib.Matrix.mulBinary k k n 1 Sbits
                  (Cslib.Matrix.mulBinary k n n 1 (params.genMatWord κ) (permMatBits n Plist))
                let c := vecXorBits (vecMatBits k n pk (Cslib.BitString.zmodToBits m)) ebits
                (ProbComp.eval (A κ pk c)).bind fun m' =>
                  PMF.pure (decide (m' = Cslib.BitString.zmodToBits m)) := by
    simp only [idealMcElieceWordOWPMF, PMF.bind_map]
    refine congrArg _ (funext fun S => ?_)
    refine congrArg _ (funext fun P => ?_)
    refine congrArg _ (funext fun m => ?_)
    refine congrArg _ (funext fun e => ?_)
    dsimp only [Function.comp_apply]
    rw [mcElieceWord_pk_eq params κ S P,
      mcElieceWord_c_eq params κ (mcEliecePubKey S.val (params.code κ).G P) m e]
  rw [hstep1, hideal]
  refine (CloseTo.bind (closeTo_sampleGLBits_inv_two_pow k κ) fun _ _ =>
    CloseTo.bind (closeTo_samplePermList_inv_two_pow n κ) fun _ _ =>
    CloseTo.bind (CloseTo.refl _) fun _ _ =>
    CloseTo.bind (closeTo_sampleSubsetProgram_inv_two_pow (params.weight_le_blockLen κ) κ)
      fun _ _ => CloseTo.refl _).mono ?_
  simp only [add_zero, zero_add]
  exact (by ring : (2⁻¹ : ℝ≥0∞) ^ κ + ((2⁻¹ : ℝ≥0∞) ^ κ + (2⁻¹ : ℝ≥0∞) ^ κ) =
    3 * (2⁻¹ : ℝ≥0∞) ^ κ).le

private theorem closeTo_niederreiterWordOW_ideal (params : WordCodeParams) (κ : ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    CloseTo (ProbComp.eval (niederreiterWordOWExperiment params κ A))
      (idealNiederreiterWordOWPMF params κ A) (3 * (2⁻¹ : ℝ≥0∞) ^ κ) := by
  set r := params.codim κ; set n := params.blockLen κ; set t := params.weight κ
  have hstep1 : ProbComp.eval (niederreiterWordOWExperiment params κ A) =
      (ProbComp.eval (sampleGLBits r (4 * κ))).bind fun Mbits =>
        (ProbComp.eval (samplePermList n κ)).bind fun Plist =>
          (ProbComp.eval (sampleSubsetProgram n t (n + κ))).bind fun ebits =>
            let pk := Cslib.Matrix.mulBinary r r n 1 Mbits
              (Cslib.Matrix.mulBinary r n n 1 (params.parityMatWord κ) (permMatBits n Plist))
            let s := wordHash r pk ebits
            (ProbComp.eval (A κ pk s)).bind fun e' =>
              PMF.pure (decide (e' = ebits)) := by
    simp only [niederreiterWordOWExperiment, PKE.owExperiment, niederreiterWordPKE,
      niederreiterWordKeyGen, niederreiterWordEncrypt, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]
    rfl
  have hideal : idealNiederreiterWordOWPMF params κ A =
      ((PMF.uniformOfFintype (GL (Fin r) (ZMod 2))).map fun M => matToBits M.val).bind fun Mbits =>
        ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).map permOfEquiv).bind fun Plist =>
          ((uniformWeightVecPMF n t (params.weight_le_blockLen κ)).map
              Cslib.BitString.zmodToBits).bind fun ebits =>
            let pk := Cslib.Matrix.mulBinary r r n 1 Mbits
              (Cslib.Matrix.mulBinary r n n 1 (params.parityMatWord κ) (permMatBits n Plist))
            let s := wordHash r pk ebits
            (ProbComp.eval (A κ pk s)).bind fun e' =>
              PMF.pure (decide (e' = ebits)) := by
    simp only [idealNiederreiterWordOWPMF, PMF.bind_map]
    congr 1; funext M; congr 1; funext P; congr 1; funext e
    dsimp only [Function.comp_apply]
    have hpk_eq : Cslib.Matrix.mulBinary r r n 1 (matToBits M.val)
        (Cslib.Matrix.mulBinary r n n 1 (params.parityMatWord κ) (permMatBits n (permOfEquiv P))) =
        matToBits (niederreiterPubKey M.val (params.code κ).H P) := by
      rw [params.parityMatWord_eq κ, permMatBits_permOfEquiv,
        ← matToBits_matFromBits (length_mulBinary_one ..)]
      simp only [matFromBits_mulBinary, matFromBits_matToBits, niederreiterPubKey,
        Matrix.mul_assoc]
    have hs_eq : wordHash r (matToBits (niederreiterPubKey M.val (params.code κ).H P))
        (Cslib.BitString.zmodToBits e) =
        Cslib.BitString.zmodToBits
          (Cslib.Code.syndrome (niederreiterPubKey M.val (params.code κ).H P) e) := by
      rw [← Cslib.BitString.zmodToBits_bitsToZMod (k := r) (length_wordHash r _ _),
        bitsToZMod_wordHash (Cslib.BitString.length_zmodToBits e), matFromBits_matToBits,
        Cslib.BitString.bitsToZMod_zmodToBits, Cslib.Code.syndrome_eq]
    rw [hpk_eq, hs_eq]
  rw [hstep1, hideal]
  refine (CloseTo.bind (closeTo_sampleGLBits_inv_two_pow r κ) fun _ _ =>
    CloseTo.bind (closeTo_samplePermList_inv_two_pow n κ) fun _ _ =>
    CloseTo.bind (closeTo_sampleSubsetProgram_inv_two_pow (params.weight_le_blockLen κ) κ)
      fun _ _ => CloseTo.refl _).mono ?_
  simp only [add_zero]
  exact (by ring : (2⁻¹ : ℝ≥0∞) ^ κ + ((2⁻¹ : ℝ≥0∞) ^ κ + (2⁻¹ : ℝ≥0∞) ^ κ) =
    3 * (2⁻¹ : ℝ≥0∞) ^ κ).le

end TVBridge

/-! ### 6. Word-level reduction inequalities and asymptotic OW-CPA equivalence -/

section WordEquivalence

private theorem tsum_comm_mul {α β : Type*} (p : PMF α) (q : PMF β) (f : α → β → ℝ≥0∞) :
    (∑' a, p a * ∑' b, q b * f a b) = ∑' b, q b * ∑' a, p a * f a b := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => mul_left_comm _ _ _

private theorem tsum_comm_niederreiter {α β γ : Type*} (p : PMF α) (q : PMF β) (r : PMF γ)
    (f : α → β → γ → ℝ≥0∞) :
    (∑' a, p a * ∑' b, q b * ∑' c, r c * f a b c) =
      ∑' c, r c * ∑' a, p a * ∑' b, q b * f a b c :=
  (tsum_congr fun a => congrArg (p a * ·) (tsum_comm_mul q r (f a))).trans
    (tsum_comm_mul p r fun a c => ∑' b, q b * f a b c)

private theorem tsum_comm_mcEliece {α β γ δ : Type*} (p : PMF α) (q : PMF β) (r : PMF γ)
    (s : PMF δ) (f : α → β → γ → δ → ℝ≥0∞) :
    (∑' a, p a * ∑' b, q b * ∑' c, r c * ∑' d, s d * f a b c d) =
      ∑' c, r c * ∑' a, p a * ∑' d, s d * ∑' b, q b * f a b c d :=
  (tsum_congr fun a => congrArg (p a * ·)
    (tsum_comm_mul q r fun b c => ∑' d, s d * f a b c d)).trans
    ((tsum_comm_mul p r fun a c => ∑' b, q b * ∑' d, s d * f a b c d).trans
      (tsum_congr fun c => congrArg (r c * ·) (tsum_congr fun a => congrArg (p a * ·)
        (tsum_comm_mul q s fun b d => f a b c d))))

private theorem tsum_uniform_comp_word {α : Type*} [Fintype α] [Nonempty α] (e : α ≃ α)
    (f : α → ℝ≥0∞) :
    (∑' x : α, (PMF.uniformOfFintype α) x * f (e x)) =
      ∑' y : α, (PMF.uniformOfFintype α) y * f y :=
  (tsum_congr fun _ => by simp [PMF.uniformOfFintype_apply]).trans
    (e.tsum_eq fun y => (PMF.uniformOfFintype α) y * f y)

private theorem owAdvantage_le_of_mid_ge (κ : ℕ) (e₁ e₂ : ProbComp Bool) (i₁ i₂ mid : PMF Bool)
    (h₁ : CloseTo (ProbComp.eval e₁) i₁ (3 * (2⁻¹ : ℝ≥0∞) ^ κ))
    (h₂ : i₁.toOuterMeasure {true} ≤ mid.toOuterMeasure {true})
    (hmid : CloseTo mid i₂ ((2⁻¹ : ℝ≥0∞) ^ κ))
    (h₃ : CloseTo i₂ (ProbComp.eval e₂) (3 * (2⁻¹ : ℝ≥0∞) ^ κ)) :
    (ProbComp.eval e₁ true).toNNReal ≤
      (ProbComp.eval e₂ true).toNNReal + 7 * (2⁻¹ : ℝ≥0) ^ κ := by
  refine ENNReal.coe_le_coe.mp ?_
  simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_pow,
    ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat]
  rw [ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    ← PMF.toOuterMeasure_apply_singleton, ← PMF.toOuterMeasure_apply_singleton]
  refine ((h₁ {true}).trans (add_le_add (h₂.trans (hmid {true})) le_rfl)).trans ?_
  refine (add_le_add (add_le_add (h₃ {true}) le_rfl) le_rfl).trans_eq ?_
  ring

private noncomputable def idealMcElieceToNiederreiterMid (params : WordCodeParams) (κ : ℕ)
    (A_N : ℕ → List Bool → List Bool → ProbComp (List Bool)) : PMF Bool :=
  let k := params.dim κ; let r := params.codim κ; let n := params.blockLen κ
  (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))).bind fun S =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun P =>
      (PMF.uniformOfFintype (Fin k → ZMod 2)).bind fun m =>
        (uniformWeightVecPMF n (params.weight κ) (params.weight_le_blockLen κ)).bind fun e =>
          ((PMF.uniformOfFintype (GL (Fin r) (ZMod 2))).map fun M => matToBits M.val).bind
            fun M'bits =>
              let G'bits := matToBits (mcEliecePubKey S.val (params.code κ).G P)
              let ybits := Cslib.BitString.zmodToBits
                (mcElieceEncrypt (mcEliecePubKey S.val (params.code κ).G P) m e)
              let H₀bits := dualMatrixBits k n G'bits
              let H''bits := Cslib.Matrix.mulBinary r (n - k) n 1 M'bits H₀bits
              let sbits := wordHash r H''bits ybits
              (ProbComp.eval (A_N κ H''bits sbits)).bind fun e'bits =>
                let R₀bits := rightInverseBits k n G'bits
                let s'bits := wordHash r H''bits e'bits
                (PMF.pure (if e'bits.length == n then
                  (if s'bits == sbits then vecMatBits n k R₀bits (vecXorBits ybits e'bits)
                   else List.replicate (k + 1) false) else List.replicate (k + 1) false)).bind
                  fun m' => PMF.pure (decide (m' = Cslib.BitString.zmodToBits m))

private theorem ideal_mcElieceToNiederreiterWord_inner_ge (params : WordCodeParams) (κ : ℕ)
    (A_N : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (S : GL (Fin (params.dim κ)) (ZMod 2)) (P : Equiv.Perm (Fin (params.blockLen κ)))
    (m : Fin (params.dim κ) → ZMod 2) (e : Fin (params.blockLen κ) → ZMod 2) :
    let k := params.dim κ; let r := params.codim κ; let n := params.blockLen κ
    let G'bits := matToBits (mcEliecePubKey S.val (params.code κ).G P)
    let ybits := Cslib.BitString.zmodToBits
      (mcElieceEncrypt (mcEliecePubKey S.val (params.code κ).G P) m e)
    ∑' M'' : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M'' *
      (ProbComp.eval (A_N κ (matToBits (niederreiterPubKey M''.val (params.code κ).H P))
        (Cslib.BitString.zmodToBits
          (Cslib.Code.syndrome (niederreiterPubKey M''.val (params.code κ).H P)
            e)))).toOuterMeasure {Cslib.BitString.zmodToBits e} ≤
      ∑' M' : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M' *
        (let H''bits := Cslib.Matrix.mulBinary r (n - k) n 1 (matToBits M'.val)
          (dualMatrixBits k n G'bits)
         let sbits := wordHash r H''bits ybits
         (ProbComp.eval (A_N κ H''bits sbits)).bind fun e'bits =>
           let R₀bits := rightInverseBits k n G'bits
           let s'bits := wordHash r H''bits e'bits
           (PMF.pure (if e'bits.length == n then
             (if s'bits == sbits then vecMatBits n k R₀bits (vecXorBits ybits e'bits)
              else List.replicate (k + 1) false) else List.replicate (k + 1) false)).bind
             fun m' => PMF.pure (decide (m' = Cslib.BitString.zmodToBits m))).toOuterMeasure
             {true} := by
  classical
  intro k r n G'bits ybits
  set G' := mcEliecePubKey S.val (params.code κ).G P
  have hdim_nk : n - k = r := by have := (params.code κ).dim_add; omega
  have horthP : G' * (niederreiterPubKey (1 : Matrix (Fin r) (Fin r) (ZMod 2))
      (params.code κ).H P).transpose = 0 := by
    simpa [G'] using mcEliecePubKey_mul_niederreiterPubKey_transpose S.val
      (1 : Matrix (Fin r) (Fin r) (ZMod 2)) (params.code κ).G (params.code κ).H P
      (params.code κ).orth
  obtain ⟨Q, hQ⟩ := canonicalDual_eq_gl_mul_maskedParity (params.code κ) G' P
    (rank_masked_generator (params.code κ) S P) horthP
  have hR : G' * matFromBits n k (rightInverseBits k n G'bits) = 1 := by
    simpa [G'bits, matFromBits_matToBits] using rightInverseBits_spec (r := k) (c := n)
      (Mbits := G'bits) (by simpa [G'bits, matFromBits_matToBits] using
        rank_masked_generator (params.code κ) S P)
  rw [← tsum_uniform_comp_word (Equiv.mulRight Q)]
  refine tsum_le_tsum fun M' => mul_le_mul_of_nonneg_left ?_ zero_le
  set H'' := niederreiterPubKey (M' * Q).val (params.code κ).H P
  have hH_bits : Cslib.Matrix.mulBinary r (n - k) n 1 (matToBits M'.val)
      (dualMatrixBits k n G'bits) = matToBits H'' := by
    rw [← matToBits_matFromBits (length_mulBinary_one ..), mulBinary_reindex_eq hdim_nk,
      matFromBits_matToBits, hQ]
    dsimp only [H'']
    rw [niederreiterPubKey, niederreiterPubKey, Matrix.one_mul]
    simp [Matrix.mul_assoc]
  have hGH : G' * H''.transpose = 0 := by
    simpa [G', H''] using mcEliecePubKey_mul_niederreiterPubKey_transpose S.val (M' * Q).val
      (params.code κ).G (params.code κ).H P (params.code κ).orth
  have hs_bits : wordHash r (matToBits H'') ybits = zmodToBits (Cslib.Code.syndrome H'' e) := by
    rw [← zmodToBits_bitsToZMod (k := r) (length_wordHash r _ _),
      bitsToZMod_wordHash (length_zmodToBits _), matFromBits_matToBits,
      bitsToZMod_zmodToBits, ← Cslib.Code.syndrome_eq, syndrome_mcElieceEncrypt hGH m e]
  have hse_bits : wordHash r (matToBits H'') (zmodToBits e) =
      zmodToBits (Cslib.Code.syndrome H'' e) := by
    rw [← zmodToBits_bitsToZMod (k := r) (length_wordHash r _ _),
      bitsToZMod_wordHash (length_zmodToBits e), matFromBits_matToBits,
      bitsToZMod_zmodToBits, Cslib.Code.syndrome_eq]
  have hrec : vecMatBits n k (rightInverseBits k n G'bits)
      (vecXorBits ybits (zmodToBits e)) = zmodToBits m := by
    have hxlen : (vecXorBits ybits (zmodToBits e)).length = n := by
      dsimp only [ybits, n]
      simp [length_vecXorBits]
    rw [← zmodToBits_bitsToZMod (k := k) (length_vecMatBits n k _ _), bitsToZMod_vecMatBits hxlen,
      bitsToZMod_vecXorBits (length_zmodToBits _) (length_zmodToBits e),
      bitsToZMod_zmodToBits, bitsToZMod_zmodToBits, zmod2_add_eq_sub, mcElieceEncrypt,
      add_sub_cancel_right, Matrix.vecMul_vecMul, hR, Matrix.vecMul_one]
  change (ProbComp.eval (A_N κ (matToBits H'')
      (zmodToBits (Cslib.Code.syndrome H'' e)))).toOuterMeasure {zmodToBits e} ≤ _
  rw [hH_bits]
  dsimp only
  rw [hs_bits, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply_singleton]
  refine le_trans ?_ (le_tsum (f := _) (zmodToBits e))
  simp [n, hse_bits, hrec]

/-- **Concrete Reduction Direction 1 (`Word Niederreiter ≤ Word McEliece`):** for every word
adversary `A_N`, `A_N`'s Niederreiter advantage is at most `mcElieceToNiederreiterWord params A_N`'s
McEliece advantage plus `7 * (2⁻¹) ^ κ` (with zero guessing-floor loss). -/
theorem owAdvantage_niederreiter_le_mcElieceWord (params : WordCodeParams) (κ : ℕ)
    (A_N : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    niederreiterWordOWAdvantage params κ A_N ≤
      mcElieceWordOWAdvantage params κ (mcElieceToNiederreiterWord params A_N) +
        7 * (2⁻¹ : ℝ≥0) ^ κ := by
  refine owAdvantage_le_of_mid_ge κ _ _ _ _ (idealMcElieceToNiederreiterMid params κ A_N)
    (closeTo_niederreiterWordOW_ideal params κ A_N) ?_ ?_
    (closeTo_mcElieceWordOW_ideal params κ (mcElieceToNiederreiterWord params A_N)).symm
  · rw [idealNiederreiterWordOWPMF, idealMcElieceToNiederreiterMid,
      PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
    simp_rw [PMF.toOuterMeasure_bind_apply (PMF.uniformOfFintype (Equiv.Perm (Fin _))),
      PMF.toOuterMeasure_bind_apply (PMF.uniformOfFintype (Fin _ → ZMod 2)),
      PMF.toOuterMeasure_bind_apply (uniformWeightVecPMF _ _ _), PMF.bind_map,
      PMF.toOuterMeasure_bind_apply (PMF.uniformOfFintype (GL (Fin _) (ZMod 2))),
      PMF.toOuterMeasure_apply_singleton, Probability.PMF.bind_pure_decide_eq_apply_true']
    dsimp only [Function.comp_apply]
    have hreord :
        (∑' M : GL (Fin (params.codim κ)) (ZMod 2), (PMF.uniformOfFintype _) M *
          ∑' P : Equiv.Perm (Fin (params.blockLen κ)), (PMF.uniformOfFintype _) P *
            ∑' e, (uniformWeightVecPMF _ _ (params.weight_le_blockLen κ)) e *
              ProbComp.eval (A_N κ (matToBits (niederreiterPubKey M.val (params.code κ).H P))
                (zmodToBits (Cslib.Code.syndrome
                  (niederreiterPubKey M.val (params.code κ).H P) e))) (zmodToBits e)) =
        ∑' S : GL (Fin (params.dim κ)) (ZMod 2), (PMF.uniformOfFintype _) S *
          ∑' P : Equiv.Perm (Fin (params.blockLen κ)), (PMF.uniformOfFintype _) P *
            ∑' m : Fin (params.dim κ) → ZMod 2, (PMF.uniformOfFintype _) m *
              ∑' e, (uniformWeightVecPMF _ _ (params.weight_le_blockLen κ)) e *
                ∑' M : GL (Fin (params.codim κ)) (ZMod 2), (PMF.uniformOfFintype _) M *
                  ProbComp.eval (A_N κ (matToBits (niederreiterPubKey M.val (params.code κ).H P))
                    (zmodToBits (Cslib.Code.syndrome
                      (niederreiterPubKey M.val (params.code κ).H P) e))) (zmodToBits e) := by
      symm
      simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      exact tsum_comm_niederreiter _ _ _ _
    rw [hreord]
    exact tsum_le_tsum fun S => mul_le_mul_of_nonneg_left
      (tsum_le_tsum fun P => mul_le_mul_of_nonneg_left
        (tsum_le_tsum fun m => mul_le_mul_of_nonneg_left
          (tsum_le_tsum fun e => mul_le_mul_of_nonneg_left
            (by simpa only [PMF.toOuterMeasure_apply_singleton] using
              ideal_mcElieceToNiederreiterWord_inner_ge params κ A_N S P m e) zero_le)
          zero_le) zero_le) zero_le
  · refine (CloseTo.bind (CloseTo.refl _) fun _ _ => CloseTo.bind (CloseTo.refl _) fun _ _ =>
      CloseTo.bind (CloseTo.refl _) fun _ _ => CloseTo.bind (CloseTo.refl _) fun _ _ => by
        simp only [mcElieceToNiederreiterWord, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.bind_bind, PMF.pure_bind]
        exact CloseTo.bind (closeTo_sampleGLBits_inv_two_pow (params.codim κ) κ).symm fun _ _ =>
          CloseTo.refl _).mono (by simp only [add_zero, zero_add, le_rfl])

private noncomputable def idealNiederreiterToMcElieceMid (params : WordCodeParams) (κ : ℕ)
    (A_M : ℕ → List Bool → List Bool → ProbComp (List Bool)) : PMF Bool :=
  let k := params.dim κ; let r := params.codim κ; let n := params.blockLen κ
  (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))).bind fun M =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun P =>
      (uniformWeightVecPMF n (params.weight κ) (params.weight_le_blockLen κ)).bind fun e =>
        ((PMF.uniformOfFintype (GL (Fin k) (ZMod 2))).map fun S => matToBits S.val).bind
          fun S'bits =>
            (PMF.uniformOfFintype (Fin k → ZMod 2)).bind fun u =>
              let H'bits := matToBits (niederreiterPubKey M.val (params.code κ).H P)
              let sbits := Cslib.BitString.zmodToBits (Cslib.Code.syndrome
                (niederreiterPubKey M.val (params.code κ).H P) e)
              let G₀bits := dualMatrixBits r n H'bits
              let G''bits := Cslib.Matrix.mulBinary k (n - r) n 1 S'bits G₀bits
              let c₀bits := preimageBits r n H'bits sbits
              let ybits := vecXorBits (vecMatBits k n G''bits (Cslib.BitString.zmodToBits u)) c₀bits
              (ProbComp.eval (A_M κ G''bits ybits)).bind fun m'bits =>
                (PMF.pure (if m'bits.length == k then
                  vecXorBits ybits (vecMatBits k n G''bits m'bits)
                  else List.replicate (n + 1) false)).bind fun e' =>
                  PMF.pure (decide (e' = Cslib.BitString.zmodToBits e))

private theorem ideal_niederreiterToMcElieceWord_inner_ge (params : WordCodeParams) (κ : ℕ)
    (A_M : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (M : GL (Fin (params.codim κ)) (ZMod 2)) (P : Equiv.Perm (Fin (params.blockLen κ)))
    (e : Fin (params.blockLen κ) → ZMod 2) :
    let k := params.dim κ; let r := params.codim κ; let n := params.blockLen κ
    let H'bits := matToBits (niederreiterPubKey M.val (params.code κ).H P)
    let sbits := Cslib.BitString.zmodToBits
      (Cslib.Code.syndrome (niederreiterPubKey M.val (params.code κ).H P) e)
    ∑' S'' : GL (Fin k) (ZMod 2), (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))) S'' *
      ∑' u' : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) u' *
        (ProbComp.eval (A_M κ (matToBits (mcEliecePubKey S''.val (params.code κ).G P))
          (Cslib.BitString.zmodToBits (mcElieceEncrypt (mcEliecePubKey S''.val (params.code κ).G P)
            u' e)))).toOuterMeasure {Cslib.BitString.zmodToBits u'} ≤
      ∑' S' : GL (Fin k) (ZMod 2), (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))) S' *
        ∑' u : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) u *
          (let G''bits := Cslib.Matrix.mulBinary k (n - r) n 1 (matToBits S'.val)
            (dualMatrixBits r n H'bits)
           let c₀bits := preimageBits r n H'bits sbits
           let ybits := vecXorBits (vecMatBits k n G''bits (Cslib.BitString.zmodToBits u)) c₀bits
           (ProbComp.eval (A_M κ G''bits ybits)).bind fun m'bits =>
             (PMF.pure (if m'bits.length == k then
               vecXorBits ybits (vecMatBits k n G''bits m'bits)
               else List.replicate (n + 1) false)).bind fun e' =>
               PMF.pure (decide (e' = Cslib.BitString.zmodToBits e))).toOuterMeasure {true} := by
  classical
  intro k r n H'bits sbits
  have hdim_nr : n - r = k := by have := (params.code κ).dim_add; omega
  obtain ⟨Q, m₀, hG, he⟩ := canonicalGen_preimage_shift (params.code κ) M P e
  rw [← tsum_uniform_comp_word (Equiv.mulRight Q)]
  refine tsum_le_tsum fun S' => mul_le_mul_of_nonneg_left ?_ zero_le
  rw [← tsum_uniform_comp_word (Equiv.addRight (Matrix.vecMul m₀ (S' * Q).val⁻¹))]
  refine tsum_le_tsum fun u => mul_le_mul_of_nonneg_left ?_ zero_le
  set G'' := mcEliecePubKey (S' * Q).val (params.code κ).G P
  set u' := u + Matrix.vecMul m₀ (S' * Q).val⁻¹
  have hG_bits : Cslib.Matrix.mulBinary k (n - r) n 1 (matToBits S'.val)
      (dualMatrixBits r n H'bits) = matToBits G'' := by
    rw [← matToBits_matFromBits (length_mulBinary_one ..), mulBinary_reindex_eq hdim_nr,
      matFromBits_matToBits, hG S']
  have hc0_len : (preimageBits r n H'bits sbits).length = n := length_preimageBits_eq r n _ _
  have hy_len : (vecXorBits (vecMatBits k n (matToBits G'') (Cslib.BitString.zmodToBits u))
      (preimageBits r n H'bits sbits)).length = n := by
    dsimp only [n] at hc0_len ⊢; simp [length_vecXorBits, hc0_len]
  have hy_bits : vecXorBits (vecMatBits k n (matToBits G'') (Cslib.BitString.zmodToBits u))
      (preimageBits r n H'bits sbits) =
      Cslib.BitString.zmodToBits (mcElieceEncrypt G'' u' e) := by
    rw [← Cslib.BitString.zmodToBits_bitsToZMod hy_len,
      bitsToZMod_vecXorBits (length_vecMatBits k n _ _) hc0_len,
      bitsToZMod_vecMatBits (Cslib.BitString.length_zmodToBits u), matFromBits_matToBits,
      Cslib.BitString.bitsToZMod_zmodToBits, ← he S' u]
    rfl
  have hrec : vecXorBits (Cslib.BitString.zmodToBits (mcElieceEncrypt G'' u' e))
      (vecMatBits k n (matToBits G'') (Cslib.BitString.zmodToBits u')) =
      Cslib.BitString.zmodToBits e := by
    have hlen : (vecXorBits (Cslib.BitString.zmodToBits (mcElieceEncrypt G'' u' e))
        (vecMatBits k n (matToBits G'') (Cslib.BitString.zmodToBits u'))).length = n := by
      dsimp only [n]
      simp [length_vecXorBits]
    rw [← Cslib.BitString.zmodToBits_bitsToZMod hlen,
      bitsToZMod_vecXorBits (Cslib.BitString.length_zmodToBits _) (length_vecMatBits k n _ _),
      Cslib.BitString.bitsToZMod_zmodToBits,
      bitsToZMod_vecMatBits (Cslib.BitString.length_zmodToBits u'), matFromBits_matToBits,
      Cslib.BitString.bitsToZMod_zmodToBits, zmod2_add_eq_sub, mcElieceEncrypt, add_sub_cancel_left]
  change (ProbComp.eval (A_M κ (matToBits G'')
      (Cslib.BitString.zmodToBits (mcElieceEncrypt G'' u' e)))).toOuterMeasure
        {Cslib.BitString.zmodToBits u'} ≤ _
  rw [hG_bits]
  dsimp only
  rw [hy_bits, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply_singleton]
  refine le_trans ?_ (le_tsum (f := _) (Cslib.BitString.zmodToBits u'))
  simp [k, hrec]

/-- **Concrete Reduction Direction 2 (`Word McEliece ≤ Word Niederreiter`):** for every word
adversary `A_M`, `A_M`'s McEliece advantage is at most `niederreiterToMcElieceWord params A_M`'s
Niederreiter advantage plus `7 * (2⁻¹) ^ κ` (with zero guessing-floor loss). -/
theorem owAdvantage_mcEliece_le_niederreiterWord (params : WordCodeParams) (κ : ℕ)
    (A_M : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    mcElieceWordOWAdvantage params κ A_M ≤
      niederreiterWordOWAdvantage params κ (niederreiterToMcElieceWord params A_M) +
        7 * (2⁻¹ : ℝ≥0) ^ κ := by
  refine owAdvantage_le_of_mid_ge κ _ _ _ _ (idealNiederreiterToMcElieceMid params κ A_M)
    (closeTo_mcElieceWordOW_ideal params κ A_M) ?_ ?_
    (closeTo_niederreiterWordOW_ideal params κ (niederreiterToMcElieceWord params A_M)).symm
  · rw [idealMcElieceWordOWPMF, idealNiederreiterToMcElieceMid,
      PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
    simp_rw [PMF.toOuterMeasure_bind_apply (PMF.uniformOfFintype (Equiv.Perm (Fin _))),
      PMF.toOuterMeasure_bind_apply (PMF.uniformOfFintype (Fin _ → ZMod 2)),
      PMF.toOuterMeasure_bind_apply (uniformWeightVecPMF _ _ _), PMF.bind_map,
      PMF.toOuterMeasure_bind_apply (PMF.uniformOfFintype (GL (Fin _) (ZMod 2)))]
    dsimp only [Function.comp_apply]
    simp_rw [PMF.toOuterMeasure_bind_apply (PMF.uniformOfFintype (Fin _ → ZMod 2)),
      PMF.toOuterMeasure_apply_singleton, Probability.PMF.bind_pure_decide_eq_apply_true']
    have hreord :
        (∑' S : GL (Fin (params.dim κ)) (ZMod 2), (PMF.uniformOfFintype _) S *
          ∑' P : Equiv.Perm (Fin (params.blockLen κ)), (PMF.uniformOfFintype _) P *
            ∑' m : Fin (params.dim κ) → ZMod 2, (PMF.uniformOfFintype _) m *
              ∑' e, (uniformWeightVecPMF _ _ (params.weight_le_blockLen κ)) e *
                ProbComp.eval (A_M κ (matToBits (mcEliecePubKey S.val (params.code κ).G P))
                  (Cslib.BitString.zmodToBits
                    (mcElieceEncrypt (mcEliecePubKey S.val (params.code κ).G P) m e)))
                    (Cslib.BitString.zmodToBits m)) =
        ∑' M : GL (Fin (params.codim κ)) (ZMod 2), (PMF.uniformOfFintype _) M *
          ∑' P : Equiv.Perm (Fin (params.blockLen κ)), (PMF.uniformOfFintype _) P *
            ∑' e, (uniformWeightVecPMF _ _ (params.weight_le_blockLen κ)) e *
              ∑' S : GL (Fin (params.dim κ)) (ZMod 2), (PMF.uniformOfFintype _) S *
                ∑' m : Fin (params.dim κ) → ZMod 2, (PMF.uniformOfFintype _) m *
                  ProbComp.eval (A_M κ (matToBits (mcEliecePubKey S.val (params.code κ).G P))
                    (Cslib.BitString.zmodToBits
                      (mcElieceEncrypt (mcEliecePubKey S.val (params.code κ).G P) m e)))
                      (Cslib.BitString.zmodToBits m) := by
      symm
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      exact tsum_comm_mcEliece _ _ _ _ _
    rw [hreord]
    exact tsum_le_tsum fun M => mul_le_mul_of_nonneg_left
      (tsum_le_tsum fun P => mul_le_mul_of_nonneg_left
        (tsum_le_tsum fun e => mul_le_mul_of_nonneg_left
          (by simpa only [PMF.toOuterMeasure_apply_singleton] using
            ideal_niederreiterToMcElieceWord_inner_ge params κ A_M M P e) zero_le)
        zero_le) zero_le
  · refine (CloseTo.bind (CloseTo.refl _) fun _ _ => CloseTo.bind (CloseTo.refl _) fun _ _ =>
      CloseTo.bind (CloseTo.refl _) fun _ _ => by
        simp only [niederreiterToMcElieceWord, ProbComp.eval_bind, ProbComp.eval_pure,
          eval_sampleList_bind, PMF.bind_bind, PMF.pure_bind]
        exact CloseTo.bind (closeTo_sampleGLBits_inv_two_pow (params.dim κ) κ).symm fun _ _ =>
          CloseTo.refl _).mono (by simp only [add_zero, zero_add, le_rfl])

/-- Constant all-zero guessing adversary wins against `mcElieceWordPKE` with probability
`(2⁻¹) ^ params.dim κ`, so `WordMcElieceOWCPA params` forces `Negligible (2⁻ᵏ)` automatically. -/
theorem negligible_inv_two_pow_dim_of_wordMcElieceOWCPA (params : WordCodeParams)
    (hM : WordMcElieceOWCPA params) :
    Negligible (fun κ => (2⁻¹ : ℝ≥0) ^ params.dim κ) := by
  let A₀ : ℕ → List Bool → List Bool → ProbComp (List Bool) :=
    fun κ _ _ => pure (List.replicate (params.dim κ) false)
  have hA₀ : IsPPTOn (encKeyedInput encBits) encBits (fun ⟨κ, pk, ct⟩ => A₀ κ pk ct) := by
    ppt
  have hcol : ∀ κ, (2⁻¹ : ℝ≥0) ^ params.dim κ ≤ mcElieceWordOWAdvantage params κ A₀ := by
    intro κ
    rw [← ENNReal.coe_le_coe]
    refine le_of_eq ?_
    rw [mcElieceWordOWAdvantage, PKE.owAdvantage, Experiment.succProbability, Game.succProbability,
      ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ← PMF.toOuterMeasure_apply_singleton]
    have hzero : List.replicate (params.dim κ) false =
        Cslib.BitString.zmodToBits (0 : Fin (params.dim κ) → ZMod 2) := by
      rw [← Cslib.BitString.bitsToZMod_replicate_false,
        Cslib.BitString.zmodToBits_bitsToZMod (List.length_replicate ..)]
    simp only [PKE.owExperiment, mcElieceWordPKE, A₀, ProbComp.eval_bind, ProbComp.eval_pure,
      eval_sampleList_bind, PMF.pure_bind, PMF.toOuterMeasure_bind_apply, hzero,
      zmodToBits_injective.eq_iff]
    have hinner (a : List Bool × List Bool) (m : Fin (params.dim κ) → ZMod 2) :
        (∑' c : List Bool,
          (ProbComp.eval (mcElieceWordEncrypt params κ a.1 (Cslib.BitString.zmodToBits m))) c *
          (PMF.pure (decide ((0 : Fin (params.dim κ) → ZMod 2) = m))).toOuterMeasure {true}) =
          (PMF.pure (decide ((0 : Fin (params.dim κ) → ZMod 2) = m))).toOuterMeasure {true} := by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    simp_rw [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
      PMF.toOuterMeasure_apply_singleton]
    rw [← PMF.bind_apply _ (fun m => PMF.pure (decide ((0 : Fin (params.dim κ) → ZMod 2) = m))),
      Probability.PMF.bind_pure_decide_eq_apply_true, ← PMF.toOuterMeasure_apply_singleton,
      uniformOfFintype_vec_zero]
    simp only [ENNReal.coe_pow, ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat]
  exact negligible_of_le (hM A₀ hA₀) hcol

/-- **Asymptotic Direction 1 (`Word McEliece OW-CPA → Word Niederreiter OW-CPA`):** holds
unconditionally for every `WordCodeParams`. -/
theorem wordNiederreiterOWCPA_of_wordMcElieceOWCPA (params : WordCodeParams)
    (hM : WordMcElieceOWCPA params) : WordNiederreiterOWCPA params := by
  intro A_N hA_N
  have hred := hM (mcElieceToNiederreiterWord params A_N)
    (isPPTOn_mcElieceToNiederreiterWord params hA_N)
  negligible using (fun κ => owAdvantage_niederreiter_le_mcElieceWord params κ A_N)

/-- **Asymptotic Direction 2 (`Word Niederreiter OW-CPA → Word McEliece OW-CPA`):** holds
unconditionally for every `WordCodeParams`. -/
theorem wordMcElieceOWCPA_of_wordNiederreiterOWCPA (params : WordCodeParams)
    (hN : WordNiederreiterOWCPA params) : WordMcElieceOWCPA params := by
  intro A_M hA_M
  have hred := hN (niederreiterToMcElieceWord params A_M)
    (isPPTOn_niederreiterToMcElieceWord params hA_M)
  negligible using (fun κ => owAdvantage_mcEliece_le_niederreiterWord params κ A_M)

/-- **Headline Equivalence:** word-level McEliece OW-CPA security holds if and only if
word-level Niederreiter OW-CPA security holds for every `WordCodeParams`. -/
theorem wordMcElieceOWCPA_iff_wordNiederreiterOWCPA (params : WordCodeParams) :
    WordMcElieceOWCPA params ↔ WordNiederreiterOWCPA params :=
  ⟨wordNiederreiterOWCPA_of_wordMcElieceOWCPA params,
    wordMcElieceOWCPA_of_wordNiederreiterOWCPA params⟩

end WordEquivalence

end Cslib.Crypto.Protocols.McEliece
