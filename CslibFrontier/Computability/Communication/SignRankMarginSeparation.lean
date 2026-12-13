/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.DirectProductDiscrepancy
public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.Grothendieck
public import CslibFrontier.Computability.Communication.PaturiSimon
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Communication.Forster
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Foundations.LinearAlgebra.Matrix.IsotropicPosition
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Sided Sparse Forster Bound and Exponential Separation of Sign-Rank and Margin Complexity

This module separates the canonical communication complexity measures
`Cslib.Communication.signRank` (`SignRank.lean`),
`Cslib.Communication.marginComplexity` (`Grothendieck.lean`), and
`Cslib.Communication.PrivateCoin.uppComplexityFun` (`PaturiSimon.lean`), extending the Forster
sign-rank lower-bound framework (`Forster.lean`).

This module provides a direct formalization of a **one-sided sparse Forster lower bound** on
`Cslib.Communication.signRank` and uses it to prove an unconditional **exponential separation**
between `Cslib.Communication.signRank` and `Cslib.Communication.marginComplexity` for an explicit
family of total Boolean matrices — the `OR` of `k` Equality tests over a sufficiently large
alphabet. The formalization is motivated by the results announced in the public ECCC abstract of
Gabriel Hart and Kaave Hosseini (ECCC TR26-306) [HartHosseini2026], which describes constructing
an explicit total family (OR of Equality tests) with sign-rank exponentially larger than margin
complexity, addressing a question attributed in that abstract to Linial, Mendelson, Schechtman,
and Shraibman (2007) on the matrix-size dependence of Johnson–Lindenstrauss sign-rank upper
bounds.

Only the public ECCC abstract of [HartHosseini2026] was consulted; the primary PDF text was not
inspected. Accordingly, the one-sided sparse Forster inequality below — combining approximate
isotropic unit vectors (`Cslib.Communication.exists_isotropic_unit_vectors`), Euclidean sphere
grid covering, and spectral cancellation across disjoint monochromatic `-1`-rectangles — and all
downstream theorem statements and proofs are self-contained constructions on the
canonical `Cslib.Communication` definitions rather than verified transcriptions of the paper's
internal lemmas.

## Mathematical overview

1. **One-sided sparse Forster bound** (`oneSided_sparse_forster_bound`,
   `oneSided_sparse_forster_l2_opNorm`): given `f : X → Y → Bool`, let `E = {(x, y) | f x y = true}`
   be the sparse set of `-1` entries of `signMatrix ℝ f`. For any real matrix `M : Matrix X Y ℝ`
   with bilinear spectral norm bound `lam` and **one-sided** margin `μ ≤ M x y` on the dense `+1`
   entries `f x y = false` (with *no* sign restriction on `E`), and any `ε > 0`:
   `μ |X| |Y| ≤ d · (lam √(|X| |Y|) + ε ∑_{(x,y) ∈ E} max 0 (M x y) + lam √(K |E|) + μ |E|)`,
   where `d = signRank f` and `K = (⌈2 √d / ε⌉ + 1) ^ d`.
2. **Tensor powers and general `OR`-composition direct-sum theorem** (`orCompose`,
   `oneSided_directSum_orCompose`): reusing `Cslib.Communication.tensorPow` from
   `DirectProductDiscrepancy.lean`, any single-copy one-sided spectral witness `W` with row-sum
   spectral bound `lam`, false-entry margin `μ`, and normalized `ℓ¹` mass `L` tensors to
   `tensorPow W k` (spectral bound `lam ^ k`, false-entry margin `μ ^ k` on `orCompose k f`),
   yielding `(μ √(|X| |Y|) / lam) ^ k ≤ 4 · signRank (orCompose k f)` in the sparse regime.
3. **Explicit `OR` of Equality tests and exponential separation** (`orEq`, `orEqAlphabet`,
   `two_pow_le_four_mul_signRank_orEq`, `marginComplexity_orEq_le`,
   `exponential_signRank_marginComplexity_separation`, `log_card_le_mul_signRank_orEq`):
   using the involutory Householder witness `W₁ = (2 / m) J_m - I_m` (`‖W₁‖ = 1`, false-entry
   margin `2 / m`, `ℓ¹` mass `≤ 3 m`), `orEq k m` has `marginComplexity (orEq k m) ≤ 2 k + 1` for
   all `k, m`, while for `m ≥ orEqAlphabet k = 6 ^ ((k + 2) * 2 ^ k)`,
   `2 ^ (k - 2) ≤ signRank (orEq k m)`, `k - 2 ≤ PrivateCoin.uppComplexityFun (orEq k m)`, and
   `Nat.log 2 |X| ≤ 12 k (k + 2) · signRank (orEq k (orEqAlphabet k))`.
4. **Sparse disjointness and Hamming-distance thresholds** (`sparseDisjointness`,
   `two_pow_le_four_mul_signRank_sparseDisjointness`, `marginComplexity_sparseDisjointness_le`,
   `hammingThreshold`, `two_pow_le_four_mul_signRank_hammingThreshold`): block-one-hot embeddings
   of `orEq` yield exponential sign-rank lower bounds for `k`-sparse disjointness (versus
   `marginComplexity ≤ 2 k + 1`) and Hamming-distance thresholds `d_H(x, y) ≤ 2 k - 2`.

## Main definitions

* `Cslib.Communication.orCompose`: `k`-fold `OR`-composition of a two-party Boolean function.
* `Cslib.Communication.orEq`, `Cslib.Communication.orEqAlphabet`: `OR` of `k` Equality tests over
  `Fin m` and the explicit doubly-exponential alphabet size `6 ^ ((k + 2) * 2 ^ k)`.
* `Cslib.Communication.sparseDisjointness`: canonical `disjointness` restricted to weight-`k`
  bitstrings.
* `Cslib.Communication.hammingThreshold`: Hamming-distance threshold `d_H(x, y) ≤ t` on bitstrings.

## Main results

* `Cslib.Communication.exists_isotropic_unit_vectors`: approximate isotropic unit-vector
  representation in dimension at most `signRank f`.
* `Cslib.Communication.oneSided_sparse_forster_bound`,
  `Cslib.Communication.oneSided_sparse_forster_l2_opNorm`: one-sided sparse Forster lower bounds.
* `Cslib.Communication.oneSided_directSum_orCompose`: general `OR`-composition direct-sum theorem.
* `Cslib.Communication.two_pow_le_four_mul_signRank_orEq`,
  `Cslib.Communication.two_pow_sub_two_le_signRank_orEq`,
  `Cslib.Communication.sub_two_le_uppComplexityFun_orEq`,
  `Cslib.Communication.marginComplexity_orEq_le`: sign-rank, `UPP`, and margin-complexity bounds
  for `orEq`.
* `Cslib.Communication.exponential_signRank_marginComplexity_separation`,
  `Cslib.Communication.log_card_le_mul_signRank_orEq`: unconditional exponential separation of
  sign-rank and margin complexity and logarithmic matrix-size lower bound for `orEq`.
* `Cslib.Communication.two_pow_le_four_mul_signRank_sparseDisjointness`,
  `Cslib.Communication.marginComplexity_sparseDisjointness_le`,
  `Cslib.Communication.two_pow_le_four_mul_signRank_hammingThreshold`: sparse disjointness and
  Hamming-distance threshold lower bounds.

## References

* [J. Forster, *A linear lower bound on the unbounded error probabilistic communication
  complexity*][Forster2002]
* [N. Alon, S. Moran and A. Yehudayoff, *Sign rank versus VC dimension*][AlonMoranYehudayoff2016]
* [N. Linial and A. Shraibman, *Lower Bounds in Communication Complexity Based on Factorization
  Norms*][LinialShraibman2009]
* [R. Paturi and J. Simon, *Probabilistic communication complexity*][PaturiSimon1986]
* [G. Hart and K. Hosseini, *Exponential Separation of Sign-Rank and Margin
  Complexity*][HartHosseini2026]
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Matrix
open scoped BigOperators RealInnerProductSpace

public section

namespace Cslib.Communication

/-! ### Section 1: Euclidean Sphere Grid Covering -/

/-- Assign a real coordinate `t ∈ [-1, 1]` to one of `m₀` equal-width buckets on `[-1, 1]`. -/
private noncomputable def coordBucket (m₀ : ℕ) (hm₀ : 0 < m₀) (t : ℝ) : Fin m₀ :=
  ⟨min (m₀ - 1) (Nat.floor (((t + 1) / 2) * (m₀ : ℝ))), by omega⟩

/-- For `t ∈ [-1, 1]`, the rescaled coordinate `((t + 1) / 2) * m₀` lies in `[k, k + 1]` where
`k = (coordBucket m₀ hm₀ t).val`. -/
private theorem coordBucket_bounds {m₀ : ℕ} (hm₀ : 0 < m₀) {t : ℝ} (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    ((coordBucket m₀ hm₀ t).val : ℝ) ≤ ((t + 1) / 2) * (m₀ : ℝ) ∧
      ((t + 1) / 2) * (m₀ : ℝ) ≤ ((coordBucket m₀ hm₀ t).val : ℝ) + 1 := by
  set x : ℝ := ((t + 1) / 2) * (m₀ : ℝ)
  have hm₀_pos : (0 : ℝ) < m₀ := Nat.cast_pos.2 hm₀
  have hx0 : 0 ≤ x := by
    have : 0 ≤ (t + 1) / 2 := by linarith
    positivity
  have hxm : x ≤ (m₀ : ℝ) := by
    have h1 : (t + 1) / 2 ≤ 1 := by linarith
    calc x = ((t + 1) / 2) * (m₀ : ℝ) := rfl
      _ ≤ 1 * (m₀ : ℝ) := mul_le_mul_of_nonneg_right h1 hm₀_pos.le
      _ = (m₀ : ℝ) := one_mul _
  dsimp only [coordBucket]
  by_cases hlt : Nat.floor x < m₀ - 1
  · rw [Nat.min_eq_right (le_of_lt hlt)]
    exact ⟨Nat.floor_le hx0, (Nat.lt_floor_add_one x).le⟩
  · have hge : m₀ - 1 ≤ Nat.floor x := le_of_not_gt hlt
    rw [Nat.min_eq_left hge]
    have hcast : ((m₀ - 1 : ℕ) : ℝ) + 1 = (m₀ : ℝ) := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hm₀), Nat.cast_one]
      ring
    refine ⟨?_, by linarith⟩
    have h1 : ((m₀ - 1 : ℕ) : ℝ) ≤ (Nat.floor x : ℝ) := Nat.cast_le.2 hge
    exact h1.trans (Nat.floor_le hx0)

/-- Two coordinates in `[-1, 1]` sharing a `coordBucket` are within `2 / m₀`. -/
private theorem abs_sub_le_of_coordBucket_eq {m₀ : ℕ} (hm₀ : 0 < m₀) {t s : ℝ}
    (ht1 : -1 ≤ t) (ht2 : t ≤ 1) (hs1 : -1 ≤ s) (hs2 : s ≤ 1)
    (heq : coordBucket m₀ hm₀ t = coordBucket m₀ hm₀ s) :
    |t - s| ≤ 2 / (m₀ : ℝ) := by
  have ht := coordBucket_bounds hm₀ ht1 ht2
  have hs := coordBucket_bounds hm₀ hs1 hs2
  rw [heq] at ht
  have hm₀_pos : (0 : ℝ) < m₀ := Nat.cast_pos.2 hm₀
  have hdiff : |((t + 1) / 2) * (m₀ : ℝ) - ((s + 1) / 2) * (m₀ : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hfactor : ((t + 1) / 2) * (m₀ : ℝ) - ((s + 1) / 2) * (m₀ : ℝ) =
      (t - s) * ((m₀ : ℝ) / 2) := by ring
  rw [hfactor, abs_mul, abs_of_pos (div_pos hm₀_pos two_pos)] at hdiff
  rw [le_div_iff₀ hm₀_pos]
  linarith

/-- Grid coloring of `EuclideanSpace ℝ (Fin r)` into `Fin r → Fin m₀` cells. -/
private noncomputable def gridColor {r m₀ : ℕ} (hm₀ : 0 < m₀)
    (u : EuclideanSpace ℝ (Fin r)) : Fin r → Fin m₀ :=
  fun i => coordBucket m₀ hm₀ (u i)

/-- Every coordinate of a unit vector in `EuclideanSpace ℝ (Fin r)` lies in `[-1, 1]`. -/
private theorem abs_coord_le_one_of_norm_eq_one {r : ℕ} {u : EuclideanSpace ℝ (Fin r)}
    (hu : ‖u‖ = 1) (i : Fin r) : |u i| ≤ 1 := by
  have hle : ‖u i‖ ≤ ‖u‖ := PiLp.norm_apply_le u i
  rwa [hu, Real.norm_eq_abs] at hle

/-- Two unit vectors in `EuclideanSpace ℝ (Fin r)` sharing a `gridColor` cell are at Euclidean
distance at most `ε`, provided `2 * √r ≤ ε * m₀`. -/
private theorem norm_sub_le_of_gridColor_eq {r m₀ : ℕ} (hm₀ : 0 < m₀) {ε : ℝ} (hε : 0 < ε)
    (hm₀_ge : 2 * √(r : ℝ) ≤ ε * (m₀ : ℝ))
    {u v : EuclideanSpace ℝ (Fin r)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (heq : gridColor hm₀ u = gridColor hm₀ v) :
    ‖u - v‖ ≤ ε := by
  have hm₀_pos : (0 : ℝ) < m₀ := Nat.cast_pos.2 hm₀
  have hsq : ‖u - v‖ ^ 2 ≤ ε ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ i : Fin r, ‖(u - v) i‖ ^ 2 ≤ (2 / (m₀ : ℝ)) ^ 2 := by
      intro i
      have hui := abs_le.1 (abs_coord_le_one_of_norm_eq_one hu i)
      have hvi := abs_le.1 (abs_coord_le_one_of_norm_eq_one hv i)
      have habs := abs_sub_le_of_coordBucket_eq hm₀ hui.1 hui.2 hvi.1 hvi.2 (congrFun heq i)
      have hsub : ‖(u - v) i‖ = |u i - v i| := by
        simp only [PiLp.sub_apply, Real.norm_eq_abs]
      rw [hsub]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc ∑ i : Fin r, ‖(u - v) i‖ ^ 2
        ≤ ∑ _i : Fin r, (2 / (m₀ : ℝ)) ^ 2 := sum_le_sum fun i _ => hcoord i
      _ = (r : ℝ) * (2 / (m₀ : ℝ)) ^ 2 := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ε ^ 2 := by
          have hsq' : (2 * √(r : ℝ)) ^ 2 ≤ (ε * (m₀ : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hm₀_ge 2
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r), mul_pow] at hsq'
          rw [div_pow, mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hm₀_pos)]
          linarith
  exact (sq_le_sq₀ (norm_nonneg (u - v)) hε.le).1 hsq

/-! ### Section 2: Approximate Isotropic Unit Vectors -/

/-- **Approximate isotropic unit vectors for a sign-representation.**
For any `f : X → Y → Bool` on nonempty finite sets and any `δ > 0`, there exist a dimension
`r ≤ signRank f` and unit vectors `a : X → EuclideanSpace ℝ (Fin r)` and
`b : Y → EuclideanSpace ℝ (Fin r)` whose inner products agree in sign with `signMatrix ℝ f` and
satisfy `1 / (signRank f / |X| + δ) ≤ ∑ x, ⟪a x, b y⟫ ^ 2` for every `y`. -/
theorem exists_isotropic_unit_vectors {X Y : Type*} [Fintype X] [Finite Y]
    [Nonempty X] [Nonempty Y] (f : X → Y → Bool) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r : ℕ), r ≤ signRank f ∧
      ∃ (a : X → EuclideanSpace ℝ (Fin r)) (b : Y → EuclideanSpace ℝ (Fin r)),
        (∀ x, ‖a x‖ = 1) ∧ (∀ y, ‖b y‖ = 1) ∧
        (∀ x y, 0 < signMatrix ℝ f x y * ⟪a x, b y⟫) ∧
        (∀ y, 1 / ((signRank f : ℝ) / Fintype.card X + δ) ≤ ∑ x : X, ⟪a x, b y⟫ ^ 2) := by
  classical
  have := Fintype.ofFinite Y
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  set d := signRank f
  have hdm : d ≤ Fintype.card X := signRank_le_card_left f
  obtain ⟨U, V, hUV⟩ := exists_mul_signRepresents f
  obtain ⟨U', hgen, hU'V⟩ := exists_generalPosition_of_mul U V (signMatrix ℝ f) hUV
  obtain ⟨p, hp, hApd, hlev⟩ := Matrix.exists_isotropic_weights U' hgen hdm hδ
  set R : ℝ := (d : ℝ) / Fintype.card X + δ
  have hR0 : 0 < R := by positivity
  set A : Matrix (Fin d) (Fin d) ℝ := ∑ x, p x • vecMulVec (U' x) (U' x)
  set B : Matrix (Fin d) (Fin d) ℝ := A⁻¹
  have hBpd : B.PosDef := hApd.inv
  have hBA : B * A = 1 := nonsing_inv_mul A hApd.det_pos.ne'.isUnit
  let v : Y → Fin d → ℝ := fun y j => V j y
  have hUv : ∀ x y, (U' * V) x y = U' x ⬝ᵥ v y := fun _ _ => rfl
  have hbil : ∀ u w : Fin d → ℝ,
      u ⬝ᵥ (A *ᵥ w) = ∑ z, p z * (U' z ⬝ᵥ u) * (U' z ⬝ᵥ w) :=
    fun u w => Matrix.dotProduct_sum_smul_vecMulVec_mulVec univ p U' u w
  let Q : Matrix (Fin d) (Fin d) ℝ :=
    (hApd.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let lam : Fin d → ℝ := hApd.isHermitian.eigenvalues
  have hlam_pos : ∀ i, 0 < lam i := fun i => hApd.eigenvalues_pos i
  have hQ_star : star Q = Qᵀ := by
    rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hQQT : Q * Qᵀ = 1 := by
    rw [← hQ_star]
    exact Unitary.coe_mul_star_self hApd.isHermitian.eigenvectorUnitary
  have hQTQ : Qᵀ * Q = 1 := by
    rw [← hQ_star]
    exact Unitary.coe_star_mul_self hApd.isHermitian.eigenvectorUnitary
  have hA_spec : A = Q * diagonal lam * Qᵀ := by
    have hspec := hApd.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    simpa only [Q, lam, hQ_star, RCLike.ofReal_real_eq_id, Function.id_comp] using hspec
  let S : Matrix (Fin d) (Fin d) ℝ := diagonal (fun i => √(lam i)) * Qᵀ
  let T : Matrix (Fin d) (Fin d) ℝ := diagonal (fun i => (√(lam i))⁻¹) * Qᵀ
  have hStr : Sᵀ = Q * diagonal (fun i => √(lam i)) := by
    simp only [S, transpose_mul, transpose_transpose, diagonal_transpose]
  have hST : Sᵀ * T = 1 := by
    rw [hStr, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
    have hdiag : (fun i => √(lam i) * (√(lam i))⁻¹) = fun _ => (1 : ℝ) := by
      ext i
      exact mul_inv_cancel₀ (Real.sqrt_pos.2 (hlam_pos i)).ne'
    rw [hdiag, diagonal_one, Matrix.one_mul, hQQT]
  have hSS : Sᵀ * S = A := by
    rw [hStr, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
    have hdiag : (fun i => √(lam i) * √(lam i)) = lam := by
      ext i
      exact Real.mul_self_sqrt (hlam_pos i).le
    rw [hdiag, ← Matrix.mul_assoc, hA_spec]
  have hTT : Tᵀ * T = B := by
    have hTtr : Tᵀ = Q * diagonal (fun i => (√(lam i))⁻¹) := by
      simp only [T, transpose_mul, transpose_transpose, diagonal_transpose]
    have hTT_eq : Tᵀ * T = Q * diagonal (fun i => (lam i)⁻¹) * Qᵀ := by
      rw [hTtr, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
      have hdiag : (fun i => (√(lam i))⁻¹ * (√(lam i))⁻¹) = fun i => (lam i)⁻¹ := by
        ext i
        rw [← mul_inv, Real.mul_self_sqrt (hlam_pos i).le]
      rw [hdiag, ← Matrix.mul_assoc]
    have hATT : A * (Tᵀ * T) = 1 := by
      rw [hA_spec, hTT_eq]
      calc (Q * diagonal lam * Qᵀ) * (Q * diagonal (fun i => (lam i)⁻¹) * Qᵀ)
          = Q * diagonal lam * (Qᵀ * Q) * diagonal (fun i => (lam i)⁻¹) * Qᵀ := by
            simp only [Matrix.mul_assoc]
        _ = Q * (diagonal lam * diagonal (fun i => (lam i)⁻¹)) * Qᵀ := by
            rw [hQTQ, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = Q * 1 * Qᵀ := by
            rw [diagonal_mul_diagonal]
            have hdiag : (fun i => lam i * (lam i)⁻¹) = fun _ => (1 : ℝ) := by
              ext i
              exact mul_inv_cancel₀ (hlam_pos i).ne'
            rw [hdiag, diagonal_one]
        _ = 1 := by rw [Matrix.mul_one, hQQT]
    calc Tᵀ * T = (B * A) * (Tᵀ * T) := by rw [hBA, Matrix.one_mul]
      _ = B * (A * (Tᵀ * T)) := Matrix.mul_assoc _ _ _
      _ = B := by rw [hATT, Matrix.mul_one]
  set g : X → ℝ := fun x => U' x ⬝ᵥ (B *ᵥ U' x)
  set h : Y → ℝ := fun y => v y ⬝ᵥ (A *ᵥ v y)
  have hU0 : ∀ x, U' x ≠ 0 := fun x h0 => by simpa [hUv, h0] using hU'V x y₀
  have hv0 : ∀ y, v y ≠ 0 := fun y h0 => by simpa [hUv, h0] using hU'V x₀ y
  have hg0 : ∀ x, 0 < g x := fun x => by simpa using hBpd.dotProduct_mulVec_pos (hU0 x)
  have hh0 : ∀ y, 0 < h y := fun y => by simpa using hApd.dotProduct_mulVec_pos (hv0 y)
  let a : X → EuclideanSpace ℝ (Fin d) := fun x => WithLp.toLp 2 ((√(g x))⁻¹ • (T *ᵥ U' x))
  let b : Y → EuclideanSpace ℝ (Fin d) := fun y => WithLp.toLp 2 ((√(h y))⁻¹ • (S *ᵥ v y))
  have hinner_toLp : ∀ u w : Fin d → ℝ, ⟪WithLp.toLp 2 u, WithLp.toLp 2 w⟫ = u ⬝ᵥ w := by
    intro u w
    rw [PiLp.inner_apply, dotProduct]
    refine sum_congr rfl fun i _ => ?_
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  have hab : ∀ x y, ⟪a x, b y⟫ = (U' x ⬝ᵥ v y) / (√(g x) * √(h y)) := by
    intro x y
    rw [hinner_toLp, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hST, one_mulVec]
    rw [div_eq_mul_inv, mul_inv]
    ring
  have hunit : ∀ (M : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) {val : ℝ},
      0 < val → u ⬝ᵥ ((Mᵀ * M) *ᵥ u) = val →
      ‖WithLp.toLp 2 ((√val)⁻¹ • (M *ᵥ u))‖ = 1 := by
    intro M u val hval hquad
    have hsq : ‖WithLp.toLp 2 ((√val)⁻¹ • (M *ᵥ u))‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hinner_toLp, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
        dotProduct_comm, hquad]
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hval.le, inv_mul_cancel₀ hval.ne']
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa only [one_pow] using hsq)
  have ha : ∀ x, ‖a x‖ = 1 := fun x => hunit T (U' x) (hg0 x) (by rw [hTT])
  have hb : ∀ y, ‖b y‖ = 1 := fun y => hunit S (v y) (hh0 y) (by rw [hSS])
  have hsign : ∀ x y, 0 < signMatrix ℝ f x y * ⟪a x, b y⟫ := by
    intro x y
    rw [hab, mul_div_assoc']
    exact div_pos (hU'V x y) (mul_pos (Real.sqrt_pos.2 (hg0 x)) (Real.sqrt_pos.2 (hh0 y)))
  have hspread : ∀ y, 1 / R ≤ ∑ x : X, ⟪a x, b y⟫ ^ 2 := by
    intro y
    have hterm : ∀ x, p x * (U' x ⬝ᵥ v y) ^ 2 / (R * h y) ≤ ⟪a x, b y⟫ ^ 2 := by
      intro x
      rw [hab, div_pow, mul_pow, Real.sq_sqrt (hg0 x).le, Real.sq_sqrt (hh0 y).le,
        div_le_div_iff₀ (mul_pos hR0 (hh0 y)) (mul_pos (hg0 x) (hh0 y))]
      calc p x * (U' x ⬝ᵥ v y) ^ 2 * (g x * h y)
          = (p x * g x) * ((U' x ⬝ᵥ v y) ^ 2 * h y) := by ring
        _ ≤ R * ((U' x ⬝ᵥ v y) ^ 2 * h y) :=
            mul_le_mul_of_nonneg_right (hlev x) (mul_nonneg (sq_nonneg _) (hh0 y).le)
        _ = (U' x ⬝ᵥ v y) ^ 2 * (R * h y) := by ring
    have hsum : ∑ x, p x * (U' x ⬝ᵥ v y) ^ 2 = h y := by
      change _ = v y ⬝ᵥ (A *ᵥ v y)
      rw [hbil]
      exact sum_congr rfl fun x _ => by ring
    have hhy := (hh0 y).ne'
    calc 1 / R = ∑ x, p x * (U' x ⬝ᵥ v y) ^ 2 / (R * h y) := by
          rw [← sum_div, hsum, mul_comm R, ← div_div, div_self hhy]
      _ ≤ ∑ x, ⟪a x, b y⟫ ^ 2 := sum_le_sum fun x _ => hterm x
  exact ⟨d, le_rfl, a, b, ha, hb, hsign, hspread⟩

/-- Limiting step `δ → 0` for the approximate-isotropy Forster inequality. -/
private theorem mul_card_mul_card_le_of_forall_pos {X Y : Type*} [Fintype X] [Fintype Y]
    {μ K : ℝ} {d : ℕ} (hK : 0 ≤ K)
    (key : ∀ δ > 0, (Fintype.card Y : ℝ) * μ ≤ ((d : ℝ) / Fintype.card X + δ) * K) :
    μ * (Fintype.card X : ℝ) * Fintype.card Y ≤ (d : ℝ) * K := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, mul_zero, zero_mul]
    positivity
  have hm : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos_iff.2 ⟨x₀⟩
  have hlim : (Fintype.card Y : ℝ) * μ ≤ (d : ℝ) / Fintype.card X * K := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h0 := key (ε / (K + 1)) (by positivity)
    rw [add_mul] at h0
    have h1 : ε / (K + 1) * K ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      exact mul_le_mul_of_nonneg_left (by linarith) hε.le
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hm] at hlim
  linarith

/-! ### Section 3: One-Sided Sparse Forster Bound -/

/-- Sum of squared coordinates of unit vectors restricted to a finset equals its cardinality. -/
private theorem sum_unit_sq_indicator {Z : Type*} [Fintype Z] [DecidableEq Z] {r : ℕ}
    (u : Z → EuclideanSpace ℝ (Fin r)) (hu : ∀ z, ‖u z‖ = 1) (U : Finset Z) :
    ∑ k : Fin r, ∑ z : Z, (if z ∈ U then u z k else 0) ^ 2 = (U.card : ℝ) := by
  rw [sum_comm]
  have hz_eq : ∀ z : Z, (∑ k : Fin r, (if z ∈ U then u z k else 0) ^ 2) =
      if z ∈ U then (1 : ℝ) else 0 := by
    intro z
    by_cases hzU : z ∈ U
    · simp only [hzU, ↓reduceIte]
      have h1 : ‖u z‖ ^ 2 = 1 := by rw [hu z, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa only [Real.norm_eq_abs, sq_abs] using h1
    · simp only [hzU, ↓reduceIte, zero_pow (by norm_num : 2 ≠ 0), sum_const_zero]
  simp_rw [hz_eq]
  rw [sum_boole, Finset.filter_mem_eq_inter, univ_inter]

/-- Spectral bound for the sum of `M x y * ⟪a x, b y⟫` restricted to a rectangle `S × T`. -/
private theorem abs_sum_rect_inner_le {X Y : Type*} [Fintype X] [Fintype Y] {r : ℕ}
    (M : Matrix X Y ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hspec : ∀ (p : X → ℝ) (q : Y → ℝ),
      |∑ x, ∑ y, p x * M x y * q y| ≤ lam * √(∑ x, p x ^ 2) * √(∑ y, q y ^ 2))
    (a : X → EuclideanSpace ℝ (Fin r)) (b : Y → EuclideanSpace ℝ (Fin r))
    (ha : ∀ x, ‖a x‖ = 1) (hb : ∀ y, ‖b y‖ = 1)
    (S : Finset X) (T : Finset Y) :
    |∑ x ∈ S, ∑ y ∈ T, M x y * ⟪a x, b y⟫| ≤ lam * √(S.card : ℝ) * √(T.card : ℝ) := by
  classical
  have hrewrite : (∑ x ∈ S, ∑ y ∈ T, M x y * ⟪a x, b y⟫) =
      ∑ k : Fin r, ∑ x : X, ∑ y : Y,
        (if x ∈ S then a x k else 0) * M x y * (if y ∈ T then b y k else 0) := by
    have hinner : ∀ x y, M x y * ⟪a x, b y⟫ = ∑ k : Fin r, a x k * M x y * b y k := by
      intro x y
      rw [PiLp.inner_apply, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    simp_rw [hinner]
    trans ∑ k : Fin r, ∑ x ∈ S, ∑ y ∈ T, a x k * M x y * b y k
    · exact (sum_congr rfl fun x _ => sum_comm).trans sum_comm
    · refine sum_congr rfl fun k _ => ?_
      rw [← sum_subset (subset_univ S)]
      · refine sum_congr rfl fun x hxS => ?_
        rw [← sum_subset (subset_univ T)]
        · refine sum_congr rfl fun y hyT => ?_
          simp only [hxS, hyT, ↓reduceIte]
        · intro y _ hyT
          simp only [hyT, ↓reduceIte, mul_zero]
      · intro x _ hxS
        refine sum_eq_zero fun y _ => ?_
        simp only [hxS, ↓reduceIte, zero_mul]
  rw [hrewrite]
  have hstep1 : |∑ k : Fin r, ∑ x : X, ∑ y : Y,
        (if x ∈ S then a x k else 0) * M x y * (if y ∈ T then b y k else 0)| ≤
      lam * ∑ k : Fin r,
        √(∑ x : X, (if x ∈ S then a x k else 0) ^ 2) *
          √(∑ y : Y, (if y ∈ T then b y k else 0) ^ 2) := by
    calc |∑ k : Fin r, ∑ x : X, ∑ y : Y,
            (if x ∈ S then a x k else 0) * M x y * (if y ∈ T then b y k else 0)|
        ≤ ∑ k : Fin r, |∑ x : X, ∑ y : Y,
            (if x ∈ S then a x k else 0) * M x y * (if y ∈ T then b y k else 0)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin r, lam * √(∑ x : X, (if x ∈ S then a x k else 0) ^ 2) *
            √(∑ y : Y, (if y ∈ T then b y k else 0) ^ 2) :=
          sum_le_sum fun k _ => hspec _ _
      _ = lam * ∑ k : Fin r, √(∑ x : X, (if x ∈ S then a x k else 0) ^ 2) *
            √(∑ y : Y, (if y ∈ T then b y k else 0) ^ 2) := by
          rw [mul_sum]
          exact sum_congr rfl fun k _ => by ring
  have hsumS : ∑ k : Fin r, ∑ x : X, (if x ∈ S then a x k else 0) ^ 2 = (S.card : ℝ) :=
    sum_unit_sq_indicator a ha S
  have hsumT : ∑ k : Fin r, ∑ y : Y, (if y ∈ T then b y k else 0) ^ 2 = (T.card : ℝ) :=
    sum_unit_sq_indicator b hb T
  calc |∑ k : Fin r, ∑ x : X, ∑ y : Y,
          (if x ∈ S then a x k else 0) * M x y * (if y ∈ T then b y k else 0)|
      ≤ lam * ∑ k : Fin r,
          √(∑ x : X, (if x ∈ S then a x k else 0) ^ 2) *
            √(∑ y : Y, (if y ∈ T then b y k else 0) ^ 2) := hstep1
    _ ≤ lam * (√(∑ k : Fin r, ∑ x : X, (if x ∈ S then a x k else 0) ^ 2) *
          √(∑ k : Fin r, ∑ y : Y, (if y ∈ T then b y k else 0) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (Real.sum_sqrt_mul_sqrt_le _ (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
            (fun _ => sum_nonneg fun _ _ => sq_nonneg _)) hlam
    _ = lam * √(S.card : ℝ) * √(T.card : ℝ) := by rw [hsumS, hsumT, mul_assoc]

/-- **One-sided sparse Forster sign-rank bound (bilinear form).**
Let `f : X → Y → Bool`, let `E = {(x, y) | f x y = true}` be the sparse `-1` set of
`signMatrix ℝ f`, and let `M : Matrix X Y ℝ` satisfy the bilinear spectral bound `lam` and the
**one-sided** margin condition `μ ≤ M x y` on all dense `+1` entries `f x y = false` (with no
sign condition on `E`). Then for every `ε > 0`, with `d = signRank f` and
`m₀ = ⌈2 √d / ε⌉ + 1`:
```
μ * |X| * |Y| ≤
  d * (lam * √(|X| * |Y|) +
       ε * ∑_{(x, y) ∈ E} max 0 (M x y) +
       lam * √(m₀ ^ d * |E|) +
       μ * |E|).
```
When `|E|` is small compared to `m₀ ^ (-d)` and `ε` cancels the positive `ℓ¹` mass of `M` on `E`,
this beats the margin-complexity barrier of two-sided Forster bounds and yields exponential
sign-rank lower bounds for `OR`-compositions. -/
theorem oneSided_sparse_forster_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (M : Matrix X Y ℝ) {μ lam ε : ℝ} (hμ : 0 ≤ μ) (hε : 0 < ε)
    (hfalse : ∀ x y, f x y = false → μ ≤ M x y)
    (hspec : ∀ (p : X → ℝ) (q : Y → ℝ),
      |∑ x, ∑ y, p x * M x y * q y| ≤ lam * √(∑ x, p x ^ 2) * √(∑ y, q y ^ 2)) :
    μ * (Fintype.card X : ℝ) * Fintype.card Y ≤
      (signRank f : ℝ) *
        (lam * √(Fintype.card X * Fintype.card Y) +
          ε * (∑ x : X, ∑ y : Y, if f x y = true then max 0 (M x y) else 0) +
          lam * √(((Nat.ceil (2 * √(signRank f : ℝ) / ε) + 1 : ℕ) : ℝ) ^ signRank f *
            (#{p : X × Y | f p.1 p.2 = true} : ℝ)) +
          μ * (#{p : X × Y | f p.1 p.2 = true} : ℝ)) := by
  classical
  set d := signRank f
  set Ecard : ℕ := #{p : X × Y | f p.1 p.2 = true}
  set Spos : ℝ := ∑ x : X, ∑ y : Y, if f x y = true then max 0 (M x y) else 0
  set m₀ : ℕ := Nat.ceil (2 * √(d : ℝ) / ε) + 1
  have hm₀_pos : 0 < m₀ := Nat.succ_pos _
  have hSpos_nonneg : 0 ≤ Spos :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => by
      split_ifs
      · exact le_max_left _ _
      · exact le_rfl
  rcases isEmpty_or_nonempty X with hX | hXne
  · have hd0 : d = 0 := Nat.le_zero.1 ((signRank_le_card_left f).trans_eq Fintype.card_eq_zero)
    simp only [Fintype.card_eq_zero, Nat.cast_zero, mul_zero, zero_mul, hd0, le_refl]
  rcases isEmpty_or_nonempty Y with hY | hYne
  · have hd0 : d = 0 := Nat.le_zero.1 ((signRank_le_card_right f).trans_eq Fintype.card_eq_zero)
    simp only [Fintype.card_eq_zero, Nat.cast_zero, mul_zero, zero_mul, hd0, le_refl]
  have hm : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hn : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hlam : 0 ≤ lam := by
    have h := (abs_nonneg _).trans (hspec (fun _ => 1) (fun _ => 1))
    simp only [one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
    have hprod : 0 < √(Fintype.card X : ℝ) * √(Fintype.card Y : ℝ) :=
      mul_pos (Real.sqrt_pos.2 hm) (Real.sqrt_pos.2 hn)
    exact nonneg_of_mul_nonneg_left (by rwa [mul_assoc] at h) hprod
  set K : ℝ := lam * √((Fintype.card X : ℝ) * Fintype.card Y) + ε * Spos +
    lam * √((m₀ : ℝ) ^ d * (Ecard : ℝ)) + μ * (Ecard : ℝ)
  have hK0 : 0 ≤ K := by positivity
  -- Core approximate-isotropy inequality for every `δ > 0`.
  have key : ∀ δ > 0, (Fintype.card Y : ℝ) * μ ≤ ((d : ℝ) / Fintype.card X + δ) * K := by
    intro δ hδ
    obtain ⟨r, hr_le, a, b, ha, hb, hsign, hspread⟩ := exists_isotropic_unit_vectors f hδ
    set R : ℝ := (d : ℝ) / Fintype.card X + δ
    have hR0 : 0 < R := by
      have : (0 : ℝ) ≤ (d : ℝ) / Fintype.card X := by positivity
      linarith
    have hm₀_ge : 2 * √(r : ℝ) ≤ ε * (m₀ : ℝ) := by
      have h1 : 2 * √(r : ℝ) / ε ≤ 2 * √(d : ℝ) / ε :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.2 hr_le)) zero_le_two) hε.le
      have h2 : 2 * √(d : ℝ) / ε ≤ (m₀ : ℝ) := by
        have hceil := Nat.le_ceil (2 * √(d : ℝ) / ε)
        have hcast : ((Nat.ceil (2 * √(d : ℝ) / ε) : ℕ) : ℝ) ≤ (m₀ : ℝ) := by
          exact_mod_cast Nat.le_succ _
        exact hceil.trans hcast
      linarith [(div_le_iff₀ hε).1 (h1.trans h2)]
    let color : X → (Fin r → Fin m₀) := fun x => gridColor hm₀_pos (a x)
    let cellX : (Fin r → Fin m₀) → Finset X := fun j => univ.filter fun x => color x = j
    let badY : (Fin r → Fin m₀) → Finset Y :=
      fun j => univ.filter fun y => ∀ x ∈ cellX j, f x y = true
    let isBad : X → Y → Prop := fun x y => y ∈ badY (color x)
    -- Step A: Every inner product lies in `[-1, 1]`, is `> 0` on `false`, `< 0` on `true`.
    have hw_abs : ∀ x y, |⟪a x, b y⟫| ≤ 1 := fun x y => by
      calc |⟪a x, b y⟫| ≤ ‖a x‖ * ‖b y‖ := abs_real_inner_le_norm (a x) (b y)
        _ = 1 := by rw [ha x, hb y, mul_one]
    have hw_pos : ∀ x y, f x y = false → 0 < ⟪a x, b y⟫ := by
      intro x y hf
      have h := hsign x y
      simp only [signMatrix_apply, hf, Bool.false_eq_true, ↓reduceIte, one_mul] at h
      exact h
    have hw_neg : ∀ x y, f x y = true → ⟪a x, b y⟫ < 0 := by
      intro x y hf
      have h := hsign x y
      simp only [signMatrix_apply, hf, ↓reduceIte, neg_mul, one_mul, neg_pos] at h
      exact h
    -- Step B: On non-bad `f x y = true` pairs, `|⟪a x, b y⟫| ≤ ε`.
    have hw_good_true : ∀ x y, f x y = true → ¬ isBad x y → -ε ≤ ⟪a x, b y⟫ := by
      intro x y hf hnbad
      have hnotall : ¬ ∀ x' ∈ cellX (color x), f x' y = true := by
        simpa only [isBad, badY, mem_filter, mem_univ, true_and] using hnbad
      push Not at hnotall
      obtain ⟨x', hx'cell, hx'f⟩ := hnotall
      have hx'f_false : f x' y = false := Bool.eq_false_iff.2 hx'f
      have hcol : gridColor hm₀_pos (a x) = gridColor hm₀_pos (a x') :=
        ((mem_filter.1 hx'cell).2).symm
      have hdist : ‖a x - a x'‖ ≤ ε :=
        norm_sub_le_of_gridColor_eq hm₀_pos hε hm₀_ge (ha x) (ha x') hcol
      have hdiff : |⟪a x - a x', b y⟫| ≤ ε := by
        calc |⟪a x - a x', b y⟫| ≤ ‖a x - a x'‖ * ‖b y‖ := abs_real_inner_le_norm _ _
          _ = ‖a x - a x'‖ := by rw [hb y, mul_one]
          _ ≤ ε := hdist
      have hpos' : 0 < ⟪a x', b y⟫ := hw_pos x' y hx'f_false
      have hsub : ⟪a x, b y⟫ - ⟪a x', b y⟫ = ⟪a x - a x', b y⟫ := (inner_sub_left _ _ _).symm
      linarith [(abs_le.1 hdiff).1]
    -- Step C: Lower-bound the sum of `M x y * ⟪a x, b y⟫` over non-bad pairs.
    have hpt : ∀ x y,
        (if isBad x y then (0 : ℝ) else M x y * ⟪a x, b y⟫) ≥
          (if f x y = false then μ * ⟪a x, b y⟫ ^ 2 else 0) -
            (if f x y = true then ε * max 0 (M x y) else 0) := by
      intro x y
      by_cases hbad : isBad x y
      · have hft : f x y = true := by
          have hmem : y ∈ badY (color x) := hbad
          exact (mem_filter.1 hmem).2 x (mem_filter.2 ⟨mem_univ _, rfl⟩)
        simp only [hbad, ↓reduceIte, hft, Bool.true_eq_false, zero_sub]
        have : 0 ≤ ε * max 0 (M x y) := mul_nonneg hε.le (le_max_left _ _)
        linarith
      · cases hf : f x y
        · simp only [hbad, ↓reduceIte, Bool.false_eq_true, sub_zero]
          have hw0 : 0 < ⟪a x, b y⟫ := hw_pos x y hf
          have hw1 : ⟪a x, b y⟫ ≤ 1 := (abs_le.1 (hw_abs x y)).2
          have hsq_le : ⟪a x, b y⟫ ^ 2 ≤ ⟪a x, b y⟫ := by
            simpa only [sq] using mul_le_of_le_one_right hw0.le hw1
          have h1 : μ * ⟪a x, b y⟫ ^ 2 ≤ μ * ⟪a x, b y⟫ :=
            mul_le_mul_of_nonneg_left hsq_le hμ
          have h2 : μ * ⟪a x, b y⟫ ≤ M x y * ⟪a x, b y⟫ :=
            mul_le_mul_of_nonneg_right (hfalse x y hf) hw0.le
          exact h1.trans h2
        · simp only [hbad, ↓reduceIte, Bool.true_eq_false, zero_sub]
          have hw_neg' : ⟪a x, b y⟫ < 0 := hw_neg x y hf
          have hw_ge : -ε ≤ ⟪a x, b y⟫ := hw_good_true x y hf hbad
          by_cases hM : 0 ≤ M x y
          · rw [max_eq_right hM]
            calc -(ε * M x y) = M x y * (-ε) := by ring
              _ ≤ M x y * ⟪a x, b y⟫ := mul_le_mul_of_nonneg_left hw_ge hM
          · rw [max_eq_left (le_of_not_ge hM), mul_zero, neg_zero]
            exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hM) hw_neg'.le
    have hEcard_eq : (∑ x : X, ∑ y : Y, if f x y = true then (1 : ℝ) else 0) = (Ecard : ℝ) := by
      rw [← Fintype.sum_prod_type']
      rw [sum_boole]
    have hfalse_sq_lb : (Fintype.card Y : ℝ) * (μ / R) - μ * (Ecard : ℝ) ≤
        ∑ x : X, ∑ y : Y, if f x y = false then μ * ⟪a x, b y⟫ ^ 2 else 0 := by
      have htotal : (Fintype.card Y : ℝ) * (μ / R) ≤ ∑ x : X, ∑ y : Y, μ * ⟪a x, b y⟫ ^ 2 := by
        rw [sum_comm]
        calc (Fintype.card Y : ℝ) * (μ / R)
            = ∑ _y : Y, μ * (1 / R) := by
              rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div]
          _ ≤ ∑ y : Y, μ * ∑ x : X, ⟪a x, b y⟫ ^ 2 :=
              sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hspread y) hμ
          _ = ∑ y : Y, ∑ x : X, μ * ⟪a x, b y⟫ ^ 2 :=
              sum_congr rfl fun y _ => mul_sum _ _ _
      have htrue_ub : (∑ x : X, ∑ y : Y, if f x y = true then μ * ⟪a x, b y⟫ ^ 2 else 0) ≤
          μ * (Ecard : ℝ) := by
        calc (∑ x : X, ∑ y : Y, if f x y = true then μ * ⟪a x, b y⟫ ^ 2 else 0)
            ≤ ∑ x : X, ∑ y : Y, if f x y = true then μ * 1 else 0 := by
              refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
              split_ifs
              · exact mul_le_mul_of_nonneg_left ((sq_le_one_iff_abs_le_one _).2 (hw_abs x y)) hμ
              · exact le_rfl
          _ = μ * ∑ x : X, ∑ y : Y, if f x y = true then (1 : ℝ) else 0 := by
              rw [mul_sum]
              refine sum_congr rfl fun x _ => ?_
              rw [mul_sum]
              refine sum_congr rfl fun y _ => ?_
              split_ifs <;> ring
          _ = μ * (Ecard : ℝ) := by rw [hEcard_eq]
      have hsplit : (∑ x : X, ∑ y : Y, μ * ⟪a x, b y⟫ ^ 2) =
          (∑ x : X, ∑ y : Y, if f x y = false then μ * ⟪a x, b y⟫ ^ 2 else 0) +
            (∑ x : X, ∑ y : Y, if f x y = true then μ * ⟪a x, b y⟫ ^ 2 else 0) := by
        simp only [← sum_add_distrib]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        cases f x y <;> simp
      linarith
    have hnonbad_lb : (Fintype.card Y : ℝ) * (μ / R) - μ * (Ecard : ℝ) - ε * Spos ≤
        ∑ x : X, ∑ y : Y, if isBad x y then (0 : ℝ) else M x y * ⟪a x, b y⟫ := by
      have hsum_pt := sum_le_sum fun x (_ : x ∈ univ) =>
        sum_le_sum fun y (_ : y ∈ univ) => (hpt x y)
      simp only [sum_sub_distrib] at hsum_pt
      have hSpos_eq : (∑ x : X, ∑ y : Y, if f x y = true then ε * max 0 (M x y) else 0) =
          ε * Spos := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
      rw [hSpos_eq] at hsum_pt
      linarith
    have hbad_fiber : ∀ F : X → Y → ℝ,
        (∑ j : Fin r → Fin m₀, ∑ x ∈ cellX j, ∑ y ∈ badY j, F x y) =
          ∑ x : X, ∑ y : Y, if isBad x y then F x y else 0 := by
      intro F
      have hfib : ∀ j : Fin r → Fin m₀,
          (∑ x ∈ cellX j, ∑ y ∈ badY j, F x y) =
            ∑ x ∈ cellX j, ∑ y : Y, if isBad x y then F x y else 0 := by
        intro j
        refine sum_congr rfl fun x hx => ?_
        have hcj : color x = j := (mem_filter.1 hx).2
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext y
        simp only [isBad, hcj, mem_filter, mem_univ, true_and]
      simp_rw [hfib]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
    -- Step D: Decompose total sum = non-bad sum + bad-rectangle sum.
    have htotal_split : (∑ x : X, ∑ y : Y, M x y * ⟪a x, b y⟫) =
        (∑ x : X, ∑ y : Y, if isBad x y then (0 : ℝ) else M x y * ⟪a x, b y⟫) +
          ∑ j : Fin r → Fin m₀, ∑ x ∈ cellX j, ∑ y ∈ badY j, M x y * ⟪a x, b y⟫ := by
      rw [hbad_fiber (fun x y => M x y * ⟪a x, b y⟫)]
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    -- Step E: Upper bound total sum and bad-rectangle sum via `abs_sum_rect_inner_le`.
    have htotal_ub : ∑ x : X, ∑ y : Y, M x y * ⟪a x, b y⟫ ≤
        lam * √((Fintype.card X : ℝ) * Fintype.card Y) := by
      have h1 := (le_abs_self _).trans (abs_sum_rect_inner_le M hlam hspec a b ha hb univ univ)
      simp only [card_univ] at h1
      rwa [Real.sqrt_mul hm.le, ← mul_assoc]
    have hbad_card_sum : (∑ j : Fin r → Fin m₀, ((cellX j).card : ℝ) * (badY j).card) ≤
        (Ecard : ℝ) := by
      have hbad_le : ∑ j : Fin r → Fin m₀, ∑ x ∈ cellX j, ∑ y ∈ badY j, (1 : ℝ) ≤
          ∑ x : X, ∑ y : Y, if f x y = true then (1 : ℝ) else 0 := by
        rw [hbad_fiber (fun _ _ => (1 : ℝ))]
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        by_cases hbad : isBad x y
        · have hft : f x y = true :=
            (mem_filter.1 hbad).2 x (mem_filter.2 ⟨mem_univ _, rfl⟩)
          simp only [hbad, hft, ↓reduceIte, le_rfl]
        · simp only [hbad, ↓reduceIte]
          split_ifs <;> norm_num
      have hlhs : (∑ j : Fin r → Fin m₀, ((cellX j).card : ℝ) * (badY j).card) =
          ∑ j : Fin r → Fin m₀, ∑ x ∈ cellX j, ∑ y ∈ badY j, (1 : ℝ) := by
        refine sum_congr rfl fun j _ => ?_
        simp only [sum_const, nsmul_eq_mul, mul_one]
      rw [hlhs, ← hEcard_eq]
      exact hbad_le
    have hbad_ub : -(∑ j : Fin r → Fin m₀, ∑ x ∈ cellX j, ∑ y ∈ badY j, M x y * ⟪a x, b y⟫) ≤
        lam * √((m₀ : ℝ) ^ d * (Ecard : ℝ)) := by
      have h1 : -(∑ j : Fin r → Fin m₀, ∑ x ∈ cellX j, ∑ y ∈ badY j, M x y * ⟪a x, b y⟫) ≤
          ∑ j : Fin r → Fin m₀, |∑ x ∈ cellX j, ∑ y ∈ badY j, M x y * ⟪a x, b y⟫| := by
        calc -(∑ j, ∑ x ∈ cellX j, ∑ y ∈ badY j, M x y * ⟪a x, b y⟫)
            ≤ |∑ j, ∑ x ∈ cellX j, ∑ y ∈ badY j, M x y * ⟪a x, b y⟫| := neg_le_abs _
          _ ≤ ∑ j, |∑ x ∈ cellX j, ∑ y ∈ badY j, M x y * ⟪a x, b y⟫| := abs_sum_le_sum_abs _ _
      have h2 : (∑ j : Fin r → Fin m₀, |∑ x ∈ cellX j, ∑ y ∈ badY j, M x y * ⟪a x, b y⟫|) ≤
          lam * ∑ j : Fin r → Fin m₀, √(((cellX j).card : ℝ) * (badY j).card) := by
        calc (∑ j : Fin r → Fin m₀, |∑ x ∈ cellX j, ∑ y ∈ badY j, M x y * ⟪a x, b y⟫|)
            ≤ ∑ j, lam * √((cellX j).card : ℝ) * √((badY j).card : ℝ) :=
              sum_le_sum fun j _ => abs_sum_rect_inner_le M hlam hspec a b ha hb _ _
          _ = lam * ∑ j, √(((cellX j).card : ℝ) * (badY j).card) := by
              rw [mul_sum]
              refine sum_congr rfl fun j _ => ?_
              rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_assoc]
      have hcs : (∑ j : Fin r → Fin m₀, √(((cellX j).card : ℝ) * (badY j).card)) ≤
          √((m₀ : ℝ) ^ r * ∑ j : Fin r → Fin m₀, ((cellX j).card : ℝ) * (badY j).card) := by
        have haux := Real.sum_sqrt_mul_sqrt_le (univ : Finset (Fin r → Fin m₀))
          (f := fun _ => (1 : ℝ)) (g := fun j => ((cellX j).card : ℝ) * (badY j).card)
          (fun _ => zero_le_one) (fun _ => by positivity)
        simp only [Real.sqrt_one, one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one,
          Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at haux
        rwa [Real.sqrt_mul (by positivity)]
      have hpow_le : (m₀ : ℝ) ^ r ≤ (m₀ : ℝ) ^ d := by
        have hm₀1 : (1 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀_pos
        exact pow_le_pow_right₀ hm₀1 hr_le
      have h3 : √((m₀ : ℝ) ^ r * ∑ j : Fin r → Fin m₀, ((cellX j).card : ℝ) * (badY j).card) ≤
          √((m₀ : ℝ) ^ d * (Ecard : ℝ)) := by
        apply Real.sqrt_le_sqrt
        exact mul_le_mul hpow_le hbad_card_sum
          (sum_nonneg fun _ _ => by positivity) (by positivity)
      calc -(∑ j : Fin r → Fin m₀, ∑ x ∈ cellX j, ∑ y ∈ badY j, M x y * ⟪a x, b y⟫)
          ≤ lam * ∑ j : Fin r → Fin m₀, √(((cellX j).card : ℝ) * (badY j).card) := h1.trans h2
        _ ≤ lam * √((m₀ : ℝ) ^ d * (Ecard : ℝ)) :=
            mul_le_mul_of_nonneg_left (hcs.trans h3) hlam
    -- Step F: Combine and clear `R`.
    have hcomb : (Fintype.card Y : ℝ) * μ / R ≤ K := by
      have : (Fintype.card Y : ℝ) * (μ / R) = (Fintype.card Y : ℝ) * μ / R := by ring
      linarith [hnonbad_lb, htotal_split, htotal_ub, hbad_ub]
    linarith [(div_le_iff₀ hR0).1 hcomb]
  exact mul_card_mul_card_le_of_forall_pos (Y := Y) hK0 key

open scoped Matrix.Norms.L2Operator in
/-- **One-sided sparse Forster sign-rank bound (`L2Operator` spectral-norm form).** -/
theorem oneSided_sparse_forster_l2_opNorm {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y → Bool) (M : Matrix X Y ℝ) {μ ε : ℝ} (hμ : 0 ≤ μ) (hε : 0 < ε)
    (hfalse : ∀ x y, f x y = false → μ ≤ M x y) :
    μ * (Fintype.card X : ℝ) * Fintype.card Y ≤
      (signRank f : ℝ) *
        (‖M‖ * √(Fintype.card X * Fintype.card Y) +
          ε * (∑ x : X, ∑ y : Y, if f x y = true then max 0 (M x y) else 0) +
          ‖M‖ * √(((Nat.ceil (2 * √(signRank f : ℝ) / ε) + 1 : ℕ) : ℝ) ^ signRank f *
            (#{p : X × Y | f p.1 p.2 = true} : ℝ)) +
          μ * (#{p : X × Y | f p.1 p.2 = true} : ℝ)) :=
  oneSided_sparse_forster_bound f M hμ hε hfalse (Matrix.abs_sum_mul_le_l2_opNorm M)

/-! ### Section 4: Spectral and `ℓ¹` Bounds for `tensorPow` -/

private theorem tensorPow_entry {α β : Type*} (W : Matrix α β ℝ) (k : ℕ)
    (x : Fin k → α) (y : Fin k → β) :
    tensorPow W k x y = ∏ i : Fin k, W (x i) (y i) :=
  rfl

/-- Submultiplicativity of the `ℓ²` row-sum-of-squares operator bound under `tensorPow`. -/
theorem tensorPow_sum_mulVec_sq_le {α β : Type*} [Fintype α] [Fintype β]
    (W : Matrix α β ℝ) {lam : ℝ}
    (hW : ∀ q : β → ℝ, ∑ x : α, (W *ᵥ q) x ^ 2 ≤ lam ^ 2 * ∑ y : β, q y ^ 2) :
    ∀ (k : ℕ) (q : (Fin k → β) → ℝ),
      ∑ x : Fin k → α, (tensorPow W k *ᵥ q) x ^ 2 ≤
        (lam ^ k) ^ 2 * ∑ y : Fin k → β, q y ^ 2 := by
  intro k
  induction k with
  | zero =>
    intro q
    simp only [pow_zero, one_pow, one_mul, Matrix.mulVec, dotProduct, tensorPow_entry,
      Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    rw [Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_unique]
  | succ k ih =>
    intro q
    let eA : (α × (Fin k → α)) ≃ (Fin (k + 1) → α) :=
      (Fin.consEquiv (fun _ : Fin (k + 1) => α))
    let eB : (β × (Fin k → β)) ≃ (Fin (k + 1) → β) :=
      (Fin.consEquiv (fun _ : Fin (k + 1) => β))
    have hmul : ∀ (a : α) (x : Fin k → α),
        (tensorPow W (k + 1) *ᵥ q) (Fin.cons a x) =
          (W *ᵥ fun b => (tensorPow W k *ᵥ fun y => q (Fin.cons b y)) x) a := by
      intro a x
      simp only [Matrix.mulVec, dotProduct, tensorPow_entry]
      rw [← Equiv.sum_comp eB, Fintype.sum_prod_type]
      refine sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun y _ => ?_
      have hprod : (∏ i : Fin (k + 1),
            W (Fin.cons (α := fun _ => α) a x i) (eB (b, y) i)) =
          W a b * ∏ i : Fin k, W (x i) (y i) := by
        rw [Fin.prod_univ_succ]
        simp only [eB, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
      rw [hprod]
      simp only [eB, Fin.consEquiv_apply]
      ring
    rw [← Equiv.sum_comp eA, Fintype.sum_prod_type]
    have hstep1 : (∑ a : α, ∑ x : Fin k → α, (tensorPow W (k + 1) *ᵥ q) (eA (a, x)) ^ 2) ≤
        lam ^ 2 * ∑ b : β, ∑ x : Fin k → α,
          (tensorPow W k *ᵥ fun y => q (Fin.cons b y)) x ^ 2 := by
      rw [sum_comm]
      calc (∑ x : Fin k → α, ∑ a : α, (tensorPow W (k + 1) *ᵥ q) (eA (a, x)) ^ 2)
          = ∑ x : Fin k → α, ∑ a : α,
              (W *ᵥ fun b => (tensorPow W k *ᵥ fun y => q (Fin.cons b y)) x) a ^ 2 :=
            sum_congr rfl fun x _ => sum_congr rfl fun a _ => by
              simp only [eA, Fin.consEquiv_apply, hmul]
        _ ≤ ∑ x : Fin k → α, lam ^ 2 * ∑ b : β,
              (tensorPow W k *ᵥ fun y => q (Fin.cons b y)) x ^ 2 :=
            sum_le_sum fun x _ => hW _
        _ = lam ^ 2 * ∑ x : Fin k → α, ∑ b : β,
              (tensorPow W k *ᵥ fun y => q (Fin.cons b y)) x ^ 2 := (mul_sum _ _ _).symm
        _ = lam ^ 2 * ∑ b : β, ∑ x : Fin k → α,
              (tensorPow W k *ᵥ fun y => q (Fin.cons b y)) x ^ 2 := by rw [sum_comm]
    have hstep2 : (∑ b : β, ∑ x : Fin k → α,
          (tensorPow W k *ᵥ fun y => q (Fin.cons b y)) x ^ 2) ≤
        (lam ^ k) ^ 2 * ∑ y : Fin (k + 1) → β, q y ^ 2 := by
      calc (∑ b : β, ∑ x : Fin k → α,
              (tensorPow W k *ᵥ fun y => q (Fin.cons b y)) x ^ 2)
          ≤ ∑ b : β, (lam ^ k) ^ 2 * ∑ y : Fin k → β, q (Fin.cons b y) ^ 2 :=
            sum_le_sum fun b _ => ih _
        _ = (lam ^ k) ^ 2 * ∑ b : β, ∑ y : Fin k → β, q (Fin.cons b y) ^ 2 := (mul_sum _ _ _).symm
        _ = (lam ^ k) ^ 2 * ∑ y : Fin (k + 1) → β, q y ^ 2 := by
            congr 1
            rw [← Equiv.sum_comp eB, Fintype.sum_prod_type]
            exact sum_congr rfl fun b _ => sum_congr rfl fun y _ => by
              simp only [eB, Fin.consEquiv_apply]
    calc (∑ a : α, ∑ x : Fin k → α, (tensorPow W (k + 1) *ᵥ q) (eA (a, x)) ^ 2)
        ≤ lam ^ 2 * ∑ b : β, ∑ x : Fin k → α,
            (tensorPow W k *ᵥ fun y => q (Fin.cons b y)) x ^ 2 := hstep1
      _ ≤ lam ^ 2 * ((lam ^ k) ^ 2 * ∑ y : Fin (k + 1) → β, q y ^ 2) :=
          mul_le_mul_of_nonneg_left hstep2 (sq_nonneg lam)
      _ = (lam ^ (k + 1)) ^ 2 * ∑ y : Fin (k + 1) → β, q y ^ 2 := by ring

/-- Bilinear spectral norm bound for `tensorPow W k` from the single-copy row-sum bound. -/
theorem tensorPow_abs_sum_mul_le {α β : Type*} [Fintype α] [Fintype β]
    (W : Matrix α β ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hW : ∀ q : β → ℝ, ∑ x : α, (W *ᵥ q) x ^ 2 ≤ lam ^ 2 * ∑ y : β, q y ^ 2)
    (k : ℕ) (p : (Fin k → α) → ℝ) (q : (Fin k → β) → ℝ) :
    |∑ x, ∑ y, p x * tensorPow W k x y * q y| ≤
      lam ^ k * √(∑ x, p x ^ 2) * √(∑ y, q y ^ 2) := by
  have h1 := Matrix.abs_sum_mul_le_sqrt_mul_sqrt (tensorPow W k) p q
  have h2 := tensorPow_sum_mulVec_sq_le W hW k q
  have h3 : √(∑ x, (tensorPow W k *ᵥ q) x ^ 2) ≤ lam ^ k * √(∑ y, q y ^ 2) := by
    calc √(∑ x, (tensorPow W k *ᵥ q) x ^ 2)
        ≤ √((lam ^ k) ^ 2 * ∑ y, q y ^ 2) := Real.sqrt_le_sqrt h2
      _ = √((lam ^ k) ^ 2) * √(∑ y, q y ^ 2) := Real.sqrt_mul (sq_nonneg _) _
      _ = lam ^ k * √(∑ y, q y ^ 2) := by rw [Real.sqrt_sq (pow_nonneg hlam k)]
  calc |∑ x, ∑ y, p x * tensorPow W k x y * q y|
      ≤ √(∑ x, p x ^ 2) * √(∑ x, (tensorPow W k *ᵥ q) x ^ 2) := h1
    _ ≤ √(∑ x, p x ^ 2) * (lam ^ k * √(∑ y, q y ^ 2)) :=
        mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
    _ = lam ^ k * √(∑ x, p x ^ 2) * √(∑ y, q y ^ 2) := by ring

/-- Entrywise `ℓ¹` norm of `tensorPow W k` equals the `k`-th power of the `ℓ¹` norm of `W`. -/
theorem tensorPow_sum_abs {α β : Type*} [Fintype α] [Fintype β]
    (W : Matrix α β ℝ) (k : ℕ) :
    (∑ x : Fin k → α, ∑ y : Fin k → β, |tensorPow W k x y|) =
      (∑ a : α, ∑ b : β, |W a b|) ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero, tensorPow_entry, Finset.univ_eq_empty, Finset.prod_empty, abs_one]
    rw [Fintype.sum_unique, Fintype.sum_unique]
  | succ k ih =>
    let eA : (α × (Fin k → α)) ≃ (Fin (k + 1) → α) :=
      (Fin.consEquiv (fun _ : Fin (k + 1) => α))
    let eB : (β × (Fin k → β)) ≃ (Fin (k + 1) → β) :=
      (Fin.consEquiv (fun _ : Fin (k + 1) => β))
    rw [← Equiv.sum_comp eA, Fintype.sum_prod_type]
    have hsplit : ∀ (a : α) (x : Fin k → α),
        (∑ y : Fin (k + 1) → β, |tensorPow W (k + 1) (eA (a, x)) y|) =
          (∑ b : β, |W a b|) * ∑ y : Fin k → β, |tensorPow W k x y| := by
      intro a x
      rw [← Equiv.sum_comp eB, Fintype.sum_prod_type, Finset.sum_mul]
      refine sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun y _ => ?_
      simp only [tensorPow_entry, Fin.prod_univ_succ, eA, eB, Fin.consEquiv_apply, Fin.cons_zero,
        Fin.cons_succ, abs_mul]
    simp_rw [hsplit]
    calc (∑ a : α, ∑ x : Fin k → α, (∑ b : β, |W a b|) * ∑ y : Fin k → β, |tensorPow W k x y|)
        = (∑ a : α, ∑ b : β, |W a b|) * ∑ x : Fin k → α, ∑ y : Fin k → β, |tensorPow W k x y| := by
          rw [Finset.sum_mul]
          exact sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ a : α, ∑ b : β, |W a b|) ^ (k + 1) := by rw [ih, pow_succ']

/-! ### Section 5: `OR`-Composition and General Direct-Sum Theorem -/

/-- The `k`-fold `OR`-composition of a two-party Boolean function `f : X → Y → Bool`: outputs
`true` iff at least one of the `k` coordinates evaluates to `true`. -/
@[expose] def orCompose {X Y : Type*} (k : ℕ) (f : X → Y → Bool) :
    (Fin k → X) → (Fin k → Y) → Bool :=
  fun x y => decide (∃ i : Fin k, f (x i) (y i) = true)

theorem orCompose_eq_true_iff {X Y : Type*} {k : ℕ} {f : X → Y → Bool}
    {x : Fin k → X} {y : Fin k → Y} :
    orCompose k f x y = true ↔ ∃ i : Fin k, f (x i) (y i) = true := by
  simp only [orCompose, decide_eq_true_eq]

theorem orCompose_eq_false_iff {X Y : Type*} {k : ℕ} {f : X → Y → Bool}
    {x : Fin k → X} {y : Fin k → Y} :
    orCompose k f x y = false ↔ ∀ i : Fin k, f (x i) (y i) = false := by
  simp only [orCompose, decide_eq_false_iff_not, not_exists, Bool.not_eq_true]

/-- Union bound on the number of `true` entries of `orCompose (k + 1) f`. -/
theorem card_orCompose_true_le {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) : ∀ k : ℕ,
      #{p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) | orCompose (k + 1) f p.1 p.2 = true} ≤
        (k + 1) * #{p : X × Y | f p.1 p.2 = true} * (Fintype.card X * Fintype.card Y) ^ k := by
  classical
  intro k
  induction k with
  | zero =>
    have hcard : #{p : (Fin 1 → X) × (Fin 1 → Y) | orCompose 1 f p.1 p.2 = true} =
        #{p : X × Y | f p.1 p.2 = true} := by
      refine Finset.card_bij (fun p _ => (p.1 0, p.2 0)) ?_ ?_ ?_
      · intro p hp
        simp only [mem_filter, mem_univ, true_and, orCompose_eq_true_iff, Fin.exists_fin_one] at hp
        exact mem_filter.2 ⟨mem_univ _, hp⟩
      · intro p₁ _ p₂ _ h
        ext i
        · rw [Fin.eq_zero i]; exact congrArg Prod.fst h
        · rw [Fin.eq_zero i]; exact congrArg Prod.snd h
      · intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp
        refine ⟨(fun _ => p.1, fun _ => p.2), ?_, rfl⟩
        simp only [mem_filter, mem_univ, true_and, orCompose_eq_true_iff, Fin.exists_fin_one, hp]
    rw [hcard, pow_zero, mul_one, zero_add, one_mul]
  | succ k ih =>
    let eX : (X × (Fin (k + 1) → X)) ≃ (Fin (k + 2) → X) :=
      Fin.consEquiv (fun _ : Fin (k + 2) => X)
    let eY : (Y × (Fin (k + 1) → Y)) ≃ (Fin (k + 2) → Y) :=
      Fin.consEquiv (fun _ : Fin (k + 2) => Y)
    let e : ((X × Y) × ((Fin (k + 1) → X) × (Fin (k + 1) → Y))) ≃
        ((Fin (k + 2) → X) × (Fin (k + 2) → Y)) :=
      { toFun := fun q => (eX (q.1.1, q.2.1), eY (q.1.2, q.2.2))
        invFun := fun p => ((p.1 0, p.2 0), (Fin.tail p.1, Fin.tail p.2))
        left_inv := fun ⟨⟨a, b⟩, ⟨x, y⟩⟩ => by
          ext <;> simp [eX, eY, Fin.tail]
        right_inv := fun ⟨x, y⟩ => by
          ext i <;> refine Fin.cases ?_ ?_ i <;> simp [eX, eY, Fin.tail] }
    have hor : ∀ q : (X × Y) × ((Fin (k + 1) → X) × (Fin (k + 1) → Y)),
        orCompose (k + 2) f (e q).1 (e q).2 = true ↔
          f q.1.1 q.1.2 = true ∨ orCompose (k + 1) f q.2.1 q.2.2 = true := by
      intro ⟨⟨a, b⟩, ⟨x, y⟩⟩
      simp only [e, eX, eY, orCompose_eq_true_iff, Equiv.coe_fn_mk, Fin.consEquiv_apply,
        Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
    set S₁ : Finset ((X × Y) × ((Fin (k + 1) → X) × (Fin (k + 1) → Y))) :=
      (univ.filter fun ab : X × Y => f ab.1 ab.2 = true) ×ˢ univ
    set S₂ : Finset ((X × Y) × ((Fin (k + 1) → X) × (Fin (k + 1) → Y))) :=
      univ ×ˢ (univ.filter fun xy : (Fin (k + 1) → X) × (Fin (k + 1) → Y) =>
        orCompose (k + 1) f xy.1 xy.2 = true)
    have hbij : #{p : (Fin (k + 2) → X) × (Fin (k + 2) → Y) |
          orCompose (k + 2) f p.1 p.2 = true} = #(S₁ ∪ S₂) := by
      refine Finset.card_bij (fun p _ => e.symm p) ?_ ?_ ?_
      · intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp
        have h' : orCompose (k + 2) f (e (e.symm p)).1 (e (e.symm p)).2 = true := by
          simpa only [Equiv.apply_symm_apply] using hp
        rw [hor] at h'
        rcases h' with h1 | h2
        · exact mem_union_left _ (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h1⟩, mem_univ _⟩)
        · exact mem_union_right _ (mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, h2⟩⟩)
      · intro p₁ _ p₂ _ h
        exact e.symm.injective h
      · intro q hq
        refine ⟨e q, ?_, e.symm_apply_apply q⟩
        simp only [mem_filter, mem_univ, true_and, hor]
        rcases mem_union.1 hq with h1 | h2
        · exact Or.inl (mem_filter.1 (mem_product.1 h1).1).2
        · exact Or.inr (mem_filter.1 (mem_product.1 h2).2).2
    have hS1 : S₁.card = #{p : X × Y | f p.1 p.2 = true} *
        (Fintype.card X * Fintype.card Y) ^ (k + 1) := by
      simp only [S₁, card_product, card_univ, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fin, mul_pow]
    have hS2 : S₂.card = (Fintype.card X * Fintype.card Y) *
        #{p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) | orCompose (k + 1) f p.1 p.2 = true} := by
      simp only [S₂, card_product, card_univ, Fintype.card_prod]
    calc #{p : (Fin (k + 2) → X) × (Fin (k + 2) → Y) | orCompose (k + 2) f p.1 p.2 = true}
        = #(S₁ ∪ S₂) := hbij
      _ ≤ S₁.card + S₂.card := card_union_le S₁ S₂
      _ ≤ #{p : X × Y | f p.1 p.2 = true} * (Fintype.card X * Fintype.card Y) ^ (k + 1) +
            (Fintype.card X * Fintype.card Y) *
              ((k + 1) * #{p : X × Y | f p.1 p.2 = true} *
                (Fintype.card X * Fintype.card Y) ^ k) := by
          rw [hS1, hS2]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _
      _ = (k + 2) * #{p : X × Y | f p.1 p.2 = true} *
            (Fintype.card X * Fintype.card Y) ^ (k + 1) := by
          rw [pow_succ']
          ring

/-- **General direct-sum theorem for `signRank (orCompose k f)` via the one-sided sparse Forster
bound.**
Given a base function `f : X → Y → Bool` with sparse `true`-density
`p₀ = #{p | f p.1 p.2 = true} / (|X| * |Y|)` and a single-copy real matrix `W : Matrix X Y ℝ`
having row-sum spectral bound `lam > 0`, false-entry lower bound `μ ≥ 0`, and normalized `ℓ¹` mass
`∑ |W| ≤ L * √(|X| * |Y|)`, let `α = μ * √(|X| * |Y|) / lam`. For any `k ≥ 1`, whenever `p₀` is
small enough that both the covering-number error and the sparse-mass error are at most `1` for all
dimensions `d` with `4 d < α ^ k`, we have `α ^ k ≤ 4 * signRank (orCompose k f)`. -/
theorem oneSided_directSum_orCompose {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (f : X → Y → Bool) (W : Matrix X Y ℝ)
    {μ lam L : ℝ} (hμ : 0 ≤ μ) (hlam : 0 < lam) (hL : 0 < L)
    (hW_spec : ∀ q : Y → ℝ, ∑ x : X, (W *ᵥ q) x ^ 2 ≤ lam ^ 2 * ∑ y : Y, q y ^ 2)
    (hW_false : ∀ x y, f x y = false → μ ≤ W x y)
    (hW_l1 : ∑ x : X, ∑ y : Y, |W x y| ≤ L * √((Fintype.card X : ℝ) * Fintype.card Y))
    {k : ℕ} (hk : 1 ≤ k)
    (hsparse_cov : ∀ d : ℕ,
      4 * (d : ℝ) < (μ * √((Fintype.card X : ℝ) * Fintype.card Y) / lam) ^ k →
      ((Nat.ceil (2 * √(d : ℝ) / (lam / L) ^ k) + 1 : ℕ) : ℝ) ^ d *
        ((k : ℝ) * ((#{p : X × Y | f p.1 p.2 = true} : ℝ) /
          ((Fintype.card X : ℝ) * Fintype.card Y))) ≤ 1)
    (hsparse_mass :
      (μ * √((Fintype.card X : ℝ) * Fintype.card Y) / lam) ^ k *
        ((k : ℝ) * ((#{p : X × Y | f p.1 p.2 = true} : ℝ) /
          ((Fintype.card X : ℝ) * Fintype.card Y))) ≤ 1) :
    (μ * √((Fintype.card X : ℝ) * Fintype.card Y) / lam) ^ k ≤
      4 * (signRank (orCompose k f) : ℝ) := by
  classical
  set d := signRank (orCompose k f)
  set N : ℝ := (Fintype.card X : ℝ) * Fintype.card Y
  have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have hYpos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  have hNpos : 0 < N := mul_pos hXpos hYpos
  set α : ℝ := μ * √N / lam
  set p₀ : ℝ := (#{p : X × Y | f p.1 p.2 = true} : ℝ) / N
  have hp₀_nonneg : 0 ≤ p₀ := by positivity
  by_contra hlt
  push Not at hlt
  have hcov : ((Nat.ceil (2 * √(d : ℝ) / (lam / L) ^ k) + 1 : ℕ) : ℝ) ^ d *
      ((k : ℝ) * p₀) ≤ 1 := hsparse_cov d hlt
  have hε_pos : 0 < (lam / L) ^ k := pow_pos (div_pos hlam hL) k
  have hforster := oneSided_sparse_forster_bound (orCompose k f) (tensorPow W k)
    (μ := μ ^ k) (lam := lam ^ k) (ε := (lam / L) ^ k)
    (pow_nonneg hμ k) hε_pos
    (fun x y hxy => by
      rw [tensorPow_entry]
      rw [orCompose_eq_false_iff] at hxy
      calc μ ^ k = ∏ _i : Fin k, μ := by rw [prod_const, card_univ, Fintype.card_fin]
        _ ≤ ∏ i : Fin k, W (x i) (y i) := by
            gcongr with i
            exact hW_false _ _ (hxy i))
    (tensorPow_abs_sum_mul_le W hlam.le hW_spec k)
  have hcard_prod : (Fintype.card (Fin k → X) : ℝ) * Fintype.card (Fin k → Y) = N ^ k := by
    simp only [N, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, mul_pow]
  have hsqrt_pow : √(N ^ k) = (√N) ^ k := by
    have hsq : ((√N) ^ k) ^ 2 = N ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hNpos.le]
    rw [← hsq, Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg N) k)]
  have hsqrt_card : √((Fintype.card (Fin k → X) : ℝ) * Fintype.card (Fin k → Y)) = (√N) ^ k := by
    rw [hcard_prod, hsqrt_pow]
  have hE_ub : (#{p : (Fin k → X) × (Fin k → Y) | orCompose k f p.1 p.2 = true} : ℝ) ≤
      (k : ℝ) * p₀ * N ^ k := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hnat := card_orCompose_true_le f k'
    have hcast : (#{p : (Fin (k' + 1) → X) × (Fin (k' + 1) → Y) |
          orCompose (k' + 1) f p.1 p.2 = true} : ℝ) ≤
        ((k' + 1 : ℕ) : ℝ) * (#{p : X × Y | f p.1 p.2 = true} : ℝ) * N ^ k' := by
      have h := (Nat.cast_le (α := ℝ)).2 hnat
      simpa only [N, Nat.cast_mul, Nat.cast_pow] using h
    have hpow : N ^ (k' + 1) = N ^ k' * N := pow_succ N k'
    calc (#{p : (Fin (k' + 1) → X) × (Fin (k' + 1) → Y) |
            orCompose (k' + 1) f p.1 p.2 = true} : ℝ)
        ≤ ((k' + 1 : ℕ) : ℝ) * (#{p : X × Y | f p.1 p.2 = true} : ℝ) * N ^ k' := hcast
      _ = ((k' + 1 : ℕ) : ℝ) * p₀ * N ^ (k' + 1) := by
          simp only [p₀, hpow]
          rw [mul_assoc ((k' + 1 : ℕ) : ℝ) (_ / N), mul_comm (N ^ k') N, ← mul_assoc (_ / N),
            div_mul_cancel₀ _ hNpos.ne', ← mul_assoc]
  have hSpos_ub : (lam / L) ^ k *
        (∑ x : Fin k → X, ∑ y : Fin k → Y,
          if orCompose k f x y = true then max 0 (tensorPow W k x y) else 0) ≤
      lam ^ k * (√N) ^ k := by
    have h1 : (∑ x : Fin k → X, ∑ y : Fin k → Y,
          if orCompose k f x y = true then max 0 (tensorPow W k x y) else 0) ≤
        ∑ x : Fin k → X, ∑ y : Fin k → Y, |tensorPow W k x y| := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      split_ifs
      · exact max_le (abs_nonneg _) (le_abs_self _)
      · exact abs_nonneg _
    have h2 : (∑ x : Fin k → X, ∑ y : Fin k → Y, |tensorPow W k x y|) ≤ L ^ k * (√N) ^ k := by
      rw [tensorPow_sum_abs, ← mul_pow]
      exact pow_le_pow_left₀ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) hW_l1 k
    calc (lam / L) ^ k *
          (∑ x : Fin k → X, ∑ y : Fin k → Y,
            if orCompose k f x y = true then max 0 (tensorPow W k x y) else 0)
        ≤ (lam / L) ^ k * (L ^ k * (√N) ^ k) := mul_le_mul_of_nonneg_left (h1.trans h2) hε_pos.le
      _ = lam ^ k * (√N) ^ k := by
          rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_pos hL k).ne']
  have hBad_ub : lam ^ k *
        √(((Nat.ceil (2 * √(d : ℝ) / (lam / L) ^ k) + 1 : ℕ) : ℝ) ^ d *
          (#{p : (Fin k → X) × (Fin k → Y) | orCompose k f p.1 p.2 = true} : ℝ)) ≤
      lam ^ k * (√N) ^ k := by
    set m₀ : ℝ := ((Nat.ceil (2 * √(d : ℝ) / (lam / L) ^ k) + 1 : ℕ) : ℝ)
    have hinside : m₀ ^ d *
          (#{p : (Fin k → X) × (Fin k → Y) | orCompose k f p.1 p.2 = true} : ℝ) ≤ N ^ k := by
      calc m₀ ^ d * (#{p : (Fin k → X) × (Fin k → Y) | orCompose k f p.1 p.2 = true} : ℝ)
          ≤ m₀ ^ d * ((k : ℝ) * p₀ * N ^ k) := mul_le_mul_of_nonneg_left hE_ub (by positivity)
        _ = (m₀ ^ d * ((k : ℝ) * p₀)) * N ^ k := by ring
        _ ≤ 1 * N ^ k := mul_le_mul_of_nonneg_right hcov (pow_nonneg hNpos.le k)
        _ = N ^ k := one_mul _
    calc lam ^ k * √(m₀ ^ d *
            (#{p : (Fin k → X) × (Fin k → Y) | orCompose k f p.1 p.2 = true} : ℝ))
        ≤ lam ^ k * √(N ^ k) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hinside) (pow_nonneg hlam.le k)
      _ = lam ^ k * (√N) ^ k := by rw [hsqrt_pow]
  have hNk : N ^ k = (√N) ^ k * (√N) ^ k := by
    rw [← mul_pow, Real.mul_self_sqrt hNpos.le]
  have hμ_eq : μ ^ k * (√N) ^ k = α ^ k * lam ^ k := by
    simp only [α, div_pow, mul_pow, div_mul_cancel₀ _ (pow_pos hlam k).ne']
  have hMass_ub : μ ^ k *
        (#{p : (Fin k → X) × (Fin k → Y) | orCompose k f p.1 p.2 = true} : ℝ) ≤
      lam ^ k * (√N) ^ k := by
    calc μ ^ k * (#{p : (Fin k → X) × (Fin k → Y) | orCompose k f p.1 p.2 = true} : ℝ)
        ≤ μ ^ k * ((k : ℝ) * p₀ * N ^ k) := mul_le_mul_of_nonneg_left hE_ub (pow_nonneg hμ k)
      _ = (μ ^ k * (√N) ^ k) * ((k : ℝ) * p₀) * (√N) ^ k := by rw [hNk]; ring
      _ = (α ^ k * ((k : ℝ) * p₀)) * (lam ^ k * (√N) ^ k) := by rw [hμ_eq]; ring
      _ ≤ 1 * (lam ^ k * (√N) ^ k) := mul_le_mul_of_nonneg_right hsparse_mass (by positivity)
      _ = lam ^ k * (√N) ^ k := one_mul _
  have hscale_pos : 0 < lam ^ k * (√N) ^ k :=
    mul_pos (pow_pos hlam k) (pow_pos (Real.sqrt_pos.2 hNpos) k)
  have hlhs_eq : μ ^ k * (Fintype.card (Fin k → X) : ℝ) * Fintype.card (Fin k → Y) =
      α ^ k * (lam ^ k * (√N) ^ k) := by
    rw [mul_assoc, hcard_prod, hNk, ← mul_assoc, hμ_eq]
    ring
  rw [hlhs_eq, hsqrt_card] at hforster
  have hfinal : α ^ k * (lam ^ k * (√N) ^ k) ≤ (4 * (d : ℝ)) * (lam ^ k * (√N) ^ k) := by
    have hsum4 : lam ^ k * (√N) ^ k +
          (lam / L) ^ k * (∑ x : Fin k → X, ∑ y : Fin k → Y,
            if orCompose k f x y = true then max 0 (tensorPow W k x y) else 0) +
          lam ^ k * √(((Nat.ceil (2 * √(d : ℝ) / (lam / L) ^ k) + 1 : ℕ) : ℝ) ^ d *
            (#{p : (Fin k → X) × (Fin k → Y) | orCompose k f p.1 p.2 = true} : ℝ)) +
          μ ^ k * (#{p : (Fin k → X) × (Fin k → Y) | orCompose k f p.1 p.2 = true} : ℝ) ≤
        4 * (lam ^ k * (√N) ^ k) := by linarith
    calc α ^ k * (lam ^ k * (√N) ^ k)
        ≤ (d : ℝ) * (4 * (lam ^ k * (√N) ^ k)) :=
          hforster.trans (mul_le_mul_of_nonneg_left hsum4 (Nat.cast_nonneg d))
      _ = (4 * (d : ℝ)) * (lam ^ k * (√N) ^ k) := by ring
  have hle : α ^ k ≤ 4 * (d : ℝ) := le_of_mul_le_mul_right hfinal hscale_pos
  linarith

/-! ### Section 6: Explicit `OR` of Equality Tests and Exponential Separation -/

/-- The `OR` of `k` Equality tests over the alphabet `Fin m`: `orEq k m x y = true` iff
`∃ i : Fin k, x i = y i`. -/
@[expose] def orEq (k m : ℕ) : (Fin k → Fin m) → (Fin k → Fin m) → Bool :=
  orCompose k (equality (X := Fin m))

/-- Explicit doubly-exponential alphabet size `6 ^ ((k + 2) * 2 ^ k)` guaranteeing the exponential
sign-rank lower bound for `orEq k m`. -/
@[expose] def orEqAlphabet (k : ℕ) : ℕ :=
  6 ^ ((k + 2) * 2 ^ k)

/-- The involutory Householder reflection `(2 / m) J_m - I_m` on `Fin m`: orthogonal (`‖W‖ = 1`),
uniformly equal to `2 / m` off the diagonal (`equality = false`), and `ℓ¹` mass at most `3 m`. -/
private noncomputable def oneSidedReflection (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun x y => if x = y then 2 / (m : ℝ) - 1 else 2 / (m : ℝ)

private theorem oneSidedReflection_sum_mulVec_sq {m : ℕ} (hm : 1 ≤ m) (q : Fin m → ℝ) :
    ∑ x : Fin m, (oneSidedReflection m *ᵥ q) x ^ 2 = ∑ y : Fin m, q y ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  set S : ℝ := ∑ y : Fin m, q y
  have hmv : ∀ x : Fin m, (oneSidedReflection m *ᵥ q) x = (2 / (m : ℝ)) * S - q x := by
    intro x
    simp only [Matrix.mulVec, dotProduct, oneSidedReflection, Matrix.of_apply]
    have hsplit : (∑ y : Fin m, (if x = y then 2 / (m : ℝ) - 1 else 2 / (m : ℝ)) * q y) =
        ∑ y : Fin m, ((2 / (m : ℝ)) * q y - if x = y then q y else 0) :=
      sum_congr rfl fun y _ => by split_ifs <;> ring
    rw [hsplit, sum_sub_distrib, ← mul_sum]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte]
    rfl
  simp_rw [hmv]
  have hexp : ∀ x : Fin m, ((2 / (m : ℝ)) * S - q x) ^ 2 =
      (2 / (m : ℝ)) ^ 2 * S ^ 2 - (4 / (m : ℝ)) * S * q x + q x ^ 2 := fun x => by ring
  simp_rw [hexp]
  rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum]
  have hcancel : (m : ℝ) * ((2 / (m : ℝ)) ^ 2 * S ^ 2) - (4 / (m : ℝ)) * S * S = 0 := by
    have hm4 : (m : ℝ) * (2 / (m : ℝ)) ^ 2 = 4 / (m : ℝ) := by
      rw [div_pow, sq (m : ℝ), ← div_div, mul_div_cancel₀ _ hm_pos.ne']
      norm_num
    rw [← mul_assoc, hm4]
    ring
  linarith

private theorem oneSidedReflection_sum_abs_le {m : ℕ} (hm : 2 ≤ m) :
    ∑ x : Fin m, ∑ y : Fin m, |oneSidedReflection m x y| ≤ 3 * (m : ℝ) := by
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hrow : ∀ x : Fin m, ∑ y : Fin m, |oneSidedReflection m x y| ≤ 3 := by
    intro x
    have hterm : ∀ y : Fin m, |oneSidedReflection m x y| =
        if x = y then 1 - 2 / (m : ℝ) else 2 / (m : ℝ) := by
      intro y
      simp only [oneSidedReflection, Matrix.of_apply]
      split_ifs
      · rw [abs_of_nonpos]
        · ring
        · rw [sub_nonpos, div_le_one hm_pos]; exact hm_ge2
      · exact abs_of_pos (div_pos two_pos hm_pos)
    simp_rw [hterm]
    have hsplit : (∑ y : Fin m, if x = y then 1 - 2 / (m : ℝ) else 2 / (m : ℝ)) =
        ∑ y : Fin m, ((2 / (m : ℝ)) + if x = y then 1 - 4 / (m : ℝ) else 0) :=
      sum_congr rfl fun y _ => by split_ifs <;> ring
    rw [hsplit, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte]
    have h1 : (m : ℝ) * (2 / (m : ℝ)) = 2 := mul_div_cancel₀ 2 hm_pos.ne'
    have h2 : 0 ≤ 4 / (m : ℝ) := by positivity
    linarith
  calc ∑ x : Fin m, ∑ y : Fin m, |oneSidedReflection m x y|
      ≤ ∑ _x : Fin m, (3 : ℝ) := sum_le_sum fun x _ => hrow x
    _ = 3 * (m : ℝ) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- **Exponential sign-rank lower bound for `orEq k m`:**
for every `k ≥ 1` and `m ≥ orEqAlphabet k = 6 ^ ((k + 2) * 2 ^ k)`,
`2 ^ k ≤ 4 * signRank (orEq k m)`. -/
theorem two_pow_le_four_mul_signRank_orEq {k m : ℕ} (hk : 1 ≤ k) (hm : orEqAlphabet k ≤ m) :
    2 ^ k ≤ 4 * signRank (orEq k m) := by
  have hm_ge6 : 6 ≤ m := by
    have h1 : 1 ≤ (k + 2) * 2 ^ k := Nat.mul_pos (by omega) (Nat.two_pow_pos k)
    have h2 : 6 ≤ 6 ^ ((k + 2) * 2 ^ k) := le_trans (by norm_num : 6 ≤ 6 ^ 1)
      (Nat.pow_le_pow_right (by norm_num) h1)
    exact h2.trans hm
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hcard_eq : #{p : Fin m × Fin m | equality p.1 p.2 = true} = m := by
    have hfilter : (univ.filter fun p : Fin m × Fin m => equality p.1 p.2 = true) =
        univ.image (fun x : Fin m => (x, x)) := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_univ, true_and, equality, decide_eq_true_eq, mem_image]
      constructor
      · intro hab; exact ⟨a, hab ▸ rfl⟩
      · rintro ⟨x, hx⟩; cases hx; rfl
    rw [hfilter, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), card_univ,
      Fintype.card_fin]
  have hsqrtN : √((Fintype.card (Fin m) : ℝ) * Fintype.card (Fin m)) = (m : ℝ) := by
    simp only [Fintype.card_fin]
    exact Real.sqrt_mul_self hm_pos.le
  have hα : (2 / (m : ℝ)) * √((Fintype.card (Fin m) : ℝ) * Fintype.card (Fin m)) / 1 = 2 := by
    rw [hsqrtN, div_one, div_mul_cancel₀ 2 hm_pos.ne']
  have hp₀ : (#{p : Fin m × Fin m | equality p.1 p.2 = true} : ℝ) /
      ((Fintype.card (Fin m) : ℝ) * Fintype.card (Fin m)) = 1 / (m : ℝ) := by
    rw [hcard_eq]
    simp only [Fintype.card_fin, ← div_div, div_self hm_pos.ne']
  have hbase := oneSided_directSum_orCompose (equality (X := Fin m)) (oneSidedReflection m)
    (μ := 2 / (m : ℝ)) (lam := 1) (L := 3)
    (by positivity) zero_lt_one (by norm_num)
    (fun q => by rw [one_pow, one_mul]; exact (oneSidedReflection_sum_mulVec_sq (by omega) q).le)
    (fun x y hxy => by
      simp only [equality, decide_eq_false_iff_not] at hxy
      simp only [oneSidedReflection, Matrix.of_apply, hxy, ↓reduceIte, le_rfl])
    (by rw [hsqrtN]; exact oneSidedReflection_sum_abs_le (by omega))
    hk
    (fun d hd => by
      rw [hα] at hd
      rw [hp₀]
      have hd_le : (d : ℝ) ≤ (2 : ℝ) ^ k := by linarith
      have hd_nat : d ≤ 2 ^ k := by exact_mod_cast hd_le
      have hsqrt_d : √(d : ℝ) ≤ (2 : ℝ) ^ k := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        calc √(d : ℝ) ≤ √((2 : ℝ) ^ k) := Real.sqrt_le_sqrt hd_le
          _ ≤ √(((2 : ℝ) ^ k) ^ 2) :=
              Real.sqrt_le_sqrt
                (by simpa only [sq] using le_mul_of_one_le_left (by positivity) h1)
          _ = (2 : ℝ) ^ k := Real.sqrt_sq (by positivity)
      have hceil_arg : 2 * √(d : ℝ) / ((1 : ℝ) / 3) ^ k ≤ 2 * (6 : ℝ) ^ k := by
        rw [one_div, inv_pow, div_inv_eq_mul]
        calc 2 * √(d : ℝ) * (3 : ℝ) ^ k
            ≤ 2 * (2 : ℝ) ^ k * (3 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsqrt_d zero_le_two) (by positivity)
          _ = 2 * (6 : ℝ) ^ k := by
              rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_pow]
              ring
      have hm₀_le : ((Nat.ceil (2 * √(d : ℝ) / ((1 : ℝ) / 3) ^ k) + 1 : ℕ) : ℝ) ≤
          (6 : ℝ) ^ (k + 1) := by
        have hceil_lt : (Nat.ceil (2 * √(d : ℝ) / ((1 : ℝ) / 3) ^ k) : ℝ) <
            2 * (6 : ℝ) ^ k + 1 := by
          have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * √(d : ℝ) / ((1 : ℝ) / 3) ^ k)
          linarith
        have h6k : (1 : ℝ) ≤ (6 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        push_cast
        rw [pow_succ]
        linarith
      have hpow_le : ((Nat.ceil (2 * √(d : ℝ) / ((1 : ℝ) / 3) ^ k) + 1 : ℕ) : ℝ) ^ d ≤
          (6 : ℝ) ^ ((k + 1) * 2 ^ k) := by
        calc ((Nat.ceil (2 * √(d : ℝ) / ((1 : ℝ) / 3) ^ k) + 1 : ℕ) : ℝ) ^ d
            ≤ ((6 : ℝ) ^ (k + 1)) ^ d := pow_le_pow_left₀ (by positivity) hm₀_le d
          _ = (6 : ℝ) ^ ((k + 1) * d) := (pow_mul (6 : ℝ) (k + 1) d).symm
          _ ≤ (6 : ℝ) ^ ((k + 1) * 2 ^ k) :=
              pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left (k + 1) hd_nat)
      have hk_le_6 : (k : ℝ) ≤ (6 : ℝ) ^ (2 ^ k) := by
        have h1 : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
        have h2 : 2 ^ k ≤ 6 ^ (2 ^ k) :=
          le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by norm_num) _)
        exact_mod_cast h1.trans h2
      have hprod_le_m : (6 : ℝ) ^ ((k + 1) * 2 ^ k) * (k : ℝ) ≤ (m : ℝ) := by
        calc (6 : ℝ) ^ ((k + 1) * 2 ^ k) * (k : ℝ)
            ≤ (6 : ℝ) ^ ((k + 1) * 2 ^ k) * (6 : ℝ) ^ (2 ^ k) :=
              mul_le_mul_of_nonneg_left hk_le_6 (by positivity)
          _ = (6 : ℝ) ^ ((k + 2) * 2 ^ k) := by
              rw [← pow_add]
              congr 1
              ring
          _ ≤ (m : ℝ) := by exact_mod_cast hm
      have hfinal : ((Nat.ceil (2 * √(d : ℝ) / ((1 : ℝ) / 3) ^ k) + 1 : ℕ) : ℝ) ^ d *
            (k : ℝ) ≤ (m : ℝ) :=
        (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg k)).trans hprod_le_m
      rw [mul_one_div, ← mul_div_assoc, div_le_one hm_pos]
      exact hfinal)
    (by
      rw [hα, hp₀, mul_one_div, ← mul_div_assoc, div_le_one hm_pos]
      have h1 : 2 ^ k * k ≤ 6 ^ ((k + 2) * 2 ^ k) := by
        have hk2 : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
        have h2k : 2 ^ k * k ≤ 2 ^ (2 * k) := by
          calc 2 ^ k * k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_left _ hk2
            _ = 2 ^ (2 * k) := by rw [← pow_add, two_mul]
        have hexp : 2 * k ≤ (k + 2) * 2 ^ k := by
          have h2 : 2 ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hk
          calc 2 * k = k * 2 := Nat.mul_comm 2 k
            _ ≤ (k + 2) * 2 ^ k := Nat.mul_le_mul (by omega) h2
        calc 2 ^ k * k ≤ 2 ^ (2 * k) := h2k
          _ ≤ 6 ^ (2 * k) := Nat.pow_le_pow_left (by norm_num) _
          _ ≤ 6 ^ ((k + 2) * 2 ^ k) := Nat.pow_le_pow_right (by norm_num) hexp
      exact_mod_cast h1.trans hm)
  rw [hα] at hbase
  exact_mod_cast hbase

/-- For `k ≥ 2` and `m ≥ orEqAlphabet k`, `2 ^ (k - 2) ≤ signRank (orEq k m)`. -/
theorem two_pow_sub_two_le_signRank_orEq {k m : ℕ} (hk : 2 ≤ k) (hm : orEqAlphabet k ≤ m) :
    2 ^ (k - 2) ≤ signRank (orEq k m) := by
  have h := two_pow_le_four_mul_signRank_orEq (by omega) hm
  have hpow : 2 ^ k = 4 * 2 ^ (k - 2) := by
    have hk' : k = (k - 2) + 2 := by omega
    conv_lhs => rw [hk', pow_add]
    ring
  rw [hpow] at h
  exact Nat.le_of_mul_le_mul_left h (by norm_num)

/-- Unbounded-error communication complexity lower bound for `orEq k m` via Paturi–Simon:
for `k ≥ 2` and `m ≥ orEqAlphabet k`, `(k - 2 : ℕ∞) ≤ PrivateCoin.uppComplexityFun (orEq k m)`. -/
theorem sub_two_le_uppComplexityFun_orEq {k m : ℕ} (hk : 2 ≤ k) (hm : orEqAlphabet k ≤ m) :
    ((k - 2 : ℕ) : ℕ∞) ≤ PrivateCoin.uppComplexityFun (orEq k m) := by
  have hsr := two_pow_sub_two_le_signRank_orEq hk hm
  have hclog : k - 2 ≤ Nat.clog 2 (signRank (orEq k m)) := by
    calc k - 2 = Nat.clog 2 (2 ^ (k - 2)) := (Nat.clog_pow 2 (k - 2) one_lt_two).symm
      _ ≤ Nat.clog 2 (signRank (orEq k m)) := Nat.clog_mono_right 2 hsr
  exact (Nat.cast_le.2 hclog).trans (PrivateCoin.clog_signRank_le_uppComplexityFun (orEq k m))

/-- Factorization norm of the identity matrix is at most `1`. -/
private theorem hasFactorNorm_one_identity (m : ℕ) :
    HasFactorNorm 1 (1 : Matrix (Fin m) (Fin m) ℝ) := by
  let u : Fin m → EuclideanSpace ℝ (Fin m) := fun x =>
    WithLp.toLp 2 (fun i : Fin m => if i = x then (1 : ℝ) else 0)
  have hunorm : ∀ x : Fin m, ‖u x‖ ≤ 1 := by
    intro x
    have hsq : ‖u x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      change ∑ i : Fin m, ‖if i = x then (1 : ℝ) else 0‖ ^ 2 = 1
      simp only [apply_ite norm, norm_one, norm_zero, apply_ite (· ^ 2), one_pow,
        zero_pow (by norm_num : 2 ≠ 0), sum_ite_eq', mem_univ, ↓reduceIte]
    exact ((sq_eq_sq₀ (norm_nonneg (u x)) zero_le_one).1 (by simpa only [one_pow] using hsq)).le
  refine ⟨zero_le_one, m, u, u, hunorm, hunorm, ?_⟩
  · intro x y
    change (1 : Matrix (Fin m) (Fin m) ℝ) x y = ⟪u x, u y⟫
    rw [PiLp.inner_apply, Matrix.one_apply]
    change (if x = y then (1 : ℝ) else 0) =
      ∑ i : Fin m, inner ℝ (if i = x then (1 : ℝ) else 0) (if i = y then (1 : ℝ) else 0)
    have hterm : ∀ i : Fin m,
        inner ℝ (if i = x then (1 : ℝ) else 0) (if i = y then (1 : ℝ) else 0) =
          if i = x then (if x = y then (1 : ℝ) else 0) else 0 := by
      intro i
      by_cases hix : i = x
      · subst hix
        by_cases hxy : i = y
        · subst hxy
          simp only [↓reduceIte, RCLike.inner_apply, conj_trivial, mul_one]
        · simp only [↓reduceIte, hxy, inner_zero_right]
      · simp only [hix, ↓reduceIte, inner_zero_left]
    simp only [hterm, sum_ite_eq', mem_univ, ↓reduceIte]

/-- **Linear margin complexity upper bound for `orEq k m`** (independent of alphabet size `m`!):
`marginComplexity (orEq k m) ≤ 2 * k + 1` for all `k, m`. -/
theorem marginComplexity_orEq_le (k m : ℕ) :
    marginComplexity (orEq k m) ≤ 2 * (k : ℝ) + 1 := by
  let E : Fin k → Matrix (Fin k → Fin m) (Fin k → Fin m) ℝ :=
    fun i => (1 : Matrix (Fin m) (Fin m) ℝ).submatrix (fun x => x i) (fun y => y i)
  have hEi : ∀ i : Fin k, HasFactorNorm 1 (E i) :=
    fun i => (hasFactorNorm_one_identity m).submatrix (fun x : Fin k → Fin m => x i)
      (fun y : Fin k → Fin m => y i)
  have hsum : HasFactorNorm (k : ℝ) (∑ i : Fin k, E i) := by
    have h := HasFactorNorm.finset_sum (univ : Finset (Fin k)) (fun _ => (1 : ℝ)) E
      (fun i _ => hEi i)
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using h
  have h2sum : HasFactorNorm (2 * (k : ℝ)) ((2 : ℝ) • ∑ i : Fin k, E i) := by
    simpa only [abs_of_pos (two_pos (α := ℝ))] using hsum.smul (2 : ℝ)
  let F : Matrix (Fin k → Fin m) (Fin k → Fin m) ℝ :=
    Matrix.of (fun _ _ => (1 : ℝ)) - (2 : ℝ) • ∑ i : Fin k, E i
  have hF : HasFactorNorm (2 * (k : ℝ) + 1) F := by
    have hc : HasFactorNorm 1 (Matrix.of fun (_ _ : Fin k → Fin m) => (1 : ℝ)) := by
      simpa only [abs_one] using HasFactorNorm.const (X := Fin k → Fin m) (Y := Fin k → Fin m) 1
    simpa only [add_comm] using hc.sub h2sum
  refine marginComplexity_le hF fun x y => ?_
  have hF_eval : F x y = 1 - 2 * ∑ i : Fin k, if x i = y i then (1 : ℝ) else 0 := by
    simp only [F, E, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.sum_apply, Matrix.submatrix_apply, Matrix.one_apply]
  rw [hF_eval]
  cases hf : orEq k m x y
  · simp only [signMatrix_apply, hf, Bool.false_eq_true, ↓reduceIte, mul_one]
    rw [orEq, orCompose_eq_false_iff] at hf
    have hzero : (∑ i : Fin k, if x i = y i then (1 : ℝ) else 0) = 0 :=
      sum_eq_zero fun i _ => by
        have hne : x i ≠ y i := by simpa only [equality, decide_eq_false_iff_not] using hf i
        simp only [hne, ↓reduceIte]
    rw [hzero]
    norm_num
  · simp only [signMatrix_apply, hf, ↓reduceIte, mul_neg, mul_one]
    rw [orEq, orCompose_eq_true_iff] at hf
    obtain ⟨i₀, hi₀⟩ := hf
    have heq : x i₀ = y i₀ := by simpa only [equality, decide_eq_true_eq] using hi₀
    have hge1 : (1 : ℝ) ≤ ∑ i : Fin k, if x i = y i then (1 : ℝ) else 0 := by
      have hsingle := single_le_sum (f := fun i : Fin k => if x i = y i then (1 : ℝ) else 0)
        (fun i _ => by split_ifs <;> norm_num) (mem_univ i₀)
      simpa only [heq, ↓reduceIte] using hsingle
    linarith

/-- **Headline Theorem: Exponential Separation of Sign-Rank and Margin Complexity for Explicit
Total Sign Matrices.**
For every `k ≥ 2`, the explicit total Boolean matrix `orEq k (orEqAlphabet k)` satisfies:
1. `marginComplexity (orEq k (orEqAlphabet k)) ≤ 2 * k + 1` (linear in `k`),
2. `2 ^ (k - 2) ≤ signRank (orEq k (orEqAlphabet k))` (exponential in `k`), and
3. `(k - 2 : ℕ∞) ≤ PrivateCoin.uppComplexityFun (orEq k (orEqAlphabet k))`. -/
theorem exponential_signRank_marginComplexity_separation {k : ℕ} (hk : 2 ≤ k) :
    marginComplexity (orEq k (orEqAlphabet k)) ≤ 2 * (k : ℝ) + 1 ∧
      2 ^ (k - 2) ≤ signRank (orEq k (orEqAlphabet k)) ∧
      ((k - 2 : ℕ) : ℕ∞) ≤ PrivateCoin.uppComplexityFun (orEq k (orEqAlphabet k)) :=
  ⟨marginComplexity_orEq_le k (orEqAlphabet k),
    two_pow_sub_two_le_signRank_orEq hk le_rfl,
    sub_two_le_uppComplexityFun_orEq hk le_rfl⟩

/-- **Logarithmic matrix-size lower bound on `signRank (orEq k (orEqAlphabet k))`:**
for `k ≥ 1`, letting `N = |Fin k → Fin (orEqAlphabet k)|` be the side length of
`orEq k (orEqAlphabet k)`, we have
`Nat.log 2 N ≤ 12 * k * (k + 2) * signRank (orEq k (orEqAlphabet k))` while
`marginComplexity (orEq k (orEqAlphabet k)) ≤ 2 * k + 1`. -/
theorem log_card_le_mul_signRank_orEq {k : ℕ} (hk : 1 ≤ k) :
    Nat.log 2 (Fintype.card (Fin k → Fin (orEqAlphabet k))) ≤
      12 * k * (k + 2) * signRank (orEq k (orEqAlphabet k)) := by
  have hcard : Fintype.card (Fin k → Fin (orEqAlphabet k)) ≤ 2 ^ (3 * k * (k + 2) * 2 ^ k) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, orEqAlphabet, ← pow_mul]
    calc 6 ^ ((k + 2) * 2 ^ k * k)
        ≤ (2 ^ 3) ^ ((k + 2) * 2 ^ k * k) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (3 * k * (k + 2) * 2 ^ k) := by
          rw [← pow_mul]
          congr 1
          ring
  have hlog : Nat.log 2 (Fintype.card (Fin k → Fin (orEqAlphabet k))) ≤
      3 * k * (k + 2) * 2 ^ k := by
    calc Nat.log 2 (Fintype.card (Fin k → Fin (orEqAlphabet k)))
        ≤ Nat.log 2 (2 ^ (3 * k * (k + 2) * 2 ^ k)) := Nat.log_mono_right hcard
      _ = 3 * k * (k + 2) * 2 ^ k := Nat.log_pow one_lt_two _
  have hsr := two_pow_le_four_mul_signRank_orEq hk le_rfl
  calc Nat.log 2 (Fintype.card (Fin k → Fin (orEqAlphabet k)))
      ≤ 3 * k * (k + 2) * 2 ^ k := hlog
    _ ≤ 3 * k * (k + 2) * (4 * signRank (orEq k (orEqAlphabet k))) :=
        Nat.mul_le_mul_left _ hsr
    _ = 12 * k * (k + 2) * signRank (orEq k (orEqAlphabet k)) := by ring

/-! ### Section 7: Sparse Disjointness and Hamming-Distance Thresholds -/

/-- Canonical `k`-sparse disjointness on `n`-bit strings: `disjointness` restricted to bitstrings
of exact Hamming weight `k`. -/
@[expose] def sparseDisjointness (n k : ℕ)
    (x y : {s : BitString n // #{i : Fin n | s i = true} = k}) : Bool :=
  disjointness x.val y.val

/-- Block-one-hot encoding of `x : Fin k → Fin m` as a weight-`k` bitstring of length `k * m`. -/
private def blockOneHot {k m : ℕ} (x : Fin k → Fin m) : BitString (k * m) :=
  fun p => decide (x (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm p).2)

private theorem blockOneHot_weight {k m : ℕ} (x : Fin k → Fin m) :
    #{p : Fin (k * m) | blockOneHot x p = true} = k := by
  have hbij : #{p : Fin (k * m) | blockOneHot x p = true} = #(univ : Finset (Fin k)) := by
    refine Finset.card_bij (fun p _ => (finProdFinEquiv.symm p).1) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [blockOneHot, mem_filter, mem_univ, true_and, decide_eq_true_eq] at hp₁ hp₂
      apply finProdFinEquiv.symm.injective
      exact Prod.ext heq (hp₁.symm.trans (by rw [heq, hp₂]))
    · intro i _
      refine ⟨finProdFinEquiv (i, x i), ?_, by simp only [Equiv.symm_apply_apply]⟩
      simp only [blockOneHot, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply,
        decide_eq_true_eq]
  rw [hbij, card_univ, Fintype.card_fin]

private theorem disjointness_blockOneHot {k m : ℕ} (x y : Fin k → Fin m) :
    disjointness (blockOneHot x) (blockOneHot y) = !(orEq k m x y) := by
  apply Bool.eq_iff_iff.2
  simp only [disjointness, orEq, orCompose, equality, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_exists]
  constructor
  · intro h i hxy
    have hp := h (finProdFinEquiv (i, x i))
    simp only [blockOneHot, Equiv.symm_apply_apply, decide_true, hxy, Bool.and_self,
      Bool.true_eq_false] at hp
  · intro h p
    simp only [blockOneHot, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases hx : x (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm p).2
    · right
      intro hy
      exact h (finProdFinEquiv.symm p).1 (hx.trans hy.symm)
    · exact Or.inl hx

/-- **Exponential sign-rank lower bound for sparse disjointness:**
for `k ≥ 1` and `m ≥ orEqAlphabet k`, `2 ^ k ≤ 4 * signRank (sparseDisjointness (k * m) k)`. -/
theorem two_pow_le_four_mul_signRank_sparseDisjointness {k m : ℕ}
    (hk : 1 ≤ k) (hm : orEqAlphabet k ≤ m) :
    2 ^ k ≤ 4 * signRank (sparseDisjointness (k * m) k) := by
  let emb : (Fin k → Fin m) → {s : BitString (k * m) // #{i : Fin (k * m) | s i = true} = k} :=
    fun x => ⟨blockOneHot x, blockOneHot_weight x⟩
  have hcomp : (fun x y => sparseDisjointness (k * m) k (emb x) (emb y)) =
      (fun x y => !(orEq k m x y)) := by
    ext x y
    exact disjointness_blockOneHot x y
  have hle : signRank (orEq k m) ≤ signRank (sparseDisjointness (k * m) k) := by
    rw [← signRank_not (orEq k m), ← hcomp]
    exact signRank_comap_le (sparseDisjointness (k * m) k) emb emb
  exact (two_pow_le_four_mul_signRank_orEq hk hm).trans (Nat.mul_le_mul_left 4 hle)

/-- **Linear margin complexity upper bound for `k`-sparse disjointness** (independent of `n`!):
`marginComplexity (sparseDisjointness n k) ≤ 2 * k + 1` for all `n, k`. -/
theorem marginComplexity_sparseDisjointness_le (n k : ℕ) :
    marginComplexity (sparseDisjointness n k) ≤ 2 * (k : ℝ) + 1 := by
  let X := {s : BitString n // #{i : Fin n | s i = true} = k}
  let s : ℝ := √(2 * (k : ℝ) + 1)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hss : s ^ 2 = 2 * (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
  let u : X → EuclideanSpace ℝ (Unit ⊕ Fin n) := fun x =>
    WithLp.toLp 2 (Sum.elim (fun _ => -1 / s)
      (fun i => if x.val i = true then √2 / s else 0))
  let v : X → EuclideanSpace ℝ (Unit ⊕ Fin n) := fun y =>
    WithLp.toLp 2 (Sum.elim (fun _ => s)
      (fun i => if y.val i = true then √2 * s else 0))
  let F : Matrix X X ℝ := Matrix.of fun x y => ⟪u x, v y⟫
  have hu_norm : ∀ x : X, ‖u x‖ ≤ 1 := by
    intro x
    have hsq : ‖u x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_unique]
      change ‖-1 / s‖ ^ 2 + ∑ i : Fin n, ‖if x.val i = true then √2 / s else 0‖ ^ 2 = 1
      have hterm : ∀ i : Fin n, ‖if x.val i = true then √2 / s else 0‖ ^ 2 =
          if x.val i = true then 2 / s ^ 2 else 0 := by
        intro i
        split_ifs
        · rw [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt zero_le_two]
        · rw [norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
      simp_rw [hterm]
      rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, x.property, nsmul_eq_mul,
        Real.norm_eq_abs, sq_abs, div_pow, neg_one_sq, mul_div_assoc', ← add_div,
        div_eq_one_iff_eq (pow_ne_zero 2 hs_pos.ne')]
      linarith
    exact ((sq_eq_sq₀ (norm_nonneg (u x)) zero_le_one).1 (by simpa only [one_pow] using hsq)).le
  have hv_norm : ∀ y : X, ‖v y‖ ≤ 2 * (k : ℝ) + 1 := by
    intro y
    have hsq : ‖v y‖ ^ 2 = (2 * (k : ℝ) + 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_unique]
      change ‖s‖ ^ 2 + ∑ i : Fin n, ‖if y.val i = true then √2 * s else 0‖ ^ 2 =
        (2 * (k : ℝ) + 1) ^ 2
      have hterm : ∀ i : Fin n, ‖if y.val i = true then √2 * s else 0‖ ^ 2 =
          if y.val i = true then 2 * s ^ 2 else 0 := by
        intro i
        split_ifs
        · rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt zero_le_two]
        · rw [norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
      simp_rw [hterm]
      rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, y.property, nsmul_eq_mul,
        Real.norm_eq_abs, sq_abs, hss]
      ring
    exact ((sq_eq_sq₀ (norm_nonneg (v y)) (by positivity)).1 hsq).le
  have hF : HasFactorNorm (2 * (k : ℝ) + 1) F :=
    HasFactorNorm.of_innerProductSpace (by positivity) u v hu_norm hv_norm fun _ _ => rfl
  refine marginComplexity_le hF fun x y => ?_
  have hF_eval : F x y =
      2 * (∑ i : Fin n, if (x.val i && y.val i) = true then (1 : ℝ) else 0) - 1 := by
    simp only [F, Matrix.of_apply]
    rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_unique]
    change inner ℝ (-1 / s) s +
        ∑ i : Fin n, inner ℝ (if x.val i = true then √2 / s else 0)
          (if y.val i = true then √2 * s else 0) = _
    have h1 : inner ℝ (-1 / s) s = -1 := by
      simp only [RCLike.inner_apply, conj_trivial]
      exact mul_div_cancel₀ (-1) hs_pos.ne'
    have h2 : ∀ i : Fin n,
        inner ℝ (if x.val i = true then √2 / s else 0) (if y.val i = true then √2 * s else 0) =
          if (x.val i && y.val i) = true then 2 else 0 := by
      intro i
      cases hx : x.val i <;> cases hy : y.val i
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_self, inner_zero_left]
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, inner_zero_left]
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, inner_zero_right]
      · simp only [↓reduceIte, Bool.and_self, RCLike.inner_apply, conj_trivial]
        calc √2 * s * (√2 / s) = (√2 * √2) * (s / s) := by ring
          _ = 2 := by rw [Real.mul_self_sqrt zero_le_two, div_self hs_pos.ne', mul_one]
    simp_rw [h2]
    rw [h1, mul_sum]
    have hmul : (∑ i : Fin n, if (x.val i && y.val i) = true then (2 : ℝ) else 0) =
        ∑ i : Fin n, 2 * if (x.val i && y.val i) = true then (1 : ℝ) else 0 :=
      sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [hmul]
    ring
  rw [hF_eval]
  cases hf : sparseDisjointness n k x y
  · simp only [signMatrix_apply, hf, Bool.false_eq_true, ↓reduceIte, mul_one]
    simp only [sparseDisjointness, disjointness, decide_eq_false_iff_not, not_forall,
      Bool.not_eq_false] at hf
    obtain ⟨i₀, hi₀⟩ := hf
    have hge1 : (1 : ℝ) ≤ ∑ i : Fin n, if (x.val i && y.val i) = true then (1 : ℝ) else 0 := by
      have hsingle := single_le_sum
        (f := fun i : Fin n => if (x.val i && y.val i) = true then (1 : ℝ) else 0)
        (fun i _ => by split_ifs <;> norm_num) (mem_univ i₀)
      simpa only [hi₀, ↓reduceIte] using hsingle
    linarith
  · simp only [signMatrix_apply, hf, ↓reduceIte, mul_neg, mul_one]
    simp only [sparseDisjointness, disjointness, decide_eq_true_eq] at hf
    have hzero : (∑ i : Fin n, if (x.val i && y.val i) = true then (1 : ℝ) else 0) = 0 :=
      sum_eq_zero fun i _ => by simp only [hf i, Bool.false_eq_true, ↓reduceIte]
    rw [hzero]
    norm_num

/-- Hamming-distance threshold function on `n`-bit strings: `true` iff the Hamming distance
between `x` and `y` is at most `t`. -/
@[expose] def hammingThreshold (n t : ℕ) (x y : BitString n) : Bool :=
  decide (#{i : Fin n | x i ≠ y i} ≤ t)

private theorem hammingDist_blockOneHot {k m : ℕ} (x y : Fin k → Fin m) :
    #{p : Fin (k * m) | blockOneHot x p ≠ blockOneHot y p} +
      2 * #{i : Fin k | x i = y i} = 2 * k := by
  have hsum : #{p : Fin (k * m) | blockOneHot x p ≠ blockOneHot y p} =
      ∑ i : Fin k, #{a : Fin m | decide (x i = a) ≠ decide (y i = a)} := by
    rw [Finset.card_filter, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.card_filter]
    refine sum_congr rfl fun a _ => ?_
    simp only [blockOneHot, Equiv.symm_apply_apply]
  have hfiber : ∀ i : Fin k,
      #{a : Fin m | decide (x i = a) ≠ decide (y i = a)} = if x i = y i then 0 else 2 := by
    intro i
    by_cases hxy : x i = y i
    · simp only [hxy, ne_eq, not_true_eq_false, ↓reduceIte]
      exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun _ _ => id)
    · simp only [hxy, ↓reduceIte]
      have hset : (univ.filter fun a : Fin m => decide (x i = a) ≠ decide (y i = a)) =
          {x i, y i} := by
        ext a
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        by_cases hxa : x i = a
        · subst hxa
          have hyx : y i ≠ x i := Ne.symm hxy
          simp only [decide_true, hyx, decide_false, ne_eq, Bool.true_eq_false,
            not_false_eq_true, true_or]
        · by_cases hya : y i = a
          · subst hya
            simp only [hxa, decide_false, decide_true, ne_eq, Bool.false_eq_true,
              not_false_eq_true, or_true]
          · simp only [hxa, hya, decide_false, ne_eq, not_true_eq_false, false_iff, not_or]
            exact ⟨Ne.symm hxa, Ne.symm hya⟩
      rw [hset, card_pair hxy]
  rw [hsum]
  simp_rw [hfiber]
  have hadd : (∑ i : Fin k, if x i = y i then 0 else 2) +
      (∑ i : Fin k, if x i = y i then 2 else 0) = 2 * k := by
    rw [← sum_add_distrib]
    have h2 : ∀ i : Fin k, (if x i = y i then 0 else 2) + (if x i = y i then 2 else 0) = 2 := by
      intro i; split_ifs <;> norm_num
    simp_rw [h2]
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hmatch : (∑ i : Fin k, if x i = y i then 2 else 0) = 2 * #{i : Fin k | x i = y i} := by
    rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_comm]
  omega

/-- **Exponential sign-rank lower bound for Hamming-distance thresholds:**
for `k ≥ 1` and `m ≥ orEqAlphabet k`,
`2 ^ k ≤ 4 * signRank (hammingThreshold (k * m) (2 * k - 2))`. -/
theorem two_pow_le_four_mul_signRank_hammingThreshold {k m : ℕ}
    (hk : 1 ≤ k) (hm : orEqAlphabet k ≤ m) :
    2 ^ k ≤ 4 * signRank (hammingThreshold (k * m) (2 * k - 2)) := by
  have hcomp : (fun x y : Fin k → Fin m =>
      hammingThreshold (k * m) (2 * k - 2) (blockOneHot x) (blockOneHot y)) = orEq k m := by
    ext x y
    apply Bool.eq_iff_iff.2
    simp only [hammingThreshold, orEq, orCompose, equality, decide_eq_true_eq]
    have hdist := hammingDist_blockOneHot x y
    constructor
    · intro hle
      have hpos : 0 < #{i : Fin k | x i = y i} := by omega
      obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos
      exact ⟨i, (mem_filter.1 hi).2⟩
    · rintro ⟨i, hi⟩
      have hpos : 1 ≤ #{i : Fin k | x i = y i} :=
        Finset.card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
      omega
  have hle : signRank (orEq k m) ≤ signRank (hammingThreshold (k * m) (2 * k - 2)) := by
    rw [← hcomp]
    exact signRank_comap_le (hammingThreshold (k * m) (2 * k - 2)) blockOneHot blockOneHot
  exact (two_pow_le_four_mul_signRank_orEq hk hm).trans (Nat.mul_le_mul_left 4 hle)

end Cslib.Communication

