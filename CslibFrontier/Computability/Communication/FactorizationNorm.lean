/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.Grothendieck
public import CslibFrontier.Computability.Communication.PatternMatrix
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Foundations.BooleanAnalysis.MinskyPapert
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import CslibFrontier.Computability.QueryComplexity.NisanSzegedy
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linial–Shraibman Approximate Factorization Norm (`γ₂^α`) and Sherstov Pattern-Matrix Lifting

This module extends the canonical `γ₂` factorization norm (`HasFactorNorm`, `gamma2Norm`,
`marginComplexity`) of `CslibFrontier.Computability.Communication.Grothendieck` with:

1. **Weighted spectral and trace-norm duality for `γ₂` ([Linial and Shraibman]
   [LinialShraibman2009]):**
   - `HasFactorNorm.abs_sum_mul_le_weighted_l2_opNorm` and
     `abs_sum_mul_le_gamma2Norm_mul_weighted_l2_opNorm`: for any real row/column weights `a, b`
     and real matrix `M`,
     `|∑ x, ∑ y, F x y * (a x * b y * M x y)| ≤ γ₂(F) · ‖a‖₂ · ‖b‖₂ · ‖M‖`.
   - `traceNorm_weighted_le_gamma2Norm_mul`, `traceNorm_weighted_prob_le_gamma2Norm`, and
     `traceNorm_le_gamma2Norm_mul_sqrt_card`: embedding any real matrix into a complex block
     matrix and extracting the real part of the polar unitary from
     `Matrix.traceNorm_eq_max_re_trace` (`PolarDecomposition.lean`) proves
     `‖diag(√p) · A · diag(√q)‖_tr ≤ γ₂(A)` for all probability weights `p, q` and
     `‖A‖_tr ≤ γ₂(A) · √(|X| · |Y|)`.
2. **Linial–Shraibman approximate factorization norm `γ₂^α` (`gamma2Approx`) and randomized
   communication lower bound (`R_ε(f) ≥ Ω(log γ₂^α(f))`, [Linial and Shraibman]
   [LinialShraibman2009]):**
   - `IsGamma2Approx α B A` says `∃ M, HasFactorNorm B M ∧ ∀ x y, 1 ≤ A x y * M x y ≤ α`;
     `gamma2Approx α A := ⨅ (B : ℝ) (_ : IsGamma2Approx α B A), ENNReal.ofReal B : ℝ≥0∞`
     (equaling `⊤` when no `α`-approximate factorization exists, e.g. `α < 1` or a zero entry).
   - Exact monotonicity (`gamma2Approx_anti`), equality
     `gamma2Approx 1 A = ENNReal.ofReal (gamma2Norm A)` on finite `±1` matrices
     (`gamma2Approx_one_eq_gamma2Norm`), dominance
     `ENNReal.ofReal (marginComplexity f) ≤ gamma2Approx α (signMatrix ℝ f)`
     (`marginComplexity_le_gamma2Approx`), pullback/submatrix monotonicity (`gamma2Approx_comp_le`),
     and `ℓ^∞` approximation bridge (`gamma2Approx_le_div_of_abs_sub_le`).
   - `PublicCoin.Solves.gamma2Approx_le`, `PublicCoin.gamma2Approx_le_of_ecomplexityFun_le`, and
     `PublicCoin.gamma2Approx_three_le_of_ecomplexityFun_one_third_le`: every depth-`≤ c`
     public-coin protocol solving `f` with error `ε < 1 / 2` satisfies
     `(1 - 2 ε) · γ₂^{1 / (1 - 2 ε)}(signMatrix ℝ f) ≤ √(2 ^ c)` (in particular
     `γ₂^3(signMatrix ℝ f) ≤ 3 √(2 ^ c)` at `ε = 1 / 3`).
   - Dual spectral lower bound (`gamma2Approx_dual_l2_opNorm_lower_bound`): for any `±1` matrix
     `A` and dual matrix `Ψ`,
     `((α + 1) / 2) ⟨A, Ψ⟩ - ((α - 1) / 2) ‖Ψ‖₁ ≤ γ₂^α(A) · √(|X| · |Y|) · ‖Ψ‖`.
3. **Sherstov (2011) `γ₂^α`-Pattern-Matrix Lifting Theorem
   (`gamma2Approx_patternFun_ge_of_isDualPoly`,
   `gamma2Approx_patternFun_ge_of_not_isApproxByDegree`,
   [Sherstov, Theorem 1.1 and Section 5][Sherstov2011PatternMatrix]):**
   Combining `gamma2Approx_dual_l2_opNorm_lower_bound` ([LinialShraibman2009]) with canonical
   `patternFun`, `patternMatrix`, `IsDualPoly`, `IsApproxByDegree`,
   `exists_isDualPoly_of_not_isApproxByDegree` (Fact 2.1), and `l2_opNorm_patternMatrix_eq`
   (Theorem 4.3) from `PatternMatrix.lean`, proves for every `1 ≤ k`, `α : ℝ`, and
   `¬ IsApproxByDegree d γ f`:
   `ENNReal.ofReal ((((α + 1) / 2) γ - ((α - 1) / 2)) · √(k ^ (d + 1))) ≤ γ₂^α(patternFun n k f)`.
4. **Explicit `γ₂^α` lower bounds for Inner Product, Minsky–Papert `AC⁰` Tribes, and Set
   Disjointness:**
   - **Inner Product mod 2 (`sqrt_two_pow_le_gamma2Approx_dotProduct`):**
     `ENNReal.ofReal (√(2 ^ n)) ≤ γ₂^α(signMatrix ℝ (dotProduct_n))` for every `α : ℝ`.
   - **Minsky–Papert `AC⁰` Tribes (`gamma2Approx_patternFun_tribes_ge`):**
     `ENNReal.ofReal ((1 / 2) · 2 ^ m) ≤ γ₂^α(signMatrix ℝ (patternFun (4 m³) 4 (tribes (4 m²) m)))`
     (`2 ^ Ω(N^{1/3})`) for every `m : ℕ` and `α : ℝ`.
   - **Set Disjointness (`not_isApproxByDegree_nor`, `gamma2Approx_disjointness_ge`,
     `gamma2Approx_three_disjointness_ge`):**
     Rescaling `QueryComplexity.one_sub_two_mul_mul_blockSensitivity_le_of_mem_lowDegree`
     (`NisanSzegedy.lean`) and `QueryComplexity.blockSensitivity_threshold_one_right`
     (`Threshold.lean`) proves `¬ IsApproxByDegree d ε NOR_n` whenever `2 d² < (1 - ε) n`. Lifting
     via `patternFun n 4 NOR_n` and embedding as an exact
     submatrix of `disjointness N` (`8 n ≤ N`) yields
     `ENNReal.ofReal ((1 / 2) · 2 ^ (Nat.sqrt (N / 80))) ≤ γ₂^3(signMatrix ℝ (disjointness ...))`
     (and general `2 ^ Ω(√(N / (α + 1)))` for every `α : ℝ`), ready to pair directly with any
     quantum protocol factorization `γ₂^α ≤ 2 ^ O(Q*)`.

The primary journal text of [LinialShraibman2009] was not directly consulted for theorem-level
locators; the statements below are presented as self-contained formalizations in this library's
exact models.

## Main definitions

* `Cslib.Communication.IsGamma2Approx`: `α`-approximate factorization witness `γ₂(M) ≤ B` with
  `1 ≤ A x y * M x y ≤ α`.
* `Cslib.Communication.gamma2Approx`: the Linial–Shraibman approximate factorization norm
  `γ₂^α(A)` valued in `ℝ≥0∞` (`⊤` when infeasible).

## Main results

* `Cslib.Communication.HasFactorNorm.abs_sum_mul_le_weighted_l2_opNorm`,
  `Cslib.Communication.abs_sum_mul_le_gamma2Norm_mul_weighted_l2_opNorm`: weighted spectral
  duality for `γ₂`.
* `Cslib.Communication.traceNorm_weighted_le_gamma2Norm_mul`,
  `Cslib.Communication.traceNorm_weighted_prob_le_gamma2Norm`,
  `Cslib.Communication.traceNorm_le_gamma2Norm_mul_sqrt_card`: weighted and unweighted trace-norm
  lower bounds on `γ₂` [LinialShraibman2009].
* `Cslib.Communication.gamma2Approx_one_eq_gamma2Norm`,
  `Cslib.Communication.marginComplexity_le_gamma2Approx`,
  `Cslib.Communication.gamma2Approx_comp_le`: structural properties of `γ₂^α`.
* `Cslib.Communication.PublicCoin.Solves.gamma2Approx_le`,
  `Cslib.Communication.PublicCoin.gamma2Approx_le_of_ecomplexityFun_le`,
  `Cslib.Communication.PublicCoin.gamma2Approx_three_le_of_ecomplexityFun_one_third_le`:
  `R_ε(f) ≥ Ω(log γ₂^α(f))` lower bounds on canonical `PublicCoin`.
* `Cslib.Communication.gamma2Approx_dual_l2_opNorm_lower_bound`,
  `Cslib.Communication.gamma2Approx_patternFun_ge_of_isDualPoly`,
  `Cslib.Communication.gamma2Approx_patternFun_ge_of_not_isApproxByDegree`:
  dual spectral bound and Sherstov's `γ₂^α`-pattern-matrix lifting theorem.
* `Cslib.Communication.not_isApproxByDegree_nor`: Nisan–Szegedy `Ω(√n)` approximate-degree lower
  bound for `NOR_n`.
* `Cslib.Communication.sqrt_two_pow_le_gamma2Approx_dotProduct`,
  `Cslib.Communication.gamma2Approx_patternFun_tribes_ge`,
  `Cslib.Communication.gamma2Approx_disjointness_ge`,
  `Cslib.Communication.gamma2Approx_three_disjointness_ge`: explicit `γ₂^α` lower bounds for
  Inner Product, Minsky–Papert `AC⁰` Tribes, and Set Disjointness.

## References

* [N. Linial and A. Shraibman, *Lower Bounds in Communication Complexity Based on Factorization
  Norms*][LinialShraibman2009]
* [A. A. Sherstov, *The Pattern Matrix Method*][Sherstov2011PatternMatrix]
* [N. Nisan and M. Szegedy, *On the degree of Boolean functions as real
  polynomials*][NisanSzegedy1994]
* [M. Minsky and S. Papert, *Perceptrons*][MinskyPapert1969]
-/

public section

namespace Cslib.Communication

open Finset Matrix BitString Probability
open scoped BigOperators ENNReal RealInnerProductSpace Matrix.Norms.L2Operator MatrixOrder
  ComplexOrder

/-! ### Section 1: Weighted Spectral and Trace-Norm Duality for `γ₂` -/

private theorem sum_sqrt_weighted_sq_le {Z : Type*} [Fintype Z] {d : ℕ}
    (w : Z → ℝ) (z : Z → EuclideanSpace ℝ (Fin d)) {R : ℝ} (hz : ∀ i, ‖z i‖ ≤ R) :
    ∑ k : Fin d, (Real.sqrt (∑ i : Z, (w i * (z i).ofLp k) ^ 2)) ^ 2 ≤
      R ^ 2 * ∑ i : Z, w i ^ 2 := by
  have hsq (k : Fin d) :
      (Real.sqrt (∑ i : Z, (w i * (z i).ofLp k) ^ 2)) ^ 2 =
        ∑ i : Z, w i ^ 2 * (z i).ofLp k ^ 2 := by
    rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    exact sum_congr rfl fun i _ => mul_pow _ _ 2
  simp_rw [hsq]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  have hnorm : ∑ k : Fin d, (z i).ofLp k ^ 2 ≤ R ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    exact pow_le_pow_left₀ (norm_nonneg (z i)) (hz i) 2
  calc w i ^ 2 * ∑ k : Fin d, (z i).ofLp k ^ 2
      ≤ w i ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)
    _ = R ^ 2 * w i ^ 2 := mul_comm _ _

/-- **Weighted spectral factorization bound**: for any `HasFactorNorm B F`, real row/column
weights `a : X → ℝ`, `b : Y → ℝ`, and real matrix `M : Matrix X Y ℝ`,
`|∑ x, ∑ y, F x y * (a x * b y * M x y)| ≤ B * √(∑ x, a x ^ 2) * √(∑ y, b y ^ 2) * ‖M‖`. -/
theorem HasFactorNorm.abs_sum_mul_le_weighted_l2_opNorm
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    {B : ℝ} {F M : Matrix X Y ℝ} (hF : HasFactorNorm B F)
    (a : X → ℝ) (b : Y → ℝ) :
    |∑ x : X, ∑ y : Y, F x y * (a x * b y * M x y)| ≤
      B * Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ y : Y, b y ^ 2) * ‖M‖ := by
  rcases hF with ⟨hB, d, u, v, hu, hv, hF_eq⟩
  have hrew :
      ∑ x : X, ∑ y : Y, F x y * (a x * b y * M x y) =
      ∑ k : Fin d, ∑ x : X, ∑ y : Y,
        (a x * (u x).ofLp k) * M x y * (b y * (v y).ofLp k) := by
    sum_ring [hF_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
  have htri :
      |∑ x : X, ∑ y : Y, F x y * (a x * b y * M x y)| ≤
      ∑ k : Fin d, ‖M‖ *
        Real.sqrt (∑ x : X, (a x * (u x).ofLp k) ^ 2) *
        Real.sqrt (∑ y : Y, (b y * (v y).ofLp k) ^ 2) := by
    rw [hrew]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    exact Matrix.abs_sum_mul_le_l2_opNorm M (fun x => a x * (u x).ofLp k)
      (fun y => b y * (v y).ofLp k)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (Fin d))
    (fun k => Real.sqrt (∑ x : X, (a x * (u x).ofLp k) ^ 2))
    (fun k => Real.sqrt (∑ y : Y, (b y * (v y).ofLp k) ^ 2))
  have hsum_u :
      ∑ k : Fin d, (Real.sqrt (∑ x : X, (a x * (u x).ofLp k) ^ 2)) ^ 2 ≤
        ∑ x : X, a x ^ 2 := by
    simpa only [one_pow, one_mul] using sum_sqrt_weighted_sq_le a u hu
  have hsum_v :
      ∑ k : Fin d, (Real.sqrt (∑ y : Y, (b y * (v y).ofLp k) ^ 2)) ^ 2 ≤
        B ^ 2 * ∑ y : Y, b y ^ 2 :=
    sum_sqrt_weighted_sq_le b v hv
  have hstep :
      ∑ k : Fin d,
          Real.sqrt (∑ x : X, (a x * (u x).ofLp k) ^ 2) *
          Real.sqrt (∑ y : Y, (b y * (v y).ofLp k) ^ 2) ≤
        B * Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ y : Y, b y ^ 2) := by
    refine hcs.trans ?_
    have h1 := Real.sqrt_le_sqrt hsum_u
    have h2 := (Real.sqrt_le_sqrt hsum_v).trans_eq (by
      rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB])
    calc Real.sqrt (∑ k : Fin d, (Real.sqrt (∑ x : X, (a x * (u x).ofLp k) ^ 2)) ^ 2) *
          Real.sqrt (∑ k : Fin d, (Real.sqrt (∑ y : Y, (b y * (v y).ofLp k) ^ 2)) ^ 2)
        ≤ Real.sqrt (∑ x : X, a x ^ 2) * (B * Real.sqrt (∑ y : Y, b y ^ 2)) :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = B * Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ y : Y, b y ^ 2) := by ring
  refine htri.trans ?_
  have hfac :
      ∑ k : Fin d, ‖M‖ *
          Real.sqrt (∑ x : X, (a x * (u x).ofLp k) ^ 2) *
          Real.sqrt (∑ y : Y, (b y * (v y).ofLp k) ^ 2) =
      ‖M‖ * ∑ k : Fin d,
          Real.sqrt (∑ x : X, (a x * (u x).ofLp k) ^ 2) *
          Real.sqrt (∑ y : Y, (b y * (v y).ofLp k) ^ 2) := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [hfac]
  calc ‖M‖ * ∑ k : Fin d,
          Real.sqrt (∑ x : X, (a x * (u x).ofLp k) ^ 2) *
          Real.sqrt (∑ y : Y, (b y * (v y).ofLp k) ^ 2)
      ≤ ‖M‖ * (B * Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ y : Y, b y ^ 2)) :=
        mul_le_mul_of_nonneg_left hstep (norm_nonneg M)
    _ = B * Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ y : Y, b y ^ 2) * ‖M‖ := by ring

/-- **Weighted spectral bound for `gamma2Norm`**:
`|∑ x, ∑ y, F x y * (a x * b y * M x y)| ≤ gamma2Norm F * ‖a‖₂ * ‖b‖₂ * ‖M‖`. -/
theorem abs_sum_mul_le_gamma2Norm_mul_weighted_l2_opNorm
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (F M : Matrix X Y ℝ) (a : X → ℝ) (b : Y → ℝ) :
    |∑ x : X, ∑ y : Y, F x y * (a x * b y * M x y)| ≤
      gamma2Norm F * Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ y : Y, b y ^ 2) * ‖M‖ := by
  set C := Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ y : Y, b y ^ 2) * ‖M‖
  have hC_nn : 0 ≤ C := by positivity
  rcases hC_nn.eq_or_lt with hC0 | hC_pos
  · obtain ⟨B, hB⟩ := exists_hasFactorNorm F
    have hle := hB.abs_sum_mul_le_weighted_l2_opNorm (M := M) a b
    have hzero : B * Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ y : Y, b y ^ 2) * ‖M‖ = 0 := by
      have : B * C = 0 := by rw [← hC0, mul_zero]
      linarith [show B * Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ y : Y, b y ^ 2) * ‖M‖ =
        B * C by dsimp only [C]; ring]
    have h0 : |∑ x : X, ∑ y : Y, F x y * (a x * b y * M x y)| = 0 :=
      le_antisymm (hzero ▸ hle) (abs_nonneg _)
    rw [h0]
    have := gamma2Norm_nonneg F
    positivity
  · have hle : |∑ x : X, ∑ y : Y, F x y * (a x * b y * M x y)| / C ≤ gamma2Norm F := by
      refine le_gamma2Norm fun B hB => ?_
      rw [div_le_iff₀ hC_pos]
      have h1 := hB.abs_sum_mul_le_weighted_l2_opNorm (M := M) a b
      calc |∑ x : X, ∑ y : Y, F x y * (a x * b y * M x y)|
          ≤ B * Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ y : Y, b y ^ 2) * ‖M‖ := h1
        _ = B * C := by dsimp only [C]; ring
    have hmul := (div_le_iff₀ hC_pos).mp hle
    calc |∑ x : X, ∑ y : Y, F x y * (a x * b y * M x y)|
        ≤ gamma2Norm F * C := hmul
      _ = gamma2Norm F * Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ y : Y, b y ^ 2) * ‖M‖ := by
          dsimp only [C]; ring

/-- Every real rectangular matrix `W : Matrix X Y ℝ` admits a real dual witness `Q : Matrix X Y ℝ`
with `‖Q‖ ≤ 1` achieving `∑ x, ∑ y, W x y * Q x y = (W.map Complex.ofReal).traceNorm`. -/
private theorem exists_l2_opNorm_le_one_sum_eq_traceNorm
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (W : Matrix X Y ℝ) :
    ∃ Q : Matrix X Y ℝ, ‖Q‖ ≤ 1 ∧
      ∑ x : X, ∑ y : Y, W x y * Q x y = (W.map Complex.ofReal).traceNorm := by
  classical
  let WC : Matrix X Y ℂ := W.map Complex.ofReal
  let B : Matrix (X ⊕ Y) (X ⊕ Y) ℂ := Matrix.fromBlocks 0 WC 0 0
  have hB_tr : B.traceNorm = WC.traceNorm := by
    have hprod : Bᴴ * B = Matrix.fromBlocks 0 0 0 (WCᴴ * WC) := by
      simp [B, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    have hsqrt : CFC.sqrt (Bᴴ * B) = Matrix.fromBlocks 0 0 0 (CFC.sqrt (WCᴴ * WC)) := by
      rw [hprod]
      apply CFC.sqrt_unique
      · simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
          CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self WC).nonneg]
      · exact (Matrix.fromBlocks_posSemidef_diagonal 0 (CFC.sqrt (WCᴴ * WC))
          Matrix.PosSemidef.zero
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _))).nonneg
    unfold Matrix.traceNorm
    rw [hsqrt]
    simp [Matrix.trace, Fintype.sum_sum_type, Matrix.fromBlocks]
  obtain ⟨U, hU, hU_eq, _⟩ := B.traceNorm_eq_max_re_trace
  let Q : Matrix X Y ℝ := Matrix.of fun x y => (U (Sum.inl x) (Sum.inr y)).re
  refine ⟨Q, ?_, ?_⟩
  · -- Operator norm `‖Q‖ ≤ 1` because `Q` is the real part of a block of the unitary matrix `U`.
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    let vC : EuclideanSpace ℂ (X ⊕ Y) :=
      WithLp.toLp 2 (Sum.elim (fun _ => (0 : ℂ)) (fun y => (v.ofLp y : ℂ)))
    have hvC_norm : ‖vC‖ = ‖v‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
      simp [vC]
    have hUv_norm : ‖U.toEuclideanLin vC‖ = ‖vC‖ :=
      ((Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU) vC
    have hQv_le :
        ‖((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap Q) v‖ ^ 2 ≤
        ‖U.toEuclideanLin vC‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      have hnonneg : 0 ≤ ∑ y : Y, ‖(U.toEuclideanLin vC).ofLp (Sum.inr y)‖ ^ 2 :=
        sum_nonneg fun _ _ => sq_nonneg _
      have hle_left :
          ∑ x : X, (((Matrix.toEuclideanLin (𝕜 := ℝ)).trans
            LinearMap.toContinuousLinearMap Q) v).ofLp x ^ 2 ≤
          ∑ x : X, ‖(U.toEuclideanLin vC).ofLp (Sum.inl x)‖ ^ 2 := by
        refine sum_le_sum fun x _ => ?_
        have hcoord :
            (((Matrix.toEuclideanLin (𝕜 := ℝ)).trans
              LinearMap.toContinuousLinearMap Q) v).ofLp x =
            ((U.toEuclideanLin vC).ofLp (Sum.inl x)).re := by
          change (Q *ᵥ v.ofLp) x = ((U *ᵥ vC.ofLp) (Sum.inl x)).re
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
            Complex.re_sum, vC, Sum.elim_inl, Sum.elim_inr, mul_zero, sum_const_zero, zero_add]
          refine sum_congr rfl fun y _ => ?_
          simp [Q, Complex.mul_re]
        rw [hcoord]
        have hre : |((U.toEuclideanLin vC).ofLp (Sum.inl x)).re| ≤
            ‖(U.toEuclideanLin vC).ofLp (Sum.inl x)‖ := Complex.abs_re_le_norm _
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hre 2
        simpa [sq_abs] using hsq
      linarith
    rw [hUv_norm, hvC_norm] at hQv_le
    exact le_of_sq_le_sq hQv_le (norm_nonneg v)
  · -- Trace overlap `(Uᴴ * B).trace.re = ∑ x, ∑ y, W x y * Q x y`.
    rw [← hB_tr, ← hU_eq, Matrix.trace, Fintype.sum_sum_type, Complex.add_re,
      Complex.re_sum, Complex.re_sum]
    simp only [Matrix.diag_apply]
    have hzero_l : ∑ x : X, ((Uᴴ * B) (Sum.inl x) (Sum.inl x)).re = 0 := by
      refine sum_eq_zero fun x _ => ?_
      simp [B, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks]
    rw [hzero_l, zero_add, sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.conjTranspose_apply, B,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
      sum_const_zero, add_zero, Complex.re_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [WC, Matrix.map_apply, Q, Matrix.of_apply, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.star_def, Complex.conj_re]
    ring

/-- **Weighted trace-norm duality for `γ₂`** [LinialShraibman2009]: for any real matrix
`A` and real row/column weights `a : X → ℝ`, `b : Y → ℝ`,
`‖diag(a) · A · diag(b)‖_tr ≤ γ₂(A) · ‖a‖₂ · ‖b‖₂`. -/
theorem traceNorm_weighted_le_gamma2Norm_mul
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (A : Matrix X Y ℝ) (a : X → ℝ) (b : Y → ℝ) :
    ((Matrix.of fun x y => a x * b y * A x y).map Complex.ofReal).traceNorm ≤
      gamma2Norm A * Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ y : Y, b y ^ 2) := by
  let W : Matrix X Y ℝ := Matrix.of fun x y => a x * b y * A x y
  obtain ⟨Q, hQ_norm, hQ_tr⟩ := exists_l2_opNorm_le_one_sum_eq_traceNorm W
  have hspec := abs_sum_mul_le_gamma2Norm_mul_weighted_l2_opNorm A Q a b
  have hsum_eq : ∑ x : X, ∑ y : Y, W x y * Q x y = ∑ x : X, ∑ y : Y, A x y * (a x * b y * Q x y) :=
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [W, Matrix.of_apply]; ring
  calc (W.map Complex.ofReal).traceNorm
      = ∑ x : X, ∑ y : Y, W x y * Q x y := hQ_tr.symm
    _ ≤ |∑ x : X, ∑ y : Y, A x y * (a x * b y * Q x y)| := hsum_eq ▸ le_abs_self _
    _ ≤ gamma2Norm A * Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ y : Y, b y ^ 2) * ‖Q‖ := hspec
    _ ≤ gamma2Norm A * Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ y : Y, b y ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hQ_norm (mul_nonneg (mul_nonneg (gamma2Norm_nonneg A)
          (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    _ = gamma2Norm A * Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ y : Y, b y ^ 2) := mul_one _

/-- **Probability-weighted trace-norm lower bound for `γ₂`** [LinialShraibman2009]: for any
probability weights `p : X → ℝ`, `q : Y → ℝ` (`0 ≤ p`, `0 ≤ q`, `∑ p = 1`, `∑ q = 1`),
`‖diag(√p) · A · diag(√q)‖_tr ≤ γ₂(A)`. -/
theorem traceNorm_weighted_prob_le_gamma2Norm
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (A : Matrix X Y ℝ) {p : X → ℝ} {q : Y → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ y, 0 ≤ q y)
    (hp1 : ∑ x : X, p x = 1) (hq1 : ∑ y : Y, q y = 1) :
    ((Matrix.of fun x y => Real.sqrt (p x) * Real.sqrt (q y) * A x y).map
        Complex.ofReal).traceNorm ≤
      gamma2Norm A := by
  have h := traceNorm_weighted_le_gamma2Norm_mul A
    (fun x => Real.sqrt (p x)) (fun y => Real.sqrt (q y))
  have hsp : ∑ x : X, Real.sqrt (p x) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt (hp0 _)]; exact hp1
  have hsq : ∑ y : Y, Real.sqrt (q y) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt (hq0 _)]; exact hq1
  rw [hsp, hsq, Real.sqrt_one, mul_one, mul_one] at h
  exact h

/-- **Unweighted trace-norm lower bound for `γ₂`**:
`‖A‖_tr ≤ γ₂(A) · √(|X| · |Y|)`. -/
theorem traceNorm_le_gamma2Norm_mul_sqrt_card
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (A : Matrix X Y ℝ) :
    (A.map Complex.ofReal).traceNorm ≤
      gamma2Norm A * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  have h := traceNorm_weighted_le_gamma2Norm_mul A (fun _ => 1) (fun _ => 1)
  have hA : (Matrix.of fun x y => (1 : ℝ) * 1 * A x y) = A := by ext x y; simp
  rw [hA] at h
  have h1 : ∑ _x : X, (1 : ℝ) ^ 2 = (Fintype.card X : ℝ) := by simp
  have h2 : ∑ _y : Y, (1 : ℝ) ^ 2 = (Fintype.card Y : ℝ) := by simp
  rw [h1, h2, mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg _)] at h
  exact h

/-! ### Section 2: Approximate Factorization Norm `γ₂^α` and `R_ε(f) ≥ Ω(log γ₂^α(f))` -/

/-- `α`-approximate factorization witness: `M` has `γ₂(M) ≤ B` and satisfies
`1 ≤ A x y * M x y ≤ α` at every entry `(x, y)` [LinialShraibman2009]. -/
@[expose] def IsGamma2Approx {X Y : Type*} (α B : ℝ) (A : Matrix X Y ℝ) : Prop :=
  ∃ M : Matrix X Y ℝ, HasFactorNorm B M ∧
    ∀ x y, 1 ≤ A x y * M x y ∧ A x y * M x y ≤ α

/-- The **Linial–Shraibman approximate factorization norm `γ₂^α(A)`**: the infimum in `ℝ≥0∞` of
`ENNReal.ofReal B` over all matrices `M` with `γ₂(M) ≤ B` and `1 ≤ A x y * M x y ≤ α` everywhere
(equaling `⊤` when no `α`-approximate factorization exists, e.g. for `α < 1` or when `A` has a zero
entry) [LinialShraibman2009]. -/
@[expose] noncomputable def gamma2Approx {X Y : Type*} (α : ℝ) (A : Matrix X Y ℝ) : ℝ≥0∞ :=
  ⨅ (B : ℝ) (_ : IsGamma2Approx α B A), ENNReal.ofReal B

theorem gamma2Approx_le {X Y : Type*} {α B : ℝ} {A : Matrix X Y ℝ}
    (h : IsGamma2Approx α B A) : gamma2Approx α A ≤ ENNReal.ofReal B :=
  iInf₂_le B h

theorem le_gamma2Approx {X Y : Type*} {α : ℝ} {C : ℝ≥0∞} {A : Matrix X Y ℝ}
    (hC : ∀ B, IsGamma2Approx α B A → C ≤ ENNReal.ofReal B) :
    C ≤ gamma2Approx α A :=
  le_iInf₂ hC

/-- `gamma2Approx α A = ⊤` if and only if no `α`-approximate factorization of `A` exists. -/
theorem gamma2Approx_eq_top_iff {X Y : Type*} {α : ℝ} {A : Matrix X Y ℝ} :
    gamma2Approx α A = ⊤ ↔ ¬ ∃ B, IsGamma2Approx α B A := by
  simp [gamma2Approx, ENNReal.ofReal_ne_top]

/-- On nonempty domains, `α < 1` makes the band `1 ≤ A x y * M x y ≤ α` empty, so
`gamma2Approx α A = ⊤`. -/
private theorem gamma2Approx_eq_top_of_lt_one {X Y : Type*} [Nonempty X] [Nonempty Y]
    {α : ℝ} (hα : α < 1) (A : Matrix X Y ℝ) : gamma2Approx α A = ⊤ := by
  refine gamma2Approx_eq_top_iff.mpr fun ⟨_, _, _, hbd⟩ => ?_
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  linarith [(hbd x y).1, (hbd x y).2]

/-- For any finite `±1` matrix `A` (`∀ x y, A x y ^ 2 = 1`) and `1 ≤ α`, the set of
`α`-approximate factorization bounds is nonempty (witnessed by `M = A`). -/
theorem exists_isGamma2Approx_of_sq_eq_one {X Y : Type*} [Finite X] [Finite Y]
    {α : ℝ} (hα : 1 ≤ α) {A : Matrix X Y ℝ} (hA : ∀ x y, A x y ^ 2 = 1) :
    ∃ B, IsGamma2Approx α B A := by
  obtain ⟨B, hB⟩ := exists_hasFactorNorm A
  exact ⟨B, A, hB, fun x y => by rw [← sq, hA x y]; exact ⟨le_rfl, hα⟩⟩

/-- `γ₂^α(A)` is nonincreasing in `α` for every matrix `A` (with infeasible `α` equal to `⊤`). -/
theorem gamma2Approx_anti {X Y : Type*} {α₁ α₂ : ℝ} {A : Matrix X Y ℝ}
    (hα : α₁ ≤ α₂) :
    gamma2Approx α₂ A ≤ gamma2Approx α₁ A :=
  le_gamma2Approx fun _ ⟨M, hM, hbd⟩ =>
    gamma2Approx_le ⟨M, hM, fun x y => ⟨(hbd x y).1, (hbd x y).2.trans hα⟩⟩

/-- At `α = 1`, `γ₂^1(A) = ENNReal.ofReal (γ₂(A))` for every finite `±1` matrix `A`
(`∀ x y, A x y ^ 2 = 1`). -/
theorem gamma2Approx_one_eq_gamma2Norm {X Y : Type*} [Finite X] [Finite Y] {A : Matrix X Y ℝ}
    (hA : ∀ x y, A x y ^ 2 = 1) :
    gamma2Approx 1 A = ENNReal.ofReal (gamma2Norm A) := by
  have hiff : ∀ B, IsGamma2Approx 1 B A ↔ HasFactorNorm B A := fun B => by
    constructor
    · rintro ⟨M, hM, hbd⟩
      have hMA : M = A := by
        ext x y
        have h1 : A x y * M x y = 1 := le_antisymm (hbd x y).2 (hbd x y).1
        calc M x y = A x y ^ 2 * M x y := by rw [hA x y, one_mul]
          _ = A x y * (A x y * M x y) := by ring
          _ = A x y := by rw [h1, mul_one]
      exact hMA ▸ hM
    · intro hB
      exact ⟨A, hB, fun x y => by rw [← sq, hA x y]; exact ⟨le_rfl, le_rfl⟩⟩
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨B, hB, hBlt⟩ := exists_lt_of_csInf_lt
      (show {B : ℝ | HasFactorNorm B A}.Nonempty from exists_hasFactorNorm A)
      (lt_add_of_pos_right (gamma2Norm A) (NNReal.coe_pos.mpr hε))
    calc gamma2Approx 1 A
        ≤ ENNReal.ofReal B := gamma2Approx_le ((hiff B).mpr hB)
      _ ≤ ENNReal.ofReal (gamma2Norm A + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hBlt.le
      _ = ENNReal.ofReal (gamma2Norm A) + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add (gamma2Norm_nonneg A) (NNReal.coe_nonneg ε),
            ENNReal.ofReal_coe_nnreal]
  · exact le_gamma2Approx fun B hB => ENNReal.ofReal_le_ofReal (gamma2Norm_le ((hiff B).mp hB))

/-- Margin complexity `mc(f) = γ₂^∞(signMatrix ℝ f)` is at most `γ₂^α(signMatrix ℝ f)` for every
finite `f` and `α : ℝ`. -/
theorem marginComplexity_le_gamma2Approx {X Y : Type*} [Finite X] [Finite Y]
    (α : ℝ) (f : X → Y → Bool) :
    ENNReal.ofReal (marginComplexity f) ≤ gamma2Approx α (signMatrix ℝ f) :=
  le_gamma2Approx fun _ ⟨_, hM, hbd⟩ =>
    ENNReal.ofReal_le_ofReal (marginComplexity_le hM fun x y => by rw [mul_comm]; exact (hbd x y).1)

/-- Pullback / submatrix monotonicity for `γ₂^α`: restricting inputs cannot increase `γ₂^α`. -/
theorem gamma2Approx_comp_le {X Y X' Y' : Type*} {α : ℝ} {A : Matrix X Y ℝ}
    (φ : X' → X) (ψ : Y' → Y) :
    gamma2Approx α (A.submatrix φ ψ) ≤ gamma2Approx α A :=
  le_gamma2Approx fun _ ⟨M, hM, hbd⟩ =>
    gamma2Approx_le ⟨M.submatrix φ ψ, hM.submatrix φ ψ, fun x y => hbd (φ x) (ψ y)⟩

/-- Transposition invariance of `γ₂^α`. -/
theorem gamma2Approx_transpose {X Y : Type*} (α : ℝ) (A : Matrix X Y ℝ) :
    gamma2Approx α Aᵀ = gamma2Approx α A := by
  apply le_antisymm <;> refine le_gamma2Approx fun _ ⟨M, hM, hbd⟩ => gamma2Approx_le ?_
  · exact ⟨Mᵀ, hM.transpose, fun x y => hbd y x⟩
  · exact ⟨Mᵀ, hM.transpose, fun y x => hbd x y⟩

/-- Equivalence with `ℓ^∞` `ε`-approximation: if `HasFactorNorm B F` and
`|F x y - A x y| ≤ ε` (`0 ≤ ε < 1`) for a `±1` matrix `A`, then
`gamma2Approx ((1 + ε) / (1 - ε)) A ≤ ENNReal.ofReal (B / (1 - ε))`. -/
theorem gamma2Approx_le_div_of_abs_sub_le {X Y : Type*} {A F : Matrix X Y ℝ} {B ε : ℝ}
    (hA : ∀ x y, A x y = 1 ∨ A x y = -1) (hε : ε < 1)
    (hF : HasFactorNorm B F) (happrox : ∀ x y, |F x y - A x y| ≤ ε) :
    gamma2Approx ((1 + ε) / (1 - ε)) A ≤ ENNReal.ofReal (B / (1 - ε)) := by
  have hpos : 0 < 1 - ε := by linarith
  refine gamma2Approx_le ⟨(1 - ε)⁻¹ • F, ?_, fun x y => ?_⟩
  · have hsm := hF.smul (1 - ε)⁻¹
    rwa [abs_of_pos (inv_pos.mpr hpos), inv_mul_eq_div] at hsm
  · have habs : |A x y * F x y - 1| ≤ ε := by
      have hsq : A x y * A x y = 1 := by rcases hA x y with h | h <;> rw [h] <;> norm_num
      have hmul : A x y * F x y - 1 = A x y * (F x y - A x y) := by
        linarith [mul_sub (A x y) (F x y) (A x y)]
      rw [hmul, abs_mul]
      have ha1 : |A x y| = 1 := by rcases hA x y with h | h <;> rw [h] <;> norm_num
      rw [ha1, one_mul]
      exact happrox x y
    have hlo : 1 - ε ≤ A x y * F x y := by linarith [(abs_le.mp habs).1]
    have hhi : A x y * F x y ≤ 1 + ε := by linarith [(abs_le.mp habs).2]
    have heq : A x y * ((1 - ε)⁻¹ • F) x y = (A x y * F x y) / (1 - ε) := by
      simp [Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]; ring
    rw [heq]
    exact ⟨(one_le_div hpos).mpr hlo, div_le_div_of_nonneg_right hhi hpos.le⟩

private theorem hasFactorNorm_expected_signMatrix {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {μ : PublicCoin X Y Bool} {c : ℕ} (hdepth : μ.depth ≤ c) :
    HasFactorNorm (Real.sqrt ((2 : ℝ) ^ c))
      (Matrix.of fun x y =>
        ∑ g : X → Y → Bool, ((PMF.map Protocol.run μ g).toReal) * signMatrix ℝ g x y) := by
  classical
  let ν : PMF (X → Y → Bool) := PMF.map Protocol.run μ
  let w : (X → Y → Bool) → ℝ := fun g => (ν g).toReal
  have hw_nn : ∀ g, 0 ≤ w g := fun _ => ENNReal.toReal_nonneg
  let F : Matrix X Y ℝ := Matrix.of fun x y => ∑ g : X → Y → Bool, w g * signMatrix ℝ g x y
  have hfin := HasFactorNorm.finset_sum (univ : Finset (X → Y → Bool))
    (F := fun g => w g • signMatrix ℝ g)
    (B := fun g => w g * Real.sqrt ((2 : ℝ) ^ c)) fun g _ => ?_
  · have hF_eq : ∑ g : X → Y → Bool, w g • signMatrix ℝ g = F := by
      ext x y
      simp [F, Matrix.sum_apply, Matrix.smul_apply]
    rwa [Probability.PMF.sum_toReal_mul_const ν, hF_eq] at hfin
  · by_cases hg0 : w g = 0
    · rw [hg0, zero_smul, zero_mul]
      exact HasFactorNorm.zero
    · have hg_supp : g ∈ ν.support := by
        rw [PMF.mem_support_iff]
        intro h0
        exact hg0 (by simp [w, h0])
      obtain ⟨p, hp_supp, hp_run⟩ := (PMF.mem_support_map_iff Protocol.run μ g).mp hg_supp
      have hp_depth : p.depth ≤ c :=
        Nat.cast_le.mp ((PublicCoin.depth_le_depth hp_supp).trans hdepth)
      have hpg : HasFactorNorm (Real.sqrt ((2 : ℝ) ^ c)) (signMatrix ℝ g) := by
        rw [← hp_run]
        exact (Protocol.hasFactorNorm_sqrt_two_pow_depth p).mono
          (Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) hp_depth))
      simpa [abs_of_nonneg (hw_nn g)] using hpg.smul (w g)

/-- Every depth-`≤ c` public-coin protocol solving `f : X → Y → Bool` with error `ε < 1 / 2`
produces an `α = 1 / (1 - 2 ε)` approximate factorization witness of norm at most
`√(2 ^ c) / (1 - 2 ε)` [LinialShraibman2009]. -/
theorem PublicCoin.Solves.exists_isGamma2Approx {X Y : Type*} [Finite X] [Finite Y]
    {f : X → Y → Bool} {μ : PublicCoin X Y Bool} {ε : ℝ} {c : ℕ}
    (hε : ε < 1 / 2)
    (hsolves : μ.Solves ε (fun x y b => f x y = b) Set.univ Set.univ)
    (hdepth : μ.depth ≤ c) :
    IsGamma2Approx (1 / (1 - 2 * ε)) (Real.sqrt ((2 : ℝ) ^ c) / (1 - 2 * ε))
      (signMatrix ℝ f) := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have hγ_pos : 0 < 1 - 2 * ε := by linarith
  let ν : PMF (X → Y → Bool) := PMF.map Protocol.run μ
  let w : (X → Y → Bool) → ℝ := fun g => (ν g).toReal
  have hw_sum : ∑ g : X → Y → Bool, w g = 1 := Probability.PMF.sum_toReal ν
  let F : Matrix X Y ℝ := Matrix.of fun x y => ∑ g : X → Y → Bool, w g * signMatrix ℝ g x y
  have hF_norm : HasFactorNorm (Real.sqrt ((2 : ℝ) ^ c)) F :=
    hasFactorNorm_expected_signMatrix hdepth
  have hF_bd (x : X) (y : Y) :
      1 - 2 * ε ≤ signMatrix ℝ f x y * F x y ∧ signMatrix ℝ f x y * F x y ≤ 1 := by
    have hsign_prod (g : X → Y → Bool) :
        signMatrix ℝ f x y * signMatrix ℝ g x y = if f x y = g x y then (1 : ℝ) else -1 := by
      simp only [signMatrix_apply_eq_signVal]
      cases f x y <;> cases g x y <;> norm_num [signVal]
    have hsplit :
        signMatrix ℝ f x y * F x y =
          1 - 2 * ∑ g : X → Y → Bool, if f x y ≠ g x y then w g else 0 := by
      dsimp only [F, Matrix.of_apply]
      rw [mul_sum]
      have hterm (g : X → Y → Bool) :
          signMatrix ℝ f x y * (w g * signMatrix ℝ g x y) =
            w g - if f x y ≠ g x y then 2 * w g else 0 := by
        rw [mul_left_comm, hsign_prod g]
        by_cases hfg : f x y = g x y
        · simp [hfg]
        · simp [hfg]
          ring
      simp_rw [hterm, sum_sub_distrib, hw_sum]
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun g _ => by split_ifs <;> ring
    have herr_eq :
        (∑ g : X → Y → Bool, if f x y ≠ g x y then w g else 0) =
          μ.errorProb (fun x y b => f x y = b) x y := by
      unfold PublicCoin.errorProb PMF.errorProb
      have hpre : Protocol.run ⁻¹' {g : X → Y → Bool | f x y ≠ g x y} =
          {p : Protocol X Y Bool | ¬f x y = p.run x y} := by
        ext p
        simp
      rw [← hpre, ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_fintype,
        ENNReal.toReal_sum (fun g _ => by
          by_cases h : g ∈ {g : X → Y → Bool | f x y ≠ g x y}
          · rw [Set.indicator_of_mem h]
            exact PMF.apply_ne_top _ g
          · rw [Set.indicator_of_notMem h]
            exact ENNReal.zero_ne_top)]
      refine sum_congr rfl fun g _ => ?_
      by_cases h : f x y ≠ g x y <;> simp [w, ν, h]
    rw [hsplit, herr_eq]
    have herr_le : μ.errorProb (fun x y b => f x y = b) x y ≤ ε := hsolves x trivial y trivial
    have herr_nn : 0 ≤ μ.errorProb (fun x y b => f x y = b) x y := PublicCoin.errorProb_nonneg
    exact ⟨by linarith, by linarith⟩
  refine ⟨(1 - 2 * ε)⁻¹ • F, ?_, fun x y => ?_⟩
  · have hsm := hF_norm.smul (1 - 2 * ε)⁻¹
    rwa [abs_of_pos (inv_pos.mpr hγ_pos), inv_mul_eq_div] at hsm
  · have heq : signMatrix ℝ f x y * ((1 - 2 * ε)⁻¹ • F) x y =
        (signMatrix ℝ f x y * F x y) / (1 - 2 * ε) := by
      simp only [Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    rw [heq]
    exact ⟨(one_le_div hγ_pos).mpr (hF_bd x y).1,
      div_le_div_of_nonneg_right (hF_bd x y).2 hγ_pos.le⟩

/-- **Linial–Shraibman randomized communication lower bound (`R_ε(f) ≥ Ω(log γ₂^α(f))`)**
[LinialShraibman2009]: every depth-`≤ c` public-coin protocol solving `f` with error `ε < 1 / 2`
satisfies `(1 - 2 ε) * γ₂^{1 / (1 - 2 ε)}(signMatrix ℝ f) ≤ √(2 ^ c)`. -/
theorem PublicCoin.Solves.gamma2Approx_le {X Y : Type*} [Finite X] [Finite Y]
    {f : X → Y → Bool} {μ : PublicCoin X Y Bool} {ε : ℝ} {c : ℕ}
    (hε : ε < 1 / 2)
    (hsolves : μ.Solves ε (fun x y b => f x y = b) Set.univ Set.univ)
    (hdepth : μ.depth ≤ c) :
    ENNReal.ofReal (1 - 2 * ε) * gamma2Approx (1 / (1 - 2 * ε)) (signMatrix ℝ f) ≤
      ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ c)) := by
  have hpos : 0 < 1 - 2 * ε := by linarith
  have hle := _root_.Cslib.Communication.gamma2Approx_le (hsolves.exists_isGamma2Approx hε hdepth)
  calc ENNReal.ofReal (1 - 2 * ε) * gamma2Approx (1 / (1 - 2 * ε)) (signMatrix ℝ f)
      ≤ ENNReal.ofReal (1 - 2 * ε) * ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ c) / (1 - 2 * ε)) :=
        mul_le_mul_right hle _
    _ = ENNReal.ofReal ((1 - 2 * ε) * (Real.sqrt ((2 : ℝ) ^ c) / (1 - 2 * ε))) :=
        (ENNReal.ofReal_mul hpos.le).symm
    _ = ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ c)) := by rw [mul_div_cancel₀ _ hpos.ne']

/-- Communication-complexity form of `PublicCoin.Solves.gamma2Approx_le`. -/
theorem PublicCoin.gamma2Approx_le_of_ecomplexityFun_le {X Y : Type*} [Finite X] [Finite Y]
    {f : X → Y → Bool} {ε : ℝ} {c : ℕ} (hε : ε < 1 / 2)
    (hc : PublicCoin.ecomplexityFun ε f ≤ c) :
    ENNReal.ofReal (1 - 2 * ε) * gamma2Approx (1 / (1 - 2 * ε)) (signMatrix ℝ f) ≤
      ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ c)) := by
  obtain ⟨μ, hsol, hdepth⟩ := PublicCoin.ecomplexity_le_iff.mp hc
  exact hsol.gamma2Approx_le hε hdepth

/-- Bounded-error `ε = 1 / 3` specialization: `γ₂^3(signMatrix ℝ f) ≤ 3 * √(2 ^ c)`. -/
theorem PublicCoin.gamma2Approx_three_le_of_ecomplexityFun_one_third_le
    {X Y : Type*} [Finite X] [Finite Y] {f : X → Y → Bool} {c : ℕ}
    (hc : PublicCoin.ecomplexityFun (1 / 3) f ≤ c) :
    gamma2Approx 3 (signMatrix ℝ f) ≤ ENNReal.ofReal (3 * Real.sqrt ((2 : ℝ) ^ c)) := by
  obtain ⟨μ, hsol, hdepth⟩ := PublicCoin.ecomplexity_le_iff.mp hc
  have h := _root_.Cslib.Communication.gamma2Approx_le
    (hsol.exists_isGamma2Approx (by norm_num : (1 / 3 : ℝ) < 1 / 2) hdepth)
  have h1 : (1 : ℝ) / (1 - 2 * (1 / 3 : ℝ)) = 3 := by norm_num
  have h2 : Real.sqrt ((2 : ℝ) ^ c) / (1 - 2 * (1 / 3 : ℝ)) = 3 * Real.sqrt ((2 : ℝ) ^ c) := by
    ring
  rwa [h1, h2] at h

/-- **Dual spectral lower bound for `IsGamma2Approx`**: for any `±1` matrix `A`, any dual matrix
`Ψ : Matrix X Y ℝ`, and any `IsGamma2Approx α B A`,
`((α + 1) / 2) ⟨A, Ψ⟩ - ((α - 1) / 2) ‖Ψ‖₁ ≤ B * √(|X| * |Y|) * ‖Ψ‖`. -/
theorem IsGamma2Approx.dual_l2_opNorm_lower_bound
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    {α B : ℝ} {A : Matrix X Y ℝ} (hA : ∀ x y, A x y = 1 ∨ A x y = -1)
    (happrox : IsGamma2Approx α B A) (Ψ : Matrix X Y ℝ) :
    ((α + 1) / 2) * (∑ x : X, ∑ y : Y, A x y * Ψ x y) -
        ((α - 1) / 2) * (∑ x : X, ∑ y : Y, |Ψ x y|) ≤
      B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * ‖Ψ‖ := by
  rcases happrox with ⟨M, hM, hbd⟩
  have hdiff_pt (x : X) (y : Y) :
      |M x y - ((α + 1) / 2) * A x y| ≤ (α - 1) / 2 := by
    have hsq : A x y * A x y = 1 := by rcases hA x y with h | h <;> rw [h] <;> norm_num
    have ha1 : |A x y| = 1 := by rcases hA x y with h | h <;> rw [h] <;> norm_num
    have hmul : A x y * (M x y - ((α + 1) / 2) * A x y) = A x y * M x y - (α + 1) / 2 := by
      rw [mul_sub, mul_left_comm, hsq, mul_one]
    have habs : |A x y * M x y - (α + 1) / 2| ≤ (α - 1) / 2 := by
      rw [abs_le]
      exact ⟨by linarith [(hbd x y).1], by linarith [(hbd x y).2]⟩
    calc |M x y - ((α + 1) / 2) * A x y|
        = |A x y| * |M x y - ((α + 1) / 2) * A x y| := by rw [ha1, one_mul]
      _ = |A x y * (M x y - ((α + 1) / 2) * A x y)| := (abs_mul _ _).symm
      _ = |A x y * M x y - (α + 1) / 2| := by rw [hmul]
      _ ≤ (α - 1) / 2 := habs
  have hdiff_sum :
      |∑ x : X, ∑ y : Y, M x y * Ψ x y -
        ((α + 1) / 2) * (∑ x : X, ∑ y : Y, A x y * Ψ x y)| ≤
      ((α - 1) / 2) * (∑ x : X, ∑ y : Y, |Ψ x y|) := by
    have hrew :
        ∑ x : X, ∑ y : Y, M x y * Ψ x y - ((α + 1) / 2) * (∑ x : X, ∑ y : Y, A x y * Ψ x y) =
        ∑ x : X, ∑ y : Y, (M x y - ((α + 1) / 2) * A x y) * Ψ x y := by
      sum_ring
    rw [hrew, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hdiff_pt x y) (abs_nonneg _)
  have hlo :
      ((α + 1) / 2) * (∑ x : X, ∑ y : Y, A x y * Ψ x y) -
        ((α - 1) / 2) * (∑ x : X, ∑ y : Y, |Ψ x y|) ≤
      ∑ x : X, ∑ y : Y, M x y * Ψ x y := by
    linarith [(abs_le.mp hdiff_sum).1]
  exact hlo.trans ((le_abs_self _).trans (hM.abs_sum_mul_le_l2_opNorm))

/-- **Dual spectral lower bound for `gamma2Approx`** [LinialShraibman2009]: for any `±1` matrix
`A`, `α : ℝ`, and dual matrix `Ψ`,
`ENNReal.ofReal (((α + 1) / 2) ⟨A, Ψ⟩ - ((α - 1) / 2) ‖Ψ‖₁) ≤ γ₂^α(A) · √(|X| · |Y|) · ‖Ψ‖`. -/
theorem gamma2Approx_dual_l2_opNorm_lower_bound
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    {α : ℝ} {A : Matrix X Y ℝ} (hA : ∀ x y, A x y = 1 ∨ A x y = -1)
    (Ψ : Matrix X Y ℝ) :
    ENNReal.ofReal (((α + 1) / 2) * (∑ x : X, ∑ y : Y, A x y * Ψ x y) -
        ((α - 1) / 2) * (∑ x : X, ∑ y : Y, |Ψ x y|)) ≤
      gamma2Approx α A *
        ENNReal.ofReal (Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * ‖Ψ‖) := by
  set C := Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * ‖Ψ‖
  have hC_nn : 0 ≤ C := by positivity
  rcases hC_nn.eq_or_lt with hC0 | hC_pos
  · have hlhs0 : ((α + 1) / 2) * (∑ x : X, ∑ y : Y, A x y * Ψ x y) -
        ((α - 1) / 2) * (∑ x : X, ∑ y : Y, |Ψ x y|) = 0 := by
      rcases mul_eq_zero.mp hC0.symm with hsqrt | hnorm
      · have hprod : (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) = 0 := by
          have := congrArg (· ^ 2) hsqrt
          simpa [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (Fintype.card X : ℝ) * Fintype.card Y)]
            using this
        rcases mul_eq_zero.mp hprod with hX | hY
        · have : IsEmpty X := Fintype.card_eq_zero_iff.mp (Nat.cast_eq_zero.mp hX)
          simp
        · have : IsEmpty Y := Fintype.card_eq_zero_iff.mp (Nat.cast_eq_zero.mp hY)
          simp
      · have hΨ : Ψ = 0 := norm_eq_zero.mp hnorm
        simp [hΨ]
    rw [hlhs0, ENNReal.ofReal_zero]
    exact zero_le
  · have hC_ne0 : ENNReal.ofReal C ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hC_pos
    rw [← ENNReal.div_le_iff hC_ne0 ENNReal.ofReal_ne_top]
    refine le_gamma2Approx fun B hB => ?_
    have hB_nn : 0 ≤ B := let ⟨_, hM, _⟩ := hB; hM.nonneg
    rw [ENNReal.div_le_iff hC_ne0 ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul hB_nn]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [C, mul_assoc] using hB.dual_l2_opNorm_lower_bound hA Ψ)

/-! ### Section 3: Sherstov (2011) `γ₂^α`-Pattern-Matrix Lifting Theorem -/

/-- **Sherstov's `γ₂^α`-Pattern-Matrix Lifting Theorem (dual-polynomial form)**
[Sherstov, Theorem 1.1 and Section 5][Sherstov2011PatternMatrix] (combining
`gamma2Approx_dual_l2_opNorm_lower_bound` [LinialShraibman2009] with
`l2_opNorm_patternMatrix_eq`, Theorem 4.3): if `f : (Fin n → Bool) → Bool` admits a dual
polynomial `ψ` orthogonal to degree `≤ d` with advantage `γ`, then for every `1 ≤ k` and `α : ℝ`,
`ENNReal.ofReal ((((α + 1) / 2) * γ - ((α - 1) / 2)) * √(k ^ (d + 1))) ≤ γ₂^α(patternFun n k f)`.
-/
theorem gamma2Approx_patternFun_ge_of_isDualPoly {n k d : ℕ} (hk : 1 ≤ k) {α γ : ℝ}
    {f : (Fin n → Bool) → Bool} {ψ : (Fin n → Bool) → ℝ} (hdual : IsDualPoly d γ f ψ) :
    ENNReal.ofReal ((((α + 1) / 2) * γ - ((α - 1) / 2)) * Real.sqrt ((k : ℝ) ^ (d + 1))) ≤
      gamma2Approx α (signMatrix ℝ (patternFun n k f)) := by
  rcases lt_or_ge α 1 with hα | hα
  · have : Nonempty (Fin n → Fin k) := ⟨fun _ => ⟨0, hk⟩⟩
    rw [gamma2Approx_eq_top_of_lt_one hα]
    exact le_top
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let Ψ := patternMatrix n k ψ
  have hA : ∀ x y, signMatrix ℝ (patternFun n k f) x y = 1 ∨
      signMatrix ℝ (patternFun n k f) x y = -1 := fun x y => by
    rw [signMatrix_apply_eq_signVal]; cases patternFun n k f x y <;> simp [signVal]
  have hnorm_eq : ∑ x, ∑ y, |Ψ x y| = (2 : ℝ) ^ (n * k) * (k : ℝ) ^ n := by
    simpa only [Ψ, patternMatrix, Matrix.of_apply, hdual.l1_eq_one, mul_one] using
      sum_patternProj (n := n) (k := k) (fun z => |ψ z|)
  have hcorr :
      γ * ((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n) ≤
        ∑ x, ∑ y, signMatrix ℝ (patternFun n k f) x y * Ψ x y := by
    have h := sum_patternProj (n := n) (k := k) (fun z => ψ z * signVal (f z))
    have hrew : ∑ x, ∑ y, signMatrix ℝ (patternFun n k f) x y * Ψ x y =
        (2 : ℝ) ^ (n * k) * (k : ℝ) ^ n * ∑ z, ψ z * signVal (f z) := by
      rw [← h]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      simp only [Ψ, patternMatrix, patternFun, Matrix.of_apply, signMatrix_apply_eq_signVal]
      ring
    rw [hrew]
    nlinarith [hdual.corr_ge, show (0 : ℝ) ≤ (2 : ℝ) ^ (n * k) * (k : ℝ) ^ n by positivity]
  have hspec_max :
      patternSpectralMax n k ψ ≤ (1 / (2 : ℝ) ^ n) / Real.sqrt ((k : ℝ) ^ (d + 1)) := by
    have h1 := patternSpectralMax_le_of_pure_high_degree (d := d + 1) hk ψ
      fun S hS => hdual.orth S (Nat.lt_succ_iff.mp hS)
    have hexp : 𝔼 z : Fin n → Bool, |ψ z| = 1 / (2 : ℝ) ^ n := by
      rw [Fintype.expect_eq_sum_div_card, hdual.l1_eq_one]
      simp
    rwa [hexp] at h1
  obtain ⟨hcardX, hcardY⟩ := card_patternSides_real n k
  have hspec_prod :
      Real.sqrt ((Fintype.card (Fin n → Fin k → Bool) : ℝ) *
        (Fintype.card ((Fin n → Fin k) × (Fin n → Bool)) : ℝ)) * ‖Ψ‖ ≤
      ((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n) / Real.sqrt ((k : ℝ) ^ (d + 1)) := by
    rw [hcardX, hcardY, l2_opNorm_patternMatrix_eq hk ψ, ← mul_assoc,
      Real.mul_self_sqrt (by positivity)]
    calc (2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n * patternSpectralMax n k ψ
        ≤ (2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n *
            ((1 / (2 : ℝ) ^ n) / Real.sqrt ((k : ℝ) ^ (d + 1))) :=
          mul_le_mul_of_nonneg_left hspec_max (by positivity)
      _ = ((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n) / Real.sqrt ((k : ℝ) ^ (d + 1)) := by
          rw [mul_pow]; field_simp
  have hdual_lb := gamma2Approx_dual_l2_opNorm_lower_bound (α := α) hA Ψ
  have hlhs_ge :
      (((α + 1) / 2) * γ - ((α - 1) / 2)) * ((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n) ≤
      ((α + 1) / 2) * (∑ x, ∑ y, signMatrix ℝ (patternFun n k f) x y * Ψ x y) -
        ((α - 1) / 2) * (∑ x, ∑ y, |Ψ x y|) := by
    rw [hnorm_eq]
    have h1 := mul_le_mul_of_nonneg_left hcorr (by linarith : (0 : ℝ) ≤ (α + 1) / 2)
    linarith
  have hpos_q : (0 : ℝ) < ((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n) / Real.sqrt ((k : ℝ) ^ (d + 1)) := by
    positivity
  have hcomb :
      ENNReal.ofReal ((((α + 1) / 2) * γ - ((α - 1) / 2)) * ((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n)) ≤
        gamma2Approx α (signMatrix ℝ (patternFun n k f)) *
          ENNReal.ofReal (((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n) / Real.sqrt ((k : ℝ) ^ (d + 1))) :=
    (ENNReal.ofReal_le_ofReal hlhs_ge).trans
      (hdual_lb.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal hspec_prod) _))
  have hdiv := (ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.mpr hpos_q)
    ENNReal.ofReal_ne_top).mpr hcomb
  rw [← ENNReal.ofReal_div_of_pos hpos_q] at hdiv
  have hsimp :
      (((α + 1) / 2) * γ - ((α - 1) / 2)) * ((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n) /
          (((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n) / Real.sqrt ((k : ℝ) ^ (d + 1))) =
        (((α + 1) / 2) * γ - ((α - 1) / 2)) * Real.sqrt ((k : ℝ) ^ (d + 1)) := by
    field_simp
  rwa [hsimp] at hdiv

/-- **Sherstov's `γ₂^α`-Pattern-Matrix Lifting Theorem (approximate-degree form)**
[Sherstov, Theorem 1.1][Sherstov2011PatternMatrix]: if `¬ IsApproxByDegree d γ f`, then for every
`1 ≤ k` and `α : ℝ`,
`ENNReal.ofReal ((((α + 1) / 2) * γ - ((α - 1) / 2)) * √(k ^ (d + 1))) ≤ γ₂^α(patternFun n k f)`.
-/
theorem gamma2Approx_patternFun_ge_of_not_isApproxByDegree {n k d : ℕ} (hk : 1 ≤ k)
    {α γ : ℝ} {f : (Fin n → Bool) → Bool}
    (hnot : ¬ IsApproxByDegree d γ f) :
    ENNReal.ofReal ((((α + 1) / 2) * γ - ((α - 1) / 2)) * Real.sqrt ((k : ℝ) ^ (d + 1))) ≤
      gamma2Approx α (signMatrix ℝ (patternFun n k f)) := by
  rcases lt_or_ge α 1 with hα | hα
  · have : Nonempty (Fin n → Fin k) := ⟨fun _ => ⟨0, hk⟩⟩
    rw [gamma2Approx_eq_top_of_lt_one hα]
    exact le_top
  by_cases hγ : 0 ≤ γ
  · obtain ⟨ψ, hdual, _⟩ := exists_isDualPoly_of_not_isApproxByDegree hγ hnot
    exact gamma2Approx_patternFun_ge_of_isDualPoly hk hdual
  · have hcoef : ((α + 1) / 2) * γ - ((α - 1) / 2) ≤ 0 := by nlinarith
    rw [ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hcoef (Real.sqrt_nonneg _))]
    exact zero_le

/-! ### Section 4: Explicit `γ₂^α` Lower Bounds (`IP_n`, `AC⁰` Tribes, and `DISJ_N`) -/

/-- **Inner Product mod 2 (`2 ^ Ω(n)`)**: for every `n : ℕ` and every `α : ℝ`,
`ENNReal.ofReal (√(2 ^ n)) ≤ γ₂^α(signMatrix ℝ (dotProduct_n))`. -/
theorem sqrt_two_pow_le_gamma2Approx_dotProduct (n : ℕ) (α : ℝ) :
    ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ n)) ≤
      gamma2Approx α (signMatrix ℝ (fun x y : BitString n => x ⬝ᵥ y)) := by
  have h1 : Real.sqrt ((2 : ℝ) ^ n) ≤
      marginComplexity (fun x y : BitString n => x ⬝ᵥ y) := by
    simpa [Fintype.card_fin] using sqrt_two_pow_le_marginComplexity_dotProduct (ι := Fin n)
  exact (ENNReal.ofReal_le_ofReal h1).trans (marginComplexity_le_gamma2Approx α _)

/-- **Minsky–Papert `AC⁰` Tribes (`2 ^ Ω(m) = 2 ^ Ω(N^{1/3})`)**: for every `m : ℕ` and `α : ℝ`,
`ENNReal.ofReal ((1 / 2) * 2 ^ m) ≤ γ₂^α(signMatrix ℝ (patternFun (4 m³) 4 (tribes (4 m²) m)))`. -/
theorem gamma2Approx_patternFun_tribes_ge (m : ℕ) (α : ℝ) :
    ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ m) ≤
      gamma2Approx α
        (signMatrix ℝ (patternFun (m * (4 * m ^ 2)) 4 (BitString.tribes (4 * m ^ 2) m))) := by
  rcases lt_or_ge α 1 with hα | hα
  · rw [gamma2Approx_eq_top_of_lt_one hα]
    exact le_top
  by_cases hm : m = 0
  · subst hm
    simp only [pow_zero, mul_one]
    have h1 : (1 / 2 : ℝ) ≤ marginComplexity
        (patternFun (0 * (4 * 0 ^ 2)) 4 (BitString.tribes (4 * 0 ^ 2) 0)) := by
      linarith [one_le_marginComplexity
        (f := patternFun (0 * (4 * 0 ^ 2)) 4 (BitString.tribes (4 * 0 ^ 2) 0))]
    exact (ENNReal.ofReal_le_ofReal h1).trans (marginComplexity_le_gamma2Approx α _)
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    set γ : ℝ := 1 - 1 / (α + 1)
    have hα1 : 0 < α + 1 := by linarith
    have hγ_lt : γ < 1 := by
      dsimp only [γ]; linarith [div_pos one_pos hα1]
    have hnot_ptf : ¬ BitString.IsPTF (m - 1) (BitString.tribes (4 * m ^ 2) m) :=
      BitString.not_isPTF_minskyPapert_of_lt (by omega)
    have hnot_approx := not_isApproxByDegree_of_not_isPTF hγ_lt hnot_ptf
    have hlift := gamma2Approx_patternFun_ge_of_not_isApproxByDegree (k := 4) (by omega) (α := α)
      hnot_approx
    have hcoef : ((α + 1) / 2) * γ - (α - 1) / 2 = 1 / 2 := by
      dsimp only [γ]; field_simp; ring
    have hpow : Real.sqrt (((4 : ℕ) : ℝ) ^ (m - 1 + 1)) = (2 : ℝ) ^ m := by
      rw [Nat.cast_ofNat, Nat.sub_add_cancel hm1, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
        mul_comm 2 m, pow_mul, Real.sqrt_sq (by positivity)]
    rwa [hcoef, hpow] at hlift

/-- **Nisan–Szegedy `Ω(√n)` approximate-degree lower bound for `NOR_n`** [NisanSzegedy1994]:
if `2 * d ^ 2 < (1 - ε) * n`, then `NOR_n` cannot be `ε`-approximated by any real polynomial of
degree at most `d`. -/
theorem not_isApproxByDegree_nor {n d : ℕ} {ε : ℝ}
    (hd : 2 * (d : ℝ) ^ 2 < (1 - ε) * n) :
    ¬ IsApproxByDegree d ε (fun z : BitString n => decide (∀ i : Fin n, z i = false)) := by
  intro ⟨p, hp_deg, hp_err⟩
  let q : BitString n → ℝ := (1 / 2 : ℝ) • (p + fun _ => (1 : ℝ))
  have hq_deg : q ∈ BitString.lowDegree ℝ (Fin n) d :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ hp_deg (BitString.const_mem_lowDegree d 1))
  have hq_err (z : BitString n) :
      |q z - BitString.bitVal ℝ (threshold n 1 z)| ≤ ε / 2 := by
    have hnot : decide (∀ i : Fin n, z i = false) = !threshold n 1 z := by
      rw [threshold_one_right, ← decide_not, decide_eq_decide]
      simp
    have hsign : signVal (decide (∀ i : Fin n, z i = false)) =
        2 * BitString.bitVal ℝ (threshold n 1 z) - 1 := by
      rw [hnot]
      cases threshold n 1 z <;> norm_num [signVal]
    have herr := hp_err z
    rw [hsign, abs_sub_comm] at herr
    have hsub : q z - BitString.bitVal ℝ (threshold n 1 z) =
        (p z - (2 * BitString.bitVal ℝ (threshold n 1 z) - 1)) / 2 := by
      simp only [q, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hns := QueryComplexity.one_sub_two_mul_mul_blockSensitivity_le_of_mem_lowDegree hq_deg hq_err
  rw [QueryComplexity.blockSensitivity_threshold_one_right] at hns
  linarith

/-- Exact embedding of `patternFun n 4 NOR_n` as a submatrix of `disjointness N` whenever
`8 * n ≤ N`. -/
private def disjEmbedAlice {n N : ℕ} (x : Fin n → Fin 4 → Bool) : BitString N :=
  fun idx =>
    if hlt : idx.val < 8 * n then
      let i : Fin n := ⟨idx.val / 8, Nat.div_lt_of_lt_mul (by omega)⟩
      let j : Fin 4 := ⟨(idx.val % 8) / 2, by omega⟩
      let b : Bool := decide (idx.val % 2 = 1)
      x i j == b
    else false

private def disjEmbedBob {n N : ℕ}
    (y : (Fin n → Fin 4) × (Fin n → Bool)) : BitString N :=
  fun idx =>
    if hlt : idx.val < 8 * n then
      let i : Fin n := ⟨idx.val / 8, Nat.div_lt_of_lt_mul (by omega)⟩
      let j : Fin 4 := ⟨(idx.val % 8) / 2, by omega⟩
      let b : Bool := decide (idx.val % 2 = 1)
      (j == y.1 i) && (b == !y.2 i)
    else false

private theorem disjointness_disjEmbed {n N : ℕ} (h : 8 * n ≤ N)
    (x : Fin n → Fin 4 → Bool) (y : (Fin n → Fin 4) × (Fin n → Bool)) :
    disjointness (disjEmbedAlice (N := N) x) (disjEmbedBob (N := N) y) =
      patternFun n 4 (fun z : BitString n => decide (∀ i : Fin n, z i = false)) x y := by
  unfold disjointness patternFun patternProj
  refine decide_eq_decide.mpr ?_
  constructor
  · intro hall i
    let b : Bool := !y.2 i
    let idx : Fin N := ⟨8 * i.val + 2 * (y.1 i).val + if b then 1 else 0, by
      have hi := i.isLt; have hj := (y.1 i).isLt; cases b <;> simp <;> omega⟩
    have hlt : idx.val < 8 * n := by
      dsimp only [idx]; have hi := i.isLt; have hj := (y.1 i).isLt; cases b <;> simp <;> omega
    have hdiv8 : idx.val / 8 = i.val := by
      dsimp only [idx]
      have hj := (y.1 i).isLt
      have hrem : 2 * (y.1 i).val + (if b then 1 else 0) < 8 := by cases b <;> simp <;> omega
      rw [add_assoc, Nat.mul_add_div (by omega : 0 < 8), Nat.div_eq_of_lt hrem, add_zero]
    have hmod8 : idx.val % 8 = 2 * (y.1 i).val + if b then 1 else 0 := by
      dsimp only [idx]
      have hj := (y.1 i).isLt
      have hrem : 2 * (y.1 i).val + (if b then 1 else 0) < 8 := by cases b <;> simp <;> omega
      rw [add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
    have hdiv2 : (idx.val % 8) / 2 = (y.1 i).val := by
      rw [hmod8]
      have hb2 : (if b then 1 else 0) < 2 := by cases b <;> decide
      rw [Nat.mul_add_div (by omega : 0 < 2), Nat.div_eq_of_lt hb2, add_zero]
    have hmod2 : decide (idx.val % 2 = 1) = b := by
      have aux : ∀ (m : ℕ) (c : Bool), decide ((2 * m + if c then 1 else 0) % 2 = 1) = c := by
        intro m c; cases c <;> simp
      simpa only [idx, show 8 * i.val + 2 * (y.1 i).val = 2 * (4 * i.val + (y.1 i).val) by omega]
        using aux (4 * i.val + (y.1 i).val) b
    have hidx := hall idx
    simp only [disjEmbedAlice, disjEmbedBob, hlt, ↓reduceDIte, hmod2] at hidx
    have hfi : (⟨idx.val / 8, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin n) = i := Fin.ext hdiv8
    have hfj : (⟨(idx.val % 8) / 2, by omega⟩ : Fin 4) = y.1 i := Fin.ext hdiv2
    rw [hfi, hfj] at hidx
    dsimp only [b] at hidx
    cases hx : x i (y.1 i) <;> cases hw : y.2 i <;> simp_all
  · intro hall idx
    by_cases hlt : idx.val < 8 * n
    · simp only [disjEmbedAlice, disjEmbedBob, hlt, ↓reduceDIte]
      set i : Fin n := ⟨idx.val / 8, Nat.div_lt_of_lt_mul (by omega)⟩
      set j : Fin 4 := ⟨(idx.val % 8) / 2, by omega⟩
      set b : Bool := decide (idx.val % 2 = 1)
      by_cases hj : j = y.1 i
      · rw [hj]
        have hi := hall i
        cases hx : x i (y.1 i) <;> cases hw : y.2 i <;> cases hb : b <;> simp_all
      · simp [hj]
    · simp [disjEmbedAlice, hlt]

/-- **Set Disjointness `γ₂^α` lower bound (general `α : ℝ`)**: for any `α : ℝ` and `d, N : ℕ`
with `2 * (α + 1) * d ^ 2 < N / 8`,
`ENNReal.ofReal ((1 / 2) * 2 ^ (d + 1)) ≤ γ₂^α(signMatrix ℝ (disjointness : BitString N → ...))`. -/
theorem gamma2Approx_disjointness_ge {N d : ℕ} {α : ℝ}
    (hd : 2 * (α + 1) * (d : ℝ) ^ 2 < (N / 8 : ℕ)) :
    ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (d + 1)) ≤
      gamma2Approx α (signMatrix ℝ (disjointness : BitString N → BitString N → Bool)) := by
  rcases lt_or_ge α 1 with hα | hα
  · rw [gamma2Approx_eq_top_of_lt_one hα]
    exact le_top
  set n := N / 8
  have hfit : 8 * n ≤ N := Nat.mul_div_le N 8
  set γ : ℝ := 1 - 1 / (α + 1)
  have hα1 : 0 < α + 1 := by linarith
  have hd_nor : 2 * (d : ℝ) ^ 2 < (1 - γ) * n := by
    have h1g : 1 - γ = 1 / (α + 1) := by dsimp only [γ]; ring
    rw [h1g, one_div_mul_eq_div, lt_div_iff₀ hα1]
    linarith
  have hnot := not_isApproxByDegree_nor hd_nor
  have hlift := gamma2Approx_patternFun_ge_of_not_isApproxByDegree (k := 4) (by omega) (α := α)
    hnot
  have hcoef : ((α + 1) / 2) * γ - (α - 1) / 2 = 1 / 2 := by dsimp only [γ]; field_simp; ring
  have hpow : Real.sqrt (((4 : ℕ) : ℝ) ^ (d + 1)) = (2 : ℝ) ^ (d + 1) := by
    rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 (d + 1), pow_mul,
      Real.sqrt_sq (by positivity)]
  rw [hcoef, hpow] at hlift
  have hsubmat :
      signMatrix ℝ (patternFun n 4 (fun z : BitString n => decide (∀ i : Fin n, z i = false))) =
      (signMatrix ℝ (disjointness : BitString N → BitString N → Bool)).submatrix
        (disjEmbedAlice (N := N)) (disjEmbedBob (N := N)) := by
    ext x y
    simp only [Matrix.submatrix_apply, signMatrix_apply_eq_signVal, disjointness_disjEmbed hfit]
  exact hlift.trans
    (hsubmat ▸ gamma2Approx_comp_le (disjEmbedAlice (N := N)) (disjEmbedBob (N := N)))

/-- **Closed-form `γ₂^3(DISJ_N) ≥ (1 / 2) * 2 ^ √(N / 80)` lower bound for all `N : ℕ`**
[Sherstov2011PatternMatrix][LinialShraibman2009]: immediately gives `2 ^ Ω(√N)` approximate
factorization norm for Set Disjointness, matching Razborov (2003) / Sherstov (2011). -/
theorem gamma2Approx_three_disjointness_ge (N : ℕ) :
    ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (Nat.sqrt (N / 80))) ≤
      gamma2Approx 3 (signMatrix ℝ (disjointness : BitString N → BitString N → Bool)) := by
  by_cases hN : N < 80
  · have hq : N / 80 = 0 := Nat.div_eq_of_lt hN
    rw [hq, Nat.sqrt_zero, pow_zero, mul_one]
    have h1 : (1 / 2 : ℝ) ≤ marginComplexity (disjointness : BitString N → BitString N → Bool) := by
      linarith [one_le_marginComplexity (f := (disjointness : BitString N → BitString N → Bool))]
    exact (ENNReal.ofReal_le_ofReal h1).trans (marginComplexity_le_gamma2Approx 3 _)
  · push Not at hN
    set s := Nat.sqrt (N / 80)
    have hs_pos : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
    set d := s - 1
    have hd_succ : d + 1 = s := Nat.sub_add_cancel hs_pos
    have hd_lt : 2 * (3 + 1 : ℝ) * (d : ℝ) ^ 2 < ((N / 8 : ℕ) : ℝ) := by
      have hd_nat : 8 * d ^ 2 < N / 8 := by
        have hlt_s : d < s := by omega
        have hsq_s : s * s ≤ N / 80 := Nat.sqrt_le (N / 80)
        have hsq_d : d ^ 2 < N / 80 := by nlinarith
        omega
      cast_linarith [hd_nat]
    simpa only [hd_succ] using gamma2Approx_disjointness_ge (N := N) (d := d) (α := 3) hd_lt

/-- **End-to-end `γ₂^3` lower bound on public-coin Set Disjointness (`R_{1/3}(DISJ_N) = Ω(√N)`)**:
combining `gamma2Approx_three_disjointness_ge` with
`PublicCoin.gamma2Approx_three_le_of_ecomplexityFun_one_third_le`. -/
theorem PublicCoin.sqrt_disjointness_le_ecomplexityFun_via_gamma2 {N c : ℕ}
    (hc : PublicCoin.ecomplexityFun (1 / 3) (disjointness : BitString N → BitString N → Bool) ≤ c) :
    (2 : ℝ) ^ (Nat.sqrt (N / 80)) ≤ 6 * Real.sqrt ((2 : ℝ) ^ c) := by
  have hlb := gamma2Approx_three_disjointness_ge N
  have hub := PublicCoin.gamma2Approx_three_le_of_ecomplexityFun_one_third_le hc
  have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hlb.trans hub)
  linarith

end Cslib.Communication
