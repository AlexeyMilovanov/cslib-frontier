/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import CslibFrontier.Foundations.Analysis.Calculus.Taylor
import CslibFrontier.Foundations.Analysis.Complex.HolomorphicIntegral
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Probability.Gaussian.ExpSq
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strip analyticity, Gaussian exponential moments, and the second-order Hessian dichotomy

Formalizes the second invariance property of Section 4 (Lemma 4.8, equation (4.1), and the
definite-`Θ` non-vanishing dichotomy, pp. 19–20) and the line-Taylor bounds of Section 7.3
(Lemmas 7.12(a)–(b) and Proposition 7.13(a), p. 32) of the fourth paper of `anthropics/formal-math`
(*Public-key encryption from GapSVP, classically*, commit `6bb031d7`, adapted from
`QL.P04.State.Smooth` and `QL.P04.Prelim.Average`):

1. **Gaussian quadratic exponential moments (Lemma 4.8 proof, p. 20):**
   - `ProbabilityTheory.integral_exp_mul_norm_sq_multivariateGaussian_le`: for `S.PosSemidef` and
     `2 * c * S.trace < 1`, `∫ x, exp (c * ‖x‖²) ∂multivariateGaussian 0 S ≤
     (√(1 - 2 * c * S.trace))⁻¹` (reusing `ProbabilityTheory.integrable_exp_mul_sq_gaussianReal`
     and `ProbabilityTheory.integral_exp_mul_sq_gaussianReal` from
     `CslibFrontier.Foundations.Probability.Gaussian.ExpSq`).
2. **Strip analyticity and Section 7.3 Taylor bounds (Lemma 4.8, p. 19; Section 7.3, p. 32):**
   - `ProbabilityTheory.HasStripExtension`: functions `a : E → ℝ` bounded by `C` extending
     holomorphically along every unit line `x + ξ • v` to a strip strictly containing
     `{|ξ.im| ≤ r}` with modulus at most `C`.
   - Consequences: line smoothness (`HasStripExtension.contDiff_line`), Cauchy derivative bounds
     (`HasStripExtension.abs_iteratedDeriv_line_le`), line Taylor remainders
     (`HasStripExtension.abs_sub_taylor_line_le`), central-difference accuracy
     (`HasStripExtension.abs_centralDiff_sub_deriv_le`, Lemma 7.12(a)), small-oscillation first-
     and second-derivative bounds (`HasStripExtension.abs_deriv_le_of_oscillation`,
     `HasStripExtension.abs_second_deriv_le_of_oscillation`, Proposition 7.13(a)), and the
     grid-point mean-value bound (`HasStripExtension.exists_grid_deriv_ge`, Lemma 7.12(b)).
3. **Equation (4.1) and the two-invariance dichotomy (p. 20):**
   - `ProbabilityTheory.half_second_deriv_eq_trace_of_firstOrderExpansion`: equation (4.1),
     `(1 / 2) ∂_v² a(0) = κ_val * tr(Θ vᵀ v)` whenever `a x = B (κ_val • (xᵀ x))` and `B` admits a
     first-order PSD expansion with operator `Θ`.
   - `ProbabilityTheory.two_invariance_dichotomy`: uniting almost-periodicity along a unit
     direction `v` with equation (4.1) and `±τ`-definiteness yields `κ_val * τ ≤ (1 + C) * √ε / r²`.

## Main definitions

* `ProbabilityTheory.HasStripExtension`: functions on a real normed space extending holomorphically
  to a strip of half-width `r` with modulus at most `C` along every unit line.

## Main results

* `ProbabilityTheory.integral_exp_mul_norm_sq_multivariateGaussian_le`: multivariate Gaussian
  quadratic exponential moment bound.
* `ProbabilityTheory.HasStripExtension.contDiff_line`,
  `ProbabilityTheory.HasStripExtension.abs_iteratedDeriv_line_le`,
  `ProbabilityTheory.HasStripExtension.abs_sub_taylor_line_le`,
  `ProbabilityTheory.HasStripExtension.abs_centralDiff_sub_deriv_le`,
  `ProbabilityTheory.HasStripExtension.abs_deriv_le_of_oscillation`,
  `ProbabilityTheory.HasStripExtension.abs_second_deriv_le_of_oscillation`,
  `ProbabilityTheory.HasStripExtension.exists_grid_deriv_ge`: strip-analyticity and Section 7.3
  Taylor bounds.
* `ProbabilityTheory.half_second_deriv_eq_trace_of_firstOrderExpansion`,
  `ProbabilityTheory.two_invariance_dichotomy`: equation (4.1) and the quantitative dichotomy.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology Matrix
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Nat

namespace ProbabilityTheory

/-! ### Gaussian quadratic exponential moments -/

private theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (hsign : (∀ i ∈ s, 0 ≤ a i) ∨ (∀ i ∈ s, a i ≤ 0)) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, sub_zero, Finset.prod_empty, le_refl]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hi1 : a i ≤ 1 := h1 i (Finset.mem_insert_self i s)
    have hs1 : ∀ j ∈ s, a j ≤ 1 := fun j hj => h1 j (Finset.mem_insert_of_mem hj)
    have hprod_nn : 0 ≤ a i * ∑ j ∈ s, a j ∧ ((∀ j ∈ s, 0 ≤ a j) ∨ (∀ j ∈ s, a j ≤ 0)) := by
      rcases hsign with hnn | hnp
      · have hs0 : ∀ j ∈ s, 0 ≤ a j := fun j hj => hnn j (Finset.mem_insert_of_mem hj)
        exact ⟨mul_nonneg (hnn i (Finset.mem_insert_self i s)) (Finset.sum_nonneg hs0), Or.inl hs0⟩
      · have hs0 : ∀ j ∈ s, a j ≤ 0 := fun j hj => hnp j (Finset.mem_insert_of_mem hj)
        exact ⟨mul_nonneg_of_nonpos_of_nonpos (hnp i (Finset.mem_insert_self i s))
          (Finset.sum_nonpos hs0), Or.inr hs0⟩
    have hih := ih hprod_nn.2 hs1
    nlinarith [hprod_nn.1]

private theorem norm_sq_toEuclideanCLM_sqrt_eigenvectorBasis {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (y : ι → ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
      (∑ i, y i • hS.isHermitian.eigenvectorBasis i)‖ ^ 2 =
      ∑ i, hS.isHermitian.eigenvalues i * y i ^ 2 := by
  let b := hS.isHermitian.eigenvectorBasis
  let d := hS.isHermitian.eigenvalues
  have hinner (x : EuclideanSpace ℝ ι) :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x‖ ^ 2 =
        ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) S x⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left,
      IsSelfAdjoint.adjoint_eq ((CFC.sqrt_nonneg _).isSelfAdjoint.map _),
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      CFC.sqrt_mul_sqrt_self _ hS.nonneg, real_inner_comm]
  have hSy : Matrix.toEuclideanCLM (𝕜 := ℝ) S (∑ i, y i • b i) = ∑ i, (d i * y i) • b i := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, show Matrix.toEuclideanCLM (𝕜 := ℝ) S (b i) = d i • b i from by
      change WithLp.toLp 2 (S *ᵥ (b i).ofLp) = _
      rw [hS.isHermitian.mulVec_eigenvectorBasis]
      rfl, smul_smul, mul_comm]
  have horth := orthonormal_iff_ite.mp hS.isHermitian.eigenvectorBasis.orthonormal
  rw [hinner, hSy, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [b, d, inner_sum, inner_smul_left, inner_smul_right, conj_trivial, horth,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-- Quadratic exponential moment of a centered multivariate Gaussian (Paper 4, Lemma 4.8 proof,
p. 20, paralleling `ProbabilityTheory.integral_exp_mul_sq_gaussianReal`): for `S.PosSemidef` and
`2 * c * S.trace < 1`, under `multivariateGaussian 0 S` we have
`E[exp(c ‖X‖²)] ≤ (√(1 - 2 c tr S))⁻¹`. -/
theorem integral_exp_mul_norm_sq_multivariateGaussian_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {c : ℝ}
    (htr : 2 * c * S.trace < 1) :
    let μ := multivariateGaussian 0 S
    Integrable (fun x => exp (c * ‖x‖ ^ 2)) μ ∧
      ∫ x, exp (c * ‖x‖ ^ 2) ∂μ ≤ (√(1 - 2 * c * S.trace))⁻¹ := by
  intro μ
  let b := hS.isHermitian.eigenvectorBasis
  let d := hS.isHermitian.eigenvalues
  have hd_nn : ∀ i, 0 ≤ d i := fun i => hS.eigenvalues_nonneg i
  have hd_sum : ∑ i, d i = S.trace := hS.isHermitian.trace_eq_sum_eigenvalues.symm
  have hd_lt : ∀ i, c * d i < 1 / 2 := fun i => by
    rcases le_or_gt 0 c with hc | hc
    · have hle : d i ≤ S.trace :=
        (Finset.single_le_sum (fun j _ => hd_nn j) (Finset.mem_univ i)).trans_eq hd_sum
      nlinarith
    · nlinarith [hd_nn i]
  have hd_lt' (i : ι) : c * d i * (1 : ℝ≥0) < 1 / 2 := by
    simpa only [NNReal.coe_one, mul_one] using hd_lt i
  let ψ : (ι → ℝ) → EuclideanSpace ℝ ι := fun y =>
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (∑ i, y i • b i)
  have hψ : Measurable ψ :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)).continuous.measurable.comp
      (Finset.measurable_sum Finset.univ fun i _ =>
        (measurable_pi_apply i).smul_const (b i))
  have hmap : μ = (Measure.pi fun _ : ι => gaussianReal 0 1).map ψ := by
    change (stdGaussian _).map (fun x => 0 + _) = _
    simp only [zero_add]
    rw [stdGaussian_eq_map_pi_orthonormalBasis b, Measure.map_map (by fun_prop)
      (Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).smul_const (b i))]
    rfl
  have hcomp (y : ι → ℝ) : exp (c * ‖ψ y‖ ^ 2) = ∏ i, exp ((c * d i) * y i ^ 2) := by
    rw [norm_sq_toEuclideanCLM_sqrt_eigenvectorBasis hS y, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    ring
  have hmeas_f : AEStronglyMeasurable (fun x : EuclideanSpace ℝ ι => exp (c * ‖x‖ ^ 2)) μ :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).aestronglyMeasurable
  rw [hmap] at hmeas_f ⊢
  rw [integrable_map_measure hmeas_f hψ.aemeasurable, integral_map hψ.aemeasurable hmeas_f]
  simp only [Function.comp_def, hcomp]
  refine ⟨Integrable.fintype_prod
    (f := fun i (t : ℝ) => exp ((c * d i) * t ^ 2)) fun i =>
      integrable_exp_mul_sq_gaussianReal (hd_lt' i), ?_⟩
  rw [integral_fintype_prod_eq_prod fun i (t : ℝ) => exp ((c * d i) * t ^ 2)]
  simp only [fun i => integral_exp_mul_sq_gaussianReal (hd_lt' i), NNReal.coe_one, mul_one]
  rw [Finset.prod_inv_distrib, ← Real.sqrt_prod _ fun i _ => by linarith [hd_lt i]]
  refine inv_anti₀ (Real.sqrt_pos.mpr (sub_pos.mpr htr)) (Real.sqrt_le_sqrt ?_)
  have hsum_eq : 2 * c * S.trace = ∑ i, 2 * (c * d i) := by
    rw [← hd_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum_eq]
  refine one_sub_sum_le_prod_one_sub Finset.univ ?_ fun i _ => by linarith [hd_lt i]
  rcases le_or_gt 0 c with hc | hc
  · exact Or.inl fun i _ => by nlinarith [hd_nn i]
  · exact Or.inr fun i _ => by nlinarith [hd_nn i]

/-! ### Strip analyticity and Section 7.3 Taylor bounds -/

/-- Strip analyticity (Paper 4, Lemma 4.8, p. 19): a function `a : E → ℝ` bounded in absolute
value by `C` whose restriction `ξ ↦ a (x + ξ • v)` along every unit line extends holomorphically
to an open strip strictly containing `{ξ : ℂ | |ξ.im| ≤ r}`, bounded in modulus by `C` on
`{ξ : ℂ | |ξ.im| ≤ r}`. -/
structure HasStripExtension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E → ℝ) (C r : ℝ) : Prop where
  radius_pos : 0 < r
  abs_le : ∀ x : E, |a x| ≤ C
  exists_holomorphic : ∀ (x v : E), ‖v‖ = 1 →
    ∃ (U : ℂ → ℂ) (R : ℝ), r < R ∧ DifferentiableOn ℂ U {ξ : ℂ | |ξ.im| < R} ∧
      (∀ ξ : ℝ, U ξ = a (x + ξ • v)) ∧ ∀ ξ : ℂ, |ξ.im| ≤ r → ‖U ξ‖ ≤ C

namespace HasStripExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E → ℝ} {C r : ℝ}

private theorem isOpen_strip (R : ℝ) : IsOpen {ξ : ℂ | |ξ.im| < R} :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

private theorem abs_iteratedDeriv_line_unit (h : HasStripExtension a C r) (x : E) {v : E}
    (hv : ‖v‖ = 1) (j : ℕ) (t : ℝ) :
    |iteratedDeriv j (fun ξ : ℝ => a (x + ξ • v)) t| ≤ C * j ! / r ^ j := by
  obtain ⟨U, R, hR, hU, hreal, hbound⟩ := h.exists_holomorphic x v hv
  have hline : (fun ξ : ℝ => a (x + ξ • v)) = fun ξ : ℝ => (U ξ).re :=
    funext fun ξ => by rw [hreal, Complex.ofReal_re]
  have him {ξ : ℂ} (hξ : dist ξ t ≤ r) : |ξ.im| ≤ r := by
    have h1 : |(ξ - t).im| ≤ ‖ξ - t‖ := Complex.abs_im_le_norm _
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, ← Complex.dist_eq] at h1
    exact h1.trans hξ
  rw [hline]
  refine (Complex.abs_iteratedDeriv_re_le h.radius_pos
    (hU.diffContOnCl_ball fun ξ hξ => (him (Metric.mem_closedBall.mp hξ)).trans_lt hR)
    (fun ξ hξ => hbound ξ (him (Metric.mem_sphere.mp hξ).le)) j).trans_eq ?_
  ring

/-- Every line restriction `ξ ↦ a (x + ξ • v)` of a strip-analytic function is `ContDiff ℝ n`
for every `n : WithTop ℕ∞` (including `∞` and `ω`). -/
theorem contDiff_line (h : HasStripExtension a C r) (x v : E) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun ξ : ℝ => a (x + ξ • v)) := by
  by_cases hv : ‖v‖ = 0
  · obtain rfl := norm_eq_zero.mp hv
    simp only [smul_zero, add_zero]
    exact contDiff_const
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    let u : E := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
    obtain ⟨U, R, hR, hU, hreal, -⟩ := h.exists_holomorphic x u hu
    have hline : (fun ξ : ℝ => a (x + ξ • u)) = fun ξ : ℝ => (U ξ).re :=
      funext fun ξ => by rw [hreal, Complex.ofReal_re]
    have hsm : ContDiff ℝ n (fun ξ : ℝ => a (x + ξ • u)) := by
      rw [hline, contDiff_iff_contDiffAt]
      intro ξ
      exact ((hU.contDiffOn (isOpen_strip R)).contDiffAt
        ((isOpen_strip R).mem_nhds (by
          simp only [Set.mem_ofPred_eq, Complex.ofReal_im, abs_zero]
          exact h.radius_pos.trans hR))).real_of_complex
    have hcomp : (fun ξ : ℝ => a (x + ξ • v)) =
        (fun t : ℝ => a (x + t • u)) ∘ fun ξ : ℝ => ξ * ‖v‖ := by
      funext ξ
      simp only [Function.comp_apply, u, smul_smul, mul_assoc, mul_inv_cancel₀ hv_pos.ne', mul_one]
    rw [hcomp]
    exact hsm.comp (contDiff_id.mul contDiff_const)

/-- Cauchy directional-derivative bound (Paper 4, Lemma 4.8, p. 19):
`|∂_v^j a(x)| ≤ C * j! * (‖v‖ / r)^j` (giving `2 * j! * ‖v‖^j` at `C = 2, r = 1`). -/
theorem abs_iteratedDeriv_line_le (h : HasStripExtension a C r) (x v : E) (j : ℕ) :
    |iteratedDeriv j (fun ξ : ℝ => a (x + ξ • v)) 0| ≤ C * j ! * (‖v‖ / r) ^ j := by
  by_cases hv : ‖v‖ = 0
  · obtain rfl := norm_eq_zero.mp hv
    simp only [smul_zero, add_zero, norm_zero, zero_div]
    cases j with
    | zero =>
      simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero]
      exact h.abs_le x
    | succ j =>
      rw [iteratedDeriv_succ', deriv_const', show (fun _ : ℝ => (0 : ℝ)) = 0 from rfl,
        iteratedDeriv_const_zero, abs_zero, zero_pow (Nat.succ_ne_zero j), mul_zero]
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    let u : E := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
    have hcomp : (fun ξ : ℝ => a (x + ξ • v)) =
        fun ξ : ℝ => (fun t : ℝ => a (x + t • u)) (‖v‖ * ξ) := by
      funext ξ
      simp only [u, smul_smul, mul_comm ‖v‖ ξ, mul_assoc, mul_inv_cancel₀ hv_pos.ne', mul_one]
    rw [hcomp, congrFun (iteratedDeriv_comp_const_mul (h.contDiff_line x u j) ‖v‖) 0,
      mul_zero, abs_mul, abs_pow, abs_of_pos hv_pos]
    have hbd := h.abs_iteratedDeriv_line_unit x hu j 0
    calc ‖v‖ ^ j * |iteratedDeriv j (fun t : ℝ => a (x + t • u)) 0|
        ≤ ‖v‖ ^ j * (C * j ! / r ^ j) :=
          mul_le_mul_of_nonneg_left hbd (pow_nonneg hv_pos.le j)
      _ = C * j ! * (‖v‖ / r) ^ j := by
            rw [div_pow]
            ring

/-- Line Taylor remainder for a strip-analytic function along any unit direction `v`. -/
theorem abs_sub_taylor_line_le (h : HasStripExtension a C r) (x : E) {v : E} (hv : ‖v‖ = 1)
    (j : ℕ) (δ : ℝ) :
    |a (x + δ • v) - ∑ i ∈ Finset.range (j + 1),
        iteratedDeriv i (fun ξ : ℝ => a (x + ξ • v)) 0 * δ ^ i / i !| ≤
      C * (|δ| / r) ^ (j + 1) := by
  have hrem := abs_sub_sum_iteratedDeriv_le (h.contDiff_line x v (j + 1))
    (fun t => h.abs_iteratedDeriv_line_unit x hv (j + 1) t) 0 δ
  simp only [zero_add] at hrem
  refine hrem.trans_eq ?_
  have hf : ((j + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hr : r ^ (j + 1) ≠ 0 := pow_ne_zero _ h.radius_pos.ne'
  rw [div_pow]
  field_simp [hf, hr]

private theorem abs_sub_taylor_line_pair (h : HasStripExtension a C r) (x : E) {v : E}
    (hv : ‖v‖ = 1) (j : ℕ) (δ : ℝ) :
    let T (t : ℝ) : ℝ := ∑ i ∈ Finset.range (j + 1),
      iteratedDeriv i (fun ξ : ℝ => a (x + ξ • v)) 0 * t ^ i / (i ! : ℝ)
    |a (x + δ • v) - T δ| ≤ C * (|δ| / r) ^ (j + 1) ∧
      |a (x - δ • v) - T (-δ)| ≤ C * (|δ| / r) ^ (j + 1) := by
  refine ⟨h.abs_sub_taylor_line_le x hv j δ, ?_⟩
  have h1 := h.abs_sub_taylor_line_le x hv j (-δ)
  rwa [neg_smul, ← sub_eq_add_neg, abs_neg] at h1

/-- Central difference quotient bound (Paper 4, Section 7.3, Lemma 7.12(a), p. 32):
for `‖v‖ = 1` and `δ ≠ 0`, `|(a(x + δ v) - a(x - δ v)) / (2δ) - ∂_v a(x)| ≤ (C / r³) δ²`. -/
theorem abs_centralDiff_sub_deriv_le (h : HasStripExtension a C r) (x : E) {v : E}
    (hv : ‖v‖ = 1) {δ : ℝ} (hδ : δ ≠ 0) :
    |(a (x + δ • v) - a (x - δ • v)) / (2 * δ) -
        deriv (fun ξ : ℝ => a (x + ξ • v)) 0| ≤ C / r ^ 3 * δ ^ 2 := by
  let T (t : ℝ) : ℝ := ∑ i ∈ Finset.range 3,
    iteratedDeriv i (fun ξ : ℝ => a (x + ξ • v)) 0 * t ^ i / (i ! : ℝ)
  obtain ⟨hfwd, hbwd⟩ := h.abs_sub_taylor_line_pair x hv 2 δ
  have hodd : T δ - T (-δ) = 2 * δ * deriv (fun ξ : ℝ => a (x + ξ • v)) 0 := by
    simp only [T, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_one, Nat.factorial]
    ring
  have h2δ : 0 < 2 * |δ| := by positivity
  calc |(a (x + δ • v) - a (x - δ • v)) / (2 * δ) -
          deriv (fun ξ : ℝ => a (x + ξ • v)) 0|
      = |(a (x + δ • v) - T δ - (a (x - δ • v) - T (-δ))) / (2 * δ)| := by
          congr 1
          rw [sub_sub_sub_comm, hodd]
          field_simp [hδ]
    _ ≤ (|a (x + δ • v) - T δ| + |a (x - δ • v) - T (-δ)|) / (2 * |δ|) := by
          rw [abs_div, abs_mul, abs_two]
          exact div_le_div_of_nonneg_right (abs_sub _ _) h2δ.le
    _ ≤ (C * (|δ| / r) ^ 3 + C * (|δ| / r) ^ 3) / (2 * |δ|) :=
          div_le_div_of_nonneg_right (add_le_add hfwd hbwd) h2δ.le
    _ = C / r ^ 3 * δ ^ 2 := by
          have hr : r ≠ 0 := h.radius_pos.ne'
          rw [← sq_abs δ]
          field_simp [abs_ne_zero.mpr hδ, hr]
          ring

/-- Small oscillation forces small first derivative (Paper 4, Section 7.3, Proposition 7.13(a)):
if `|a(x + ξ v) - a(x)| ≤ ε` for all `ξ : ℝ` (`‖v‖ = 1`), then
`|∂_v a(x)| ≤ (1 + C / r²) √ε` (giving `3 √ε` at `C = 2, r = 1`). -/
theorem abs_deriv_le_of_oscillation (h : HasStripExtension a C r) (x : E) {v : E}
    (hv : ‖v‖ = 1) {ε : ℝ} (hosc : ∀ ξ : ℝ, |a (x + ξ • v) - a x| ≤ ε) :
    |deriv (fun ξ : ℝ => a (x + ξ • v)) 0| ≤ (1 + C / r ^ 2) * √ε := by
  have hε0 : 0 ≤ ε := by
    have h0 := hosc 0
    simpa only [zero_smul, add_zero, sub_self, abs_zero] using h0
  rcases hε0.eq_or_lt with rfl | hε
  · have hconst : (fun ξ : ℝ => a (x + ξ • v)) = fun _ => a x :=
      funext fun ξ => sub_eq_zero.mp (abs_nonpos_iff.mp (hosc ξ))
    rw [hconst, deriv_const, abs_zero, Real.sqrt_zero, mul_zero]
  have hsq : 0 < √ε := Real.sqrt_pos.mpr hε
  have htay : |a (x + √ε • v) - a x - deriv (fun ξ : ℝ => a (x + ξ • v)) 0 * √ε| ≤
      C * (√ε / r) ^ 2 := by
    have h1 := h.abs_sub_taylor_line_le x hv 1 (√ε)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, iteratedDeriv_one, zero_smul, add_zero, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, div_one, abs_of_pos hsq] at h1
    rwa [← sub_sub] at h1
  calc |deriv (fun ξ : ℝ => a (x + ξ • v)) 0|
      = |(a (x + √ε • v) - a x) -
          (a (x + √ε • v) - a x - deriv (fun ξ : ℝ => a (x + ξ • v)) 0 * √ε)| / √ε := by
          rw [sub_sub_cancel, abs_mul, abs_of_pos hsq, mul_div_cancel_right₀ _ hsq.ne']
    _ ≤ (|a (x + √ε • v) - a x| +
          |a (x + √ε • v) - a x - deriv (fun ξ : ℝ => a (x + ξ • v)) 0 * √ε|) / √ε :=
          div_le_div_of_nonneg_right (abs_sub _ _) hsq.le
    _ ≤ (ε + C * (√ε / r) ^ 2) / √ε :=
          div_le_div_of_nonneg_right (add_le_add (hosc (√ε)) htay) hsq.le
    _ = (1 + C / r ^ 2) * √ε := by
          rw [div_pow, Real.sq_sqrt hε.le]
          have hr : r ≠ 0 := h.radius_pos.ne'
          field_simp [hsq.ne', hr]
          rw [Real.sq_sqrt hε.le]
          ring

/-- Small oscillation forces small second derivative: if `|a(x + ξ v) - a(x)| ≤ ε` for all
`ξ : ℝ` (`‖v‖ = 1`), then `(1 / 2) |∂_v² a(x)| ≤ (1 + C) * √ε / r²`. -/
theorem abs_second_deriv_le_of_oscillation (h : HasStripExtension a C r) (x : E) {v : E}
    (hv : ‖v‖ = 1) {ε : ℝ} (hosc : ∀ ξ : ℝ, |a (x + ξ • v) - a x| ≤ ε) :
    1 / 2 * |iteratedDeriv 2 (fun ξ : ℝ => a (x + ξ • v)) 0| ≤ (1 + C) * √ε / r ^ 2 := by
  have hε0 : 0 ≤ ε := by
    have h0 := hosc 0
    simpa only [zero_smul, add_zero, sub_self, abs_zero] using h0
  rcases hε0.eq_or_lt with rfl | hε
  · have hconst : (fun ξ : ℝ => a (x + ξ • v)) = fun _ => a x :=
      funext fun ξ => sub_eq_zero.mp (abs_nonpos_iff.mp (hosc ξ))
    rw [hconst, iteratedDeriv_succ', deriv_const', show (fun _ : ℝ => (0 : ℝ)) = 0 from rfl,
      iteratedDeriv_const_zero, abs_zero, mul_zero, Real.sqrt_zero, mul_zero, zero_div]
  let δ : ℝ := r * √(√ε)
  have hδ : 0 < δ := mul_pos h.radius_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hε))
  have hδsq : δ ^ 2 = r ^ 2 * √ε := by rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg ε)]
  let T (t : ℝ) : ℝ := ∑ i ∈ Finset.range 4,
    iteratedDeriv i (fun ξ : ℝ => a (x + ξ • v)) 0 * t ^ i / (i ! : ℝ)
  obtain ⟨hfwd, hbwd⟩ := h.abs_sub_taylor_line_pair x hv 3 δ
  rw [abs_of_pos hδ] at hfwd hbwd
  have heven : (T δ + T (-δ)) / 2 - a x =
      1 / 2 * iteratedDeriv 2 (fun ξ : ℝ => a (x + ξ • v)) 0 * δ ^ 2 := by
    simp only [T, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, zero_smul, add_zero, Nat.factorial]
    ring
  have havg_err : |(a (x + δ • v) + a (x - δ • v)) / 2 - (T δ + T (-δ)) / 2| ≤
      C * (δ / r) ^ 4 := by
    have hrew : (a (x + δ • v) + a (x - δ • v)) / 2 - (T δ + T (-δ)) / 2 =
        ((a (x + δ • v) - T δ) + (a (x - δ • v) - T (-δ))) / 2 := by ring
    rw [hrew, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith [abs_add_le (a (x + δ • v) - T δ) (a (x - δ • v) - T (-δ)), hfwd, hbwd]
  have havg_osc : |(a (x + δ • v) + a (x - δ • v)) / 2 - a x| ≤ ε := by
    have hrew : (a (x + δ • v) + a (x - δ • v)) / 2 - a x =
        ((a (x + δ • v) - a x) + (a (x - δ • v) - a x)) / 2 := by ring
    rw [hrew, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have hneg : |a (x - δ • v) - a x| ≤ ε := by
      simpa only [neg_smul, ← sub_eq_add_neg] using hosc (-δ)
    linarith [abs_add_le (a (x + δ • v) - a x) (a (x - δ • v) - a x), hosc δ, hneg]
  have hcomb : |1 / 2 * iteratedDeriv 2 (fun ξ : ℝ => a (x + ξ • v)) 0 * δ ^ 2| ≤
      ε + C * (δ / r) ^ 4 := by
    rw [← heven]
    have htri := abs_sub_le ((T δ + T (-δ)) / 2) ((a (x + δ • v) + a (x - δ • v)) / 2) (a x)
    have hcomm : |(T δ + T (-δ)) / 2 - (a (x + δ • v) + a (x - δ • v)) / 2| =
        |(a (x + δ • v) + a (x - δ • v)) / 2 - (T δ + T (-δ)) / 2| := abs_sub_comm _ _
    linarith
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_pos (pow_pos hδ 2)] at hcomb
  have hdiv : 1 / 2 * |iteratedDeriv 2 (fun ξ : ℝ => a (x + ξ • v)) 0| ≤
      (ε + C * (δ / r) ^ 4) / δ ^ 2 := (le_div_iff₀ (pow_pos hδ 2)).mpr hcomb
  refine hdiv.trans_eq ?_
  have hr : r ≠ 0 := h.radius_pos.ne'
  have hsq : √ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hδ4 : (δ / r) ^ 4 = ε := by
    rw [show δ / r = √(√ε) by simp only [δ, mul_div_cancel_left₀ _ hr],
      show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg ε),
      Real.sq_sqrt hε.le]
  rw [hδ4, hδsq]
  field_simp [hr, hsq]
  rw [Real.sq_sqrt hε.le]
  ring

/-- Grid-point mean-value lower bound (Paper 4, Section 7.3, Lemma 7.12(b), p. 32):
for `N ≥ 1`, there is a grid point `j < N` with
`|a x - a 0| - (2 * C / r² * ‖x‖²) / N ≤ |∂_x a((j / N) • x)|`. -/
theorem exists_grid_deriv_ge (h : HasStripExtension a C r) (x : E) {N : ℕ} (hN : 1 ≤ N) :
    ∃ j < N, |a x - a 0| - (2 * C / r ^ 2 * ‖x‖ ^ 2) / N ≤
      |deriv (fun ξ : ℝ => a ((j / N : ℝ) • x + ξ • x)) 0| := by
  let μ : ℝ → ℝ := fun ξ => a (0 + ξ • x)
  have hsm : ContDiff ℝ 2 μ := h.contDiff_line 0 x 2
  have hfirst (t : ℝ) : deriv μ t = deriv (fun ξ : ℝ => a (t • x + ξ • x)) 0 := by
    have h1 := congrFun (iteratedDeriv_comp_const_add 1 μ t) 0
    simp only [iteratedDeriv_one, add_zero] at h1
    rw [← h1]
    congr 1
    funext ξ
    simp only [μ, zero_add, add_smul]
  have hsecond (t : ℝ) : ‖deriv (deriv μ) t‖ ≤ 2 * C / r ^ 2 * ‖x‖ ^ 2 := by
    have h1 := congrFun (iteratedDeriv_comp_const_add 2 μ t) 0
    simp only [add_zero] at h1
    have h2 : deriv (deriv μ) t = iteratedDeriv 2 μ t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [Real.norm_eq_abs, h2, ← h1]
    have hcomp : (fun ξ : ℝ => μ (t + ξ)) = fun ξ : ℝ => a ((t • x) + ξ • x) := by
      funext ξ
      simp only [μ, zero_add, add_smul]
    rw [hcomp]
    refine (h.abs_iteratedDeriv_line_le (t • x) x 2).trans_eq ?_
    simp only [Nat.factorial, div_pow]
    ring
  obtain ⟨ξ, ⟨hξ0, hξ1⟩, hmean⟩ : ∃ ξ ∈ Set.Ioo (0 : ℝ) 1, deriv μ ξ = a x - a 0 := by
    have hmv := exists_deriv_eq_slope μ zero_lt_one hsm.continuous.continuousOn
      (hsm.differentiable (by norm_num)).differentiableOn
    simpa only [μ, zero_add, one_smul, zero_smul, sub_zero, div_one] using hmv
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set j : ℕ := ⌊ξ * N⌋₊
  have hnear : ‖ξ - j / N‖ ≤ 1 / N := by
    have hlo : (j : ℝ) / N ≤ ξ := (div_le_iff₀ hNpos).mpr (Nat.floor_le (by positivity))
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hlo), sub_le_iff_le_add', ← add_div,
      le_div_iff₀ hNpos]
    exact (Nat.lt_floor_add_one _).le
  have hdiff : Differentiable ℝ (deriv μ) := by
    have hd := hsm.differentiable_iteratedDeriv 1 (by norm_num)
    simpa only [iteratedDeriv_one] using hd
  have hclose : |deriv μ ξ - deriv μ (j / N)| ≤ (2 * C / r ^ 2 * ‖x‖ ^ 2) / N := by
    have hK0 : 0 ≤ 2 * C / r ^ 2 * ‖x‖ ^ 2 := (norm_nonneg _).trans (hsecond 0)
    calc |deriv μ ξ - deriv μ (j / N)|
        = ‖deriv μ ξ - deriv μ (j / N)‖ := (Real.norm_eq_abs _).symm
      _ ≤ (2 * C / r ^ 2 * ‖x‖ ^ 2) * ‖ξ - j / N‖ :=
          Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => hdiff t) (fun t _ => hsecond t)
            convex_univ (Set.mem_univ _) (Set.mem_univ _)
      _ ≤ (2 * C / r ^ 2 * ‖x‖ ^ 2) * (1 / N) := mul_le_mul_of_nonneg_left hnear hK0
      _ = (2 * C / r ^ 2 * ‖x‖ ^ 2) / N := mul_one_div _ _
  have hjlt : j < N := (Nat.floor_lt (mul_nonneg hξ0.le hNpos.le)).mpr (by nlinarith)
  refine ⟨j, hjlt, ?_⟩
  rw [← hmean, ← hfirst]
  linarith [abs_sub_abs_le_abs_sub (deriv μ ξ) (deriv μ (j / N))]

end HasStripExtension

/-! ### Equation (4.1) and the two-invariance dichotomy -/

section SecondOrderExpansion

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem abs_sub_trace_le_of_firstOrderExpansion {B : Matrix κ κ ℝ → ℝ} {Θ : Matrix κ κ ℝ}
    {C κ_val : ℝ} (hκ : 0 ≤ κ_val)
    (hB : ∀ Δ : Matrix κ κ ℝ, Δ.PosSemidef → |B Δ - B 0 - (Θ * Δ).trace| ≤ C * Δ.trace ^ 2)
    {a : Matrix ι κ ℝ → ℝ} (ha : ∀ x, a x = B (κ_val • (xᵀ * x))) (x : Matrix ι κ ℝ) :
    |a x - B 0 - κ_val * (Θ * (xᵀ * x)).trace| ≤ C * κ_val ^ 2 * (xᵀ * x).trace ^ 2 := by
  have hpsd : (κ_val • (xᵀ * x)).PosSemidef := (Matrix.posSemidef_conjTranspose_mul_self x).smul hκ
  have h := hB _ hpsd
  rw [← ha x, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at h
  exact h.trans_eq (by ring)

/-- Equation (4.1) of Paper 4 (p. 20): if `a x = B (κ_val • (xᵀ * x))`, `B` has first-order PSD
expansion `Θ`, and `t ↦ a (t • v)` is `C²`, then `(1 / 2) ∂_v² a(0) = κ_val * tr(Θ vᵀ v)`. -/
theorem half_second_deriv_eq_trace_of_firstOrderExpansion {B : Matrix κ κ ℝ → ℝ}
    {Θ : Matrix κ κ ℝ} {C κ_val : ℝ} (hκ : 0 ≤ κ_val)
    (hB : ∀ Δ : Matrix κ κ ℝ, Δ.PosSemidef → |B Δ - B 0 - (Θ * Δ).trace| ≤ C * Δ.trace ^ 2)
    {a : Matrix ι κ ℝ → ℝ} (ha : ∀ x, a x = B (κ_val • (xᵀ * x)))
    {v : Matrix ι κ ℝ} (hsm : ContDiff ℝ 2 (fun t : ℝ => a (t • v))) :
    1 / 2 * iteratedDeriv 2 (fun t : ℝ => a (t • v)) 0 = κ_val * (Θ * (vᵀ * v)).trace := by
  let g : ℝ → ℝ := fun t => a (t • v)
  let c : ℝ := κ_val * (Θ * (vᵀ * v)).trace
  have h0 : g 0 = B 0 := by
    simp only [g, zero_smul, ha, Matrix.transpose_zero, Matrix.mul_zero, smul_zero]
  have hquart (t : ℝ) : |g t - g 0 - c * t ^ 2| ≤ |C| * κ_val ^ 2 * (vᵀ * v).trace ^ 2 * t ^ 4 := by
    have h := abs_sub_trace_le_of_firstOrderExpansion hκ hB ha (t • v)
    have hsmul : (t • v)ᵀ * (t • v) = t ^ 2 • (vᵀ * v) := by
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
    rw [hsmul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      ← h0] at h
    have hrew : |g t - g 0 - c * t ^ 2| ≤ C * κ_val ^ 2 * (t ^ 2 * (vᵀ * v).trace) ^ 2 := by
      refine (congrArg abs ?_).trans_le h
      simp only [g, c]
      ring
    have hle : C * κ_val ^ 2 * (t ^ 2 * (vᵀ * v).trace) ^ 2 ≤
        |C| * κ_val ^ 2 * (vᵀ * v).trace ^ 2 * t ^ 4 := by
      have hnn : 0 ≤ κ_val ^ 2 * (vᵀ * v).trace ^ 2 * t ^ 4 := by positivity
      calc C * κ_val ^ 2 * (t ^ 2 * (vᵀ * v).trace) ^ 2
          = C * (κ_val ^ 2 * (vᵀ * v).trace ^ 2 * t ^ 4) := by ring
        _ ≤ |C| * (κ_val ^ 2 * (vᵀ * v).trace ^ 2 * t ^ 4) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) hnn
        _ = |C| * κ_val ^ 2 * (vᵀ * v).trace ^ 2 * t ^ 4 := by ring
    exact hrew.trans hle
  have htay := taylor_isLittleO_univ (x₀ := (0 : ℝ)) (n := 2) hsm
  have href := htay.comp_tendsto (show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) by
    simpa only [neg_zero] using continuous_neg.tendsto (0 : ℝ))
  have heven : (fun t : ℝ => (g t + g (-t)) / 2 - g 0 - c * t ^ 2) =o[𝓝 0] fun t : ℝ => t ^ 2 := by
    refine (Asymptotics.IsBigO.of_bound (|C| * κ_val ^ 2 * (vᵀ * v).trace ^ 2)
      (.of_forall fun t : ℝ => ?_)).trans_isLittleO
        (Asymptotics.isLittleO_pow_pow (show (2 : ℕ) < 4 by decide))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 4)]
    have hm := hquart (-t)
    rw [even_two.neg_pow, (by decide : Even 4).neg_pow] at hm
    have hrew : (g t + g (-t)) / 2 - g 0 - c * t ^ 2 =
        ((g t - g 0 - c * t ^ 2) + (g (-t) - g 0 - c * t ^ 2)) / 2 := by ring
    rw [hrew, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith [abs_add_le (g t - g 0 - c * t ^ 2) (g (-t) - g 0 - c * t ^ 2), hquart t, hm]
  have hdiff : (fun t : ℝ => (1 / 2 * iteratedDeriv 2 g 0 - c) * t ^ 2) =o[𝓝 0]
      fun t : ℝ => t ^ 2 := by
    have htay' := htay.congr_right (g₂ := fun t : ℝ => t ^ 2) fun t => by simp only [sub_zero]
    have href' := href.congr_right (g₂ := fun t : ℝ => t ^ 2) fun t => by
      simp only [Function.comp_apply, sub_zero, even_two.neg_pow]
    have h1 := (htay'.add href').const_mul_left (1 / 2)
    refine (heven.sub h1).congr_left fun t => ?_
    simp only [taylor_within_apply, iteratedDerivWithin_univ, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, sub_zero, iteratedDeriv_zero,
      iteratedDeriv_one, Nat.factorial, Nat.cast_one, inv_one, one_mul, pow_zero, pow_one,
      smul_eq_mul, Function.comp_apply]
    ring
  by_contra hne
  have hsq := (Asymptotics.isLittleO_const_mul_left_iff (sub_ne_zero.mpr hne)).mp hdiff
  refine Asymptotics.isLittleO_irrefl' (f' := fun t : ℝ => t ^ 2) (l := 𝓝[≠] (0 : ℝ))
    (Eventually.frequently ?_) (hsq.mono nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact norm_ne_zero_iff.mpr (pow_ne_zero 2 ht)

/-- Quantitative two-invariance dichotomy (Paper 4, Section 4, p. 20, uniting Lemmas 4.6, 4.8,
4.9, and equation (4.1)): let `a : EuclideanSpace ℝ (ι × κ) → ℝ` satisfy `HasStripExtension a C r`
and agree with `B (κ_val • (xᵀ * x))` where `B` has a `±τ`-definite first-order PSD expansion `Θ`
(`0 ≤ κ_val`). If `a` is `ε`-almost constant along a unit vector `v`, then
`κ_val * τ ≤ (1 + C) * √ε / r²`. -/
theorem two_invariance_dichotomy [DecidableEq κ]
    {B : Matrix κ κ ℝ → ℝ} {Θ : Matrix κ κ ℝ} {C_B C r κ_val τ ε : ℝ}
    (hκ : 0 ≤ κ_val)
    (hB : ∀ Δ : Matrix κ κ ℝ, Δ.PosSemidef → |B Δ - B 0 - (Θ * Δ).trace| ≤ C_B * Δ.trace ^ 2)
    (hΘ : τ • (1 : Matrix κ κ ℝ) ≤ Θ ∨ Θ ≤ -(τ • (1 : Matrix κ κ ℝ)))
    {a : EuclideanSpace ℝ (ι × κ) → ℝ}
    (ha : ∀ x : Matrix ι κ ℝ, a (WithLp.toLp 2 (Function.uncurry x)) = B (κ_val • (xᵀ * x)))
    (hstrip : HasStripExtension a C r)
    {v : Matrix ι κ ℝ} (hv : ‖WithLp.toLp 2 (Function.uncurry v)‖ = 1)
    (hosc : ∀ t : ℝ, |a (t • WithLp.toLp 2 (Function.uncurry v)) - a 0| ≤ ε) :
    κ_val * τ ≤ (1 + C) * √ε / r ^ 2 := by
  let vE : EuclideanSpace ℝ (ι × κ) := WithLp.toLp 2 (Function.uncurry v)
  have htr_one : (vᵀ * v).trace = 1 := by
    have hnorm : ‖vE‖ ^ 2 = 1 := by rw [hv, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq] at hnorm
    rw [← hnorm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      vE, Fintype.sum_prod_type, sq]
    rw [Finset.sum_comm]
    rfl
  have hline : (fun t : ℝ => a (0 + t • vE)) =
      fun t : ℝ => a (WithLp.toLp 2 (Function.uncurry (t • v))) := by
    funext t
    rw [zero_add]
    congr 1
  have hsm : ContDiff ℝ 2 (fun t : ℝ => a (WithLp.toLp 2 (Function.uncurry (t • v)))) := by
    rw [← hline]
    exact hstrip.contDiff_line 0 vE 2
  have h41 := half_second_deriv_eq_trace_of_firstOrderExpansion hκ hB
    (a := fun x => a (WithLp.toLp 2 (Function.uncurry x))) ha hsm
  have hupper := hstrip.abs_second_deriv_le_of_oscillation 0 hv (by
    simpa only [zero_add] using hosc)
  rw [hline, ← abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← abs_mul, h41,
    abs_mul, abs_of_nonneg hκ] at hupper
  have hlower := Matrix.abs_trace_mul_transpose_mul_ge hΘ v
  rw [htr_one, mul_one] at hlower
  exact (mul_le_mul_of_nonneg_left hlower hκ).trans hupper

end SecondOrderExpansion

-- Concrete witness 1: `HasStripExtension` on `ℝ` for `Real.cos` with `r = 1`, `C = exp 1`.
private example : HasStripExtension Real.cos (exp 1) 1 := by
  refine ⟨one_pos,
    fun x => (Real.abs_cos_le_one x).trans (by linarith [Real.add_one_le_exp (1 : ℝ)]),
    fun x v hv => ?_⟩
  refine ⟨fun ξ => Complex.cos (x + ξ * v), 2, one_lt_two,
    (Complex.differentiable_cos.comp (by fun_prop)).differentiableOn, fun ξ => ?_, fun ξ hξ => ?_⟩
  · simp only [smul_eq_mul, Complex.ofReal_cos, Complex.ofReal_add, Complex.ofReal_mul]
  · have hv' : |v| = 1 := by simpa only [Real.norm_eq_abs] using hv
    have him : |(↑x + ξ * ↑v).im| ≤ 1 := by
      simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
        mul_zero, abs_mul, hv', mul_one, hξ]
    unfold Complex.cos
    rw [norm_div, Complex.norm_ofNat]
    have htri := norm_add_le (Complex.exp ((↑x + ξ * ↑v) * Complex.I))
      (Complex.exp (-(↑x + ξ * ↑v) * Complex.I))
    rw [Complex.norm_exp, Complex.norm_exp] at htri
    simp only [Complex.mul_I_re, Complex.neg_im, neg_neg] at htri
    have h1 : exp (-(↑x + ξ * ↑v).im) ≤ exp 1 :=
      Real.exp_le_exp.mpr ((neg_le_abs _).trans him)
    have h2 : exp (↑x + ξ * ↑v).im ≤ exp 1 := Real.exp_le_exp.mpr ((le_abs_self _).trans him)
    linarith

-- Concrete witness 2: equation (4.1) and definite non-vanishing on `1 × 1` matrices.
private example (v : Matrix (Fin 1) (Fin 1) ℝ) :
    1 / 2 * iteratedDeriv 2 (fun t : ℝ => ((t • v)ᵀ * (t • v)).trace) 0 =
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) * (vᵀ * v)).trace ∧
    (((1 : Matrix (Fin 1) (Fin 1) ℝ) * (vᵀ * v)).trace = 0 ↔ v = 0) := by
  let a : Matrix (Fin 1) (Fin 1) ℝ → ℝ := fun x => (xᵀ * x).trace
  have hfun : (fun t : ℝ => a (t • v)) = fun t => t ^ 2 * (vᵀ * v).trace := by
    funext t
    simp only [a, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq,
      Matrix.trace_smul, smul_eq_mul]
  have h41 : 1 / 2 * iteratedDeriv 2 (fun t : ℝ => a (t • v)) 0 =
      1 * ((1 : Matrix (Fin 1) (Fin 1) ℝ) * (vᵀ * v)).trace :=
    half_second_deriv_eq_trace_of_firstOrderExpansion (B := Matrix.trace)
      (Θ := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (C := 0) (κ_val := 1) (a := a) zero_le_one
      (fun Δ _ => by simp only [Matrix.one_mul, Matrix.trace_zero, sub_zero, sub_self, abs_zero,
        zero_mul, le_refl])
      (fun x => by simp only [a, one_smul])
      ((contDiff_id.pow 2).mul contDiff_const |> (hfun ▸ ·))
  rw [one_mul] at h41
  exact ⟨h41, Matrix.trace_mul_transpose_mul_eq_zero_iff (Or.inl Matrix.PosDef.one) v⟩

end ProbabilityTheory
