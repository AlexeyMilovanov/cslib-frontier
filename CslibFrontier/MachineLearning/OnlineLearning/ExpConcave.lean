/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exp-concave functions and directional quadratic lower bounds

An `α`-exp-concave function `f` on a convex set `K` (`IsExpConcaveOn K α f`, `α > 0`) satisfies
`ConcaveOn ℝ K (fun x => Real.exp (-α * f x))` [Hazan2022, HazanAgarwalKale2007]. Exp-concave
functions are convex (`IsExpConcaveOn.convexOn`), monotone in `α` (`IsExpConcaveOn.mono`), and
admit a directional quadratic lower bound (`IsExpConcaveOn.quadratic_lower_bound`,
`IsExpConcaveOn.quadratic_lower_bound_of_bounds`): for `0 < β ≤ (1 / 2) * min (1 / (4 * G * D)) α`,
diameter `D`, and gradients of norm at most `G`,

  `f x + ⟪g, y - x⟫ + (β / 2) * ⟪g, y - x⟫ ^ 2 ≤ f y`.

This module also derives `1 / (2 * B ^ 2)`-exp-concavity of squared Euclidean distance
`x ↦ ‖x - c‖ ^ 2` on convex subsets of the closed `B`-ball around `c`
(`isExpConcaveOn_sq_norm_sub`).

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.OCO.IsExpConcaveOn`: `α`-exp-concavity on `K`.

## Main results

* `Cslib.MachineLearning.OnlineLearning.OCO.IsExpConcaveOn.convexOn`, `.mono`: convexity and
  monotonicity in the exp-concavity parameter `α`.
* `Cslib.MachineLearning.OnlineLearning.OCO.IsExpConcaveOn.quadratic_lower_bound`,
  `.quadratic_lower_bound_of_bounds`: directional quadratic lower bounds for exp-concave functions.
* `Cslib.MachineLearning.OnlineLearning.OCO.isExpConcaveOn_sq_norm_sub`: exp-concavity of squared
  Euclidean distance on bounded convex domains.

## References

Exact section, lemma, and theorem numbers in the sources below are unverified against primary PDFs.

* [E. Hazan, *Introduction to Online Convex Optimization*, 2nd ed.][Hazan2022] (locators unverified)
* [E. Hazan, A. Agarwal, S. Kale, *Logarithmic Regret Algorithms for Online Convex
  Optimization*][HazanAgarwalKale2007] (locators unverified)
-/

public section

open Real Set
open scoped RealInnerProductSpace

namespace Cslib.MachineLearning.OnlineLearning.OCO

/-- A function `f : E → ℝ` is `α`-exp-concave on `K` if `α > 0` and `x ↦ exp (-α * f x)` is concave
on `K` [Hazan2022, HazanAgarwalKale2007]. -/
@[expose] def IsExpConcaveOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (K : Set E) (α : ℝ) (f : E → ℝ) : Prop :=
  0 < α ∧ ConcaveOn ℝ K (fun x => Real.exp (-α * f x))

/-- Every `α`-exp-concave function is convex on `K`. -/
theorem IsExpConcaveOn.convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {K : Set E} {α : ℝ} {f : E → ℝ} (hf : IsExpConcaveOn K α f) :
    ConvexOn ℝ K f := by
  refine ⟨hf.2.1, fun x hx y hy a b ha hb hab => ?_⟩
  have hconc := hf.2.2 hx hy ha hb hab
  have hexp := convexOn_exp.2 (mem_univ (-α * f x)) (mem_univ (-α * f y)) ha hb hab
  simp only [smul_eq_mul] at hconc hexp ⊢
  have hle : Real.exp (a * (-α * f x) + b * (-α * f y)) ≤ Real.exp (-α * f (a • x + b • y)) :=
    hexp.trans hconc
  have harg := Real.exp_le_exp.mp hle
  nlinarith [hf.1]

/-- Monotonicity of exp-concavity in `α`: if `f` is `α`-exp-concave and `0 < α' ≤ α`, then `f` is
`α'`-exp-concave. -/
theorem IsExpConcaveOn.mono {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {K : Set E} {α α' : ℝ} {f : E → ℝ} (hf : IsExpConcaveOn K α f)
    (hα' : 0 < α') (hle : α' ≤ α) : IsExpConcaveOn K α' f := by
  refine ⟨hα', hf.2.1, fun x hx y hy a b ha hb hab => ?_⟩
  set r := α' / α
  have hr0 : 0 ≤ r := div_nonneg hα'.le hf.1.le
  have hr1 : r ≤ 1 := (div_le_one hf.1).mpr hle
  have hpow (z : E) : Real.exp (-α' * f z) = (Real.exp (-α * f z)) ^ r := by
    have := hf.1
    real_log [r]
  simp only [smul_eq_mul, hpow]
  have hconc := hf.2.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hconc
  have h1 : (a * Real.exp (-α * f x) + b * Real.exp (-α * f y)) ^ r ≤
      (Real.exp (-α * f (a • x + b • y))) ^ r :=
    Real.rpow_le_rpow (by positivity) hconc hr0
  have h2 := (Real.concaveOn_rpow hr0 hr1).2 (Real.exp_pos (-α * f x)).le
    (Real.exp_pos (-α * f y)).le ha hb hab
  simp only [smul_eq_mul] at h2
  exact h2.trans h1

/-- Elementary exponential bound: `1 - u ≤ exp (-u - u ^ 2 / 4)` for all `u ≥ -3 / 4`. -/
private theorem one_sub_le_exp_neg_sub_sq_div_four {u : ℝ} (hu : -(3 / 4 : ℝ) ≤ u) :
    1 - u ≤ Real.exp (-u - u ^ 2 / 4) := by
  have h1 := Real.one_add_le_exp_sub_sq_div_two_add_cube_div_three (-u)
  have h2 : -u - (-u) ^ 2 / 2 + (-u) ^ 3 / 3 ≤ -u - u ^ 2 / 4 := by
    nlinarith [sq_nonneg u]
  simpa only [← sub_eq_add_neg] using h1.trans (Real.exp_le_exp.mpr h2)

/-- **Quadratic lower bound for exp-concave functions** (compare [Hazan2022],
[HazanAgarwalKale2007]): if `f` is `α`-exp-concave on `K`, `f` has gradient `g` at `x ∈ K` within
`K`, `0 < β`, `2 * β ≤ α`, and `-(3 / 4) ≤ 2 * β * ⟪g, y - x⟫`, then
`f x + ⟪g, y - x⟫ + β / 2 * ⟪g, y - x⟫ ^ 2 ≤ f y`. -/
theorem IsExpConcaveOn.quadratic_lower_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : Set E} {α β : ℝ} {f : E → ℝ}
    (hf : IsExpConcaveOn K α f) (hβ : 0 < β) (h2β : 2 * β ≤ α) {x y g : E}
    (hx : x ∈ K) (hy : y ∈ K) (hg : HasGradientWithinAt f g K x)
    (hbound : -(3 / 4 : ℝ) ≤ 2 * β * ⟪g, y - x⟫) :
    f x + ⟪g, y - x⟫ + β / 2 * ⟪g, y - x⟫ ^ 2 ≤ f y := by
  have hneg_conv : ConvexOn ℝ K (fun z => -Real.exp (-(2 * β) * f z)) :=
    (hf.mono (by positivity) h2β).2.neg
  have hfd_exp : HasFDerivWithinAt (fun z => Real.exp (-(2 * β) * f z))
      (Real.exp (-(2 * β) * f x) • (-(2 * β) • InnerProductSpace.toDual ℝ E g)) K x := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_exp (-(2 * β) * f x)).comp_hasFDerivWithinAt x
        (hg.hasFDerivWithinAt.const_mul (-(2 * β)))
  have htan :=
    Cslib.ForMathlib.ConvexOn.add_le_of_hasFDerivWithinAt hneg_conv hx hy hfd_exp.neg
  simp only [neg_apply, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul] at htan
  have hdiv : Real.exp (-(2 * β) * (f y - f x)) ≤ 1 - 2 * β * ⟪g, y - x⟫ := by
    have heq : Real.exp (-(2 * β) * (f y - f x)) =
        Real.exp (-(2 * β) * f y) / Real.exp (-(2 * β) * f x) := by real_log
    rw [heq, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have harg := Real.exp_le_exp.mp (hdiv.trans (one_sub_le_exp_neg_sub_sq_div_four hbound))
  nlinarith

/-- **Quadratic lower bound under diameter and gradient bounds** [Hazan2022, HazanAgarwalKale2007]:
for `0 < β` with `2 * β ≤ α` and `β * G * D ≤ 3 / 8` (covering the standard choice
`β ≤ (1 / 2) * min (1 / (4 * G * D)) α`), `‖g‖ ≤ G`, and `‖y - x‖ ≤ D`,
`f x + ⟪g, y - x⟫ + β / 2 * ⟪g, y - x⟫ ^ 2 ≤ f y`. -/
theorem IsExpConcaveOn.quadratic_lower_bound_of_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : Set E} {α β G D : ℝ} {f : E → ℝ}
    (hf : IsExpConcaveOn K α f) (hβ : 0 < β) (h2β : 2 * β ≤ α) (hβGD : β * G * D ≤ 3 / 8)
    {x y g : E} (hx : x ∈ K) (hy : y ∈ K) (hg : HasGradientWithinAt f g K x)
    (hG : ‖g‖ ≤ G) (hD : ‖y - x‖ ≤ D) :
    f x + ⟪g, y - x⟫ + β / 2 * ⟪g, y - x⟫ ^ 2 ≤ f y := by
  refine hf.quadratic_lower_bound hβ h2β hx hy hg ?_
  have habs : |⟪g, y - x⟫| ≤ G * D :=
    (abs_real_inner_le_norm g (y - x)).trans
      (mul_le_mul hG hD (norm_nonneg _) ((norm_nonneg g).trans hG))
  have hlo : -(G * D) ≤ ⟪g, y - x⟫ := (abs_le.mp habs).1
  nlinarith

/-- One-dimensional quadratic exp-concavity criterion on `[0, 1]`: if `α ≥ 0` and
`2 * α * (c₁ + c₂ * t) ^ 2 ≤ c₂` for all `t ∈ [0, 1]`, then
`t ↦ exp (-α * (c₀ + 2 * c₁ * t + c₂ * t ^ 2))` is concave on `[0, 1]`. -/
private theorem concaveOn_exp_neg_quadratic {α c₀ c₁ c₂ : ℝ} (hα : 0 ≤ α)
    (hcurv : ∀ t ∈ Icc (0 : ℝ) 1, 2 * α * (c₁ + c₂ * t) ^ 2 ≤ c₂) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t => Real.exp (-α * (c₀ + 2 * c₁ * t + c₂ * t ^ 2))) := by
  let q (t : ℝ) := c₀ + 2 * c₁ * t + c₂ * t ^ 2
  let ψ (t : ℝ) := Real.exp (-α * q t)
  have hψ1 (t : ℝ) : HasDerivAt ψ (-2 * α * (c₁ + c₂ * t) * ψ t) t := by
    have hq1 : HasDerivAt q (2 * (c₁ + c₂ * t)) t := by
      convert ((hasDerivAt_const t c₀).add ((hasDerivAt_id' t).const_mul (2 * c₁))).add
        ((hasDerivAt_pow 2 t).const_mul c₂) using 1
      ring
    convert (hq1.const_mul (-α)).exp using 1
    dsimp only [ψ]
    ring
  have hψ2 (t : ℝ) : HasDerivAt (deriv ψ)
      (2 * α * ψ t * (2 * α * (c₁ + c₂ * t) ^ 2 - c₂)) t := by
    have heq : deriv ψ = fun s => -2 * α * (c₁ + c₂ * s) * ψ s := funext fun s => (hψ1 s).deriv
    have hlin : HasDerivAt (fun s => -2 * α * (c₁ + c₂ * s)) (-2 * α * c₂) t := by
      convert (((hasDerivAt_const t c₁).add ((hasDerivAt_id' t).const_mul c₂)).const_mul
        (-2 * α)) using 1
      ring
    rw [heq]
    convert hlin.mul (hψ1 t) using 1
    ring
  have hψ1_diff : Differentiable ℝ ψ := fun t => (hψ1 t).differentiableAt
  have hψ2_diff : Differentiable ℝ (deriv ψ) := fun t => (hψ2 t).differentiableAt
  have hanti : AntitoneOn (deriv ψ) (Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hψ2_diff.continuous.continuousOn
      hψ2_diff.differentiableOn fun t ht => by
        rw [(hψ2 t).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (sub_nonpos.mpr (hcurv t (interior_subset ht)))
  exact AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1) hψ1_diff.continuous.continuousOn
    hψ1_diff.differentiableOn (hanti.mono interior_subset)

/-- Squared Euclidean distance `x ↦ ‖x - c‖ ^ 2` is `1 / (2 * B ^ 2)`-exp-concave on any convex
set `K` contained in the closed ball of radius `B > 0` around `c`. -/
theorem isExpConcaveOn_sq_norm_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) (c : E) {B : ℝ} (hB : 0 < B)
    (hbound : ∀ x ∈ K, ‖x - c‖ ≤ B) :
    IsExpConcaveOn K (1 / (2 * B ^ 2)) (fun x => ‖x - c‖ ^ 2) := by
  set α := 1 / (2 * B ^ 2)
  have hα : 0 < α := by positivity
  refine ⟨hα, hK, fun x hx y hy a b ha hb hab => ?_⟩
  set v := y - x
  set u := x - c
  have hpt (t : ℝ) : u + t • v = (1 - t) • x + t • y - c := by
    dsimp only [u, v]
    module
  have hq_norm (t : ℝ) : ‖u‖ ^ 2 + 2 * ⟪u, v⟫ * t + ‖v‖ ^ 2 * t ^ 2 = ‖u + t • v‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hconc := concaveOn_exp_neg_quadratic (c₀ := ‖u‖ ^ 2) (c₁ := ⟪u, v⟫) (c₂ := ‖v‖ ^ 2) hα.le
    fun t ht => by
      have hnorm : ‖u + t • v‖ ≤ B :=
        hpt t ▸ hbound _ (hK hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring))
      have hinner : ⟪u, v⟫ + ‖v‖ ^ 2 * t = ⟪u + t • v, v⟫ := by
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        ring
      have hcs : (⟪u, v⟫ + ‖v‖ ^ 2 * t) ^ 2 ≤ B ^ 2 * ‖v‖ ^ 2 := by
        rw [hinner, ← sq_abs ⟪u + t • v, v⟫, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg v))) 2
      refine (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq ?_
      dsimp only [α]
      field_simp
  have hval := hconc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  simpa only [hq_norm, show u + (0 : ℝ) • v = x - c by simpa using hpt 0,
    show u + (1 : ℝ) • v = y - c by simpa using hpt 1,
    show u + (a • (0 : ℝ) + b • (1 : ℝ)) • v = a • x + b • y - c by
      simpa [show 1 - b = a by linarith] using hpt b] using hval

end Cslib.MachineLearning.OnlineLearning.OCO
