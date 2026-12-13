/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.LossMinimization.StochasticGradientDescent
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import CslibFrontier.MachineLearning.OnlineLearning.ConvexOnlineToBatch
import CslibFrontier.MachineLearning.OnlineLearning.HighProbabilityOnlineToBatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-probability and strongly convex stochastic gradient descent bounds

This module extends `CslibFrontier.MachineLearning.LossMinimization.StochasticGradientDescent` with
prefix causality (`sgd_update_of_le`), expected `O(log T / (α T))` rates for strongly convex
losses, and high-probability excess-risk guarantees via online-to-batch conversion.

## Strongly convex SGD in expectation

When every per-example loss `ℓ · z` satisfies `ℓ x z + ⟪g x z, y - x⟫ + α / 2 * ‖y - x‖² ≤ ℓ y z`
on a convex set `K` with `‖g x z‖ ≤ ρ`, the decreasing step schedule `η t = 1 / (α (t + 1))` yields
samplewise logarithmic regret `ρ² (1 + log T) / (2 α)` (`OnlineLearning.OCO.ogd_regret_le_log`,
[Hazan2022, Theorem 3.3]). Completing the square directly in the strong-convexity inequality gives
`|ℓ w z - ℓ u z| ≤ ρ² / (2 α)` on `K` (and these hypotheses also force `diam K ≤ 2 ρ / α`,
`OnlineLearning.OCO.norm_sub_le_of_strongConvex`), so convex online-to-batch conversion
(`OnlineLearning.integral_trueRisk_average_le_add`) gives
`𝔼_S L_D ((1 / T) ∑ t, x t) ≤ L_D u + ρ² (1 + log T) / (2 α T)` with no separate diameter
hypothesis (`integral_trueRisk_sgd_average_le_log`). This is the online-to-batch specialization of
[Hazan2022, Theorem 3.3] and the per-example, uniformly-bounded-subgradient special case of
[ShalevShwartzBenDavid2014, Section 14.4.4, Theorem 14.11] (locator unverified), which assumes only
population strong convexity of `L_D` and a second-moment bound `𝔼[‖v_t‖²] ≤ ρ²`.

## High-probability bounds

Since iterate `t` of `sgd` depends only on the prefix `S 0, …, S (t - 1)` (`sgd_update_of_le`),
the martingale online-to-batch conversions of
`CslibFrontier.MachineLearning.OnlineLearning.HighProbabilityOnlineToBatch`
([CesaBianchiConconiGentile2004, Section II, Proposition 1]; [Freedman1975]) yield:

* `O(1 / √T)` Azuma–Hoeffding bounds for convex `ρ`-Lipschitz losses with constant step size
  `B / (ρ √T)` under a uniform excess-loss bound `|ℓ w z - ℓ u z| ≤ c`
  (`measureReal_trueRisk_sgd_average_gt_le_of_abs_sub_le`), specializing to `c = B ρ` when
  `∀ x ∈ K, ‖x - u‖ ≤ B` (`measureReal_trueRisk_sgd_average_gt_le`);
* Azuma–Hoeffding (`measureReal_trueRisk_sgd_average_gt_le_log`) and variance-sensitive Bernstein
  (`measureReal_trueRisk_sgd_average_gt_le_log_bernstein`) bounds for `α`-strongly convex losses
  using the sharp automatic excess-loss bound `|ℓ w z - ℓ u z| ≤ ρ² / (2 α)` with no diameter
  hypothesis (reducing to `O((log T + log (1 / δ)) / (α T))` when the excess-loss variance
  `s2 = 0`).

Running-time bounds for stochastic gradient descent are not treated here (tracked in `#4918`).

## Main results

* `Cslib.MachineLearning.sgd_update_of_le`: iterate `t` of `sgd` is invariant under changing any
  example `S s` with `t ≤ s`.
* `Cslib.MachineLearning.integral_trueRisk_sgd_average_le_log`: expected `O(log T / (α T))` excess
  true risk for strongly convex SGD.
* `Cslib.MachineLearning.measureReal_trueRisk_sgd_average_gt_le_of_abs_sub_le`,
  `Cslib.MachineLearning.measureReal_trueRisk_sgd_average_gt_le`: `O(1 / √T)` high-probability
  excess true risk bounds for convex Lipschitz SGD.
* `Cslib.MachineLearning.measureReal_trueRisk_sgd_average_gt_le_log`,
  `Cslib.MachineLearning.measureReal_trueRisk_sgd_average_gt_le_log_bernstein`: Azuma–Hoeffding and
  variance-sensitive Bernstein high-probability bounds for strongly convex SGD.

## References

* [N. Cesa-Bianchi, A. Conconi, C. Gentile, *On the generalization ability of on-line learning
  algorithms*][CesaBianchiConconiGentile2004], Section II, Proposition 1
* [D. A. Freedman, *On tail probabilities for martingales*][Freedman1975]
* [E. Hazan, *Introduction to Online Convex Optimization*, 2nd ed.][Hazan2022], Theorem 3.3
* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014], Section 14.3, Theorem 14.8 and Section 14.4.4,
  Theorem 14.11 (locators unverified)
-/

public section

open MeasureTheory Finset Real Cslib.MachineLearning.OnlineLearning.OCO
open scoped RealInnerProductSpace

namespace Cslib.MachineLearning

variable {Z E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Prefix causality of stochastic gradient descent: iterate `t` does not depend on any example
`S s` with `t ≤ s`. -/
theorem sgd_update_of_le {T : ℕ} (proj : E → E) (η : ℕ → ℝ) (g : E → Z → E) (x₀ : E)
    (S : Fin T → Z) {t : ℕ} {s : Fin T} (hts : t ≤ s) (z : Z) :
    sgd proj η g x₀ (Function.update S s z) t = sgd proj η g x₀ S t :=
  sgd_congr proj η g x₀ t fun _ hi =>
    Function.update_of_ne (Fin.ne_of_val_ne (Nat.ne_of_lt (lt_of_lt_of_le hi hts))) _ _

/-! ### Private strong-convexity and regret helpers -/

private theorem subgrad_of_strongConvex {K : Set E} {ℓ : E → Z → ℝ} {g : E → Z → E} {α : ℝ}
    (hα : 0 < α)
    (hsc : ∀ z, ∀ x ∈ K, ∀ y ∈ K, ℓ x z + ⟪g x z, y - x⟫ + α / 2 * ‖y - x‖ ^ 2 ≤ ℓ y z)
    (z : Z) {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    ℓ x z + ⟪g x z, y - x⟫ ≤ ℓ y z := by
  linarith [hsc z x hx y hy, show 0 ≤ α / 2 * ‖y - x‖ ^ 2 by positivity]

private theorem abs_sub_le_of_strongConvex {K : Set E} {ℓ : E → Z → ℝ} {g : E → Z → E}
    {α ρ : ℝ} (hα : 0 < α) (hgρ : ∀ z, ∀ x ∈ K, ‖g x z‖ ≤ ρ)
    (hsc : ∀ z, ∀ x ∈ K, ∀ y ∈ K, ℓ x z + ⟪g x z, y - x⟫ + α / 2 * ‖y - x‖ ^ 2 ≤ ℓ y z)
    {w u : E} (hw : w ∈ K) (hu : u ∈ K) (z : Z) :
    |ℓ w z - ℓ u z| ≤ ρ ^ 2 / (2 * α) := by
  have hone : ∀ a ∈ K, ∀ b ∈ K, ℓ a z - ℓ b z ≤ ρ ^ 2 / (2 * α) := fun a ha b hb => by
    have hcs := (abs_le.mp (abs_real_inner_le_norm (g a z) (b - a))).1
    have hgn := mul_le_mul_of_nonneg_right (hgρ z a ha) (norm_nonneg (b - a))
    have hlin : ℓ a z - ℓ b z ≤ ρ * ‖b - a‖ - α / 2 * ‖b - a‖ ^ 2 := by
      linarith [hsc z a ha b hb]
    rw [le_div_iff₀ (by positivity : 0 < 2 * α)]
    nlinarith [sq_nonneg (α * ‖b - a‖ - ρ)]
  exact abs_sub_le_iff.mpr ⟨hone w hw u hu, hone u hu w hw⟩

private theorem sgd_regret_le_log {T : ℕ} (hT : 0 < T) {K : Set E} {proj : E → E}
    (hP : IsPythagoreanProjection K proj) {ℓ : E → Z → ℝ} {g : E → Z → E} {α ρ : ℝ}
    (hα : 0 < α) (hgρ : ∀ z, ∀ x ∈ K, ‖g x z‖ ≤ ρ)
    (hsc : ∀ z, ∀ x ∈ K, ∀ y ∈ K, ℓ x z + ⟪g x z, y - x⟫ + α / 2 * ‖y - x‖ ^ 2 ≤ ℓ y z)
    {x₀ u : E} (hx₀ : x₀ ∈ K) (hu : u ∈ K) (S : Fin T → Z) :
    ∑ t : Fin T, (ℓ (sgd proj (fun t => 1 / (α * ((t : ℝ) + 1))) g x₀ S t) (S t) - ℓ u (S t)) ≤
      ρ ^ 2 / (2 * α) * (1 + log T) := by
  let η : ℕ → ℝ := fun t => 1 / (α * ((t : ℝ) + 1))
  let grad' : ℕ → E → E := fun t x => if h : t < T then g x (S ⟨t, h⟩) else g x (S ⟨0, hT⟩)
  let f' : ℕ → E → ℝ := fun t x => if h : t < T then ℓ x (S ⟨t, h⟩) else ℓ x (S ⟨0, hT⟩)
  have heq : ∀ t ≤ T, ogd proj η grad' x₀ t = sgd proj η g x₀ S t := by
    intro t ht
    induction t with
    | zero => simp [sgd_def]
    | succ t ih =>
      have hlt : t < T := Nat.lt_of_succ_le ht
      rw [ogd_succ, sgd_def, ogd_succ, ← sgd_def, ih hlt.le]
      simp only [grad', hlt, dite_true]
  have hreg := ogd_regret_le_log (K := K) (proj := proj) (x₀ := x₀) (u := u) (G := ρ)
    (grad := grad') (f := f') hP hx₀ hα
    (fun t x hx => by by_cases h : t < T <;> simp [grad', h, hgρ _ x hx])
    (fun t x hx y hy => by by_cases h : t < T <;> simp [grad', f', h, hsc _ x hx y hy]) hu T
  rw [← Fin.sum_univ_eq_sum_range] at hreg
  refine (Finset.sum_congr rfl fun t _ => ?_).symm.trans_le hreg
  simp only [f', t.isLt, dite_true, Fin.eta]
  rw [show ogd proj (fun t => 1 / (α * ((t : ℝ) + 1))) grad' x₀ t = sgd proj η g x₀ S t from
    heq t t.isLt.le]

variable [MeasurableSpace Z] [MeasurableSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem integrable_of_abs_sub_le {D : Measure Z} [IsProbabilityMeasure D]
    {ℓ : E → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ)) {x₀ w : E}
    (hint : Integrable (ℓ x₀) D) {c : ℝ} (hc : ∀ z, |ℓ w z - ℓ x₀ z| ≤ c) :
    Integrable (ℓ w) D :=
  (hint.abs.add (integrable_const c)).mono'
    (hℓ.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by
      simp only [Real.norm_eq_abs, Pi.add_apply]
      linarith [hc z, abs_sub_abs_le_abs_sub (ℓ w z) (ℓ x₀ z)])

variable [BorelSpace E] [SecondCountableTopology E]

/-! ### Strongly convex SGD in expectation -/

/-- **Expected `O(log T / (α T))` excess risk for strongly convex SGD**: online-to-batch
specialization of [Hazan2022, Theorem 3.3] (`OnlineLearning.OCO.ogd_regret_le_log`). If every
per-example loss `ℓ · z` is `α`-strongly convex on `K` with subgradients `g x z` uniformly bounded
in norm by `ρ` (`∀ z, ∀ x ∈ K, ‖g x z‖ ≤ ρ`) and `ℓ x₀` is `D`-integrable, then projected SGD with
step sizes `η t = 1 / (α (t + 1))` satisfies
`𝔼_S L_D ((1 / T) ∑ t, x t) ≤ L_D u + ρ² (1 + log T) / (2 α T)`
for every comparator `u ∈ K`, with no separate diameter assumption. Relative to
[ShalevShwartzBenDavid2014, Section 14.4.4, Theorem 14.11] (locator unverified)—which assumes only
population strong convexity of `L_D` and a second-moment bound `𝔼[‖v_t‖²] ≤ ρ²`—this theorem
strengthens the hypotheses to per-example `α`-strong convexity and the uniform pointwise bound
`‖g x z‖ ≤ ρ` (which forces `diam K ≤ 2 ρ / α`). -/
theorem integral_trueRisk_sgd_average_le_log {T : ℕ} (hT : 0 < T) {D : Measure Z}
    [IsProbabilityMeasure D] {K : Set E} (hK : Convex ℝ K) {proj : E → E}
    (hP : IsPythagoreanProjection K proj) (hproj : Measurable proj) {ℓ : E → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) {g : E → Z → E} (hgm : Measurable (Function.uncurry g))
    {α : ℝ} (hα : 0 < α)
    (hsc : ∀ z, ∀ x ∈ K, ∀ y ∈ K, ℓ x z + ⟪g x z, y - x⟫ + α / 2 * ‖y - x‖ ^ 2 ≤ ℓ y z)
    {ρ : ℝ} (hgρ : ∀ z, ∀ x ∈ K, ‖g x z‖ ≤ ρ)
    {x₀ u : E} (hx₀ : x₀ ∈ K) (hint : Integrable (ℓ x₀) D) (hu : u ∈ K) :
    ∫ S : Fin T → Z, trueRisk ℓ D ((T : ℝ)⁻¹ • ∑ t : Fin T,
        sgd proj (fun t => 1 / (α * ((t : ℝ) + 1))) g x₀ S t) ∂Measure.pi (fun _ => D) ≤
      trueRisk ℓ D u + ρ ^ 2 * (1 + log T) / (2 * α * T) := by
  have hbound : ∀ w ∈ K, ∀ z, |ℓ w z| ≤ |ℓ x₀ z| + ρ ^ 2 / (2 * α) := fun w hw z => by
    linarith [abs_sub_le_of_strongConvex hα hgρ hsc hw hx₀ z,
      abs_sub_abs_le_abs_sub (ℓ w z) (ℓ x₀ z)]
  have h := OnlineLearning.integral_trueRisk_average_le_add hT hK hℓ
    (fun z => convexOn_of_forall_add_inner_le hK fun _ hx _ hy =>
      subgrad_of_strongConvex hα hsc z hx hy)
    (hint.abs.add (integrable_const _)) hbound
    (w := fun t S => sgd proj (fun t => 1 / (α * ((t : ℝ) + 1))) g x₀ S t)
    (fun t S => sgd_mem hP _ g hx₀ S t) (fun t => measurable_sgd hproj _ hgm x₀ t)
    (fun t S z => sgd_update proj _ g x₀ S t z) hu
    (fun S => sgd_regret_le_log hT hP hα hgρ hsc hx₀ hu S)
  refine h.trans_eq ?_
  ring

/-! ### High-probability convex Lipschitz SGD -/

/-- **High-probability convex Lipschitz SGD under a uniform excess-loss bound**: combines the
martingale online-to-batch conversion of [CesaBianchiConconiGentile2004, Section II, Proposition 1]
with the fixed-step convex Lipschitz regret bound behind
[ShalevShwartzBenDavid2014, Section 14.3, Theorem 14.8] (locator unverified). If `ℓ · z` has
subgradients `g x z` of norm at most `ρ > 0` on `K`, `‖x₀ - u‖ ≤ B` (`B > 0`), `ℓ x₀` is
`D`-integrable, and `|ℓ w z - ℓ u z| ≤ c` on `K`, then with step size `B / (ρ √T)` and
`δ ∈ (0, 1]`, with probability at least `1 - δ`,
`L_D ((1 / T) ∑ t, x t) ≤ L_D u + B ρ / √T + c √(2 log (1 / δ) / T)`. -/
theorem measureReal_trueRisk_sgd_average_gt_le_of_abs_sub_le {T : ℕ} (hT : 0 < T) {D : Measure Z}
    [IsProbabilityMeasure D] {K : Set E} (hK : Convex ℝ K) {proj : E → E}
    (hP : IsPythagoreanProjection K proj) (hproj : Measurable proj) {ℓ : E → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) {g : E → Z → E} (hgm : Measurable (Function.uncurry g))
    (hsub : ∀ z, ∀ x ∈ K, ∀ y ∈ K, ℓ x z + ⟪g x z, y - x⟫ ≤ ℓ y z)
    {ρ : ℝ} (hρ : 0 < ρ) (hgρ : ∀ z, ∀ x ∈ K, ‖g x z‖ ≤ ρ)
    {x₀ u : E} (hx₀ : x₀ ∈ K) (hint : Integrable (ℓ x₀) D) (hu : u ∈ K)
    {B : ℝ} (hB : 0 < B) (hx₀u : ‖x₀ - u‖ ≤ B) {c : ℝ}
    (hc : ∀ w ∈ K, ∀ z, |ℓ w z - ℓ u z| ≤ c) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : Fin T => D).real
      {S | trueRisk ℓ D u + B * ρ / √(T : ℝ) + c * √(2 * log (1 / δ) / T) <
        trueRisk ℓ D ((T : ℝ)⁻¹ • ∑ t : Fin T,
          sgd proj (fun _ => B / (ρ * √(T : ℝ))) g x₀ S t)} ≤ δ := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hs : 0 < √(T : ℝ) := sqrt_pos.mpr hTr
  have hui : Integrable (ℓ u) D := integrable_of_abs_sub_le hℓ hint fun z => by
    rw [abs_sub_comm]
    exact hc x₀ hx₀ z
  have hreg : ∀ S : Fin T → Z, ∑ t : Fin T,
      (ℓ (sgd proj (fun _ => B / (ρ * √(T : ℝ))) g x₀ S t) (S t) - ℓ u (S t)) ≤
        ρ * B * √(T : ℝ) := fun S => by
    have h := ogd_regret_le_fixed_of_norm_sub_le (K := K) (proj := proj) (x₀ := x₀) (u := u)
      (grad := fun t x => if h : t < T then g x (S ⟨t, h⟩) else 0)
      (f := fun t x => if h : t < T then ℓ x (S ⟨t, h⟩) else 0) hP hx₀ hB hρ
      (fun t x hx => by by_cases h : t < T <;> simp [h, hgρ _ x hx, hρ.le])
      (fun t x hx y hy => by by_cases h : t < T <;> simp [h, hsub _ x hx y hy]) hu hx₀u hT
    rw [← Fin.sum_univ_eq_sum_range] at h
    simpa [sgd_def] using h
  have hrate : ρ * B * √(T : ℝ) / (T : ℝ) = B * ρ / √(T : ℝ) := by
    rw [div_eq_div_iff hTr.ne' hs.ne']
    linear_combination (ρ * B) * mul_self_sqrt hTr.le
  simpa only [hrate] using OnlineLearning.measureReal_trueRisk_average_gt_le (D := D) hT hℓ
    (fun z => convexOn_of_forall_add_inner_le hK (hsub z)) hui hc
    (w := fun t S => sgd proj (fun _ => B / (ρ * √(T : ℝ))) g x₀ S t)
    (fun t S => sgd_mem hP _ g hx₀ S t) (fun t => measurable_sgd hproj _ hgm x₀ t)
    (fun _ _ hts S z => sgd_update_of_le proj _ g x₀ S hts z) hreg hδ hδ1

/-- **High-probability convex Lipschitz SGD on a bounded domain**: if every `x ∈ K` satisfies
`‖x - u‖ ≤ B` (`B > 0`), then `|ℓ w z - ℓ u z| ≤ B ρ` on `K` and projected SGD with step size
`B / (ρ √T)` satisfies
`L_D ((1 / T) ∑ t, x t) ≤ L_D u + B ρ / √T + B ρ √(2 log (1 / δ) / T)`
with probability at least `1 - δ` (`δ ∈ (0, 1]`). -/
theorem measureReal_trueRisk_sgd_average_gt_le {T : ℕ} (hT : 0 < T) {D : Measure Z}
    [IsProbabilityMeasure D] {K : Set E} (hK : Convex ℝ K) {proj : E → E}
    (hP : IsPythagoreanProjection K proj) (hproj : Measurable proj) {ℓ : E → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) {g : E → Z → E} (hgm : Measurable (Function.uncurry g))
    (hsub : ∀ z, ∀ x ∈ K, ∀ y ∈ K, ℓ x z + ⟪g x z, y - x⟫ ≤ ℓ y z)
    {ρ : ℝ} (hρ : 0 < ρ) (hgρ : ∀ z, ∀ x ∈ K, ‖g x z‖ ≤ ρ)
    {x₀ u : E} (hx₀ : x₀ ∈ K) (hint : Integrable (ℓ x₀) D) (hu : u ∈ K)
    {B : ℝ} (hB : 0 < B) (hKB : ∀ x ∈ K, ‖x - u‖ ≤ B) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : Fin T => D).real
      {S | trueRisk ℓ D u + B * ρ / √(T : ℝ) + B * ρ * √(2 * log (1 / δ) / T) <
        trueRisk ℓ D ((T : ℝ)⁻¹ • ∑ t : Fin T,
          sgd proj (fun _ => B / (ρ * √(T : ℝ))) g x₀ S t)} ≤ δ :=
  measureReal_trueRisk_sgd_average_gt_le_of_abs_sub_le hT hK hP hproj hℓ hgm hsub hρ hgρ hx₀ hint
    hu hB (hKB x₀ hx₀)
    (fun w hw z => (abs_sub_le_of_forall_add_inner_le (hsub z) (hgρ z) hw hu).trans
      (by nlinarith [hKB w hw]))
    hδ hδ1

/-! ### High-probability strongly convex SGD -/

/-- **High-probability strongly convex SGD (Azuma–Hoeffding form)**: combines
[Hazan2022, Theorem 3.3] with [CesaBianchiConconiGentile2004, Section II, Proposition 1]. For
per-example `α`-strongly convex losses with subgradients of norm at most `ρ` on `K` and `ℓ x₀`
integrable, projected SGD with step sizes `η t = 1 / (α (t + 1))` satisfies
`L_D ((1 / T) ∑ t, x t) ≤ L_D u + ρ² (1 + log T) / (2 α T) + (ρ² / (2 α)) √(2 log (1 / δ) / T)`
with probability at least `1 - δ` (`δ ∈ (0, 1]`), with no separate diameter assumption. -/
theorem measureReal_trueRisk_sgd_average_gt_le_log {T : ℕ} (hT : 0 < T) {D : Measure Z}
    [IsProbabilityMeasure D] {K : Set E} (hK : Convex ℝ K) {proj : E → E}
    (hP : IsPythagoreanProjection K proj) (hproj : Measurable proj) {ℓ : E → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) {g : E → Z → E} (hgm : Measurable (Function.uncurry g))
    {α : ℝ} (hα : 0 < α)
    (hsc : ∀ z, ∀ x ∈ K, ∀ y ∈ K, ℓ x z + ⟪g x z, y - x⟫ + α / 2 * ‖y - x‖ ^ 2 ≤ ℓ y z)
    {ρ : ℝ} (hgρ : ∀ z, ∀ x ∈ K, ‖g x z‖ ≤ ρ)
    {x₀ u : E} (hx₀ : x₀ ∈ K) (hint : Integrable (ℓ x₀) D) (hu : u ∈ K)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : Fin T => D).real
      {S | trueRisk ℓ D u + ρ ^ 2 * (1 + log T) / (2 * α * T) +
          (ρ ^ 2 / (2 * α)) * √(2 * log (1 / δ) / T) <
        trueRisk ℓ D ((T : ℝ)⁻¹ • ∑ t : Fin T,
          sgd proj (fun t => 1 / (α * ((t : ℝ) + 1))) g x₀ S t)} ≤ δ := by
  have hui : Integrable (ℓ u) D := integrable_of_abs_sub_le hℓ hint
    (abs_sub_le_of_strongConvex hα hgρ hsc hu hx₀)
  have hrate : ρ ^ 2 / (2 * α) * (1 + log T) / (T : ℝ) = ρ ^ 2 * (1 + log T) / (2 * α * T) := by
    ring
  simpa only [hrate] using OnlineLearning.measureReal_trueRisk_average_gt_le (D := D) hT hℓ
    (fun z => convexOn_of_forall_add_inner_le hK fun _ hx _ hy =>
      subgrad_of_strongConvex hα hsc z hx hy)
    hui (fun w hw z => abs_sub_le_of_strongConvex hα hgρ hsc hw hu z)
    (w := fun t S => sgd proj (fun t => 1 / (α * ((t : ℝ) + 1))) g x₀ S t)
    (fun t S => sgd_mem hP _ g hx₀ S t) (fun t => measurable_sgd hproj _ hgm x₀ t)
    (fun _ _ hts S z => sgd_update_of_le proj _ g x₀ S hts z)
    (fun S => sgd_regret_le_log hT hP hα hgρ hsc hx₀ hu S) hδ hδ1

/-- **Variance-sensitive Bernstein bound for strongly convex SGD**: combines
[Hazan2022, Theorem 3.3] with the Freedman–Bernstein martingale online-to-batch conversion
([CesaBianchiConconiGentile2004, Section II, Proposition 1]; [Freedman1975]). Under the hypotheses
of `measureReal_trueRisk_sgd_average_gt_le_log`, if the excess loss `z ↦ ℓ w z - ℓ u z` has
variance at most `s2` under `D` for every `w ∈ K`, then with probability at least `1 - δ`
(`δ ∈ (0, 1]`),
`L_D ((1 / T) ∑ t, x t) ≤ L_D u + ρ² (1 + log T) / (2 α T) + √(2 s2 log (1 / δ) / T) +
2 ρ² log (1 / δ) / (3 α T)`. In the zero-variance regime `s2 = 0`, this yields an
`O((log T + log (1 / δ)) / (α T))` rate. -/
theorem measureReal_trueRisk_sgd_average_gt_le_log_bernstein {T : ℕ} (hT : 0 < T) {D : Measure Z}
    [IsProbabilityMeasure D] {K : Set E} (hK : Convex ℝ K) {proj : E → E}
    (hP : IsPythagoreanProjection K proj) (hproj : Measurable proj) {ℓ : E → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) {g : E → Z → E} (hgm : Measurable (Function.uncurry g))
    {α : ℝ} (hα : 0 < α)
    (hsc : ∀ z, ∀ x ∈ K, ∀ y ∈ K, ℓ x z + ⟪g x z, y - x⟫ + α / 2 * ‖y - x‖ ^ 2 ≤ ℓ y z)
    {ρ : ℝ} (hgρ : ∀ z, ∀ x ∈ K, ‖g x z‖ ≤ ρ)
    {x₀ u : E} (hx₀ : x₀ ∈ K) (hint : Integrable (ℓ x₀) D) (hu : u ∈ K) {s2 : ℝ}
    (hvar : ∀ w ∈ K, ∫ z, ((ℓ w z - ℓ u z) - (trueRisk ℓ D w - trueRisk ℓ D u)) ^ 2 ∂D ≤ s2)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let L := log (1 / δ)
    (Measure.pi fun _ : Fin T => D).real
      {S | trueRisk ℓ D u + ρ ^ 2 * (1 + log T) / (2 * α * T) +
          √(2 * s2 * L / T) + 2 * ρ ^ 2 * L / (3 * α * T) <
        trueRisk ℓ D ((T : ℝ)⁻¹ • ∑ t : Fin T,
          sgd proj (fun t => 1 / (α * ((t : ℝ) + 1))) g x₀ S t)} ≤ δ := by
  dsimp only
  have hintK : ∀ w ∈ K, Integrable (ℓ w) D := fun w hw =>
    integrable_of_abs_sub_le hℓ hint (abs_sub_le_of_strongConvex hα hgρ hsc hw hx₀)
  have hvar' : ∀ (t : Fin T) (S : Fin T → Z),
      ∫ z, ((ℓ (sgd proj (fun t => 1 / (α * ((t : ℝ) + 1))) g x₀ S t) z - ℓ u z) -
        ∫ z', (ℓ (sgd proj (fun t => 1 / (α * ((t : ℝ) + 1))) g x₀ S t) z' - ℓ u z') ∂D) ^ 2
        ∂D ≤ s2 := fun t S => by
    have hmem := sgd_mem hP (fun t => 1 / (α * ((t : ℝ) + 1))) g hx₀ S t
    rw [integral_sub (hintK _ hmem) (hintK u hu), ← trueRisk_def, ← trueRisk_def]
    exact hvar _ hmem
  have hrate : ρ ^ 2 / (2 * α) * (1 + log T) / (T : ℝ) = ρ ^ 2 * (1 + log T) / (2 * α * T) := by
    ring
  have hbern_c : 4 * (ρ ^ 2 / (2 * α)) * log (1 / δ) / (3 * (T : ℝ)) =
      2 * ρ ^ 2 * log (1 / δ) / (3 * α * T) := by ring
  simpa only [hrate, hbern_c] using
    OnlineLearning.measureReal_trueRisk_average_gt_le_bernstein (D := D) hT hℓ
      (fun z => convexOn_of_forall_add_inner_le hK fun _ hx _ hy =>
        subgrad_of_strongConvex hα hsc z hx hy)
      (hintK u hu) (fun w hw z => abs_sub_le_of_strongConvex hα hgρ hsc hw hu z)
      (w := fun t S => sgd proj (fun t => 1 / (α * ((t : ℝ) + 1))) g x₀ S t)
      (fun t S => sgd_mem hP _ g hx₀ S t) (fun t => measurable_sgd hproj _ hgm x₀ t)
      (fun _ _ hts S z => sgd_update_of_le proj _ g x₀ S hts z) hvar'
      (fun S => sgd_regret_le_log hT hP hα hgρ hsc hx₀ hu S) hδ hδ1

/-! ### Non-vacuity witness -/

private example :
    let val : Bool → ℝ := fun b => if b then 1 else -1
    let D : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac true +
      (1 / 2 : ENNReal) • Measure.dirac false
    let proj : ℝ → ℝ := fun x => max (-1) (min 1 x)
    let ℓ : ℝ → Bool → ℝ := fun x b => (x - val b) ^ 2 / 2
    let g : ℝ → Bool → ℝ := fun x b => x - val b
    (∫ S : Fin 100 → Bool, trueRisk ℓ D ((100 : ℝ)⁻¹ • ∑ t : Fin 100,
        sgd proj (fun t => 1 / (1 * ((t : ℝ) + 1))) g 1 S t) ∂Measure.pi (fun _ => D) ≤
      trueRisk ℓ D 0 + 2 ^ 2 * (1 + log (100 : ℕ)) / (2 * 1 * (100 : ℕ))) ∧
    ((Measure.pi fun _ : Fin 100 => D).real
      {S | trueRisk ℓ D 0 + 1 * 2 / √((100 : ℕ) : ℝ) +
          1 * 2 * √(2 * log (1 / (1 / 10 : ℝ)) / (100 : ℕ)) <
        trueRisk ℓ D ((100 : ℝ)⁻¹ • ∑ t : Fin 100,
          sgd proj (fun _ => 1 / (2 * √((100 : ℕ) : ℝ))) g 1 S t)} ≤ 1 / 10) ∧
    ((Measure.pi fun _ : Fin 100 => D).real
      {S | trueRisk ℓ D 0 + 2 ^ 2 * (1 + log (100 : ℕ)) / (2 * 1 * (100 : ℕ)) +
          √(2 * 1 * log (1 / (1 / 10 : ℝ)) / (100 : ℕ)) +
          2 * 2 ^ 2 * log (1 / (1 / 10 : ℝ)) / (3 * 1 * (100 : ℕ)) <
        trueRisk ℓ D ((100 : ℝ)⁻¹ • ∑ t : Fin 100,
          sgd proj (fun t => 1 / (1 * ((t : ℝ) + 1))) g 1 S t)} ≤ 1 / 10) := by
  intro val D proj ℓ g
  have hD : IsProbabilityMeasure D := ⟨by
    simp only [D, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [← ENNReal.add_div, one_add_one_eq_two, ENNReal.div_self (by norm_num) (by norm_num)]⟩
  have hP : IsPythagoreanProjection (Set.Icc (-1 : ℝ) 1) proj :=
    ⟨fun y => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, fun y z hz => by
      simp only [proj, Real.norm_eq_abs]
      rcases le_total y 1 with hy1 | hy1
      · rw [min_eq_right hy1]
        rcases le_total (-1) y with hy0 | hy0
        · rw [max_eq_right hy0]
        · rw [max_eq_left hy0, abs_of_nonpos (by linarith [hz.1]),
            abs_of_nonpos (by linarith [hz.1])]
          linarith
      · rw [min_eq_left hy1, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
          abs_of_nonneg (by linarith [hz.2]), abs_of_nonneg (by linarith [hz.2])]
        linarith⟩
  have hproj : Measurable proj := measurable_const.max (measurable_const.min measurable_id)
  have hℓ : Measurable (Function.uncurry ℓ) :=
    ((measurable_fst.sub ((measurable_of_finite val).comp measurable_snd)).pow_const 2).div_const 2
  have hgm : Measurable (Function.uncurry g) :=
    measurable_fst.sub ((measurable_of_finite val).comp measurable_snd)
  have hsc : ∀ b, ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      ℓ x b + ⟪g x b, y - x⟫ + 1 / 2 * ‖y - x‖ ^ 2 ≤ ℓ y b := fun b x _ y _ => by
    simp only [ℓ, g, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    linarith [show (x - val b) ^ 2 / 2 + (y - x) * (x - val b) + 1 / 2 * (y - x) ^ 2 =
      (y - val b) ^ 2 / 2 by ring]
  have hgρ : ∀ b, ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖g x b‖ ≤ 2 := fun b x hx => by
    cases b <;> simp only [g, val, Bool.false_eq_true, ↓reduceIte, Real.norm_eq_abs, abs_le] <;>
      constructor <;> linarith [hx.1, hx.2]
  have hvar : ∀ w ∈ Set.Icc (-1 : ℝ) 1,
      ∫ b, ((ℓ w b - ℓ 0 b) - (trueRisk ℓ D w - trueRisk ℓ D 0)) ^ 2 ∂D ≤ 1 := fun w hw => by
    have : IsFiniteMeasure ((1 / 2 : ENNReal) • Measure.dirac true) := ⟨by simp⟩
    have : IsFiniteMeasure ((1 / 2 : ENNReal) • Measure.dirac false) := ⟨by simp⟩
    have htr (v : ℝ) : trueRisk ℓ D v = (v ^ 2 + 1) / 2 := by
      rw [trueRisk_def, integral_add_measure Integrable.of_finite Integrable.of_finite,
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      simp only [ℓ, val, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul,
        Bool.false_eq_true, ↓reduceIte]
      ring
    rw [htr w, htr 0]
    refine (integral_mono Integrable.of_finite (integrable_const (1 : ℝ)) fun b => ?_).trans_eq
      (by rw [integral_const, probReal_univ, smul_eq_mul, mul_one])
    cases b <;> simp only [ℓ, val, Bool.false_eq_true, ↓reduceIte] <;> nlinarith [hw.1, hw.2]
  exact ⟨integral_trueRisk_sgd_average_le_log (by norm_num) (convex_Icc (-1) 1) hP hproj hℓ hgm
      zero_lt_one hsc hgρ ⟨by norm_num, le_rfl⟩ Integrable.of_finite ⟨by norm_num, by norm_num⟩,
    measureReal_trueRisk_sgd_average_gt_le (by norm_num) (convex_Icc (-1) 1) hP hproj hℓ hgm
      (fun b _ hx _ hy => subgrad_of_strongConvex zero_lt_one hsc b hx hy) (by norm_num) hgρ
      ⟨by norm_num, le_rfl⟩ Integrable.of_finite ⟨by norm_num, by norm_num⟩ zero_lt_one
      (fun x hx => by
        rw [sub_zero, Real.norm_eq_abs, abs_le]
        exact hx) (by norm_num) (by norm_num),
    measureReal_trueRisk_sgd_average_gt_le_log_bernstein (by norm_num) (convex_Icc (-1) 1) hP
      hproj hℓ hgm zero_lt_one hsc hgρ ⟨by norm_num, le_rfl⟩ Integrable.of_finite
      ⟨by norm_num, by norm_num⟩ hvar (by norm_num) (by norm_num)⟩

end Cslib.MachineLearning
