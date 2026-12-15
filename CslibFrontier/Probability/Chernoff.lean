/-
Copyright (c) 2026 Samuel Schlesinger, Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Moments.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.BennettStep
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp

/-!
# Multiplicative Chernoff bounds

Let `X = ∑ i, score i (outcome i)` be a sum of independent scores with values in `[0, 1]`, the
coordinates of `outcome` drawn from the product `Cslib.Probability.PMF.pi p`, and let `μ` bound
its mean `∑ i, ∑ a, p i a * score i a`. The multiplicative Chernoff bounds compare `X` with
multiples of `μ`; Mitzenmacher and Upfal prove them for sums of independent `0`/`1` trials with
`μ` the mean [Mitzenmacher and Upfal, Section 4.2][MitzenmacherUpfal2017], and the same proofs
apply to `[0, 1]`-valued scores and to a bound `μ` on the mean in the appropriate direction:

* if the mean is at most `μ`, then `X ≥ (1 + δ) μ` with probability at most
  `exp (μ (δ - (1 + δ) log (1 + δ)))`, hence at most `exp (-δ² μ / (2 + δ))`, and at most
  `exp (-δ² μ / 3)` when `δ ≤ 1`;
* if the mean is at least `μ`, then `X ≤ (1 - δ) μ` with probability at most `exp (-δ² μ / 2)`.

The proofs follow the moment generating function method: Mathlib's Chernoff bound
`ProbabilityTheory.measure_ge_le_exp_mul_mgf`, multiplicativity of the moment generating function
under independence, and the convexity estimate `exp (t s) ≤ 1 + s (exp t - 1)` for `s ∈ [0, 1]`
(`Cslib.Probability.PMF.mgf_pi_sum_le`). The subset bound uses the corresponding product measure.
The other bounds use ordinary PMF event probabilities.
For fair coins, counting bit strings whose weight deviates from half the length,
the additive Hoeffding bound `Cslib.BitString.card_filter_le_card_filter_sub_half_le` is already
stronger than the multiplicative forms, so no separate counting form is given here.

## Main results

* `Cslib.Probability.PMF.mgf_pi_sum_le`: the moment generating function of the sum is at most
  `exp (mean * (exp t - 1))`.
* `Cslib.Probability.PMF.pi_sum_ge_le_exp`, `Cslib.Probability.PMF.pi_sum_le_le_exp`: the
  Chernoff bound for every parameter `t`.
* `Cslib.Probability.PMF.pi_sum_ge_one_add_mul_le_exp_log`: the sharp multiplicative upper tail.
* `Cslib.Probability.PMF.pi_sum_ge_one_add_mul`,
  `Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one`,
  `Cslib.Probability.PMF.pi_sum_ge_mean_add_mul_of_mean_le`: the simplified multiplicative and
  additive-offset upper tails.
* `Cslib.Probability.PMF.pi_sum_le_one_sub_mul`: the lower tail.
* `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_mul`: the two-sided bound for `δ ≤ 1`.
* `Cslib.Probability.PMF.chernoff_ratio_exponent_eq`: algebraic rewrite of `δ² μ / (2 + δ)` at
  `δ = (a - μ) / μ` into `(a - μ)² / (a + μ)`.
* `Cslib.Probability.PMF.pi_sum_ge_add_bernstein`,
  `Cslib.Probability.PMF.pi_sum_le_sub_bernstein`,
  `Cslib.Probability.PMF.pi_sum_abs_sub_ge_bernstein`: additive-deviation Bernstein–Chernoff upper,
  lower, and two-sided tails `exp (-t² / (2 (μ + t / 3)))` via `sq_div_two_mul_le_klFun_one_add`
  ([Bennett1962], [BoucheronLugosiMassart2013]).
* `Cslib.Probability.PMF.measure_pi_sum_abs_sub_ge_of_card_le`: two-sided deviations
  on a subset of i.i.d. draws at a common scale for several subset sizes.
* `Cslib.Probability.PMF.chernoff_lower_tail`,
  `Cslib.Probability.PMF.bernoulli_sum_ge_add_bernstein`,
  `Cslib.Probability.PMF.bernoulli_sum_abs_sub_ge_bernstein`: i.i.d. `PMF.coin` specializations.

## References

* [M. Mitzenmacher, E. Upfal, *Probability and Computing*, Section 4.2][MitzenmacherUpfal2017]
* [N. Alon, J. H. Spencer, *The Probabilistic Method*, Appendix A][AlonSpencer2016]
* [G. Bennett, *Probability inequalities for the sum of independent random variables*][Bennett1962]
* [S. Boucheron, G. Lugosi, P. Massart, *Concentration Inequalities*][BoucheronLugosiMassart2013]
-/

public section

namespace Cslib.Probability.PMF

open MeasureTheory ProbabilityTheory
open scoped unitInterval

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- For `s ∈ [0, 1]`, convexity of the exponential bounds `exp (t s)` by the chord
`1 + s (exp t - 1)`. -/
private theorem exp_mul_le_one_add_mul {s : ℝ} (hs : s ∈ Set.Icc 0 1) (t : ℝ) :
    Real.exp (t * s) ≤ 1 + s * (Real.exp t - 1) := by
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ t) (sub_nonneg.mpr hs.2) hs.1
    (sub_add_cancel 1 s)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_comm s t] at h
  linarith

/-- Scores in `[0, 1]` on the support have a nonnegative mean. -/
private theorem mean_nonneg (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) :
    0 ≤ ∑ i, ∑ a, (p i a).toReal * score i a :=
  Finset.sum_nonneg fun i _ => sum_toReal_mul_nonneg (p i) (fun a ha => (hscore i a ha).1)

/-- **The Chernoff moment bound**: the moment generating function of a sum of independent scores
in `[0, 1]` is at most `exp (mean * (exp t - 1))`. -/
theorem mgf_pi_sum_le [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) (t : ℝ) :
    mgf (fun outcome => ∑ i, score i (outcome i)) (pi p).toMeasure t ≤
      Real.exp ((∑ i, ∑ a, (p i a).toReal * score i a) * (Real.exp t - 1)) := by
  let μ := (pi p).toMeasure
  let X (i : ι) (outcome : ∀ i, α i) := score i (outcome i)
  have hindep : iIndepFun X μ :=
    (iIndepFun_pi p).comp score (fun _ => measurable_of_countable _)
  have hsum : (fun outcome => ∑ i, score i (outcome i)) = ∑ i, X i := by
    funext outcome
    simp only [Finset.sum_apply, X]
  have hcoord (i : ι) : mgf (X i) μ t = ∑ a, (p i a).toReal * Real.exp (t * score i a) := by
    have hmap := integral_map (μ := μ) (measurable_pi_apply i).aemeasurable
      (f := fun a => Real.exp (t * score i a)) (measurable_of_countable _).aestronglyMeasurable
    change ∫ outcome, (fun a => Real.exp (t * score i a)) (outcome i) ∂μ = _
    rw [← hmap]
    simp only [μ, PMF.toMeasure_map _ _ (measurable_pi_apply i), pi_map_eval,
      PMF.integral_eq_sum, smul_eq_mul]
  have hle (i : ι) : mgf (X i) μ t ≤
      Real.exp ((∑ a, (p i a).toReal * score i a) * (Real.exp t - 1)) := by
    rw [hcoord]
    calc ∑ a, (p i a).toReal * Real.exp (t * score i a)
        ≤ ∑ a, (p i a).toReal * (1 + score i a * (Real.exp t - 1)) :=
          sum_toReal_mul_mono_support (p i) fun a ha => exp_mul_le_one_add_mul (hscore i a ha) t
      _ = 1 + (∑ a, (p i a).toReal * score i a) * (Real.exp t - 1) := by
          simp only [mul_add, mul_one, Finset.sum_add_distrib, sum_toReal, Finset.sum_mul,
            mul_assoc]
      _ ≤ _ := by linarith [Real.add_one_le_exp ((∑ a, (p i a).toReal * score i a) *
            (Real.exp t - 1))]
  rw [hsum, hindep.mgf_sum (fun _ => measurable_of_countable _), Finset.sum_mul, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg) (fun i _ => hle i)

private theorem pi_sum_tail_le_exp (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) {t ε : ℝ} {E : Set (∀ i, α i)}
    (hE : ∀ [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)],
      (pi p).toMeasure.real E ≤
        Real.exp (-t * ε) * mgf (fun outcome => ∑ i, score i (outcome i)) (pi p).toMeasure t) :
    ((pi p).toOuterMeasure E).toReal ≤
      Real.exp (-t * ε + (∑ i, ∑ a, (p i a).toReal * score i a) * (Real.exp t - 1)) := by
  let (i : ι) : MeasurableSpace (α i) := ⊤
  have h := hE
  rw [measureReal_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
    ((Set.to_countable _).measurableSet)] at h
  rw [Real.exp_add]
  exact h.trans (mul_le_mul_of_nonneg_left (mgf_pi_sum_le p score hscore t) (Real.exp_pos _).le)

/-- **The Chernoff bound** for the upper tail, with a free parameter `t ≥ 0`: a sum of
independent scores in `[0, 1]` is at least `ε` with probability at most
`exp (-t ε + mean * (exp t - 1))`. -/
theorem pi_sum_ge_le_exp (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) {t : ℝ} (ht : 0 ≤ t)
    (ε : ℝ) :
    ((pi p).toOuterMeasure {outcome | ε ≤ ∑ i, score i (outcome i)}).toReal ≤
      Real.exp (-t * ε + (∑ i, ∑ a, (p i a).toReal * score i a) * (Real.exp t - 1)) :=
  pi_sum_tail_le_exp p score hscore (measure_ge_le_exp_mul_mgf ε ht Integrable.of_finite)

/-- **The Chernoff bound** for the lower tail, with a free parameter `t ≤ 0`: a sum of
independent scores in `[0, 1]` is at most `ε` with probability at most
`exp (-t ε + mean * (exp t - 1))`. -/
theorem pi_sum_le_le_exp (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) {t : ℝ} (ht : t ≤ 0)
    (ε : ℝ) :
    ((pi p).toOuterMeasure {outcome | ∑ i, score i (outcome i) ≤ ε}).toReal ≤
      Real.exp (-t * ε + (∑ i, ∑ a, (p i a).toReal * score i a) * (Real.exp t - 1)) :=
  pi_sum_tail_le_exp p score hscore (measure_le_le_exp_mul_mgf ε ht Integrable.of_finite)

/-- **The sharp multiplicative Chernoff bound** [Mitzenmacher and Upfal, Section 4.2]
[MitzenmacherUpfal2017]: if independent scores in `[0, 1]` have mean at most `μ`, their sum is at
least `(1 + δ) μ` with probability at most `exp (μ (δ - (1 + δ) log (1 + δ)))`, that is,
`(exp δ / (1 + δ) ^ (1 + δ)) ^ μ`, for every `δ ≥ 0`. -/
theorem pi_sum_ge_one_add_mul_le_exp_log (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) {μ δ : ℝ}
    (hμ : ∑ i, ∑ a, (p i a).toReal * score i a ≤ μ) (hδ : 0 ≤ δ) :
    ((pi p).toOuterMeasure {outcome | (1 + δ) * μ ≤ ∑ i, score i (outcome i)}).toReal ≤
      Real.exp (μ * (δ - (1 + δ) * Real.log (1 + δ))) := by
  have hpos : 0 < 1 + δ := by linarith
  refine (pi_sum_ge_le_exp p score hscore
    (Real.log_nonneg (show (1 : ℝ) ≤ 1 + δ by linarith)) _).trans ?_
  rw [Real.exp_log hpos, add_sub_cancel_left]
  gcongr
  linarith [mul_le_mul_of_nonneg_right hμ hδ,
    show -Real.log (1 + δ) * ((1 + δ) * μ) + μ * δ = μ * (δ - (1 + δ) * Real.log (1 + δ)) by ring]

private theorem mul_sub_one_add_mul_log_le {μ δ : ℝ} (hμ0 : 0 ≤ μ) (hδ : 0 ≤ δ) :
    μ * (δ - (1 + δ) * Real.log (1 + δ)) ≤ -(δ ^ 2 * μ / (2 + δ)) := by
  calc μ * (δ - (1 + δ) * Real.log (1 + δ))
      ≤ μ * (δ - (1 + δ) * (2 * δ / (δ + 2))) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left
          (mul_le_mul_of_nonneg_left (Real.le_log_one_add_of_nonneg hδ) (by linarith)) δ) hμ0
    _ = -(δ ^ 2 * μ / (2 + δ)) := by
        have : (0 : ℝ) < 2 + δ := by linarith
        field_simp
        ring

/-- **The multiplicative Chernoff bound**: if independent scores in `[0, 1]` have mean at most
`μ`, their sum is at least `(1 + δ) μ` with probability at most `exp (-δ² μ / (2 + δ))`, for every
`δ ≥ 0`. This follows from the sharp bound and `2 δ / (2 + δ) ≤ log (1 + δ)`. -/
theorem pi_sum_ge_one_add_mul (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) {μ δ : ℝ}
    (hμ : ∑ i, ∑ a, (p i a).toReal * score i a ≤ μ) (hδ : 0 ≤ δ) :
    ((pi p).toOuterMeasure {outcome | (1 + δ) * μ ≤ ∑ i, score i (outcome i)}).toReal ≤
      Real.exp (-(δ ^ 2 * μ / (2 + δ))) :=
  (pi_sum_ge_one_add_mul_le_exp_log p score hscore hμ hδ).trans
    (Real.exp_le_exp.mpr (mul_sub_one_add_mul_log_le ((mean_nonneg p score hscore).trans hμ) hδ))

/-- **The multiplicative Chernoff bound for `δ ≤ 1`** [Mitzenmacher and Upfal, Section 4.2]
[MitzenmacherUpfal2017]: if independent scores in `[0, 1]` have mean at most `μ`, their sum is at
least `(1 + δ) μ` with probability at most `exp (-δ² μ / 3)`, for `0 ≤ δ ≤ 1`. -/
theorem pi_sum_ge_one_add_mul_of_le_one (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) {μ δ : ℝ}
    (hμ : ∑ i, ∑ a, (p i a).toReal * score i a ≤ μ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    ((pi p).toOuterMeasure {outcome | (1 + δ) * μ ≤ ∑ i, score i (outcome i)}).toReal ≤
      Real.exp (-(δ ^ 2 * μ / 3)) := by
  refine (pi_sum_ge_one_add_mul p score hscore hμ hδ).trans (Real.exp_le_exp.mpr ?_)
  have hμ0 : 0 ≤ μ := (mean_nonneg p score hscore).trans hμ
  rw [neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

/-- **Additive-offset Chernoff upper tail** when `mean ≤ μ`: if independent scores in `[0, 1]` have
mean at most `μ` and `0 ≤ δ ≤ 1`, their sum exceeds `mean + δ * μ` with probability at most
`exp (-δ² μ / 3)`. -/
theorem pi_sum_ge_mean_add_mul_of_mean_le (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) {μ δ : ℝ}
    (hμ : ∑ i, ∑ a, (p i a).toReal * score i a ≤ μ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    ((pi p).toOuterMeasure
        {outcome | (∑ i, ∑ a, (p i a).toReal * score i a) + δ * μ ≤
          ∑ i, score i (outcome i)}).toReal ≤
      Real.exp (-(δ ^ 2 * μ / 3)) := by
  set mean := ∑ i, ∑ a, (p i a).toReal * score i a
  have hμ0 : 0 ≤ μ := (mean_nonneg p score hscore).trans hμ
  have hpos : 0 < 1 + δ := by linarith
  have hlog_le : Real.log (1 + δ) ≤ δ := by linarith [Real.log_le_sub_one_of_pos hpos]
  refine (pi_sum_ge_le_exp p score hscore
      (Real.log_nonneg (show (1 : ℝ) ≤ 1 + δ by linarith)) _).trans (Real.exp_le_exp.mpr ?_)
  rw [Real.exp_log hpos, add_sub_cancel_left]
  have hstep1 : -Real.log (1 + δ) * (mean + δ * μ) + mean * δ ≤
      μ * (δ - (1 + δ) * Real.log (1 + δ)) := by
    have hmul := mul_le_mul_of_nonneg_right hμ (sub_nonneg.mpr hlog_le)
    linarith
  have hstep3 : -(δ ^ 2 * μ / (2 + δ)) ≤ -(δ ^ 2 * μ / 3) := by
    rw [neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  exact hstep1.trans ((mul_sub_one_add_mul_log_le hμ0 hδ).trans hstep3)

/-- **The multiplicative Chernoff bound for the lower tail** [Mitzenmacher and Upfal,
Section 4.2][MitzenmacherUpfal2017]: if independent scores in `[0, 1]` have mean at least `μ`,
their sum is at most `(1 - δ) μ` with probability at most `exp (-δ² μ / 2)`, for every `δ ≥ 0`.
The proof takes the parameter `t = -δ` and uses `exp (-δ) ≤ 1 - δ + δ² / 2`. -/
theorem pi_sum_le_one_sub_mul (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) {μ δ : ℝ}
    (hμ : μ ≤ ∑ i, ∑ a, (p i a).toReal * score i a) (hδ : 0 ≤ δ) :
    ((pi p).toOuterMeasure {outcome | ∑ i, score i (outcome i) ≤ (1 - δ) * μ}).toReal ≤
      Real.exp (-(δ ^ 2 * μ / 2)) := by
  rcases lt_or_ge μ 0 with hμ0 | hμ0
  · exact (toOuterMeasure_toReal_le_one _ _).trans
      (Real.one_le_exp (neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hμ0.le) zero_le_two)))
  refine (pi_sum_le_le_exp p score hscore (neg_nonpos.mpr hδ) _).trans (Real.exp_le_exp.mpr ?_)
  have hexp : Real.exp (-δ) - 1 ≤ 0 := sub_nonpos.2 (Real.exp_le_one_iff.2 (by linarith))
  calc -(-δ) * ((1 - δ) * μ) + (∑ i, ∑ a, (p i a).toReal * score i a) * (Real.exp (-δ) - 1)
      ≤ -(-δ) * ((1 - δ) * μ) + μ * (Real.exp (-δ) - 1) :=
        add_le_add le_rfl (mul_le_mul_of_nonpos_right hμ hexp)
    _ ≤ -(-δ) * ((1 - δ) * μ) + μ * (1 - δ + δ ^ 2 / 2 - 1) := by
        gcongr
        exact Real.exp_neg_le_one_sub_add_sq_div_two hδ
    _ = -(δ ^ 2 * μ / 2) := by ring

/-- **The two-sided multiplicative Chernoff bound** [Mitzenmacher and Upfal, Section 4.2]
[MitzenmacherUpfal2017]: a sum of independent scores in `[0, 1]` deviates from its mean by at
least `δ` times the mean with probability at most `2 exp (-δ² mean / 3)`, for `0 ≤ δ ≤ 1`. -/
theorem pi_sum_abs_sub_mean_ge_mul (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    ((pi p).toOuterMeasure {outcome | δ * ∑ i, ∑ a, (p i a).toReal * score i a ≤
      |∑ i, score i (outcome i) - ∑ i, ∑ a, (p i a).toReal * score i a|}).toReal ≤
        2 * Real.exp (-(δ ^ 2 * (∑ i, ∑ a, (p i a).toReal * score i a) / 3)) := by
  set mean := ∑ i, ∑ a, (p i a).toReal * score i a
  have hmean0 : 0 ≤ mean := mean_nonneg p score hscore
  have hunion := toOuterMeasure_abs_sub_ge_toReal_le (pi p)
    (fun outcome => ∑ i, score i (outcome i)) mean (δ * mean)
  simp only [show mean + δ * mean = (1 + δ) * mean by ring,
    show mean - δ * mean = (1 - δ) * mean by ring] at hunion
  have hcmp : Real.exp (-(δ ^ 2 * mean / 2)) ≤ Real.exp (-(δ ^ 2 * mean / 3)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
  linarith [pi_sum_ge_one_add_mul_of_le_one p score hscore le_rfl hδ hδ₁,
    pi_sum_le_one_sub_mul p score hscore le_rfl hδ]

/-- Algebraic rewrite of the multiplicative Chernoff exponent `δ² μ / (2 + δ)` at
`δ = (a - μ) / μ` into `(a - μ)² / (a + μ)` when `0 < μ` and `0 ≤ a`. -/
theorem chernoff_ratio_exponent_eq {μ a : ℝ} (hμ : 0 < μ) (ha : 0 ≤ a) :
    ((a - μ) / μ) ^ 2 * μ / (2 + (a - μ) / μ) = (a - μ) ^ 2 / (a + μ) := by
  have hpos : 0 < a + μ := add_pos_of_nonneg_of_pos ha hμ
  have hden : a + μ = (2 + (a - μ) / μ) * μ := by
    rw [add_mul, div_mul_cancel₀ _ hμ.ne']
    ring
  have h2 : 2 + (a - μ) / μ ≠ 0 := fun h => hpos.ne' (by rw [hden, h, zero_mul])
  rw [div_eq_div_iff h2 hpos.ne', hden]
  calc ((a - μ) / μ) ^ 2 * μ * ((2 + (a - μ) / μ) * μ)
      = ((a - μ) / μ * μ) ^ 2 * (2 + (a - μ) / μ) := by ring
    _ = (a - μ) ^ 2 * (2 + (a - μ) / μ) := by rw [div_mul_cancel₀ _ hμ.ne']

/-! ### Bernstein–Chernoff additive-deviation tails and biased-coin corollaries -/

/-- **Bernstein–Chernoff upper tail** ([Bennett1962], [BoucheronLugosiMassart2013]) for
independent `[0, 1]`-valued random variables: `Pr[X - μ ≥ t] ≤ exp(-t² / (2 * (μ + t / 3)))` for
all `t ≥ 0`. -/
theorem pi_sum_ge_add_bernstein (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) {t : ℝ} (ht : 0 ≤ t) :
    ((pi p).toOuterMeasure
      {x | (∑ i, ∑ a, (p i a).toReal * score i a) + t ≤ ∑ i, score i (x i)}).toReal ≤
      Real.exp (-(t ^ 2 / (2 * ((∑ i, ∑ a, (p i a).toReal * score i a) + t / 3)))) := by
  set μ := ∑ i, ∑ a, (p i a).toReal * score i a
  have hμ0 : 0 ≤ μ := mean_nonneg p score hscore
  rcases eq_or_lt_of_le hμ0 with hμ_zero | hμ_pos
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · refine (ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one _ _)).trans ?_
      simp [← hμ_zero]
    · have hzero : (pi p).toOuterMeasure {x | μ + t ≤ ∑ i, score i (x i)} = 0 := by
        rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
        intro x hsupp hx
        have hxi (i : ι) : score i (x i) = 0 := by
          have hi : x i ∈ (p i).support := (mem_support_pi_iff p x).mp hsupp i
          have hterm_zero : ∑ a, (p i a).toReal * score i a = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
              Finset.sum_nonneg fun a _ => by
                by_cases ha : a ∈ (p j).support
                · exact mul_nonneg ENNReal.toReal_nonneg (hscore j a ha).1
                · rw [(PMF.apply_eq_zero_iff _ _).mpr ha, ENNReal.toReal_zero, zero_mul]).mp
              hμ_zero.symm i (Finset.mem_univ i)
          have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => by
            by_cases ha : a ∈ (p i).support
            · exact mul_nonneg ENNReal.toReal_nonneg (hscore i a ha).1
            · rw [(PMF.apply_eq_zero_iff _ _).mpr ha, ENNReal.toReal_zero, zero_mul]).mp
            hterm_zero (x i) (Finset.mem_univ (x i))
          have hp_pos : 0 < (p i (x i)).toReal :=
            ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hi) (PMF.apply_ne_top _ _)
          exact (mul_eq_zero.mp h2).resolve_left hp_pos.ne'
        have hsum0 : ∑ i, score i (x i) = 0 := Finset.sum_eq_zero fun i _ => hxi i
        linarith [Set.mem_ofPred.mp hx]
      rw [hzero, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le
  · set δ := t / μ
    have hδ : 0 ≤ δ := div_nonneg ht hμ_pos.le
    have hμδ : (1 + δ) * μ = μ + t := by
      dsimp only [δ]
      field_simp [hμ_pos.ne']
    have hsharp := pi_sum_ge_one_add_mul_le_exp_log p score hscore (μ := μ) le_rfl hδ
    rw [hμδ] at hsharp
    refine hsharp.trans (Real.exp_le_exp.mpr ?_)
    have hineq := InformationTheory.sq_div_two_mul_le_klFun_one_add hδ
    rw [InformationTheory.klFun_apply] at hineq
    have hmul := mul_le_mul_of_nonneg_left hineq hμ_pos.le
    have heq : μ * (δ ^ 2 / (2 * (1 + δ / 3))) = t ^ 2 / (2 * (μ + t / 3)) := by
      dsimp only [δ]
      have hden1 : (μ + t / 3 : ℝ) ≠ 0 := by linarith
      have hden2 : (1 + t / μ / 3 : ℝ) ≠ 0 := by positivity
      field_simp [hμ_pos.ne', hden1, hden2]
    linarith

/-- **Bernstein–Chernoff lower tail** for independent `[0, 1]`-valued random variables:
`Pr[X ≤ μ - t] ≤ exp(-t² / (2 * (μ + t / 3)))` for all `t ≥ 0`. -/
theorem pi_sum_le_sub_bernstein (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) {t : ℝ} (ht : 0 ≤ t) :
    ((pi p).toOuterMeasure
      {x | ∑ i, score i (x i) ≤ (∑ i, ∑ a, (p i a).toReal * score i a) - t}).toReal ≤
      Real.exp (-(t ^ 2 / (2 * ((∑ i, ∑ a, (p i a).toReal * score i a) + t / 3)))) := by
  set μ := ∑ i, ∑ a, (p i a).toReal * score i a
  have hμ0 : 0 ≤ μ := mean_nonneg p score hscore
  rcases eq_or_lt_of_le hμ0 with hμ_zero | hμ_pos
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · refine (ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one _ _)).trans ?_
      simp [← hμ_zero]
    · have hzero : (pi p).toOuterMeasure {x | ∑ i, score i (x i) ≤ μ - t} = 0 := by
        rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
        intro x hsupp hx
        have hnonneg : 0 ≤ ∑ i, score i (x i) :=
          Finset.sum_nonneg fun i _ => (hscore i (x i) ((mem_support_pi_iff p x).mp hsupp i)).1
        linarith [Set.mem_ofPred.mp hx]
      rw [hzero, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le
  · set δ := t / μ
    have hδ : 0 ≤ δ := div_nonneg ht hμ_pos.le
    have hμδ : (1 - δ) * μ = μ - t := by
      dsimp only [δ]
      field_simp [hμ_pos.ne']
    have hlow := pi_sum_le_one_sub_mul p score hscore (μ := μ) le_rfl hδ
    rw [hμδ] at hlow
    refine hlow.trans (Real.exp_le_exp.mpr ?_)
    rw [neg_le_neg_iff]
    have hsq : δ ^ 2 * μ / 2 = t ^ 2 / (2 * μ) := by
      dsimp only [δ]
      field_simp [hμ_pos.ne']
    rw [hsq]
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)

/-- **Two-sided Bernstein–Chernoff bound** for independent `[0, 1]`-valued random variables:
`Pr[|X - μ| ≥ t] ≤ 2 * exp(-t² / (2 * (μ + t / 3)))` for all `t ≥ 0`. -/
theorem pi_sum_abs_sub_ge_bernstein (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) {t : ℝ} (ht : 0 ≤ t) :
    ((pi p).toOuterMeasure
      {x | t ≤ |∑ i, score i (x i) - ∑ i, ∑ a, (p i a).toReal * score i a|}).toReal ≤
      2 * Real.exp (-(t ^ 2 / (2 * ((∑ i, ∑ a, (p i a).toReal * score i a) + t / 3)))) := by
  linarith [toOuterMeasure_abs_sub_ge_toReal_le (pi p)
    (fun x => ∑ i, score i (x i)) (∑ i, ∑ a, (p i a).toReal * score i a) t,
    pi_sum_ge_add_bernstein p score hscore ht, pi_sum_le_sub_bernstein p score hscore ht]

open Finset in
/-- Two-sided Bernstein bound on a fixed subset of independent draws from the same law.
A common scale `x` with `s.card ≤ 2 * x` lets different subsets use the same threshold
and exponent. The bound includes the empty subset and zero thresholds. -/
theorem measure_pi_sum_abs_sub_ge_of_card_le {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (P : PMF Ω) {x η a : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1)
    (s : Finset ι) (hs : (s.card : ℝ) ≤ 2 * x) (f : Ω → ℝ)
    (hf : ∀ z ∈ P.support, f z ∈ Set.Icc (0 : ℝ) 1)
    {p : ℝ} (hp : ∫ z, f z ∂P.toMeasure = p) (hpa : p ≤ a) :
    (Measure.pi (fun _ : ι => P.toMeasure)).real
      {ω | η * x * a ≤ |(∑ i ∈ s, f (ω i)) - s.card * p|} ≤
        2 * Real.exp (-(η ^ 2 * x * a / 5)) := by
  classical
  let := Fintype.ofFinite Ω
  simp only [PMF.integral_eq_sum, smul_eq_mul] at hp
  have hp₀ := (sum_toReal_mul_nonneg P (f := f) (fun z hz => (hf z hz).1)).trans_eq hp
  have ha := hp₀.trans hpa
  have hx : 0 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) s.card]
  rcases (show 0 ≤ η * x * a by positivity).eq_or_lt with ht | ht
  · rw [show η ^ 2 * x * a = η * (η * x * a) by ring, ← ht]
    exact measureReal_le_one.trans (by simp)
  let score (i : ι) (z : Ω) := if i ∈ s then f z else 0
  have hscore (i : ι) (z : Ω) (hz : z ∈ P.support) : score i z ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases hi : i ∈ s <;> simp [score, hi, hf z hz]
  have h := pi_sum_abs_sub_ge_bernstein (fun _ : ι => P) score hscore ht.le
  have hm (i : ι) : (∑ z, (P z).toReal * score i z) = if i ∈ s then p else 0 := by
    by_cases hi : i ∈ s <;> simp [score, hi, hp]
  simp only [hm, score, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
    nsmul_eq_mul] at h
  rw [← toMeasure_pi, measureReal_def,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.toFinite _).measurableSet]
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
  calc
    _ ≤ η ^ 2 * x * a / 5 * (5 * x * a) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hpa (Nat.cast_nonneg s.card),
        mul_le_mul_of_nonneg_right hs ha, mul_le_mul_of_nonneg_right hη' (mul_nonneg hx ha)]
    _ = _ := by ring

private theorem sum_pi_coin_mean (k : ℕ) (p : I) :
    ∑ _i : Fin k, ∑ b : Bool, (coin p b).toReal * (if b then (1 : ℝ) else 0) = (p : ℝ) * k := by
  have h1 : ∑ b : Bool, (coin p b).toReal * (if b then (1 : ℝ) else 0) = p := by
    rw [Fintype.sum_bool]
    simp [coin_apply_toReal]
  simp_rw [h1]
  simp [mul_comm]

/-- Lower-tail multiplicative Chernoff bound for `k` i.i.d. `coin p` random variables with
mean `μ = p * k`. -/
theorem chernoff_lower_tail (k : ℕ) (p : I) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((pi fun _ : Fin k => coin p).toOuterMeasure
      {x | ∑ i : Fin k, (if x i then (1 : ℝ) else 0) ≤ (1 - δ) * ((p : ℝ) * k)}).toReal ≤
      Real.exp (-(δ ^ 2 * ((p : ℝ) * k) / 2)) :=
  pi_sum_le_one_sub_mul (fun _ : Fin k => coin p) (fun _ b => if b then (1 : ℝ) else 0)
    (fun _ b _ => by cases b <;> simp) (sum_pi_coin_mean k p).symm.le hδ

/-- One-sided upper-tail Bernstein–Chernoff bound for `k` i.i.d. `coin p` random variables. -/
theorem bernoulli_sum_ge_add_bernstein (k : ℕ) (p : I) {t : ℝ} (ht : 0 ≤ t) :
    ((pi fun _ : Fin k => coin p).toOuterMeasure
      {x | (p : ℝ) * k + t ≤ ∑ i : Fin k, if x i then (1 : ℝ) else 0}).toReal ≤
      Real.exp (-(t ^ 2 / (2 * ((p : ℝ) * k + t / 3)))) := by
  have hup := pi_sum_ge_add_bernstein (fun _ : Fin k => coin p)
    (fun _ b => if b then (1 : ℝ) else 0) (fun _ b _ => by cases b <;> simp) ht
  rwa [sum_pi_coin_mean] at hup

/-- Two-sided Bernstein–Chernoff bound for `k` i.i.d. `coin p` random variables with mean
`μ = p * k`: `Pr[|X - μ| ≥ t] ≤ 2 * exp(-t² / (2 * (μ + t / 3)))` for all `t ≥ 0`. -/
theorem bernoulli_sum_abs_sub_ge_bernstein (k : ℕ) (p : I) {t : ℝ} (ht : 0 ≤ t) :
    ((pi fun _ : Fin k => coin p).toOuterMeasure
      {x | t ≤ |∑ i : Fin k, (if x i then (1 : ℝ) else 0) - (p : ℝ) * k|}).toReal ≤
      2 * Real.exp (-(t ^ 2 / (2 * ((p : ℝ) * k + t / 3)))) := by
  have h := pi_sum_abs_sub_ge_bernstein (fun _ : Fin k => coin p)
    (fun _ b => if b then (1 : ℝ) else 0) (fun _ b _ => by cases b <;> simp) ht
  rwa [sum_pi_coin_mean] at h

end Cslib.Probability.PMF
