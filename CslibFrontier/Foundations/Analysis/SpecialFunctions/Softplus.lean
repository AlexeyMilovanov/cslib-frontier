/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Softplus and the logistic transport cost

The *softplus* `softplus s = log (1 + e^s)` has derivative the logistic function `Real.sigmoid`.
Its perspective `transportCost r t = r softplus (t / r)` is the cost of supplying a site with bias
`t` from distance `r` in the weighted spectral prices of [OpenAI2026HamiltonianPermanent, §11].
At `r = 1` its derivative in `r` is `softplusEntropy t = softplus t - t σ(t)`, the binary entropy
in nats of `σ(t)`.

For a single column at a unit site with bias `θ`, the threshold rank at `s` is
`Real.sigmoid (θ - s)` [OpenAI2026HamiltonianPermanent, §8]. Integrating it over
`[0, ∞)` recovers the unit-site budget `A(1, θ) = Real.softplus θ`.

The main estimate is a second-order expansion in the distance:
for `1/2 ≤ r ≤ 2`,
`transportCost r t ≤ softplus t + (r - 1) softplusEntropy t + 4 (r - 1)² ψ(t)`
with the envelope `ψ(t) = (1 + t²) e^{-|t|/2}` (`Real.transportCost_le`). The entropy is between
`1/4` and `1` near zero and at most `2 ψ(t)` everywhere.

## Main definitions

* `Real.softplus`, `Real.transportCost`, `Real.softplusEntropy`, `Real.logisticEnvelope`.

## Main results

* `Real.transportCost_neg_le_exp`, `Real.softplusEntropy_div_le_exp` and
  `Real.transportCost_second_le_exp` give explicit decay estimates for one transport
  slot in the proof of [OpenAI2026HamiltonianPermanent, Theorem 11.2].
* `Real.transportCost_le`: the second-order expansion in the distance.
* `Real.softplusEntropy_le_envelope`, `Real.softplusEntropy_le_one`,
  `Real.quarter_le_softplusEntropy`: bounds on the entropy.
* `Real.intervalIntegral_sigmoid_sub`, `Real.tendsto_intervalIntegral_sigmoid_sub`:
  the finite-interval integral of the threshold rank and its limit.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, §§8 and 11
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Filter Topology

namespace Real

/-- The softplus `log (1 + e^s)`. -/
@[expose] noncomputable def softplus (s : ℝ) : ℝ := log (1 + exp s)

/-- The logistic transport cost `r softplus (t / r)`. -/
@[expose] noncomputable def transportCost (r t : ℝ) : ℝ := r * softplus (t / r)

/-- The derivative of the transport cost in the distance at `r = 1`: `softplus t - t σ(t)`. -/
@[expose] noncomputable def softplusEntropy (t : ℝ) : ℝ := softplus t - t * sigmoid t

/-- The envelope `(1 + t²) e^{-|t|/2}`. -/
@[expose] noncomputable def logisticEnvelope (t : ℝ) : ℝ := (1 + t ^ 2) * exp (-|t| / 2)

/-- The envelope is positive. -/
theorem logisticEnvelope_pos (t : ℝ) : 0 < logisticEnvelope t := by
  unfold logisticEnvelope; positivity

theorem hasDerivAt_softplus (s : ℝ) : HasDerivAt softplus (sigmoid s) s := by
  have h1 : (0 : ℝ) < 1 + exp s := by positivity
  have := ((hasDerivAt_exp s).const_add 1).log h1.ne'
  convert this using 1
  · funext y; rfl
  · rw [sigmoid_def, ← one_div, div_eq_div_iff (by positivity) h1.ne', exp_neg]
    field_simp
    ring

theorem softplus_pos (s : ℝ) : 0 < softplus s := by
  unfold softplus
  exact log_pos (by linarith [exp_pos s])

theorem softplus_transportCost_one (t : ℝ) : transportCost 1 t = softplus t := by
  simp [transportCost]

/-- `softplus s = s + softplus (-s)`. -/
theorem softplus_eq_add_softplus_neg (s : ℝ) : softplus s = s + softplus (-s) := by
  unfold softplus
  rw [show 1 + exp s = exp s * (1 + exp (-s)) by rw [mul_add, ← exp_add]; simp; ring,
    log_mul (exp_pos s).ne' (by positivity), log_exp]

/-- `softplus s ≤ e^s`. -/
theorem softplus_le_exp (s : ℝ) : softplus s ≤ exp s := by
  have := log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + exp s)
  unfold softplus; linarith

/-- The integral of the logistic threshold rank up to a finite cutoff. -/
theorem intervalIntegral_sigmoid_sub (θ T : ℝ) :
    ∫ s in (0 : ℝ)..T, sigmoid (θ - s) = softplus θ - softplus (θ - T) := by
  have hderiv (s : ℝ) :
      HasDerivAt (-(fun s => softplus (θ - s))) (sigmoid (θ - s)) s := by
    simpa only [Function.comp_def, mul_neg_one, neg_neg] using
      ((hasDerivAt_softplus (θ - s)).comp s ((hasDerivAt_id s).const_sub θ)).neg
  have hcont : Continuous (fun s => sigmoid (θ - s)) :=
    continuous_sigmoid.comp (continuous_const.sub continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
    (hcont.intervalIntegrable 0 T)]
  simp only [Pi.neg_apply, sub_zero, neg_sub_neg]

/-- Integrating the single-column threshold rank over `[0, ∞)` gives the unit-site budget. -/
theorem tendsto_intervalIntegral_sigmoid_sub (θ : ℝ) :
    Tendsto (fun T => ∫ s in (0 : ℝ)..T, sigmoid (θ - s)) atTop (𝓝 (softplus θ)) := by
  simp only [intervalIntegral_sigmoid_sub]
  have hexp : Tendsto (fun T : ℝ => exp (θ - T)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp ((tendsto_atBot_add_const_left _ θ tendsto_neg_atTop_atBot).congr
      fun T => (sub_eq_add_neg θ T).symm)
  have h := squeeze_zero (fun T => (softplus_pos (θ - T)).le)
    (fun T => softplus_le_exp (θ - T)) hexp
  simpa only [sub_zero] using tendsto_const_nhds.sub h

/-- The logistic function is bounded by the exponential. -/
theorem sigmoid_le_exp (s : ℝ) : sigmoid s ≤ exp s := by
  calc
    sigmoid s = sigmoid (-s) * exp s := by
      simpa only [neg_neg] using (sigmoid_mul_rexp_neg (-s)).symm
    _ ≤ exp s := mul_le_of_le_one_left (exp_pos s).le (sigmoid_le_one _)

/-- The complement of the logistic function is bounded by the exponential at the negated input. -/
theorem one_sub_sigmoid_le_exp_neg (s : ℝ) : 1 - sigmoid s ≤ exp (-s) := by
  rw [← sigmoid_neg]
  exact sigmoid_le_exp (-s)

/-- `σ(s) (1 - σ(s)) ≤ e^{-|s|}`. -/
theorem sigmoid_mul_one_sub_le (s : ℝ) : sigmoid s * (1 - sigmoid s) ≤ exp (-|s|) := by
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr (sigmoid_le_one _)) (sigmoid_le_one _)).trans
      (one_sub_sigmoid_le_exp_neg _)
  · rw [abs_of_nonpos hs, neg_neg]
    exact (mul_le_of_le_one_right (sigmoid_nonneg _) (sub_le_self _ (sigmoid_nonneg _))).trans
      (sigmoid_le_exp _)

/-! ### The entropy -/

/-- For `t ≥ 0`, `softplusEntropy t = softplus (-t) + t σ(-t)`. -/
private theorem softplusEntropy_eq_of_nonneg (t : ℝ) :
    softplusEntropy t = softplus (-t) + t * sigmoid (-t) := by
  rw [softplusEntropy, softplus_eq_add_softplus_neg, sigmoid_neg]; ring

/-- The entropy is even. -/
theorem softplusEntropy_neg (t : ℝ) : softplusEntropy (-t) = softplusEntropy t := by
  rw [softplusEntropy_eq_of_nonneg t, softplusEntropy]; ring

/-- For `t ≥ 0`, the entropy is at most `(1 + t) e^{-t}`. -/
private theorem softplusEntropy_le_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    softplusEntropy t ≤ (1 + t) * exp (-t) := by
  rw [softplusEntropy_eq_of_nonneg]
  have h1 := softplus_le_exp (-t)
  have h2 := mul_le_mul_of_nonneg_left (sigmoid_le_exp (-t)) ht
  linarith

theorem softplusEntropy_nonneg (t : ℝ) : 0 ≤ softplusEntropy t := by
  have key (u : ℝ) (hu : 0 ≤ u) : 0 ≤ softplusEntropy u := by
    rw [softplusEntropy_eq_of_nonneg]
    have := softplus_pos (-u)
    have := mul_nonneg hu (sigmoid_nonneg (-u))
    linarith
  rcases le_total 0 t with ht | ht
  · exact key t ht
  · rw [← neg_neg t, softplusEntropy_neg]; exact key (-t) (by linarith)

/-- `(1 + x) e^{-x} ≤ 1` for every `x`. -/
private theorem one_add_mul_exp_neg_le (x : ℝ) : (1 + x) * exp (-x) ≤ 1 := by
  have := add_one_le_exp x
  have he : 0 < exp (-x) := exp_pos _
  calc (1 + x) * exp (-x) ≤ exp x * exp (-x) := by nlinarith
    _ = 1 := by rw [← exp_add]; simp

/-- The entropy is at most one. -/
theorem softplusEntropy_le_one (t : ℝ) : softplusEntropy t ≤ 1 := by
  rcases le_total 0 t with ht | ht
  · exact (softplusEntropy_le_of_nonneg ht).trans (one_add_mul_exp_neg_le t)
  · rw [← neg_neg t, softplusEntropy_neg]
    exact (softplusEntropy_le_of_nonneg (by linarith)).trans (one_add_mul_exp_neg_le _)

/-- The entropy is at most twice the envelope. -/
theorem softplusEntropy_le_envelope (t : ℝ) : softplusEntropy t ≤ 2 * logisticEnvelope t := by
  have key (u : ℝ) (hu : 0 ≤ u) : softplusEntropy u ≤ 2 * logisticEnvelope u := by
    refine (softplusEntropy_le_of_nonneg hu).trans ?_
    rw [logisticEnvelope, abs_of_nonneg hu]
    have h1 : exp (-u) ≤ exp (-u / 2) := exp_le_exp.mpr (by linarith)
    have h2 : 1 + u ≤ 2 * (1 + u ^ 2) := by nlinarith [sq_nonneg (u - 1)]
    have h3 : 0 ≤ exp (-u) := (exp_pos _).le
    calc (1 + u) * exp (-u) ≤ (2 * (1 + u ^ 2)) * exp (-u / 2) :=
          mul_le_mul h2 h1 h3 (by positivity)
      _ = 2 * ((1 + u ^ 2) * exp (-u / 2)) := by ring
  rcases le_total 0 t with ht | ht
  · exact key t ht
  · rw [← neg_neg t, softplusEntropy_neg]
    have := key (-t) (by linarith)
    simpa [logisticEnvelope, abs_neg] using this

/-- The entropy is at least `1/4` on `[-1, 1]`. -/
theorem quarter_le_softplusEntropy {t : ℝ} (ht : |t| ≤ 1) : 1 / 4 ≤ softplusEntropy t := by
  have key (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) : 1 / 4 ≤ softplusEntropy u := by
    rw [softplusEntropy_eq_of_nonneg]
    have hs : 0 ≤ u * sigmoid (-u) := mul_nonneg hu (sigmoid_nonneg _)
    -- `softplus (-u) ≥ log (1 + e^{-1}) ≥ e^{-1} / (1 + e^{-1}) = 1 / (e + 1) ≥ 1 / 4`.
    have he : exp (-1) ≤ exp (-u) := exp_le_exp.mpr (by linarith)
    have hx : 0 < exp (-1) := exp_pos _
    have hlog : exp (-1) / (1 + exp (-1)) ≤ softplus (-u) := by
      unfold softplus
      have := one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < 1 + exp (-u))
      have h2 : exp (-1) / (1 + exp (-1)) ≤ 1 - (1 + exp (-u))⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 + exp (-u))⁻¹ ≤ (1 + exp (-1))⁻¹ := by gcongr
        have h3 : (1 - (1 + exp (-1))⁻¹) * (1 + exp (-1)) = exp (-1) := by field_simp; ring
        nlinarith [inv_pos.mpr (by positivity : (0 : ℝ) < 1 + exp (-1))]
      linarith
    have he1 : exp (-1) * 3 ≥ 1 := by
      have h1 : exp (-1) * exp 1 = 1 := by rw [← exp_add]; simp
      have h2 := exp_one_lt_d9
      nlinarith [exp_pos (-1)]
    have : 1 / 4 ≤ exp (-1) / (1 + exp (-1)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  rcases le_total 0 t with h0 | h0
  · exact key t h0 (by rwa [abs_of_nonneg h0] at ht)
  · rw [← neg_neg t, softplusEntropy_neg]
    exact key (-t) (by linarith) (by rw [abs_of_nonpos h0] at ht; linarith)

/-! ### The second-order expansion -/

/-- The derivative of the transport cost in the distance: `softplus (t / r) - (t / r) σ(t / r)`. -/
theorem hasDerivAt_transportCost (t : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r => transportCost r t) (softplusEntropy (t / r)) r := by
  have hdiv : HasDerivAt (fun r => t / r) (-t / r ^ 2) r := by
    have := (hasDerivAt_inv hr).const_mul t
    simpa [div_eq_mul_inv, neg_div, mul_neg] using this
  have h : HasDerivAt (fun r => transportCost r t) _ r :=
    (hasDerivAt_id r).mul ((hasDerivAt_softplus (t / r)).comp r hdiv)
  convert h using 1
  simp only [id, softplusEntropy]
  field_simp
  ring

/-- The second derivative of the transport cost in the distance. -/
theorem hasDerivAt_softplusEntropy_div (t : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r => softplusEntropy (t / r))
      (t ^ 2 / r ^ 3 * (sigmoid (t / r) * (1 - sigmoid (t / r)))) r := by
  have hdiv : HasDerivAt (fun r => t / r) (-t / r ^ 2) r := by
    have := (hasDerivAt_inv hr).const_mul t
    simpa [div_eq_mul_inv, neg_div, mul_neg] using this
  have hσ : HasDerivAt sigmoid (sigmoid (t / r) * (1 - sigmoid (t / r))) (t / r) :=
    hasDerivAt_sigmoid _
  have h1 := (hasDerivAt_softplus (t / r)).comp r hdiv
  have h2 := hdiv.mul (hσ.comp r hdiv)
  have h : HasDerivAt (fun r => softplusEntropy (t / r)) _ r := h1.sub h2
  convert h using 1
  simp only [Function.comp_apply]
  field_simp
  ring

/-- The second derivative is at most `8 ψ(t)` for distances in `[1/2, 2]`. -/
private theorem second_deriv_le {t r : ℝ} (hr : 1 / 2 ≤ r) (hr2 : r ≤ 2) :
    t ^ 2 / r ^ 3 * (sigmoid (t / r) * (1 - sigmoid (t / r))) ≤ 8 * logisticEnvelope t := by
  have hr0 : 0 < r := by linarith
  have hs := sigmoid_mul_one_sub_le (t / r)
  have habs : |t| / 2 ≤ |t / r| := by
    rw [abs_div, abs_of_pos hr0]
    exact div_le_div_of_nonneg_left (abs_nonneg t) hr0 hr2
  have he : exp (-|t / r|) ≤ exp (-|t| / 2) := exp_le_exp.mpr (by linarith)
  have hr3 : 1 / r ^ 3 ≤ 8 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hr 3]
  have hσ0 : 0 ≤ sigmoid (t / r) * (1 - sigmoid (t / r)) :=
    mul_nonneg (sigmoid_nonneg _) (by linarith [sigmoid_le_one (t / r)])
  calc t ^ 2 / r ^ 3 * (sigmoid (t / r) * (1 - sigmoid (t / r)))
      = t ^ 2 * (1 / r ^ 3) * (sigmoid (t / r) * (1 - sigmoid (t / r))) := by ring
    _ ≤ t ^ 2 * 8 * exp (-|t| / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hr3 (sq_nonneg t)) (hs.trans he) hσ0
          (by positivity)
    _ ≤ 8 * logisticEnvelope t := by
        rw [logisticEnvelope]
        have := exp_pos (-|t| / 2)
        nlinarith

/-! ### Uniform decay for a single transport slot

In the proof of [OpenAI2026HamiltonianPermanent, Theorem 11.2], a slot with bias of
magnitude `z` contributes `transportCost r (-z)`. The two derivative estimates below
also hold for positive bias by symmetry. -/

/-- Bound the cost on the negative half-line uniformly over positive distances at most two. -/
theorem transportCost_neg_le_exp {z r : ℝ} (hz : 0 ≤ z) (hr : 0 < r) (hr2 : r ≤ 2) :
    transportCost r (-z) ≤ 2 * exp (-z / 4) := by
  have h : z / 4 ≤ z / r := div_le_div_of_nonneg_left hz hr (by linarith)
  unfold transportCost
  refine mul_le_mul hr2 ((softplus_le_exp _).trans (exp_le_exp.mpr ?_))
    (softplus_pos _).le (by norm_num)
  simpa only [neg_div] using neg_le_neg h

/-- Uniform decay of the first derivative in the distance. -/
theorem softplusEntropy_div_le_exp {t r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) :
    softplusEntropy (t / r) ≤ 2 * exp (-|t| / 4) := by
  have ht : softplusEntropy (t / r) = softplusEntropy |t / r| := by
    rcases le_total 0 (t / r) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, softplusEntropy_neg]
  rw [ht, abs_div, abs_of_pos hr]
  have hu : |t| / 2 ≤ |t| / r := div_le_div_of_nonneg_left (abs_nonneg t) hr hr2
  set u := |t| / r
  calc
    _ ≤ (1 + u) * exp (-u) := softplusEntropy_le_of_nonneg (by positivity)
    _ ≤ (2 * exp (u / 2)) * exp (-u) := by
      gcongr
      linarith [add_one_le_exp (u / 2)]
    _ ≤ 2 * exp (-|t| / 4) := by
      rw [mul_assoc, ← exp_add]
      gcongr
      linarith

/-- The quadratic factor in the logistic envelope costs a factor of 32 at half the decay rate. -/
theorem logisticEnvelope_le_exp (t : ℝ) : logisticEnvelope t ≤ 32 * exp (-|t| / 4) := by
  set u := |t|
  have hu : 0 ≤ u := abs_nonneg t
  have hq := quadratic_le_exp_of_nonneg (by positivity : 0 ≤ u / 4)
  have h1 : 1 + u ^ 2 ≤ 32 * exp (u / 4) := by nlinarith
  rw [logisticEnvelope, ← sq_abs t]
  real_log [h1]

/-- Uniform decay of the second derivative in the distance. -/
theorem transportCost_second_le_exp {t r : ℝ} (hr : 1 / 2 ≤ r) (hr2 : r ≤ 2) :
    t ^ 2 / r ^ 3 * (sigmoid (t / r) * (1 - sigmoid (t / r))) ≤ 256 * exp (-|t| / 4) := by
  refine (second_deriv_le hr hr2).trans ?_
  calc
    _ ≤ 8 * (32 * exp (-|t| / 4)) := by gcongr; exact logisticEnvelope_le_exp t
    _ = _ := by ring

/-- The transport cost is smooth in the distance away from zero. -/
private theorem contDiffAt_transportCost (t : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ 2 (fun r => transportCost r t) r := by
  unfold transportCost softplus
  refine contDiffAt_id.mul (ContDiffAt.log ?_ (by positivity))
  exact contDiffAt_const.add (Real.contDiff_exp.contDiffAt.comp _
    (contDiffAt_const.div contDiffAt_id hr))

/-- **Second-order expansion of the transport cost.** For distances `1/2 ≤ r ≤ 2`,
`transportCost r t ≤ softplus t + (r - 1) softplusEntropy t + 4 (r - 1)² ψ(t)`. The proof is
Taylor's theorem with the Lagrange remainder on the interval between `1` and `r`. -/
theorem transportCost_le (t : ℝ) {r : ℝ} (hr : 1 / 2 ≤ r) (hr2 : r ≤ 2) :
    transportCost r t ≤
      softplus t + (r - 1) * softplusEntropy t + 4 * (r - 1) ^ 2 * logisticEnvelope t := by
  rcases eq_or_ne r 1 with rfl | hr1
  · simp [softplus_transportCost_one]
  set f := fun x => transportCost x t
  have hsub : Set.uIcc 1 r ⊆ Set.Icc (1 / 2) 2 :=
    Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ ⟨hr, hr2⟩
  have hne (x : ℝ) (hx : x ∈ Set.uIcc 1 r) : x ≠ 0 := by
    have := (hsub hx).1; positivity
  obtain ⟨c, hc, hT⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (n := 1)
    (Ne.symm hr1) fun x hx => (contDiffAt_transportCost t (hne x hx)).contDiffWithinAt
  -- The Taylor polynomial of order one.
  have hd1 : derivWithin f (Set.uIcc 1 r) 1 = softplusEntropy t := by
    have := (hasDerivAt_transportCost t one_ne_zero).hasDerivWithinAt (s := Set.uIcc 1 r)
    rw [this.derivWithin (uniqueDiffOn_uIcc (Ne.symm hr1) 1 Set.left_mem_uIcc), div_one]
  have hpoly : taylorWithinEval f 1 (Set.uIcc 1 r) 1 r =
      softplus t + (r - 1) * softplusEntropy t := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one, hd1]
    simp [f, softplus_transportCost_one]
  -- The second derivative at the intermediate point.
  have hc' := hsub (Set.uIoo_subset_uIcc_self hc)
  have hc0 : c ≠ 0 := by have := hc'.1; positivity
  have h2 : iteratedDeriv 2 f c =
      t ^ 2 / c ^ 3 * (sigmoid (t / c) * (1 - sigmoid (t / c))) := by
    have hev : deriv f =ᶠ[nhds c] fun y => softplusEntropy (t / y) := by
      filter_upwards [isOpen_ne.mem_nhds hc0] with y hy
      exact (hasDerivAt_transportCost t hy).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
      (hasDerivAt_softplusEntropy_div t hc0).deriv]
  have hb := second_deriv_le (t := t) (r := c) hc'.1 hc'.2
  rw [hpoly, h2] at hT
  norm_num [Nat.factorial] at hT
  change transportCost r t - _ = _ at hT
  nlinarith [sq_nonneg (r - 1)]

end Real
