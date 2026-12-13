/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Probability.LogisticCentering
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# The logistic measure and quadratic truncation error

The standard logistic probability law has sigmoid distribution function. Its excess
beyond a symmetric cutoff has second moment at most four times the exponential upper
tail. This gives the truncation estimate used in [OpenAI2026HamiltonianPermanent, Section 10.3].

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Sections 10.2–10.3][OpenAI2026HamiltonianPermanent]
-/

public section

open MeasureTheory Set Real Filter

namespace Cslib.Logistic

/-- The cumulative distribution function of a standard logistic variable. -/
@[expose] noncomputable def stieltjes : StieltjesFunction ℝ :=
  ⟨sigmoid, sigmoid_monotone, fun _ => continuous_sigmoid.continuousWithinAt⟩

/-- The standard logistic probability measure. -/
@[expose] noncomputable def measure : Measure ℝ := stieltjes.measure

instance : IsProbabilityMeasure measure :=
  stieltjes.isProbabilityMeasure tendsto_sigmoid_atBot tendsto_sigmoid_atTop

theorem measure_Ioi (t : ℝ) : measure (Ioi t) = ENNReal.ofReal (sigmoid (-t)) := by
  rw [measure, stieltjes.measure_Ioi tendsto_sigmoid_atTop]
  congr 1
  change 1 - sigmoid t = _
  exact (sigmoid_neg t).symm

/-- The mean squared excess beyond a symmetric cutoff, in the nonnegative integral.
In particular the bound at zero supplies the second moment. -/
theorem lintegral_sq_excess_le (a : ℝ) :
    ∫⁻ x, ENNReal.ofReal ((max 0 (|x| - a)) ^ 2) ∂measure ≤ ENNReal.ofReal (4 * exp (-a)) := by
  let f := fun x : ℝ => max 0 (|x| - a)
  have hc := lintegral_comp_eq_lintegral_meas_lt_mul (f := f) (g := fun t : ℝ => 2 * t) measure
    (.of_forall fun _ => le_max_left _ _) (by dsimp [f]; fun_prop)
    (fun _ _ => (continuous_const.mul continuous_id).intervalIntegrable _ _)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by exact mul_nonneg (by norm_num) ht.le)
  have hprim (x : ℝ) : (∫ t in (0 : ℝ)..f x, 2 * t) = (f x) ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  simp only [hprim] at hc
  change (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂measure) ≤ _
  rw [hc]
  have hint : IntegrableOn (fun t : ℝ => t * exp (-t)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_rpow (s := 1) (p := 1) (by norm_num) (by norm_num)
  have hval : (∫ t : ℝ in Ioi 0, t * exp (-t)) = 1 := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
      integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1) (by norm_num) (by norm_num)
  calc
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((4 * exp (-a)) * (t * exp (-t))) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have hset : {x | t < f x} ⊆ {x : ℝ | a + t < |x|} := by
        intro x hx
        change t < max 0 (|x| - a) at hx
        rcases lt_max_iff.mp hx with h | h
        · exact (not_lt_of_ge ht.le h).elim
        · dsimp; linarith
      calc
        _ ≤ ENNReal.ofReal (2 * exp (-(a + t))) * ENNReal.ofReal (2 * t) := by
          gcongr
          exact (measure_mono hset).trans (measure_lt_abs_le_logistic measure_Ioi _)
        _ ≤ _ := ?_
      rw [← ENNReal.ofReal_mul (by positivity), neg_add, exp_add]
      apply ENNReal.ofReal_le_ofReal
      exact le_of_eq (by ring)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _) ?_,
        integral_const_mul, hval, mul_one]
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      exact mul_nonneg (by positivity) (mul_nonneg ht.le (exp_pos _).le)

/-- A standard logistic variable has a finite second moment. -/
theorem memLp_id : MemLp (fun x : ℝ => x) 2 measure := by
  rw [memLp_two_iff_integrable_sq (by fun_prop),
    ← lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (.of_forall fun _ => sq_nonneg _)]
  exact ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 4))
    (by simpa using lintegral_sq_excess_le 0)

/-- The law of a standard logistic variable multiplied by `r`, including the point mass at
zero when `r = 0`. -/
@[expose] noncomputable def scaledMeasure (r : ℝ) : Measure ℝ := measure.map (fun x => r * x)

instance (r : ℝ) : IsProbabilityMeasure (scaledMeasure r) := by
  unfold scaledMeasure
  infer_instance

theorem scaledMeasure_real_Ioi {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (scaledMeasure r).real (Ioi t) = sigmoid (-(t / r)) := by
  have hset : (fun x : ℝ => r * x) ⁻¹' Ioi t = Ioi (t / r) :=
    Set.ext fun x => (div_lt_iff₀' hr (b := t) (a := x)).symm
  rw [Measure.real, scaledMeasure, Measure.map_apply (by fun_prop) measurableSet_Ioi,
    hset, measure_Ioi, ENNReal.toReal_ofReal (sigmoid_nonneg _)]

theorem memLp_scaled_id (r : ℝ) : MemLp (fun x : ℝ => x) 2 (scaledMeasure r) := by
  rw [scaledMeasure, memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  exact memLp_id.const_mul r

/-- The standard logistic law is invariant under reflection about the origin. -/
theorem map_neg_measure : measure.map (fun x => -x) = measure := by
  apply Measure.ext_of_Iic
  intro x
  have hpre : (fun x : ℝ => -x) ⁻¹' Iic x = Ici (-x) := by
    ext t
    change -t ≤ x ↔ -x ≤ t
    constructor <;> intro h <;> linarith
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic, hpre, measure,
    stieltjes.measure_Ici tendsto_sigmoid_atTop, stieltjes.measure_Iic tendsto_sigmoid_atBot]
  have hlim : Function.leftLim stieltjes (-x) = sigmoid (-x) :=
    continuous_sigmoid.continuousWithinAt.leftLim_eq
  change ENNReal.ofReal (1 - Function.leftLim stieltjes (-x)) = ENNReal.ofReal (sigmoid x - 0)
  rw [hlim, sigmoid_neg, sub_sub_cancel, sub_zero]

/-- The scaled logistic law is centered at every scale, including zero. -/
theorem integral_scaled_id (r : ℝ) : (∫ x, x ∂scaledMeasure r) = 0 := by
  have hs : (∫ x, x ∂measure) = -(∫ x, x ∂measure) := by
    calc
      _ = ∫ x, x ∂measure.map (fun x => -x) := by rw [map_neg_measure]
      _ = _ := by rw [integral_map (by fun_prop) (by fun_prop)]; exact integral_neg _
  rw [scaledMeasure, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    show (∫ x, x ∂measure) = 0 by linarith, mul_zero]

/-- The second moment of a standard logistic variable is strictly positive. -/
theorem integral_sq_pos : 0 < ∫ x, x ^ 2 ∂measure := by
  apply (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) memLp_id.integrable_sq).2
  have h : Ioi 0 ⊆ Function.support (fun x : ℝ => x ^ 2) := fun x hx => pow_ne_zero _ (ne_of_gt hx)
  apply lt_of_lt_of_le _ (measure_mono h)
  rw [measure_Ioi, ENNReal.ofReal_pos]
  exact sigmoid_pos _

end Cslib.Logistic
