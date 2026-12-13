/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Positivity

/-!
# Weighted sums of centered bounded independent scores

Independent centered scores with oscillation at most `L` satisfy a two-sided Hoeffding bound.
The coordinate laws need not be uniform or identical. Keeping the oscillation explicit gives
the sharper bound for centered Bernoulli indicators (`L = 1`) as well as signs (`L = 2`).

## Main results

* `Cslib.Probability.PMF.pi_abs_sum_mul_ge_le_of_centered`: a two-sided Hoeffding bound.
-/

public section

open Finset

namespace Cslib.Probability.PMF

variable {ι : Type*} [Fintype ι] {α : ι → Type*}
  [∀ i, Fintype (α i)]

/-- A weighted sum of independent centered scores of oscillation at most `L` has a
sub-Gaussian tail with variance proxy `L² V / 4`, where `V` bounds the sum of squared weights. -/
theorem pi_abs_sum_mul_ge_le_of_centered (p : ∀ i, PMF (α i))
    (score : ∀ i, α i → ℝ) (a : ι → ℝ)
    (hmean : ∀ i, ∑ x, (p i x).toReal * score i x = 0)
    {L : ℝ} (hosc : ∀ i x y, |score i x - score i y| ≤ L)
    {V ε : ℝ} (ha : ∑ i, a i ^ 2 ≤ V) (hε : 0 ≤ ε) :
    ((pi p).toOuterMeasure {x | ε ≤ |∑ i, a i * score i (x i)|}).toReal ≤
      2 * Real.exp (-2 * ε ^ 2 / (L ^ 2 * V)) := by
  classical
  let f : (∀ i, α i) → ℝ := fun x => ∑ i, a i * score i (x i)
  have hf : HasBoundedDifferences f (fun i => L * |a i|) := by
    dsimp only [f]
    refine hasBoundedDifferences_sum (score := fun i x => a i * score i x) fun i x y => ?_
    rw [← mul_sub, abs_mul, mul_comm L]
    exact mul_le_mul_of_nonneg_left (hosc i x y) (abs_nonneg _)
  have hm : ∑ x, (pi p x).toReal * f x = 0 := by
    dsimp only [f]
    rw [sum_pi_mul_sum p (fun i x => a i * score i x)]
    simp only [mul_left_comm _ (a _), ← mul_sum, hmean, mul_zero, sum_const_zero]
  have hsum_eq : ∑ i, (L * |a i|) ^ 2 = L ^ 2 * ∑ i, a i ^ 2 := by
    simp only [mul_pow, sq_abs, ← mul_sum]
  rcases (sum_nonneg fun i _ => sq_nonneg (L * |a i|)).eq_or_lt with hzero | hpos
  · have hc : ∀ i, L * |a i| = 0 := fun i => sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hzero.symm i (mem_univ i))
    have hf0 (x : ∀ i, α i) : f x = 0 := by
      simpa only [← sum_mul, sum_toReal, one_mul] using
        (sum_congr rfl fun y _ => congrArg _ (hf.eq_of_zero hc y x)).symm.trans hm
    rcases hε.eq_or_lt with rfl | hεpos
    · have hle : ((pi p).toOuterMeasure {x | (0 : ℝ) ≤ |f x|}).toReal ≤ 1 := by
        simpa only [ENNReal.toReal_one] using
          ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one (pi p) _)
      simpa only [zero_pow two_ne_zero, mul_zero, zero_div, Real.exp_zero, mul_one] using
        hle.trans (by norm_num : (1 : ℝ) ≤ 2)
    · have hempty : {x | ε ≤ |f x|} = ∅ := Set.eq_empty_of_forall_notMem fun x hx => by
        have hx' : ε ≤ |f x| := hx
        rw [hf0 x, abs_zero] at hx'
        exact not_lt_of_ge hx' hεpos
      change ((pi p).toOuterMeasure {x | ε ≤ |f x|}).toReal ≤ _
      rw [hempty]
      simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
      positivity
  · have hbd := hf.pi_abs_sub_mean_ge p hpos hε
    simp only [hm, sub_zero] at hbd
    refine hbd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    have hle : ∑ i, (L * |a i|) ^ 2 ≤ L ^ 2 * V := by
      rw [hsum_eq]
      exact mul_le_mul_of_nonneg_left ha (sq_nonneg L)
    have hdiv := div_le_div_of_nonneg_left (show 0 ≤ 2 * ε ^ 2 by positivity) hpos hle
    simpa only [neg_mul, neg_div] using neg_le_neg hdiv

end Cslib.Probability.PMF
