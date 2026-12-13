/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Cslib/Probability/StatisticalDistance.lean`)

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.StatisticalDistance

/-!
# Events and relabeling under statistical distance

Statistical distance bounds the change in the probability of every event
(`abs_toOuterMeasure_toReal_sub_le_dist`), in particular the probability that a randomized
distinguisher outputs any given value (`abs_bind_apply_toReal_sub_le_dist`), and relabeling both
distributions by the same injective map preserves it (`dist_map_of_injective`).

## Main results

* `Cslib.Probability.PMF.abs_sum_mul_sub_le_of_nonneg`: expectation bounds for nonnegative
  bounded scores.
* `Cslib.Probability.PMF.abs_toOuterMeasure_toReal_sub_le_dist`: event probabilities move by at
  most the statistical distance.
* `Cslib.Probability.PMF.abs_bind_apply_toReal_sub_le_dist`: the advantage of a randomized
  distinguisher is at most the statistical distance.
* `Cslib.Probability.PMF.dist_map_of_injective`: injective relabeling preserves statistical
  distance.
* `Cslib.Probability.PMF.abs_sum_sub_le_dist_finset`: statistical distance bounds the difference
  in total probability mass on any finite set.
-/

public section

namespace Cslib.Probability.PMF

variable {α β : Type*}

/-- A score taking values in `[0, bound]` changes in expectation by at most `bound` times the
statistical distance (removing the factor of `2` from symmetric bounds). -/
theorem abs_sum_mul_sub_le_of_nonneg [Fintype α] (p q : PMF α) (score : α → ℝ)
    {bound : ℝ} (hzero : ∀ a, 0 ≤ score a) (hbound : ∀ a, score a ≤ bound) :
    |(∑ a, (p a).toReal * score a) - ∑ a, (q a).toReal * score a| ≤ bound * dist p q := by
  have hhalf (a : α) : |score a - bound / 2| ≤ bound / 2 := abs_le.mpr ⟨by
    rw [← zero_sub (bound / 2)]
    exact sub_le_sub_right (hzero a) _, by
    calc
      _ ≤ bound - bound / 2 := sub_le_sub_right (hbound a) _
      _ = _ := by ring⟩
  have h := abs_sum_mul_sub_le p q _ hhalf
  simpa only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal, one_mul,
    sub_sub_sub_cancel_right, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h

/-- Statistical distance bounds the change in the probability of every event. -/
theorem abs_toOuterMeasure_toReal_sub_le_dist [Fintype α] (p q : PMF α) (event : Set α) :
    |(p.toOuterMeasure event).toReal - (q.toOuterMeasure event).toReal| ≤ dist p q := by
  classical
  let score : α → ℝ := fun a => if a ∈ event then 1 else 0
  have hzero (a : α) : 0 ≤ score a := by
    dsimp [score]
    split <;> norm_num
  have hone (a : α) : score a ≤ 1 := by
    dsimp [score]
    split <;> norm_num
  simpa only [score, mul_ite, mul_one, mul_zero, toOuterMeasure_apply_toReal, one_mul] using
    abs_sum_mul_sub_le_of_nonneg p q score hzero hone

/-- A randomized distinguisher `T` outputs any given value `b` with probabilities, under `p` and
under `q`, that differ by at most the statistical distance of `p` and `q`. -/
theorem abs_bind_apply_toReal_sub_le_dist [Fintype α] [Finite β] (p q : PMF α) (T : α → PMF β)
    (b : β) : |(p.bind T b).toReal - (q.bind T b).toReal| ≤ dist p q := by
  cases nonempty_fintype β
  have h := abs_toOuterMeasure_toReal_sub_le_dist (p.bind T) (q.bind T) {b}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at h
  exact h.trans (dist_bind_le _ _ T)

/-- Relabeling both distributions by the same injective map preserves statistical distance. -/
theorem dist_map_of_injective [Fintype α] [Fintype β] (p q : PMF α) {f : α → β}
    (hf : Function.Injective f) : dist (p.map f) (q.map f) = dist p q := by
  classical
  have hmass (r : PMF α) (a : α) : (r.map f) (f a) = r a := by
    simp only [PMF.map_apply, hf.eq_iff, tsum_ite_eq']
  have hzero (r : PMF α) (b : β) (hb : b ∉ Set.range f) : (r.map f) b = 0 := by
    rw [PMF.apply_eq_zero_iff, PMF.support_map]
    exact fun ⟨a, _, ha⟩ => hb ⟨a, ha⟩
  rw [dist_eq, dist_eq]
  congr 1
  refine (Fintype.sum_of_injective f hf _ _ (fun b hb => ?_) fun a => ?_).symm
  · rw [hzero p b hb, hzero q b hb, sub_self, abs_zero]
  · rw [hmass, hmass]

/-- Statistical distance bounds the absolute difference in total probability mass on any finite
set. -/
theorem abs_sum_sub_le_dist_finset [Fintype α] (p q : PMF α) (T : Finset α) :
    |∑ a ∈ T, ((p a).toReal - (q a).toReal)| ≤ dist p q := by
  classical
  have h := abs_toOuterMeasure_toReal_sub_le_dist p q (T : Set α)
  have hsum (r : PMF α) :
      (r.toOuterMeasure (T : Set α)).toReal = ∑ a ∈ T, (r a).toReal := by
    rw [toOuterMeasure_apply_toReal]
    simp only [Finset.mem_coe, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum p, hsum q, ← Finset.sum_sub_distrib] at h
  exact h

end Cslib.Probability.PMF
