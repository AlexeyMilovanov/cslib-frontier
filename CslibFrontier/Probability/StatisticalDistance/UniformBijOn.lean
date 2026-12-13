/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.StatisticalDistance.CloseTo

/-!
# Statistical closeness under pushforwards agreeing on a good-event injection

If `f, g : T → γ` satisfy `g (φ t) = f t` on a good event `Good₁` where `φ` is injective on
`{t | Good₁ t}`, then the pushforwards of `PMF.uniformOfFintype T` along `f` and `g` are within
statistical distance (`CloseTo`) equal to the uniform probability of `¬ Good₁`.

## Main results

* `Cslib.Probability.closeTo_map_uniform_of_bijOn_good`: `CloseTo` bound for mapped uniform
  distributions agreeing via a partial injection on a good subset.
-/

public section

namespace Cslib.Probability

open scoped ENNReal

private theorem map_uniform_sub_le_good {T γ : Type} [Fintype T] [Nonempty T]
    (Good₁ : T → Prop) (φ : T → T) (f g : T → γ)
    (hφ : Set.InjOn φ {t | Good₁ t}) (hfg : ∀ t, Good₁ t → g (φ t) = f t) (y : γ) :
    (PMF.uniformOfFintype T).map f y - (PMF.uniformOfFintype T).map g y ≤
      ∑' t : T, (by
        classical exact if ¬ Good₁ t ∧ y = f t then PMF.uniformOfFintype T t else 0) := by
  classical
  let μ := PMF.uniformOfFintype T
  rw [PMF.map_apply, PMF.map_apply]
  have hsplit : (∑' t : T, if y = f t then μ t else 0) =
      (∑' t : T, if Good₁ t ∧ y = f t then μ t else 0) +
      (∑' t : T, if ¬ Good₁ t ∧ y = f t then μ t else 0) := by
    rw [← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
    refine tsum_congr fun t => ?_
    by_cases hg : Good₁ t <;> by_cases hf : y = f t <;> simp [hg, hf]
  have hinjSum : (∑' t : T, if Good₁ t ∧ y = f t then μ t else 0) ≤
      (∑' u : T, if y = g u then μ u else 0) := by
    let S := Finset.univ.filter fun t : T => Good₁ t ∧ y = f t
    let U := Finset.univ.filter fun u : T => y = g u
    have hSU : S.image φ ⊆ U := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, hfg t ht.1, ht.2]
    have hinjOn : Set.InjOn φ S := hφ.mono fun t ht => (Finset.mem_filter.mp ht).2.1
    have hcardLe : S.card ≤ U.card :=
      (Finset.card_image_of_injOn hinjOn).symm.trans_le (Finset.card_le_card hSU)
    rw [tsum_fintype, tsum_fintype, ← Finset.sum_filter, ← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, μ, PMF.uniformOfFintype_apply]
    change S.card * ((Fintype.card T : ℝ≥0∞)⁻¹) ≤ U.card * ((Fintype.card T : ℝ≥0∞)⁻¹)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcardLe) zero_le
  rw [hsplit]
  exact tsub_le_iff_left.mpr (by gcongr)

/-- Two pushforwards `(PMF.uniformOfFintype T).map f` and `(PMF.uniformOfFintype T).map g` are
within statistical distance `μ.toOuterMeasure {t | ¬ Good₁ t}` whenever `φ : T → T` is injective
on `{t | Good₁ t}` and `g (φ t) = f t` on `Good₁`. -/
theorem closeTo_map_uniform_of_bijOn_good {T γ : Type} [Fintype T] [Nonempty T]
    (Good₁ : T → Prop) (φ : T → T) (f g : T → γ)
    (hφ : Set.InjOn φ {t | Good₁ t}) (hfg : ∀ t, Good₁ t → g (φ t) = f t) :
    CloseTo ((PMF.uniformOfFintype T).map f) ((PMF.uniformOfFintype T).map g)
      ((PMF.uniformOfFintype T).toOuterMeasure {t | ¬ Good₁ t}) := by
  classical
  let μ := PMF.uniformOfFintype T
  refine Probability.closeTo_iff_tsum_tsub_le.mpr ?_
  calc (∑' y : γ, (μ.map f y - μ.map g y))
      ≤ ∑' y : γ, ∑' t : T, (if ¬ Good₁ t ∧ y = f t then μ t else 0) :=
        tsum_le_tsum (map_uniform_sub_le_good Good₁ φ f g hφ hfg)
    _ = ∑' t : T, ∑' y : γ, (if ¬ Good₁ t ∧ y = f t then μ t else 0) := tsum_comm
    _ = ∑' t : T, (if ¬ Good₁ t then μ t else 0) := by
        refine tsum_congr fun t => ?_
        by_cases hg : Good₁ t
        · simp [hg]
        · simp only [hg, not_false_eq_true, true_and]
          rw [tsum_eq_single (f t)] <;> simp
    _ = μ.toOuterMeasure {t | ¬ Good₁ t} := by
        rw [PMF.toOuterMeasure_apply]
        refine tsum_congr fun t => ?_
        by_cases hg : Good₁ t <;> simp [Set.indicator, hg]

end Cslib.Probability
