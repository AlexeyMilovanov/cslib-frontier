/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus

/-!
# Statistical closeness under conditioning (`PMF.filter`)

Any distribution `μ : PMF α` is within statistical distance `ε` (`CloseTo`) of its conditioned
distribution `μ.filter s hs` whenever the complement `sᶜ` has probability at most `ε`.

## Main results

* `Cslib.Probability.closeTo_self_filter_of_le`: closeness of `μ` to `μ.filter s hs`.
* `Cslib.Probability.PMF.closeTo_uniformOfFintype_zmod_map_val_le`: viewing a uniform residue in
  `ZMod m` in `ℕ` is within `(M - m) / M` of doing so on `ZMod M` whenever `0 < m ≤ M`.
-/

public section

open scoped ENNReal

namespace Cslib.Probability

/-- Any distribution `μ` is within statistical distance `ε` (`CloseTo`) of `μ` conditioned on `s`,
whenever `μ.toOuterMeasure sᶜ ≤ ε`. -/
theorem closeTo_self_filter_of_le {α : Type*} (μ : PMF α) (s : Set α)
    (hs : ∃ a ∈ s, a ∈ μ.support) {ε : ℝ≥0∞} (hle : μ.toOuterMeasure sᶜ ≤ ε) :
    CloseTo μ (μ.filter s hs) ε := by
  refine (CloseTo.of_one_sub_mul_le (ε := μ.toOuterMeasure sᶜ) fun a => ?_).mono hle
  have h1sub : 1 - μ.toOuterMeasure sᶜ = μ.toOuterMeasure s := by
    simpa only [compl_compl] using (PMF.toOuterMeasure_compl μ sᶜ).symm
  have hs0 : μ.toOuterMeasure s ≠ 0 := by
    obtain ⟨a, ha, has⟩ := hs
    rw [ne_eq, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff]
    exact ⟨a, has, ha⟩
  rw [h1sub, PMF.filter_apply, ← PMF.toOuterMeasure_apply]
  by_cases ha : a ∈ s
  · rw [Set.indicator_of_mem ha, ← mul_assoc, mul_comm (μ.toOuterMeasure s) (μ a), mul_assoc,
      ENNReal.mul_inv_cancel hs0 (PMF.toOuterMeasure_ne_top μ _), mul_one]
  · simp [ha]

private theorem uniformOfFintype_zmod_map_val_apply {K : ℕ} [NeZero K] (a : ℕ) :
    ((PMF.uniformOfFintype (ZMod K)).map ZMod.val) a = if a < K then (K : ℝ≥0∞)⁻¹ else 0 := by
  rw [PMF.map_apply, tsum_fintype]
  by_cases ha : a < K
  · rw [Finset.sum_eq_single (a : ZMod K)
        (fun b _ hb => by
          have hne : a ≠ b.val := fun h => hb (by rw [h, ZMod.natCast_zmod_val])
          simp [hne])
        (fun hb => absurd (Finset.mem_univ _) hb)]
    simp [PMF.uniformOfFintype_apply, ha, ZMod.val_natCast, Nat.mod_eq_of_lt ha]
  · rw [ite_eq_right (fun h => absurd h ha), Finset.sum_eq_zero]
    intro b _
    have hne : a ≠ b.val := by have := ZMod.val_lt b; omega
    simp [hne]

/-- Viewing a uniform residue in `ZMod m` in `ℕ` via `ZMod.val` is within statistical distance
`(M - m) / M` of doing so on `ZMod M` whenever `0 < m ≤ M`. -/
theorem PMF.closeTo_uniformOfFintype_zmod_map_val_le {m M : ℕ} [NeZero m] [NeZero M]
    (hmM : m ≤ M) :
    CloseTo ((PMF.uniformOfFintype (ZMod m)).map ZMod.val)
      ((PMF.uniformOfFintype (ZMod M)).map ZMod.val) (((M - m : ℕ) : ℝ≥0∞) / M) := by
  refine (CloseTo.of_one_sub_mul_le fun a => ?_).symm
  have hM0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have h1 : (1 : ℝ≥0∞) - ((M - m : ℕ) : ℝ≥0∞) / M = (m : ℝ≥0∞) / M := by
    refine ENNReal.sub_eq_of_eq_add (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hM0) ?_
    rw [← ENNReal.add_div, ← Nat.cast_add, Nat.add_sub_of_le hmM,
      ENNReal.div_self hM0 (ENNReal.natCast_ne_top _)]
  rw [h1, uniformOfFintype_zmod_map_val_apply, uniformOfFintype_zmod_map_val_apply]
  by_cases ha : a < m
  · simp only [ha, lt_of_lt_of_le ha hmM, ↓reduceIte]
    rw [div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel hm0 (ENNReal.natCast_ne_top _),
      one_mul]
  · simp only [ha, ↓reduceIte, mul_zero, zero_le]

end Cslib.Probability
