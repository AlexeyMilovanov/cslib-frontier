/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate (addition to `Cslib/Probability/PMF.lean`)

public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.ENNRealToNNReal

/-!
# Hitting a point with a draw

Testing a draw from `p` with an arbitrary decidable predicate `P` accepts with probability
`p.toOuterMeasure {x | P x}` (`bind_pure_decide_apply_true`). Testing a draw from `μ` for
equality with a fixed point `a` accepts with probability `μ a`
(`bind_pure_decide_eq_apply_true`, `map_decide_eq_apply_true`). The unprimed bind form and the
uniform form test `a = x`; `bind_pure_decide_eq_apply_true'` and the map form test `x = a`. For a
uniform draw from a nonempty finite type `α` this is `(Fintype.card α)⁻¹`
(`uniformOfFintype_bind_decide_eq_apply_true`), and at least one of two independent uniform draws
matches a fixed point with probability `(2 * Fintype.card α - 1) / (Fintype.card α) ^ 2`
(`uniformOfFintype_bind_decide_or_eq_apply_true`). More generally, a Boolean test that accepts at
most one value accepts a uniform draw with probability at most `(Fintype.card α)⁻¹`
(`uniformOfFintype_bind_pure_apply_true_le`), and so does a set with at most one member
(`toOuterMeasure_uniformOfFintype_le_of_subsingleton`). Guessing games use this bound: an
adversary whose view is independent of a uniform secret guesses it with probability at most
`1 / |α|`, and so does any test comparing the secret with an injective image of the draw.

## Main results

* `Cslib.Probability.PMF.bind_pure_decide_apply_true`,
  `Cslib.Probability.PMF.bind_pure_decide_eq_apply_true`,
  `Cslib.Probability.PMF.map_decide_eq_apply_true`,
  `Cslib.Probability.PMF.bind_bind_pure_decide_eq_and_decide_eq_apply_true`: predicate,
  point-equality, and two-point acceptance probabilities.
* `Cslib.Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true`,
  `Cslib.Probability.PMF.uniformOfFintype_bind_decide_or_eq_apply_true`,
  `Cslib.Probability.PMF.uniformOfFintype_bind_decide_or_eq_apply_true_toNNReal`: exact
  point-equality acceptance probabilities for one or two independent uniform draws.
* `Cslib.Probability.PMF.map_fst_apply_true_eq_card_mul_uniform_guess`: the exact loss from
  guessing the index of a successful outcome.
* `Cslib.Probability.PMF.uniformOfFintype_bind_pure_apply_true_le`: a test accepting at most one
  value accepts a uniform draw with probability at most `(Fintype.card α)⁻¹`.
* `Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_subsingleton`: a uniform draw lands
  in a set with at most one member with probability at most `(Fintype.card α)⁻¹`.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal NNReal

/-- The probability that `decide (P x)` is `true` is the measure of `{x | P x}`. -/
theorem bind_pure_decide_apply_true {β : Type*} (p : PMF β) (P : β → Prop) [DecidablePred P] :
    (p.bind fun x => PMF.pure (decide (P x))) true = p.toOuterMeasure {x | P x} := by
  rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : P x <;> simp [hx]

section Point

variable {β : Type*} [DecidableEq β]

/-- Testing a draw from `μ` for equality with a fixed `a` accepts with probability `μ a`. -/
theorem bind_pure_decide_eq_apply_true (μ : PMF β) (a : β) :
    (μ.bind fun x => PMF.pure (decide (a = x))) true = μ a := by
  rw [PMF.bind_apply, tsum_eq_single a fun x hx => by simp [Ne.symm hx]]
  simp

/-- `bind_pure_decide_eq_apply_true` with the comparison written the other way round. -/
theorem bind_pure_decide_eq_apply_true' (μ : PMF β) (a : β) :
    (μ.bind fun x => PMF.pure (decide (x = a))) true = μ a := by
  simpa only [@eq_comm _ a] using bind_pure_decide_eq_apply_true μ a

/-- `bind_pure_decide_eq_apply_true` for the pushforward of `μ` under the equality test. -/
theorem map_decide_eq_apply_true (μ : PMF β) (a : β) :
    (μ.map fun x => decide (x = a)) true = μ a := by
  rw [PMF.map, Function.comp_def, bind_pure_decide_eq_apply_true']

end Point

/-- Testing two independent draws `p` and `q` for equality with `(a, b)` accepts with
probability `p a * q b`. -/
theorem bind_bind_pure_decide_eq_and_decide_eq_apply_true {α β : Type*} [DecidableEq α]
    [DecidableEq β] (p : PMF α) (q : PMF β) (a : α) (b : β) :
    (p.bind fun x => q.bind fun y => PMF.pure (decide (x = a) && decide (y = b))) true =
      p a * q b := by
  rw [PMF.bind_apply, tsum_eq_single a]
  · simp only [decide_true, Bool.true_and, bind_pure_decide_eq_apply_true']
  · intro x hx
    simp [hx, PMF.bind_const]

variable {α : Type*} [Fintype α] [Nonempty α]

/-- A uniform draw from `α` equals a fixed `a` with probability `(Fintype.card α)⁻¹`. -/
theorem uniformOfFintype_bind_decide_eq_apply_true [DecidableEq α] (a : α) :
    ((uniformOfFintype α).bind fun x => PMF.pure (decide (a = x))) true =
      (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [bind_pure_decide_eq_apply_true, uniformOfFintype_apply]

/-- Guess the recorded index of a successful outcome with an independent uniform draw.
The success probability without the guess is the cardinality times that of the matched event. -/
theorem map_fst_apply_true_eq_card_mul_uniform_guess [DecidableEq α] (μ : PMF (Bool × α)) :
    (μ.map Prod.fst) true = (Fintype.card α : ℝ≥0∞) * ((uniformOfFintype α).bind
      fun j => μ.map fun p => p.1 && decide (p.2 = j)) true := by
  simp only [← PMF.bind_pure_comp, Function.comp_def]
  rw [PMF.bind_comm, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun ⟨b, i⟩ => ?_
  cases b
  · simp
  · simp only [Bool.true_and, uniformOfFintype_bind_decide_eq_apply_true,
      PMF.pure_apply_self, mul_one]
    rw [mul_left_comm, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), mul_one]

/-- A Boolean test that accepts at most one value accepts a uniform draw from `α` with
probability at most `(Fintype.card α)⁻¹`. -/
theorem uniformOfFintype_bind_pure_apply_true_le {E : α → Bool}
    (hE : {x | E x = true}.Subsingleton) :
    ((uniformOfFintype α).bind fun x => PMF.pure (E x)) true ≤ (Fintype.card α : ℝ≥0∞)⁻¹ := by
  classical
  by_cases h : ∃ a, E a = true
  · obtain ⟨a, ha⟩ := h
    rw [← uniformOfFintype_bind_decide_eq_apply_true a]
    exact map_true_mono _ fun x _ hx => decide_eq_true (hE ha hx)
  · simp [not_exists.mp h]

/-- A uniform draw from `α` lands in a set with at most one member with probability at most
`(Fintype.card α)⁻¹`. -/
theorem toOuterMeasure_uniformOfFintype_le_of_subsingleton {s : Set α} (hs : s.Subsingleton) :
    (uniformOfFintype α).toOuterMeasure s ≤ (Fintype.card α : ℝ≥0∞)⁻¹ := by
  obtain rfl | ⟨a, rfl⟩ := hs.eq_empty_or_singleton
  · simp
  · rw [PMF.toOuterMeasure_apply_singleton, uniformOfFintype_apply]

/-- For two independent uniform draws from `α`, at least one matches its target with probability
`(2 * Fintype.card α - 1) / (Fintype.card α) ^ 2`. -/
theorem uniformOfFintype_bind_decide_or_eq_apply_true [DecidableEq α] (a b : α) :
    ((uniformOfFintype α).bind fun x => (uniformOfFintype α).bind fun y =>
      PMF.pure (decide (x = a ∨ y = b))) true =
      (2 * (Fintype.card α : ℝ≥0∞) - 1) / (Fintype.card α : ℝ≥0∞) ^ 2 := by
  have hinner (x : α) :
      ((uniformOfFintype α).bind fun y => PMF.pure (decide (x = a ∨ y = b))) true =
        if x = a then 1 else (Fintype.card α : ℝ≥0∞)⁻¹ := by
    by_cases hx : x = a
    · simp [hx, PMF.bind_const]
    · simp only [hx, false_or, ↓reduceIte]
      simpa only [@eq_comm _ b] using uniformOfFintype_bind_decide_eq_apply_true b
  have hq0 : (Fintype.card α : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hqtop : (Fintype.card α : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hinv : (Fintype.card α : ℝ≥0∞)⁻¹ =
      (Fintype.card α : ℝ≥0∞) *
        ((Fintype.card α : ℝ≥0∞)⁻¹ * (Fintype.card α : ℝ≥0∞)⁻¹) := by
    rw [← mul_assoc, ENNReal.mul_inv_cancel hq0 hqtop, one_mul]
  have hnum : (Fintype.card α : ℝ≥0∞) + ((Fintype.card α - 1 : ℕ) : ℝ≥0∞) =
      2 * (Fintype.card α : ℝ≥0∞) - 1 := by
    refine ENNReal.eq_sub_of_add_eq ENNReal.one_ne_top ?_
    norm_cast
    have := Fintype.card_pos (α := α)
    omega
  rw [PMF.bind_apply, tsum_fintype]
  simp only [hinner, PMF.uniformOfFintype_apply]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a),
    Finset.sum_congr (g := fun _ => (Fintype.card α : ℝ≥0∞)⁻¹ * (Fintype.card α : ℝ≥0∞)⁻¹) rfl
      fun x hx => by simp [Finset.ne_of_mem_erase hx]]
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    nsmul_eq_mul, ↓reduceIte, mul_one, add_comm]
  conv_lhs => arg 1; rw [hinv]
  rw [← add_mul, hnum, div_eq_mul_inv, sq, ENNReal.mul_inv (Or.inl hq0) (Or.inl hqtop)]

/-- `NNReal` form of `uniformOfFintype_bind_decide_or_eq_apply_true`: for two independent uniform
draws from `α`, the `.toNNReal` probability that at least one matches its target is
`(2 * Fintype.card α - 1) / (Fintype.card α) ^ 2`. -/
theorem uniformOfFintype_bind_decide_or_eq_apply_true_toNNReal [DecidableEq α] (a b : α) :
    (((uniformOfFintype α).bind fun x => (uniformOfFintype α).bind fun y =>
      PMF.pure (decide (x = a ∨ y = b))) true).toNNReal =
      (2 * (Fintype.card α : ℝ≥0) - 1) / (Fintype.card α : ℝ≥0) ^ 2 := by
  rw [uniformOfFintype_bind_decide_or_eq_apply_true]
  ennreal_to_nnreal
  rw [ENNReal.toNNReal_sub ENNReal.one_ne_top]
  ennreal_to_nnreal

end Cslib.Probability.PMF
