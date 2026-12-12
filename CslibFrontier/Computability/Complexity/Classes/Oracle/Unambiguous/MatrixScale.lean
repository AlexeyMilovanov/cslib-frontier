/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.Matrix
import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.RestrictionScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The matrix restriction bound at scale `m`

For each hidden array, the inner probability samples the rows independently at rate
`m⁻⁶⁰`. Summing the failure probabilities over all hidden arrays gives a strict bound
by the number of arrays times `2⁻ᵐ`.
-/

public section

namespace Cslib.Complexity.HiddenValues

open Finset Combinatorics.BernoulliSubset

/-- Simultaneous restriction of matrix tests. For at most `2^(2m)` tests of width at
most `m²`, the probability of failing to obtain depth at most `m` for every test is
strictly below `2⁻ᵐ` under uniform hidden entries and independent row retention. -/
theorem sum_bernProb_matrixTest_no_tree_lt {J A : Type*} [Fintype A] [DecidableEq A]
    {V : A → Type*} [∀ a, Fintype (V a)] [∀ a, Nonempty (V a)]
    (I : Finset J) (tests : J → Finset (Term V)) (R : Finset A) {m : ℕ} (hm : 4 ≤ m)
    (hR : #R ≤ 2 ^ m) (hI : #I ≤ 2 ^ (2 * m))
    (hw : ∀ i ∈ I, ∀ t ∈ tests i, #t.pos + #t.neg ≤ m ^ 2)
    (hc : ∀ i ∈ I, ∀ t ∈ tests i, Disjoint t.pos t.neg)
    (hsmall : ∑ a, (Fintype.card (V a) : ℝ)⁻¹ ≤ ((m : ℝ) ^ 10)⁻¹) :
    (∑ X, bernProb R ((m : ℝ) ^ 60)⁻¹ (fun S => ∃ i ∈ I, ¬ ∃ t : DecisionTree A Bool,
      t.depth ≤ m ∧ t.Computes (fun y => matrixTest (tests i) X (S.filter fun j => y j)))) <
      Fintype.card (∀ a, V a) * (1 / 2 : ℝ) ^ m := by
  let p := ((m : ℝ) ^ 30)⁻¹
  have hp := retention_le_half (m := m) (by omega)
  have hscale : ((m : ℝ) ^ 60)⁻¹ = p * p := retention_eq_mul m
  have hw' := counting_budget_le hm (hsmall.trans (by
    linarith only [show 0 ≤ ((m : ℝ) ^ 10)⁻¹ by positivity]))
  have hb := sum_bernProb_matrixTest_no_tree_le I tests R m (m ^ 3) (m ^ 2) hR
    (by have : 0 < m := by omega
        positivity) hw hc (by simpa using hw') (p := p) (by unfold p; positivity) hp
    (by simpa [p] using cover_probability_lt (m := m) (by omega))
  rw [hscale]
  refine hb.trans_lt ?_
  rw [mul_assoc]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have he : (1 / 2 : ℝ) ^ (m ^ 3) ≤ 4 * (1 / 2 : ℝ) ^ (m ^ 3) := by
    linarith only [show 0 ≤ (1 / 2 : ℝ) ^ (m ^ 3) by positivity]
  have hd : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  simpa only [Nat.cast_pow, p] using restriction_failure_lt hm hI hd he

end Cslib.Complexity.HiddenValues
