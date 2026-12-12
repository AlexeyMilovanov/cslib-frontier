/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Guessing invisible entries of a finite array

An observation partitions arrays into classes. An address is invisible on a class
if changing its value preserves membership. Holding the observation fixed, we can
count matches to a list of guesses by varying one invisible coordinate at a time.

## Main results

* `Cslib.Complexity.HiddenValues.card_invisible_matches_le` bounds the fraction of arrays
  matching at least one guess on a fixed observation class.
-/

public section

namespace Cslib.Complexity.HiddenValues

open Finset

variable {A : Type*} {V : A → Type*} [DecidableEq A] [∀ a, Fintype (V a)]

private theorem card_matches_mul (B : Finset (∀ a, V a)) (a : A) (v : V a)
    [DecidableEq (V a)] (hB : ∀ X ∈ B, ∀ w, Function.update X a w ∈ B) :
    (B.filter fun X => X a = v).card * Fintype.card (V a) = B.card := by
  let S := B.filter fun X => X a = v
  let e : (↥S × V a) ≃ ↥B :=
    { toFun := fun ⟨X, w⟩ => ⟨Function.update X.val a w,
        hB X.val (mem_filter.mp X.property).1 w⟩
      invFun := fun Y => (⟨Function.update Y.val a v,
        mem_filter.mpr ⟨hB _ Y.property v, Function.update_self _ _ _⟩⟩, Y.val a)
      left_inv := by
        rintro ⟨X, w⟩
        refine Prod.ext (Subtype.ext ?_) (Function.update_self _ _ _)
        change Function.update (Function.update X.val a w) a v = X.val
        rw [Function.update_idem, ← (mem_filter.mp X.property).2, Function.update_eq_self]
      right_inv := by
        intro Y
        apply Subtype.ext
        exact (Function.update_idem _ _ _).trans (Function.update_eq_self _ _) }
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_congr e

open Classical in
/-- Each array is sampled uniformly from a class `B` closed under arbitrary changes
at invisible addresses. For guesses fixed throughout this class, the fraction with
a match is bounded by the number of guesses times the largest reciprocal alphabet size.
The inequality is stated without division so that the empty class is allowed. -/
theorem card_invisible_matches_le (B : Finset (∀ a, V a)) (invisible : Finset A)
    (pairs : Finset (Σ a, V a)) {ε : ℝ}
    (hB : ∀ X ∈ B, ∀ a ∈ invisible, ∀ w, Function.update X a w ∈ B)
    (hp : ∀ p ∈ pairs, p.1 ∈ invisible)
    (hcard : ∀ a ∈ invisible, 1 ≤ ε * (Fintype.card (V a) : ℝ)) :
    ((B.filter fun X => ∃ p ∈ pairs, X p.1 = p.2).card : ℝ) ≤ B.card * pairs.card * ε := by
  let S := fun p : Σ a, V a => B.filter fun X => X p.1 = p.2
  have hc : (B.filter fun X => ∃ p ∈ pairs, X p.1 = p.2) ⊆ pairs.biUnion S := by
    intro X hX
    obtain ⟨hx, p, h, hmatch⟩ := mem_filter.mp hX
    exact mem_biUnion.mpr ⟨p, h, mem_filter.mpr ⟨hx, hmatch⟩⟩
  have hs : ∀ p ∈ pairs, ((S p).card : ℝ) ≤ B.card * ε := by
    intro p h
    have he := card_matches_mul B p.1 p.2 fun X hx => hB X hx p.1 (hp p h)
    have hpos : 0 < (Fintype.card (V p.1) : ℝ) := by
      have : Nonempty (V p.1) := ⟨p.2⟩
      exact_mod_cast Fintype.card_pos
    rw [← mul_le_mul_iff_left₀ hpos, mul_assoc]
    apply le_trans _ (le_mul_of_one_le_right (Nat.cast_nonneg B.card) (hcard _ (hp p h)))
    exact_mod_cast he.le
  calc
    _ ≤ ∑ p ∈ pairs, ((S p).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast (card_le_card hc).trans card_biUnion_le
    _ ≤ ∑ _p ∈ pairs, (B.card : ℝ) * ε := sum_le_sum hs
    _ = _ := by rw [sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm (pairs.card : ℝ)]

end Cslib.Complexity.HiddenValues
