/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.BernoulliSubset
import Mathlib.Tactic.Linarith

/-!
# Disjoint occurrence under Bernoulli sampling

The van den Berg–Kesten inequality [vanDenBergKesten1985] bounds the probability that two
increasing events occur disjointly by the product of their probabilities, for independent
coordinates with arbitrary selection probabilities. This file does not prove that theorem. It
proves only the special case of a common selection probability `p ≤ 1 / 2`, which is all its
clients need; the case `1 / 2 < p ≤ 1` is left open here. The proof uses induction on the
ground set, and the restriction `p ≤ 1 / 2` is used to keep the coefficient `1 - 2 * p` of the
inductive step nonnegative.

## Main definitions

* `Cslib.Combinatorics.BernoulliSubset.DisjointOccurrence` asks for disjoint witnesses
  for a pair of events.

## Main results

* `Cslib.Combinatorics.BernoulliSubset.bernProb_disjointOccurrence_le_of_le_half` proves the
  special case `p ≤ 1 / 2` of the van den Berg–Kesten bound for increasing events.
* `Cslib.Combinatorics.BernoulliSubset.bernProb_exists_pairwiseDisjoint_sdiff_le`
  iterates this bound for witnesses avoiding a fixed set.
-/

public section

namespace Cslib.Combinatorics.BernoulliSubset

open Finset Function

variable {α : Type*}

/-- The sampled set `S` contains disjoint subsets witnessing `A` and `B`. -/
@[expose] def DisjointOccurrence (A B : Finset α → Prop) (S : Finset α) : Prop :=
  ∃ U ⊆ S, ∃ V ⊆ S, Disjoint U V ∧ A U ∧ B V

/-- At most one witness can use `x`. If neither needs `x`, then both allocations work. -/
private theorem sections_le [DecidableEq α] (s : Finset α) (x : α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {A B : Finset α → Prop} (hA : Monotone A) (hB : Monotone B) :
    bernProb s p (fun S => DisjointOccurrence A B (insert x S)) +
      bernProb s p (DisjointOccurrence A B) ≤
    bernProb s p (DisjointOccurrence (fun U => A (insert x U)) B) +
      bernProb s p (DisjointOccurrence A (fun V => B (insert x V))) := by
  classical
  simp only [bernProb, ← bernExpect_add]
  refine bernExpect_le_bernExpect hp0 hp1 fun S _ => ?_
  have hboth : DisjointOccurrence A B S →
      DisjointOccurrence (fun U => A (insert x U)) B S ∧
        DisjointOccurrence A (fun V => B (insert x V)) S := by
    rintro ⟨U, hU, V, hV, hd, ha, hb⟩
    exact ⟨⟨U, hU, V, hV, hd, hA (subset_insert x U) ha, hb⟩,
      ⟨U, hU, V, hV, hd, ha, hB (subset_insert x V) hb⟩⟩
  have heither : DisjointOccurrence A B (insert x S) →
      DisjointOccurrence (fun U => A (insert x U)) B S ∨
        DisjointOccurrence A (fun V => B (insert x V)) S := by
    rintro ⟨U, hU, V, hV, hd, ha, hb⟩
    by_cases hx : x ∈ U
    · exact Or.inl ⟨U.erase x, subset_insert_iff.mp hU, V,
        (subset_insert_iff_of_notMem (disjoint_left.mp hd hx)).mp hV,
        disjoint_of_subset_left (erase_subset _ _) hd, hA (subset_insert_iff.mpr Subset.rfl) ha, hb⟩
    · exact Or.inr ⟨U, (subset_insert_iff_of_notMem hx).mp hU, V.erase x,
        subset_insert_iff.mp hV, disjoint_of_subset_right (erase_subset _ _) hd, ha,
        hB (subset_insert_iff.mpr Subset.rfl) hb⟩
  split_ifs <;> grind

/-- The special case `p ≤ 1 / 2` of the van den Berg–Kesten inequality: this is not the full
theorem of [vanDenBergKesten1985], which allows every `0 ≤ p ≤ 1`. For increasing events and
sampling probability at most one half, the probability of disjoint occurrence is at most the
product of the event probabilities. -/
theorem bernProb_disjointOccurrence_le_of_le_half (s : Finset α) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / 2) {A B : Finset α → Prop} (hA : Monotone A) (hB : Monotone B) :
    bernProb s p (DisjointOccurrence A B) ≤ bernProb s p A * bernProb s p B := by
  classical
  have hp1 : p ≤ 1 := by linarith
  induction s using Finset.induction generalizing A B with
  | empty =>
    simp only [bernProb, bernExpect_empty, DisjointOccurrence, subset_empty, exists_eq_left,
      disjoint_empty_left, true_and]
    split_ifs <;> grind
  | insert x s hx ih =>
    let A' := fun U => A (insert x U)
    let B' := fun V => B (insert x V)
    have hA' : Monotone A' := fun _ _ h => hA (insert_subset_insert x h)
    have hB' : Monotone B' := fun _ _ h => hB (insert_subset_insert x h)
    have ha : bernProb s p A ≤ bernProb s p A' :=
      bernProb_mono hp0 hp1 fun U _ => hA (subset_insert x U)
    have hb : bernProb s p B ≤ bernProb s p B' :=
      bernProb_mono hp0 hp1 fun V _ => hB (subset_insert x V)
    rw [bernProb_insert hx, bernProb_insert hx, bernProb_insert hx]
    linarith only [mul_le_mul_of_nonneg_left (sections_le s x hp0 hp1 hA hB) hp0,
      mul_le_mul_of_nonneg_left (ih hA hB) (show 0 ≤ 1 - 2 * p by linarith),
      mul_le_mul_of_nonneg_left (ih hA' hB) hp0, mul_le_mul_of_nonneg_left (ih hA hB') hp0,
      mul_nonneg (sq_nonneg p) (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))]

/-- For an arbitrary predicate `A`, the probability of finding `k` disjoint witnesses
outside `T` is at most the `k`-th power of the probability of finding one.
Taking `T = ∅` removes the avoidance condition. -/
theorem bernProb_exists_pairwiseDisjoint_sdiff_le [DecidableEq α] (s T : Finset α)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (A : Finset α → Prop) (k : ℕ) :
    bernProb s p (fun S => ∃ D : Fin k → Finset α,
      (∀ i, D i ⊆ S \ T ∧ A (D i)) ∧ Pairwise (Disjoint on D)) ≤
    bernProb s p (fun S => ∃ D ⊆ S \ T, A D) ^ k := by
  let E := fun S : Finset α => ∃ D ⊆ S \ T, A D
  let P := fun (n : ℕ) (S : Finset α) => ∃ D : Fin n → Finset α,
    (∀ i, D i ⊆ S \ T ∧ A (D i)) ∧ Pairwise (Disjoint on D)
  have hE : Monotone E := by
    rintro U V h ⟨D, hD, ha⟩
    exact ⟨D, hD.trans (sdiff_subset_sdiff_left T h), ha⟩
  have hP (n : ℕ) : Monotone (P n) := by
    rintro U V h ⟨D, hD, hd⟩
    exact ⟨D, fun i => ⟨(hD i).1.trans (sdiff_subset_sdiff_left T h), (hD i).2⟩, hd⟩
  have hp1 : p ≤ 1 := by linarith
  change bernProb s p (P k) ≤ bernProb s p E ^ k
  induction k with
  | zero =>
    rw [pow_zero]
    exact bernProb_le_one s hp0 hp1 _
  | succ k ih =>
    rw [pow_succ]
    refine le_trans ?_ ((bernProb_disjointOccurrence_le_of_le_half s hp0 hp (hP k) hE).trans
      (mul_le_mul_of_nonneg_right ih (bernProb_nonneg s hp0 hp1 E)))
    refine bernProb_mono hp0 hp1 ?_
    rintro S _ ⟨D, hD, hd⟩
    have h0 := subset_sdiff.mp (hD 0).1
    refine ⟨S \ D 0, sdiff_subset, D 0, h0.1, sdiff_disjoint,
      ⟨fun i => D i.succ, fun i => ?_, fun _ _ h => hd (Fin.succ_inj.ne.mpr h)⟩,
      ⟨D 0, subset_sdiff.mpr ⟨Subset.rfl, h0.2⟩, (hD 0).2⟩⟩
    have hi := subset_sdiff.mp (hD i.succ).1
    exact ⟨subset_sdiff.mpr ⟨subset_sdiff.mpr ⟨hi.1, hd i.succ_ne_zero⟩, hi.2⟩, (hD i.succ).2⟩

end Cslib.Combinatorics.BernoulliSubset
