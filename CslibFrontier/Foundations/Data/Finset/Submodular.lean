/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Monoid.Defs

/-!
# Submodular Set Functions on `Finset`

This foundational module defines the subtraction-free submodularity predicate `IsSubmodular` on
`Finset α` and proves its diminishing-returns characterization and basic closure properties over
ordered commutative additive monoids ([NemhauserWolseyFisher1978], Section 2, Proposition 2.1):

1. `IsSubmodular`: `∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B`.
2. Diminishing-returns characterization `isSubmodular_iff_insert_add_le`.
3. Closure under constants, addition, finite sums, natural scalar multiplication, and upper
   truncation `min (f S) c`.

Marginal gains, union subadditivity, and canonical modular/coverage constructors build on this
module in `CslibFrontier.Algorithms.Lean.Submodular.Basic`.

## Main definitions

* `Cslib.Algorithms.Lean.Submodular.IsSubmodular`: `∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B`.

## Main results

* `Cslib.Algorithms.Lean.Submodular.isSubmodular_iff_insert_add_le`: subtraction-free
  diminishing-returns characterization.
* `Cslib.Algorithms.Lean.Submodular.IsSubmodular.add`, `isSubmodular_sum`,
  `IsSubmodular.nsmul`, `IsSubmodular.min_const`: closure properties.

## References

* [NemhauserWolseyFisher1978] George L. Nemhauser, Laurence A. Wolsey, and Marshall L. Fisher,
  *An Analysis of Approximations for Maximizing Submodular Set Functions—I*, 1978.
-/

public section

namespace Cslib.Algorithms.Lean.Submodular

/-! ## Core predicate -/

/-- A function `f : Finset α → β` is **submodular** if
`f (A ∪ B) + f (A ∩ B) ≤ f A + f B` for all finite sets `A, B`. Stated without subtraction so it
applies directly to `ℕ`-, `ℚ`-, and `ℝ`-valued functions alike. -/
@[expose] def IsSubmodular {α : Type*} {β : Type*} [DecidableEq α] [AddCommMonoid β] [Preorder β]
    (f : Finset α → β) : Prop :=
  ∀ A B : Finset α, f (A ∪ B) + f (A ∩ B) ≤ f A + f B

/-! ## Subtraction-free diminishing marginal returns -/

section DiminishingReturns

variable {α : Type*} {β : Type*} [DecidableEq α]

/-- Forward diminishing returns (subtraction-free): if `f` is submodular, `A ⊆ B`, and `x ∉ B`,
then `f (insert x B) + f A ≤ f B + f (insert x A)`. -/
theorem IsSubmodular.insert_add_le [AddCommMonoid β] [Preorder β]
    {f : Finset α → β} (hf : IsSubmodular f)
    ⦃A B : Finset α⦄ (x : α) (hAB : A ⊆ B) (hx : x ∉ B) :
    f (insert x B) + f A ≤ f B + f (insert x A) := by
  simpa only [Finset.union_insert, Finset.union_eq_left.mpr hAB, Finset.inter_insert_of_notMem hx,
    Finset.inter_eq_right.mpr hAB] using hf B (insert x A)

/-- When `f` is also monotone, `f (insert x B) + f A ≤ f B + f (insert x A)` holds for every `x`
without needing `x ∉ B`. -/
theorem IsSubmodular.insert_add_le_of_monotone [AddCommMonoid β] [Preorder β] [AddLeftMono β]
    {f : Finset α → β} (hf : IsSubmodular f) (hmono : Monotone f)
    ⦃A B : Finset α⦄ (x : α) (hAB : A ⊆ B) :
    f (insert x B) + f A ≤ f B + f (insert x A) := by
  by_cases hxB : x ∈ B
  · rw [Finset.insert_eq_of_mem hxB]
    exact add_le_add_right (hmono (Finset.subset_insert x A)) (f B)
  · exact hf.insert_add_le x hAB hxB

private theorem union_add_le_of_insert_add_le
    [AddCommMonoid β] [PartialOrder β] [IsOrderedCancelAddMonoid β]
    {f : Finset α → β}
    (hdim : ∀ ⦃A B : Finset α⦄ (x : α), A ⊆ B → x ∉ B → f (insert x B) + f A ≤ f B + f (insert x A))
    {A I : Finset α} (hIA : I ⊆ A) :
    ∀ {D : Finset α}, Disjoint A D → f (A ∪ D) + f I ≤ f A + f (I ∪ D) := by
  intro D
  induction D using Finset.cons_induction with
  | empty => simp
  | cons x D' hxD' ih =>
    intro hdisj
    rw [Finset.cons_eq_insert] at hdisj ⊢
    obtain ⟨hxA, hdisj'⟩ := Finset.disjoint_insert_right.mp hdisj
    have hstep2 := hdim x (Finset.union_subset_union hIA (Finset.Subset.refl D'))
      (by simp [hxA, hxD'])
    rw [Finset.union_insert x A D', Finset.union_insert x I D']
    exact le_of_add_le_add_right (a := f (A ∪ D') + f (I ∪ D')) <| calc
      (f (insert x (A ∪ D')) + f I) + (f (A ∪ D') + f (I ∪ D'))
          = (f (A ∪ D') + f I) + (f (insert x (A ∪ D')) + f (I ∪ D')) := by ac_rfl
      _ ≤ (f A + f (I ∪ D')) + (f (A ∪ D') + f (insert x (I ∪ D'))) :=
          add_le_add (ih hdisj') hstep2
      _ = (f A + f (insert x (I ∪ D'))) + (f (A ∪ D') + f (I ∪ D')) := by ac_rfl

/-- Converse of diminishing returns: if adding an element `x ∉ B` has smaller incremental effect on
`B` than on any subset `A ⊆ B`, then `f` is submodular. -/
theorem isSubmodular_of_insert_add_le
    [AddCommMonoid β] [PartialOrder β] [IsOrderedCancelAddMonoid β]
    {f : Finset α → β}
    (hdim : ∀ ⦃A B : Finset α⦄ (x : α),
      A ⊆ B → x ∉ B → f (insert x B) + f A ≤ f B + f (insert x A)) :
    IsSubmodular f := by
  intro A B
  have h := union_add_le_of_insert_add_le (A := A) (D := B \ A) hdim
    (Finset.inter_subset_left (s₂ := B)) Finset.disjoint_sdiff
  have hIB : (A ∩ B) ∪ (B \ A) = B := by
    rw [Finset.inter_comm, Finset.union_comm, Finset.sdiff_union_inter]
  rwa [Finset.union_sdiff_self_eq_union, hIB] at h

/-- **Diminishing-Returns Characterization of Submodularity** ([NemhauserWolseyFisher1978],
Proposition 2.1), subtraction-free form valid over `ℕ`, `ℤ`, `ℚ`, and `ℝ`. -/
theorem isSubmodular_iff_insert_add_le
    [AddCommMonoid β] [PartialOrder β] [IsOrderedCancelAddMonoid β]
    {f : Finset α → β} :
    IsSubmodular f ↔
      ∀ ⦃A B : Finset α⦄ (x : α),
        A ⊆ B → x ∉ B → f (insert x B) + f A ≤ f B + f (insert x A) :=
  ⟨fun hf => hf.insert_add_le, isSubmodular_of_insert_add_le⟩

end DiminishingReturns

/-! ## Closure properties -/

section Closure

theorem isSubmodular_const {α : Type*} {β : Type*} [DecidableEq α]
    [AddCommMonoid β] [Preorder β] (c : β) :
    IsSubmodular (fun _ : Finset α => c) := fun _ _ => le_rfl

theorem IsSubmodular.add {α : Type*} {β : Type*} [DecidableEq α]
    [AddCommMonoid β] [Preorder β] [IsOrderedAddMonoid β]
    {f g : Finset α → β} (hf : IsSubmodular f) (hg : IsSubmodular g) :
    IsSubmodular (fun S => f S + g S) := fun A B => calc
  (f (A ∪ B) + g (A ∪ B)) + (f (A ∩ B) + g (A ∩ B))
      = (f (A ∪ B) + f (A ∩ B)) + (g (A ∪ B) + g (A ∩ B)) := by ac_rfl
  _ ≤ (f A + f B) + (g A + g B) := add_le_add (hf A B) (hg A B)
  _ = (f A + g A) + (f B + g B) := by ac_rfl

theorem isSubmodular_sum {ι : Type*} {α : Type*} {β : Type*} [DecidableEq α]
    [AddCommMonoid β] [Preorder β] [IsOrderedAddMonoid β]
    (s : Finset ι) {g : ι → Finset α → β} (hg : ∀ i ∈ s, IsSubmodular (g i)) :
    IsSubmodular (fun S => ∑ i ∈ s, g i S) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using isSubmodular_const (α := α) (0 : β)
  | insert i s' hi ih =>
    intro A B
    simpa [Finset.sum_insert hi] using
      ((hg i (Finset.mem_insert_self i s')).add
        (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))) A B

theorem IsSubmodular.nsmul {α : Type*} {β : Type*} [DecidableEq α]
    [AddCommMonoid β] [Preorder β] [IsOrderedAddMonoid β]
    {f : Finset α → β} (hf : IsSubmodular f) (n : ℕ) :
    IsSubmodular (fun S => n • f S) := by
  induction n with
  | zero =>
    intro _ _
    simp
  | succ m ih =>
    simpa [succ_nsmul] using ih.add hf

/-- Truncating a monotone function above at a constant `c` (`fun S => min (f S) c`) preserves
monotonicity. -/
theorem monotone_min_const {α : Type*} {β : Type*} [LinearOrder β]
    {f : Finset α → β} (hmono : Monotone f) (c : β) :
    Monotone (fun S : Finset α => min (f S) c) :=
  fun _ _ hAB => min_le_min_right c (hmono hAB)

/-- Truncating a monotone submodular function above at a constant `c` (`fun S => min (f S) c`)
preserves submodularity. -/
theorem IsSubmodular.min_const {α : Type*} {β : Type*} [DecidableEq α]
    [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
    {f : Finset α → β} (hf : IsSubmodular f) (hmono : Monotone f) (c : β) :
    IsSubmodular (fun S => min (f S) c) := by
  intro A B
  dsimp only
  by_cases hA : c ≤ f A
  · have hU : c ≤ f (A ∪ B) := hA.trans (hmono Finset.subset_union_left)
    rw [min_eq_right hU, min_eq_right hA]
    exact add_le_add le_rfl (min_le_min_right c (hmono Finset.inter_subset_right))
  · by_cases hB : c ≤ f B
    · have hU : c ≤ f (A ∪ B) := hB.trans (hmono Finset.subset_union_right)
      rw [min_eq_right hU, min_eq_right hB, add_comm c (min (f (A ∩ B)) c)]
      exact add_le_add (min_le_min_right c (hmono Finset.inter_subset_left)) le_rfl
    · push Not at hA hB
      rw [min_eq_left hA.le, min_eq_left hB.le]
      exact (add_le_add (min_le_left _ _) (min_le_left _ _)).trans (hf A B)

end Closure

end Cslib.Algorithms.Lean.Submodular
