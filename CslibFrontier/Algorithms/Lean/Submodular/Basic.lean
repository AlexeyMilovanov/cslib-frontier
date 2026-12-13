/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Finset.Submodular
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Defs

/-!
# Submodular Set Functions and Marginal Gains

This module defines submodular set functions on `Finset α` and proves their fundamental algebraic
properties ([NemhauserWolseyFisher1978], Section 2, Proposition 2.1):

1. Subtraction-free submodularity `f (A ∪ B) + f (A ∩ B) ≤ f A + f B` over any ordered commutative
   additive monoid (`IsSubmodular`).
2. Exact characterization via diminishing marginal returns (`isSubmodular_iff_insert_add_le` over
   cancellative ordered monoids such as `ℕ`, `ℤ`, `ℚ`, `ℝ`, and `isSubmodular_iff_marginalGain_le`
   over ordered additive groups).
3. Subadditivity of marginal gains across set differences and unions
   (`IsSubmodular.sub_le_sum_marginalGain_sdiff` and
   `IsSubmodular.sub_le_sum_marginalGain_of_monotone`), which drives the Nemhauser–Wolsey–Fisher
   `(1 - 1/e)` greedy analysis.
4. Closure under constants, addition, finite sums, natural scalar multiplication, and upper
   truncation `min (f S) c` (for monotone submodular `f`), together with modular sums and weighted
   set-coverage constructors.

Monotonicity reuses Mathlib's `Monotone` (`A ⊆ B → f A ≤ f B`) directly on `Finset α`.

## Main definitions

* `Cslib.Algorithms.Lean.Submodular.marginalGain`: `f (insert x S) - f S`.
* `Cslib.Algorithms.Lean.Submodular.modularSum`: additive set function `∑ x ∈ S, w x`.
* `Cslib.Algorithms.Lean.Submodular.weightedCoverage`: coverage function
  `∑ u ∈ S.biUnion cover, w u`.

## Main results

* `isSubmodular_iff_marginalGain_le`: group-valued diminishing-returns characterization of
  `IsSubmodular` (extending `CslibFrontier.Foundations.Data.Finset.Submodular`).
* `IsSubmodular.sub_le_sum_marginalGain_sdiff`, `IsSubmodular.sub_le_sum_marginalGain_of_monotone`:
  upper bounds on `f (S ∪ T) - f S` and `f T - f S` via single-element marginal gains at `S`.
* `isSubmodular_modularSum`, `isSubmodular_weightedCoverage`: canonical submodular constructors.

## References

* [NemhauserWolseyFisher1978] George L. Nemhauser, Laurence A. Wolsey, and Marshall L. Fisher,
  *An Analysis of Approximations for Maximizing Submodular Set Functions—I*, 1978.
-/

public section

namespace Cslib.Algorithms.Lean.Submodular

/-! ## Marginal gains -/

/-- Marginal gain `f (insert x S) - f S` of adding `x` to `S`. -/
@[expose] def marginalGain {α : Type*} {β : Type*} [DecidableEq α] [Sub β]
    (f : Finset α → β) (S : Finset α) (x : α) : β :=
  f (insert x S) - f S

@[simp] theorem marginalGain_empty_of_map_empty {α : Type*} {β : Type*} [DecidableEq α]
    [AddCommGroup β] {f : Finset α → β} (hf : f ∅ = 0) (x : α) :
    marginalGain f ∅ x = f {x} := by
  simp [marginalGain, hf]

@[simp] theorem marginalGain_of_mem {α : Type*} {β : Type*} [DecidableEq α] [AddCommGroup β]
    {f : Finset α → β} {S : Finset α} {x : α} (hx : x ∈ S) :
    marginalGain f S x = 0 := by
  simp [marginalGain, Finset.insert_eq_of_mem hx]

theorem marginalGain_nonneg_of_monotone {α : Type*} {β : Type*} [DecidableEq α]
    [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {f : Finset α → β} (hmono : Monotone f) (S : Finset α) (x : α) :
    0 ≤ marginalGain f S x :=
  sub_nonneg.mpr (hmono (Finset.subset_insert x S))

theorem nonneg_of_empty_nonneg_of_monotone {α : Type*} {β : Type*} [Preorder β] [Zero β]
    {f : Finset α → β} (hf0 : 0 ≤ f ∅) (hmono : Monotone f) (S : Finset α) :
    0 ≤ f S :=
  hf0.trans (hmono (Finset.empty_subset S))

/-! ## Marginal-gain diminishing returns characterization -/

section DiminishingReturns

variable {α : Type*} {β : Type*} [DecidableEq α]

theorem IsSubmodular.marginalGain_le
    [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {f : Finset α → β} (hf : IsSubmodular f)
    ⦃A B : Finset α⦄ (x : α) (hAB : A ⊆ B) (hx : x ∉ B) :
    marginalGain f B x ≤ marginalGain f A x := by
  simpa only [marginalGain, sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le,
    add_comm (f B)] using hf.insert_add_le x hAB hx

theorem IsSubmodular.marginalGain_le_of_monotone
    [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {f : Finset α → β} (hf : IsSubmodular f) (hmono : Monotone f)
    ⦃A B : Finset α⦄ (x : α) (hAB : A ⊆ B) :
    marginalGain f B x ≤ marginalGain f A x := by
  simpa only [marginalGain, sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le,
    add_comm (f B)] using hf.insert_add_le_of_monotone hmono x hAB

/-- **Diminishing-Returns Characterization of Submodularity** in terms of `marginalGain` over an
ordered commutative group ([NemhauserWolseyFisher1978], Proposition 2.1). -/
theorem isSubmodular_iff_marginalGain_le
    [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {f : Finset α → β} :
    IsSubmodular f ↔
      ∀ ⦃A B : Finset α⦄ (x : α), A ⊆ B → x ∉ B → marginalGain f B x ≤ marginalGain f A x := by
  rw [isSubmodular_iff_insert_add_le]
  refine forall₂_congr fun A B => forall₃_congr fun x _ _ => ?_
  simp only [marginalGain, sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le,
    add_comm (f B)]

end DiminishingReturns

/-! ## Subadditivity of marginal gains over finite unions -/

section UnionSubadditivity

variable {α : Type*} {β : Type*} [DecidableEq α]
  [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]

private theorem sub_union_disjoint_le_sum_marginalGain
    {f : Finset α → β} (hf : IsSubmodular f) (S : Finset α) :
    ∀ {D : Finset α}, Disjoint S D → f (S ∪ D) - f S ≤ ∑ x ∈ D, marginalGain f S x := by
  intro D
  induction D using Finset.cons_induction with
  | empty => simp
  | cons x D' hxD' ih =>
    intro hdisj
    rw [Finset.cons_eq_insert] at hdisj ⊢
    obtain ⟨hxS, hdisj'⟩ := Finset.disjoint_insert_right.mp hdisj
    rw [Finset.union_insert x S D',
      ← sub_add_sub_cancel (f (insert x (S ∪ D'))) (f (S ∪ D')) (f S), ← marginalGain,
      Finset.sum_insert hxD']
    exact add_le_add (hf.marginalGain_le x Finset.subset_union_left (by simp [hxS, hxD']))
      (ih hdisj')

/-- For any submodular function `f` (not necessarily monotone) and finite sets `S, T`,
`f (S ∪ T) - f S ≤ ∑ x ∈ T \ S, marginalGain f S x` ([NemhauserWolseyFisher1978],
Proposition 2.1(v)). -/
theorem IsSubmodular.sub_le_sum_marginalGain_sdiff
    {f : Finset α → β} (hf : IsSubmodular f) (S T : Finset α) :
    f (S ∪ T) - f S ≤ ∑ x ∈ T \ S, marginalGain f S x := by
  have h := sub_union_disjoint_le_sum_marginalGain hf S (D := T \ S) Finset.disjoint_sdiff
  rwa [Finset.union_sdiff_self_eq_union] at h

/-- **Monotone Submodular Marginal-Gain Bound** ([NemhauserWolseyFisher1978], Section 2,
Proposition 2.2(iv')): for monotone submodular `f` and any `S, T : Finset α`,
`f T - f S ≤ ∑ x ∈ T \ S, marginalGain f S x`. -/
theorem IsSubmodular.sub_le_sum_marginalGain_of_monotone
    {f : Finset α → β} (hf : IsSubmodular f) (hmono : Monotone f) (S T : Finset α) :
    f T - f S ≤ ∑ x ∈ T \ S, marginalGain f S x :=
  (sub_le_sub_right (hmono Finset.subset_union_right) (f S)).trans
    (hf.sub_le_sum_marginalGain_sdiff S T)

/-- Variant summing over all of `T` (elements in `T ∩ S` contribute `0`). -/
theorem IsSubmodular.sub_le_sum_marginalGain_full_of_monotone
    {f : Finset α → β} (hf : IsSubmodular f) (hmono : Monotone f) (S T : Finset α) :
    f T - f S ≤ ∑ x ∈ T, marginalGain f S x := by
  refine (hf.sub_le_sum_marginalGain_of_monotone hmono S T).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
    fun x _ _ => marginalGain_nonneg_of_monotone hmono S x

end UnionSubadditivity

/-! ## Canonical constructors -/

section Constructors

/-- Modular (additive) set function `∑ x ∈ S, w x`. -/
@[expose] def modularSum {α : Type*} {β : Type*} [AddCommMonoid β] (w : α → β) (S : Finset α) : β :=
  ∑ x ∈ S, w x

@[simp] theorem modularSum_empty {α : Type*} {β : Type*} [AddCommMonoid β] (w : α → β) :
    modularSum w ∅ = 0 :=
  Finset.sum_empty

theorem modularSum_union_add_inter {α : Type*} {β : Type*} [DecidableEq α] [AddCommMonoid β]
    (w : α → β) (A B : Finset α) :
    modularSum w (A ∪ B) + modularSum w (A ∩ B) = modularSum w A + modularSum w B :=
  Finset.sum_union_inter

theorem isSubmodular_modularSum {α : Type*} {β : Type*} [DecidableEq α]
    [AddCommMonoid β] [Preorder β] (w : α → β) :
    IsSubmodular (modularSum w) :=
  fun A B => (modularSum_union_add_inter w A B).le

theorem monotone_modularSum {α : Type*} {β : Type*}
    [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
    {w : α → β} (hw : ∀ x, 0 ≤ w x) :
    Monotone (modularSum w) :=
  Finset.sum_mono_set_of_nonneg hw

/-- Weighted set-coverage function `∑ u ∈ S.biUnion cover, w u`. -/
@[expose] def weightedCoverage {α : Type*} {U : Type*} {β : Type*} [DecidableEq U] [AddCommMonoid β]
    (cover : α → Finset U) (w : U → β) (S : Finset α) : β :=
  ∑ u ∈ S.biUnion cover, w u

@[simp] theorem weightedCoverage_empty {α : Type*} {U : Type*} {β : Type*}
    [DecidableEq U] [AddCommMonoid β] (cover : α → Finset U) (w : U → β) :
    weightedCoverage cover w ∅ = 0 :=
  Finset.sum_empty

theorem monotone_weightedCoverage {α : Type*} {U : Type*} {β : Type*} [DecidableEq U]
    [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
    (cover : α → Finset U) {w : U → β} (hw : ∀ u, 0 ≤ w u) :
    Monotone (weightedCoverage cover w) := fun _ _ hAB =>
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hu => let ⟨a, ha, hu_cov⟩ := Finset.mem_biUnion.mp hu
      Finset.mem_biUnion.mpr ⟨a, hAB ha, hu_cov⟩)
    fun u _ _ => hw u

/-- Nonnegative weighted set coverage is submodular. -/
theorem isSubmodular_weightedCoverage {α : Type*} {U : Type*} {β : Type*}
    [DecidableEq α] [DecidableEq U]
    [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
    (cover : α → Finset U) {w : U → β} (hw : ∀ u, 0 ≤ w u) :
    IsSubmodular (weightedCoverage cover w) := by
  intro A B
  dsimp only [weightedCoverage]
  have hU : (A ∪ B).biUnion cover = A.biUnion cover ∪ B.biUnion cover := by
    ext u
    simp [or_and_right, exists_or]
  have hsub : (A ∩ B).biUnion cover ⊆ A.biUnion cover ∩ B.biUnion cover := fun u hu => by
    obtain ⟨a, haAB, hu_cov⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨a, (Finset.mem_inter.mp haAB).1, hu_cov⟩,
      Finset.mem_biUnion.mpr ⟨a, (Finset.mem_inter.mp haAB).2, hu_cov⟩⟩
  rw [hU]
  calc
    (∑ u ∈ A.biUnion cover ∪ B.biUnion cover, w u) + ∑ u ∈ (A ∩ B).biUnion cover, w u
        ≤ (∑ u ∈ A.biUnion cover ∪ B.biUnion cover, w u) +
            ∑ u ∈ A.biUnion cover ∩ B.biUnion cover, w u :=
          add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => hw u)
    _ = (∑ u ∈ A.biUnion cover, w u) + ∑ u ∈ B.biUnion cover, w u := Finset.sum_union_inter

end Constructors

end Cslib.Algorithms.Lean.Submodular
