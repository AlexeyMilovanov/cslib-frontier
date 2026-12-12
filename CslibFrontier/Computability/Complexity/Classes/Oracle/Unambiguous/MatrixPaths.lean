/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.Matrix

/-!
# An OR of decision trees on a matrix with one exception per row

The exceptional bit can have either polarity. A tree can contribute to the OR by reaching
either designated output, which allows the same construction for negated tests.
-/

public section

namespace Cslib.Complexity.HiddenValues

open Finset

variable {A : Type*} [DecidableEq A] {V : A → Type*}

open Classical in
/-- Each row outside `D` has the value `pol` at its hidden position. All other
entries, including every entry of an erased row, have the opposite value. -/
@[expose] noncomputable def matrixBits (pol : Bool) (X : ∀ a, V a) (D : Finset A)
    (p : Σ a, V a) : Bool :=
  if p.1 ∉ D ∧ X p.1 = p.2 then pol else !pol

/-- An OR of depth-at-most-`m` trees on the matrix is a test of width at most `m`.
The family may be infinite. For each accepting bit assignment we choose one witnessing
tree and use the distinct queries on its path as the term. The terms are fixed before
choosing the hidden entries or the erasures. -/
theorem exists_matrixTest_of_or_trees {α β : Type*} [Finite (Σ a, V a)]
    (u : α → DecisionTree (Σ a, V a) β) (b : β) (pol : Bool) {m : ℕ}
    (hd : ∀ i, (u i).depth ≤ m) :
    ∃ F : Finset (Term V), (∀ t ∈ F, #t.pos + #t.neg ≤ m) ∧
      (∀ t ∈ F, Disjoint t.pos t.neg) ∧ ∀ X D,
        ((∃ i, (u i).eval (matrixBits pol X D) = b) ↔ matrixTest F X D = true) := by
  classical
  let := Fintype.ofFinite (Σ a, V a)
  let U := univ.filter (fun x => ∃ i, (u i).eval x = b)
  choose pick hpick using fun x : U => (mem_filter.mp x.property).2
  let Q (x : U) := (u (pick x)).queries x.val
  let term (x : U) : Term V :=
    ⟨(Q x).filter (fun p => x.val p = pol), (Q x).filter (fun p => ¬ x.val p = pol)⟩
  refine ⟨U.attach.image term, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨x, _, rfl⟩ := mem_image.mp ht
    exact (card_filter_add_card_filter_not _).trans_le
      (((u (pick x)).card_queries_le_depth x.val).trans (hd _))
  · intro t ht
    obtain ⟨x, _, rfl⟩ := mem_image.mp ht
    exact disjoint_filter_filter_not _ _ _
  intro X D
  let y := matrixBits pol X D
  have bit (p : Σ a, V a) : y p = pol ↔ decide (p.1 ∉ D) = true ∧ X p.1 = p.2 := by
    simp [y, matrixBits]
  constructor
  · intro h
    let x : U := ⟨y, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    refine decide_eq_true ⟨term x, mem_image_of_mem _ (mem_attach _ x), ?_, ?_⟩
    · exact fun p hp => (bit p).mp (mem_filter.mp hp).2
    · exact fun p hp he => (mem_filter.mp hp).2 ((bit p).mpr he)
  · intro h
    obtain ⟨t, ht, hh⟩ := of_decide_eq_true h
    obtain ⟨x, _, rfl⟩ := mem_image.mp ht
    refine ⟨pick x, ((u (pick x)).eval_eq_of_forall_mem_queries ?_).trans (hpick x)⟩
    intro p hp
    by_cases hpol : x.val p = pol
    · exact ((bit p).mpr (hh.1 p (mem_filter.mpr ⟨hp, hpol⟩))).trans hpol.symm
    · have hnot : y p ≠ pol := fun hy =>
        hh.2 p (mem_filter.mpr ⟨hp, hpol⟩) ((bit p).mp hy)
      exact (Bool.eq_not_of_ne hnot).trans (Bool.eq_not_of_ne hpol).symm

end Cslib.Complexity.HiddenValues
