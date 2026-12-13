/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.Occurrence.AppendScope
public import CslibFrontier.Logics.Propositional.CSP.Occurrence.Positions
import CslibFrontier.Foundations.GroupTheory.Perm.Fin

/-!
# Clockwise successors in appended-scope coordinates

The actual old-body occurrences retain their original cyclic successor. The appended scope's
successor is exactly `finRotate` on its positional argument indices, including repeated labels
and arities zero and one. These original identities do not reflect or reorder original bodies.
-/

public section

namespace Cslib.Complexity.CSP

open Cslib.Logic.PL Cslib.Logic.PL.CSP

variable {Rel V : Type}

/-- Old occurrences retain exactly the original directed argument successor after a scope
is appended, including duplicate constraints and repeated variables. -/
theorem argumentSuccessor_appendOfFnOccurrenceEquiv_inl (F : CSP Rel V) (r : Rel)
    {n : ℕ} (scope : Fin n → V) (o : F.Occurrence) :
    argumentSuccessor (appendOfFnOccurrenceEquiv F r scope (Sum.inl o)) =
      appendOfFnOccurrenceEquiv F r scope (Sum.inl (argumentSuccessor o)) := by
  let a := appendOfFnOccurrenceEquiv F r scope (Sum.inl o)
  let b := appendOfFnOccurrenceEquiv F r scope (Sum.inl (argumentSuccessor o))
  have ha := record_appendOfFnOccurrenceEquiv_inl F r scope o
  have hb := record_appendOfFnOccurrenceEquiv_inl F r scope (argumentSuccessor o)
  have hac : a.constraint.val = o.constraint.val := congrArg OccurrenceRecord.constraint ha
  have haj : a.pos.val = o.pos.val := congrArg OccurrenceRecord.pos ha
  have hbj : b.pos.val = (finRotate _ o.pos).val := congrArg OccurrenceRecord.pos hb
  refine Occurrence.eq_of_positions (hac.trans (congrArg OccurrenceRecord.constraint hb).symm) ?_
  change (finRotate _ a.pos).val = b.pos.val
  rw [val_finRotate, hbj, val_finRotate, haj]
  simp only [hac, List.getElem_append_left o.constraint.isLt]

/-- The appended scope's actual cyclic successor is the positive `finRotate` permutation
on its original argument positions. No condition on repeated variable labels is used. -/
theorem argumentSuccessor_appendOfFnOccurrenceEquiv_inr (F : CSP Rel V) (r : Rel)
    {n : ℕ} (scope : Fin n → V) (j : Fin n) :
    argumentSuccessor (appendOfFnOccurrenceEquiv F r scope (Sum.inr j)) =
      appendOfFnOccurrenceEquiv F r scope (Sum.inr (finRotate n j)) := by
  let a := appendOfFnOccurrenceEquiv F r scope (Sum.inr j)
  let b := appendOfFnOccurrenceEquiv F r scope (Sum.inr (finRotate n j))
  have ha := record_appendOfFnOccurrenceEquiv_inr F r scope j
  have hb := record_appendOfFnOccurrenceEquiv_inr F r scope (finRotate n j)
  have hac : a.constraint.val = F.length := congrArg OccurrenceRecord.constraint ha
  have haj : a.pos.val = j.val := congrArg OccurrenceRecord.pos ha
  have hbj : b.pos.val = (finRotate n j).val := congrArg OccurrenceRecord.pos hb
  refine Occurrence.eq_of_positions (hac.trans (congrArg OccurrenceRecord.constraint hb).symm) ?_
  change (finRotate _ a.pos).val = b.pos.val
  rw [val_finRotate, hbj, val_finRotate, haj]
  simp only [hac, List.getElem_append_right (le_refl F.length), Nat.sub_self,
    List.getElem_cons_zero, List.length_ofFn]

end Cslib.Complexity.CSP
