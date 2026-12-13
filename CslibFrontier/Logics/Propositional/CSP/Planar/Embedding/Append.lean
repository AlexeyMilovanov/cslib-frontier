/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.Occurrence.Positions
import CslibFrontier.Foundations.GroupTheory.Perm.Fin

/-!
# Positional occurrences under body concatenation

Every original constraint and argument position has its own image. The right constraint
block is shifted by the left body length. No occurrence, repeated record or nullary
constraint is discarded. Directed cyclic argument successors retain their source order.
-/

public section

namespace Cslib.Logic.PL.CSP

variable {Rel V : Type}

/-- Place each original occurrence at its exact position in the concatenated bodies. -/
@[expose] def appendOccurrence (F H : CSP Rel V) :
    F.Occurrence ⊕ H.Occurrence → (F ++ H).Occurrence
  | Sum.inl o =>
      ⟨⟨o.constraint.val, List.length_append ▸ Nat.lt_add_right H.length o.constraint.isLt⟩,
        ⟨o.pos.val, (List.getElem_append_left o.constraint.isLt).symm ▸ o.pos.isLt⟩⟩
  | Sum.inr o =>
      ⟨⟨F.length + o.constraint.val,
          List.length_append ▸ Nat.add_lt_add_left o.constraint.isLt F.length⟩,
      ⟨o.pos.val, by
        simpa only [List.getElem_append_right (Nat.le_add_right F.length o.constraint.val),
          Nat.add_sub_cancel_left] using o.pos.isLt⟩⟩

private theorem appendOccurrence_bijective (F H : CSP Rel V) :
    Function.Bijective (appendOccurrence F H) := by
  constructor
  · rintro (a | a) (b | b) he
    · exact congrArg Sum.inl (Occurrence.eq_of_positions
        (congrArg (fun o => o.constraint.val) he) (congrArg (fun o => o.pos.val) he))
    · exact absurd (congrArg (fun o => o.constraint.val) he)
        (Nat.ne_of_lt (a.constraint.isLt.trans_le (Nat.le_add_right _ _)))
    · exact absurd (congrArg (fun o => o.constraint.val) he).symm
        (Nat.ne_of_lt (b.constraint.isLt.trans_le (Nat.le_add_right _ _)))
    · exact congrArg Sum.inr (Occurrence.eq_of_positions
        (Nat.add_left_cancel (congrArg (fun o => o.constraint.val) he))
        (congrArg (fun o => o.pos.val) he))
  · intro o
    by_cases hi : o.constraint.val < F.length
    · let i : Fin F.length := ⟨o.constraint.val, hi⟩
      let j : Fin F[i.val].scope.length := ⟨o.pos.val, by
        simpa only [List.getElem_append_left hi] using o.pos.isLt⟩
      exact ⟨Sum.inl ⟨i, j⟩, Occurrence.eq_of_positions rfl rfl⟩
    · have hbound : o.constraint.val - F.length < H.length := by
        have := o.constraint.isLt
        simp only [List.length_append] at this
        omega
      let i : Fin H.length := ⟨o.constraint.val - F.length, hbound⟩
      let j : Fin H[i.val].scope.length := ⟨o.pos.val, by
        simpa only [List.getElem_append_right (Nat.le_of_not_gt hi)] using o.pos.isLt⟩
      exact ⟨Sum.inr ⟨i, j⟩, Occurrence.eq_of_positions (by
        change F.length + (o.constraint.val - F.length) = o.constraint.val; omega) rfl⟩

/-- The exact complete left-then-right occurrence correspondence, without deduplication. -/
@[expose] noncomputable def appendOccurrenceEquiv (F H : CSP Rel V) :
    F.Occurrence ⊕ H.Occurrence ≃ (F ++ H).Occurrence :=
  Equiv.ofBijective (appendOccurrence F H) (by exact appendOccurrence_bijective F H)

/-- Original left constraint positions and labels are unchanged. -/
theorem record_appendOccurrenceEquiv_inl (F H : CSP Rel V) (o : F.Occurrence) :
    (appendOccurrenceEquiv F H (Sum.inl o)).record = o.record := by
  change ⟨o.constraint.val, o.pos.val, (F ++ H)[o.constraint.val].scope[o.pos.val]⟩ = o.record
  simp only [List.getElem_append_left o.constraint.isLt, Occurrence.record, Occurrence.var]

/-- Original right argument positions and labels are unchanged; constraint positions shift. -/
theorem record_appendOccurrenceEquiv_inr (F H : CSP Rel V) (o : H.Occurrence) :
    (appendOccurrenceEquiv F H (Sum.inr o)).record =
      ⟨F.length + o.constraint.val, o.pos.val, o.var⟩ := by
  change OccurrenceRecord.mk (F.length + o.constraint.val) o.pos.val
    (F ++ H)[F.length + o.constraint.val].scope[o.pos.val] = _
  simp only [List.getElem_append_right (Nat.le_add_right F.length o.constraint.val),
    Nat.add_sub_cancel_left, Occurrence.var]

end Cslib.Logic.PL.CSP

namespace Cslib.Complexity.CSP

open Cslib.Logic.PL Cslib.Logic.PL.CSP

variable {Rel V : Type}

/-- The complete concatenation correspondence preserves each directed source argument cycle. -/
theorem argumentSuccessor_appendOccurrenceEquiv (F H : CSP Rel V)
    (o : F.Occurrence ⊕ H.Occurrence) :
    argumentSuccessor (appendOccurrenceEquiv F H o) = appendOccurrenceEquiv F H
      (Sum.map argumentSuccessor argumentSuccessor o) := by
  cases o with
  | inl o =>
    apply Occurrence.eq_of_positions
    · rfl
    · simp only [argumentSuccessor, appendOccurrenceEquiv, Equiv.ofBijective_apply,
        appendOccurrence, Sum.map_inl, val_finRotate, List.getElem_append_left o.constraint.isLt]
  | inr o =>
    apply Occurrence.eq_of_positions
    · rfl
    · simp only [argumentSuccessor, appendOccurrenceEquiv, Equiv.ofBijective_apply,
        appendOccurrence, Sum.map_inr, val_finRotate,
        List.getElem_append_right (Nat.le_add_right F.length o.constraint.val),
        Nat.add_sub_cancel_left]

end Cslib.Complexity.CSP
