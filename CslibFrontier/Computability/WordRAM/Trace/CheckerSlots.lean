/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CheckerPins

/-!
# Fixed checker input pins and incidence slots

Each checked record has a live tag, eight pinned truth-table bits and three
incidence slots. A signed description precedes the records. The first trailing
tag and all remaining padding bits are false. The template evaluates to the
literal input word of one fixed signed checker.

## Main definitions

* `checkerSlots` gives the template of constants and incidence names.
* `labelledChecks` assigns Boolean values to the named incidences.

## Main results

* `checkerSlots_eval` identifies the filled template with the signed checker input.
* `checkerSlots_length` counts the slots of a fitting batch.
* `exists_checkerSlots_count` gives one program recognizing all fitting labelled batches.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.CheckerPins

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-- The pins of one checker record are its live tag and truth table. Its other three slots
read the named incidences in port order. -/
@[expose] def recordSlots {α : Type*} (k : Kind) (p : Fin 3 → α) : List (Bool ⊕ α) :=
  .inl true :: (List.ofFn (fun j => Sum.inl (vertexTable k.test j)) ++ List.ofFn (Sum.inr ∘ p))

/-- One checker word consists of the pinned program header, its live check records,
one false terminator and enough false pins to fill the requested width. -/
@[expose] def checkerSlots {α : Type*} (program : Desc) (n : ℕ) (vs : List (Kind × (Fin 3 → α))) :
    List (Bool ⊕ α) :=
  let body := (delimit (eDesc program)).map Sum.inl ++ vs.flatMap (fun v => recordSlots v.1 v.2)
  body ++ .inl false :: List.replicate (n - (body.length + 1)) (.inl false)

/-- Literal truth tables and actual incidence labels are the checker's exact record data. -/
@[expose] def labelledChecks {α : Type*} (vs : List (Kind × (Fin 3 → α))) (label : α → Bool) :
    List VertexCheck :=
  vs.map fun v => VertexCheck.ofTable (vertexTable v.1.test) (label ∘ v.2)

private theorem recordSlots_eval {α : Type*} (k : Kind) (p : Fin 3 → α) (label : α → Bool) :
    (recordSlots k p).map (Sum.elim id label) =
      (VertexCheck.ofTable (vertexTable k.test) (label ∘ p)).word := by
  simp only [recordSlots, VertexCheck.word, VertexCheck.ofTable, List.ofFn_fin_append,
    List.map_cons, List.map_append, List.map_ofFn, Function.comp_def, Sum.elim_inl,
    Sum.elim_inr, id_eq]

/-- Evaluating the pinned checker template produces the exact signed checker word. -/
theorem checkerSlots_eval {α : Type*} (program : Desc) (n : ℕ)
    (vs : List (Kind × (Fin 3 → α))) (label : α → Bool) :
    (checkerSlots program n vs).map (Sum.elim id label) =
      vertexWord program n (labelledChecks vs label) := by
  let body := (delimit (eDesc program)).map (Sum.inl : Bool → Bool ⊕ α) ++
    vs.flatMap (fun v => recordSlots v.1 v.2)
  have fill : body.map (Sum.elim id label) =
      delimit (eDesc program) ++ (labelledChecks vs label).flatMap VertexCheck.word := by
    simp [body, List.map_flatMap, labelledChecks, List.flatMap_map, Function.comp_def,
      recordSlots_eval]
  have len := congrArg List.length fill
  rw [List.length_map] at len
  change (body ++ Sum.inl false :: List.replicate (n - (body.length + 1)) (Sum.inl false)).map
    (Sum.elim id label) = _
  rw [List.map_append, fill, len]
  simp only [vertexWord, List.map_cons, List.map_replicate, Sum.elim_inl, id_eq]

/-- A fitting checker batch has exactly one physical input slot per word bit. -/
theorem checkerSlots_length {α : Type*} (program : Desc) (n : ℕ)
    (vs : List (Kind × (Fin 3 → α)))
    (hfit : (delimit (eDesc program)).length + 12 * vs.length + 1 ≤ n) :
    (checkerSlots program n vs).length = n := by
  let label : α → Bool := fun _ => false
  have h := congrArg List.length (checkerSlots_eval program n vs label)
  rw [List.length_map, vertexWord_length] at h
  · exact h
  · simpa [labelledChecks] using hfit

/-- A fixed signed checker evaluates each fitting literal pin and incidence template. -/
theorem exists_checkerSlots_count :
    ∃ program : Desc, Signed.valid program ∧
      ∀ {α : Type*} (n : ℕ) (vs : List (Kind × (Fin 3 → α)))
      (label : α → Bool),
        (delimit (eDesc program)).length + 12 * vs.length + 1 ≤ n →
      (checkerSlots program n vs).length = n ∧
        Signed.universalCount ((checkerSlots program n vs).map (Sum.elim id label)) =
          if vs.all (fun v => v.1.test (label ∘ v.2)) then 1 else 0 := by
  obtain ⟨program, valid, hc⟩ := exists_vertexWord_count
  refine ⟨program, valid, fun {_} n vs label hfit =>
    ⟨checkerSlots_length program n vs hfit, ?_⟩⟩
  rw [checkerSlots_eval, (hc n (labelledChecks vs label) (by
    simpa [labelledChecks] using hfit)).2]
  simp only [labelledChecks, List.all_map, Function.comp_def, VertexCheck.accepts_of_predicate]

end Cslib.WordRAM.RegisterTrace.Jobs.CheckerPins
