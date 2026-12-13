/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Lean.EdgeCSP.Forest.Search
import CslibFrontier.Algorithms.Lean.EdgeCSP.Forest.Invariant
import CslibFrontier.Algorithms.Lean.EdgeCSP.Forest.Ancestry
import CslibFrontier.Algorithms.Lean.EdgeCSP.Forest.Frontier
import CslibFrontier.Algorithms.Lean.EdgeCSP.Forest.BlossomData
import Mathlib.Tactic.FinCases
import CslibFrontier.Algorithms.Lean.EdgeCSP.Forest.Blossom
import CslibFrontier.Algorithms.Lean.EdgeCSP.Forest.Optimality
import CslibFrontier.Foundations.Data.BitString.DeltaMatroid.ExchangeBound
import CslibFrontier.Algorithms.Lean.EdgeCSP.Forest.Terminal
import CslibFrontier.Algorithms.Lean.EdgeCSP.Blossom.Reference
import CslibFrontier.Algorithms.Lean.EdgeCSP.Blossom.Size
import CslibFrontier.Algorithms.Lean.EdgeCSP.Blossom.Optimality
import CslibFrontier.Logics.Propositional.CSP.Table.DeltaMatroid

/-!
# Edge-CSP forest and blossom tests

Consolidated tests for edge-CSP alternating forests, forest events, optimality,
terminal cases, and blossom contraction, copies, and lifting.
-/

/-! ## Executable forest runs, actual cycles, repeated original constraints and sparse labels. -/
namespace CslibFrontierTests.EdgeCSPForest

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Logic.PL.CSP.Forest
open Cslib.Logic.PL.CSP.DAG

-- Equality depends on positional ports, not equality of relation symbols or variable names.
private abbrev opaqueNames : CSP (ℕ → Bool) (ℕ → Bool) :=
  [⟨fun _ => false, [fun _ => false, fun _ => true]⟩]
private abbrev opaquePort (j : Fin 2) : opaqueNames.Occurrence := ⟨0, j⟩

example : (⟨opaquePort 0, [opaquePort 1]⟩ : Expansion opaqueNames) =
    ⟨opaquePort 0, [opaquePort 1]⟩ := by decide
example : (⟨opaquePort 0, []⟩ : Expansion opaqueNames) ≠ ⟨opaquePort 1, []⟩ := by decide
example : (ScanResult.continued [opaquePort 0]) ≠
    ScanResult.meeting [] (opaquePort 1) := by decide

private abbrev opaqueRelations : CSP (ℕ → Bool) ℕ := [⟨fun _ => false, [0, 1]⟩]
private abbrev opaqueRelationPort (j : Fin 2) : opaqueRelations.Occurrence := ⟨0, j⟩
private abbrev opaqueMeeting : Meeting opaqueRelations :=
  ⟨[0], [], ⟨opaqueRelationPort 0, []⟩, opaqueRelationPort 1⟩

example : opaqueMeeting = opaqueMeeting := by decide
example : Result.augment opaqueMeeting ≠ Result.blossom opaqueMeeting := by decide

private def binarySem (odd : Bool) : List Bool → Bool
  | [a, b] => if odd then a != b else a == b
  | _ => false

private abbrev augmentInstance : CSP Bool ℕ :=
  [⟨false, [2 ^ 100, 2 ^ 200]⟩, ⟨false, [2 ^ 100, 2 ^ 200]⟩]

private def augmentLabels : augmentInstance.OccurrenceLabeling Bool :=
  fun o => o.constraint.val == 1

example : EdgeInstance augmentInstance := by unfold EdgeInstance; decide
example : ValidLabeling binarySem augmentLabels := by unfold ValidLabeling; decide
example : roots augmentLabels = [2 ^ 100, 2 ^ 200] := by decide

-- Sparse binary variable names have no influence on the clock or scan range.
example : (match search binarySem augmentLabels with
    | .augment m => decide (m.left.walk.start = 2 ^ 100 ∧ m.right.walk.start = 2 ^ 200 ∧
        m.walk.steps.length = 1 ∧ m.ancestor? = none)
    | _ => false) = true := by
  decide +kernel

example : (match search binarySem augmentLabels with
    | .augment m => decide (ValidLabeling binarySem (m.walk.flip augmentLabels) ∧
        (defects (m.walk.flip augmentLabels)).card = 0)
    | _ => false) = true := by
  decide +kernel

private abbrev triangle : CSP Bool ℕ :=
  [⟨true, [0, 1]⟩, ⟨false, [1, 2]⟩, ⟨false, [2, 0]⟩]

private def triangleLabels : triangle.OccurrenceLabeling Bool :=
  fun o => o.constraint.val == 0 && o.pos.val == 0

example : EdgeInstance triangle := by unfold EdgeInstance; decide
example : ValidLabeling binarySem triangleLabels := by unfold ValidLabeling; decide

-- A variable LCA produces the actual three-step cycle with no preparatory flip.
example : (match search binarySem triangleLabels with
    | .blossom m => match m.blossomData with
      | some b => decide (b.ancestor = .inl 0 ∧ b.prepare.steps = [] ∧
          b.cycle.start = 0 ∧ b.cycle.finish = 0 ∧ b.cycle.steps.length = 3 ∧
          b.times = [0, 1, 2] ∧ b.pivot = 3)
      | none => false
    | _ => false) = true := by
  decide +kernel

private def starSem (r : Fin 3) : List Bool → Bool
  | [a, b, c] => r == 0 &&
      ([[false, false, false], [true, true, false], [true, false, true]].contains [a, b, c])
  | [a, b] => r == 1 && a == b
  | [a] => r == 2 && a
  | _ => false

private abbrev star : CSP (Fin 3) ℕ := [⟨0, [0, 1, 2]⟩, ⟨1, [1, 2]⟩, ⟨2, [0]⟩]
private def starLabels : star.OccurrenceLabeling Bool := fun o => o.constraint.val == 2

example : EdgeInstance star := by unfold EdgeInstance; decide
example : ValidLabeling starSem starLabels := by unfold ValidLabeling; decide

-- The common copied constraint is included in the preparatory flip, and the cycle's final
-- step joins its two actual child ports.
example : (match search starSem starLabels with
    | .blossom m => match m.blossomData with
      | some b => decide (b.ancestor = .inr ⟨0, 0⟩ ∧ b.prepare.steps.length = 1 ∧
          b.cycle.start = 1 ∧ b.cycle.finish = 1 ∧ b.cycle.steps.length = 2 ∧
          b.times = [1, 0] ∧ b.leftPort.isSome ∧ b.rightPort.isSome)
      | none => false
    | _ => false) = true := by
  decide +kernel

example : (match search starSem starLabels with
    | .blossom m => match m.blossomData with
      | some b => decide (ValidLabeling starSem (b.prepare.flip starLabels) ∧
          Inconsistent (b.prepare.flip starLabels) b.cycle.start)
      | none => false
    | _ => false) = true := by
  decide +kernel

private def repeatedSem (r : Fin 4) : List Bool → Bool
  | [a, b, c, d] => r == 0 && a == b && c == d
  | [a, b] => r == 1 && a == b
  | [a] => if r == 2 then a else r == 3 && !a
  | _ => false

private abbrev repeated : CSP (Fin 4) ℕ :=
  [⟨0, [0, 1, 2, 3]⟩, ⟨1, [1, 2]⟩, ⟨2, [0]⟩, ⟨3, [3]⟩]
private def repeatedLabels : repeated.OccurrenceLabeling Bool := fun o => o.constraint.val == 2

private theorem repeated_edge : EdgeInstance repeated := by unfold EdgeInstance; decide
private theorem repeated_valid : ValidLabeling repeatedSem repeatedLabels := by
  unfold ValidLabeling
  decide

private theorem repeated_even : EdgeInstance.EvenConstraints repeatedSem repeated := by
  intro i
  fin_cases i <;> exact {
    isDeltaMatroid := { nonempty := by change ∃ t, _; decide, exchange := by decide }
    parity_eq := by decide }

-- The same original constraint is genuinely expanded at times zero and two. Copy nodes
-- remain distinct. One isolated inconsistency is not mistaken for an augmentation.
example : (match search repeatedSem repeatedLabels with
    | .exhausted es => decide (es.length = 5 ∧ es.used.length = 8 ∧
        ((es.arcs.filter fun a => a.occurrence.constraint.val == 0).map
          Arc.time).eraseDups = [2, 0])
    | _ => false) = true := by
  decide +kernel

-- Every completed DAG invariant, including the cross-copy no-shortcut condition, comes from
-- the fresh executable run rather than a hand-constructed graph hypothesis.
example : (search repeatedSem repeatedLabels).Logs
    (fun es => (es.toDAG (roots repeatedLabels)).IsFDAG repeatedSem repeatedLabels) :=
  search_completed_isFDAG _ _ repeated_edge repeated_valid

-- Source 4b ignores timestamp differences at the same ORIGINAL constraint.
private abbrev ra (j : Fin 4) : repeated.Occurrence := ⟨0, j⟩
private abbrev old : Log repeated := [⟨ra 0, [ra 1]⟩]
example : old.SameParent 1 0 := by decide
example : scan [0] old (ra 2) [] [ra 1] = .continued [] := by decide
example : ¬ old.SameParent 1 1 := by decide

private abbrev repeatedLog : Log repeated :=
  [⟨⟨⟨3, by decide⟩, ⟨0, by decide⟩⟩, []⟩,
    ⟨⟨⟨2, by decide⟩, ⟨0, by decide⟩⟩, []⟩, ⟨ra 2, [ra 3]⟩,
    ⟨⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩, [⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩]⟩,
    ⟨ra 0, [ra 1]⟩]

private theorem repeated_run : search repeatedSem repeatedLabels = .exhausted repeatedLog := by
  decide +kernel

example : ∀ o : repeated.Occurrence,
    repeatedLog.Visited (roots repeatedLabels) o.var → o ∈ repeatedLog.used :=
  search_exhausted_frontier repeatedSem repeatedLabels repeated_run

private theorem repeated_grown : Grown repeatedSem repeatedLabels (roots repeatedLabels)
    repeatedLog := by
  simpa only [repeated_run, Result.Logs] using search_grown repeatedSem repeatedLabels repeated_edge

-- The actual parent path to variable three revisits constraint zero at another timestamp.
example : (repeatedLog.ancestry 3).walk.steps.length = 3 ∧
    (repeatedLog.ancestry 3).times = [0, 1, 2] := by decide

example (n : ℕ) : ValidLabeling repeatedSem
    (((repeatedLog.ancestry 3).walk.take n).flip repeatedLabels) :=
  repeated_grown.ancestry_valid_take repeated_edge repeated_valid repeated_even (by decide) n

-- Positional reuse and a feasible cross-copy shortcut are rejected as distinct failures.
example : ¬ Grown repeatedSem repeatedLabels [0] ([⟨ra 0, []⟩, ⟨ra 0, [ra 1]⟩] : Log repeated) := by
  intro hg
  have hn := hg.used_nodup
  have hbad : ¬ (Log.used ([⟨ra 0, []⟩, ⟨ra 0, [ra 1]⟩] : Log repeated)).Nodup := by decide
  exact hbad hn

private abbrev sp (j : Fin 3) : star.Occurrence := ⟨0, j⟩
private abbrev shortcut : Log star := [⟨sp 2, []⟩, ⟨sp 0, [sp 1]⟩]

example : ¬ (shortcut.toDAG [0]).IsFDAG starSem starLabels := by
  intro h
  have hn := h.noShortcut (⟨sp 0, 0, true⟩ : Arc star) (by decide)
    (⟨sp 2, 1, true⟩ : Arc star) (by decide) rfl rfl (by decide)
  apply hn
  unfold ValidLabeling
  decide

private def pruneSem (r : Bool) : List Bool → Bool
  | [a, b, c] => !r &&
      ([[false, false, false], [true, true, false], [true, false, true]].contains [a, b, c])
  | [a] => a == r
  | _ => false

private abbrev pruneInstance : CSP Bool ℕ :=
  [⟨false, [0, 1, 2]⟩, ⟨true, [0]⟩, ⟨false, [1]⟩, ⟨true, [2]⟩]
private def pruneLabels : pruneInstance.OccurrenceLabeling Bool :=
  fun o => o.constraint.val == 1 || o.constraint.val == 3
private abbrev pp (j : Fin 3) : pruneInstance.Occurrence := ⟨0, j⟩

example : EdgeInstance pruneInstance := by unfold EdgeInstance; decide
example : ValidLabeling pruneSem pruneLabels := by unfold ValidLabeling; decide

-- The terminal star copy has already acquired child one before meeting root two. The
-- moreover graph must remove that child: its exchange with the second input would be 011.
example : (match search pruneSem pruneLabels with
    | .augment m => decide (m.current.outputs = [pp 1] ∧
        (m.toDAG.arcs.filter fun a => a.copy == m.copy && !a.incoming).card = 1 ∧
        (m.prunedDAG.arcs.filter fun a => a.copy == m.copy && !a.incoming).card = 0)
    | _ => false) = true := by
  decide +kernel

example : ¬ ValidLabeling pruneSem (pairFlip pruneLabels (pp 2) (pp 1)) := by
  unfold ValidLabeling
  decide

-- An input incidence at an undiscovered variable is not a permitted frontier choice.
example : ¬ Grown repeatedSem repeatedLabels [0] ([⟨ra 2, []⟩] : Log repeated) := by
  intro hg
  cases hg with
  | cons _ hv => exact (by decide : ¬ Log.Visited [0] ([] : Log repeated) (ra 2).var) hv

-- An empty input has no roots and no expansions, even with an evaluator rejecting nullary
-- constraints. Validity is a separate hypothesis of the correctness theorem.
example : (match search (fun (_ : Unit) (_ : List Bool) => false)
      (F := ([] : CSP Unit ℕ)) (fun _ => false) with
    | .exhausted es => decide (es = [])
    | _ => false) = true := by
  decide +kernel

private abbrev rejected : CSP Unit ℕ := [⟨(), []⟩]
example : ¬ ValidLabeling (fun _ _ => false) (F := rejected) (fun _ => false) := by
  unfold ValidLabeling
  decide

end CslibFrontierTests.EdgeCSPForest

/-! ## Actual returned events: odd parity, both LCAs, nonempty preparation and repeated copies. -/
namespace CslibFrontierTests.EdgeCSPForestEvents

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Logic.PL.CSP.Forest
open Cslib.Logic.PL.CSP.DAG

private def binarySem (odd : Bool) : List Bool → Bool
  | [a, b] => if odd then a != b else a == b
  | _ => false

private abbrev wide : CSP Bool ℕ :=
  [⟨false, [2 ^ 100, 2 ^ 200]⟩, ⟨false, [2 ^ 100, 2 ^ 200]⟩]
private def wideLabels : wide.OccurrenceLabeling Bool := fun o => o.constraint.val == 1
private abbrev widePort (j : Fin 2) : wide.Occurrence := ⟨0, j⟩
private def wideMeeting : Meeting wide :=
  ⟨[2 ^ 100, 2 ^ 200], [], ⟨widePort 0, []⟩, widePort 1⟩
private theorem wide_edge : EdgeInstance wide := by unfold EdgeInstance; decide
private theorem wide_valid : ValidLabeling binarySem wideLabels := by unfold ValidLabeling; decide
private theorem wide_even : EdgeInstance.EvenConstraints binarySem wide := by
  intro i
  fin_cases i <;> exact {
    isDeltaMatroid := { nonempty := by change ∃ t, _; decide, exchange := by decide }
    parity_eq := by decide }
private theorem wide_run : search binarySem wideLabels = .augment wideMeeting := by
  decide +kernel

-- Neither endpoint label contributes to a variable-universe scan or termination bound.
example : ValidLabeling binarySem (wideMeeting.walk.flip wideLabels) ∧
    (defects (wideMeeting.walk.flip wideLabels)).card = 0 := by
  have hh := search_augment_correct binarySem wideLabels wide_edge wide_valid wide_even wide_run
  refine ⟨hh.2.1, ?_⟩
  have hc : (defects wideLabels).card = 2 := by decide
  omega

private abbrev triangle : CSP Bool ℕ :=
  [⟨true, [0, 1]⟩, ⟨false, [1, 2]⟩, ⟨false, [2, 0]⟩]
private def triangleLabels : triangle.OccurrenceLabeling Bool :=
  fun o => o.constraint.val == 0 && o.pos.val == 0
private abbrev tp (i : Fin 3) (j : Fin 2) : triangle.Occurrence :=
  ⟨i, ⟨j.val, by fin_cases i <;> exact j.isLt⟩⟩
private def triangleMeeting : Meeting triangle :=
  ⟨[0], [⟨tp 1 0, [tp 1 1]⟩, ⟨tp 0 0, [tp 0 1]⟩], ⟨tp 2 0, []⟩, tp 2 1⟩
private def triangleData : BlossomData triangle :=
  ⟨.inl 0, ⟨0, []⟩, triangleMeeting.walk, [0, 1, 2], 3, none, none⟩
private theorem triangle_edge : EdgeInstance triangle := by unfold EdgeInstance; decide
private theorem triangle_valid : ValidLabeling binarySem triangleLabels := by
  unfold ValidLabeling
  decide
private theorem triangle_even : EdgeInstance.EvenConstraints binarySem triangle := by
  intro i
  fin_cases i <;> exact {
    isDeltaMatroid := { nonempty := by change ∃ t, _; decide, exchange := by decide }
    parity_eq := by decide }
private theorem triangle_run : search binarySem triangleLabels = .blossom triangleMeeting := by
  decide +kernel
private theorem triangle_data : triangleMeeting.blossomData = some triangleData := by
  rfl

example : (triangleMeeting.left.walk.take
    ((triangleMeeting.commonNodes.length - 1) / 2)).steps = [] := by
  have ht := search_trace binarySem triangleLabels triangle_edge
  rw [triangle_run] at ht
  exact ht.variable_prepare_empty triangle_edge triangle_valid (v := 0) (by decide)

example : triangleData.cycle.IsBlossom binarySem (triangleData.prepare.flip triangleLabels) ∧
    ValidLabeling binarySem (triangleData.prepare.flip triangleLabels) ∧
    (defects (triangleData.prepare.flip triangleLabels)).card = (defects triangleLabels).card := by
  obtain ⟨b, hb, hc, hv, hn⟩ := search_blossom_correct binarySem triangleLabels
    triangle_edge triangle_valid triangle_even triangle_run
  cases Option.some.inj (hb.symm.trans triangle_data)
  exact ⟨hc, hv, hn⟩

-- The first relation has odd common parity; the source does not require even-weight tuples.
example : binarySem true [true, false] = true ∧ binarySem true [false, false] = false := by decide

private def starSem (r : Fin 3) : List Bool → Bool
  | [a, b, c] => r == 0 &&
      ([[false, false, false], [true, true, false], [true, false, true]].contains [a, b, c])
  | [a, b] => r == 1 && a == b
  | [a] => r == 2 && a
  | _ => false
private abbrev star : CSP (Fin 3) ℕ := [⟨0, [0, 1, 2]⟩, ⟨1, [1, 2]⟩, ⟨2, [0]⟩]
private def starLabels : star.OccurrenceLabeling Bool := fun o => o.constraint.val == 2
private abbrev sp (j : Fin 3) : star.Occurrence := ⟨0, j⟩
private abbrev sb (j : Fin 2) : star.Occurrence := ⟨1, j⟩
private def starMeeting : Meeting star := ⟨[0], [⟨sp 0, [sp 1, sp 2]⟩], ⟨sb 0, []⟩, sb 1⟩
private def starData : BlossomData star :=
  ⟨.inr ⟨0, 0⟩, ⟨0, [(sp 0, sp 1)]⟩, ⟨1, [(sb 0, sb 1), (sp 2, sp 1)]⟩,
    [1, 0], 1, some (sp 1), some (sp 2)⟩
private theorem star_edge : EdgeInstance star := by unfold EdgeInstance; decide
private theorem star_valid : ValidLabeling starSem starLabels := by unfold ValidLabeling; decide
private theorem star_even : EdgeInstance.EvenConstraints starSem star := by
  intro i
  fin_cases i <;> exact {
    isDeltaMatroid := { nonempty := by change ∃ t, _; decide, exchange := by decide }
    parity_eq := by decide }
private theorem star_run : search starSem starLabels = .blossom starMeeting := by decide +kernel
private theorem star_data : starMeeting.blossomData = some starData := by rfl

-- This test requires the complete prepared f-DAG, including feasibility after the
-- final child-port pair. Merely closing the cycle or validating its final flip is insufficient.
example : (blossomDAG starData.cycle starData.times starData.pivot).IsFDAG starSem
    (starData.prepare.flip starLabels) := by
  have ht := search_trace starSem starLabels star_edge
  rw [star_run] at ht
  exact ht.blossom_isFDAG star_edge star_valid star_even star_data

example : starData.cycle.IsBlossom starSem (starData.prepare.flip starLabels) ∧
    Inconsistent (starData.prepare.flip starLabels) 1 := by
  obtain ⟨b, hb, hc, _, _⟩ := search_blossom_correct starSem starLabels
    star_edge star_valid star_even star_run
  cases Option.some.inj (hb.symm.trans star_data)
  exact ⟨hc, hc.2.2.2.1⟩

private abbrev extended : CSP (Fin 3) ℕ :=
  [⟨1, [3, 0]⟩, ⟨0, [0, 1, 2]⟩, ⟨1, [1, 2]⟩, ⟨2, [3]⟩]
private def extendedLabels : extended.OccurrenceLabeling Bool := fun o => o.constraint.val == 3
private abbrev ep0 (j : Fin 2) : extended.Occurrence := ⟨0, j⟩
private abbrev ep1 (j : Fin 3) : extended.Occurrence := ⟨1, j⟩
private abbrev ep2 (j : Fin 2) : extended.Occurrence := ⟨2, j⟩
private def extendedMeeting : Meeting extended :=
  ⟨[3], [⟨ep1 0, [ep1 1, ep1 2]⟩, ⟨ep0 0, [ep0 1]⟩], ⟨ep2 0, []⟩, ep2 1⟩
private def extendedData : BlossomData extended :=
  ⟨.inr ⟨1, 1⟩, ⟨3, [(ep0 0, ep0 1), (ep1 0, ep1 1)]⟩,
    ⟨1, [(ep2 0, ep2 1), (ep1 2, ep1 1)]⟩, [2, 1], 1, some (ep1 1), some (ep1 2)⟩
private theorem extended_edge : EdgeInstance extended := by unfold EdgeInstance; decide
private theorem extended_valid : ValidLabeling starSem extendedLabels := by
  unfold ValidLabeling
  decide
private theorem extended_even : EdgeInstance.EvenConstraints starSem extended := by
  intro i
  fin_cases i <;> exact {
    isDeltaMatroid := { nonempty := by change ∃ t, _; decide, exchange := by decide }
    parity_eq := by decide }
private theorem extended_run : search starSem extendedLabels = .blossom extendedMeeting := by
  decide +kernel
private theorem extended_data : extendedMeeting.blossomData = some extendedData := by rfl

-- The root path contains a step before the LCA step; preparation must flip both.
example : extendedData.prepare.steps.length = 2 ∧
    extendedData.cycle.IsBlossom starSem (extendedData.prepare.flip extendedLabels) ∧
    ValidLabeling starSem (extendedData.prepare.flip extendedLabels) ∧
    (defects (extendedData.prepare.flip extendedLabels)).card = (defects extendedLabels).card := by
  obtain ⟨b, hb, hc, hv, hn⟩ := search_blossom_correct starSem extendedLabels
    extended_edge extended_valid extended_even extended_run
  cases Option.some.inj (hb.symm.trans extended_data)
  exact ⟨rfl, hc, hv, hn⟩

private def repeatedSem (r : Fin 4) : List Bool → Bool
  | [a, b, c, d] => r == 0 && a == b && c == d
  | [a, b] => r == 1 && a == b
  | [a] => (r == 2 || r == 3) && a
  | _ => false
private abbrev repeated : CSP (Fin 4) ℕ :=
  [⟨0, [0, 1, 2, 3]⟩, ⟨1, [1, 2]⟩, ⟨2, [0]⟩, ⟨3, [3]⟩]
private def repeatedLabels : repeated.OccurrenceLabeling Bool :=
  fun o => o.constraint.val == 2 || o.constraint.val == 3
private abbrev rp0 (j : Fin 4) : repeated.Occurrence := ⟨0, j⟩
private abbrev rp1 (j : Fin 2) : repeated.Occurrence := ⟨1, j⟩
private def repeatedMeeting : Meeting repeated :=
  ⟨[0, 3], [⟨rp0 3, [rp0 2]⟩, ⟨rp0 0, [rp0 1]⟩], ⟨rp1 0, []⟩, rp1 1⟩
private theorem repeated_edge : EdgeInstance repeated := by unfold EdgeInstance; decide
private theorem repeated_valid : ValidLabeling repeatedSem repeatedLabels := by
  unfold ValidLabeling
  decide
private theorem repeated_even : EdgeInstance.EvenConstraints repeatedSem repeated := by
  intro i
  fin_cases i <;> exact {
    isDeltaMatroid := { nonempty := by change ∃ t, _; decide, exchange := by decide }
    parity_eq := by decide }
private theorem repeated_run : search repeatedSem repeatedLabels = .augment repeatedMeeting := by
  decide +kernel

-- Original constraint zero occurs twice on the returned path, at times zero and one.
-- These copies must remain distinct for Corollary 36 and the no-shortcut conditions.
example : repeatedMeeting.walk.steps.map (fun s => s.1.constraint.val) = [0, 1, 0] ∧
    repeatedMeeting.left.times = [0] ∧ repeatedMeeting.right.times = [1] ∧
    repeatedMeeting.copy = ⟨1, 2⟩ := by decide

example : repeatedMeeting.walk.IsAugmenting repeatedSem repeatedLabels ∧
    ValidLabeling repeatedSem (repeatedMeeting.walk.flip repeatedLabels) ∧
    (defects (repeatedMeeting.walk.flip repeatedLabels)).card = 0 := by
  have hh := search_augment_correct repeatedSem repeatedLabels
    repeated_edge repeated_valid repeated_even repeated_run
  refine ⟨hh.1, hh.2.1, ?_⟩
  have hc : (defects repeatedLabels).card = 2 := by decide
  omega

end CslibFrontierTests.EdgeCSPForestEvents

/-! ## Fresh exhausted-search optimality, including obstructed reachability and sparse names. -/
namespace CslibFrontierTests.EdgeCSPForestOptimality

open Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.CSP
open Cslib.Logic.PL.CSP.Forest Finset

private def tableSem (r : List (List Bool)) (x : List Bool) : Bool := r.contains x

-- The feasible-pair graph at 000 is the connected path 0--1--2. The pinned tuple 101 is
-- nevertheless infeasible: reaching a coordinate is insufficient for augmentation.
private abbrev pathInstance : CSP (List (List Bool)) ℕ :=
  [⟨[[false, false, false], [true, true, false], [false, true, true]],
      [2 ^ 100, 2 ^ 200, 2 ^ 250]⟩,
    ⟨[[true]], [2 ^ 100]⟩, ⟨[[false]], [2 ^ 200]⟩, ⟨[[true]], [2 ^ 250]⟩]

private def pathLabels : pathInstance.OccurrenceLabeling Bool :=
  fun o => o.constraint.val == 1 || o.constraint.val == 3

private theorem path_edge : EdgeInstance pathInstance := by unfold EdgeInstance; decide
private theorem path_valid : ValidLabeling tableSem pathLabels := by
  unfold ValidLabeling
  decide

private theorem path_even : EdgeInstance.EvenConstraints tableSem pathInstance := by
  intro i
  fin_cases i
  all_goals
    constructor
    · constructor <;> simp only [Set.Nonempty, Set.mem_ofPred_eq] <;> decide
    · simp only [Set.mem_ofPred_eq]
      decide

private def pathLog : Log pathInstance :=
  match search tableSem pathLabels with
  | .exhausted es => es
  | _ => []

private theorem path_exhausted : search tableSem pathLabels = .exhausted pathLog := by
  decide +kernel

example : (defects pathLabels).card = 2 := by decide
example : pathLog.used.length = 6 ∧ pathLog.outgoing.length = 1 := by decide +kernel
example : IsOptimalLabeling tableSem pathLabels :=
  search_exhausted_isOptimalLabeling tableSem pathLabels path_edge path_valid path_even
    path_exhausted

-- Both nontrivial feasible moves enter the middle coordinate; the counting lemma does not
-- confuse their connected pair graph with arbitrary feasible simultaneous changes.
private abbrev pathRelation : Set (Fin 3 → Bool) :=
  {x | tableSem [[false, false, false], [true, true, false], [false, true, true]]
    (List.ofFn x) = true}

example : flipOn {0, 1} (fun _ => false) ∈ pathRelation ∧
    flipOn {1, 2} (fun _ => false) ∈ pathRelation ∧
    flipOn {0, 2} (fun _ => false) ∉ pathRelation := by decide

example {y : Fin 3 → Bool} (hy : y ∈ pathRelation) :
    (({0, 2} : Finset (Fin 3)).filter fun i => (false : Bool) ≠ y i).card ≤
      (({1} : Finset (Fin 3)).filter fun i => (false : Bool) ≠ y i).card := by
  have he : IsEvenDeltaMatroid pathRelation := path_even 0
  exact he.card_disagree_le (by decide) hy _ _ (by decide) (by decide)

-- Odd local parity is permitted: the binary relation has tuples 10 and 01, whereas both
-- unary endpoints are pinned to zero. One defect is unavoidable.
private abbrev oddInstance : CSP (List (List Bool)) ℕ :=
  [⟨[[true, false], [false, true]], [7, 2 ^ 240]⟩,
    ⟨[[false]], [7]⟩, ⟨[[false]], [2 ^ 240]⟩]

private def oddLabels : oddInstance.OccurrenceLabeling Bool :=
  fun o => o.constraint.val == 0 && o.pos.val == 0

private theorem odd_edge : EdgeInstance oddInstance := by unfold EdgeInstance; decide
private theorem odd_valid : ValidLabeling tableSem oddLabels := by
  unfold ValidLabeling
  decide

private theorem odd_even : EdgeInstance.EvenConstraints tableSem oddInstance := by
  intro i
  fin_cases i
  all_goals
    constructor
    · constructor <;> simp only [Set.Nonempty, Set.mem_ofPred_eq] <;> decide
    · simp only [Set.mem_ofPred_eq]
      decide

private def oddLog : Log oddInstance :=
  match search tableSem oddLabels with
  | .exhausted es => es
  | _ => []

example : (defects oddLabels).card = 1 := by decide
example : IsOptimalLabeling tableSem oddLabels := by
  apply search_exhausted_isOptimalLabeling tableSem oddLabels odd_edge odd_valid odd_even
    (es := oddLog)
  decide +kernel

private abbrev emptyInstance : CSP Unit ℕ := []

example : IsOptimalLabeling (fun _ _ => false)
    (F := emptyInstance) (fun _ => false) := by
  apply search_exhausted_isOptimalLabeling (es := [])
  · intro o
    exact Fin.elim0 o.constraint
  · intro i
    exact Fin.elim0 i
  · intro i
    exact Fin.elim0 i
  · decide +kernel

-- Fresh search can exhaust even when its base labeling violates a nullary constraint.
-- This prevents dropping validity from the optimality endpoint.
private abbrev rejected : CSP Unit ℕ := [⟨(), []⟩]

example : search (fun _ _ => false) (F := rejected) (fun _ => false) = .exhausted [] := by
  decide +kernel

example : ¬ IsOptimalLabeling (fun _ _ => false) (F := rejected) (fun _ => false) := by
  intro h
  have hv := h.1 (0 : Fin rejected.length)
  contradiction

end CslibFrontierTests.EdgeCSPForestOptimality

/-! ## Lemma 34 on real partial scans and the terminal star that must lose all its children. -/
namespace CslibFrontierTests.EdgeCSPForestTerminal

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Logic.PL.CSP.Forest
open Cslib.Logic.PL.CSP.DAG

private def sem (r : Bool) : List Bool → Bool
  | [a, b, c] => !r &&
      ([[false, false, false], [true, true, false], [true, false, true]].contains [a, b, c])
  | [a] => a == r
  | _ => false

private abbrev star : CSP Bool ℕ :=
  [⟨false, [0, 1, 2]⟩, ⟨true, [0]⟩, ⟨false, [1]⟩, ⟨true, [2]⟩]

private def labels : star.OccurrenceLabeling Bool :=
  fun o => o.constraint.val == 1 || o.constraint.val == 3

private abbrev port (j : Fin 3) : star.Occurrence := ⟨0, j⟩

private theorem edge : EdgeInstance star := by unfold EdgeInstance; decide
private theorem valid : ValidLabeling sem labels := by unfold ValidLabeling; decide

private def terminal : Meeting star :=
  ⟨[0, 2], [], ⟨port 0, [port 1]⟩, port 2⟩

private theorem actual : search sem labels = .augment terminal := by decide +kernel

-- The first expansion stops after inserting child one and meeting root two, at timestamp zero.
example : terminal.current.outputs = [port 1] ∧ terminal.copy.time = 0 := by decide

example : terminal.toDAG.IsFDAG sem labels ∧ terminal.prunedDAG.IsFDAG sem labels := by
  have hh := search_terminal_isFDAG sem labels edge valid
  simpa only [actual, Result.Events] using hh

-- Child one is isolated after pruning, rather than being deleted from the variable support.
example : 1 ∈ terminal.prunedDAG.vars ∧
    ∀ a ∈ terminal.prunedDAG.arcs, a.occurrence.var ≠ 1 := by decide

-- Keeping that child's outgoing arc would require the infeasible tuple 011.
example : ¬ ValidLabeling sem (pairFlip labels (port 2) (port 1)) := by
  unfold ValidLabeling
  decide

-- Every prefix of the actual feasible-partner list, including the empty partial expansion,
-- satisfies all six conditions. No even-delta-matroid premise is supplied here.
example (n : ℕ) :
    (Log.toDAG (roots labels)
      [⟨port 0, (scan (roots labels) [] (port 0) []
        ((partners sem labels (port 0)).take n)).outputs⟩]).IsFDAG sem labels := by
  apply scan_isFDAG edge valid Grown.nil (by decide) (by decide)
  exact fun _ hm => List.mem_of_mem_take hm

-- The terminal graph contains exactly two incoming ports and no outgoing port at the copy.
example : terminal.prunedDAG.arcs =
    {⟨port 2, 0, true⟩, ⟨port 0, 0, true⟩} := by decide

end CslibFrontierTests.EdgeCSPForestTerminal

/-! ## Whole-instance contraction on actual fresh-search events, with sparse binary names, -/
namespace CslibFrontierTests.EdgeCSPBlossomContraction

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Logic.PL.CSP.Forest
open Cslib.Logic.PL.CSP.Blossom

private def starTable : Table :=
  ⟨3, [[false, false, false], [true, true, false], [true, false, true]]⟩
private def equalTable : Table := ⟨2, [[false, false], [true, true]]⟩
private def trueTable : Table := ⟨1, [[true]]⟩
private def oddTable : Table := ⟨2, [[false, true], [true, false]]⟩
private def falseTable : Table := ⟨1, [[false]]⟩
private abbrev x₀ : ℕ := 2 ^ 100
private abbrev x₁ : ℕ := 2 ^ 200
private abbrev x₂ : ℕ := 2 ^ 250
private abbrev star : CSP Table ℕ :=
  [⟨starTable, [x₀, x₁, x₂]⟩, ⟨equalTable, [x₁, x₂]⟩, ⟨trueTable, [x₀]⟩]
private def initial : OccurrenceLabeling star Bool := fun o => o.constraint.val == 2
private abbrev sp (j : Fin 3) : Occurrence star := ⟨0, j⟩
private abbrev dp (j : Fin 2) : Occurrence star := ⟨1, j⟩
private def meeting : Meeting star :=
  ⟨[x₀], [⟨sp 0, [sp 1, sp 2]⟩], ⟨dp 0, []⟩, dp 1⟩
private def data : BlossomData star :=
  ⟨.inr ⟨0, 0⟩, ⟨x₀, [(sp 0, sp 1)]⟩,
    ⟨x₁, [(dp 0, dp 1), (sp 2, sp 1)]⟩, [1, 0], 1, some (sp 1), some (sp 2)⟩
private def prepared : OccurrenceLabeling star Bool := data.prepare.flip initial
private abbrev inside : List ℕ := internal data.cycle
private def output : CSP Table ℕ := contract prepared inside
private def outputLabels : OccurrenceLabeling output Bool := reference prepared inside

private theorem star_edge : EdgeInstance star := by unfold EdgeInstance; decide +kernel
private theorem star_valid : ValidLabeling Table.sem initial := by unfold ValidLabeling; decide
private theorem star_even : EdgeInstance.EvenConstraints Table.sem star := by
  intro i
  fin_cases i <;> exact {
    isDeltaMatroid := { nonempty := by change ∃ t, _; decide, exchange := by decide }
    parity_eq := by decide }
private theorem run : search Table.sem initial = .blossom meeting := by decide +kernel
private theorem extracted : meeting.blossomData = some data := by rfl
private theorem prepared_spec : data.cycle.IsBlossom Table.sem prepared ∧
    ValidLabeling Table.sem prepared ∧ (defects prepared).card = (defects initial).card := by
  obtain ⟨b, hb, hc, hv, hn⟩ := search_blossom_correct Table.sem initial
    star_edge star_valid star_even run
  cases Option.some.inj (hb.symm.trans extracted)
  exact ⟨hc, hv, hn⟩

-- This is the constraint-LCA branch, with an actual preparatory flip and copied timestamps.
example : data.ancestor = .inr ⟨0, 0⟩ ∧ data.prepare.steps.length = 1 ∧
    data.times = [1, 0] ∧ data.pivot = 1 ∧ prepared (sp 0) = true := by decide

-- Every touched constraint contributes exactly one connector, even though the raw cycle
-- uses two ports at each. The untouched original unary constraint keeps its position and name.
example : output =
    [⟨oddTable, [x₀, x₂ + 1]⟩, ⟨falseTable, [x₂ + 2]⟩, ⟨trueTable, [x₀]⟩,
      ⟨Table.exactlyOne [x₂ + 1, x₂ + 2], [x₂ + 1, x₂ + 2]⟩] := by decide +kernel

example : EdgeInstance output ∧ EdgeInstance.EvenConstraints Table.sem output ∧
    ValidLabeling Table.sem outputLabels := by
  exact ⟨edge_contract star_edge prepared inside,
    even_contract prepared_spec.2.1 star_even inside (touched_ne_nil _ prepared_spec.1.2.2.1),
    valid_reference prepared_spec.2.1 inside (touched_ne_nil _ prepared_spec.1.2.2.1)⟩

-- Contraction can retain the variable count. Counting only variables would not justify recursion.
example : star.numVars = 3 ∧ output.numVars = 3 ∧ star.positiveCount = 3 ∧
    output.positiveCount = 4 ∧ star.contractionMeasure = 3 ∧ output.contractionMeasure = 2 := by
  decide +kernel

example : output.numVars + inside.toFinset.card = star.numVars + (touched star inside).length ∧
    output.contractionMeasure < star.contractionMeasure := by
  exact ⟨numVars_contract_add prepared inside (internal_subset_vars _),
    contractionMeasure_contract_lt star_edge prepared_spec.1⟩

-- The one internal defect becomes exactly one fresh connector defect. The all-zero central
-- row is rejected, and the actual finite reference buffer contains a valid central one-hot row.
example : defects prepared = {x₁} ∧ defects outputLabels = {x₂ + 1} ∧
    output[3].rel.sem [false, false] = false ∧
    output[3].rel.sem [true, false] = true ∧
    output[0].rel.sem [false, true] = true ∧ output[0].rel.sem [false, false] = false := by
  decide +kernel

example : (defects outputLabels).card = (defects initial).card := by
  exact (card_defects_reference_blossom star_edge prepared_spec.1).trans prepared_spec.2.2

private theorem output_optimal : IsOptimalLabeling Table.sem outputLabels := by
  have hv := valid_reference prepared_spec.2.1 inside (touched_ne_nil _ prepared_spec.1.2.2.1)
  have hG := edge_contract star_edge prepared inside
  have hM := even_contract prepared_spec.2.1 star_even inside
    (touched_ne_nil _ prepared_spec.1.2.2.1)
  refine ⟨hv, ?_⟩
  intro g hg
  have hp := hG.card_defects_mod_two_eq hM hv hg
  have hc : (defects outputLabels).card = 1 := by decide +kernel
  change (defects outputLabels).card % 2 = (defects g).card % 2 at hp
  rw [hc] at hp ⊢
  omega

-- The actual recursively returned reference optimum transfers across the nonempty
-- constraint-LCA preparation. Odd common parity forces its one unavoidable defect.
example : IsOptimalLabeling Table.sem prepared := by
  exact isOptimal_of_reference star_edge prepared_spec.1 prepared_spec.2.1 star_even output_optimal

-- This surviving sparse outside port has its prepared value, not its unprepared zero value.
example : outputLabels (oldPort prepared inside (sp 0) (by decide +kernel)) = true := by
  change reference prepared inside (oldPort prepared inside (sp 0) (by decide +kernel)) = true
  rw [reference_oldPort]
  decide

private def pairTable : Table :=
  ⟨4, [[false, false, false, false], [true, true, false, false],
    [false, false, true, true], [true, true, true, true]]⟩
private abbrev repeated : CSP Table ℕ :=
  [⟨pairTable, [0, 1, 2, 3]⟩, ⟨equalTable, [1, 2]⟩, ⟨oddTable, [3, 0]⟩]
private def repeatedLabels : OccurrenceLabeling repeated Bool :=
  fun o => o.constraint.val == 2 && o.pos.val == 1

private def repeatedContraction : Option (CSP Table ℕ) :=
  match search Table.sem repeatedLabels with
  | .blossom m => m.blossomData.map fun b =>
      contract (b.prepare.flip repeatedLabels) (internal b.cycle)
  | _ => none

-- The actual fresh-search cycle revisits original constraint zero. All four of its internal
-- positions are gathered in a single simultaneous table contraction, with only one connector.
example : repeatedContraction = some
    [⟨falseTable, [4]⟩, ⟨falseTable, [5]⟩, ⟨falseTable, [6]⟩,
      ⟨Table.exactlyOne [4, 5, 6], [4, 5, 6]⟩] := by decide +kernel

-- Nullary constraints remain present and consume no units of the positive-count resource.
example : CSP.positiveCount
    ([⟨⟨0, [[]]⟩, []⟩, ⟨⟨0, [[]]⟩, []⟩] : CSP Table ℕ) = 0 := by decide

end CslibFrontierTests.EdgeCSPBlossomContraction

/-! ## A shared copied node satisfies the old graph conditions but invalidates Lemma 40. -/
namespace CslibFrontierTests.EdgeCSPBlossomCopies

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Logic.PL.CSP.DAG

private def row (mask : ℕ) : List Bool := (List.range 5).map mask.testBit
private def repeatedTable : Table :=
  ⟨5, [0, 3, 5, 9, 10, 12, 18, 20, 27, 29].map row⟩
private def equalTable : Table := ⟨2, [[false, false], [true, true]]⟩
private def oddTable : Table := ⟨2, [[false, true], [true, false]]⟩
private def trueTable : Table := ⟨1, [[true]]⟩
private abbrev badCSP : CSP Table ℕ :=
  [⟨repeatedTable, [0, 1, 2, 3, 4]⟩, ⟨equalTable, [1, 2]⟩,
    ⟨oddTable, [3, 0]⟩, ⟨trueTable, [4]⟩]
private def labels : OccurrenceLabeling badCSP Bool :=
  fun o => o.constraint.val == 3 || (o.constraint.val == 2 && o.pos.val == 1)
private abbrev cp (j : Fin 5) : Occurrence badCSP := ⟨0, j⟩
private abbrev dp (j : Fin 2) : Occurrence badCSP := ⟨1, j⟩
private abbrev ep (j : Fin 2) : Occurrence badCSP := ⟨2, j⟩
private def cycle : Walk badCSP :=
  ⟨0, [(cp 0, cp 1), (dp 0, dp 1), (cp 2, cp 3), (ep 0, ep 1)]⟩
private def graph : DAG badCSP := blossomDAG cycle [1, 2, 1, 0] 2
private def rank : Node badCSP → ℕ
  | .inl 0 => 0
  | .inl 3 => 2
  | .inl _ => 4
  | .inr c => if c.constraint.val == 2 then 1 else if c.constraint.val == 0 then 3 else 5

private theorem edge : EdgeInstance badCSP := by unfold EdgeInstance; decide
private theorem valid : ValidLabeling Table.sem labels := by unfold ValidLabeling; decide
private theorem even : EdgeInstance.EvenConstraints Table.sem badCSP := by
  intro i
  fin_cases i <;> exact {
    isDeltaMatroid := {
      nonempty := by
        change ∃ t, _
        decide +kernel
      exchange := by decide +kernel }
    parity_eq := by decide +kernel }

private theorem graph_isFDAG : graph.IsFDAG Table.sem labels := by
  refine ⟨valid, ?_, ?_, ?_, ⟨?_, ⟨rank, ?_⟩⟩, ?_, ?_⟩
  · exact blossomDAG_supported _ _ _
  · simp [graph, blossomDAG, blossomArcs, cycle, Arc.copy, cp, dp, ep, Occurrence.var]
  · simp [graph, blossomDAG, blossomArcs, cycle, Arc.copy, cp, dp, ep, Occurrence.var]
  · simp [graph, blossomDAG, blossomArcs, cycle, Arc.copy]
  · intro x y hxy
    rcases hxy with ⟨a, ha, rfl, rfl⟩ | ⟨c, hc, d, hd, hlt, rfl, rfl⟩
    · simp only [graph, blossomDAG, blossomArcs, cycle, List.mem_toFinset,
        List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · simp only [graph, blossomDAG, blossomArcs, cycle, List.map_cons, List.map_nil,
        List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hc hd
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [Arc.copy] at hlt <;> decide
  · intro a ha b hb hai hab
    simp only [graph, blossomDAG, blossomArcs, cycle, List.mem_toFinset,
      List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num at hai <;> norm_num [Arc.copy, cp, dp, ep] at hab <;>
      unfold ValidLabeling <;> decide +kernel
  · simp [graph, blossomDAG, blossomArcs, cycle, Arc.copy]

-- Every condition of the original `IsBlossom`, with the actual timestamp list made explicit.
example : cycle.IsWalk ∧ cycle.finish = cycle.start ∧ cycle.steps ≠ [] ∧
    Inconsistent labels cycle.start ∧ Walk.InternallyConsistent labels cycle.steps ∧
    [1, 2, 1, 0].length = cycle.steps.length ∧
    0 < (2 : ℕ) ∧ 2 ≤ cycle.steps.length ∧ graph.IsFDAG Table.sem labels := by
  refine ⟨by simp only [cycle, Walk.IsWalk, Walk.Linked]; decide, by decide, by decide, by decide,
    by simp only [cycle, Walk.InternallyConsistent]; decide,
    rfl, by decide, by decide, graph_isFDAG⟩

-- Lemma 40 requires this proper variable-ended prefix to be an f-walk. It is invalid:
-- the repeated five-ary relation receives 11110, which is not a stored row.
example : ¬ ValidLabeling Table.sem ((cycle.take 3).flip labels) := by
  intro h
  have hh := h 0
  have hn : badCSP[0].rel.sem (localTuple ((cycle.take 3).flip labels) 0) = false := by decide
  exact Bool.false_ne_true (hn.symm.trans hh)

example : ¬ [1, 2, 1, 0].Nodup := by decide

-- Reusing an original constraint is permitted, but reusing the same copied step is not.
example : ¬ cycle.DistinctCopies [1, 2, 1, 0] := by
  unfold Walk.DistinctCopies Walk.copies
  decide

-- This is also a counterexample to applying whole-blossom SAT lifting under the old
-- conditions: the original instance has no model, while its source §5.3 table contraction does.
example : ¬ badCSP.Satisfiable Table.sem := by
  rintro ⟨σ, hσ⟩
  have hn : ∀ a b c d e : Bool, ¬ (repeatedTable.sem [a, b, c, d, e] = true ∧
      equalTable.sem [b, c] = true ∧ oddTable.sem [d, a] = true ∧
      trueTable.sem [e] = true) := by decide +kernel
  apply hn (σ 0) (σ 1) (σ 2) (σ 3) (σ 4)
  simpa [CSP.eval, badCSP, Constraint.eval] using hσ

private def badContraction : CSP Table ℕ :=
  [⟨repeatedTable.contract (row 0) [0, 1, 2, 3], [4, 5]⟩,
    ⟨equalTable.contract [false, false] [0, 1], [6]⟩,
    ⟨oddTable.contract [false, true] [0, 1], [7]⟩,
    ⟨trueTable, [4]⟩, ⟨Table.exactlyOne [5, 6, 7], [5, 6, 7]⟩]

example : badContraction.Satisfiable Table.sem := by
  refine ⟨fun v => v == 4 || v == 5, ?_⟩
  decide

private def pairedTable : Table :=
  ⟨4, [[false, false, false, false], [true, true, false, false],
    [false, false, true, true], [true, true, true, true]]⟩
private abbrev freshCSP : CSP Table ℕ :=
  [⟨pairedTable, [0, 1, 2, 3]⟩, ⟨equalTable, [1, 2]⟩, ⟨oddTable, [3, 0]⟩]
private def freshLabels : OccurrenceLabeling freshCSP Bool :=
  fun o => o.constraint.val == 2 && o.pos.val == 1
private theorem fresh_edge : EdgeInstance freshCSP := by unfold EdgeInstance; decide
private theorem fresh_valid : ValidLabeling Table.sem freshLabels := by
  unfold ValidLabeling
  decide
private theorem fresh_even : EdgeInstance.EvenConstraints Table.sem freshCSP := by
  intro i
  fin_cases i <;> exact {
    isDeltaMatroid := { nonempty := by change ∃ t, _; decide, exchange := by decide }
    parity_eq := by decide }

-- A real fresh-search blossom visits original constraint zero twice. Both copies remain
-- present, with distinct timestamps; the repair does not prohibit repeated originals.
theorem fresh_repeated_blossom : match Forest.search Table.sem freshLabels with
    | .blossom m => ∃ b, m.blossomData = some b ∧
        b.cycle.IsBlossom Table.sem (b.prepare.flip freshLabels) ∧
        (b.cycle.steps.map (fun (input, _) => input.constraint.val)).count 0 = 2 ∧ b.times.Nodup
    | _ => False := by
  have hc : (match Forest.search Table.sem freshLabels with
      | .blossom m => m.blossomData.any fun b =>
          (b.cycle.steps.map (fun (input, _) => input.constraint.val)).count 0 == 2
      | _ => false) = true := by decide +kernel
  cases hs : Forest.search Table.sem freshLabels with
  | exhausted es => simp [hs] at hc
  | augment m => simp [hs] at hc
  | blossom m =>
    obtain ⟨b, hb, hbl, _, _⟩ := Forest.search_blossom_correct Table.sem freshLabels
      fresh_edge fresh_valid fresh_even hs
    have ht := Forest.search_trace Table.sem freshLabels fresh_edge
    rw [hs] at ht
    refine ⟨b, hb, hbl, ?_, ht.blossom_times_nodup hb⟩
    simpa only [hs, hb, Option.any_some, beq_iff_eq] using hc

end CslibFrontierTests.EdgeCSPBlossomCopies

/-! ## A nonempty outside prefix changes an original constraint before the blossom is lifted. -/
namespace CslibFrontierTests.EdgeCSPBlossomLifting

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Logic.PL.CSP.DAG
open Cslib.Logic.PL.CSP.Blossom

private def starTable : Table :=
  ⟨3, [[false, false, false], [true, true, false], [true, false, true]]⟩
private def equalTable : Table := ⟨2, [[false, false], [true, true]]⟩
private def falseTable : Table := ⟨1, [[false]]⟩
private abbrev x₀ : ℕ := 2 ^ 100
private abbrev x₁ : ℕ := 2 ^ 200
private abbrev x₂ : ℕ := 2 ^ 250
private abbrev y : ℕ := 2 ^ 120
private abbrev csp : CSP Table ℕ :=
  [⟨starTable, [x₀, x₁, x₂]⟩, ⟨equalTable, [x₁, x₂]⟩,
    ⟨equalTable, [x₀, y]⟩, ⟨falseTable, [y]⟩]
private def labels : OccurrenceLabeling csp Bool :=
  fun o => (o.constraint.val == 0 && o.pos.val < 2) || o.constraint.val == 2
private abbrev cp (j : Fin 3) : Occurrence csp := ⟨0, j⟩
private abbrev dp (j : Fin 2) : Occurrence csp := ⟨1, j⟩
private abbrev ep (j : Fin 2) : Occurrence csp := ⟨2, j⟩
private def cycle : Walk csp := ⟨x₁, [(dp 0, dp 1), (cp 2, cp 1)]⟩
private def outside : Walk csp := ⟨y, [(ep 1, ep 0)]⟩
private def graph : DAG csp := blossomDAG cycle [1, 0] 1
private def rank : Node csp → ℕ
  | .inl v => if v == x₁ then 0 else 2
  | .inr c => if c.constraint.val == 0 then 1 else 3

private theorem edge : EdgeInstance csp := by unfold EdgeInstance; decide +kernel
private theorem valid : ValidLabeling Table.sem labels := by unfold ValidLabeling; decide
private theorem even : EdgeInstance.EvenConstraints Table.sem csp := by
  intro i
  fin_cases i <;> exact {
    isDeltaMatroid := { nonempty := by change ∃ t, _; decide, exchange := by decide }
    parity_eq := by decide }

private theorem graph_isFDAG : graph.IsFDAG Table.sem labels := by
  refine ⟨valid, blossomDAG_supported _ _ _, ?_, ?_, ⟨?_, ⟨rank, ?_⟩⟩, ?_, ?_⟩
  · simp [graph, blossomDAG, blossomArcs, cycle, Arc.copy, cp, dp, Occurrence.var]
  · simp [graph, blossomDAG, blossomArcs, cycle, Arc.copy, cp, dp, Occurrence.var]
  · simp [graph, blossomDAG, blossomArcs, cycle, Arc.copy]
  · intro x z hxz
    rcases hxz with ⟨a, ha, rfl, rfl⟩ | ⟨c, hc, d, hd, hlt, rfl, rfl⟩
    · simp only [graph, blossomDAG, blossomArcs, cycle, List.mem_toFinset,
        List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> decide +kernel
    · simp only [graph, blossomDAG, blossomArcs, cycle, List.map_cons, List.map_nil,
        List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hc hd
      rcases hc with rfl | rfl | rfl | rfl <;>
        rcases hd with rfl | rfl | rfl | rfl <;> norm_num [Arc.copy] at hlt <;> decide
  · intro a ha b hb hai hab
    simp only [graph, blossomDAG, blossomArcs, cycle, List.mem_toFinset,
      List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;>
      norm_num at hai <;> norm_num [Arc.copy, cp, dp] at hab <;>
      unfold ValidLabeling <;> decide +kernel
  · simp [graph, blossomDAG, blossomArcs, cycle, Arc.copy]

private theorem blossom : cycle.IsBlossom Table.sem labels := by
  refine ⟨by simp only [cycle, Walk.IsWalk, Walk.Linked]; decide +kernel,
    by decide, by decide, by decide +kernel,
    by simp only [cycle, Walk.InternallyConsistent]; decide +kernel,
    [1, 0], 1, by unfold Walk.DistinctCopies Walk.copies; decide, by decide, by decide, ?_⟩
  have hi : instDecidableEqNat = Classical.decEq ℕ := Subsingleton.elim _ _
  exact congrArg (fun d => @blossomDAG Table ℕ csp d cycle [1, 0] 1) hi ▸ graph_isFDAG

-- Lemma 40 now follows from the repaired copied-step certificate.
example : ValidLabeling Table.sem ((cycle.take 1).flip labels) := by
  exact blossomDAG_valid_take graph_isFDAG blossom.1
    (by unfold Walk.DistinctCopies Walk.copies; decide) even 1

example : defects labels = {x₁, y} ∧ (outside.flip labels) (ep 0) = false ∧
    labels (ep 0) = true := by decide +kernel

-- The first feasible exit is genuinely after the nonempty outside prefix.
example : (firstExit labels cycle outside).map Exit.length = some 1 := by decide +kernel

private theorem lifted : ∃ g, liftPrefix labels cycle outside = some g ∧
    ValidLabeling Table.sem g ∧ (defects g).card + 2 = (defects labels).card := by
  apply liftPrefix_spec edge blossom even
  · simp only [outside, Walk.IsFPrefix, Walk.IsWalk, Walk.Linked, Walk.InternallyConsistent,
      Walk.PrefixValid]
    decide +kernel
  · exact Or.inr (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [outside, Walk.edges, Walk.edgesOf, List.flatMap_cons, List.flatMap_nil,
      List.mem_cons, List.not_mem_nil, or_false, List.append_nil]
    intro o ho
    rcases ho with rfl | rfl <;> decide +kernel
  · refine ⟨1, by decide, ?_⟩
    decide +kernel

-- The computed finite labels are all zero, so the lifted result is optimal and changes the
-- old outside values. The row and defect assertions exercise the actual constructor.
example : (liftPrefix labels cycle outside).map
    (fun g => (incidenceList csp).map g) = some (List.replicate 8 false) := by
  decide +kernel

example : ∃ g, liftPrefix labels cycle outside = some g ∧ IsOptimalLabeling Table.sem g ∧
    g (ep 0) ≠ labels (ep 0) := by
  obtain ⟨g, hg, hv, hn⟩ := lifted
  have hc : (defects labels).card = 2 := by decide +kernel
  have hz : (defects g).card = 0 := by omega
  refine ⟨g, hg, ⟨hv, fun h _ => by rw [hz]; omega⟩, ?_⟩
  have hh : (liftPrefix labels cycle outside).map (fun h => h (ep 0)) = some false := by
    decide +kernel
  rw [hg] at hh
  have he := Option.some.inj hh
  change g (ep 0) = false at he
  change g (ep 0) ≠ true
  rw [he]
  decide

private abbrev contracted : CSP Table ℕ := contract labels (internal cycle)
private def comparison : OccurrenceLabeling contracted Bool := fun o =>
  (o.constraint.val == 0 && o.pos.val == 1) || (o.constraint.val == 4 && o.pos.val == 0)
private theorem comparison_valid : ValidLabeling Table.sem comparison := by
  unfold ValidLabeling
  decide +kernel

-- This actual returned optimum changes the old outside equality row from 11 to 00. Both
-- connector occurrences at the central relation are genuinely one-hot, and all edges agree.
example : IsOptimalLabeling Table.sem comparison ∧
    comparison (oldPort labels (internal cycle) (ep 0) (by decide +kernel)) = false ∧
    reference labels (internal cycle)
      (oldPort labels (internal cycle) (ep 0) (by decide +kernel)) = true := by
  have hz : (defects comparison).card = 0 := by decide +kernel
  exact ⟨⟨comparison_valid, fun g _ => by rw [hz]; omega⟩, by decide +kernel, by decide +kernel⟩

-- This tests the full Lemma 31 comparison-to-walk construction followed by the whole-instance
-- lifting constructor. The first connector lies after a nonempty outside prefix.
example : (liftComparison labels cycle comparison).map
    (fun g => (incidenceList csp).map g) = some (List.replicate 8 false) := by
  decide +kernel

example : ∃ g, liftComparison labels cycle comparison = some g ∧
    IsOptimalLabeling Table.sem g ∧ g (ep 0) ≠ labels (ep 0) := by
  obtain ⟨g, hg, hv, hc⟩ := liftComparison_spec edge blossom valid even comparison comparison_valid
    (by decide +kernel)
  have href : (defects labels).card = 2 := by decide +kernel
  have hz : (defects g).card = 0 := by omega
  refine ⟨g, hg, ⟨hv, fun h _ => by rw [hz]; omega⟩, ?_⟩
  have hh : (liftComparison labels cycle comparison).map (fun h => h (ep 0)) = some false := by
    decide +kernel
  rw [hg] at hh
  have he := Option.some.inj hh
  change g (ep 0) = false at he
  change g (ep 0) ≠ true
  rw [he]
  decide

private def forwardFromZero : Option (OccurrenceLabeling contracted Bool) := do
  let p ← EdgeInstance.augmentingWalk Table.sem labels (fun _ => false) cycle.start
  projectAugmentation labels cycle p

-- The reverse optimality argument also has an executable forward construction. Its actual
-- central row indicates the touched original constraint containing the first internal port.
example : forwardFromZero.map (fun g => (incidenceList contracted).map g) =
    some [false, true, false, false, false, false, true, false] := by decide +kernel

end CslibFrontierTests.EdgeCSPBlossomLifting
