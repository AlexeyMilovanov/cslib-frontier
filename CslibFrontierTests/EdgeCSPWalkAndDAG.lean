/-
Copyright (c) 2026 OpenAI, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.CSP.Edge.Augmenting
import Mathlib.Tactic.FinCases
import CslibFrontier.Logics.Propositional.CSP.Edge.Walk.Operations
import CslibFrontier.Logics.Propositional.CSP.Edge.DAGPaths

/-!
# Edge-CSP walk and DAG tests

Consolidated tests for edge-CSP walks, walk operations, and alternating-level DAG constructions.
-/

set_option linter.privateModule false

/-! ## Concrete edge-CSP augmentations and rejection of final-only validity. -/
namespace CslibFrontierTests.EdgeCSPWalk

open Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.CSP

private def equalitySem (_ : Unit) : List Bool → Bool
  | [a, b] => a == b
  | _ => false

-- The identical constraint values retain two different positional identities.
private abbrev doubled : CSP Unit ℕ := [⟨(), [0, 1]⟩, ⟨(), [0, 1]⟩]
private def bad : doubled.OccurrenceLabeling Bool := fun o => o.constraint.val == 1
private def good : doubled.OccurrenceLabeling Bool := fun _ => false

private theorem doubled_edge : doubled.EdgeInstance := by
  unfold EdgeInstance
  decide

private theorem doubled_even : EdgeInstance.EvenConstraints equalitySem doubled := by
  intro i
  fin_cases i <;>
    exact {
      isDeltaMatroid := { nonempty := by change ∃ t, _; decide, exchange := by decide }
      parity_eq := by decide }

private theorem bad_valid : ValidLabeling equalitySem bad := by
  intro i
  fin_cases i <;> rfl

private theorem good_valid : ValidLabeling equalitySem good := by
  intro i
  fin_cases i <;> rfl

example : defects bad = {0, 1} := by decide
example : defects good = ∅ := by decide
example : (defects bad).card = 2 := by decide
example : (defects good).card = 0 := by decide

-- Both constraints have the same local tuples as the paper's 00/11 example.
example : localTuple bad 0 = [false, false] ∧ localTuple bad 1 = [true, true] := by decide
example : (EdgeInstance.repair equalitySem good 4 bad).2 = 1 := by decide
example : (defects (EdgeInstance.repair equalitySem good 4 bad).1).card = 0 := by decide

private def summary (w : Walk doubled) : ℕ × ℕ × List (ℕ × ℕ) :=
  (w.start, w.finish, w.steps.map fun (o, p) => (o.constraint.val, p.constraint.val))

-- The deterministic scan starts at 1 when 0 is excluded, but ends at 0.
example : (EdgeInstance.augmentingWalk equalitySem bad good 0).map summary =
    some (1, 0, [(1, 1)]) := by decide
example : (EdgeInstance.augmentingWalk equalitySem bad good 1).map summary =
    some (0, 1, [(1, 1)]) := by decide
example : (EdgeInstance.augmentingWalk equalitySem bad good 0).map
    (fun w => (localTuple (w.flip bad) 0, localTuple (w.flip bad) 1)) =
      some ([false, false], [false, false]) := by decide

example : ∃ w : Walk doubled, w.IsAugmenting equalitySem bad ∧ w.start ≠ 0 ∧
    (defects (w.flip bad)).card = 0 := by
  obtain ⟨w, _, hw, hstart, _⟩ := doubled_edge.augmentingWalk_spec doubled_even
    bad_valid good_valid (by decide) 0
  refine ⟨w, hw, hstart, ?_⟩
  have hd := hw.card_defects_flip_add_two doubled_edge
  have hb : (defects bad).card = 2 := by decide
  omega

-- A two-step walk crosses an internally consistent variable.
private abbrev triangle : CSP Unit ℕ := [⟨(), [0, 1]⟩, ⟨(), [1, 2]⟩, ⟨(), [2, 0]⟩]
private def triangleBad : triangle.OccurrenceLabeling Bool := fun o => o.constraint.val != 0
private def triangleGood : triangle.OccurrenceLabeling Bool := fun _ => false

example : triangle.EdgeInstance := by unfold EdgeInstance; decide
example : (EdgeInstance.augmentingWalk equalitySem triangleBad triangleGood 1).map
    (fun w => (w.start, w.finish, w.steps.length, (defects (w.flip triangleBad)).card)) =
      some (0, 1, 2, 0) := by decide

-- A closed incidence trail is legal, but cannot be an f-walk with distinct endpoints.
private abbrev closed : Walk doubled :=
  ⟨0, [(⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩, ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩),
    (⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩, ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩)]⟩

example : closed.IsWalk := by
  constructor
  · simp only [Walk.Linked]
    decide
  · decide
example : closed.start = closed.finish := rfl
example : ¬ closed.IsFWalk equalitySem bad := fun h => h.2 rfl

-- Opposing unary singleton relations have different common parities. There is one unavoidable
-- defect, and there is no augmentation. Evenness does not mean that every local parity is zero.
private def unitSem (r : Bool) (xs : List Bool) : Bool := xs == [r]
private abbrev opposing : CSP Bool ℕ := [⟨false, [7]⟩, ⟨true, [7]⟩]
private def unitLabels : opposing.OccurrenceLabeling Bool := fun o => o.constraint.val == 1

private theorem opposing_edge : opposing.EdgeInstance := by
  unfold EdgeInstance
  decide
private theorem opposing_even : EdgeInstance.EvenConstraints unitSem opposing := by
  intro i
  fin_cases i <;>
    exact {
      isDeltaMatroid := { nonempty := by change ∃ t, _; decide, exchange := by decide }
      parity_eq := by decide }
private theorem unit_valid : ValidLabeling unitSem unitLabels := by
  intro i
  fin_cases i <;> rfl

example : (defects unitLabels).card = 1 := by decide
example : ¬ ∃ w : Walk opposing, w.IsAugmenting unitSem unitLabels := by
  rintro ⟨w, hw⟩
  have hd := hw.card_defects_flip_add_two opposing_edge
  have hc : (defects unitLabels).card = 1 := by decide
  omega
example : EdgeInstance.augmentingWalk unitSem unitLabels unitLabels 7 = none := by decide
example (g : opposing.OccurrenceLabeling Bool) (hg : ValidLabeling unitSem g) :
    (defects g).card % 2 = 1 := by
  have hp := opposing_edge.card_defects_mod_two_eq opposing_even hg unit_valid
  exact hp
example : ¬ opposing.Satisfiable unitSem := by
  rintro ⟨σ, hσ⟩
  cases h : σ 7 <;> simp [CSP.eval, Constraint.eval, unitSem, h] at hσ

-- No occurrences in empty or nullary instances; nullary validity still matters.
private abbrev empty : CSP Bool ℕ := []
private abbrev nullary : CSP Bool ℕ := [⟨true, []⟩]
private def nullarySem (r : Bool) (_ : List Bool) : Bool := r

example (f : empty.OccurrenceLabeling Bool) : defects f = ∅ := by
  apply (defects_eq_empty_iff f).mpr
  intro o
  exact Fin.elim0 o.constraint
example : EdgeInstance.augmentingWalk nullarySem
    (F := empty) (fun _ => false) (fun _ => false) 0 = none := by decide
example : EdgeInstance.EvenConstraints nullarySem empty := fun i => Fin.elim0 i
example : EdgeInstance.EvenConstraints nullarySem nullary := by
  intro i
  fin_cases i
  exact {
    isDeltaMatroid := { nonempty := by change ∃ t, _; decide, exchange := by decide }
    parity_eq := by decide }
example : (defects (F := nullary) (fun _ => false)).card = 0 := by decide
example : nullary.Satisfiable nullarySem := ⟨fun _ => false, rfl⟩
example : ¬ CSP.Satisfiable nullarySem ([⟨false, []⟩] : CSP Bool ℕ) := by
  rintro ⟨_, h⟩
  cases h

-- A real trail visits constraint position 0 twice. Its final flip is valid, but its first
-- variable-ended prefix is invalid: final validity is insufficient for an f-walk.
private def shortcutSem (r : Bool) : List Bool → Bool
  | [a, b, c, d] => !r && (a == c) && (b == d)
  | [a, b] => r && (a == b)
  | [a] => r && !a
  | _ => false
private abbrev shortcut : CSP Bool ℕ :=
  [⟨false, [0, 1, 2, 3]⟩, ⟨true, [1, 2]⟩, ⟨true, [0]⟩, ⟨true, [3]⟩]
private def shortcutLabels : shortcut.OccurrenceLabeling Bool := fun _ => false
private abbrev shortcutWalk : Walk shortcut :=
  ⟨0, [(⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩, ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩),
    (⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩, ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩),
    (⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩, ⟨⟨0, by decide⟩, ⟨3, by decide⟩⟩)]⟩

example : shortcut.EdgeInstance := by unfold EdgeInstance; decide
example : EdgeInstance.EvenConstraints shortcutSem shortcut := by
  intro i
  fin_cases i <;>
    exact {
      isDeltaMatroid := { nonempty := by change ∃ t, _; decide, exchange := by decide }
      parity_eq := by decide }
example : shortcutWalk.IsWalk := by
  constructor
  · simp only [Walk.Linked]
    decide
  · decide
example : ValidLabeling shortcutSem shortcutLabels := by
  intro i
  fin_cases i <;> rfl
example : ValidLabeling shortcutSem (shortcutWalk.flip shortcutLabels) := by
  intro i
  fin_cases i <;> decide
example : shortcutWalk.start ≠ shortcutWalk.finish := by decide
example : Walk.InternallyConsistent shortcutLabels shortcutWalk.steps := by
  simp only [Walk.InternallyConsistent]
  decide
example : ¬ shortcutWalk.IsFWalk shortcutSem shortcutLabels := by
  intro hw
  have hv := hw.1.2.2.2.1
  have hfail : ¬ ValidLabeling shortcutSem
      (flipOn {⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩,
        ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩} shortcutLabels) := by
    intro h
    have h0 := h 0
    change false = true at h0
    cases h0
  exact hfail hv

end CslibFrontierTests.EdgeCSPWalk

/-! ## Trail assembly, prefix closure, and the necessary positive-prefix hypothesis. -/
namespace CslibFrontierTests.EdgeCSPWalkOperations

open Cslib.Logic.PL Cslib.Logic.PL.CSP

private abbrev F : CSP Unit ℕ := [⟨(), [0, 1]⟩, ⟨(), [0, 1]⟩]
private abbrev a : F.Occurrence := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
private abbrev b : F.Occurrence := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
private abbrev c : F.Occurrence := ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩
private abbrev d : F.Occurrence := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
private abbrev p : Walk F := ⟨0, [(a, b)]⟩
private abbrev q : Walk F := ⟨1, [(c, d)]⟩

private theorem p_walk : p.IsWalk := by
  constructor
  · simp only [Walk.Linked]; decide
  · decide

private theorem q_walk : q.IsWalk := by
  constructor
  · simp only [Walk.Linked]; decide
  · decide

private theorem pq_disjoint : List.Disjoint p.edges q.edges := by
  simp [Walk.edges, Walk.edgesOf, List.disjoint_left]

example : p.reverse.start = 1 := by decide
example : p.reverse.finish = 0 := by decide
example : p.reverse.edges = [b, a] := by decide
example : p.reverse.IsWalk := p_walk.reverse
example : (p.append q).IsWalk := p_walk.append q_walk (by decide) pq_disjoint
example : (p.append q).finish = 0 := by decide

-- Endpoint linkage alone is insufficient when the incidence lists overlap.
example : ¬ (p.append p.reverse).IsWalk := by
  intro h
  have hn : ¬ (p.append p.reverse).edges.Nodup := by decide
  exact hn h.2

private def sem (_ : Unit) : List Bool → Bool
  | [x, y] => x == y
  | _ => false

private def zeroLabels : F.OccurrenceLabeling Bool := fun _ => false
private def badLabels : F.OccurrenceLabeling Bool := fun o => o.constraint.val == 1

private theorem closed_prefix : (p.append q).IsFPrefix sem zeroLabels := by
  refine ⟨p_walk.append q_walk (by decide) pq_disjoint, ?_, ?_⟩
  · refine ⟨Or.inr ?_, Or.inl rfl, trivial⟩
    intro ⟨o, z, _, _, hne⟩
    exact hne rfl
  · refine ⟨?_, ?_, ?_⟩
    all_goals intro i; fin_cases i <;> decide

example : ((p.append q).take 1).IsFPrefix sem zeroLabels := closed_prefix.take 1

example : ¬ Inconsistent zeroLabels ((p.append q).take 1).finish :=
  closed_prefix.not_inconsistent_finish_take (by decide) (by decide)

example : p.IsFPrefix sem badLabels := by
  refine ⟨p_walk, ⟨Or.inl rfl, trivial⟩, ?_⟩
  constructor <;> intro i <;> fin_cases i <;> decide

-- A zero-length prefix ends at the possibly defective starting variable.
example : Inconsistent badLabels (p.take 0).finish :=
  ⟨a, d, rfl, rfl, by decide⟩

example (f : F.OccurrenceLabeling Bool) : p.reverse.flip f = p.flip f :=
  p.flip_reverse f

-- Even delta-matroid constraints do not make arbitrary f-walk reversal valid.
private def reversalSem (r : Fin 3) : List Bool → Bool
  | [a, b, c, d] => r == 0 &&
      ([[false, false, false, false], [true, true, false, false],
        [true, false, true, false], [false, true, false, true],
        [true, true, true, true]].contains [a, b, c, d])
  | [a, b] => r == 1 && a == b
  | [a] => r == 2 && a
  | _ => false

private abbrev reversalInstance : CSP (Fin 3) ℕ :=
  [⟨0, [0, 1, 2, 3]⟩, ⟨1, [1, 2]⟩, ⟨2, [0]⟩, ⟨2, [3]⟩]

private def reversalLabels : reversalInstance.OccurrenceLabeling Bool :=
  fun o => decide (2 ≤ o.constraint.val)

private abbrev rp (j : Fin 4) : reversalInstance.Occurrence := ⟨0, j⟩
private abbrev rq (j : Fin 2) : reversalInstance.Occurrence := ⟨1, j⟩
private abbrev reversalWalk : Walk reversalInstance :=
  ⟨0, [(rp 0, rp 1), (rq 0, rq 1), (rp 2, rp 3)]⟩

example : EdgeInstance reversalInstance := by unfold EdgeInstance; decide

example : EdgeInstance.EvenConstraints reversalSem reversalInstance := by
  intro i
  fin_cases i <;> exact {
    isDeltaMatroid := { nonempty := by change ∃ t, _; decide, exchange := by decide }
    parity_eq := by decide }

example : reversalWalk.IsAugmenting reversalSem reversalLabels := by
  unfold Walk.IsAugmenting Walk.IsFWalk Walk.IsFPrefix Walk.IsWalk
  simp only [Walk.Linked, Walk.InternallyConsistent, Walk.PrefixValid]
  unfold ValidLabeling
  decide

example : reversalWalk.reverse.IsWalk := by
  apply Walk.IsWalk.reverse
  constructor
  · simp only [Walk.Linked]; decide
  · decide

-- The first reversed pair would produce 0011, which the four-port relation rejects.
example : ¬ reversalWalk.reverse.IsFWalk reversalSem reversalLabels := by
  intro h
  have hv := h.1.valid_take 1 (by decide)
  have hzero := hv (0 : Fin reversalInstance.length)
  have hbad : reversalSem 0
      (localTuple ((reversalWalk.reverse.take 1).flip reversalLabels) 0) = false := by decide
  change reversalSem 0
    (localTuple ((reversalWalk.reverse.take 1).flip reversalLabels) 0) = true at hzero
  rw [hbad] at hzero
  contradiction

end CslibFrontierTests.EdgeCSPWalkOperations

/-! ## Nonvacuous positional edge-CSP DAG examples -/
open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Logic.PL.CSP.DAG Cslib.BitString

namespace EdgeCSPDAGTest

private def pairedSem (_ : Unit) : List Bool → Bool
  | [a, b, c, d] => (a == b) && (c == d)
  | _ => false

private abbrev pairedInstance : CSP Unit (Fin 4) :=
  [⟨(), [0, 1, 2, 3]⟩, ⟨(), [0, 1, 2, 3]⟩]

private abbrev port (j : Fin 4) : Occurrence pairedInstance := ⟨0, j⟩

private abbrev a : Arc pairedInstance := ⟨port 0, 0, true⟩
private abbrev b : Arc pairedInstance := ⟨port 1, 0, false⟩
private abbrev c : Arc pairedInstance := ⟨port 2, 1, true⟩
private abbrev d : Arc pairedInstance := ⟨port 3, 1, false⟩

private def repeated : DAG pairedInstance := ⟨{0, 1, 2, 3}, {⟨0, 0⟩, ⟨0, 1⟩}, {a, b, c, d}⟩

private def zero : OccurrenceLabeling pairedInstance Bool := fun _ => false

private theorem paired_edge : EdgeInstance pairedInstance := by
  unfold EdgeInstance
  decide

private theorem zero_valid : ValidLabeling pairedSem zero := by
  unfold ValidLabeling
  decide

private theorem paired_even : EdgeInstance.EvenConstraints pairedSem pairedInstance := by
  intro i
  fin_cases i <;> exact {
    isDeltaMatroid := { nonempty := by change ∃ t, _; decide, exchange := by decide }
    parity_eq := by decide }

private theorem repeated_dag : repeated.IsFDAG pairedSem zero := by
  refine ⟨zero_valid, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Supported, repeated, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    decide
  · simp only [repeated, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    decide
  · simp [repeated, Occurrence.var]
  · refine ⟨by
      simp only [repeated, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
      decide, ⟨Sum.elim (fun v => 2 * ((v.val + 1) / 2))
      (fun c => 2 * c.time + 1), ?_⟩⟩
    intro x y hxy
    rcases hxy with ⟨e, he, rfl, rfl⟩ | ⟨c, hc, d, hd, hcd, rfl, rfl⟩
    · simp only [repeated, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> decide
    · simp only [repeated, Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num at *
  · simp only [repeated, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    simp [Arc.copy, ValidLabeling, Fin.forall_fin_succ, localTuple, pairFlip,
      flipOn_apply, pairedInstance, zero, pairedSem, List.ofFn_succ]
  · simp only [repeated, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    simp [ValidLabeling, Fin.forall_fin_succ, localTuple, pairFlip,
      flipOn_apply, pairedInstance, zero, pairedSem, List.ofFn_succ]

example : (⟨∅, ∅, ∅⟩ : DAG pairedInstance).IsFDAG pairedSem zero := isFDAG_empty zero_valid

example : ValidLabeling pairedSem (pairFlip zero (port 0) (port 1)) := by
  unfold ValidLabeling
  decide

example : ¬ ValidLabeling pairedSem (pairFlip zero (port 0) (port 2)) := by
  unfold ValidLabeling
  decide

private theorem earliest : repeated.Earliest a.copy := by
  simp [Earliest, repeated, Arc.copy]

example : (repeated.removeRootCopy a.occurrence.var a.copy).IsFDAG pairedSem
    (pairFlip zero a.occurrence b.occurrence) :=
  repeated_dag.removeRootCopy paired_even (by decide) (by decide) rfl rfl rfl earliest

example : ValidLabeling pairedSem (pairFlip zero a.occurrence b.occurrence) ∧
    (repeated.removeRootCopy a.occurrence.var a.copy).IsFDAG pairedSem
      (pairFlip zero a.occurrence b.occurrence) ∧
    (repeated.removeRootCopy a.occurrence.var a.copy).arcs =
      (repeated.arcs.erase a).erase b :=
  repeated_dag.delete_earliest_pair paired_even (by decide) (by decide)
    rfl rfl rfl earliest (by decide) (by decide)

example : (repeated.reroot a b).IsFDAG pairedSem
    (pairFlip zero a.occurrence b.occurrence) :=
  repeated_dag.reroot_earliest paired_even (by decide) (by decide)
    rfl rfl rfl earliest (by decide) (by decide)

private def oneStep : Walk pairedInstance := ⟨0, [(port 0, port 1)]⟩
private def stamps (o : Occurrence pairedInstance) : ℕ := o.pos.val / 2

private theorem oneStep_directed : DirectedPath repeated oneStep stamps := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · exact ⟨rfl, rfl, trivial⟩
    · decide
  · decide
  · intro s hs
    have he : s = (port 0, port 1) := List.mem_singleton.mp hs
    subst s
    decide
  · intro s hs
    have he : s = (port 0, port 1) := List.mem_singleton.mp hs
    subst s
    decide
  · intro s hs t ht _
    exact (List.mem_singleton.mp hs).trans (List.mem_singleton.mp ht).symm

example (n : ℕ) : ValidLabeling pairedSem ((oneStep.take n).flip zero) :=
  oneStep_directed.valid_take repeated_dag paired_even n

example : oneStep.IsFWalk pairedSem zero :=
  oneStep_directed.isFWalk repeated_dag paired_even (by trivial) (by decide)

-- Two one-edge directed paths meet at their common terminal copy.
private def meet : DAG pairedInstance := terminalPair a b.reverse

private theorem meet_dag : meet.IsFDAG pairedSem zero := by
  refine ⟨zero_valid, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Supported, meet, terminalPair, Finset.forall_mem_insert,
      Finset.mem_singleton, forall_eq]
    decide
  · simp [meet, terminalPair, Arc.reverse]
  · simp [meet, terminalPair, Arc.reverse]
  · refine ⟨by simp [meet, terminalPair], ⟨Sum.elim (fun _ => 0) (fun _ => 1), ?_⟩⟩
    intro x y hxy
    rcases hxy with ⟨e, he, rfl, rfl⟩ | ⟨c, hc, d, hd, hcd, rfl, rfl⟩
    · rcases (show e = a ∨ e = b.reverse from by
        simpa [meet, terminalPair] using he) with rfl | rfl <;> decide
    · have hce : c = a.copy := Finset.mem_singleton.mp hc
      have hde : d = a.copy := Finset.mem_singleton.mp hd
      subst c; subst d
      exact (Nat.lt_irrefl _ hcd).elim
  · simp [meet, terminalPair, Arc.reverse, Arc.copy, ValidLabeling,
      Fin.forall_fin_succ, localTuple, pairFlip, flipOn_apply, zero, pairedSem,
      pairedInstance, List.ofFn_succ]
  · simp [meet, terminalPair, Arc.reverse]

example : ValidLabeling pairedSem (meet.flip zero) :=
  meet_dag.valid_flip_of_pairedCopies paired_even
    (pairedCopies_terminalPair rfl rfl (by decide))

-- A nonempty external f-walk uses the same original constraint as the surviving DAG.
private def small : DAG pairedInstance := repeated.restrict {0, 1} {⟨0, 0⟩}
private def external : Walk pairedInstance := ⟨2, [(port 2, port 3)]⟩

private theorem small_arcs : small.arcs = {a, b} := by decide

private theorem external_fwalk : external.IsFWalk pairedSem zero := by
  refine ⟨⟨?_, by trivial, ?_⟩, by decide⟩
  · constructor
    · exact ⟨rfl, rfl, trivial⟩
    · decide
  · change ValidLabeling pairedSem zero ∧
      ValidLabeling pairedSem (flipOn {port 2, port 3} zero)
    exact ⟨zero_valid, by unfold ValidLabeling; decide⟩

private theorem external_no_extension : ∀ n < external.steps.length, ∀ e ∈ small.arcs,
    ∀ o : Occurrence pairedInstance, o.var = (external.take n).finish →
      o.constraint = e.occurrence.constraint →
        ¬ ((external.take n).snoc o e.occurrence).IsFWalk pairedSem zero := by
  have hbad : ∀ e ∈ small.arcs, ∀ o : Occurrence pairedInstance,
      o.var = 2 → o.constraint = e.occurrence.constraint →
        ¬ ValidLabeling pairedSem (pairFlip zero o e.occurrence) := by
    rw [small_arcs]
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    unfold ValidLabeling
    decide
  intro n hn e he o ho hc hfw
  have hn0 : n = 0 := by change n < 1 at hn; omega
  subst n
  have hov : o.var = 2 := ho
  have hne : o ≠ e.occurrence := by
    intro hh
    exact hbad e he o hov hc (by rw [hh, pairFlip_self]; exact zero_valid)
  apply hbad e he o hov hc
  have hv := hfw.1.valid_flip
  rw [pairFlip_eq zero hne]
  simpa [Walk.flip, Walk.edges, Walk.snoc, Walk.take, Walk.edgesOf] using hv

example : small.IsFDAG pairedSem (external.flip zero) :=
  (repeated_dag.restrict {0, 1} {Copy.mk 0 0}).flip_walk_of_no_prefix_extension paired_even
    external_fwalk (by decide)
    (by simp [external, Walk.edges, Walk.edgesOf, restrict, repeated, Occurrence.var])
    external_no_extension

-- A repeated original incidence is rejected, regardless of its new orientation and timestamp.
private def reused : DAG pairedInstance :=
  {repeated with arcs := insert ⟨port 0, 2, false⟩ repeated.arcs}

example : ¬ reused.IsFDAG pairedSem zero := by
  intro h
  have he := h.unique a (by decide) ⟨port 0, 2, false⟩ (by decide) rfl
  have ht := congrArg Arc.time he
  norm_num at ht

-- Different original constraints cannot receive the same timestamp, even as isolated copies.
example : ¬ ({repeated with copies := insert (Copy.mk 1 0) repeated.copies}).IsFDAG
    pairedSem zero := by
  intro h
  have he := h.ordered.1 ⟨0, 0⟩ (by decide) ⟨1, 0⟩ (by decide) rfl
  have hi := congrArg (fun c => c.constraint.val) he
  norm_num at hi

private def paritySem (_ : Unit) (xs : List Bool) : Bool := xs.count true % 2 == 0

private theorem parity_even : EdgeInstance.EvenConstraints paritySem pairedInstance := by
  intro i
  fin_cases i <;> exact {
    isDeltaMatroid := { nonempty := by change ∃ t, _; decide, exchange := by decide }
    parity_eq := by decide }

-- Even parity alone allows the forbidden cross-pair, violating condition 6.
example : ¬ repeated.IsFDAG paritySem zero := by
  intro h
  exact h.noShortcut a (by decide) c (by decide) rfl rfl (by decide)
    (by unfold ValidLabeling; decide)

private abbrev child : Arc pairedInstance := ⟨port 2, 0, false⟩
private def star : DAG pairedInstance := ⟨{0, 1, 2}, {⟨0, 0⟩}, {a, b, child}⟩

private theorem star_dag : star.IsFDAG paritySem zero := by
  refine ⟨by unfold ValidLabeling; decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Supported, star, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    decide
  · simp only [star, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    decide
  · simp [star, Occurrence.var]
  · refine ⟨by simp [star], ⟨Sum.elim (fun v => if v = 0 then 0 else 2) (fun _ => 1), ?_⟩⟩
    intro x y hxy
    rcases hxy with ⟨e, he, rfl, rfl⟩ | ⟨c, hc, d, hd, hcd, rfl, rfl⟩
    · rcases (show e = a ∨ e = b ∨ e = child from by
        simpa [star] using he) with rfl | rfl | rfl <;> decide
    · have hce : c = a.copy := Finset.mem_singleton.mp hc
      have hde : d = a.copy := Finset.mem_singleton.mp hd
      subst c; subst d
      exact (Nat.lt_irrefl _ hcd).elim
  · simp only [star, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, Arc.copy]
    unfold ValidLabeling
    simp only [true_implies, false_implies, and_true, Bool.false_eq_true]
    decide
  · simp [star]

-- Lemma 37 retains an additional outgoing child, and its new two-port exchange is feasible.
example : (star.reroot a b).IsFDAG paritySem (pairFlip zero a.occurrence b.occurrence) :=
  star_dag.reroot_earliest parity_even (by decide) (by decide) rfl rfl rfl
    (by simp [Earliest, star, Arc.copy])
    (by simp [star, Occurrence.var]) (by simp [star])

example : child ∈ (star.reroot a b).arcs := by decide

example : localTuple (pairFlip (pairFlip zero (port 0) (port 1)) (port 1) (port 2)) 0 =
    [true, false, true, false] := by decide

-- Timestamp order must also respect directed variable transitions between copies.
private abbrev backwardsOut : Arc pairedInstance := ⟨port 1, 2, false⟩
private abbrev backwardsIn : Arc pairedInstance :=
  ⟨⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩, 1, true⟩
private def backwards : DAG pairedInstance :=
  ⟨{0, 1, 2, 3}, {⟨0, 2⟩, ⟨1, 1⟩}, {backwardsOut, backwardsIn}⟩

-- Computable `DecidableEq` on `DAG.Copy` reduces under `module` opacity across equal copies,
-- distinct timestamps at the same constraint, and distinct constraints at the same timestamp.
example : a.copy = b.copy ∧ a.copy ≠ c.copy ∧ c.copy ≠ backwardsIn.copy := by decide

example : ¬ backwards.IsFDAG pairedSem zero := by
  intro h
  obtain ⟨rank, hr⟩ := h.ordered.2
  have hfirst : rank (.inr ⟨0, 2⟩) < rank (.inl 1) :=
    hr _ _ (Or.inl ⟨backwardsOut, by decide, rfl, rfl⟩)
  have hsecond : rank (.inl 1) < rank (.inr ⟨1, 1⟩) :=
    hr _ _ (Or.inl ⟨backwardsIn, by decide, rfl, rfl⟩)
  have htime : rank (.inr ⟨1, 1⟩) < rank (.inr ⟨0, 2⟩) :=
    hr _ _ (Or.inr ⟨⟨1, 1⟩, by decide, ⟨0, 2⟩, by decide, by decide, rfl, rfl⟩)
  omega

private def oddSem (_ : Unit) : List Bool → Bool
  | [a, b, c, d] => (a != b) && (c == d)
  | _ => false

private def odd : OccurrenceLabeling pairedInstance Bool := fun o => o.pos.val == 0

private theorem odd_even : EdgeInstance.EvenConstraints oddSem pairedInstance := by
  intro i
  fin_cases i <;> exact {
    isDeltaMatroid := { nonempty := by change ∃ t, _; decide, exchange := by decide }
    parity_eq := by decide }

example : (localTuple odd 0).count true = 1 := by decide

example : (⟨∅, ∅, ∅⟩ : DAG pairedInstance).IsFDAG oddSem odd :=
  isFDAG_empty (by unfold ValidLabeling; decide)

private theorem repeated_odd : repeated.IsFDAG oddSem odd := by
  refine ⟨by unfold ValidLabeling; decide, repeated_dag.supported, repeated_dag.unique,
    repeated_dag.indegree, repeated_dag.ordered, ?_, ?_⟩
  · simp only [repeated, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    simp [Arc.copy, ValidLabeling, Fin.forall_fin_succ, localTuple, pairFlip,
      flipOn_apply, pairedInstance, odd, oddSem, List.ofFn_succ]
  · simp only [repeated, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    simp [ValidLabeling, Fin.forall_fin_succ, localTuple, pairFlip,
      flipOn_apply, pairedInstance, odd, oddSem, List.ofFn_succ]

example : (repeated.reroot a b).IsFDAG oddSem (pairFlip odd a.occurrence b.occurrence) :=
  repeated_odd.reroot_earliest odd_even (by decide) (by decide) rfl rfl rfl earliest
    (by decide) (by decide)

private def chainSem (cross : Bool) : List Bool → Bool
  | [a, b, c, d] => if cross then (a == d) && (b == c) else (a == b) && (c == d)
  | _ => false

private abbrev chainInstance : CSP Bool (Fin 4) :=
  [⟨false, [0, 1, 2, 3]⟩, ⟨true, [0, 1, 2, 3]⟩]
private abbrev cp (i : Fin 2) (j : Fin 4) : Occurrence chainInstance :=
  ⟨i, ⟨j.val, by fin_cases i <;> exact j.isLt⟩⟩
private abbrev c0 : Arc chainInstance := ⟨cp 0 0, 0, true⟩
private abbrev c1 : Arc chainInstance := ⟨cp 0 1, 0, false⟩
private abbrev c2 : Arc chainInstance := ⟨cp 1 1, 1, true⟩
private abbrev c3 : Arc chainInstance := ⟨cp 1 2, 1, false⟩
private abbrev c4 : Arc chainInstance := ⟨cp 0 2, 2, true⟩
private abbrev c5 : Arc chainInstance := ⟨cp 0 3, 2, false⟩
private def chain : DAG chainInstance :=
  ⟨{0, 1, 2, 3}, {⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 2⟩}, {c0, c1, c2, c3, c4, c5}⟩
private def chainZero : OccurrenceLabeling chainInstance Bool := fun _ => false
private def chainWalk : Walk chainInstance :=
  ⟨0, [(cp 0 0, cp 0 1), (cp 1 1, cp 1 2), (cp 0 2, cp 0 3)]⟩
private def chainTime (o : Occurrence chainInstance) : ℕ :=
  if o.constraint.val = 1 then 1 else if o.pos.val < 2 then 0 else 2

example : EdgeInstance chainInstance := by
  unfold EdgeInstance
  decide

private theorem chain_even : EdgeInstance.EvenConstraints chainSem chainInstance := by
  intro i
  fin_cases i <;> exact {
    isDeltaMatroid := { nonempty := by change ∃ t, _; decide, exchange := by decide }
    parity_eq := by decide }

private theorem chain_dag : chain.IsFDAG chainSem chainZero := by
  refine ⟨by unfold ValidLabeling; decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Supported, chain, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    decide
  · simp only [chain, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    simp [cp]
  · simp [chain, Occurrence.var]
  · refine ⟨?_, ⟨Sum.elim (fun v => 2 * v.val) (fun c => 2 * c.time + 1), ?_⟩⟩
    · simp [chain]
    · intro x y hxy
      rcases hxy with ⟨e, he, rfl, rfl⟩ | ⟨c, hc, d, hd, hcd, rfl, rfl⟩
      · rcases (show e = c0 ∨ e = c1 ∨ e = c2 ∨ e = c3 ∨ e = c4 ∨ e = c5 from by
          simpa [chain] using he) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · simp only [chain, Finset.mem_insert, Finset.mem_singleton] at hc hd
        rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;> norm_num at *
  · simp [chain, Arc.copy, ValidLabeling, Fin.forall_fin_succ, localTuple,
      pairFlip, flipOn_apply, chainZero, chainSem, chainInstance, List.ofFn_succ]
  · simp [chain, ValidLabeling, Fin.forall_fin_succ, localTuple,
      pairFlip, flipOn_apply, chainZero, chainSem, chainInstance, List.ofFn_succ]

private theorem chain_directed : DirectedPath chain chainWalk chainTime := by
  refine ⟨?_, by decide, ?_, ?_, ?_⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, by decide⟩
  · intro s hs
    rcases (show s = (cp 0 0, cp 0 1) ∨ s = (cp 1 1, cp 1 2) ∨
        s = (cp 0 2, cp 0 3) from by simpa [chainWalk] using hs) with rfl | rfl | rfl <;> decide
  · intro s hs
    rcases (show s = (cp 0 0, cp 0 1) ∨ s = (cp 1 1, cp 1 2) ∨
        s = (cp 0 2, cp 0 3) from by simpa [chainWalk] using hs) with rfl | rfl | rfl <;> decide
  · simp [chainWalk, inArc, Arc.copy, chainTime]

-- This actual directed path visits original constraint 0 twice, at different timestamps.
example : chainWalk.IsFWalk chainSem chainZero :=
  chain_directed.isFWalk chain_dag chain_even
    (by simp [Walk.InternallyConsistent, chainWalk, Inconsistent, chainZero])
    (by decide)

example : ValidLabeling chainSem ((chainWalk.take 2).flip chainZero) :=
  chain_directed.valid_take chain_dag chain_even 2

example : localTuple (chainWalk.flip chainZero) 0 = [true, true, true, true] := by decide

end EdgeCSPDAGTest
