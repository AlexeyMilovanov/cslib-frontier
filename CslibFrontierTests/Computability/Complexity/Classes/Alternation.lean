/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Copyright (c) 2026 vhalan anandarajah. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger, vhalan anandarajah
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Alternation.MidpointCertificates
import CslibFrontier.Computability.Complexity.Classes.Alternation.Unambiguous

/-!
# Alternation Concrete Witnesses

Consolidated midpoint-certificate evaluations and unambiguous alternating machine boundary
witnesses.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.MidpointCertificates

open Cslib.Complexity Cslib.Reachability

example : midpointCheck Nat.succ 2 1 5 := (midpointCheck_iff _ _ _ _).mpr (by decide)
example : ¬ midpointCheck Nat.succ 2 1 4 := by rw [midpointCheck_iff]; decide

example : (midpointBlocks 8 3).length = 6 ∧ (midpointBlocks 8 3).sum = 27 := by
  rw [midpointBlocks_length, midpointBlocks_sum]
  decide

example : Alternation true (midpointBlocks 2 2)
    (fun z => midpointVerify (List.map Bool.not) 2 2 [true, false] [true, false] z = true) := by
  apply (alternation_midpointVerify_iff (List.map Bool.not) 2 2 [true, false] [true, false]
    (fun _ h => by simpa only [List.length_map] using h) rfl).mpr
  rw [midpointCheck_iff]
  decide

-- On this transcript the first half succeeds and the second half fails.
example :
    midpointVerify (List.map Bool.not) 2 1 [true, false] [false, true] [false, true, false] = true ∧
    midpointVerify (List.map Bool.not) 2 1 [true, false] [false, true] [false, true, true] =
      false := by
  decide

example : reach (fun a b => decide (a.map Bool.not = b)) 1 1 [true] [true] = true := by
  apply reach_of_midpointCheck (List.map Bool.not) 1 1 [true] [true]
  · intro a h
    simpa only [List.length_map] using h
  · rfl
  · rw [midpointCheck_iff]
    decide

-- A zero-step walk can succeed where the one-step deterministic check fails.
example : reach (fun a b => decide (a.map Bool.not = b)) 1 0 [true] [true] = true ∧
    ¬ midpointCheck (List.map Bool.not) 0 [true] [true] := by
  simp [reach, midpointCheck]

end CslibFrontierTests.MidpointCertificates

namespace CslibFrontierTests.Alternation.Unambiguous

open Cslib.Complexity Turing
open Turing.MultiTapeTM (encBits PolyBounded)

/-- One-state existential machine that emits its move bit and halts. -/
private def emitMove : MultiTapeATM 0 Bool Unit where
  toPTM :=
    { initial := ()
      tr := fun _ _ _ _ b => .step ⟨0, Fin.elim0, some b, none⟩ Empty.elim Empty.elim }
  universal _ := false

private theorem next_emitMove (b : Bool) (input : List Bool) :
    (emitMove.next b (emitMove.toPTM.toNTM.initCfg input)).state = none ∧
      (emitMove.next b (emitMove.toPTM.toNTM.initCfg input)).output = [b] := by
  rw [MultiTapeATM.next_of_state _ (q := ()) rfl]
  exact ⟨rfl, rfl⟩

private theorem runsInTime_emitMove (input : List Bool) :
    emitMove.toPTM.toNTM.RunsInTime input 1 := by
  refine emitMove.toPTM.runsInTime_iff_stepCoins.mpr fun coins hlen => ?_
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hlen
  exact (next_emitMove b input).1

-- The two moves emit distinct answers, so there is exactly one accepting move.
example : (Set.univ : Set (List Bool)) ∈ UAP encBits := by
  refine ⟨_, PolyBounded.const 1, 0, Unit, inferInstance, emitMove, fun a => ?_, fun input => ?_⟩
  · refine ⟨runsInTime_emitMove a, iff_of_true trivial ?_⟩
    exact ⟨1, (emitMove.acceptsWithin_succ_of_existential (q := ()) rfl rfl).mpr
      ⟨true, (next_emitMove true a).1, (next_emitMove true a).2⟩⟩
  · refine ⟨?_, fun _ => trivial⟩
    rintro ⟨h, _⟩
    rw [MultiTapeATM.AcceptsWithin] at h
    have out := h.2
    rw [(next_emitMove false (encBits input)).2] at out
    cases out

/-- Words whose first bit is `true`. -/
private def firstBitLang : Set (List Bool) := {w | w.headD false = true}

/-- One-state existential machine that reads the first input symbol and halts in one step,
emitting `[false]` on move `false` and `[sym.getD false]` on move `true`. -/
private def readFirstUAP : MultiTapeATM 0 Bool Unit where
  toPTM :=
    { initial := ()
      tr := fun _ sym _ _ b =>
        .step ⟨0, Fin.elim0, some (b && sym.getD false), none⟩ Empty.elim Empty.elim }
  universal _ := false

private theorem next_readFirstUAP (b : Bool) (input : List Bool) :
    (readFirstUAP.next b (readFirstUAP.toPTM.toNTM.initCfg input)).state = none ∧
      (readFirstUAP.next b (readFirstUAP.toPTM.toNTM.initCfg input)).output =
        [b && input.headD false] := by
  rw [MultiTapeATM.next_of_state _ (q := ()) rfl]
  cases input <;> exact ⟨rfl, rfl⟩

private theorem runsInTime_readFirstUAP (input : List Bool) :
    readFirstUAP.toPTM.toNTM.RunsInTime input 1 := by
  refine readFirstUAP.toPTM.runsInTime_iff_stepCoins.mpr fun coins hlen => ?_
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hlen
  exact (next_readFirstUAP b input).1

private theorem decidesInTime_readFirstUAP :
    readFirstUAP.DecidesInTime encBits firstBitLang fun _ => 1 := fun a => by
  refine ⟨runsInTime_readFirstUAP a, ?_⟩
  change a ∈ firstBitLang ↔ readFirstUAP.Accepts a
  rw [MultiTapeATM.accepts_iff_acceptsWithin (runsInTime_readFirstUAP a),
    readFirstUAP.acceptsWithin_succ_of_existential (q := ()) rfl rfl]
  constructor
  · intro ha
    refine ⟨true, (next_readFirstUAP true a).1, ?_⟩
    rw [(next_readFirstUAP true a).2, show a.headD false = true from ha]
    rfl
  · rintro ⟨b, -, hout⟩
    rw [(next_readFirstUAP b a).2] at hout
    exact (Bool.and_eq_true _ _ |>.mp (List.head_eq_of_cons_eq hout)).2

private theorem unambiguousWithin_readFirstUAP (input : List Bool) :
    readFirstUAP.UnambiguousWithin 1 (readFirstUAP.toPTM.toNTM.initCfg input) := by
  refine ⟨?_, fun _ => trivial⟩
  rintro ⟨hfalse, _⟩
  have hout := hfalse.2
  rw [(next_readFirstUAP false input).2] at hout
  cases hout

-- Concrete input-reading witness in `UAP`: `[true]` is accepted uniquely via move `true`, while
-- `[false]` and `[]` are rejected on both moves; the complement is also in `UAP`.
example :
    [true] ∈ firstBitLang ∧ [false] ∉ firstBitLang ∧ ([] : List Bool) ∉ firstBitLang ∧
    readFirstUAP.Accepts [true] ∧ ¬ readFirstUAP.Accepts [false] ∧
    readFirstUAP.UnambiguousWithin 1 (readFirstUAP.toPTM.toNTM.initCfg [true]) ∧
    readFirstUAP.UnambiguousWithin 1 (readFirstUAP.toPTM.toNTM.initCfg [false]) ∧
    firstBitLang ∈ UAP encBits ∧
    firstBitLangᶜ ∈ UAP encBits := by
  have hUAP : firstBitLang ∈ UAP encBits :=
    ⟨_, PolyBounded.const 1, 0, Unit, inferInstance, readFirstUAP, decidesInTime_readFirstUAP,
      fun input => unambiguousWithin_readFirstUAP (encBits input)⟩
  have haccTrue : readFirstUAP.Accepts [true] := (decidesInTime_readFirstUAP [true]).2.mp rfl
  have hrejFalse : ¬ readFirstUAP.Accepts [false] := fun h => by
    have := (decidesInTime_readFirstUAP [false]).2.mpr h
    simp [firstBitLang] at this
  exact ⟨rfl, by simp [firstBitLang], by simp [firstBitLang], haccTrue, hrejFalse,
    unambiguousWithin_readFirstUAP [true], unambiguousWithin_readFirstUAP [false],
    hUAP, compl_mem_UAP_iff.mpr hUAP⟩

/-- The existential root can accept immediately. Its other move leads to a universal node
with two rejecting children, which violates global unambiguity. -/
private def hiddenAmbiguity : MultiTapeATM 0 Bool Bool where
  toPTM :=
    { initial := false
      tr := fun q _ _ _ b =>
        if q then .step ⟨0, Fin.elim0, some false, none⟩ Empty.elim Empty.elim
        else if b then .step ⟨0, Fin.elim0, some true, none⟩ Empty.elim Empty.elim
        else .step ⟨0, Fin.elim0, none, some true⟩ Empty.elim Empty.elim }
  universal := id

example (input : List Bool) :
    hiddenAmbiguity.AcceptsWithin 2 (hiddenAmbiguity.toPTM.toNTM.initCfg input) ∧
    ¬ hiddenAmbiguity.UnambiguousWithin 2 (hiddenAmbiguity.toPTM.toNTM.initCfg input) := by
  let init := hiddenAmbiguity.toPTM.toNTM.initCfg input
  let bad := hiddenAmbiguity.next false init
  have hbad : bad.state = some true := by
    dsimp only [bad]
    rw [hiddenAmbiguity.next_of_state (q := false) rfl]
    rfl
  have good : (hiddenAmbiguity.next true init).state = none ∧
      (hiddenAmbiguity.next true init).output = [true] := by
    rw [hiddenAmbiguity.next_of_state (q := false) rfl]
    exact ⟨rfl, rfl⟩
  have rejects (b : Bool) : ¬ hiddenAmbiguity.AcceptsWithin 0 (hiddenAmbiguity.next b bad) := by
    rw [MultiTapeATM.AcceptsWithin, hiddenAmbiguity.next_of_state hbad]
    rintro ⟨_, hout⟩
    have oldOut : bad.output = [] := by
      dsimp only [bad]
      rw [hiddenAmbiguity.next_of_state (q := false) rfl]
      rfl
    change bad.output ++ [false] = [true] at hout
    rw [oldOut] at hout
    cases hout
  constructor
  · refine ⟨true, ?_⟩
    rw [MultiTapeATM.AcceptsWithin, good.1]
    exact good.2
  · intro h
    have child := h.2 false
    change hiddenAmbiguity.UnambiguousWithin 1 bad at child
    rw [MultiTapeATM.UnambiguousWithin, hbad] at child
    rcases child.1 with h | h
    · exact rejects false h
    · exact rejects true h

end CslibFrontierTests.Alternation.Unambiguous
