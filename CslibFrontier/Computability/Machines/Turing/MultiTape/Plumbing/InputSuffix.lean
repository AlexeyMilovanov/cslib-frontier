/-
Copyright (c) 2026 Samuel Schlesinger, Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Cursor
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.InputHead
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.RewindWork
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Id
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendCursor
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ReadInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Reader

/-!
# Streaming the input suffix and skipping a counted input prefix

After reading a framed header and skipping a unary count of symbols, the ordinary copy
machine streams the remaining suffix in one step per symbol.

## Main definitions

* `Turing.MultiTapeTM.skipCounted`: advance the input head by the count on a work tape.

## Main results

* `Turing.MultiTapeTM.transformsWordsAt_copyInput`: copy from an arbitrary input position.
* `Turing.MultiTapeTM.transformsWordsAt_skipCounted`: the skip saturates at the right boundary.
* `Turing.MultiTapeTM.transformsWordsAt_dropAfterFrame`: stream the suffix after the header
  and counted prefix.
-/

public section

namespace Turing.MultiTapeTM

/-- Starting after `i` symbols, `copyInput` emits the suffix and halts on the right marker. -/
theorem transformsWordsAt_copyInput {Symbol : Type*} (x : List Symbol) (i : ℕ)
    (hi : i ≤ x.length) :
    TransformsWordsAt copyInput x (i + 1) (x.length + 1) (fun _ => []) (fun _ => [])
      (x.drop i) (x.length - i + 1) 0 := by
  rintro input p ws out ⟨rfl, hp, rfl⟩
  refine ⟨⟨input.length + 1, Nat.lt_succ_self _⟩, fun _ => [], input.drop i, ?_,
    ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  · rw [show p = ⟨i + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le hi)⟩ from Fin.ext hp]
    clear hp p
    induction hi using Nat.decreasingInduction generalizing out with
    | self =>
      let cfg := wordsCfgAt (k := 0) input ⟨input.length + 1, by omega⟩ (some ()) (fun _ => []) out
      have hsym : cfg.inputSymbol = none :=
        inputSymbol_eq_none_of_boundary (Or.inr rfl)
      rw [Nat.sub_self, List.drop_length, List.append_nil]
      change copyInput.step cfg = _
      rw [step_of_state rfl, hsym]
      simp only [copyInput, MultiTapeMachine.toTM, MultiTapeMachine.copyInput,
        MultiTapeMachine.ofTr, tr_ofTr, MultiTapeMachine.Action.emptyOracleEquiv_step]
      tm_step [cfg, wordsCfgAt]
    | of_succ i hi ih =>
      let cfg := wordsCfgAt (k := 0) input ⟨i + 1, by omega⟩ (some ()) (fun _ => []) out
      have hsym : cfg.inputSymbol = some input[i] := inputSymbolInner i (Nat.add_comm i 1) hi
      have hstep : copyInput.step cfg =
          wordsCfgAt input ⟨i + 1 + 1, by omega⟩ (some ()) (fun _ => []) (out ++ [input[i]]) := by
        rw [step_of_state rfl, hsym]
        simp only [copyInput, MultiTapeMachine.toTM, MultiTapeMachine.copyInput,
          MultiTapeMachine.ofTr, tr_ofTr, MultiTapeMachine.Action.emptyOracleEquiv_step]
        tm_step [cfg, wordsCfgAt]
      rw [show input.length - i + 1 = input.length - (i + 1) + 1 + 1 by omega,
        runFrom, Function.iterate_succ_apply, hstep, ← runFrom, ih, List.drop_eq_getElem_cons hi]
      simp
  · exact (MultiTapeNTM.RunPath.space_le_mul_time_add_one _).trans_eq (Nat.zero_mul _)

/-- One-state machine with one work tape that advances the input head and the work head together
while the work tape reads `true`, and halts on the first other symbol. -/
private noncomputable def skipCountedOne : MultiTapeTM 1 Bool Unit :=
  MultiTapeTM.ofTr () fun _ _ work =>
    match work 0 with
    | some true =>
        { inputTape := 1, workTapes := fun _ => (none, 1), output := none, state := some () }
    | _ =>
        { inputTape := 0, workTapes := fun _ => (none, 0), output := none, state := none }

/-- Advance the input head by the unary count `L` written on work tape `i`, then rewind tape
`i`. -/
noncomputable def skipCounted {k : ℕ} (i : Fin k) :
    MultiTapeTM k Bool (Unit ⊕ RewindWorkState) :=
  (skipCountedOne.seq (rewindWork Bool)).extendTapes (tapeEmb i)

/-- If work tape `i` holds `true^L`, then from input-head position `p₀` (`p₀ ≤ |x| + 1`)
`skipCounted i` moves the input head to `min (|x| + 1) (p₀ + L)`, restores the work tapes and emits
nothing, in time `2 L + 3` and space `2 L + 4 + (k - 1)`. -/
theorem transformsWordsAt_skipCounted {k : ℕ} (i : Fin k) (x : List Bool)
    (ws₀ : Fin k → List Bool) (p₀ L : ℕ)
    (hp₀' : p₀ ≤ x.length + 1) (hws : ws₀ i = List.replicate L true) :
    TransformsWordsAt (skipCounted i) x p₀ (min (x.length + 1) (p₀ + L)) ws₀ ws₀ []
      (2 * L + 3) (2 * L + 4 + (k - 1)) := by
  let word := List.replicate L true
  have hOne : TransformsWordsAt (skipCountedOne.seq (rewindWork Bool)) x p₀
      (min (x.length + 1) (p₀ + L)) (fun _ => word) (fun _ => word) [] (2 * L + 3)
      (2 * L + 4) := by
    rintro input p ws out ⟨rfl, hp, rfl⟩
    let pos (j : ℕ) : Fin (input.length + 2) := ⟨min (input.length + 1) (p₀ + j), by omega⟩
    let cfg := wordsCfgAt (k := 1) input p (some ()) (fun _ => word) out
    have hprefix (j : ℕ) (hj : j ≤ L) :
        skipCountedOne.runFrom cfg j =
          ⟨some (), pos j, fun _ => tapeOfList word, fun _ => (j : ℤ), out⟩ := by
      induction j with
      | zero =>
        have hp' : pos 0 = p := Fin.ext (by simp [pos, min_eq_right hp₀', hp])
        simp [runFrom, cfg, hp', wordsCfgAt]
      | succ j ih =>
        have hbit : tapeOfList word (j : ℤ) = some true := by
          rw [tapeOfList_ofNat]
          simp [word, show j < L by omega]
        have hmove : moveInputPos (pos j) 1 = pos (j + 1) := by
          apply Fin.ext
          rw [val_moveInputPos_pos]
          simp only [pos]
          omega
        rw [runFrom, Function.iterate_succ_apply', ← runFrom, ih (by omega), step_of_state rfl]
        tm_step [skipCountedOne, hbit, hmove]
    let mid : Cfg 1 Bool Unit input :=
      ⟨none, pos L, fun _ => tapeOfList word, fun _ => (L : ℤ), out⟩
    have hscan : skipCountedOne.runFrom cfg (L + 1) = mid := by
      have hblank : tapeOfList word (L : ℤ) = none := by simp [tapeOfList_ofNat, word]
      rw [runFrom, Function.iterate_succ_apply', ← runFrom, hprefix L le_rfl, step_of_state rfl]
      tm_step [skipCountedOne, hblank, mid]
    have hrewind := runFrom_rewindWork_none (Symbol := Bool) (pos L) (tapeOfList word) out
      (w := word) rfl (p := L) (by simp [word])
    refine ⟨pos L, fun _ => word, [], ?_, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    · have hrun := runFrom_seq hscan rfl hrewind rfl
      rw [show 2 * L + 3 = (L + 1) + (L + 2) by omega, List.append_nil]
      exact hrun
    · exact (MultiTapeNTM.RunPath.space_le_mul_time_add_one _).trans_eq
        (show 1 * (2 * L + 3 + 1) = 2 * L + 4 by omega)
  exact hOne.extendTapes (tapeEmb i) (by simp [word, hws]) (by simp [word, hws])
    (fun _ _ => rfl)

/-- Read the framed word `u` onto a blank tape, skip `L` symbols of `z`, and copy the rest.
The time charge for the suffix has leading coefficient one, even when `L > z.length`. -/
theorem transformsWordsAt_dropAfterFrame {k : ℕ} (i dest : Fin k) (hi : i ≠ dest)
    (u z : List Bool) (L : ℕ) (ws : Fin k → List Bool)
    (hwi : ws i = List.replicate L true) (hwd : ws dest = []) :
    TransformsWordsAt
      (((appendRead frameValueReader dest).seq (skipCounted i)).seq
        (copyInput.extendTapes (noTapes k)))
      (delimit u ++ z) 1 ((delimit u ++ z).length + 1) ws (Function.update ws dest u)
      (z.drop L) (z.length + 4 * (u.length + L + k + 1)) (4 * (u.length + L + k + 1)) := by
  let x := delimit u ++ z
  let m := (delimit u).length
  let ws' := Function.update ws dest u
  have hx : x.length = m + z.length := List.length_append
  have hr : frameValueReader.read frameValueReader.q₀ x = (u, m) := read_frameValueReader u z
  have hread := transformsTapesAt_appendRead frameValueReader dest x ⟨1, by simp⟩ (by simp) []
  simp only [Nat.sub_self, List.drop_zero, hr, List.nil_append, List.length_nil] at hread
  have hframe : TransformsWordsAt (appendRead frameValueReader dest) x 1 (1 + m) ws ws' []
      (1 + (m + 1 + (u.length + 2))) (u.length + 2 + (k - 1)) :=
    hread.wordsAt (fun _ h => ⟨rfl, h, hwd⟩) (fun _ _ _ _ _ h => h)
  let j := min z.length L
  have hskip := transformsWordsAt_skipCounted i x ws' (1 + m) L (by omega)
    (by simp [ws', hi, hwi])
  rw [show min (x.length + 1) (1 + m + L) = m + j + 1 by dsimp [j]; omega] at hskip
  have hcopy := (transformsWordsAt_copyInput x (m + j) (by dsimp [j]; omega)).extendTapes
    (noTapes k) (big := ws') (big' := ws') (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun _ _ => rfl)
  have hdrop : x.drop (m + j) = z.drop L := by
    rw [← List.drop_drop, List.drop_left' (show (delimit u).length = m from rfl)]
    rcases le_total L z.length with h | h
    · rw [show j = L from min_eq_right h]
    · simp [j, min_eq_left h, List.drop_eq_nil_of_le h]
  rw [hdrop] at hcopy
  have hm : m = 2 * u.length + 1 := length_delimit u
  have hk : i.val ≠ dest.val := fun h => hi (Fin.ext h)
  exact ((hframe.seq hskip).seq hcopy).mono (by omega) (by omega)

end Turing.MultiTapeTM
