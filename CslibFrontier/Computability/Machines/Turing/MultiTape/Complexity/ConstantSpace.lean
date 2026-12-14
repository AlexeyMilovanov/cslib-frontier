/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import Mathlib.Computability.DFA
import Cslib.Computability.Languages.RegularLanguage
import CslibFrontier.Computability.Machines.Turing.MultiTape.ConfigBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Deterministic
import Mathlib.Basic.Finite.Sum

/-!
# Constant-space multi-tape Turing machines and regular languages

A finite-state multi-tape Turing machine with a read-only two-way input tape, `k` two-way work
tapes and a write-only output tape recognizes a language within constant work-tape space `B` if and
only if the language is regular (`Language.IsRegular`).

* **Upper bound (`Turing.MultiTapeTM.decidableInTimeAndSpace_zeroSpace_of_isRegular`):** every
  regular binary language is decided by a zero-work-tape deterministic machine (`k = 0`) in time
  `n + 1` and space `0` by scanning the input once from left to right and emitting the acceptance
  bit at the right input boundary.
* **Lower bound (`Turing.MultiTapeNTM.isRegular_of_constSpace`):** any nondeterministic (hence also
  any deterministic) finite-state multi-tape machine whose computation paths visit at most `B`
  work-tape cells on every input `w` is simulated by a finite-state two-way nondeterministic
  automaton (`Cslib.Automata.TwoWayNA`) over the input alphabet augmented with left and right
  endmarkers. Its states record the bounded work-tape storage (`Turing.BoundedStorage`) together
  with the emitted output clamped to length at most one (`[]`, `[s]`, or length `≥ 2`), which
  suffices to check `output = [yes]`. Upstream `Cslib.Language.IsRegular.iff_twoWayNA` gives
  regularity of the endmarked language, and a finite-state DFA pullback strips the endmarkers.

## Main results

* `Turing.MultiTapeTM.decidableInTimeAndSpace_zeroSpace_of_isRegular`: every regular binary
  language is decidable in linear time `n + 1` and zero work-tape space.
* `Turing.MultiTapeNTM.isRegular_of_constSpace`: any language recognized by a finite-state
  `MultiTapeNTM` within constant work-tape space `B` (halting with output `[yes]`) is regular.

## References

* [J. C. Shepherdson, *The reduction of two-way automata to one-way automata*][Shepherdson1959];
  text not inspected firsthand, so no theorem number or page is cited.
* [M. Y. Vardi, *A Note on the Reduction of Two-Way Automata to One-Way Automata*][Vardi1989];
  text not inspected firsthand, so no theorem number or page is cited.
* [C. S. Calude, J. Hromkovič, *Complexity: A Language-Theoretic Point of
  View*][CaludeHromkovic1997]; text not inspected firsthand, so no section or theorem number is
  cited.
-/

public section

open Cslib Cslib.Automata Cslib.Automata.Acceptor

namespace Turing

/-! ### Regular languages in zero work-tape space -/

namespace MultiTapeTM

/-- A zero-work-tape deterministic machine that simulates a DFA over `Bool` by scanning the input
tape once left to right and emitting the acceptance bit at the right boundary. -/
private def ofDFA {State : Type*} (M : DFA Bool State) [DecidablePred (· ∈ M.accept)] :
    MultiTapeTM 0 Bool State :=
  MultiTapeTM.ofTr M.start fun q inp _ =>
    match inp with
    | some b =>
      { inputTape := .pos
        workTapes := Fin.elim0
        output := none
        state := some (M.step q b) }
    | none =>
      { inputTape := 0
        workTapes := Fin.elim0
        output := some (decide (q ∈ M.accept))
        state := none }

private lemma runFrom_ofDFA {State : Type*} (M : DFA Bool State) [DecidablePred (· ∈ M.accept)]
    (w : List Bool) :
    ∀ i (hi : i ≤ w.length),
      (ofDFA M).runFrom ((ofDFA M).initCfg w) i =
        ⟨some (M.evalFrom M.start (w.take i)), ⟨1 + i, by omega⟩,
          Fin.elim0, Fin.elim0, []⟩ := by
  intro i hi
  induction i with
  | zero =>
    change (ofDFA M).initCfg w = _
    apply Cfg.ext_zero_tapes
    · rfl
    · simp [MultiTapeNTM.initCfg, Cfg.init]
    · rfl
  | succ i ih =>
    have hi' : i < w.length := by omega
    rw [runFrom_succ, ih (by omega), step_of_state rfl]
    have hsym : (⟨some (M.evalFrom M.start (w.take i)), ⟨1 + i, by omega⟩,
        Fin.elim0, Fin.elim0, []⟩ : Cfg 0 Bool State w).inputSymbol = some w[i] :=
      inputSymbolInner i rfl hi'
    rw [hsym]
    apply Cfg.ext_zero_tapes
    · simp only [ofDFA, tr_ofTr, Action.apply_state, List.take_succ_eq_append_getElem hi',
        DFA.evalFrom_append_singleton]
    · simp only [ofDFA, tr_ofTr, Action.apply_inputPos]
      rw [moveInputPos_pos_of_ne_right _ (by simp; omega)]
      exact Fin.ext (by simp; omega)
    · simp only [ofDFA, tr_ofTr, Action.apply_output, Option.toList_none, List.append_nil]

/-- Every regular binary language is decidable by a zero-work-tape deterministic machine in linear
time `n + 1` and zero work-tape space. -/
theorem decidableInTimeAndSpace_zeroSpace_of_isRegular {L : Language Bool} (hL : L.IsRegular) :
    DecidableInTimeAndSpace L encBits (fun w => w.length + 1) (fun _ => 0) := by
  classical
  obtain ⟨State, hfin, M, rfl⟩ := hL
  refine ⟨0, State, Fintype.finite hfin, ofDFA M, fun w => ?_⟩
  have hlen := runFrom_ofDFA M w w.length le_rfl
  have hhalt : (ofDFA M).runFrom ((ofDFA M).initCfg w) (w.length + 1) =
      ⟨none, ⟨1 + w.length, by omega⟩, Fin.elim0, Fin.elim0,
        [decide (M.eval w ∈ M.accept)]⟩ := by
    rw [runFrom_succ, hlen, step_of_state rfl]
    have hsym : (⟨some (M.evalFrom M.start (w.take w.length)), ⟨1 + w.length, by omega⟩,
        Fin.elim0, Fin.elim0, []⟩ : Cfg 0 Bool State w).inputSymbol = none :=
      inputSymbol_eq_none_of_boundary (Or.inr (by simp; omega))
    rw [hsym]
    apply Cfg.ext_zero_tapes
    · simp only [ofDFA, tr_ofTr, Action.apply_state]
    · simp only [ofDFA, tr_ofTr, Action.apply_inputPos]
      exact moveInputPos_zero _
    · simp only [ofDFA, tr_ofTr, Action.apply_output, List.take_length, Option.toList_some,
        List.nil_append, DFA.eval]
      rfl
  have hind : [decide (M.eval w ∈ M.accept)] = [indicator M.accepts w] := by
    by_cases h : M.evalFrom M.start w ∈ M.accept <;>
      simp [indicator, DFA.accepts, DFA.acceptsFrom, DFA.eval, h]
  have hstate : ((ofDFA M).runFrom ((ofDFA M).initCfg w) (w.length + 1)).Halted := by
    change ((ofDFA M).runFrom ((ofDFA M).initCfg w) (w.length + 1)).state = none
    rw [hhalt]
  have hout : ((ofDFA M).runFrom ((ofDFA M).initCfg w) (w.length + 1)).output =
      [indicator M.accepts w] := by
    rw [hhalt, hind]
  refine ⟨⟨w.length + 1, hstate, hout⟩, runsInTime_of_halted hstate,
    MultiTapeNTM.runsInSpace_zero_tapes _ _ _⟩

end MultiTapeTM

/-! ### Constant-space nondeterministic machines decide only regular languages -/

namespace MultiTapeNTM

section ConstSpace

/-- Input alphabet augmented with distinct left and right endmarkers. -/
private inductive Marked (Symbol : Type*) where
  | leftEnd
  | sym (a : Symbol)
  | rightEnd

/-- Surround a word with left and right endmarkers. -/
private def mark {Symbol : Type*} (w : List Symbol) : List (Marked Symbol) :=
  .leftEnd :: w.map .sym ++ [.rightEnd]

private lemma length_mark {Symbol : Type*} (w : List Symbol) :
    (mark w).length = w.length + 2 := by
  simp [mark]

/-- The marked tape cell at input head position `p : Fin (w.length + 2)`. -/
private def markAt {Symbol : Type*} (w : List Symbol) (p : Fin (w.length + 2)) : Marked Symbol :=
  if h₀ : p.val = 0 then .leftEnd
  else if h₁ : p.val = w.length + 1 then .rightEnd
  else .sym w[p.val - 1]

private lemma getElem?_mark {Symbol : Type*} (w : List Symbol) (p : Fin (w.length + 2)) :
    (mark w)[p.val]? = some (markAt w p) := by
  have hlt : p.val < (mark w).length := by rw [length_mark]; exact p.isLt
  rw [List.getElem?_eq_getElem hlt]
  congr 1
  rcases p with ⟨i, hi⟩
  dsimp only [markAt]
  split_ifs with h₀ h₁
  · subst h₀; rfl
  · subst h₁
    simp [mark, List.getElem_append_right]
  · simp only [mark, List.cons_append]
    cases i with
    | zero => exact absurd rfl h₀
    | succ j =>
      simp only [List.getElem_cons_succ, Nat.add_sub_cancel]
      rw [List.getElem_append_left (by simp; omega), List.getElem_map]

/-- The input symbol read by a `MultiTapeNTM` at a marked tape cell. -/
private def Marked.toInputSymbol {Symbol : Type*} : Marked Symbol → Option Symbol
  | .leftEnd => none
  | .sym a => some a
  | .rightEnd => none

/-- Movement clamped at the left and right endmarkers to match `Turing.moveInputPos`. -/
private def Marked.clampMove {Symbol : Type*} : Marked Symbol → SignType → SignType
  | .leftEnd, .neg => .zero
  | .rightEnd, .pos => .zero
  | _, m => m

private lemma toInputSymbol_mark {k : ℕ} {Symbol State : Type*} {w : List Symbol}
    (c : Cfg k Symbol State w) :
    (markAt w c.inputPos).toInputSymbol = c.inputSymbol := by
  dsimp only [markAt]
  split_ifs with h₀ h₁
  · exact (inputSymbol_eq_none_of_boundary (Or.inl h₀)).symm
  · exact (inputSymbol_eq_none_of_boundary (Or.inr h₁)).symm
  · have hpos : c.inputPos.val = 1 + (c.inputPos.val - 1) := by omega
    have hlt : c.inputPos.val - 1 < w.length := by have := c.inputPos.isLt; omega
    exact (inputSymbolInner (c.inputPos.val - 1) hpos hlt).symm

private lemma clampMove_mark {Symbol : Type*} (w : List Symbol) (p : Fin (w.length + 2))
    (m : SignType) :
    ((moveInputPos p m).val : ℤ) =
      (p.val : ℤ) + ((Marked.clampMove (markAt w p) m).cast : ℤ) := by
  have hval := val_moveInputPos_eq p m
  have := p.isLt
  dsimp only [markAt]
  split_ifs with h₀ h₁ <;> cases m <;> simp [Marked.clampMove] at hval ⊢ <;> omega

/-- Output tape contents clamped to length at most one (`[]`, `[s]`, or length `≥ 2`). -/
private inductive ClampedOut (Symbol : Type*) where
  | empty
  | single (s : Symbol)
  | long

private def ClampedOut.push {Symbol : Type*} : ClampedOut Symbol → Option Symbol → ClampedOut Symbol
  | o, none => o
  | .empty, some s => .single s
  | .single _, some _ => .long
  | .long, some _ => .long

private def ClampedOut.ofList {Symbol : Type*} : List Symbol → ClampedOut Symbol
  | [] => .empty
  | [s] => .single s
  | _ :: _ :: _ => .long

private lemma ClampedOut.ofList_append_toList {Symbol : Type*} (l : List Symbol)
    (o : Option Symbol) :
    ClampedOut.ofList (l ++ o.toList) = (ClampedOut.ofList l).push o := by
  cases l with
  | nil => cases o <;> rfl
  | cons a t =>
    cases t with
    | nil => cases o <;> rfl
    | cons b t' => cases o <;> rfl

private lemma ClampedOut.ofList_eq_single_iff {Symbol : Type*} {l : List Symbol} {s : Symbol} :
    ClampedOut.ofList l = .single s ↔ l = [s] := by
  cases l with
  | nil => simp [ClampedOut.ofList]
  | cons a t =>
    cases t with
    | nil => simp [ClampedOut.ofList]
    | cons b t' => simp [ClampedOut.ofList]

private instance {Symbol : Type*} [Finite Symbol] : Finite (ClampedOut Symbol) := by
  refine Finite.of_injective (fun o : ClampedOut Symbol =>
    match o with
    | .empty => (none : Option (Option Symbol))
    | .single s => some (some s)
    | .long => some none) ?_
  intro a b h
  cases a <;> cases b <;> simp_all

/-- Control states of the two-way nondeterministic automaton simulating a space-`B` machine. -/
private inductive SimState (k : ℕ) (Symbol State : Type*) (B : ℕ) where
  | init
  | run (st : BoundedStorage Symbol State (fun _ : Fin k => B)) (out : ClampedOut Symbol)
  | sweep
  | done

private instance {k : ℕ} {Symbol State : Type*} {B : ℕ} [Finite Symbol] [Finite State] :
    Finite (SimState k Symbol State B) := by
  refine Finite.of_injective (fun q : SimState k Symbol State B =>
    match q with
    | .init => Sum.inl false
    | .sweep => Sum.inl true
    | .done => Sum.inr none
    | .run st out => Sum.inr (some (st, out))) ?_
  intro a b h
  cases a <;> cases b <;> simp_all

/-- Two-way nondeterministic automaton simulating `ntm` within work-tape window `B` on endmarked
words `mark w`. -/
private def simTwoWayNA {k : ℕ} {Symbol State : Type*} (ntm : MultiTapeNTM k Symbol State)
    (B : ℕ) (yes : Symbol) : TwoWayNA (SimState k Symbol State B) (Marked Symbol) where
  start := {.init}
  accept := {.done}
  Tr q x m q' :=
    match q, q' with
    | .init, .run b .empty =>
      x = .leftEnd ∧ m = .pos ∧
        b = (Storage.init ntm.q₀ : Storage Symbol State k).toBounded (fun _ : Fin k => B)
    | .run b out, .run b' out' =>
      ∃ (st : State) (action : Action k Symbol State),
        let s := Storage.ofBounded b
        s.state = some st ∧
        ntm.Tr st x.toInputSymbol (fun i => s.workTapes i (s.workTapePos i)) action ∧
        m = x.clampMove action.inputTape ∧
        (action.applyStorage s).FitsIn (fun _ : Fin k => B) ∧
        b' = (action.applyStorage s).toBounded (fun _ : Fin k => B) ∧
        out' = out.push action.output
    | .run b (.single s), .sweep => b.1 = none ∧ s = yes ∧ m = .zero
    | .sweep, .sweep => (x = .leftEnd ∨ ∃ a, x = .sym a) ∧ m = .pos
    | .sweep, .done => x = .rightEnd ∧ m = .pos
    | _, _ => False

private lemma simTwoWayNA_sweep_accept {k : ℕ} {Symbol State : Type*}
    (ntm : MultiTapeNTM k Symbol State) (B : ℕ) (yes : Symbol) (w : List Symbol) :
    ∀ (d : ℕ) (p : Fin ((mark w).length + 1)),
      p.val < (mark w).length → p.val + d = (mark w).length →
      ∃ μs, ((simTwoWayNA ntm B yes).toCfgNA (mark w)).MTr
        ⟨mark w, .sweep, p⟩ μs ⟨mark w, .done, Fin.last _⟩ := by
  intro d
  induction d with
  | zero => intro p hp hd; omega
  | succ d ih =>
    intro p hp hd
    have hlen : (mark w).length = w.length + 2 := length_mark w
    by_cases hlast : d = 0
    · subst hlast
      have hp_eq : p.val = w.length + 1 := by omega
      have hget : (mark w)[p.val]? = some .rightEnd := by
        simpa [hp_eq, markAt] using getElem?_mark w ⟨p.val, by omega⟩
      have htr : ((simTwoWayNA ntm B yes).toCfgNA (mark w)).Tr
          ⟨mark w, .sweep, p⟩ (.rightEnd, .pos) ⟨mark w, .done, Fin.last _⟩ :=
        ⟨rfl, hget.symm, ⟨rfl, rfl⟩, by simp [Fin.val_last, hlen, hp_eq]; omega⟩
      exact ⟨[(.rightEnd, .pos)], LTS.MTr.stepL htr LTS.MTr.refl⟩
    · let x := markAt w ⟨p.val, by omega⟩
      have hx : x = .leftEnd ∨ ∃ a, x = .sym a := by
        dsimp only [x, markAt]
        split_ifs with h₀ h₁
        · exact Or.inl rfl
        · omega
        · exact Or.inr ⟨_, rfl⟩
      let p' : Fin ((mark w).length + 1) := ⟨p.val + 1, by omega⟩
      obtain ⟨μs, hμs⟩ := ih p' (by simp [p']; omega) (by simp [p']; omega)
      have htr : ((simTwoWayNA ntm B yes).toCfgNA (mark w)).Tr
          ⟨mark w, .sweep, p⟩ (x, .pos) ⟨mark w, .sweep, p'⟩ :=
        ⟨rfl, (getElem?_mark w ⟨p.val, by omega⟩).symm, ⟨hx, rfl⟩, by simp [p']⟩
      exact ⟨(x, .pos) :: μs, LTS.MTr.stepL htr hμs⟩

/-- Map a `MultiTapeNTM` configuration on `w` to the corresponding `.run` configuration of
`simTwoWayNA` on `mark w`. -/
private def toSimCfg {k : ℕ} {Symbol State : Type*} {B : ℕ} {w : List Symbol}
    (c : Cfg k Symbol State w) :
    TwoWayNACfg (SimState k Symbol State B) (Marked Symbol) :=
  ⟨mark w, .run (c.storage.toBounded (fun _ => B)) (ClampedOut.ofList c.output),
    ⟨c.inputPos.val, by rw [length_mark]; omega⟩⟩

private lemma simTwoWayNA_forward {k : ℕ} {Symbol State : Type*}
    {ntm : MultiTapeNTM k Symbol State} {B : ℕ} {yes : Symbol} {w : List Symbol}
    (hSpace : ntm.RunsInSpace w B)
    (p : ntm.ComputationPath w) (hhalt : p.last.Halted) (hout : p.last.output = [yes]) :
    Acceptor.Accepts (simTwoWayNA ntm B yes) (mark w) := by
  have hfits : ∀ c ∈ p.toRunPath, c.storage.FitsIn (fun _ : Fin k => B) := by
    rintro _ ⟨i, rfl⟩
    exact Storage.FitsIn_mono (fun j =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (hSpace p))
      (p.storage_fitsIn_at i)
  obtain ⟨q, hq_head, hq_last, -, hq_sub⟩ := RunPath.exists_running p.toRunPath hhalt
  have hrun_mtr : ∀ (r : RelSeries (ntm.runningStepRel w)),
      (∀ c ∈ r, c ∈ p.toRunPath) →
      ∃ μs, ((simTwoWayNA ntm B yes).toCfgNA (mark w)).MTr
        (toSimCfg (B := B) r.head) μs (toSimCfg (B := B) r.last) := by
    intro r hr
    induction r using RelSeries.inductionOn' with
    | singleton _ => exact ⟨[], LTS.MTr.refl⟩
    | snoc r c' hstep ih =>
      obtain ⟨μs, hμs⟩ := ih fun d hd => hr d (RelSeries.mem_snoc.mpr (Or.inl hd))
      obtain ⟨hnot_halt, hstep_ntm⟩ := hstep
      rcases hst : r.last.state with _ | st
      · exact absurd hst hnot_halt
      simp only [Step, hst] at hstep_ntm
      obtain ⟨action, hTr, rfl⟩ := hstep_ntm
      have hfits_last := hfits r.last
        (hr r.last (RelSeries.mem_snoc.mpr (Or.inl (RelSeries.last_mem _))))
      have hfits_next := hfits (action.apply r.last)
        (hr _ (RelSeries.mem_snoc.mpr (Or.inr rfl)))
      let x := markAt w r.last.inputPos
      have hof := Storage.ofBounded_toBounded hfits_last
      have htr_step : ((simTwoWayNA ntm B yes).toCfgNA (mark w)).Tr
          (toSimCfg (B := B) r.last) (x, x.clampMove action.inputTape)
          (toSimCfg (B := B) (action.apply r.last)) := by
        refine ⟨rfl, (getElem?_mark w r.last.inputPos).symm, ?_,
          by simpa only [toSimCfg, Action.apply_inputPos] using
            clampMove_mark w r.last.inputPos action.inputTape⟩
        exact ⟨st, action, hof.symm ▸ hst, hof.symm ▸ toInputSymbol_mark r.last ▸ hTr, rfl,
          hof.symm ▸ hfits_next, hof.symm ▸ rfl, ClampedOut.ofList_append_toList _ _⟩
      refine ⟨μs ++ [(x, x.clampMove action.inputTape)], ?_⟩
      simpa only [RelSeries.head_snoc, RelSeries.last_snoc] using LTS.MTr.stepR _ hμs htr_step
  obtain ⟨μs_run, hμs_run⟩ := hrun_mtr q hq_sub
  rw [hq_head, p.head_eq, hq_last] at hμs_run
  have hstep0 : ((simTwoWayNA ntm B yes).toCfgNA (mark w)).Tr
      ⟨mark w, .init, 0⟩ (.leftEnd, .pos) (toSimCfg (B := B) (ntm.initCfg w)) :=
    ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, by simp [toSimCfg, initCfg, Cfg.init]⟩
  let xlast := markAt w p.last.inputPos
  have hpos_lt : p.last.inputPos.val < (mark w).length + 1 := by
    rw [length_mark]
    omega
  have hstep_sweep : ((simTwoWayNA ntm B yes).toCfgNA (mark w)).Tr
      (toSimCfg (B := B) p.last) (xlast, .zero)
      ⟨mark w, .sweep, ⟨p.last.inputPos.val, hpos_lt⟩⟩ := by
    refine ⟨rfl, (getElem?_mark w p.last.inputPos).symm, ?_, by simp [toSimCfg]⟩
    dsimp only [toSimCfg]
    rw [ClampedOut.ofList_eq_single_iff.mpr hout]
    exact ⟨hhalt, rfl, rfl⟩
  have hpos_sum : p.last.inputPos.val + ((mark w).length - p.last.inputPos.val) = (mark w).length :=
    Nat.add_sub_of_le (le_of_lt (by simp [length_mark]))
  obtain ⟨μs_sw, hμs_sw⟩ := simTwoWayNA_sweep_accept ntm B yes w
    ((mark w).length - p.last.inputPos.val) ⟨p.last.inputPos.val, hpos_lt⟩
    (by simp [length_mark]) hpos_sum
  exact ⟨(.leftEnd, .pos) :: (μs_run ++ (xlast, .zero) :: μs_sw),
    ⟨mark w, .init, 0⟩, ⟨rfl, rfl, rfl⟩, ⟨mark w, .done, Fin.last _⟩, ⟨rfl, rfl⟩,
    LTS.MTr.stepL hstep0 (hμs_run.comp _ (LTS.MTr.stepL hstep_sweep hμs_sw))⟩

/-- Invariant for decoding a run of `simTwoWayNA` back into a `ComputationPath` of `ntm`. -/
private def SimInv {k : ℕ} {Symbol State : Type*} (ntm : MultiTapeNTM k Symbol State)
    (B : ℕ) (yes : Symbol) (w : List Symbol)
    (cfg : TwoWayNACfg (SimState k Symbol State B) (Marked Symbol)) : Prop :=
  cfg.input = mark w ∧
  match cfg.state with
  | .init => cfg.pos.val = 0
  | .run b out =>
    ∃ (p : ntm.ComputationPath w),
      p.last.inputPos.val = cfg.pos.val ∧
      p.last.storage = Storage.ofBounded b ∧
      ClampedOut.ofList p.last.output = out
  | .sweep | .done =>
    ∃ (p : ntm.ComputationPath w), p.last.Halted ∧ p.last.output = [yes]

private lemma simTwoWayNA_backward {k : ℕ} {Symbol State : Type*}
    {ntm : MultiTapeNTM k Symbol State} {B : ℕ} {yes : Symbol} {w : List Symbol}
    (hacc : Acceptor.Accepts (simTwoWayNA ntm B yes) (mark w)) :
    ∃ p : ntm.ComputationPath w, p.last.Halted ∧ p.last.output = [yes] := by
  obtain ⟨μs, c₀, ⟨hc₀_st, hc₀_pos, hc₀_in⟩, c₁, ⟨hc₁_acc, -⟩, hmtr⟩ := hacc
  have hinv₀ : SimInv ntm B yes w c₀ := ⟨hc₀_in, by rw [hc₀_st, hc₀_pos]; rfl⟩
  have hpres : ((simTwoWayNA ntm B yes).toCfgNA (mark w)).TrInv (SimInv ntm B yes w) := by
    rintro c ⟨x, m⟩ c' ⟨hin, hget, htr, hpos⟩ ⟨hc_in, hc_inv⟩
    refine ⟨hin.symm.trans hc_in, ?_⟩
    rcases hcs : c.state with _ | ⟨b, out⟩ | _ | _ <;>
      rcases hc's : c'.state with _ | ⟨b', out'⟩ | _ | _ <;>
      simp only [hcs, hc's, simTwoWayNA] at htr hc_inv ⊢
    · cases out' with
      | empty =>
        obtain ⟨rfl, rfl, rfl⟩ := htr
        refine ⟨⟨RelSeries.singleton _ (ntm.initCfg w), rfl⟩, ?_,
          (Storage.ofBounded_toBounded (Storage.fitsIn_init ntm.q₀ (fun _ : Fin k => B))).symm,
          rfl⟩
        simp only [RelSeries.last_singleton, initCfg, Cfg.init]
        have h1 : (c'.pos.val : ℤ) = 1 := by simpa [hc_inv] using hpos
        have h2 : ((1 : Fin (w.length + 2)).val : ℕ) = 1 := by simp
        omega
      | single _ | long => exact False.elim htr
    · obtain ⟨p, hp_pos, hp_st, hp_out⟩ := hc_inv
      obtain ⟨st, action, hst, hTr, rfl, hfits', rfl, rfl⟩ := htr
      have hx_eq : x = markAt w p.last.inputPos := Option.some.inj <|
        (by simpa [hc_in, hp_pos] using hget : some x = (mark w)[p.last.inputPos.val]?).trans
          (getElem?_mark w p.last.inputPos)
      have hstep_ntm : ntm.Step p.last (action.apply p.last) := by
        have hst' : p.last.state = some st := (congrArg Storage.state hp_st).trans hst
        have hsym : x.toInputSymbol = p.last.inputSymbol := hx_eq ▸ toInputSymbol_mark p.last
        simp only [Step, hst']
        refine ⟨action, ?_, rfl⟩
        rw [← hsym]
        change ntm.Tr st x.toInputSymbol (fun i => p.last.workTapes i (p.last.workTapePos i)) action
        simpa only [← hp_st, Cfg.storage] using hTr
      refine ⟨⟨p.toRunPath.snoc (action.apply p.last) hstep_ntm, by simpa using p.head_eq⟩,
        ?_, ?_, ?_⟩
      · have hmv := hx_eq ▸ clampMove_mark w p.last.inputPos action.inputTape
        simp only [RelSeries.last_snoc, Action.apply_inputPos]
        omega
      · simp only [RelSeries.last_snoc]
        rw [Storage.ofBounded_toBounded hfits', ← hp_st]
        rfl
      · simp only [RelSeries.last_snoc, Action.apply_output,
          ClampedOut.ofList_append_toList, hp_out]
    · cases out with
      | single s =>
        obtain ⟨hb, rfl, -⟩ := htr
        obtain ⟨p, -, hp_st, hp_out⟩ := hc_inv
        exact ⟨p, (congrArg Storage.state hp_st).trans hb,
          ClampedOut.ofList_eq_single_iff.mp hp_out⟩
      | empty | long => exact False.elim htr
    · exact hc_inv
    · exact hc_inv
  have hinv₁ := LTS.mtrInv_of_trInv hpres c₀ μs c₁ hmtr hinv₀
  unfold SimInv at hinv₁
  rw [hc₁_acc] at hinv₁
  exact hinv₁.2

/-- Pulling back a regular language along `mark` (`w ↦ leftEnd :: w.map sym ++ [rightEnd]`)
preserves regularity. -/
private lemma isRegular_preimage_mark {Symbol : Type*} {L : Language Symbol}
    {R : Language (Marked Symbol)} (hR : R.IsRegular)
    (hiff : ∀ w : List Symbol, w ∈ L ↔ mark w ∈ R) : L.IsRegular := by
  obtain ⟨Q, hQ, D, rfl⟩ := hR
  refine ⟨Q, hQ, { D.comap Marked.sym with
    start := D.step D.start .leftEnd
    accept := {q | D.step q .rightEnd ∈ D.accept} }, ?_⟩
  ext w
  rw [hiff w, DFA.mem_accepts, DFA.mem_accepts, DFA.eval, DFA.eval]
  change (D.comap Marked.sym).evalFrom (D.step D.start .leftEnd) w ∈
    {q | D.step q .rightEnd ∈ D.accept} ↔ _
  simp [mark]

/-- Transport a `TwoWayNA` along a state equivalence without changing its accepted language. -/
private def reindexTwoWayNA {State State' Symbol : Type*} (a : TwoWayNA State Symbol)
    (e : State ≃ State') : TwoWayNA State' Symbol where
  Tr q x m q' := a.Tr (e.symm q) x m (e.symm q')
  start := e '' a.start
  accept := e '' a.accept

private lemma mtr_map_twoWayNA {S₁ S₂ Symbol : Type*} {a₁ : TwoWayNA S₁ Symbol}
    {a₂ : TwoWayNA S₂ Symbol} {f : S₁ → S₂} {input : List Symbol}
    (hf : ∀ q x m q', a₁.Tr q x m q' → a₂.Tr (f q) x m (f q'))
    {u v : TwoWayNACfg S₁ Symbol} {l} (h : (a₁.toCfgNA input).MTr u l v) :
    (a₂.toCfgNA input).MTr ⟨u.input, f u.state, u.pos⟩ l ⟨v.input, f v.state, v.pos⟩ := by
  induction h with
  | refl => exact LTS.MTr.refl
  | stepL htr _ ih => exact LTS.MTr.stepL ⟨htr.1, htr.2.1, hf _ _ _ _ htr.2.2.1, htr.2.2.2⟩ ih

private lemma language_reindexTwoWayNA {State State' Symbol : Type*} (a : TwoWayNA State Symbol)
    (e : State ≃ State') : language (reindexTwoWayNA a e) = language a := by
  ext input
  simp only [Acceptor.mem_language, Acceptor.Accepts]
  constructor
  · rintro ⟨μs, c, ⟨⟨s, hs, hse⟩, hpos, rfl⟩, c', ⟨⟨t, ht, hte⟩, hlast⟩, hmtr⟩
    refine ⟨μs, ⟨c.input, s, c.pos⟩, ⟨hs, hpos, rfl⟩, ⟨c'.input, t, c'.pos⟩, ⟨ht, hlast⟩, ?_⟩
    simpa [← hse, ← hte] using
      mtr_map_twoWayNA (a₁ := reindexTwoWayNA a e) (a₂ := a) (f := e.symm)
        (fun _ _ _ _ h => h) hmtr
  · rintro ⟨μs, c, ⟨hs, hpos, rfl⟩, c', ⟨ht, hlast⟩, hmtr⟩
    exact ⟨μs, ⟨c.input, e c.state, c.pos⟩, ⟨⟨_, hs, rfl⟩, hpos, rfl⟩,
      ⟨c'.input, e c'.state, c'.pos⟩, ⟨⟨_, ht, rfl⟩, hlast⟩,
      mtr_map_twoWayNA (a₁ := a) (a₂ := reindexTwoWayNA a e) (f := e)
        (fun _ _ _ _ h => by simpa [reindexTwoWayNA] using h) hmtr⟩

/-- **Constant-space nondeterministic machines recognize only regular languages.**
If a finite-state `MultiTapeNTM` visits at most `B` work-tape cells on every computation path of
every input word `w`, and accepts `L` by halting with output `[yes]`, then `L` is regular. -/
theorem isRegular_of_constSpace {k : ℕ} {Symbol State : Type*} [Finite Symbol] [Finite State]
    {ntm : MultiTapeNTM k Symbol State} {B : ℕ} {yes : Symbol} {L : Language Symbol}
    (hSpace : ∀ w : List Symbol, ntm.RunsInSpace w B)
    (hAcc : ∀ w : List Symbol,
      w ∈ L ↔ ∃ p : ntm.ComputationPath w, p.last.Halted ∧ p.last.output = [yes]) :
    L.IsRegular := by
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin (SimState k Symbol State B)
  let a := reindexTwoWayNA (simTwoWayNA ntm B yes) e
  have hreg : (language a).IsRegular :=
    Cslib.Language.IsRegular.iff_twoWayNA.mpr ⟨Fin N, inferInstance, a, rfl⟩
  refine isRegular_preimage_mark hreg fun w => ?_
  rw [show language a = language (simTwoWayNA ntm B yes) from language_reindexTwoWayNA _ e,
    Acceptor.mem_language, hAcc w]
  exact ⟨fun ⟨p, hh, ho⟩ => simTwoWayNA_forward (hSpace w) p hh ho, simTwoWayNA_backward⟩

end ConstSpace

end MultiTapeNTM

private example :
    MultiTapeTM.DecidableInTimeAndSpace ({w : List Bool | w = [] ∨ w.head? = some true} :
      Language Bool) MultiTapeTM.encBits (fun w => w.length + 1) (fun _ => 0) := by
  apply MultiTapeTM.decidableInTimeAndSpace_zeroSpace_of_isRegular
  refine ⟨Option Bool, inferInstance,
    ⟨fun s b => match s with | none => some b | some b₀ => some b₀, none,
      {s | s = none ∨ s = some true}⟩, ?_⟩
  ext w
  cases w with
  | nil =>
    simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_nil]
    exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
  | cons b t =>
    have hconst : ∀ (u : List Bool),
        DFA.evalFrom ⟨fun s b => match s with | none => some b | some b₀ => some b₀, none,
          {s | s = none ∨ s = some true}⟩ (some b) u = some b := by
      intro u
      induction u with
      | nil => rfl
      | cons _ _ ih => exact ih
    simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_cons, hconst]
    change (some b = none ∨ some b = some true) ↔ (b :: t = [] ∨ some b = some true)
    simp

end Turing
