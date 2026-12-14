/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Space
import CslibFrontier.Computability.Complexity.Classes.Space.Savitch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Nondeterministic

/-! Polynomial-space machine and hierarchy boundary tests:
looping vs halting deciders, stuck branches, repeated output, written work tapes,
unbounded head motion, malformed view codes, zero-budget universal simulation, and
diagonal padding boundaries. -/

namespace CslibFrontierTests.Space

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### A branch running forever vs halting deciders -/

private def acceptAction : Action 0 Bool Bool :=
  { inputTape := 0, workTapes := Fin.elim0, output := some true, state := none }

private def loopAction : Action 0 Bool Bool :=
  { inputTape := 0, workTapes := Fin.elim0, output := none, state := some false }

private def loopOrAccept : MultiTapeNTM 0 Bool Bool where
  q₀ := false
  Tr q _ _ action := q = false ∧ (action = acceptAction ∨ action = loopAction)

private theorem accepts_loopOrAccept (input : List Bool) : loopOrAccept.Accepts input := by
  have hstep : loopOrAccept.Step (loopOrAccept.initCfg input)
      (acceptAction.apply (loopOrAccept.initCfg input)) := ⟨acceptAction, ⟨rfl, .inl rfl⟩, rfl⟩
  refine ⟨⟨(RelSeries.singleton _ _).cons (loopOrAccept.initCfg input) hstep, rfl⟩, ?_, ?_⟩ <;>
    simp [acceptAction]

private theorem step_loop (input : List Bool) :
    loopOrAccept.Step (loopOrAccept.initCfg input) (loopOrAccept.initCfg input) := by
  refine ⟨loopAction, ⟨rfl, .inr rfl⟩, ?_⟩
  apply Cfg.ext_zero_tapes <;> simp [loopAction, Action.apply, loopOrAccept]

private theorem exists_path_loop (input : List Bool) (n : ℕ) :
    ∃ p : loopOrAccept.ComputationPath input, p.time = n ∧ p.last = loopOrAccept.initCfg input := by
  induction n with
  | zero => exact ⟨⟨RelSeries.singleton _ (loopOrAccept.initCfg input), rfl⟩, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨p, hp, hlast⟩ := ih
    obtain ⟨q, hq, hqlast⟩ := p.exists_snoc (c := loopOrAccept.initCfg input)
      (by rw [hlast]; exact step_loop input)
    exact ⟨q, by rw [hq, hp], hqlast⟩

/-- Deciders must halt: `loopOrAccept` recognizes `Set.univ` in space `0`
yet decides no language. -/
example (A : Set (List Bool)) (s : List Bool → ℕ) :
    ¬loopOrAccept.DecidesInSpace encBits A s := by
  rintro ⟨-, h⟩
  obtain ⟨t, ht⟩ := h []
  obtain ⟨p, hp, hlast⟩ := exists_path_loop (encBits []) t
  have hhalt := ht p hp.ge
  rw [hlast] at hhalt
  simp [MultiTapeNTM.initCfg, Cfg.init, Cfg.Halted, loopOrAccept] at hhalt

private def rejectAction : Action 0 Bool Bool :=
  { inputTape := 0, workTapes := Fin.elim0, output := some false, state := none }

private def rejectOrAccept : MultiTapeNTM 0 Bool Bool where
  q₀ := false
  Tr q _ _ action := q = false ∧ (action = acceptAction ∨ action = rejectAction)

private theorem accepts_rejectOrAccept (input : List Bool) : rejectOrAccept.Accepts input := by
  have hstep : rejectOrAccept.Step (rejectOrAccept.initCfg input)
      (acceptAction.apply (rejectOrAccept.initCfg input)) := ⟨acceptAction, ⟨rfl, .inl rfl⟩, rfl⟩
  refine ⟨⟨(RelSeries.singleton _ _).cons (rejectOrAccept.initCfg input) hstep, rfl⟩, ?_, ?_⟩ <;>
    simp [acceptAction]

/-- Both branches halt after one step and one accepts, so `rejectOrAccept` decides `Set.univ`. -/
example : rejectOrAccept.DecidesInSpace encBits Set.univ fun _ => 0 :=
  ⟨fun a => ⟨MultiTapeNTM.runsInSpace_zero_tapes _ _ _, by simpa using accepts_rejectOrAccept a⟩,
    fun _ => ⟨1, MultiTapeNTM.runsInTime_one_of_forall_step_initCfg fun c hc => by
      simp only [MultiTapeNTM.Step, MultiTapeNTM.initCfg, Cfg.init] at hc
      obtain ⟨action, ⟨-, rfl | rfl⟩, rfl⟩ := hc <;>
        simp [Cfg.Halted, Action.apply, acceptAction, rejectAction]⟩⟩

/-! ### Stuck branches, views, and malformed codes -/

example : MultiTapeNTM.outputClass [true, true] = [false] ∧
    MultiTapeNTM.outputClass [true] = [true] ∧
    MultiTapeNTM.outputClass [false] = [false] :=
  ⟨rfl, rfl, rfl⟩

private def stuck : MultiTapeNTM 0 Bool Bool where
  q₀ := false
  Tr _ _ _ _ := False

private theorem not_viewStep_stuck (input : List Bool) (next : FiniteCfg 0 Bool Bool) :
    ¬stuck.ViewStep (stuck.initView input) next := by
  simp [MultiTapeNTM.ViewStep, MultiTapeNTM.initView, FiniteCfg.init, stuck]

private theorem not_accepts_stuck (input : List Bool) : ¬stuck.Accepts input := by
  rw [MultiTapeNTM.accepts_iff_reflTransGen_viewStep]
  rintro ⟨finite, hreach, hstate, -⟩
  rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨next, hstep, -⟩
  · simp [MultiTapeNTM.initView, FiniteCfg.init] at hstate
  · exact not_viewStep_stuck input next hstep

example : (∅ : Set (List Bool)) ∈ NPSPACE encBits ∧ stuck.savitchDecide 0 0 [] = false ∧
    loopOrAccept.savitchDecide 0 0 [] = true := by
  refine ⟨⟨0, Bool, inferInstance, stuck, fun _ => 0, .const 0, ⟨fun a =>
      ⟨MultiTapeNTM.runsInSpace_zero_tapes _ _ _, iff_of_false id (not_accepts_stuck a)⟩,
      fun _ => ⟨1, MultiTapeNTM.runsInTime_one_of_forall_step_initCfg fun _ hc => by
        simp [MultiTapeNTM.Step, MultiTapeNTM.initCfg, Cfg.init, stuck] at hc⟩⟩⟩, ?_, ?_⟩
  · rw [Bool.eq_false_iff, Ne, MultiTapeNTM.savitchDecide_eq_true_iff
      (MultiTapeNTM.runsInSpace_zero_tapes _ _ 0) (Nat.zero_le _)]
    exact not_accepts_stuck []
  · exact (MultiTapeNTM.savitchDecide_eq_true_iff (MultiTapeNTM.runsInSpace_zero_tapes _ _ 0)
      (Nat.zero_le _)).mpr (accepts_loopOrAccept [])

/-- Words whose first bit is `true`. -/
private def firstBitLang : Set (List Bool) := {w | w.headD false = true}

private def checkFirstAction (b : Bool) (inp : Option Bool) : Action 0 Bool Bool :=
  { inputTape := 0, workTapes := Fin.elim0, output := some (b && inp.getD false), state := none }

/-- A 0-work-tape nondeterministic machine that guesses a bit `b : Bool`, reads the first input
symbol, emits `b && inp.getD false`, and halts in one step. -/
private def guessFirstBit : MultiTapeNTM 0 Bool Bool where
  q₀ := false
  Tr q inp _ action := q = false ∧ ∃ b : Bool, action = checkFirstAction b inp

private theorem runsInTime_guessFirstBit (input : List Bool) :
    guessFirstBit.RunsInTime input 1 :=
  MultiTapeNTM.runsInTime_one_of_forall_step_initCfg fun _ hc => by
    simp only [MultiTapeNTM.Step, MultiTapeNTM.initCfg, Cfg.init, guessFirstBit] at hc
    obtain ⟨_, ⟨-, _, rfl⟩, rfl⟩ := hc
    rfl

private theorem accepts_guessFirstBit_iff (input : List Bool) :
    guessFirstBit.Accepts input ↔ input ∈ firstBitLang := by
  rw [MultiTapeNTM.accepts_iff_exists_time_eq (runsInTime_guessFirstBit input)]
  constructor
  · rintro ⟨p, hp_time, hp_out⟩
    have hlen : p.toRunPath.length = 1 := hp_time
    have hstep : guessFirstBit.Step (p.toRunPath ⟨0, by omega⟩) (p.toRunPath ⟨1, by omega⟩) :=
      p.toRunPath.step ⟨0, by omega⟩
    have hhead : p.toRunPath ⟨0, by omega⟩ = guessFirstBit.initCfg input := p.head_eq
    have hlast_eq : p.toRunPath ⟨1, by omega⟩ = p.last := by
      change p.toRunPath ⟨1, _⟩ = p.toRunPath (Fin.last _)
      congr 1
      ext
      simpa using hlen.symm
    rw [hhead, hlast_eq] at hstep
    simp only [MultiTapeNTM.Step, MultiTapeNTM.initCfg, Cfg.init] at hstep
    obtain ⟨_, ⟨-, b, rfl⟩, hlast⟩ := hstep
    rw [hlast] at hp_out
    cases input with
    | nil =>
      change [b && false] = [true] at hp_out
      simp at hp_out
    | cons x xs =>
      change [b && x] = [true] at hp_out
      exact (Bool.and_eq_true _ _ |>.mp (List.head_eq_of_cons_eq hp_out)).2
  · intro hin
    let act := checkFirstAction true (guessFirstBit.initCfg input).inputSymbol
    have hstep : guessFirstBit.Step (guessFirstBit.initCfg input)
        (act.apply (guessFirstBit.initCfg input)) := ⟨act, ⟨rfl, true, rfl⟩, rfl⟩
    refine ⟨⟨(RelSeries.singleton _ _).cons (guessFirstBit.initCfg input) hstep, rfl⟩, rfl, ?_⟩
    cases input <;> simp_all [firstBitLang, act, checkFirstAction]

/-- Concrete input-reading `NPSPACE` witness separating YES input `[true]` from NO inputs `[false]`
and `[]`, together with Savitch's deterministic decider on both YES and NO inputs. -/
example :
    [true] ∈ firstBitLang ∧ [false] ∉ firstBitLang ∧ ([] : List Bool) ∉ firstBitLang ∧
    guessFirstBit.Accepts [true] ∧ ¬guessFirstBit.Accepts [false] ∧
    firstBitLang ∈ NPSPACE encBits ∧
    guessFirstBit.savitchDecide 0 0 [true] = true ∧
    guessFirstBit.savitchDecide 0 0 [false] = false ∧
    guessFirstBit.savitchDecide 0 0 [] = false := by
  have hNPSPACE : firstBitLang ∈ NPSPACE encBits :=
    ⟨0, Bool, inferInstance, guessFirstBit, fun _ => 0, .const 0,
      ⟨fun a => ⟨MultiTapeNTM.runsInSpace_zero_tapes _ _ _, (accepts_guessFirstBit_iff a).symm⟩,
        fun a => ⟨1, runsInTime_guessFirstBit a⟩⟩⟩
  have hsav (w : List Bool) :
      guessFirstBit.savitchDecide 0 0 w = true ↔ w ∈ firstBitLang :=
    (MultiTapeNTM.savitchDecide_eq_true_iff (MultiTapeNTM.runsInSpace_zero_tapes _ _ 0)
      (Nat.zero_le _)).trans (accepts_guessFirstBit_iff w)
  refine ⟨rfl, by simp [firstBitLang], by simp [firstBitLang],
    (accepts_guessFirstBit_iff [true]).mpr rfl,
    fun h => by have := (accepts_guessFirstBit_iff [false]).mp h; simp [firstBitLang] at this,
    hNPSPACE, (hsav [true]).mpr rfl, ?_, ?_⟩
  · rw [Bool.eq_false_iff, Ne, hsav]
    simp [firstBitLang]
  · rw [Bool.eq_false_iff, Ne, hsav]
    simp [firstBitLang]

/-- Malformed words, trailing-blank stack tapes, and the accepting code boundary. -/
example : (decodeFiniteCfg (k := 0) (State := Bool) []).input = [] ∧
    (decodeStackTape (encList (encSilentOption encBool) [some true, none, none])).toList =
      [some true] ∧
    MultiTapeNTM.decodeView (k := 0) (State := Bool) (MultiTapeNTM.acceptCode 3) = none :=
  ⟨rfl, by rw [decodeStackTape_encList]; rfl, rfl⟩

end CslibFrontierTests.Space

namespace CslibFrontierTests.SpaceMachines

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapeNTM

private def emitAction (halt : Bool) : Action 0 Bool Bool :=
  { inputTape := 0, workTapes := Fin.elim0, output := some true,
    state := if halt then none else some true }

private def twiceTrue : MultiTapeNTM 0 Bool Bool where
  q₀ := false
  Tr q _ _ action := action = emitAction q

private theorem twiceTrue_reachable {input : List Bool} {finite : FiniteCfg 0 Bool Bool}
    (h : Relation.ReflTransGen twiceTrue.ViewStep (twiceTrue.initView input) finite) :
    (finite.state = some false ∧ finite.output = []) ∨
      (finite.state = some true ∧ finite.output = [true]) ∨
      (finite.state = none ∧ finite.output = [false]) := by
  induction h with
  | refl => exact .inl ⟨rfl, rfl⟩
  | @tail view next _ hstep ih =>
    rcases ih with ⟨hs, ho⟩ | ⟨hs, ho⟩ | ⟨hs, ho⟩
    · simp only [ViewStep, hs] at hstep
      obtain ⟨action, rfl, rfl⟩ := hstep
      exact .inr (.inl ⟨rfl, by simp [FiniteCfg.summarizeOutput, FiniteCfg.step, emitAction, ho,
        outputClass]⟩)
    · simp only [ViewStep, hs] at hstep
      obtain ⟨action, rfl, rfl⟩ := hstep
      exact .inr (.inr ⟨rfl, by simp [FiniteCfg.summarizeOutput, FiniteCfg.step, emitAction, ho,
        outputClass]⟩)
    · simp only [ViewStep, hs] at hstep
      subst hstep
      exact .inr (.inr ⟨hs, ho⟩)

/-- Halting with output `[true, true]` is not acceptance; Savitch's decider rejects it. -/
example (input : List Bool) : twiceTrue.savitchDecide 0 0 input = false := by
  rw [Bool.eq_false_iff, Ne, savitchDecide_eq_true_iff (runsInSpace_zero_tapes _ _ 0)
    (Nat.zero_le _), accepts_iff_reflTransGen_viewStep]
  rintro ⟨finite, hreach, hstate, hout⟩
  rcases twiceTrue_reachable hreach with ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨-, ho⟩
  · simp [hs] at hstate
  · simp [hs] at hstate
  · simp [ho] at hout

private def writeAction : Action 1 Bool Unit :=
  { inputTape := 0, workTapes := fun _ => (some (some true), 0), output := some true,
    state := none }

private def writeAccept : MultiTapeNTM 1 Bool Unit where
  q₀ := ()
  Tr _ _ _ action := action = writeAction

private theorem visitedByTapeHead_writeAccept {input : List Bool} (p : writeAccept.RunPath input)
    (hp : p.head = writeAccept.initCfg input) : p.visitedByTapeHead 0 ⊆ {0} := by
  induction p using RelSeries.inductionOn' with
  | singleton c =>
    simp only [RelSeries.head_singleton] at hp
    subst hp
    rw [RunPath.visitedByTapeHead_singleton]
    rfl
  | snoc p c hc ih =>
    have ih := ih (by simpa using hp)
    have hlast : p.last.workTapePos 0 = 0 := Finset.mem_singleton.mp
      (ih ((RunPath.mem_visitedByTapeHead _).mpr ⟨p.last, RelSeries.last_mem _, rfl⟩))
    have hc' : c.workTapePos 0 = 0 := by
      change writeAccept.Step p.last c at hc
      rcases hs : p.last.state with _ | _
      · rw [(MultiTapeNTM.step_of_halt hs).mp hc]; exact hlast
      · simp only [Step, hs] at hc
        obtain ⟨action, rfl, rfl⟩ := hc
        simp [Action.apply, writeAction, hlast]
    rw [RunPath.visitedByTapeHead_snoc]
    exact Finset.insert_subset (by simp [hc']) ih

private theorem runsInSpace_writeAccept (input : List Bool) : writeAccept.RunsInSpace input 1 := by
  intro p
  have := Finset.card_le_card (visitedByTapeHead_writeAccept p.toRunPath p.head_eq)
  simpa [ComputationPath.space, RunPath.space, RunPath.spaceUsedByTape] using this

private theorem accepts_writeAccept (input : List Bool) : writeAccept.Accepts input := by
  have hstep : writeAccept.Step (writeAccept.initCfg input)
      (writeAction.apply (writeAccept.initCfg input)) := ⟨writeAction, rfl, rfl⟩
  refine ⟨⟨(RelSeries.singleton _ _).cons (writeAccept.initCfg input) hstep, rfl⟩, ?_, ?_⟩ <;>
    simp [writeAction]

open Turing.MultiTapeTM.Universal in
/-- A written work cell fits the universal simulation's space bound;
malformed codes have no edge. -/
example (input code next : List Bool) :
    writeAccept.savitchDecide 1 0 input = true ∧
    writeAccept.codeEdge [] next = false ∧
    writeAccept.codeEdge (true :: code) next = false ∧
    ∃ s, s.state = none ∧
      Relation.ReflTransGen (fun p p' =>
          NStep (descN (.punit 0) eBit writeAccept) (input.map eBit) p p' ∧
          (eCfg p'.1).length ≤
            cfgSpaceBound (descLen (descN (.punit 0) eBit writeAccept)) input.length 1 1)
        (init (descN (.punit 0) eBit writeAccept), []) (s, [eBit true]) :=
  ⟨(savitchDecide_eq_true_iff (runsInSpace_writeAccept input) (by simp)).mpr
      (accepts_writeAccept input),
   rfl, rfl,
   (accepts_iff_reflTransGen_nStep_fits _ writeAccept input (runsInSpace_writeAccept input)).mp
      (accepts_writeAccept input)⟩

private def rightAction : Action 1 Bool Unit :=
  { inputTape := 0, workTapes := fun _ => (none, 1), output := none, state := some () }

private def runRight : MultiTapeNTM 1 Bool Unit where
  q₀ := ()
  Tr _ _ _ action := action = rightAction

private theorem exists_runRight_path (input : List Bool) (n : ℕ) :
    ∃ p : runRight.RunPath input, p.head = runRight.initCfg input ∧ p.last.state = some () ∧
      p.last.workTapePos 0 = n ∧ ∀ m ≤ n, (m : ℤ) ∈ p.visitedByTapeHead 0 := by
  induction n with
  | zero =>
    refine ⟨RelSeries.singleton _ _, rfl, rfl, rfl, fun m hm => ?_⟩
    obtain rfl : m = 0 := by omega
    rw [RunPath.visitedByTapeHead_singleton]; simp
  | succ n ih =>
    obtain ⟨p, hhead, hstate, hpos, hvisited⟩ := ih
    have hstep : (p.last, rightAction.apply p.last) ∈ runRight.stepRel input := by
      change runRight.Step p.last _
      simp only [Step, hstate]
      exact ⟨rightAction, rfl, rfl⟩
    refine ⟨p.snoc _ hstep, by simpa using hhead, by simp [rightAction, Action.apply],
      by simp [rightAction, Action.apply, hpos], fun m hm => ?_⟩
    rw [RunPath.visitedByTapeHead_snoc]
    rcases Nat.lt_or_ge m (n + 1) with h | h
    · exact Finset.mem_insert_of_mem (hvisited m (by omega))
    · obtain rfl : m = n + 1 := by omega
      simp [rightAction, Action.apply, hpos]

/-- A head moving right forever fits within no finite space bound. -/
example (input : List Bool) (s : ℕ) : ¬runRight.RunsInSpace input s := by
  intro hs
  obtain ⟨p, hhead, -, -, hvisited⟩ := exists_runRight_path input s
  have hsub : (Finset.range (s + 1)).image (fun m : ℕ => (m : ℤ)) ⊆ p.visitedByTapeHead 0 := by
    intro z hz
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
    exact hvisited m (by simpa [Nat.lt_succ_iff] using hm)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at hcard
  have := hs ⟨p, hhead⟩
  simp only [ComputationPath.space, RunPath.space, RunPath.spaceUsedByTape,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at this
  omega

end CslibFrontierTests.SpaceMachines

namespace CslibFrontierTests.SpaceHierarchy

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-- Within budget `0` no step is taken, because every encoded configuration has positive length. -/
example (d : Desc) (x : List ℕ) (t : ℕ) : budgetedUniversal (d, x, t, 0) = ([], false) := by
  have h (i : ℕ) : (budgetStep d x 0)^[i] (init d, []) = (init d, []) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, budgetStep]
      split_ifs with hb
      · rw [eCfg_apply, length_encProd] at hb; omega
      · rfl
  simp only [budgetedUniversal, h]; rfl

private def answer (b : Bool) : MultiTapeTM 0 Bool Unit :=
  MultiTapeTM.ofTr () fun _ _ _ =>
    { inputTape := 0, workTapes := Fin.elim0, output := some b, state := none }

private theorem runFrom_answer (b : Bool) (x : List Bool) {t : ℕ} (ht : 1 ≤ t) :
    ((answer b).runFrom ((answer b).initCfg x) t).Halted ∧
      ((answer b).runFrom ((answer b).initCfg x) t).output = [b] := by
  have h1 : ((answer b).runFrom ((answer b).initCfg x) 1).state = none ∧
      ((answer b).runFrom ((answer b).initCfg x) 1).output = [b] := by
    change ((answer b).step _).state = none ∧ ((answer b).step _).output = [b]
    rw [MultiTapeTM.step_of_state (q := ()) rfl]
    simp [answer, Action.apply]
  rw [MultiTapeTM.runFrom_eq_of_halt _ _ ht h1.1]; exact h1

private def unitNum : Unit ↪ ℕ := ⟨fun _ => 0, fun _ _ _ => rfl⟩

/-- On a padded description of a machine answering `b`, `spaceDiagonal` flips the answer. -/
example (b : Bool) (pad : List Bool)
    (hpad : 2 ^ 2 ^ (eDesc (desc unitNum eBit (answer b))).length ≤ pad.length) :
    spaceDiagonal (fun n => (n + 1) ^ 2) (delimit (eDesc (desc unitNum eBit (answer b))) ++ pad) =
      !b := by
  have hD : 2 ≤ (eDesc (desc unitNum eBit (answer b))).length := by
    simp only [eDesc_apply, length_encProd]; omega
  have hlen : (delimit (eDesc (desc unitNum eBit (answer b))) ++ pad).length =
      2 * (eDesc (desc unitNum eBit (answer b))).length + 1 + pad.length := by
    rw [List.length_append, length_delimit]
  obtain ⟨hhalt, hout⟩ := runFrom_answer b (delimit (eDesc (desc unitNum eBit (answer b))) ++ pad)
    (t := 2 ^ ((delimit (eDesc (desc unitNum eBit (answer b))) ++ pad).length + 1) ^ 2)
    Nat.one_le_two_pow
  refine spaceDiagonal_desc unitNum (answer b) pad _ (Diagonal.tinyDesc_delimit_append hpad) ?_
    hhalt hout
  have hn := length_encNat_le_self ((List.map eBit (delimit (eDesc (desc unitNum eBit
    (answer b))) ++ pad)).length + 1)
  simp only [cfgSpace, simSpace, List.length_map, hlen] at hn ⊢
  change _ + 3 * (2 * (eDesc (desc unitNum eBit (answer b))).length + 5) * 2 *
    ∑ i ∈ Finset.range 0, _ + 0 ≤ _
  simp only [Finset.range_zero, Finset.sum_empty]
  nlinarith

/-- Concrete padding threshold checks for `Diagonal.tinyDesc`. -/
example : Diagonal.tinyDesc (delimit [true] ++ List.replicate 16 false) = true ∧
    Diagonal.tinyDesc (delimit [true, false] ++ List.replicate 2 false) = false := by decide

end CslibFrontierTests.SpaceHierarchy
