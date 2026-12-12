/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Time.AcceptCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Blocks
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.IntervalCount.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.IntervalSimulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.IntervalTensor

/-! Time intervals, tape blocks and schedules of a concrete choice-string run. -/

set_option linter.privateModule false

namespace CslibFrontierTests.HPVBlocks

open Turing MultiTapeMachine

/-- On one work tape, write the coin and move right on `true`, left on `false`. The input head
moves right on `true` too. -/
private def zigzag : MultiTapePTM 1 Bool Unit where
  initial := ()
  tr _ _ _ _ bit := .step
    { inputTape := if bit then 1 else 0,
      workTapes := fun _ => (some (some bit), if bit then 1 else -1),
      output := none, state := some () }
    Empty.elim Empty.elim

/-- Replays on upstream configurations, evaluated through the computable interpreter. -/
private theorem stepCoins_eq (coins : List Bool) (cfg : Cfg 1 Bool Unit [true, false]) :
    zigzag.stepCoins coins cfg =
      (zigzag.runClosedConfigFromCoins coins { tapes := cfg }).tapes :=
  (MultiTapePTM.tapes_runClosedConfigFromCoins zigzag coins { tapes := cfg }).symm

private def start : Cfg 1 Bool Unit [true, false] := Cfg.init () [true, false]

private def coins : List Bool := [true, true, true, false, true, true]

-- The work head visits 0, 1, 2, 3, 2, 3, 4; the input head is clamped at the right boundary.
example : ((zigzag.stepCoins coins start).headPos (some 0),
    (zigzag.stepCoins coins start).headPos none) = (4, 2) := by
  rw [stepCoins_eq]
  rfl

-- With blocks of length 2, the work head starts intervals 0, 1, 2, 3 in blocks 0, 1, 1, 2.
example : (List.range 4).map
    (fun i => (zigzag.intervalStart 2 coins start i).headPos (some 0) / 2) = [0, 1, 1, 2] := by
  simp only [List.range_succ, List.range_zero, List.nil_append, MultiTapePTM.intervalStart,
    stepCoins_eq]
  rfl

-- So the schedule of the work head is `(1, 0, 1)`; the input head moves right then stays.
example : (List.ofFn fun i : Fin 3 => (zigzag.schedule 2 3 coins start i (some 0) : ℤ)) =
    [1, 0, 1] ∧
    (List.ofFn fun i : Fin 3 => (zigzag.schedule 2 3 coins start i none : ℤ)) = [1, 0, 0] := by
  simp only [List.ofFn_succ, List.ofFn_zero, MultiTapePTM.coe_schedule zigzag two_pos,
    MultiTapePTM.intervalStart, stepCoins_eq]
  constructor <;> rfl

-- The block index at the end is recovered from the schedule.
example : (zigzag.intervalStart 2 coins start 3).headPos (some 0) / (2 : ℕ) = 2 := by
  rw [zigzag.blockIndex_intervalStart two_pos coins start (some 0) le_rfl, Fin.sum_univ_three]
  simp only [MultiTapePTM.coe_schedule zigzag two_pos, MultiTapePTM.intervalStart, stepCoins_eq]
  rfl

-- There are `3 ^ 6` schedules of three intervals for the input head and one work head.
example : Fintype.card (MultiTapePTM.Schedule 1 3) = 729 := by
  rw [MultiTapePTM.card_schedule]
  norm_num

/-! ### Three blocks -/

/-- After one bit the work head is at offset `1` of block `0`, with blocks of length `2`. -/
private theorem headPos_one : (zigzag.stepCoins [true] start).headPos (some 0) = 1 := by
  rw [stepCoins_eq]
  rfl

-- Within two more bits it stays in blocks `-1, 0, 1`: here it reaches block `1`.
example : (zigzag.stepCoins [true, true] (zigzag.stepCoins [true] start)).headPos (some 0) = 3 ∧
    (3 : ℤ) ∈ Set.Ico (2 * (1 / 2 - 1)) (2 * (1 / 2 + 2)) := by
  refine ⟨?_, by decide⟩
  rw [← MultiTapePTM.stepCoins_append, stepCoins_eq]
  rfl

-- The bound needs at most `b` bits: three bits leave the three blocks.
example : (zigzag.stepCoins [true, true, true] (zigzag.stepCoins [true] start)).headPos (some 0) ∉
    Set.Ico (2 * ((zigzag.stepCoins [true] start).headPos (some 0) / 2 - 1))
      (2 * ((zigzag.stepCoins [true] start).headPos (some 0) / 2 + 2)) := by
  rw [headPos_one, ← MultiTapePTM.stepCoins_append, stepCoins_eq]
  decide

/-! ### Locality -/

/-- The start configuration with a written cell outside its window `[-2, 4)`. -/
private def marked : Cfg 1 Bool Unit [true, false] :=
  { start with workTapes := fun _ z => if z = 5 then some false else none }

private theorem agreeOn_marked : start.AgreeOn (start.blockWindow 2) marked :=
  ⟨rfl, rfl, rfl, fun _ z hz => by
    simp only [Cfg.blockWindow, start, Cfg.init, Set.mem_Ico] at hz
    simp [marked, start, show z ≠ 5 by omega]⟩

-- A window cell written by the run from `start` is written the same way from `marked`.
example : (zigzag.stepCoins [true, false] marked).workTapes 0 1 = some false := by
  have hstart : (zigzag.stepCoins [true, false] start).workTapes 0 1 = some false := by
    rw [stepCoins_eq]
    rfl
  rw [← hstart]
  exact ((zigzag.agreeOn_blockWindow_stepCoins two_pos (by simp) agreeOn_marked).1.workTapes_eq
    0 1 (by simp [Cfg.blockWindow, start])).symm

-- The cell outside the window keeps its mark.
example : (zigzag.stepCoins [true, false] marked).workTapes 0 5 = some false :=
  zigzag.workTapes_stepCoins_eq_of_notMem_blockWindow two_pos (by simp) marked
    (by simp [Cfg.blockWindow, marked, start])

end CslibFrontierTests.HPVBlocks

/-! Accepting choice strings of concrete fair-coin and nondeterministic machines. -/

namespace CslibFrontierTests.HPVChoiceCount

open Cslib Turing
open scoped ENNReal

/-- Emit the first coin and halt. -/
private def emitCoin : MultiTapePTM 0 Bool Unit where
  initial := ()
  tr _ _ _ _ bit := .step
    { inputTape := 0, workTapes := Fin.elim0, output := some bit, state := none }
    Empty.elim Empty.elim

-- No step is taken without a choice bit: nothing is accepted.
example : emitCoin.acceptCount [] 0 = 0 := by decide

-- After the first step the machine has halted, and the remaining bits are ignored.
example : emitCoin.acceptCount [] 1 = 1 := by decide
example : emitCoin.acceptCount [true, false] 3 = 4 := by decide

-- The accepted fraction is the probability of output `[true]`.
example : ProbComp.eval (emitCoin.runClosed 3 [true, false]) [true] = 4 / 8 := by
  rw [MultiTapePTM.eval_runClosed_apply_eq_acceptCount,
    show emitCoin.acceptCount [true, false] 3 = 4 by decide]
  norm_num

-- Exactly half accept: this is not a strict majority.
example : ¬ 2⁻¹ < ProbComp.eval (emitCoin.runClosed 3 []) [true] := by
  rw [MultiTapePTM.half_lt_eval_runClosed_apply_iff,
    show emitCoin.acceptCount [] 3 = 4 by decide]
  decide

/-- Run two steps, each ignoring its coin, then emit `true` exactly when the input is
nonempty. -/
private def readInput : MultiTapePTM 0 Bool (Fin 2) where
  initial := 0
  tr state symbol _ _ _ := .step
    (if state = 0 then { inputTape := 0, workTapes := Fin.elim0, output := none, state := some 1 }
    else { inputTape := 0, workTapes := Fin.elim0, output := some symbol.isSome, state := none })
    Empty.elim Empty.elim

-- Ignored bits still count: every string accepts, or none does.
example : readInput.acceptCount [false] 3 = 8 := by decide
example : readInput.acceptCount [] 3 = 0 := by decide
-- Before the decision step, no string accepts.
example : readInput.acceptCount [false] 1 = 0 := by decide

/-! ### A bounded-error decider and the strict-majority criterion -/

/-- Emit `true` exactly when the first input symbol is `true`, ignoring the coin. -/
private def echo : MultiTapePTM 0 Bool Unit where
  initial := ()
  tr _ symbol _ _ _ := .step
    { inputTape := 0, workTapes := Fin.elim0, output := some (symbol == some true), state := none }
    Empty.elim Empty.elim

/-- `echo` decides `{true}` (encoded as one-symbol words) with no error within one step. -/
private theorem echo_decides :
    echo.DecidesWithBoundedErrorInTime MultiTapeTM.encBool {b | b = true} fun _ => 1 := by
  intro a
  refine ⟨fun final hfinal => ?_, ?_⟩
  · rw [MultiTapePTM.eval_runClosedConfigFrom_eq_map_coins, PMF.mem_support_map_iff] at hfinal
    obtain ⟨coins, hcoins, rfl⟩ := hfinal
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp
      (BitString.mem_support_uniformList_iff.mp hcoins)
    cases a <;> cases c <;> rfl
  · rw [MultiTapePTM.eval_runClosed_eq_map_coins, BitString.uniformList_map_apply]
    cases a
    · rw [show MultiTapeTM.indicator {b : Bool | b = true} false = false by
        simp [MultiTapeTM.indicator]]
      rw [show (Finset.univ.filter fun r : Fin 1 → Bool =>
          echo.runClosedCoins (List.ofFn r) (MultiTapeTM.encBool false) = [false]).card = 2 by
        decide]
      norm_num [ENNReal.div_self]
      exact ENNReal.div_le_of_le_mul (by norm_num)
    · rw [show MultiTapeTM.indicator {b : Bool | b = true} true = true by
        simp [MultiTapeTM.indicator]]
      rw [show (Finset.univ.filter fun r : Fin 1 → Bool =>
          echo.runClosedCoins (List.ofFn r) (MultiTapeTM.encBool true) = [true]).card = 2 by
        decide]
      norm_num [ENNReal.div_self]
      exact ENNReal.div_le_of_le_mul (by norm_num)

-- With more bits than the clock, a member is accepted by all `2 ^ 4` strings.
example : true ∈ {b : Bool | b = true} ↔ 2 ^ 4 < 2 * echo.acceptCount [true] 4 :=
  echo_decides.mem_iff_two_pow_lt_two_mul_acceptCount (a := true) (by norm_num)
example : echo.acceptCount [true] 4 = 16 ∧ echo.acceptCount [false] 4 = 0 := by decide

/-! ### Nondeterministic deciders through their choice tables -/

/-- Halt with output `[b]`. -/
private def emit (b : Bool) : Action 0 Bool Bool :=
  { inputTape := 0, workTapes := Fin.elim0, output := some b, state := none }

/-- From its only running state, either accept or reject. -/
private def guess : MultiTapeNTM 0 Bool Bool where
  q₀ := false
  Tr q _ _ action := q = false ∧ (action = emit true ∨ action = emit false)

private theorem guess_decides :
    guess.DecidesInTime (Function.Embedding.refl (List Bool)) Set.univ fun _ => 1 := by
  intro a
  refine ⟨MultiTapeNTM.runsInTime_one_of_forall_step_initCfg fun c hc => ?_, ?_⟩
  · simp only [MultiTapeNTM.Step, MultiTapeNTM.initCfg, Cfg.init] at hc
    obtain ⟨action, ⟨-, rfl | rfl⟩, rfl⟩ := hc <;> rfl
  · have hstep : guess.Step (guess.initCfg a) ((emit true).apply (guess.initCfg a)) :=
      ⟨emit true, ⟨rfl, .inl rfl⟩, rfl⟩
    exact iff_of_true trivial
      ⟨⟨(RelSeries.singleton _ _).cons (guess.initCfg a) hstep, rfl⟩, rfl, rfl⟩

-- The accepting branch is encoded by some padded choice string, of every sufficient length.
example (x : List Bool) (τ : ℕ) (hτ : Nat.card (Action 0 Bool Bool) ≤ τ) :
    0 < guess.choiceTable.acceptCount x τ :=
  (guess_decides.mem_iff_acceptCount_choiceTable_pos (a := x) (by simpa using hτ)).mp trivial

/-- A machine permitting no action: its initial configuration is stuck. -/
private def stuck : MultiTapeNTM 0 Bool Bool where
  q₀ := false
  Tr _ _ _ _ := False

private theorem stuck_decides :
    stuck.DecidesInTime (Function.Embedding.refl (List Bool)) ∅ fun _ => 1 := by
  intro a
  have hrun : stuck.RunsInTime a 1 :=
    MultiTapeNTM.runsInTime_one_of_forall_step_initCfg fun _ hc => by
      simp [MultiTapeNTM.Step, MultiTapeNTM.initCfg, Cfg.init, stuck] at hc
  refine ⟨hrun, iff_of_false id fun hacc => ?_⟩
  obtain ⟨p, hp, -⟩ := (MultiTapeNTM.accepts_iff_exists_time_eq hrun).mp hacc
  have h0 := p.toRunPath.step ⟨0, by
    unfold MultiTapeNTM.ComputationPath.time MultiTapeNTM.RunPath.time at hp; omega⟩
  change stuck.Step (p.toRunPath 0) _ at h0
  rw [show p.toRunPath 0 = stuck.initCfg a from p.head_eq] at h0
  simp [MultiTapeNTM.Step, MultiTapeNTM.initCfg, Cfg.init, stuck] at h0

-- The choice table rejects at the stuck configuration: no choice string accepts.
example (x : List Bool) (τ : ℕ) (hτ : Nat.card (Action 0 Bool Bool) ≤ τ) :
    stuck.choiceTable.acceptCount x τ = 0 :=
  Nat.eq_zero_of_not_pos fun h =>
    (stuck_decides.mem_iff_acceptCount_choiceTable_pos (a := x) (by simpa using hτ)).mpr h

/-! ### Class-level normal forms -/

example : {b : Bool | b = true} ∈ Complexity.BPTIME MultiTapeTM.encBool fun _ => 1 :=
  ⟨1, 0, 0, Unit, inferInstance, echo, by simpa using echo_decides⟩

example (h : {b : Bool | b = true} ∈ Complexity.BPTIME MultiTapeTM.encBool fun _ => 1) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapePTM k Bool State)
      (c₁ c₂ : ℕ), ∀ a τ, c₁ * 1 + c₂ ≤ τ →
        (a ∈ {b : Bool | b = true} ↔ 2 ^ τ < 2 * machine.acceptCount (MultiTapeTM.encBool a) τ) :=
  Complexity.exists_acceptCount_of_mem_BPTIME h

end CslibFrontierTests.HPVChoiceCount

/-! Interval steps of a concrete fair-coin machine, decided by finite simulation: the finite
storage of an embedded window is evaluated, and the semantic interval step follows. -/

namespace CslibFrontierTests.HPVIntervalSimulation

open Turing MultiTapeMachine MultiTapePTM Cslib.Turing

/-- On one work tape, write every coin and move right; the input head moves right too. The first
step emits its coin; then the machine keeps walking without output. -/
private def walk : MultiTapePTM 1 Bool Bool where
  initial := false
  tr state _ _ _ bit := .step
    { inputTape := 1,
      workTapes := fun _ => (some (some bit), 1),
      output := if state then none else some bit, state := some true }
    Empty.elim Empty.elim

/-- The blocks of the start: every head in block `0` at offset `0`. -/
private def J₀ : Option (Fin 1) → ℤ := fun _ => 0

/-- The start record: state `false`, offsets `0`, nothing emitted. -/
private def c₀ : BlockControl 1 Bool 2 := ⟨some false, fun _ => 0, .empty⟩

/-- After the coins `true, false`: state `true`; the input head at coordinate `1` (clamped at the
right end cell of the one-symbol input), offset `1`; the work head at `2`, offset `0` in block
`1`; and the emitted word `[true]`. -/
private def c₁ : BlockControl 1 Bool 2 :=
  ⟨some true, fun head => match head with | none => 1 | some _ => 0, .accept⟩

/-- The work tape after the coins `true, false`: the middle block holds them. -/
private def w₁ : Fin 1 → Fin 3 → ZMod 2 → Option Bool := fun _ d r =>
  if d = 1 then some (r = 0) else none

/-- The blocks move: the input head stays in block `0`, the work head moves to block `1`. -/
private def δ₁ : Option (Fin 1) → SignType := fun head => match head with | none => 0 | some _ => 1

-- The finite simulation decides the interval condition by evaluation.
example : walk.LocalIntervalStep 2 [true] J₀ δ₁ c₀ (fun _ _ _ => none) [true, false] c₁ w₁ := by
  decide

-- A different leaving record (output track `other`) fails.
example : ¬ walk.LocalIntervalStep 2 [true] J₀ δ₁ c₀ (fun _ _ _ => none) [true, false]
    ⟨some true, fun head => match head with | none => 1 | some _ => 0, .other⟩ w₁ := by
  decide

-- `BlockControl` has computable exposed `DecidableEq` and `Fintype`.
example : c₀ ≠ c₁ ∧ Fintype.card (BlockControl 1 Bool 2) = 36 := by
  decide

-- So the semantic interval step on the integer-indexed tapes holds.
example : walk.IntervalStep 2 [true] J₀ δ₁ c₀ (fun _ _ _ => none) [true, false] c₁ w₁ :=
  (walk.intervalStep_iff_localIntervalStep 2 _ _ _ _ _ _ _ _).mpr (by decide)

end CslibFrontierTests.HPVIntervalSimulation

/-! Views, embeddings and interval steps of a concrete choice-string run, with blocks of
length `2`. -/

namespace CslibFrontierTests.HPVIntervalTensors

open Turing MultiTapeMachine

/-- On one work tape, write the coin and move right on `true`, left on `false`. The input head
moves right on `true` too. -/
private def zigzag : MultiTapePTM 1 Bool Unit where
  initial := ()
  tr _ _ _ _ bit := .step
    { inputTape := if bit then 1 else 0,
      workTapes := fun _ => (some (some bit), if bit then 1 else -1),
      output := none, state := some () }
    Empty.elim Empty.elim

/-- Replays on upstream configurations, evaluated through the computable interpreter. -/
private theorem stepCoins_eq (coins : List Bool) (cfg : Cfg 1 Bool Unit [true, false]) :
    zigzag.stepCoins coins cfg =
      (zigzag.runClosedConfigFromCoins coins { tapes := cfg }).tapes :=
  (MultiTapePTM.tapes_runClosedConfigFromCoins zigzag coins { tapes := cfg }).symm

private def start : Cfg 1 Bool Unit [true, false] := Cfg.init () [true, false]

/-! ### Embedding a view keeps the window and forgets the rest -/

/-- The start configuration with marks in its window `[-2, 4)` (cell `3`) and outside it
(cell `5`). -/
private def marked : Cfg 1 Bool Unit [true, false] :=
  { start with workTapes := fun _ z => if z = 3 ∨ z = 5 then some false else none }

/-- The configuration embedded from the view of `marked`. -/
private noncomputable def markedView : Cfg 1 Bool Unit [true, false] :=
  embedCfg 2 (marked.blockIndex 2) (marked.blockControl 2)
    (marked.windowContents 2 (marked.blockIndex 2))

-- The mark in the window is kept.
example : markedView.workTapes 0 3 = some false :=
  (agreeOn_embedCfg_view marked).workTapes_eq 0 3 (by simp [Cfg.blockWindow, marked, start])

-- The mark outside the window is forgotten: block `2` is not part of the view.
example : markedView.workTapes 0 5 = none := by
  simp only [markedView, embedCfg, windowCell]
  rw [dite_eq_right (by decide)]

/-! ### Interval steps -/

/-- After `true, true` both heads have moved two cells to the right. -/
private noncomputable def after : Cfg 1 Bool Unit [true, false] :=
  zigzag.stepCoins [true, true] start

private theorem headPos_after : after.headPos = fun _ => 2 := by
  funext head
  cases head <;> (rw [after, stepCoins_eq]; rfl)

-- The interval wrote `true` into cells `0` and `1`: offsets `0` and `1` of the middle block.
example : after.windowContents 2 (start.blockIndex 2) 0 1 = fun _ => some true := by
  funext r
  fin_cases r <;> (rw [after, stepCoins_eq]; rfl)

/-- Both heads move one block to the right. -/
private theorem blockIndex_after (head : Option (Fin 1)) :
    after.blockIndex 2 head = start.blockIndex 2 head + ((1 : SignType) : ℤ) := by
  simp only [Cfg.blockIndex, headPos_after, Cfg.headPos_init, start]
  rfl

-- From the view of `start`, the interval step on `true, true` leaves the record and window of
-- the true replay and moves both blocks by `+1`.
example : zigzag.IntervalStep 2 [true, false] (start.blockIndex 2) (fun _ => 1)
    (start.blockControl 2) (start.windowContents 2 (start.blockIndex 2)) [true, true]
    (after.blockControl 2) (after.windowContents 2 (start.blockIndex 2)) :=
  (zigzag.intervalStep_view_iff 2 start (by decide) _ _ _).mpr ⟨rfl, rfl, blockIndex_after⟩

-- The schedule entry is checked: the step does not keep the work head in its block.
example : ¬ zigzag.IntervalStep 2 [true, false] (start.blockIndex 2) (fun _ => 0)
    (start.blockControl 2) (start.windowContents 2 (start.blockIndex 2)) [true, true]
    (after.blockControl 2) (after.windowContents 2 (start.blockIndex 2)) := by
  rw [zigzag.intervalStep_view_iff 2 start (by decide)]
  rintro ⟨-, -, h⟩
  have := (h (some 0)).symm.trans (blockIndex_after (some 0))
  simp at this

/-- An entry of the interval tensor counts at most the `4` bit strings of the interval. -/
example : zigzag.intervalCount 2 [true, false] (start.blockIndex 2) (fun _ => 1)
    (start.blockControl 2) (start.windowContents 2 (start.blockIndex 2))
    (after.blockControl 2) (after.windowContents 2 (start.blockIndex 2)) ≤ 4 :=
  zigzag.intervalCount_le 2 _ _ _ _ _ _ _

/-! ### Bits of an interval -/

-- With two intervals of two bits, interval `1` replays bits `2` and `3`.
example (y : Fin (2 * 2) → Bool) :
    zigzag.intervalStart 2 (List.ofFn y) start 2 =
      zigzag.stepCoins [y 2, y 3] (zigzag.intervalStart 2 (List.ofFn y) start 1) := by
  exact zigzag.intervalStart_succ_ofFn y start 1

end CslibFrontierTests.HPVIntervalTensors

/-! Interval counts of a concrete fair-coin machine on plain data: the count is evaluated, the
interval tensor follows, and the polynomial-time certificate applies with a satisfiable budget. -/

namespace CslibFrontierTests.HPVIntervalCount

open Turing MultiTapeMachine MultiTapePTM Cslib.Turing

/-- On one work tape, write every coin and move right; the input head moves right too. The first
step emits its coin; then the machine keeps walking without output. -/
private def walk : MultiTapePTM 1 Bool Bool where
  initial := false
  tr state _ _ _ bit := .step
    { inputTape := 1,
      workTapes := fun _ => (some (some bit), 1),
      output := if state then none else some bit, state := some true }
    Empty.elim Empty.elim

/-- The blocks of the start: every head in block `0`. -/
private def J₀ : Option (Fin 1) → ℤ := fun _ => 0

/-- The input head stays in block `0`, the work head moves to block `1`. -/
private def δ₁ : Option (Fin 1) → SignType := fun head => match head with | none => 0 | some _ => 1

/-- The start record: state `false`, offsets `0`, nothing emitted. -/
private def c₀ : BlockControl 1 Bool 2 := ⟨some false, fun _ => 0, .empty⟩

/-- After the coins `true, false`: state `true`, the input head at offset `1`, the work head at
offset `0` of block `1`, and output track `accept`. -/
private def c₁ : BlockControl 1 Bool 2 :=
  ⟨some true, fun head => match head with | none => 1 | some _ => 0, .accept⟩

/-- The work tape after the coins `true, false`: the middle block holds them. -/
private def w₁ : Fin 1 → Fin 3 → ZMod 2 → Option Bool := fun _ d r =>
  if d = 1 then some (r = 0) else none

-- The plain data of the records and windows.
example : controlData c₁ = ⟨some true, fun head => match head with | none => 1 | some _ => 0,
    .accept⟩ := by
  refine ControlData.ext rfl (funext fun head => ?_) rfl
  cases head <;> rfl

example : windowCells 2 (w₁ 0) = [none, none, some true, some false, none, none] := by decide

-- Of the four coin strings of two bits, only `true, false` leaves the record `c₁` and the window
-- `w₁`, evaluated on plain data.
example : walk.localIntervalCount 2 [true] J₀ δ₁ (controlData c₀)
    (fun _ => windowCells 2 fun _ _ => none) (controlData c₁) (fun h => windowCells 2 (w₁ h)) =
      1 := by
  decide

-- With output track `other` instead, no coin string qualifies.
example : walk.localIntervalCount 2 [true] J₀ δ₁ (controlData c₀)
    (fun _ => windowCells 2 fun _ _ => none)
    ⟨some true, fun head => match head with | none => 1 | some _ => 0, .other⟩
    (fun h => windowCells 2 (w₁ h)) = 0 := by
  decide

-- So the interval tensor is `1`.
example : walk.intervalCount 2 [true] J₀ δ₁ c₀ (fun _ _ _ => none) c₁ w₁ = 1 := by
  rw [← localIntervalCount_eq_intervalCount]
  decide

-- The certificate applies: with a fixed block length the budget `2 ^ b (2 b + 1) ≤ 20` holds, so
-- the count of the arguments with a computed input is polynomial-time.
example : MultiTapeTM.ComputableInPolyTime (fun x : List Bool =>
    (⟨x, 2, J₀, δ₁, controlData c₀, fun _ => windowCells 2 fun _ _ => none, controlData c₁,
      fun h => windowCells 2 (w₁ h)⟩ : IntervalData 1 Bool).count walk)
    MultiTapeTM.encBits MultiTapeTM.encUnary :=
  computableInPolyTime_localIntervalCount walk
    (encIntervalData_mk_polyTime MultiTapeTM.ComputableInPolyTime.id'
      (.const _) (.const _) (.const _) (.const _) (.const _) (.const _) (.const _))
    (size := fun _ => 20) (Cslib.PolynomiallyBounded.const 20) fun _ => by norm_num

-- Wire-layout witnesses (Encodings Rule 5): `encControlData`, `encLocalCfg`, and `encIntervalData`
-- preserve their exact pre-migration bitstrings bit-for-bit.
example {k : ℕ} {State : Type} [Finite State] (c : ControlData k State) :
    encControlData c =
      MultiTapeTM.encProd (MultiTapeTM.encFinite (Option State))
        (MultiTapeTM.encProd (MultiTapeTM.encPi MultiTapeTM.encUnary)
          (MultiTapeTM.encFinite OutputSummary))
        (c.state, c.offsets, c.track) := rfl

example {k : ℕ} {State : Type} [Finite State] (l : LocalCfg k State) :
    encLocalCfg l =
      MultiTapeTM.encProd (MultiTapeTM.encFinite (Option State))
        (MultiTapeTM.encProd MultiTapeTM.encUnary
          (MultiTapeTM.encProd (MultiTapeTM.encPi (MultiTapeTM.encBiTape MultiTapeTM.encBool))
            (MultiTapeTM.encProd (MultiTapeTM.encPi MultiTapeTM.encIntBin)
              (MultiTapeTM.encFinite OutputSummary))))
        (l.state, l.inputPos, l.workTapes, l.workTapePos, l.track) := rfl

example {k : ℕ} {State : Type} [Finite State] (d : IntervalData k State) :
    encIntervalData d =
      MultiTapeTM.encProd MultiTapeTM.encBits
        (MultiTapeTM.encProd MultiTapeTM.encUnary
          (MultiTapeTM.encProd (MultiTapeTM.encPi MultiTapeTM.encIntBin)
            (MultiTapeTM.encProd (MultiTapeTM.encFinite (Option (Fin k) → SignType))
              (MultiTapeTM.encProd encControlData
                (MultiTapeTM.encProd encWindowCells
                  (MultiTapeTM.encProd encControlData encWindowCells))))))
        (d.input, d.b, d.J, d.δ, d.cIn, d.wIn, d.cOut, d.wOut) := rfl

-- External `module` callers can assemble `LocalCfg` certificates via `encLocalCfg_mk_polyTime`,
-- compose `computableInPolyTime_localRun` with all five `encLocalCfg_*_polyTime` projections and
-- project all eight `IntervalData` fields via `encIntervalData_*_polyTime`, and unfold
-- `encLocalCfg` and `encIntervalData` across `module` boundaries via `encLocalCfg_apply` and
-- `encIntervalData_apply`.
example :
    (MultiTapeTM.ComputableInPolyTime (fun d : IntervalData 1 Bool =>
        (walk.localRun d.input [true, false]
          ⟨some true, 0, fun _ => BiTape.ofCells [] 0, fun _ => 0, .empty⟩).state)
        encIntervalData (MultiTapeTM.encFinite (Option Bool)) ∧
      MultiTapeTM.ComputableInPolyTime (fun d : IntervalData 1 Bool =>
        (walk.localRun d.input [true, false]
          ⟨some true, 0, fun _ => BiTape.ofCells [] 0, fun _ => 0, .empty⟩).inputPos)
        encIntervalData MultiTapeTM.encUnary ∧
      MultiTapeTM.ComputableInPolyTime (fun d : IntervalData 1 Bool =>
        (walk.localRun d.input [true, false]
          ⟨some true, 0, fun _ => BiTape.ofCells [] 0, fun _ => 0, .empty⟩).workTapes)
        encIntervalData (MultiTapeTM.encPi (MultiTapeTM.encBiTape MultiTapeTM.encBool)) ∧
      MultiTapeTM.ComputableInPolyTime (fun d : IntervalData 1 Bool =>
        (walk.localRun d.input [true, false]
          ⟨some true, 0, fun _ => BiTape.ofCells [] 0, fun _ => 0, .empty⟩).workTapePos)
        encIntervalData (MultiTapeTM.encPi MultiTapeTM.encIntBin) ∧
      MultiTapeTM.ComputableInPolyTime (fun d : IntervalData 1 Bool =>
        (walk.localRun d.input [true, false]
          ⟨some true, 0, fun _ => BiTape.ofCells [] 0, fun _ => 0, .empty⟩).track)
        encIntervalData (MultiTapeTM.encFinite OutputSummary)) ∧
      (MultiTapeTM.ComputableInPolyTime (fun d : IntervalData 1 Bool => d.b)
        encIntervalData MultiTapeTM.encUnary ∧
       MultiTapeTM.ComputableInPolyTime (fun d : IntervalData 1 Bool => d.J)
        encIntervalData (MultiTapeTM.encPi MultiTapeTM.encIntBin) ∧
       MultiTapeTM.ComputableInPolyTime (fun d : IntervalData 1 Bool => d.δ)
        encIntervalData (MultiTapeTM.encFinite _) ∧
       MultiTapeTM.ComputableInPolyTime (fun d : IntervalData 1 Bool => d.cIn)
        encIntervalData encControlData ∧
       MultiTapeTM.ComputableInPolyTime (fun d : IntervalData 1 Bool => d.wIn)
        encIntervalData encWindowCells ∧
       MultiTapeTM.ComputableInPolyTime (fun d : IntervalData 1 Bool => d.cOut)
        encIntervalData encControlData ∧
       MultiTapeTM.ComputableInPolyTime (fun d : IntervalData 1 Bool => d.wOut)
        encIntervalData encWindowCells) ∧
      (0 < (encLocalCfg
        (⟨some true, 0, fun _ => BiTape.ofCells [] 0, fun _ => 0, .empty⟩ :
          LocalCfg 1 Bool)).length ∧
       0 < (encIntervalData (⟨[true], 2, J₀, δ₁, controlData c₀,
        fun _ => windowCells 2 fun _ _ => none, controlData c₁,
        fun h => windowCells 2 (w₁ h)⟩ : IntervalData 1 Bool)).length) := by
  have hd : MultiTapeTM.ComputableInPolyTime (fun d : IntervalData 1 Bool => d)
      encIntervalData encIntervalData :=
    MultiTapeTM.ComputableInPolyTime.id'
  have hstart : MultiTapeTM.ComputableInPolyTime
      (fun _ : IntervalData 1 Bool =>
        (⟨some true, 0, fun _ => BiTape.ofCells [] 0, fun _ => 0, .empty⟩ : LocalCfg 1 Bool))
      encIntervalData encLocalCfg :=
    encLocalCfg_mk_polyTime (.const _) (.const _) (.const _) (.const _) (.const _)
  have hrun := computableInPolyTime_localRun walk (encIntervalData_input_polyTime hd)
    (.const [true, false]) hstart
  refine ⟨⟨encLocalCfg_state_polyTime hrun, encLocalCfg_inputPos_polyTime hrun,
      encLocalCfg_workTapes_polyTime hrun, encLocalCfg_workTapePos_polyTime hrun,
      encLocalCfg_track_polyTime hrun⟩,
    ⟨encIntervalData_b_polyTime hd, encIntervalData_J_polyTime hd, encIntervalData_δ_polyTime hd,
      encIntervalData_cIn_polyTime hd, encIntervalData_wIn_polyTime hd,
      encIntervalData_cOut_polyTime hd, encIntervalData_wOut_polyTime hd⟩, ?_, ?_⟩
  · rw [encLocalCfg_apply, encLocalCfgFields, MultiTapeTM.encProd_apply]
    simp [MultiTapeTM.encFinite]
  · rw [encIntervalData_apply, encIntervalDataFields, MultiTapeTM.encProd_apply,
      MultiTapeTM.encBits_apply]
    simp

end CslibFrontierTests.HPVIntervalCount
