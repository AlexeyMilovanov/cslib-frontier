/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy.AlternatingLogTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.WordTape

/-!
# Tests for `AlternatingLogTime`

Concrete boundary and evaluation witnesses for `readIndexBits`, `RandomAccessAltCfg.indexAddr`,
`RandomAccessAltMachine` execution and halted-state lemmas, `Turing.wordTape`, `foldCmp`,
`GuessRun`, and `FindMaxSpec`.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.LogarithmicTimeHierarchy.AltLogTime

open Cslib Cslib.BitString Cslib.Complexity Turing.MultiTapeTM

/-- `readIndexBits` stops at the first blank (`none`) cell (and at `L = fuel` on `tapeBits`),
while `indexAddr` decodes the little-endian prefix (ignoring non-blank symbols after a blank gap
or at negative indices). -/
example :
    let tape : ℤ → Option Bool := fun z =>
      if z = 0 then some true
      else if z = 1 then some false
      else if z = 2 then some true
      else if z = 4 then some true
      else none
    let cfg : RandomAccessAltCfg 0 Unit :=
      { state := (), indexTape := tape, indexPos := 0,
        workTapes := Fin.elim0, workTapePos := Fin.elim0, steps := 5 }
    readIndexBits tape 6 0 = [true, false, true] ∧ cfg.indexAddr = 5 ∧
    readIndexBits (tapeBits 3 5) 3 0 = [true, false, true] ∧
    lsbValue (readIndexBits (tapeBits 3 5) 3 0) = 5 ∧
    readIndexBits (tapeBits 1 1) 0 0 = [] := by
  decide

/-- Concrete 1-alternation `RandomAccessAltMachine` boundary witness: an existential initial state
branches to a universal query state inspecting `input[0]?` (returning `none` on empty input `[]`),
recording `altCount = 1` along every length-2 coin trace, distinguishing `[true]`, `[false]`, and
`[]`, and satisfying halted-state stability (`next_of_halted`, `stepCoins_of_halted`,
`altCount_of_halted`). -/
example :
    let M : RandomAccessAltMachine 0 (Fin 4) :=
      { q₀ := 0
        kind | 0 => .existential | 1 => .universal | 2 => .accept | 3 => .reject
        tr q ib is ws _ :=
          let next := match q with
            | 0 => 1
            | 1 => if ib == some true then 2 else 3
            | q => q
          { nextState := next, indexWrite := is, indexDir := 0,
            workWrite := ws, workDir := fun _ => 0 } }
    let accCfg : RandomAccessAltCfg 0 (Fin 4) := { M.initCfg with state := 2 }
    M.AcceptsWithin [true] 2 M.initCfg ∧
    ¬ M.AcceptsWithin [false] 2 M.initCfg ∧
    ¬ M.AcceptsWithin [] 2 M.initCfg ∧
    M.altCount [true] [false, true] M.initCfg = 1 ∧
    M.next [true] false accCfg = accCfg ∧
    M.stepCoins [true] [false, true] accCfg = accCfg ∧
    M.altCount [true] [false, true] accCfg = 0 := by
  intro M accCfg
  have hhalted : M.IsHalted accCfg.state := Or.inl rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨false, fun b => by cases b <;> rfl⟩
  · rintro ⟨b, h⟩; cases b <;> exact absurd (h false) (by intro hc; cases hc)
  · rintro ⟨b, h⟩; cases b <;> exact absurd (h false) (by intro hc; cases hc)
  · decide
  · exact M.next_of_halted [true] false hhalted
  · exact M.stepCoins_of_halted [true] [false, true] hhalted
  · exact M.altCount_of_halted [true] [false, true] hhalted

/-- Shared 1-indexed `Turing.wordTape` boundary, append, and erase identities. -/
example :
    let w := [true, false, true]
    Turing.wordTape w 0 = none ∧
    Turing.wordTape w 2 = some false ∧
    Turing.wordTape w 4 = none ∧
    Function.update (Turing.wordTape [true, false]) (3 : ℤ) (some true) = Turing.wordTape w ∧
    Function.update (Turing.wordTape (w.take 2)) (2 : ℤ) none = Turing.wordTape (w.take 1) ∧
    Function.update (Turing.wordTape (w.take 4)) (4 : ℤ) none = Turing.wordTape (w.take 3) := by
  intro w
  refine ⟨Turing.wordTape_zero w, ?_, ?_, ?_, ?_, ?_⟩
  · exact Turing.wordTape_of_pos w (by decide) (by decide)
  · exact Turing.wordTape_none (by decide)
  · exact Turing.wordTape_update_append_nat [true, false] true
  · exact Turing.wordTape_take_erase w (k := 1)
  · exact Turing.wordTape_take_erase w (k := 3)

/-- Shared `foldCmp` evaluation witness. -/
example : foldCmp 5 6 3 = .lt := by
  rw [foldCmp_eq_compare]
  decide

/-- Concrete `GuessRun.of_spec`, `GuessRun.seq_spec`, and `DetRun.single` composition witness. -/
example :
    let M : RandomAccessAltMachine 0 (Fin 5) :=
      { q₀ := 0
        kind | 0 | 1 | 2 => .existential | 3 => .reject | 4 => .accept
        tr q _ is ws b := match q with
          | 0 => { nextState := if b then 2 else 1, indexWrite := is, indexDir := 0,
                   workWrite := ws, workDir := fun _ => 0 }
          | 1 => { nextState := 3, indexWrite := is, indexDir := 0,
                   workWrite := ws, workDir := fun _ => 0 }
          | 2 => { nextState := 4, indexWrite := is, indexDir := 0,
                   workWrite := ws, workDir := fun _ => 0 }
          | q => { nextState := q, indexWrite := is, indexDir := 0,
                   workWrite := ws, workDir := fun _ => 0 } }
    M.RunsInTimeAndAlt [] 2 0 ∧
    M.AcceptsWithin [] 2 M.initCfg := by
  intro M
  let cfgFwd : List Bool → RandomAccessAltCfg 0 (Fin 5)
    | [] => M.initCfg
    | b :: _ => { M.initCfg with state := if b then 2 else 1, steps := 1 }
  let cfgEnd (v : ℕ) : RandomAccessAltCfg 0 (Fin 5) :=
    { M.initCfg with state := if v = 0 then 3 else 4, steps := 2 }
  have hstep (q q' : Fin 5) (s : ℕ) (b : Bool) (hk : M.kind q = .existential)
      (htr : ∀ ib is ws, M.tr q ib is ws b =
        { nextState := q', indexWrite := is, indexDir := 0,
          workWrite := ws, workDir := fun _ => 0 }) :
      M.next [] b { M.initCfg with state := q, steps := s } =
        { M.initCfg with state := q', steps := s + 1 } := by
    unfold RandomAccessAltMachine.next
    simp only [hk, htr, RandomAccessAltMachine.initCfg, SignType.coe_zero, add_zero,
      Function.update_eq_self]
  have hgr : GuessRun false M [] 1 2 M.initCfg cfgEnd := by
    refine GuessRun.of_spec false M [] 1 1 cfgFwd cfgEnd
      (fun bs _ => by
        rcases bs with _ | ⟨b, _⟩
        · rfl
        · cases b <;> rfl)
      (fun bs b hbs => ?_) (fun bs hbs => ?_) (fun v hv => by
        rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide)
    · obtain rfl : bs = [] := List.length_eq_zero_iff.mp (Nat.lt_one_iff.mp hbs)
      exact hstep 0 (if b then 2 else 1) 0 b rfl fun _ _ _ => rfl
    · rcases bs with _ | ⟨b, _ | _⟩
      · simp only [List.length_nil] at hbs
        omega
      · refine DetRun.single false M [] (by cases b <;> rfl) fun _ => ?_
        cases b
        · exact hstep 1 3 1 false rfl fun _ _ _ => rfl
        · exact hstep 2 4 1 true rfl fun _ _ _ => rfl
      · simp only [List.length_cons] at hbs
        omega
  have hrem (v : ℕ) (hs : M.IsHalted (cfgEnd v).state) (coins : List Bool)
      (hc : coins.length = 0) :
      M.IsHalted (M.stepCoins [] coins (cfgEnd v)).state ∧
        M.altCount [] coins (cfgEnd v) ≤ 0 := by
    rw [List.length_eq_zero_iff.mp hc]
    exact ⟨hs, Nat.zero_le _⟩
  have hseq := hgr.seq_spec (P := fun v => v = 1) (T := 2) (rem := 0) (alt := 0) le_rfl
    fun v hv => by
      rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
      · exact ⟨hrem 0 (Or.inr rfl),
          ⟨fun h => absurd h (M.not_acceptsWithin_of_reject [] 0 rfl), fun h => by cases h⟩⟩
      · exact ⟨hrem 1 (Or.inl rfl), ⟨fun _ => rfl, fun _ => M.acceptsWithin_of_accept [] 0 rfl⟩⟩
  refine ⟨hseq.1, hseq.2.mpr ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨1, by decide, rfl⟩

/-- Concrete `FindMaxSpec` dispatch (`findMax_short` and `findMax_prefix` + `finish_halt`). -/
example :
    let M : RandomAccessAltMachine 1 (FindMaxSt ⊕ Bool) :=
      { q₀ := .inl .checkZero
        kind
          | .inl _ => .existential
          | .inr true => .accept
          | .inr false => .reject
        tr q ib is ws _ := match q with
          | .inl q' => findMaxAction false false true 0 Sum.inl (.inr true) (.inr false)
              (.inr true) q' ib is ws
          | .inr b => { nextState := .inr b, indexWrite := is, indexDir := 0,
                        workWrite := ws, workDir := fun _ => 0 } }
    M.RunsInTimeAndAlt [false] 2 0 ∧
    ¬ M.AcceptsWithin [false] 2 M.initCfg ∧
    M.AcceptsWithin [true, false, true] 16 M.initCfg := by
  intro M
  have hfm : FindMaxSpec M false false true 0 Sum.inl (.inr true) (.inr false) (.inr true) :=
    ⟨rfl, fun _ => rfl, rfl, rfl, fun _ _ _ _ _ => rfl⟩
  obtain ⟨hrunsS, haccS⟩ := findMax_short hfm (w := [false]) (Ttot := 2) le_rfl (by decide)
  have hpre : DetExRun M [true, false, true] 16 M.initCfg
      (findMaxExitCfg (.inr true) 0 (Nat.size ([true, false, true].length - 1)) 3 16) := by
    have h16 : 6 * Nat.size ([true, false, true].length - 1) + 4 = 16 := by decide
    have h := findMax_prefix hfm (w := [true, false, true]) (by decide)
    dsimp only at h
    rw [h16] at h
    exact h
  have hf := hpre.finish_halt le_rfl (Or.inl rfl) ⟨fun _ => trivial, fun _ => rfl⟩
  exact ⟨hrunsS, fun h => Bool.false_ne_true (haccS.mp h), hf.2.mpr trivial⟩

end CslibFrontierTests.Computability.Complexity.Classes.LogarithmicTimeHierarchy.AltLogTime
