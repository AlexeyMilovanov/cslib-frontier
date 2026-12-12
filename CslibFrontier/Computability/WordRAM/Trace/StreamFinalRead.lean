/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# The native sequential pass reads the reserved stream cells

One fixed register program scans the reserved output addresses in increasing order.
Each iteration performs one load and advances the address and remaining count.

## Main definitions

* `code` scans from `initial`. The function `afterReads` models the prefix states,
  with `ReadReg.cursor` and `ReadReg.word` tracking the address and loaded word.

## Main results

* `code_exec`: the exact clock is five ticks per cell and two ticks to finish.
* `load_at`: one load from the modeled prefix state returns the original word.
  Locating that state in a full trace is a separate step.
* `afterReads_mem`: the pass preserves memory.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.Writer.FinalRead

namespace ReadReg

/-- Address of the next reserved output cell. -/
abbrev cursor : Fin 5 := 0
/-- Number of reserved cells still to read. -/
private abbrev remaining : Fin 5 := 1
/-- Literal increment for the address and decrement for the count. -/
private abbrev one : Fin 5 := 2
/-- Literal zero for the loop test. -/
private abbrev zero : Fin 5 := 3
/-- The last loaded word. -/
abbrev word : Fin 5 := 4

end ReadReg

open ReadReg

private def readOne : Code .exact 5 := .op (.load word cursor)
private def advance : Code .exact 5 :=
  .seq (.op (.exactBin .add cursor cursor one)) (.op (.exactBin .sub remaining remaining one))
private def body : Code .exact 5 := .seq readOne advance

/-- A fixed native loop loads every reserved output cell in increasing order. -/
def code : Code .exact 5 := .loop (.lt zero remaining) body

/-- The read pass starts at `base`, with `count` cells and unchanged memory. -/
def initial (base count : ℕ) (m : ℕ → ℕ) : Data 5 := ⟨![base, count, 1, 0, 0], m⟩

private def stepData (x : Data 5) : Data 5 :=
  ((x.set word (x.mem (x.regs cursor))).set cursor (x.regs cursor + 1)).set
    remaining (x.regs remaining - 1)

/-- The physical reader state after the stated number of read iterations. -/
def afterReads : ℕ → Data 5 → Data 5
  | 0, x => x
  | n + 1, x => afterReads n (stepData x)

private theorem step_fields (x : Data 5) :
    (stepData x).regs cursor = x.regs cursor + 1 ∧
    (stepData x).regs remaining = x.regs remaining - 1 ∧
    (stepData x).regs one = x.regs one ∧
    (stepData x).regs zero = x.regs zero ∧
    (stepData x).mem = x.mem := by
  wram_simp [stepData]

private theorem body_exec (w : ℕ) (x : Data 5) (hone : x.regs one = 1)
    (hp : Fits w (x.regs cursor + 1)) (hr : 1 ≤ x.regs remaining)
    (hc : Fits w (x.regs remaining)) : Exec w body x (stepData x) 3 := by
  have hsub := hc.of_le (Nat.sub_le (x.regs remaining) 1)
  refine WP.Exact.exec ?_
  wram_exec [body, readOne, advance, hone, hp, hr, hsub]
  rfl

private theorem loop_exec (w n : ℕ) (x : Data 5) (hone : x.regs one = 1)
    (hzero : x.regs zero = 0) (hrem : x.regs remaining = n)
    (hfit : Fits w (x.regs cursor + n)) : Exec w code x (afterReads n x) (5 * n + 2) := by
  induction n generalizing x with
  | zero => exact .loop_exit (by simp [Cond.Holds, hzero, hrem])
  | succ n ih =>
    obtain ⟨hp, hm, h₁, h₀, _⟩ := step_fields x
    have hl : (Cond.lt zero remaining).Holds x := by simp [Cond.Holds, hzero, hrem]
    have hb := body_exec w x hone (hfit.of_le (by omega)) (by omega) (hfit.of_le (by omega))
    have hr := ih (stepData x) (h₁.trans hone) (h₀.trans hzero) (by
      rw [hm, hrem]
      omega)
      (hfit.of_le (by omega))
    rw [show 5 * (n + 1) + 2 = 3 + (5 * n + 2) + 2 by omega]
    exact .loop_iter hl hb hr

/-- The complete native pass costs five instructions per reserved cell and two to finish. -/
theorem code_exec (w base count : ℕ) (m : ℕ → ℕ) (hfit : Fits w (base + count)) :
    Exec w code (initial base count m) (afterReads count (initial base count m)) (5 * count + 2) :=
  loop_exec w count _ rfl rfl rfl hfit

private theorem prefix_fields (n : ℕ) (x : Data 5) :
    (afterReads n x).regs cursor = x.regs cursor + n ∧ (afterReads n x).mem = x.mem := by
  induction n generalizing x with
  | zero => simp [afterReads]
  | succ n ih =>
    obtain ⟨ha, hm⟩ := ih (stepData x)
    obtain ⟨ha', _, _, _, hm'⟩ := step_fields x
    refine ⟨?_, hm.trans hm'⟩
    change (afterReads n (stepData x)).regs cursor = _
    rw [ha, ha']
    omega

/-- The load at each loop prefix reads that cell of the original reserved output memory. -/
theorem load_at (w base count : ℕ) (m : ℕ → ℕ) (i : Fin count) :
    let x := afterReads i.val (initial base count m)
    ∃ y, Exec w (.op (.load word cursor) : Code .exact 5) x y 1 ∧
      y.regs word = m (base + i.val) := by
  let x := afterReads i.val (initial base count m)
  obtain ⟨ha, hm⟩ := prefix_fields i.val (initial base count m)
  exact ⟨x.set word (x.mem (x.regs cursor)), Exec.load,
    by
      simp only [x, Data.set_regs, Function.update_self, ha, hm]
      rfl⟩

/-- The final read pass leaves memory unchanged. -/
theorem afterReads_mem (base count : ℕ) (m : ℕ → ℕ) :
    (afterReads count (initial base count m)).mem = m :=
  (prefix_fields count (initial base count m)).2

end Cslib.WordRAM.RegisterTrace.Jobs.Writer.FinalRead
