/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ScratchInput
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Serialize a row from computed WordRAM registers

A fixed column layout may repeat a register. The serializer advances its destination pointer
by the row length and preserves the source bank, including when consecutive columns coincide.
The theorem `exec` shows that `code` writes `words` starting at `dest`, using `one` as its stride.
-/

public section

namespace Cslib.WordRAM.RegisterRow

variable {r : ℕ}

/-- Pointer to the next output cell. -/
abbrev dest : Fin (r + 2) := Fin.natAdd r 0

/-- Register holding the increment for the destination pointer. -/
abbrev one : Fin (r + 2) := Fin.natAdd r 1

private def store (i : Fin r) : Code .exact (r + 2) :=
  .seq (.op (.store dest (i.castAdd 2))) (.op (.exactBin .add dest dest one))

/-- Emit one store and pointer increment for each selected register. -/
def code : List (Fin r) → Code .exact (r + 2)
  | [] => .op (.copy dest dest)
  | i :: is => .seq (store i) (code is)

/-- The initial source values in column order, with repetitions. -/
@[expose] def words (x : Data (r + 2)) (cols : List (Fin r)) :=
  cols.map fun i => x.regs (i.castAdd 2)

/-- The written slice contains the exact original register values in column order. -/
theorem exec {w : ℕ} (cols : List (Fin r)) (x : Data (r + 2)) (unit : x.regs one = 1)
    (room : Fits w (x.regs dest + cols.length)) :
    ∃ y, ExecWithin w (code cols) x y (2 * cols.length + 1) ∧
      y.mem = ScratchInput.installPrefix x.mem ((words x cols).getD · 0) (x.regs dest) cols.length ∧
      (∀ i : Fin r, y.regs (i.castAdd 2) = x.regs (i.castAdd 2)) ∧
      y.regs dest = x.regs dest + cols.length ∧ y.regs one = 1 := by
  have away (i : Fin r) : i.castAdd 2 ≠ dest := by
    intro eq
    have := congrArg Fin.val eq
    change i.val = r + 0 at this
    omega
  have distinct : (one : Fin (r + 2)) ≠ dest := by
    intro eq
    have := congrArg Fin.val eq
    change r + 1 = r + 0 at this
    omega
  induction cols generalizing x with
  | nil =>
    refine ⟨x.set dest (x.regs dest), ExecWithin.copy, by simp [ScratchInput.installPrefix_zero],
      fun i => by simp [Data.set], ?_, ?_⟩
    · simp [Data.set]
    · simpa [Data.set, Function.update_of_ne distinct] using unit
  | cons i is ih =>
    let addr := x.regs dest
    let x' := (x.write addr (x.regs (i.castAdd 2))).set dest (addr + 1)
    have inc : Fits w (addr + 1) := room.of_le (by simp [addr])
    have step : Exec w (store i) x x' 2 := by
      apply WP.Exact.exec
      wram_exec [store, unit, inc, addr]
      rfl
    have kept (a : Fin r) : x'.regs (a.castAdd 2) = x.regs (a.castAdd 2) := by
      simp [x', Data.set, Data.write, Function.update_of_ne (away a)]
    have next : x'.regs dest = addr + 1 := by simp [x', Data.set]
    have nextOne : x'.regs one = 1 := by
      simpa [x', Data.set, Data.write, Function.update_of_ne distinct] using unit
    have enough : Fits w (x'.regs dest + is.length) := by
      rw [next, Nat.add_assoc, Nat.add_comm 1]
      exact room
    obtain ⟨z, run, out, kept', endAt, oneAt⟩ := ih x' nextOne enough
    have same : words x' is = words x is := by simp [words, kept]
    have contents := ScratchInput.installPrefix_cons x.mem addr (x.regs (i.castAdd 2)) (words x is)
    simp only [words, List.length_map] at contents
    refine ⟨z, (step.within.seq run).mono (by simp only [List.length_cons]; omega), ?_,
      fun a => (kept' a).trans (kept a), ?_, oneAt⟩
    · rw [out, same, next]
      exact contents
    · rw [endAt, next]
      simp [addr, Nat.add_assoc, Nat.add_comm 1]

end Cslib.WordRAM.RegisterRow
