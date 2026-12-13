/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ScratchInput
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Serialize a row from computed WordRAM registers

A fixed column layout may repeat a register. The serializer advances its destination pointer
by the row length and preserves the source bank, including when consecutive columns coincide.
The single-column step `store_exec` also supports interleaving computation with output.
The theorem `exec` shows that `code` writes `words` starting at `dest`, using `one` as its stride.
-/

public section

namespace Cslib.WordRAM.RegisterRow

variable {r : ℕ}

/-- Pointer to the next output cell. -/
abbrev dest : Fin (r + 2) := Fin.natAdd r 0

/-- Register holding the increment for the destination pointer. -/
abbrev one : Fin (r + 2) := Fin.natAdd r 1

/-- Emit a single source register and advance the destination pointer. -/
def store (i : Fin r) : Code .exact (r + 2) :=
  .seq (.op (.store dest (i.castAdd 2))) (.op (.exactBin .add dest dest one))

/-- One row step changes only the destination cell and pointer. -/
theorem store_exec {w : ℕ} (i : Fin r) (x : Data (r + 2)) (unit : x.regs one = 1)
    (room : Fits w (x.regs dest + 1)) :
    ∃ y, Exec w (store i) x y 2 ∧
      y.mem = Function.update x.mem (x.regs dest) (x.regs (i.castAdd 2)) ∧
      (∀ a : Fin r, y.regs (a.castAdd 2) = x.regs (a.castAdd 2)) ∧
      y.regs dest = x.regs dest + 1 ∧ y.regs one = 1 := by
  let y := (x.write (x.regs dest) (x.regs (i.castAdd 2))).set dest (x.regs dest + 1)
  refine ⟨y, ?_, rfl, fun a => ?_, by simp [y, Data.set], ?_⟩
  · apply WP.Exact.exec
    wram_exec [store, unit, room]
    rfl
  · simp [y, Data.set, Data.write, dest, Function.update_of_ne (Fin.castAdd_ne_natAdd a _)]
  · have distinct : (one : Fin (r + 2)) ≠ dest := by
      simp [dest, one, Fin.ext_iff]
    simpa [y, Data.set, Data.write, Function.update_of_ne distinct] using unit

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
  induction cols generalizing x with
  | nil =>
    exact ⟨x, ExecWithin.copy_self, (ScratchInput.installPrefix_zero ..).symm, fun _ => rfl,
      rfl, unit⟩
  | cons i is ih =>
    obtain ⟨x', step, written, kept, next, nextOne⟩ :=
      store_exec i x unit (room.of_le (by simp))
    have enough : Fits w (x'.regs dest + is.length) := by
      rw [next, Nat.add_assoc, Nat.add_comm 1]
      exact room
    obtain ⟨z, run, out, kept', endAt, oneAt⟩ := ih x' nextOne enough
    have same : words x' is = words x is := by simp [words, kept]
    have contents := ScratchInput.installPrefix_cons x.mem (x.regs dest)
      (x.regs (i.castAdd 2)) (words x is)
    simp only [words, List.length_map] at contents
    refine ⟨z, (step.within.seq run).mono (by
      simp [Nat.mul_succ, Nat.add_comm, Nat.add_left_comm]), ?_,
      fun a => (kept' a).trans (kept a), ?_, oneAt⟩
    · rw [out, same, next, written]
      exact contents
    · rw [endAt, next]
      simp [Nat.add_assoc, Nat.add_comm 1]

end Cslib.WordRAM.RegisterRow
