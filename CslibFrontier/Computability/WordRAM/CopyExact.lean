/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Copy
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.RestrictCode

/-!
# Copying an array on the exact basis

The seven-register copy loop uses only addition. Restricting the standard program to
that operation lets its execution transfer to the exact basis with the same step count.
This reuses the memory and register invariants of the original copy routine.

## Main definitions

* `Cslib.WordRAM.ArrayCopy.exactProgram` is the fixed exact-basis copy program.

## Main results

* `Cslib.WordRAM.ArrayCopy.exec_exact_with_registers` copies `n` words in at most `7 * n + 4`
  instructions while retaining both addresses and the length.
-/

public section

namespace Cslib.WordRAM.ArrayCopy

private def addToExact :
    (Basis.standard.restrict (· = StandardOp.bin .add)).Hom .exact where
  toHom := ⟨Subtype.val, fun _ => rfl⟩
  preserves _ f _ := by
    obtain ⟨_, rfl⟩ := f
    rfl
  readsWidth_of_map _ h := h

/-- The exact-basis copy routine shares the standard routine's calling convention. -/
@[expose] def exactProgram : Code .exact 7 :=
  ram_exact[ idx ← #0; one ← #1; while idx < len do [
    addr ← src + idx; value ← *addr; addr ← dst + idx; *addr ← value; idx ← idx + one ] ]

/-- Exact-basis copying retains its source, destination and length registers. -/
theorem exec_exact_with_registers {w : ℕ} (x : Data 7) (h1 : Fits w 1)
    (hs : Fits w (x.regs src + x.regs len)) (hd : Fits w (x.regs dst + x.regs len))
    (hdisj : x.regs src + x.regs len ≤ x.regs dst ∨
      x.regs dst + x.regs len ≤ x.regs src ∨ x.regs src = x.regs dst) :
    ∃ y, ExecWithin w exactProgram x y (7 * x.regs len + 4) ∧
      y.mem = copyPrefix x.mem (x.regs src) (x.regs dst) (x.regs len) ∧
      y.regs src = x.regs src ∧ y.regs dst = x.regs dst ∧ y.regs len = x.regs len := by
  obtain ⟨y, run, post⟩ := exec_of_separated_or_eq x h1 hs hd hdisj
  have allowed : program.UsesOnly (· = StandardOp.bin .add) := by decide
  exact ⟨y, ((ExecWithin.restrict_iff allowed).mpr run).mapOp addToExact, post⟩

end Cslib.WordRAM.ArrayCopy
