/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.CopyExact
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.UpdateSimp

/-!
# Write a prepared source record and its selected word

The native writer reads the selected width from column five of the six-word
slot row. The two tape pointers use the same prefix offset. The input bit
word sits beyond the copied field and the new descriptor. The slot row is
preserved at addresses outside both writes.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.NativePreparedRecord

open WordRAM WordRAM.ArrayCopy

private abbrev bank : Fin 7 → Fin 14 := Fin.castAdd 7
private abbrev pointer : Fin 14 := bank addr
private abbrev word : Fin 14 := bank value
private abbrev unit : Fin 14 := bank one
private abbrev widthReg : Fin 14 := bank len
private abbrev target : Fin 14 := bank dst
private abbrev slot : Fin 14 := 7
private abbrev slots : Fin 14 := 8
private abbrev record : Fin 14 := 9
private abbrev records : Fin 14 := 10
private abbrev offset : Fin 14 := 11
private abbrev extent : Fin 14 := 12
private abbrev row : Fin 14 := 13

private def prepare : Code .exact 14 :=
  ram_exact[unit ← #1; word ← #6; pointer ← slot * word;
    pointer ← slots + pointer; word ← #5; pointer ← pointer + word;
    widthReg ← *pointer; word ← #3; row ← record * word;
    target ← records * word; target ← target + offset; *row ← target;
    row ← row + unit; word ← target + extent; *row ← word;
    row ← row + unit; *row ← widthReg]

/-- Assemble one gather descriptor and copy its input bits into the source tape. -/
def code : Code .exact 14 := .seq prepare (ArrayCopy.exactProgram.rename bank)

/-- Install the scratch ordinal, source-record ordinal and physical tape placement. -/
@[expose] def initial (slotId slotBase recordId count start size input : ℕ)
    (mem : ℕ → ℕ) : Data 14 :=
  ⟨![input, 0, 0, 0, 0, 0, 0, slotId, slotBase, recordId, count, start, size, 0], mem⟩

/-- Exact record words, bit copy, memory frame and native clock with a dirty exterior. -/
theorem exec {w slotId slotBase count start size input width : ℕ} (i : Fin count)
    (mem : ℕ → ℕ) (widthAt : mem (slotBase + slotId * 6 + 5) = width)
    (scratchFit : Fits w (slotBase + slotId * 6 + 5))
    (outputFit : Fits w (3 * count + start + size)) (inputFit : Fits w (input + width))
    (before : 3 * count + start + width ≤ input) :
    let rowStart := 3 * i.val
    let source := 3 * count + start
    ∃ y, ExecWithin w code (initial slotId slotBase i.val count start size input mem) y
      (7 * width + 21) ∧
      y.mem rowStart = source ∧ y.mem (rowStart + 1) = source + size ∧
      y.mem (rowStart + 2) = width ∧
      (∀ j : Fin width, y.mem (source + j.val) = mem (input + j.val)) ∧
      ∀ a, (a < rowStart ∨ rowStart + 3 ≤ a) → (a < source ∨ source + width ≤ a) →
        y.mem a = mem a := by
  intro rowStart source
  have six : Fits w 6 := (show Fits 3 6 by decide).mono
    (scratchFit.lt_of_pow_le (k := 2) (by omega))
  have early : rowStart + 3 ≤ source := by
    unfold rowStart source
    omega
  wram_exec [code, prepare, initial, slot, slots, record, records, offset, extent,
    Matrix.cons_val, widthAt, Nat.mul_comm count 3, Nat.mul_comm i.val 3]
  wram_call (ArrayCopy.exec_exact_with_registers (w := w)) renamed
    with y ⟨⟨image, -, -, -⟩, -⟩
  case hs => exact inputFit
  case hdisj => exact Or.inr (Or.inl before)
  wram_simp [initial] at image ⊢
  change y.mem = copyPrefix
    (Function.update (Function.update (Function.update mem rowStart source)
      (rowStart + 1) (source + size)) (rowStart + 2) width) input source width at image
  rw [image]
  simp (disch := omega) only [copyPrefix_outside]
  refine ⟨le_rfl, by update_simp, by update_simp, by update_simp, ?_, ?_⟩
  · intro j
    rw [copyPrefix_read j.isLt]
    update_simp
  · intro q rowOutside fieldOutside
    rw [copyPrefix_outside (by omega : ¬(source ≤ q ∧ q < source + width))]
    update_simp

end Cslib.Circuits.Frontier.ShrinkPacking.NativePreparedRecord
