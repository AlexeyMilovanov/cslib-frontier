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
# Reading the two live payload wires of a reverse switch

The low half of the output range reads the low record first. The high half
subtracts the record width and exchanges the order of the two reads.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.ReverseMux

/-- The two payload operands for one output of a paired switch. -/
@[expose] def payloadWires (r low high i : ℕ) (mem : ℕ → ℕ) : ℕ × ℕ :=
  if i < r then (mem (low + i), mem (high + i))
  else (mem (high + (i - r)), mem (low + (i - r)))

private abbrev index : Fin 10 := 0
private abbrev width : Fin 10 := 1
private abbrev lowBase : Fin 10 := 2
private abbrev highBase : Fin 10 := 3
private abbrev ownBase : Fin 10 := 4
private abbrev swapBase : Fin 10 := 5
private abbrev bit : Fin 10 := 6
private abbrev address : Fin 10 := 7
/-- The writer receives its own live wire here. -/
abbrev ownWire : Fin 10 := 8
/-- The writer receives its opposite live wire here. -/
abbrev crossedWire : Fin 10 := 9

private def lowPayload : Code .exact 10 :=
  .seq (.op (.copy bit index)) <|
  .seq (.op (.copy ownBase lowBase)) (.op (.copy swapBase highBase))

private def highPayload : Code .exact 10 :=
  .seq (.op (.exactBin .sub bit index width)) <|
  .seq (.op (.copy ownBase highBase)) (.op (.copy swapBase lowBase))

private def fetchPayload : Code .exact 10 :=
  .seq (.op (.exactBin .add address ownBase bit)) <|
  .seq (.op (.load ownWire address)) <|
  .seq (.op (.exactBin .add address swapBase bit)) (.op (.load crossedWire address))

/-- Select the two live record addresses and read the two original payload wires. -/
def payloadCode : Code .exact 10 :=
  .seq (.branch (.lt index width) lowPayload highPayload) fetchPayload

/-- The local output ordinal and both live record bases initialize the read. -/
@[expose] def payloadInitial (r low high i : ℕ) (mem : ℕ → ℕ) : Data 10 :=
  ⟨![i, r, low, high, 0, 0, 0, 0, 0, 0], mem⟩

/-- Both reads are from the selected bit of the actual live records and preserve all memory. -/
theorem payloadCode_exec (W r low high i : ℕ) (mem : ℕ → ℕ)
    (hi : i < r + r) (hl : Fits W (low + r)) (hh : Fits W (high + r)) :
    ∃ y, ExecWithin W payloadCode (payloadInitial r low high i mem) y 9 ∧
      y.regs ownWire = (payloadWires r low high i mem).1 ∧
      y.regs crossedWire = (payloadWires r low high i mem).2 ∧ y.mem = mem := by
  let x := payloadInitial r low high i mem
  have hI : x.regs index = i := rfl
  have hR : x.regs width = r := rfl
  have hL : x.regs lowBase = low := rfl
  have hH : x.regs highBase = high := rfl
  change ∃ y, ExecWithin W payloadCode x y 9 ∧ _
  by_cases h : i < r
  · simp only [payloadWires, h, ite_true]
    wram_exec (disch := first | exact hl.of_le (by omega) | exact hh.of_le (by omega) | fits)
      [payloadCode, lowPayload, fetchPayload, hI, hR, hL, hH, h]
    exact ⟨rfl, rfl, rfl⟩
  · simp only [payloadWires, ite_eq_right h]
    wram_exec (disch := first | exact hl.of_le (by omega) |
      exact hh.of_le (by omega) | omega | fits)
      [payloadCode, highPayload, fetchPayload, hI, hR, hL, hH, h]
    exact ⟨rfl, rfl, rfl⟩

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.ReverseMux
