/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Copy
import CslibFrontier.Computability.WordRAM.Call

/-!
# Copying the public program and replacing its index field

The public description stores a fixed instruction-and-advice prefix followed by its variable
index field. Two calls to the native array-copy loop construct the active words of the new
description in a reserved destination. Each bank receives its two addresses and length in
registers. Unused destination words retain their initial zero padding.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 19,
  proof of Theorem 12.2][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.DescriptionCopy

open ArrayCopy

/-- Register bank for copying the stored instructions and advice. -/
@[expose] def prefixBank (i : Fin 7) : Fin 14 := Fin.castAdd 7 i

/-- Register bank for copying the replacement index field. -/
@[expose] def fieldBank (i : Fin 7) : Fin 14 := Fin.natAdd 7 i

/-- A single fixed program for every index, prefix and field length. -/
@[expose] def program : Code .standard 14 :=
  .seq (ArrayCopy.program.rename prefixBank) (ArrayCopy.program.rename fieldBank)

/-- Three input registers of a native copy routine. -/
structure Args (x : Data 14) (bank : Fin 7 → Fin 14) (source dest size : ℕ) : Prop where
  /-- First word to read. -/
  source_eq : x.regs (bank src) = source
  /-- First word to write. -/
  dest_eq : x.regs (bank dst) = dest
  /-- Number of words to copy. -/
  size_eq : x.regs (bank len) = size

private theorem copy_bank {w source dest size : ℕ} (x : Data 14) (bank : Fin 7 → Fin 14)
    (hi : bank.Injective) (ha : Args x bank source dest size)
    (h1 : Fits w 1) (hs : Fits w (source + size)) (hd : Fits w (dest + size))
    (hsep : source + size ≤ dest) :
    ∃ y, ExecWithin w (ArrayCopy.program.rename bank) x y (7 * size + 4) ∧
      y.mem = copyPrefix x.mem source dest size ∧
      ∀ i, (∀ j, bank j ≠ i) → y.regs i = x.regs i := by
  have hrs : (x.comap bank).regs src = source := ha.source_eq
  have hrd : (x.comap bank).regs dst = dest := ha.dest_eq
  have hrl : (x.comap bank).regs len = size := ha.size_eq
  apply ExecWithin.rename_post (Q := fun y => y.mem = copyPrefix x.mem source dest size) hi
  obtain ⟨z, hz, hm, _⟩ := ArrayCopy.exec (x.comap bank) h1
    (by simpa only [hrs, hrl] using hs) (by simpa only [hrd, hrl] using hd)
    (by simpa only [hrs, hrd, hrl] using hsep)
  exact ⟨z, by simpa only [hrl] using hz, by simpa only [hrs, hrd, hrl, Data.comap_mem] using hm⟩

/-- At most seven instructions per active word and eight setup/termination instructions
suffice. The new description contains its original fixed prefix, the supplied index, and
preserves every memory cell outside the active destination. -/
theorem exec {w source field dest prefixSize fieldSize : ℕ} (x : Data 14)
    (ha : Args x prefixBank source dest prefixSize)
    (hb : Args x fieldBank field (dest + prefixSize) fieldSize)
    (h1 : Fits w 1)
    (hdst : Fits w (dest + prefixSize + fieldSize))
    (hleft : source + prefixSize ≤ dest) (hright : field + fieldSize ≤ dest) :
    ∃ y, ExecWithin w program x y (7 * (prefixSize + fieldSize) + 8) ∧
      (∀ j < prefixSize, y.mem (dest + j) = x.mem (source + j)) ∧
      (∀ j < fieldSize, y.mem (dest + prefixSize + j) = x.mem (field + j)) ∧
      ∀ a, a < dest ∨ dest + prefixSize + fieldSize ≤ a → y.mem a = x.mem a := by
  have hsrc : Fits w (source + prefixSize) := Nat.lt_of_le_of_lt (by omega) hdst
  have hfield : Fits w (field + fieldSize) := Nat.lt_of_le_of_lt (by omega) hdst
  obtain ⟨y, hy, hm, hf⟩ := copy_bank x prefixBank (Fin.castAdd_injective 7 7) ha h1 hsrc
    (show Fits w (dest + prefixSize) from Nat.lt_of_le_of_lt (by omega) hdst) hleft
  have hframe (i : Fin 7) : y.regs (fieldBank i) = x.regs (fieldBank i) := by
    apply hf
    intro j h
    have he := congrArg Fin.val h
    simp only [prefixBank, fieldBank, Fin.val_castAdd, Fin.val_natAdd] at he
    omega
  have hb' : Args y fieldBank field (dest + prefixSize) fieldSize :=
    ⟨(hframe _).trans hb.source_eq, (hframe _).trans hb.dest_eq, (hframe _).trans hb.size_eq⟩
  obtain ⟨z, hz, hm', _⟩ := copy_bank y fieldBank (Fin.natAdd_injective 7 7)
    hb' h1 hfield hdst (by omega)
  refine ⟨z, (hy.seq hz).mono (by omega), ?_, ?_, ?_⟩
  · intro j hj
    rw [hm', copyPrefix_outside (by omega), hm, copyPrefix_read hj]
  · intro j hj
    rw [hm', copyPrefix_read hj, hm, copyPrefix_outside (by omega)]
  · intro a ha'
    rw [hm', copyPrefix_outside (by omega), hm, copyPrefix_outside (by omega)]

end Cslib.WordRAM.DescriptionCopy
