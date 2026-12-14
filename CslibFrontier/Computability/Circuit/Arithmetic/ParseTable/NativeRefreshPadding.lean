/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Computability.WordRAM.ClearExact
import CslibFrontier.Computability.WordRAM.CopyExact
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Tactic.FinIndex

/-!
# Native zero extension of the actual refresh demand word

Copy the gathered source field and clear the new suffix. The source and
destination prefixes may be disjoint in either order or coincide. Once the
copy has finished the new suffix may overwrite the original source.

## Main definitions

* `code` runs the exact copy and clear programs in separate register banks.
* `initial` supplies the two addresses and field lengths.

## Main results

* `exec_separated` writes the zero-extended bits and preserves every cell outside the field.
-/

public section

namespace Cslib.RotationMap.NativeRefreshPadding

open Cslib.WordRAM

private abbrev copyBank : Fin 7 → Fin 11 := Fin.castAdd 4
private abbrev clearBank : Fin 4 → Fin 11 := Fin.natAdd 7

/-- The same exact code handles every actual old and padded width. -/
def code : Code .exact 11 := .seq (ArrayCopy.exactProgram.rename copyBank)
  (ClearExact.code.rename clearBank)

/-- The copied prefix and added suffix occupy disjoint parts of one physical field. Registers
`0`–`2` hold the source, destination and old length for the copy; registers `7`–`10` hold
`dst + old`, `dst + old + (padded - old)`, `0` and `1` for the clear loop. -/
@[expose] def initial (src dst old padded : ℕ) (mem : ℕ → ℕ) : Data 11 :=
  ⟨fun i => Fin.addCases ![src, dst, old, 0, 0, 0, 0]
    (ClearExact.input (dst + old) (padded - old) mem).regs i, mem⟩

/-- Copy a field and zero its suffix, allowing in-place padding. -/
theorem exec_separated {w old padded : ℕ} (src dst : ℕ) (word : BitString old) (fits : old ≤ padded)
    (mem : ℕ → ℕ) (hSep : src + old ≤ dst ∨ dst + old ≤ src ∨ src = dst)
    (sourceFit : Fits w (src + old)) (hEnd : Fits w (dst + padded)) (hOne : Fits w 1)
    (hRead : ∀ j : Fin old, mem (src + j.val) = (word j).toNat) :
    ∃ y, ExecWithin w code (initial src dst old padded mem) y
        (7 * old + 4 * (padded - old) + 6) ∧
      (∀ j : Fin padded, y.mem (dst + j.val) = (BitString.zeroExtend word j).toNat) ∧
      ∀ a, a < dst ∨ dst + padded ≤ a → y.mem a = mem a := by
  let x := initial src dst old padded mem
  have hc := Fin.castAdd_injective 7 4
  have hz := Fin.natAdd_injective 4 7
  let copy : Data 7 := ⟨![src, dst, old, 0, 0, 0, 0], mem⟩
  have copyView : x.comap copyBank = copy := by
    apply Data.ext
    · funext i
      simp only [x, initial, copy, Data.comap_regs, Fin.addCases_left]
    · rfl
  have destFit : Fits w (dst + old) := hEnd.of_le (by omega)
  obtain ⟨a, runCopy, hCopy, _⟩ := ArrayCopy.exec_exact_with_registers
    copy hOne sourceFit destFit hSep
  change a.mem = ArrayCopy.copyPrefix mem src dst old at hCopy
  let z := a.extend copyBank x
  have first := ExecWithin.rename hc (copyView.symm ▸ runCopy)
  have clearView : z.comap clearBank =
      ClearExact.input (dst + old) (padded - old) z.mem := by
    apply Data.ext
    · funext i
      rw [Data.comap_regs, Data.extend_regs_of_forall_ne a x _
        (fun j => by fin_index [copyBank, clearBank])]
      simp only [x, initial, clearBank, Fin.addCases_right, ClearExact.input]
    · rfl
  obtain ⟨b, runClear, hClear⟩ := ClearExact.exec (dst + old) (padded - old) z.mem
    (hEnd.of_le (by omega))
  let y := b.extend clearBank z
  have second := ExecWithin.rename hz (clearView.symm ▸ runClear.within)
  refine ⟨y, (first.seq second).mono ?_, ?_, ?_⟩
  · change 7 * old + 4 + (4 * (padded - old) + 2) ≤ _
    omega
  · intro j
    change b.mem (dst + j.val) = _
    rw [hClear, BitString.zeroExtend]
    by_cases hj : j.val < old
    · rw [dite_eq_left hj, clear_of_not_owns (by
        intro owns
        have h : dst + old ≤ dst + j.val := owns.1
        omega)]
      change a.mem (dst + j.val) = _
      rw [hCopy, ArrayCopy.copyPrefix_read hj]
      exact hRead ⟨j.val, hj⟩
    · have own : (Block.mk (dst + old) (padded - old)).Owns (dst + j.val) := by
        change dst + old ≤ dst + j.val ∧ dst + j.val < dst + old + (padded - old)
        have bound := j.isLt
        omega
      rw [dite_eq_right hj, clear_of_owns own]
      rfl
  · intro addr outside
    change b.mem addr = _
    rw [hClear, clear_of_not_owns (by
      rintro ⟨lower, upper⟩
      change dst + old ≤ addr at lower
      change addr < dst + old + (padded - old) at upper
      omega)]
    change a.mem addr = _
    rw [hCopy, ArrayCopy.copyPrefix_outside (by omega)]

end Cslib.RotationMap.NativeRefreshPadding
