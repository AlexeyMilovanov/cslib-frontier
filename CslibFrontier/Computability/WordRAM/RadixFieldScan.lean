/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
public import CslibFrontier.Foundations.Data.Nat.Bitwise.Packing
public import Mathlib.Algebra.BigOperators.Fin
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.Ring

/-!
# Native little-endian packing in a uniform radix

The fixed loop scans the already-read digit words backwards and packs them
with an initial high-order prefix. Unsigned arithmetic fits throughout
when the complete radix interval fits. The routine writes no memory.

## Main definitions

* `initial` supplies the high-order prefix to `code`. The result is in register `value`.

## Main results

* `exec` verifies the seven-register kernel `code` from `initial`. The output register
  `value` holds the supplied prefix shifted by the digit count plus `BitString.packRadix`.
-/

public section

namespace Cslib.WordRAM.RadixFieldScan

private abbrev stop : Fin 7 := 0
private abbrev remaining : Fin 7 := 1
private abbrev zero : Fin 7 := 2
private abbrev one : Fin 7 := 3
private abbrev radix : Fin 7 := 4

/-- Packed output including the high-order prefix. -/
abbrev value : Fin 7 := 5

private abbrev digit : Fin 7 := 6

private def body : Code .exact 7 := ram_exact[
  stop ← stop - one; digit ← *stop; value ← value * radix; value ← value + digit;
  remaining ← remaining - one]

/-- A separate cursor and count allow a word address of zero. -/
def code : Code .exact 7 := .loop (.lt zero remaining) body

/-- Start at the exclusive end with the supplied high-order prefix. -/
@[expose] def initial (base n r high : ℕ) (mem : ℕ → ℕ) : Data 7 :=
  ⟨![base + n, n, 0, 1, r, high, 0], mem⟩

private def next (x : Data 7) : Data 7 :=
  let ptr := x.regs stop - 1
  let high := x.regs value * x.regs radix
  (((x.set stop ptr).set digit (x.mem ptr)).set value high).set value (high + x.mem ptr)
    |>.set remaining (x.regs remaining - 1)

private theorem body_exec {w : ℕ} (x : Data 7) (hone : x.regs one = 1)
    (hptr : 0 < x.regs stop) (hspace : Fits w (x.regs stop - 1))
    (hrem : 0 < x.regs remaining) (hlen : Fits w (x.regs remaining - 1))
    (hvalue : Fits w (x.regs value * x.regs radix + x.mem (x.regs stop - 1))) :
    ExecWithin w body x (next x) 5 := by
  have hhigh := hvalue.of_le (Nat.le_add_right ..)
  refine WP.execWithin ?_
  wram_exec [body, next, hone, hptr, hspace, hrem, hlen, hvalue, hhigh]
  rfl

private theorem scan {w : ℕ} (base n r : ℕ) (x : Data 7)
    (hPtr : x.regs stop = base + n) (hLen : x.regs remaining = n)
    (hZero : x.regs zero = 0) (hOne : x.regs one = 1) (hRadix : x.regs radix = r)
    (hPositive : 0 < r) (hSpace : Fits w (base + n))
    (hBudget : r ^ n * (x.regs value + 1) ≤ 2 ^ w)
    (hDigits : ∀ i < n, x.mem (base + i) < r) :
    ∃ y, ExecWithin w code x y (7 * n + 2) ∧ y.mem = x.mem ∧
      y.regs value = r ^ n * x.regs value +
        BitString.packRadix r n (fun i => x.mem (base + i)) := by
  induction n generalizing x with
  | zero =>
    refine ⟨x, ExecWithin.loop_exit (by simp [Cond.Holds, hZero, hLen]), rfl, ?_⟩
    simp [BitString.packRadix]
  | succ n ih =>
    have haddr : x.regs stop - 1 = base + n := by omega
    have hOld : Fits w (base + n) := hSpace.of_le (by omega)
    have hd := hDigits n (by omega)
    let y := next x
    have props : y.regs stop = base + n ∧ y.regs remaining = n ∧ y.regs zero = 0 ∧
        y.regs one = 1 ∧ y.regs radix = r ∧ y.mem = x.mem ∧
        y.regs value = x.regs value * r + x.mem (base + n) := by
      wram_simp [y, next, haddr, hLen, hZero, hOne, hRadix]
    obtain ⟨hp, hn, hz, ho, hr, hm, hv⟩ := props
    have hNextBudget : r ^ n * (y.regs value + 1) ≤ 2 ^ w := by
      have hValue : y.regs value + 1 ≤ r * (x.regs value + 1) := by
        rw [hv, Nat.mul_add, Nat.mul_one, Nat.mul_comm (x.regs value) r]
        omega
      exact (Nat.mul_le_mul_left _ hValue).trans (by simpa only [pow_succ, Nat.mul_assoc]
        using hBudget)
    have hFit : Fits w (y.regs value) := Nat.lt_of_succ_le
      ((Nat.le_mul_of_pos_left _ (Nat.pow_pos hPositive)).trans hNextBudget)
    have hBody : ExecWithin w body x y 5 := body_exec x hOne (by omega) (haddr.symm ▸ hOld)
      (by omega) (hOld.of_le (by omega)) (by simpa only [hRadix, haddr] using hv ▸ hFit)
    obtain ⟨z, hTail, hzMem, hzValue⟩ := ih y hp hn hz ho hr hOld hNextBudget
      (fun i hi => by rw [hm]; exact hDigits i (by omega))
    have hGo : (Cond.lt zero remaining).Holds x := by simp [Cond.Holds, hZero, hLen]
    refine ⟨z, (ExecWithin.loop_iter hGo hBody hTail).mono (by omega), hzMem.trans hm, ?_⟩
    rw [hzValue, hv, hm]
    simp only [BitString.packRadix, Finset.sum_range_succ, pow_succ]
    ring

/-- Pack the actual digit words without writing memory, in at most `7*n+2` ticks. -/
theorem exec {w : ℕ} (base n r high : ℕ) (mem : ℕ → ℕ)
    (hPositive : 0 < r) (hSpace : Fits w (base + n)) (hBudget : r ^ n * (high + 1) ≤ 2 ^ w)
    (hDigits : ∀ i < n, mem (base + i) < r) :
    ∃ y, ExecWithin w code (initial base n r high mem) y (7 * n + 2) ∧
      y.mem = mem ∧ y.regs value = r ^ n * high +
        BitString.packRadix r n (fun i => mem (base + i)) :=
  scan base n r (initial base n r high mem) rfl rfl rfl rfl rfl hPositive hSpace hBudget hDigits

end Cslib.WordRAM.RadixFieldScan

end
