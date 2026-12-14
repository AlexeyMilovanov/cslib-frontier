/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.CopySum
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import Mathlib.Tactic.FinCases

/-!
# Fixed native checks of word arrays

One scan checks an inclusive bound on each word in a memory interval. The other checks
the sum against a supplied budget by decrementing the remaining budget and recording
rejection if a subtraction would underflow. Neither scan writes to memory.

## Main definitions

* `Cslib.WordRAM.BoundedWordScan.boundCode`: check a bound separately for each word.
* `Cslib.WordRAM.BoundedWordScan.sumCode`: check one total budget for the interval.
* `Cslib.WordRAM.BoundedWordScan.initial`: supply the array base, length, and limit.

## Main results

* `Cslib.WordRAM.BoundedWordScan.bound_exec`: the per-word scan preserves the input registers
  and takes at most `7 * count + 5` ticks.
* `Cslib.WordRAM.BoundedWordScan.sum_exec_remaining`: the budget scan takes at most
  `8 * count + 5` ticks and returns the exact remaining budget as truncated subtraction.
-/

@[expose] public section

namespace Cslib.WordRAM.BoundedWordScan

open ArrayCopySum (wordSum)

namespace Reg

/-- Base of the source interval. -/
abbrev src : Fin 8 := 0
/-- Number of words to test. -/
abbrev len : Fin 8 := 1
/-- Current offset. -/
abbrev idx : Fin 8 := 2
/-- Address temporary. -/
abbrev addr : Fin 8 := 3
/-- Loaded source word. -/
abbrev value : Fin 8 := 4
/-- Constant one. -/
abbrev one : Fin 8 := 5
/-- Inclusive limit or remaining budget. -/
abbrev cap : Fin 8 := 6
/-- Boolean verdict. -/
abbrev verdict : Fin 8 := 7

end Reg

open Reg

/-- Check each word individually against an inclusive constant bound. -/
def boundCode : Code .exact 8 := ram_exact[
  idx ← #0; one ← #1; verdict ← #1;
  while idx < len do [
    addr ← src + idx; value ← *addr;
    if cap < value then [ verdict ← #0 ] else [ ⟪.skip⟫ ];
    idx ← idx + one ] ]

/-- Check the total against a supplied budget with guarded subtraction. -/
def sumCode : Code .exact 8 := ram_exact[
  idx ← #0; one ← #1; verdict ← #1;
  while idx < len do [
    addr ← src + idx; value ← *addr;
    if cap < value then [ verdict ← #0; cap ← #0 ] else [ cap ← cap - value ];
    idx ← idx + one ] ]

/-- Initialize the base, length and bound or initial budget. -/
def initial (base count limit : ℕ) (mem : ℕ → ℕ) : Data 8 :=
  ⟨![base, count, 0, 0, 0, 0, limit, 0], mem⟩

/-- The initial state is bounded if the base, length, limit, and each memory word fit. -/
theorem initial_bounded {w base count limit : ℕ} (mem : ℕ → ℕ)
    (hbase : Fits w base) (hcount : Fits w count) (hlimit : Fits w limit)
    (hmem : ∀ j, Fits w (mem j)) : (initial base count limit mem).Bounded w := by
  have hZero := fits_zero w
  refine ⟨fun j => ?_, hmem⟩
  fin_cases j <;> first | exact hbase | exact hcount | exact hlimit | exact hZero

/-- Starting with arbitrary scratch registers, the scan preserves the inputs and accepts
exactly when each addressed word meets the individual bound, with the limit register and every
scanned word fitting in `w` bits. -/
theorem bound_exec {w base count limit : ℕ} (x₀ : Data 8)
    (hs₀ : x₀.regs src = base) (hl₀ : x₀.regs len = count) (hc₀ : x₀.regs cap = limit)
    (hspan : Fits w (base + count)) (hlimit : Fits w limit)
    (hmem : ∀ j < count, Fits w (x₀.mem (base + j))) (h1 : Fits w 1) :
    ∃ y, ExecWithin w boundCode x₀ y (7 * count + 5) ∧ y.mem = x₀.mem ∧
      y.regs src = base ∧ y.regs len = count ∧ y.regs cap = limit ∧
      y.regs verdict = (decide (∀ j < count, x₀.mem (base + j) ≤ limit)).toNat ∧
      Fits w (y.regs cap) ∧ (∀ j < count, Fits w (y.mem (base + j))) := by
  let mem := x₀.mem
  wram_exec * [boundCode]
  let P (j : ℕ) (y : Data 8) : Prop :=
    y.mem = mem ∧ y.regs verdict = (decide (∀ i < j, mem (base + i) ≤ limit)).toNat
  wram_loop_count P limit count cost 5 [hl₀]
  · exact ⟨rfl, by simp⟩
  · intro k hk v m hidx ⟨hm, hv⟩
    have hall : (∀ i < k + 1, mem (base + i) ≤ limit) ↔
        (∀ i < k, mem (base + i) ≤ limit) ∧ mem (base + k) ≤ limit := Nat.forall_lt_succ_right
    have hread : m (base + k) = mem (base + k) := congrFun hm _
    by_cases hbad : limit < mem (base + k) <;>
      wram_exec * [hs₀, hc₀, hidx, hread, hbad]
    · wram_simp [P, hm, hall, Nat.not_le_of_gt hbad]
      simp
    · wram_simp [P, hm, hv, hall, Nat.le_of_not_gt hbad]
  · intro v m _ ⟨hm, hv⟩
    wram_simp [hs₀, hl₀, hc₀]
    exact ⟨by omega, hm, hv, hlimit, fun j hj => hm ▸ hmem j hj⟩

/-- Starting with arbitrary scratch registers, the scan preserves its input interval and
returns the remaining budget as well as the acceptance bit, with every scanned word fitting in
`w` bits. The scan resets `verdict` to `1` on entry, so callers scanning several intervals must
conjoin the verdicts across calls. -/
theorem sum_exec_remaining {w base count limit : ℕ} (x₀ : Data 8)
    (hs₀ : x₀.regs src = base) (hl₀ : x₀.regs len = count) (hc₀ : x₀.regs cap = limit)
    (hspan : Fits w (base + count)) (hLimit : Fits w limit)
    (hmem : ∀ j < count, Fits w (x₀.mem (base + j))) (h1 : Fits w 1) :
    ∃ y, ExecWithin w sumCode x₀ y (8 * count + 5) ∧ y.mem = x₀.mem ∧
      y.regs src = base ∧ y.regs len = count ∧
      y.regs cap = limit - wordSum x₀.mem base count ∧
      y.regs verdict = (decide (wordSum x₀.mem base count ≤ limit)).toNat ∧
      (∀ j < count, Fits w (y.mem (base + j))) := by
  let mem := x₀.mem
  wram_exec * [sumCode]
  let P (j : ℕ) (y : Data 8) : Prop :=
    y.mem = mem ∧ y.regs cap = limit - wordSum mem base j ∧
    y.regs verdict = (decide (wordSum mem base j ≤ limit)).toNat
  wram_loop_count P limit count cost 6 [hl₀]
  · exact ⟨rfl, by wram_simp [hc₀, wordSum, Finset.sum_range_zero, Nat.sub_zero],
      by simp [wordSum]⟩
  · intro k hk v m hidx ⟨hm, hc, hv⟩
    let x := mem (base + k)
    have hread : m (base + k) = x := congrFun hm _
    have hsum : wordSum mem base (k + 1) = wordSum mem base k + x := by
      rw [wordSum, Finset.sum_range_succ, ← wordSum]
    by_cases hbad : limit - wordSum mem base k < x
    · have hNo : ¬ wordSum mem base (k + 1) ≤ limit := by omega
      have hZero : limit - wordSum mem base (k + 1) = 0 := by omega
      wram_exec * [hs₀, hc, hidx, hread, hbad]
      wram_simp [P, hm, hZero, hNo]
      simp
    · have hLe : x ≤ limit - wordSum mem base k := Nat.le_of_not_gt hbad
      have hAdd : wordSum mem base (k + 1) ≤ limit ↔ wordSum mem base k ≤ limit := by omega
      have hSub : limit - wordSum mem base k - x = limit - wordSum mem base (k + 1) := by
        rw [hsum, Nat.sub_sub]
      wram_exec * [hs₀, hc, hidx, hread, hbad, hLe]
      wram_simp [P, hm, hv, hSub, hAdd]
  · intro v m _ ⟨hm, hc, hv⟩
    wram_simp [hs₀, hl₀]
    exact ⟨by omega, hm, hc, hv, fun j hj => hm ▸ hmem j hj⟩

end Cslib.WordRAM.BoundedWordScan

end
