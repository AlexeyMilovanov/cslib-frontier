/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.CopySum
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Sum an array without modifying memory

## Main definitions

* `code` scans the half-open interval from `ptr` (register 0) to `stop` (register 1).
  Set `one` (register 2) to one. Register 3 is scratch space.
* `result` (register 4) accumulates the sum, starting at zero.

## Main results

* `exec` proves that the scan returns the sum of the original words in `result` and
  preserves memory within `5 * len + 2` steps. The end pointer and total sum must fit.
-/

public section

namespace Cslib.WordRAM.ArraySum

open Cslib.WordRAM ArrayCopySum Finset

/-- Address of the next word to read. -/
abbrev ptr : Fin 5 := 0

/-- Exclusive end of the input array. -/
abbrev stop : Fin 5 := 1

/-- Constant increment for the pointer. -/
abbrev one : Fin 5 := 2

/-- Accumulator for the sum of the input words. -/
abbrev result : Fin 5 := 4

/-- Read successive words from `ptr` up to but excluding `stop`, adding each to `result`. -/
@[expose] def code : Code .exact 5 :=
  let word : Fin 5 := 3
  .loop (.lt ptr stop) (ram_exact[word ← *ptr; result ← result + word; ptr ← ptr + one])

/-- With pointers at `base` and `base + len`, unit increment and zero accumulator,
the scan returns the sum in `result` and preserves memory within `5 * len + 2` steps. -/
theorem exec {w base len : ℕ} (x : Data 5)
    (atBase : x.regs ptr = base) (atEnd : x.regs stop = base + len)
    (atOne : x.regs one = 1) (empty : x.regs result = 0)
    (room : Fits w (base + len))
    (total : Fits w (∑ a : Fin len, x.mem (base + a.val))) :
    ∃ y, ExecWithin w code x y (5 * len + 2) ∧ y.mem = x.mem ∧
      y.regs result = ∑ a : Fin len, x.mem (base + a.val) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => x.mem (base + i))] at total ⊢
  change Fits w (wordSum x.mem base len) at total
  let I (k : ℕ) (y : Data 5) := base ≤ k ∧ y.mem = x.mem ∧
    y.regs result = wordSum x.mem base (k - base)
  unfold code
  wram_loop_count I limit (base + len) cost 3 [atBase, atEnd]
  · simp [wordSum, empty]
  · intro k hk v m hptr ⟨hb, hm, hr⟩
    have hs : wordSum x.mem base (k - base) + x.mem k = wordSum x.mem base (k + 1 - base) := by
      rw [show k + 1 - base = k - base + 1 by omega, wordSum, wordSum, sum_range_succ,
        Nat.add_sub_of_le hb]
    have hle : wordSum x.mem base (k + 1 - base) ≤ wordSum x.mem base len :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => Nat.zero_le _
    wram_exec [hptr, hm, hr, atOne, hs]
    wram_simp [hptr, hm, hs]
    exact Nat.le_succ_of_le hb
  · rintro v m - ⟨_, hm, hr⟩
    exact ⟨by omega, hm, hr⟩

end Cslib.WordRAM.ArraySum
