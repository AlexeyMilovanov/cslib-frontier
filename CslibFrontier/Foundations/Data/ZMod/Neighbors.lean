/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/ZMod/Basic.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic

/-!
# Distinctness of cyclic neighbors in `ZMod m`

Elementary inequalities showing that in `ZMod m`, an element `x` differs from its cyclic successor
`x + 1` and predecessor `x - 1` whenever `2 ≤ m`, and that `x + 1 ≠ x - 1` whenever `3 ≤ m`.

## Main results

* `ZMod.add_one_ne_self`: `x + 1 ≠ x` in `ZMod m` for `2 ≤ m`.
* `ZMod.sub_one_ne_self`: `x - 1 ≠ x` in `ZMod m` for `2 ≤ m`.
* `ZMod.add_one_ne_sub_one`: `x + 1 ≠ x - 1` in `ZMod m` for `3 ≤ m`.
-/

public section

namespace ZMod

/-- In `ZMod m` with `2 ≤ m`, adding `1` moves every element. -/
theorem add_one_ne_self {m : ℕ} (hm : 2 ≤ m) (x : ZMod m) : x + 1 ≠ x := by
  intro h
  have h1 : (1 : ZMod m) = 0 := by
    have := congrArg (· - x) h
    simpa [add_sub_cancel_left] using this
  have hdiv : m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 m).mp (by simpa using h1)
  have hle : m ≤ 1 := Nat.le_of_dvd Nat.one_pos hdiv
  omega

/-- In `ZMod m` with `2 ≤ m`, subtracting `1` moves every element. -/
theorem sub_one_ne_self {m : ℕ} (hm : 2 ≤ m) (x : ZMod m) : x - 1 ≠ x := by
  intro h
  exact add_one_ne_self hm (x - 1) (by simpa [sub_add_cancel] using h.symm)

/-- In `ZMod m` with `3 ≤ m`, the cyclic successor `x + 1` differs from the predecessor `x - 1`. -/
theorem add_one_ne_sub_one {m : ℕ} (hm : 3 ≤ m) (x : ZMod m) : x + 1 ≠ x - 1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod m) = 0 := by
    have := congrArg (· - (x - 1)) h
    rw [Nat.cast_ofNat]
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, ← one_add_one_eq_two] using this
  have hdiv : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp h2
  have hle : m ≤ 2 := Nat.le_of_dvd (by decide) hdiv
  omega

end ZMod
