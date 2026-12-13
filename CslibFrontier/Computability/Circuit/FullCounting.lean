/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels, Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Counting
public import Mathlib.Data.Nat.Log
import CslibFrontier.Tactic.NatLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counting binary circuits over the full Boolean basis

Round the full-basis counting bound up to a power of two for use in union bounds.

## Main results

* `Cslib.Circuits.ncard_computableFunctions_full_two_le` bounds the number of functions
  computed with at most a given number of gates, including constant gates.
-/

public section

namespace Cslib.Circuits

/-- The functions of `n` variables with a circuit of at most `s` gates over all gates of fan-in two
have descriptions of `(s + 1) (2 ⌈log₂ (n + s + 1)⌉ + 5)` bits. -/
theorem ncard_computableFunctions_full_two_le (n s : ℕ) :
    (Cslib.Circuits.computableFunctions
        (fullInterpretation (k := 2) (Carrier := Bool)) n s).ncard ≤
      2 ^ ((s + 1) * (2 * Nat.clog 2 (n + s + 1) + 5)) := by
  set L := Nat.clog 2 (n + s + 1)
  have hB : fullBasisLineBound (Nat.card Bool) 2 n s ≤ 2 ^ (2 * L + 5) := by
    have h1 : 16 * (n + s) ^ 2 + 2 ≤ 32 * (n + s + 1) ^ 2 := by
      nlinarith [Nat.pow_le_pow_left (by omega : n + s ≤ n + s + 1) 2]
    have h2 : s ≤ (n + s + 1) ^ 2 :=
      (by omega : s ≤ n + s + 1).trans (Nat.le_self_pow two_ne_zero _)
    simp only [fullBasisLineBound, Nat.card_eq_fintype_card, Fintype.card_bool]
    norm_num only
    exact max_le (by nat_log) (by nat_log)
  have hrest : (s + 1) * (n + s) ≤ 2 ^ (2 * L + 5) := by
    have : (s + 1) * (n + s) ≤ (n + s + 1) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    nat_log
  have hcard : (Cslib.Circuits.computableFunctions
      (fullInterpretation (k := 2) (Carrier := Bool)) n s).ncard ≤
      (s + 1) * (n + s) * fullBasisLineBound (Nat.card Bool) 2 n s ^ s :=
    (Nat.le_mul_of_pos_right _ s.factorial_pos).trans
      ((card_computableFunctions_full_mul_factorial_le 2 n s).trans_eq (by ring))
  have : 2 * L + 5 + (2 * L + 5) * s = (s + 1) * (2 * L + 5) := by ring
  nat_log

end Cslib.Circuits
