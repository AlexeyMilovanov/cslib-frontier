/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate (Lean core, beside `Nat.and_lt_two_pow` in
-- `Init/Data/Nat/Bitwise/Lemmas.lean`)

public import CslibFrontier.Init

/-!
# Low-bit masks and disjoint bit-slice reconstruction

Masking a natural number with `2 ^ n - 1` keeps its low `n` bits, so the result is below `2 ^ n`
(`Nat.and_two_pow_sub_one_lt`). Core's `Nat.and_two_pow_sub_one_eq_mod` identifies the masked
value with `a % 2 ^ n`; this is the bound callers use to show a masked field fits in `n` bits.
`Nat.mask_split_pow` packages the low/high split `(s &&& ((1 <<< k) - 1)) + (s >>> k) * 2 ^ k = s`
together with the low-part bound, `Nat.two_pow_pred_add_sub_one` constructs `2 ^ k - 1` from
`1 <<< (k - 1)` when `1 ≤ k`, and `Nat.or_eq_xor_of_and_eq_zero`,
`Nat.and_two_pow_sub_one_and_shiftLeft`, `Nat.and_two_pow_sub_one_add_shiftRight_shiftLeft`,
`Nat.and_two_pow_sub_one_or_shiftRight_shiftLeft`,
`Nat.and_two_pow_sub_one_xor_shiftRight_shiftLeft`, and `Nat.or_shiftLeft_eq_add_mul` relate
disjoint OR/XOR/additive bit-slice reconstruction, and `Nat.testBit_or_shiftLeft` reads a bit of
such a disjoint OR.
-/

public section

namespace Nat

/-- Masking with `2 ^ n - 1` gives a value below `2 ^ n`. -/
theorem and_two_pow_sub_one_lt (a n : ℕ) : a &&& (2 ^ n - 1) < 2 ^ n :=
  Nat.and_lt_two_pow a (Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos)

/-- Disjoint natural numbers have identical bitwise OR and bitwise XOR. -/
theorem or_eq_xor_of_and_eq_zero {a b : ℕ} (h : a &&& b = 0) : a ||| b = a ^^^ b := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  have hi := congrArg (fun x => x.testBit i) h
  rw [Nat.testBit_and, Nat.zero_testBit] at hi
  rw [Nat.testBit_or, Nat.testBit_xor]
  cases h1 : a.testBit i <;> cases h2 : b.testBit i <;> simp_all

/-- A `c`-bit low mask and a `c`-bit left-shifted value are bitwise disjoint. -/
theorem and_two_pow_sub_one_and_shiftLeft (a b c : ℕ) :
    (a &&& (2 ^ c - 1)) &&& (b <<< c) = 0 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft,
    Nat.zero_testBit]
  by_cases h : c ≤ i <;> simp [← not_le, h]

/-- Reconstructing a natural number from its low `c` bits and shifted high bits via bitwise OR. -/
theorem and_two_pow_sub_one_or_shiftRight_shiftLeft (a c : ℕ) :
    (a &&& (2 ^ c - 1)) ||| ((a >>> c) <<< c) = a := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  by_cases hi : c ≤ i <;> simp [← not_le, hi]

/-- Reconstructing a natural number from its low `c` bits and shifted high bits via bitwise XOR. -/
theorem and_two_pow_sub_one_xor_shiftRight_shiftLeft (a c : ℕ) :
    (a &&& (2 ^ c - 1)) ^^^ ((a >>> c) <<< c) = a :=
  (Nat.or_eq_xor_of_and_eq_zero (Nat.and_two_pow_sub_one_and_shiftLeft a (a >>> c) c)).symm.trans
    (Nat.and_two_pow_sub_one_or_shiftRight_shiftLeft a c)

/-- Bitwise OR of a `< 2 ^ h` low part and an `h`-bit left-shifted high part equals
`lo + 2 ^ h * hi`. -/
theorem or_shiftLeft_eq_add_mul {lo hi h : ℕ} (hlo : lo < 2 ^ h) :
    lo ||| (hi <<< h) = lo + 2 ^ h * hi := by
  set x := lo + 2 ^ h * hi
  have h1 : x &&& (2 ^ h - 1) = lo := by
    dsimp only [x]
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm (2 ^ h) hi, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hlo]
  have h2 : x >>> h = hi := by
    dsimp only [x]
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm (2 ^ h) hi,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos h), Nat.div_eq_of_lt hlo, Nat.zero_add]
  rw [← h1, ← h2]
  exact Nat.and_two_pow_sub_one_or_shiftRight_shiftLeft x h

/-- Bit `i` of the bitwise OR of a `< 2 ^ h` low part and an `h`-bit left-shifted high part: a bit
of the low part below `h`, a bit of the high part from `h` on. -/
theorem testBit_or_shiftLeft {lo hi h : ℕ} (hlo : lo < 2 ^ h) (i : ℕ) :
    (lo ||| hi <<< h).testBit i = if i < h then lo.testBit i else hi.testBit (i - h) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  split_ifs with hih
  · simp [show ¬ i ≥ h by omega]
  · have : lo.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [this, show i ≥ h by omega]

/-- Split a natural number into its low `k` masked bits and high `s >>> k` quotient, together with
the `2 ^ k` upper bound on the masked low part. -/
theorem mask_split_pow (s k : ℕ) :
    (s &&& ((1 <<< k) - 1)) + (s >>> k) * 2 ^ k = s ∧ (s &&& ((1 <<< k) - 1)) < 2 ^ k := by
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
    Nat.mul_comm _ (2 ^ k)]
  exact ⟨Nat.mod_add_div s (2 ^ k), Nat.mod_lt _ (Nat.two_pow_pos k)⟩

/-- Reconstructing a natural number from its low `c` bits and shifted high bits via addition. -/
theorem and_two_pow_sub_one_add_shiftRight_shiftLeft (a c : ℕ) :
    (a &&& (2 ^ c - 1)) + ((a >>> c) <<< c) = a := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.mul_comm _ (2 ^ c)]
  exact Nat.mod_add_div a (2 ^ c)

/-- Adding `2 ^ (k - 1)` to `(2 ^ (k - 1) - 1)` yields `2 ^ k - 1` when `1 ≤ k`, constructing a
`k`-bit mask from two `(k - 1)`-bit halves without shifting by `k`. -/
theorem two_pow_pred_add_sub_one {k : ℕ} (hk : 1 ≤ k) :
    (1 <<< (k - 1)) + ((1 <<< (k - 1)) - 1) = 2 ^ k - 1 := by
  rw [Nat.one_shiftLeft]
  have hpow : 2 ^ k = 2 ^ (k - 1) * 2 := by
    rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
  have h1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  omega

end Nat
