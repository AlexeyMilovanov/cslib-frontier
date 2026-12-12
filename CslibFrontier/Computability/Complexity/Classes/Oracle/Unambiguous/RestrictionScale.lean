/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical bounds for the restriction lemma

At scale `m`, the term width is `d = m²`, the required number of witnesses is `H = m³`,
and the trial threshold is `L = (d + 1) H`. Each stage samples with probability `m⁻³⁰`.
-/

public section

namespace Cslib.Complexity.HiddenValues

/-- A constant below `a ^ k` stays below `m ^ k` for every `m ≥ a`. -/
private theorem le_pow_of_le {a m : ℕ} (k : ℕ) (hm : a ≤ m) {c : ℝ} (hc : c ≤ (a : ℝ) ^ k) :
    c ≤ (m : ℝ) ^ k :=
  hc.trans (pow_le_pow_left₀ (Nat.cast_nonneg a) (by exact_mod_cast hm) k)

/-- The probability budget for pairs of interfering trials at scale `m`. -/
theorem trial_interference_le {m : ℕ} (hm : 2 ≤ m) :
    (8 * ((m ^ 2 + 1) * m ^ 3) : ℝ) ^ 2 * (m ^ 2 * m : ℝ) * ((m : ℝ) ^ 30)⁻¹ ≤ 1 / 8 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hL : (8 : ℝ) * ((m ^ 2 + 1) * m ^ 3) ≤ 16 * (m : ℝ) ^ 5 := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ (m : ℝ) ^ 3 by positivity)]
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ (16 * (m : ℝ) ^ 5) ^ 2 * (m ^ 2 * m : ℝ) * 8 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hL 2) (by positivity))
        (by positivity)
    _ ≤ (m : ℝ) ^ 17 * (m : ℝ) ^ 13 := by
      have h : (2048 : ℝ) ≤ (m : ℝ) ^ 17 := le_pow_of_le 17 hm (by norm_num)
      linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (m : ℝ) ^ 13 by positivity)]
    _ = _ := by ring

open Finset

/-- A password at length `l ≥ n` has enough possible values even after accounting
for all `2^l` instances at that length. -/
private theorem password_weight_le {m n l : ℕ} (hn : 4 ≤ n) (hm : 0 < m)
    (hmax : m ≤ 2 ^ n) (hl : n ≤ l) :
    (2 : ℝ) ^ l / 2 ^ (3 * l ^ 2) ≤ ((m : ℝ) ^ 11)⁻¹ := by
  have hm' : (m : ℝ) ≤ 2 ^ n := by exact_mod_cast hmax
  rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ (2 : ℝ) ^ l * (2 ^ n) ^ 11 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm' _) (by positivity)
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

variable {m n : ℕ}

/-- Adding all password addresses at lengths from `n` to `m` at most doubles the
reciprocal alphabet budget for the rows. -/
theorem reciprocal_sum_le (hn : 4 ≤ n) (hnm : n ≤ m) (hmax : m ≤ 2 ^ n) {w : ℝ}
    (hw : w ≤ ((m : ℝ) ^ 10)⁻¹ + ∑ l ∈ Icc n m, (2 : ℝ) ^ l / 2 ^ (3 * l ^ 2)) :
    w ≤ 2 * ((m : ℝ) ^ 10)⁻¹ := by
  have hm : 0 < m := by omega
  have hsum : (∑ l ∈ Icc n m, (2 : ℝ) ^ l / 2 ^ (3 * l ^ 2)) ≤ ((m : ℝ) ^ 10)⁻¹ := by
    refine (sum_le_card_nsmul _ _ _ (fun l hl =>
      password_weight_le hn (by omega) hmax (mem_Icc.mp hl).1)).trans ?_
    rw [nsmul_eq_mul, Nat.card_Icc, mul_inv_le_iff₀ (by positivity), pow_succ _ 10,
      ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    exact Nat.cast_le.mpr (by omega)
  linarith

/-- At width `m²`, the total reciprocal alphabet budget meets the counting bound. -/
theorem counting_budget_le (hm : 4 ≤ m) {w : ℝ} (hbound : w ≤ 2 * ((m : ℝ) ^ 10)⁻¹) :
    2 * (m : ℝ) ^ 2 * w ≤ 1 / 4 := by
  have hpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h : (16 : ℝ) ≤ (m : ℝ) ^ 8 := le_pow_of_le 8 hm (by norm_num)
  refine (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 2 * (m : ℝ) ^ 2)).trans ?_
  rw [← mul_assoc, mul_inv_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (m : ℝ) ^ 2 by positivity)]

/-- Bound the chance of a match at an invisible address across all `8 L` selected terms. -/
theorem invisible_probability_le (hm : 4 ≤ m) :
    (8 * ((m ^ 2 + 1) * m ^ 3) : ℝ) * m ^ 2 * (2 * ((m : ℝ) ^ 10)⁻¹) ≤ 1 / 2 := by
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  rw [← mul_assoc, mul_inv_le_iff₀ (by positivity)]
  have h1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have h2 : (64 : ℝ) ≤ (m : ℝ) ^ 3 := le_pow_of_le 3 hm (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ (m : ℝ) ^ 5 by positivity),
    mul_le_mul_of_nonneg_right h2 (show 0 ≤ (m : ℝ) ^ 7 by positivity)]

/-- The retention probability from two independent passes at rate `m⁻³⁰`. -/
theorem retention_eq_mul (m : ℕ) :
    ((m : ℝ) ^ 60)⁻¹ = ((m : ℝ) ^ 30)⁻¹ * ((m : ℝ) ^ 30)⁻¹ := by
  rw [← sq, inv_pow, ← pow_mul]

/-- The probability for one thinning satisfies the disjoint occurrence estimate's
bias restriction. -/
theorem retention_le_half (hm : 2 ≤ m) : ((m : ℝ) ^ 30)⁻¹ ≤ 1 / 2 := by
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (le_pow_of_le 30 hm (by norm_num))

/-- The probability of hitting a fixed set of up to `L` rows is below one half. -/
theorem cover_probability_lt (hm : 2 ≤ m) :
    ((m ^ 2 + 1) * m ^ 3 : ℝ) * ((m : ℝ) ^ 30)⁻¹ < 1 / 2 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have h2 : (4 : ℝ) < (m : ℝ) ^ 25 :=
    (show (4 : ℝ) < 5 by norm_num).trans_le (le_pow_of_le 25 hm (by norm_num))
  rw [mul_inv_lt_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ (m : ℝ) ^ 3 by positivity),
    mul_lt_mul_of_pos_right h2 (show 0 < (m : ℝ) ^ 5 by positivity)]

private theorem small_base_error_le (hm : 4 ≤ m) :
    (2 : ℝ) ^ (2 * m) * (((m : ℝ) + 1) * 2 ^ (m ^ 2) *
      (5 * (1 / 2) ^ (m ^ 3))) ≤ (1 / 2) ^ (m + 2) := by
  have h : ((m : ℝ) + 1) * 5 ≤ 2 ^ (m + 3) := by
    have hg : (m : ℝ) + 1 ≤ 2 ^ m := by
      exact_mod_cast (show m + 1 ≤ 2 ^ m from Nat.lt_two_pow_self)
    rw [pow_add]
    exact mul_le_mul hg (by norm_num) (by norm_num) (by positivity)
  have he : 2 * m + (m + 3) + m ^ 2 + (m + 2) ≤ m ^ 3 := by
    nlinarith [Nat.mul_le_mul_right (m ^ 2) hm]
  calc
    _ = (2 : ℝ) ^ (2 * m) * (((m : ℝ) + 1) * 5) * 2 ^ (m ^ 2) * (1 / 2) ^ (m ^ 3) := by
      ring
    _ ≤ (2 : ℝ) ^ (2 * m) * 2 ^ (m + 3) * 2 ^ (m ^ 2) * (1 / 2) ^ (m ^ 3) := by gcongr
    _ ≤ _ := by
      rw [one_div_pow, one_div_pow, ← mul_div_assoc, mul_one,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) he

private theorem path_error_le (hm : 4 ≤ m) :
    (2 : ℝ) ^ (2 * m) * (2 * ((m : ℝ) ^ 3 * m ^ 3) * ((m : ℝ) ^ 30)⁻¹) ^ m ≤
      (1 / 2) ^ (m + 2) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h : (64 : ℝ) ≤ (m : ℝ) ^ 24 := le_pow_of_le 24 hm (by norm_num)
  rw [pow_mul, ← mul_pow]
  refine le_trans (b := ((1 / 2 : ℝ) ^ 3) ^ m) ?_ ?_
  · apply pow_le_pow_left₀ (by positivity)
    rw [← mul_assoc, mul_inv_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (m : ℝ) ^ 6 by positivity)]
  · rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

/-- The combined failure bound for at most `2^(2m)` tests is strictly below `2⁻ᵐ` for
`m ≥ 4`. This includes the matrix case with smaller certificates and error probability. -/
theorem restriction_failure_lt (hm : 4 ≤ m) {N c : ℕ} (hN : N ≤ 2 ^ (2 * m))
    (hc : c ≤ m ^ 3) {ε : ℝ} (hε : ε ≤ 4 * (1 / 2 : ℝ) ^ (m ^ 3)) :
    (N : ℝ) * (((m : ℝ) + 1) * 2 ^ (m ^ 2) * (ε + (1 / 2) ^ (m ^ 3)) +
      (2 * ((m : ℝ) ^ 3 * c) * ((m : ℝ) ^ 30)⁻¹) ^ m) < (1 / 2) ^ m := by
  have hε' : ε + (1 / 2) ^ (m ^ 3) ≤ 5 * (1 / 2) ^ (m ^ 3) := by linarith
  have hN' : (N : ℝ) ≤ 2 ^ (2 * m) := by exact_mod_cast hN
  have hc' : (c : ℝ) ≤ m ^ 3 := by exact_mod_cast hc
  calc
    _ ≤ (N : ℝ) * (((m : ℝ) + 1) * 2 ^ (m ^ 2) * (5 * (1 / 2) ^ (m ^ 3)) +
        (2 * ((m : ℝ) ^ 3 * m ^ 3) * ((m : ℝ) ^ 30)⁻¹) ^ m) := by gcongr
    _ ≤ (2 : ℝ) ^ (2 * m) * (((m : ℝ) + 1) * 2 ^ (m ^ 2) * (5 * (1 / 2) ^ (m ^ 3)) +
        (2 * ((m : ℝ) ^ 3 * m ^ 3) * ((m : ℝ) ^ 30)⁻¹) ^ m) := by gcongr
    _ ≤ (1 / 2 : ℝ) ^ (m + 2) + (1 / 2) ^ (m + 2) := by
      rw [mul_add]
      exact add_le_add (small_base_error_le hm) (path_error_le hm)
    _ < _ := by
      rw [pow_add]
      linarith only [show 0 < (1 / 2 : ℝ) ^ m by positivity]

end Cslib.Complexity.HiddenValues
