/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.Groups
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fan-in and survival bounds for the alternating target

A loss of a factor `2^l` in the last block still leaves enough columns per row
for the next application of the restriction lemma.
-/

public section

namespace Cslib.Complexity.PasswordOracle

open Finset BitString

variable {a c l m d r : ℕ} {S : Finset (List Bool)}

/-- There is at least one surviving column in each row. -/
theorem Dense.nonempty (hs : Dense S a c l) (i : Rows a) : Nonempty (Columns S c i) := by
  have h := hs _ i.property
  have hp : 0 < 2 ^ l * #(children S i.val c) := lt_of_lt_of_le (by positivity) h
  exact nonempty_coe_sort.mpr (card_pos.mp (Nat.pos_of_mul_pos_left hp))

/-- The density and gap between prefix length and last width imply the reciprocal
alphabet sum bound for the matrix restriction. -/
theorem Dense.reciprocal (hs : Dense S a c l) (hgap : a + 2 * l ≤ c) (hm : 4 ≤ m)
    (hfit : 16 * (m ^ 60) ^ (d + 1) ≤ 2 ^ l) :
    (∑ i : Rows a, (Fintype.card (Columns S c i) : ℝ)⁻¹) ≤ ((m : ℝ) ^ 10)⁻¹ := by
  have hpow : m ^ 10 ≤ 2 ^ l := by
    have := (Nat.pow_le_pow_right (by omega : 0 < m) (show 10 ≤ 60 by decide)).trans
      (Nat.le_self_pow (Nat.succ_ne_zero d) (m ^ 60))
    exact this.trans (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)) hfit)
  have hi (i : Rows a) : (Fintype.card (Columns S c i) : ℝ)⁻¹ ≤
      (((2 : ℝ) ^ a) * (m : ℝ) ^ 10)⁻¹ := by
    have h := hs _ i.property
    have hle : 2 ^ a * m ^ 10 ≤ #(children S i.val c) := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 ^ l)
      refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)) (le_trans ?_ h)
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    rw [Fintype.card_coe]
    exact inv_anti₀ (by positivity) (by exact_mod_cast hle)
  refine (sum_le_sum fun i _ => hi i).trans ?_
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe, card_wordsOfLength, Nat.cast_pow,
    Nat.cast_ofNat, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- Every group of suffixes is nonempty. -/
theorem group_nonempty (he : a + c = r) (w : List Bool) (hw : w ∈ wordsOfLength a) :
    (group (r := r) w c).Nonempty := by
  rw [← card_pos, card_group w c (by rw [mem_wordsOfLength.mp hw, he])]
  positivity

/-- All prefix groups together cost at most one quarter of the probability budget. -/
theorem group_margin (he : a + c = r) (hgap : a + l ≤ c) (hm : 4 ≤ m)
    (hfit : 16 * (m ^ 60) ^ (d + 1) ≤ 2 ^ l) (herror : 4 * (d + 1) ≤ 2 ^ m) :
    ((d : ℝ) + 1) * (1 / 2) ^ m +
      (∑ w ∈ wordsOfLength a, 4 / ((((m : ℝ) ^ 60)⁻¹) ^ (d + 1) * #(group (r := r) w c))) < 1 := by
  have herr : ((d : ℝ) + 1) * (1 / 2) ^ m ≤ 1 / 4 := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul, mul_comm]
    exact_mod_cast herror
  have hs : (∑ w ∈ wordsOfLength a, 4 /
      ((((m : ℝ) ^ 60)⁻¹) ^ (d + 1) * #(group (r := r) w c))) ≤ 1 / 4 := by
    have heq : ∀ w ∈ wordsOfLength a, (#(group (r := r) w c) : ℝ) = 2 ^ c := by
      intro w hw
      rw [card_group w c (by rw [mem_wordsOfLength.mp hw, he]), Nat.cast_pow, Nat.cast_ofNat]
    let q := ((m : ℝ) ^ 60) ^ (d + 1)
    have hq : 0 < q := by unfold q; positivity
    have hb : (2 : ℝ) ^ a * (16 * q) ≤ 2 ^ c := by
      have hh : 16 * q ≤ (2 : ℝ) ^ l := by unfold q; exact_mod_cast hfit
      refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2 : ℝ)^a)).trans ?_
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hgap
    calc
      _ = ∑ _w ∈ wordsOfLength a, 4 / (q⁻¹ * 2 ^ c) := by
        refine sum_congr rfl fun w hw => ?_
        rw [heq w hw, inv_pow]
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, card_wordsOfLength, Nat.cast_pow, Nat.cast_ofNat,
          ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
          inv_mul_eq_div, le_div_iff₀ hq]
        linarith
  linarith

/-- Keeping half the mean in every group suffices for the next density bound. -/
theorem dense_image (he : a + c = r) (hm : 4 ≤ m) (hfit : 16 * (m ^ 60) ^ (d + 1) ≤ 2 ^ l)
    (U : Finset (Rows r)) (hs : ∀ w ∈ wordsOfLength a,
      (((m : ℝ) ^ 60)⁻¹) ^ (d + 1) * #(group (r := r) w c) / 2 ≤ (#(U ∩ group w c) : ℝ)) :
    Dense (U.image Subtype.val) a c l := by
  intro w hw
  have h := hs w hw
  have hlen : w.length + c = r := by rw [mem_wordsOfLength.mp hw, he]
  rw [card_children_eq_card_inter w c hlen]
  rw [card_group w c hlen, inv_pow, div_le_iff₀ (by positivity),
    inv_mul_le_iff₀ (by positivity)] at h
  have hh : 2 ^ c ≤ (m ^ 60) ^ (d + 1) * (#(U ∩ group w c) * 2) := by exact_mod_cast h
  refine hh.trans ?_
  rw [mul_comm _ 2, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

end Cslib.Complexity.PasswordOracle
