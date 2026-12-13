/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.Groups
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

/-!
# Fan-in and survival bounds for the alternating target

A loss of a factor `2^l` in the last block still leaves enough columns per row
for the next application of the simultaneous restriction lemma.
-/

public section

namespace Cslib.Complexity.PasswordOracle

open Finset BitString

variable {a c l m t r : ℕ} {S : Finset (List Bool)}

/-- There is at least one surviving column in each row. -/
theorem Dense.nonempty (hs : Dense S a c l) (i : Rows a) : Nonempty (Columns S c i) := by
  have h := hs _ i.property
  have hp : 0 < 2 ^ l * #(children S i.val c) := lt_of_lt_of_le (by positivity) h
  exact nonempty_coe_sort.mpr (card_pos.mp (Nat.pos_of_mul_pos_left hp))

/-- The density and gap between prefix length and last width imply the reciprocal
alphabet sum bound `(1 / 2) * m⁻⁶` for the rows. -/
theorem Dense.reciprocal (hs : Dense S a c l) (hgap : a + 2 * l ≤ c) (hm : 4 ≤ m)
    (ht : 1 ≤ t) (hfit : 2 * m ^ (10 * t) ≤ 2 ^ l) :
    (∑ i : Rows a, (Fintype.card (Columns S c i) : ℝ)⁻¹) ≤ ((m : ℝ) ^ 6)⁻¹ / 2 := by
  have hpow : 2 * m ^ 6 ≤ 2 ^ l := by
    have h6 : m ^ 6 ≤ m ^ (10 * t) := Nat.pow_le_pow_right (by omega) (by omega)
    exact (Nat.mul_le_mul_left 2 h6).trans hfit
  have hi (i : Rows a) : (Fintype.card (Columns S c i) : ℝ)⁻¹ ≤
      (((2 : ℝ) ^ a) * (2 * (m : ℝ) ^ 6))⁻¹ := by
    have h := hs _ i.property
    have hle : 2 ^ a * (2 * m ^ 6) ≤ #(children S i.val c) := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 ^ l)
      refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)) (le_trans ?_ h)
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    rw [Fintype.card_coe]
    exact inv_anti₀ (by positivity) (by exact_mod_cast hle)
  refine (sum_le_sum fun i _ => hi i).trans ?_
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe, card_wordsOfLength, Nat.cast_pow,
    Nat.cast_ofNat, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul,
    mul_inv, div_eq_mul_inv, mul_comm]

/-- Prefix groups with distinct prefixes of the same length are pairwise disjoint. -/
theorem group_pairwiseDisjoint :
    ((wordsOfLength a : Finset (List Bool)) : Set (List Bool)).PairwiseDisjoint
      (fun w => group (r := r) w c) := by
  classical
  intro w₁ hw₁ w₂ hw₂ hne
  refine disjoint_left.mpr fun row h₁ h₂ => hne ?_
  obtain ⟨z₁, _, hz₁⟩ := (mem_filter.mp h₁).2
  obtain ⟨z₂, _, hz₂⟩ := (mem_filter.mp h₂).2
  have hlen : w₁.length = w₂.length :=
    (mem_wordsOfLength.mp hw₁).trans (mem_wordsOfLength.mp hw₂).symm
  exact (List.append_inj (hz₁.symm.trans hz₂) hlen).1

/-- Deterministic batch thinning by `m^(10*t)` preserves density when `2 * m^(10*t) ≤ 2^l`. -/
theorem dense_of_div (he : a + c = r) (hlc : l ≤ c) (hm : 1 ≤ m)
    (hfit : 2 * m ^ (10 * t) ≤ 2 ^ l) (U : Finset (Rows r))
    (hs : ∀ w ∈ wordsOfLength a, #(U ∩ group w c) = #(group (r := r) w c) / m ^ (10 * t)) :
    Dense (U.image Subtype.val) a c l := by
  intro w hw
  have hlen : w.length + c = r := by rw [mem_wordsOfLength.mp hw, he]
  rw [card_children_eq_card_inter w c hlen, hs w hw, card_group w c hlen]
  let q := m ^ (10 * t)
  have hqpos : 0 < q := by positivity
  have hqle : q ≤ 2 ^ c :=
    (Nat.le_mul_of_pos_left q (by decide : 0 < 2)).trans
      (hfit.trans (Nat.pow_le_pow_right (by decide) hlc))
  have hdiv : 2 ^ c ≤ 2 * q * (2 ^ c / q) := by
    have hmod := Nat.div_add_mod (2 ^ c) q
    have hlt := Nat.mod_lt (2 ^ c) hqpos
    have h1 : 1 ≤ 2 ^ c / q := Nat.div_pos hqle hqpos
    have h2 : q ≤ q * (2 ^ c / q) := Nat.le_mul_of_pos_right q h1
    rw [Nat.two_mul, Nat.add_mul]
    omega
  exact hdiv.trans (Nat.mul_le_mul_right _ hfit)

end Cslib.Complexity.PasswordOracle
