/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Combinatorics.Hoeffding
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Elementary one-way `INDEX` compression lower bound

This module proves the general-error one-way communication lower bound for `INDEX_ℓ`
(`Cslib.Streaming.oneWay_index_lower_bound_exp`), decoupled from `Streaming.*`: for any
`0 ≤ η ≤ 1 / 2`, any deterministic encoder/decoder pair `(enc : BitString ℓ → BitString b,
dec : BitString b → BitString ℓ)` whose average coordinate Hamming mismatch over
`(x, i) ∈ {0, 1}^ℓ × Fin ℓ` is at most `1 / 2 - 2 * η` satisfies
`2 * η * Real.exp (2 * η ^ 2 * ℓ) ≤ 2 ^ b`.

The proof transports Hoeffding's inequality on the binary hypercube
(`Cslib.BitString.card_filter_le_card_filter_sub_half_le`) by coordinate XOR to bound the size
of every Hamming ball of radius `ℓ / 2 - t`, and then Markov-averages the good strings with
decoding mismatch at most `(1 / 2 - η) * ℓ`. This directly supports constant error `δ = 1 / 3`
without repetition amplification.

## Main results

* `Cslib.Streaming.oneWay_index_lower_bound_exp`: deterministic one-way `INDEX_ℓ` with average
  error at most `1 / 2 - 2 * η` satisfies `2 * η * Real.exp (2 * η ^ 2 * ℓ) ≤ 2 ^ b`.
-/

public section

namespace Cslib.Streaming

open Finset
open scoped BigOperators

private theorem card_filter_xor_false_add_hammingDist {ℓ : ℕ} (x y : BitString ℓ) :
    #{i ∈ (univ : Finset (Fin ℓ)) | xor (x i) (y i) = false} + hammingDist x y = ℓ := by
  have hcomp : #{i ∈ (univ : Finset (Fin ℓ)) | xor (x i) (y i) = false} =
      #{i : Fin ℓ | x i = y i} := by
    congr 1
    ext i
    cases x i <;> cases y i <;> simp
  rw [hcomp]
  simpa only [Fintype.card_fin] using card_filter_eq_add_hammingDist x y

/-- Hoeffding upper bound on the binary Hamming ball around any `y : BitString ℓ` of radius
`ℓ / 2 - t`, transporting `Cslib.BitString.card_filter_le_card_filter_sub_half_le` via coordinate
XOR. -/
private theorem card_hammingBall_le_exp {ℓ : ℕ} (hℓ : 0 < ℓ) (y : BitString ℓ) {t : ℝ}
    (ht : 0 ≤ t) :
    (#{x : BitString ℓ | (hammingDist x y : ℝ) ≤ (ℓ : ℝ) / 2 - t} : ℝ) ≤
      2 ^ ℓ * Real.exp (-(2 * t ^ 2 / ℓ)) := by
  have heq : #{x : BitString ℓ | (hammingDist x y : ℝ) ≤ (ℓ : ℝ) / 2 - t} =
      #{z : BitString ℓ | t ≤ (#{i ∈ (univ : Finset (Fin ℓ)) | z i = false} : ℝ) -
        (#(univ : Finset (Fin ℓ)) : ℝ) / 2} := by
    refine card_bij (fun x _ => fun i => xor (x i) (y i)) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and, card_univ, Fintype.card_fin] at hx ⊢
      cast_linarith [card_filter_xor_false_add_hammingDist x y]
    · intro x₁ _ x₂ _ h
      funext i
      have hi := congrFun h i
      cases hx1 : x₁ i <;> cases hx2 : x₂ i <;> cases hy : y i <;> simp_all
    · intro z hz
      refine ⟨fun i => xor (z i) (y i), ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and, card_univ, Fintype.card_fin] at hz ⊢
        have hxor : ∀ i, xor (xor (z i) (y i)) (y i) = z i := fun i => by
          cases z i <;> cases y i <;> rfl
        have h := card_filter_xor_false_add_hammingDist (fun i => xor (z i) (y i)) y
        simp only [hxor] at h
        cast_linarith [h]
      · funext i
        dsimp only
        cases z i <;> cases y i <;> rfl
  rw [heq]
  simpa only [Fintype.card_fin, card_univ] using
    BitString.card_filter_le_card_filter_sub_half_le (univ : Finset (Fin ℓ))
      (card_pos.mp (by simpa only [card_univ, Fintype.card_fin] using hℓ)) false ht

private theorem card_good_ge_of_avg_hamming_le {ℓ b : ℕ} {η : ℝ} (hℓ : 0 < ℓ) (hη0 : 0 ≤ η)
    (enc : BitString ℓ → BitString b) (dec : BitString b → BitString ℓ)
    (herr : (∑ x : BitString ℓ, (hammingDist x (dec (enc x)) : ℝ)) ≤
      (1 / 2 - 2 * η) * ℓ * 2 ^ ℓ) :
    2 * η * 2 ^ ℓ ≤
      (#(univ.filter fun x : BitString ℓ =>
        (hammingDist x (dec (enc x)) : ℝ) ≤ (1 / 2 - η) * ℓ) : ℝ) := by
  have hℓR : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ
  let G : Finset (BitString ℓ) :=
    univ.filter fun x => (hammingDist x (dec (enc x)) : ℝ) ≤ (1 / 2 - η) * ℓ
  let B : Finset (BitString ℓ) :=
    univ.filter fun x => (1 / 2 - η) * ℓ < (hammingDist x (dec (enc x)) : ℝ)
  have hGB : (#G : ℝ) + (#B : ℝ) = 2 ^ ℓ := by
    have hdisj : Disjoint G B := disjoint_filter.2 fun _ _ h1 h2 => by linarith
    have hunion : G ∪ B = univ := by
      ext x
      simp only [G, B, mem_union, mem_filter, mem_univ, true_and, iff_true]
      exact le_or_gt _ _
    have hnat : #G + #B = 2 ^ ℓ := by
      rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
    exact_mod_cast hnat
  have hB_le : (1 / 2 - η) * (#B : ℝ) ≤ (1 / 2 - 2 * η) * 2 ^ ℓ := by
    have hsum : ((1 / 2 - η) * ℓ) * (#B : ℝ) ≤
        ∑ x ∈ B, (hammingDist x (dec (enc x)) : ℝ) := by
      calc ((1 / 2 - η) * ℓ) * (#B : ℝ)
          = ∑ _x ∈ B, (1 / 2 - η) * ℓ := by rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ B, (hammingDist x (dec (enc x)) : ℝ) :=
          sum_le_sum fun x hx => le_of_lt (mem_filter.1 hx).2
    have hsum2 : ((1 / 2 - η) * ℓ) * (#B : ℝ) ≤ (1 / 2 - 2 * η) * ℓ * 2 ^ ℓ :=
      hsum.trans ((sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _).trans herr)
    nlinarith
  have h1 : (1 / 2 - η) * 2 ^ ℓ ≤ (1 / 2 - η) * (#G : ℝ) + (1 / 2 - 2 * η) * 2 ^ ℓ := by
    nlinarith [hGB, hB_le]
  have h2 : η * 2 ^ ℓ ≤ (1 / 2 - η) * (#G : ℝ) := by linarith
  have h3 : (1 / 2 - η) * (#G : ℝ) ≤ (1 / 2) * (#G : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) #G]
  linarith

/-- **General-error one-way `INDEX` lower bound**: for any `0 ≤ η ≤ 1 / 2`, if a deterministic
encoder/decoder pair `(enc : BitString ℓ → BitString b, dec : BitString b → BitString ℓ)` has
average coordinate mismatch at most `1 / 2 - 2 * η`, then
`2 * η * Real.exp (2 * η ^ 2 * ℓ) ≤ 2 ^ b`. -/
theorem oneWay_index_lower_bound_exp {ℓ b : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (enc : BitString ℓ → BitString b) (dec : BitString b → BitString ℓ)
    (herr : (∑ x : BitString ℓ, (hammingDist x (dec (enc x)) : ℝ)) ≤
      (1 / 2 - 2 * η) * ℓ * 2 ^ ℓ) :
    2 * η * Real.exp (2 * η ^ 2 * ℓ) ≤ 2 ^ b := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp only [CharP.cast_eq_zero, mul_zero, Real.exp_zero, mul_one]
    cast_linarith [Nat.one_le_two_pow (n := b)]
  have hℓR : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ
  let G : Finset (BitString ℓ) :=
    univ.filter fun x => (hammingDist x (dec (enc x)) : ℝ) ≤ (1 / 2 - η) * ℓ
  have hG_lo : 2 * η * 2 ^ ℓ ≤ (#G : ℝ) := card_good_ge_of_avg_hamming_le hℓ hη0 enc dec herr
  have hG_hi : (#G : ℝ) ≤ 2 ^ b * (2 ^ ℓ * Real.exp (-(2 * η ^ 2 * ℓ))) := by
    have hpart : G ⊆ univ.biUnion fun m : BitString b =>
        univ.filter fun x : BitString ℓ => (hammingDist x (dec m) : ℝ) ≤ (ℓ : ℝ) / 2 - η * ℓ := by
      intro x hx
      refine mem_biUnion.2 ⟨enc x, mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      have hx' := (mem_filter.1 hx).2
      linarith
    have hcard : (#G : ℝ) ≤
        ∑ m : BitString b,
          (#{x : BitString ℓ | (hammingDist x (dec m) : ℝ) ≤ (ℓ : ℝ) / 2 - η * ℓ} : ℝ) := by
      exact_mod_cast (card_le_card hpart).trans card_biUnion_le
    have hexp_eq : 2 * (η * ℓ) ^ 2 / (ℓ : ℝ) = 2 * η ^ 2 * ℓ := by
      field_simp
    calc (#G : ℝ)
        ≤ ∑ m : BitString b,
            (#{x : BitString ℓ | (hammingDist x (dec m) : ℝ) ≤ (ℓ : ℝ) / 2 - η * ℓ} : ℝ) := hcard
      _ ≤ ∑ _m : BitString b, (2 ^ ℓ * Real.exp (-(2 * (η * ℓ) ^ 2 / ℓ))) :=
          sum_le_sum fun m _ => card_hammingBall_le_exp hℓ (dec m) (by positivity)
      _ = 2 ^ b * (2 ^ ℓ * Real.exp (-(2 * η ^ 2 * ℓ))) := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul, hexp_eq]
          norm_cast
  rcases hη0.eq_or_lt with rfl | hηpos
  · simp only [mul_zero, zero_mul]
    positivity
  · have hG := hG_lo.trans hG_hi
    real_log [hG]

end Cslib.Streaming
