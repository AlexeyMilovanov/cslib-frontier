/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeTailAndLevelOne
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tight Low-Degree Tail, Sharp `[-1, 1]` Level-1, and Non-Vacuity Threshold Tests

Client checks exercising every public theorem of
`CslibFrontier.Foundations.BooleanAnalysis.LowDegreeTailAndLevelOne` on concrete finite Boolean
cube witnesses without `import all`.
-/

namespace CslibFrontierTests.Foundations.BooleanAnalysis.LowDegreeTailAndLevelOne

open Cslib Cslib.BitString Finset
open scoped BigOperators

/-- Direct Bonami–Markov tail and tight `(q - 1)` tail at `t = e ^ (1 / 2)` (strictly below the
`√(2 e)` threshold of `LowDegreeMoments`) on the Rademacher sum `x ↦ ∑ i : Fin 4, signVal (x i)`:
`lpNorm 2 f = 2`, the extremal inputs achieve `|f x| = 4 > √e · 2`, and `0 < 1/8 ≤ dens ≤ RHS < 1`
for both bounds. -/
example :
    let f : (Fin 4 → Bool) → ℝ := fun x => ∑ i : Fin 4, signVal (x i)
    let E : Finset (Fin 4 → Bool) := {x | Real.exp (1 / 2 : ℝ) * lpNorm 2 f ≤ |f x|}
    (1 / 8 : ℝ) ≤ (dens E : ℝ) ∧
    (dens E : ℝ) ≤ (√((2 : ℝ) - 1) ^ 1 / Real.exp (1 / 2 : ℝ)) ^ (2 : ℝ) ∧
    (√((2 : ℝ) - 1) ^ 1 / Real.exp (1 / 2 : ℝ)) ^ (2 : ℝ) < 1 ∧
    (dens E : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) *
      Real.exp (-(1 / (2 * Real.exp 1) * Real.exp (1 / 2 : ℝ) ^ (2 / 1 : ℝ))) ∧
    Real.exp (-(1 / 2 : ℝ)) *
      Real.exp (-(1 / (2 * Real.exp 1) * Real.exp (1 / 2 : ℝ) ^ (2 / 1 : ℝ))) < 1 := by
  intro f E
  have hdeg : f ∈ lowDegree ℝ (Fin 4) 1 := by
    have hsum : f = ∑ i : Fin 4, chi ℝ ({i} : Finset (Fin 4)) := by
      funext y
      simp only [f, Finset.sum_apply, chi_singleton]
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ => by
      simpa only [card_singleton] using chi_mem_lowDegree (F := ℝ) ({i} : Finset (Fin 4))
  have hlp : lpNorm 2 f = 2 := by
    have hsq : (𝔼 y : Fin 4 → Bool, f y ^ 2) = 4 := by
      simp_rw [f, sq, sum_mul, mul_sum, expect_sum_comm, ← chi_singleton,
        expect_chi_mul_chi]
      simp
    rw [lpNorm_two, hsq, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpos : 0 < lpNorm 2 f := by
    rw [hlp]
    norm_num
  have he_half_sq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have he_half_lt : Real.exp (1 / 2 : ℝ) < 2 := by
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
  have hsub : ({fun _ => false, fun _ => true} : Finset (Fin 4 → Bool)) ⊆ E := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    simp only [E, mem_filter, mem_univ, true_and, hlp]
    rcases hx with rfl | rfl <;>
      · simp only [f, signVal, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
        linarith
  have hdens_ge : (1 / 8 : ℝ) ≤ (dens E : ℝ) := by
    calc (1 / 8 : ℝ)
        = (dens ({fun _ => false, fun _ => true} : Finset (Fin 4 → Bool)) : ℝ) := by
          rw [dens_eq_card_div_card, card_pair (by decide)]
          norm_num [Fintype.card_fun]
      _ ≤ (dens E : ℝ) := mod_cast dens_le_dens hsub
  have he_gt_one : (1 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow2 : Real.exp (1 / 2 : ℝ) ^ (2 : ℝ) = Real.exp 1 := by
    rw [Real.rpow_two, sq, he_half_sq]
  have hrhs1 : (√((2 : ℝ) - 1) ^ 1 / Real.exp (1 / 2 : ℝ)) ^ (2 : ℝ) < 1 := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.sqrt_one, one_pow,
      Real.div_rpow zero_le_one (Real.exp_pos _).le, Real.one_rpow, hpow2,
      div_lt_one (Real.exp_pos 1)]
    exact he_gt_one
  have hrhs2 : Real.exp (-(1 / 2 : ℝ)) *
      Real.exp (-(1 / (2 * Real.exp 1) * Real.exp (1 / 2 : ℝ) ^ (2 / 1 : ℝ))) < 1 := by
    rw [div_one, hpow2, ← Real.exp_add,
      show -(1 / 2 : ℝ) + -(1 / (2 * Real.exp 1) * Real.exp 1) = -1 by
        field_simp [(Real.exp_pos 1).ne']; ring,
      Real.exp_neg, inv_lt_one_iff₀]
    exact Or.inr he_gt_one
  exact ⟨hdens_ge, dens_le_rpow_of_lowDegree hdeg hpos le_rfl (Real.exp_pos _), hrhs1,
    by simpa only [Nat.cast_one] using
      dens_le_exp_neg_half_mul_exp_neg_mul_rpow one_pos hdeg hpos (t := Real.exp (1 / 2 : ℝ))
        (by simp),
    hrhs2⟩

/-- Bonami–Markov beats Chebyshev on `k = 2, t = √66` (`66 > e ^ 4`), while it cannot beat
Chebyshev at `k = 2, t = 7` (`7 < e ^ 2`). -/
example :
    (∃ q : ℝ, 2 ≤ q ∧ (√(q - 1) ^ 2 / √66) ^ q < (√66) ^ (-2 : ℝ)) ∧
    ¬ ∃ q : ℝ, 2 ≤ q ∧ (√(q - 1) ^ 2 / 7) ^ q < (7 : ℝ) ^ (-2 : ℝ) := by
  have he_lt := Real.exp_one_lt_d9
  have he_gt := Real.exp_one_gt_d9
  have he_pos := Real.exp_pos 1
  constructor
  · refine (exists_bonami_tail_lt_chebyshev_iff (k := 2) two_pos
      (Real.sqrt_pos.2 (by norm_num))).2 ?_
    have hpow : (√66 : ℝ) ^ (2 / (2 : ℕ) : ℝ) = √66 := by norm_num
    rw [hpow, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have h66 : (8 : ℝ) < √66 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    nlinarith
  · rw [exists_bonami_tail_lt_chebyshev_iff (k := 2) two_pos (by norm_num), not_lt]
    have hpow : (7 : ℝ) ^ (2 / (2 : ℕ) : ℝ) = 7 := by norm_num
    rw [hpow, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith

/-- Non-vacuous Small-Set Expansion, Level-1, `[0, 1]` Level-1, and sharp `[-1, 1]` Level-1
witnesses on the sparse indicator `h(x) = 1_{x = true}` on `Fin 5 → Bool` (`𝔼[h] = 𝔼[h²] = 1/32`):
all four upper bounds strictly beat Parseval `1/32`. -/
example :
    let h : (Fin 5 → Bool) → ℝ := fun x => if x = fun _ => true then 1 else 0
    (𝔼 x, h x ^ 2) = 1 / 32 ∧
    noiseStability (1 / 2) h ≤ (𝔼 x, |h x|) ^ (2 / (1 + (1 / 2 : ℝ))) ∧
    (𝔼 x, |h x|) ^ (2 / (1 + (1 / 2 : ℝ))) < 1 / 32 ∧
    ∑ S with #S ≤ 1, fourierCoeff h S ^ 2 ≤
      (2 * Real.exp 1 / 1 * Real.log (𝔼 x, |h x|)⁻¹) ^ 1 * (𝔼 x, |h x|) ^ 2 ∧
    (2 * Real.exp 1 / 1 * Real.log (𝔼 x, |h x|)⁻¹) ^ 1 * (𝔼 x, |h x|) ^ 2 < 1 / 32 ∧
    levelWeight 1 h ≤ 2 * (𝔼 x, h x) ^ 2 * Real.log (𝔼 x, h x)⁻¹ ∧
    2 * (𝔼 x, h x) ^ 2 * Real.log (𝔼 x, h x)⁻¹ < 1 / 32 ∧
    levelWeight 1 h ≤ 2 * (𝔼 x, |h x|) ^ 2 * Real.log (2 / 𝔼 x, |h x|) ∧
    2 * (𝔼 x, |h x|) ^ 2 * Real.log (2 / 𝔼 x, |h x|) < 1 / 32 := by
  intro h
  have hh0 : ∀ x, 0 ≤ h x := fun x => by dsimp only [h]; split_ifs <;> norm_num
  have hh1 : ∀ x, h x ≤ 1 := fun x => by dsimp only [h]; split_ifs <;> norm_num
  have hhab : ∀ x, |h x| ≤ 1 := fun x => (abs_of_nonneg (hh0 x)).trans_le (hh1 x)
  have hexp : (𝔼 x, h x) = 1 / 32 := by
    rw [Fintype.expect_eq_sum_div_card]
    simp [h]
  have habs : (𝔼 x, |h x|) = 1 / 32 :=
    (expect_congr rfl fun x _ => abs_of_nonneg (hh0 x)).trans hexp
  have hsq : (𝔼 x, h x ^ 2) = 1 / 32 :=
    (expect_congr rfl fun x _ => by dsimp only [h]; split_ifs <;> norm_num).trans hexp
  have hlog32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog64 : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog2_lt := Real.log_two_lt_d9
  have hlog2_gt := Real.log_two_gt_d9
  have he_lt := Real.exp_one_lt_d9
  have hge1 : (1 : ℝ) ≤ 2 * Real.log (𝔼 x, |h x|)⁻¹ := by
    rw [habs, show (1 / 32 : ℝ)⁻¹ = 32 by norm_num, hlog32]
    linarith
  have hbeat1 : (𝔼 x, |h x|) ^ (2 / (1 + (1 / 2 : ℝ))) < 1 / 32 := by
    rw [habs]
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 1 / 32)
        (by norm_num : (1 / 32 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2 / (1 + (1 / 2 : ℝ)))
  have hbeat2 : (2 * Real.exp 1 / 1 * Real.log (𝔼 x, |h x|)⁻¹) ^ 1 * (𝔼 x, |h x|) ^ 2 < 1 / 32 := by
    rw [habs, show (1 / 32 : ℝ)⁻¹ = 32 by norm_num, hlog32]
    nlinarith [Real.exp_pos 1]
  have hbeat3 : 2 * (𝔼 x, h x) ^ 2 * Real.log (𝔼 x, h x)⁻¹ < 1 / 32 := by
    rw [hexp, show (1 / 32 : ℝ)⁻¹ = 32 by norm_num, hlog32]
    linarith
  have hbeat4 : 2 * (𝔼 x, |h x|) ^ 2 * Real.log (2 / 𝔼 x, |h x|) < 1 / 32 := by
    rw [habs, show (2 : ℝ) / (1 / 32) = 64 by norm_num, hlog64]
    linarith
  exact ⟨hsq,
    noiseStability_le_expect_abs_rpow_of_abs_le_one (by norm_num) (by norm_num) hhab, hbeat1,
    by simpa only [Nat.cast_one] using
      sum_filter_card_le_fourierCoeff_sq_le_log_pow_of_abs_le_one one_pos hhab
        (by rw [habs]; norm_num) (by simpa only [Nat.cast_one] using hge1),
    hbeat2, levelWeight_one_le_of_mem_Icc hh0 hh1, hbeat3,
    levelWeight_one_le_two_mul_sq_mul_log_two_div hhab, hbeat4⟩

/-- Antipodal signed witness for `levelWeight_one_le_two_mul_sq_mul_log_two_div` on `Fin 5 → Bool`
with both positive and negative parts nonzero (`f(true) = 1`, `f(false) = -1`):
`W¹[f] = 5/256 ≤ 2 (𝔼 |f|)² ln (2 / 𝔼 |f|) < 1/16 = 𝔼[f²]`. -/
example :
    let f : (Fin 5 → Bool) → ℝ :=
      fun x => if x = fun _ => true then 1 else if x = fun _ => false then -1 else 0
    f (fun _ => true) = 1 ∧
    f (fun _ => false) = -1 ∧
    (𝔼 x, |f x|) = 1 / 16 ∧
    (𝔼 x, f x ^ 2) = 1 / 16 ∧
    levelWeight 1 f = 5 / 256 ∧
    levelWeight 1 f ≤ 2 * (𝔼 x, |f x|) ^ 2 * Real.log (2 / 𝔼 x, |f x|) ∧
    2 * (𝔼 x, |f x|) ^ 2 * Real.log (2 / 𝔼 x, |f x|) < 1 / 16 := by
  intro f
  have hne : (fun _ : Fin 5 => true) ≠ fun _ => false := by decide
  have hf : ∀ x, |f x| ≤ 1 := fun x => by dsimp only [f]; split_ifs <;> norm_num
  have hf_split : ∀ x, f x =
      (if x = fun _ => true then (1 : ℝ) else 0) - (if x = fun _ => false then 1 else 0) :=
    fun x => by
      dsimp only [f]
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) hne
      · norm_num
      · norm_num
      · norm_num
  have habs_pt : ∀ x, |f x| =
      (if x = fun _ => true then (1 : ℝ) else 0) + (if x = fun _ => false then 1 else 0) :=
    fun x => by
      dsimp only [f]
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) hne
      · norm_num
      · norm_num
      · norm_num
  have habs : (𝔼 x, |f x|) = 1 / 16 := by
    simp_rw [habs_pt, Fintype.expect_eq_sum_div_card, sum_add_distrib]
    simp
    norm_num
  have hsq : (𝔼 x, f x ^ 2) = 1 / 16 :=
    (expect_congr rfl fun x _ => by dsimp only [f]; split_ifs <;> norm_num).trans habs
  have hW1 : levelWeight 1 f = 5 / 256 := by
    rw [levelWeight_one]
    have hcoeff : ∀ i : Fin 5, fourierCoeff f {i} = -(1 / 16 : ℝ) := fun i => by
      rw [fourierCoeff, Fintype.expect_eq_sum_div_card]
      have hsum : ∑ x : Fin 5 → Bool, f x * chi ℝ ({i} : Finset (Fin 5)) x = -2 := by
        simp only [hf_split, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq',
          mem_univ, ↓reduceIte, chi_singleton, signVal]
        norm_num
      rw [hsum]
      norm_num [Fintype.card_fun]
    simp_rw [hcoeff]
    norm_num
  have hbeat : 2 * (𝔼 x, |f x|) ^ 2 * Real.log (2 / 𝔼 x, |f x|) < 1 / 16 := by
    rw [habs, show (2 : ℝ) / (1 / 16) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  exact ⟨by simp [f], by simp [f, hne.symm], habs, hsq, hW1,
    levelWeight_one_le_two_mul_sq_mul_log_two_div hf, hbeat⟩

/-- The `Fin 3 → Bool` refutation witness is directly usable as an opaque public theorem. -/
example :
    ∃ f : (Fin 3 → Bool) → ℝ, (∀ x, |f x| ≤ 1) ∧
      (𝔼 x, |f x|) = 1 / 4 ∧
      2 * (𝔼 x, |f x|) ^ 2 * Real.log (𝔼 x, |f x|)⁻¹ < levelWeight 1 f :=
  exists_abs_le_one_levelWeight_one_gt_two_mul_sq_mul_log_inv_fin3

/-- Optimal-`ρ` Level-1 beats Parseval at `α = 1/8` (`1/8 < e ^ (-2)`), while `α = 79/4096`
(`k = 2`) is vacuous for every `ρ ∈ (0, 1]`. -/
example :
    (∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ (1 / 8 : ℝ) ^ (2 / (1 + ρ)) / ρ ^ 1 < 1 / 8) ∧
    ¬ ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ (79 / 4096 : ℝ) ^ (2 / (1 + ρ)) / ρ ^ 2 < 79 / 4096 := by
  have he_lt := Real.exp_one_lt_d9
  have he_gt := Real.exp_one_gt_d9
  have he_pos := Real.exp_pos 1
  constructor
  · refine (exists_levelK_rpow_lt_self_iff (k := 1) one_pos (by norm_num) (by norm_num)).2 ?_
    rw [Nat.cast_one, mul_one, Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos 2),
      show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  · rw [exists_levelK_rpow_lt_self_iff (k := 2) two_pos (by norm_num) (by norm_num), not_lt]
    rw [show -(2 * ((2 : ℕ) : ℝ)) = -4 by norm_num, Real.exp_neg,
      inv_le_iff_one_le_mul₀ (Real.exp_pos 4), show (4 : ℝ) = (1 + 1) + (1 + 1) by norm_num,
      Real.exp_add, Real.exp_add]
    have h2 : (7.38 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
    nlinarith

end CslibFrontierTests.Foundations.BooleanAnalysis.LowDegreeTailAndLevelOne
