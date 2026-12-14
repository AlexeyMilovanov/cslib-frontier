/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.GapHammingCompletions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Client tests for `GapHammingCompletions`

Strict `module` client verifying concrete non-vacuity witnesses for arbitrary real Gap Hamming
completions (including non-Boolean gap entries), the complex-analytic Jensen–Taylor polynomial
bound, exponential normalized trace norm, `γ₂` factorization norm, deterministic communication
depth, bounded-entry matrix rank, and approximate factorization norm `γ₂^α`.
-/

open Cslib Cslib.Communication
open scoped ENNReal

/-! ### Concrete non-vacuity witnesses -/

/-- Non-vacuous complex-analytic Jensen–Taylor witness on `P(w) = 1 + w` (`n = 1, m = 1`). -/
example : Real.exp (1 / (Real.pi * Real.exp 1 ^ 2)) ≤ 2 := by
  let c : ℕ → ℂ := fun j => if j ≤ 1 then 1 else 0
  have hP : (Polynomial.X + 1 : Polynomial ℂ) =
      ∑ j ∈ Finset.range 2, Polynomial.C (c j) * Polynomial.X ^ j := by
    simp [Finset.sum_range_succ, c, add_comm]
  have h0 : 1 ≤ ‖(Polynomial.X + 1 : Polynomial ℂ).eval 0‖ := by simp
  have hB : ∑ j ∈ Finset.range 2, ‖c j‖ ≤ (2 : ℝ) := by
    simp [Finset.sum_range_succ, c]; norm_num
  have hdvd : (Polynomial.X + 1 : Polynomial ℂ) ^ 1 ∣ Polynomial.X + 1 := by simp
  have h := exp_le_l1Coeff_of_X_add_one_pow_dvd (n := 1) (m := 1) le_rfl
    (Polynomial.X + 1) hP h0 hB hdvd
  simpa using h

/-- Boundary Jensen–Taylor witness at `m = 0` (`P(w) = 1`, `n = 1`, `B = 1`), invoking
`exp_le_l1Coeff_of_X_add_one_pow_dvd` directly without `1 ≤ m` and checking sharpness (`1 ≤ 1`). -/
example :
    Real.exp (((0 : ℕ) : ℝ) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * ((1 : ℕ) : ℝ))) ≤ 1 ∧
      Real.exp (((0 : ℕ) : ℝ) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * ((1 : ℕ) : ℝ))) = 1 := by
  let c : ℕ → ℂ := fun j => if j = 0 then 1 else 0
  have hP : (1 : Polynomial ℂ) =
      ∑ j ∈ Finset.range 2, Polynomial.C (c j) * Polynomial.X ^ j := by
    simp [c]
  have h0 : 1 ≤ ‖(1 : Polynomial ℂ).eval 0‖ := by simp
  have hB : ∑ j ∈ Finset.range 2, ‖c j‖ ≤ (1 : ℝ) := by
    simp [Finset.sum_range_succ, c]
  have hdvd : (Polynomial.X + 1 : Polynomial ℂ) ^ 0 ∣ 1 := by simp
  exact ⟨exp_le_l1Coeff_of_X_add_one_pow_dvd (n := 1) (m := 0) le_rfl
    (1 : Polynomial ℂ) hP h0 hB hdvd, by simp⟩

/-- Non-vacuous real completion with arbitrary non-Boolean entries (`42.5`) inside the gap. -/
example :
    let M : Matrix (BitString 4) (BitString 4) ℝ :=
      Matrix.of fun x y =>
        if hammingDist x y ≤ 1 then (3 : ℝ)
        else if 3 ≤ hammingDist x y then (-2 : ℝ)
        else (42.5 : ℝ)
    IsGapHammingCompletion 1 3 3 (-2) M ∧
      (5 / 2 : ℝ) * (Real.exp ((2 : ℝ) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * 4)) - 1) - 1 / 2 ≤
        gamma2Norm M := by
  intro M
  have hM : IsGapHammingCompletion 1 3 3 (-2) M := by
    refine ⟨fun x y h => ?_, fun x y h => ?_⟩
    · simp [M, h]
    · have hnot : ¬ hammingDist x y ≤ 1 := by omega
      simp [M, hnot, h]
  refine ⟨hM, ?_⟩
  have h := gamma2Norm_ge_of_isGapHammingCompletion (n := 4) (t₁ := 1) (t₂ := 3)
    (by norm_num) (by norm_num) (by norm_num : (3 : ℝ) ≠ -2) hM
  norm_num at h ⊢
  exact h

/-- Explicit `±1` exponential trace-norm, `γ₂`, and matrix-rank lower bounds at `n = 1200, g = 300`.
-/
example :
    let maj : BitString 1200 → BitString 1200 → Bool :=
      fun x y => decide (2 * hammingDist x y ≤ 1200)
    (8 : ℝ) ≤ ((signMatrix ℝ maj).map Complex.ofReal).traceNorm / (2 : ℝ) ^ 1200 ∧
      (8 : ℝ) ≤ gamma2Norm (signMatrix ℝ maj) ∧
      64 ≤ (signMatrix ℝ maj).rank := by
  intro maj
  have hsol : ∀ x y : BitString 1200, GapHammingRel 1200 300 x y (maj x y) := fun x y => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [maj, decide_eq_true_eq]
      have h1 : (2 * hammingDist x y : ℝ) ≤ 1200 := by linarith
      exact_mod_cast h1
    · simp only [maj, decide_eq_false_iff_not, not_le]
      have h1 : (1200 : ℝ) < (2 * hammingDist x y : ℝ) := by linarith
      exact_mod_cast h1
  have htr := two_rpow_le_traceNorm_div_signMatrix_of_gapHammingRel (n := 1200) (g := 300)
    (by norm_num) (by norm_num) (by norm_num) hsol
  have hγ := two_rpow_le_gamma2Norm_signMatrix_of_gapHammingRel (n := 1200) (g := 300)
    (by norm_num) (by norm_num) (by norm_num) hsol
  have hrk := two_rpow_le_rank_signMatrix_of_gapHammingRel (n := 1200) (g := 300)
    (by norm_num) (by norm_num) (by norm_num) hsol
  norm_num at htr hγ hrk
  exact ⟨htr, hγ, hrk⟩

/-- Explicit `{0, 1}` communication-matrix `γ₂` and trace-norm lower bounds at `n = 1500, g = 375`.
-/
example :
    let maj : BitString 1500 → BitString 1500 → Bool :=
      fun x y => decide (2 * hammingDist x y ≤ 1500)
    (8 : ℝ) ≤ ((communicationMatrix ℝ maj).map Complex.ofReal).traceNorm / (2 : ℝ) ^ 1500 ∧
      (8 : ℝ) ≤ gamma2Norm (communicationMatrix ℝ maj) := by
  intro maj
  have hsol : ∀ x y : BitString 1500, GapHammingRel 1500 375 x y (maj x y) := fun x y => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [maj, decide_eq_true_eq]
      have h1 : (2 * hammingDist x y : ℝ) ≤ 1500 := by linarith
      exact_mod_cast h1
    · simp only [maj, decide_eq_false_iff_not, not_le]
      have h1 : (1500 : ℝ) < (2 * hammingDist x y : ℝ) := by linarith
      exact_mod_cast h1
  have htr := two_rpow_le_traceNorm_div_communicationMatrix_of_gapHammingRel (n := 1500) (g := 375)
    (by norm_num) (by norm_num) (by norm_num) hsol
  have hγ := two_rpow_le_gamma2Norm_communicationMatrix_of_gapHammingRel (n := 1500) (g := 375)
    (by norm_num) (by norm_num) (by norm_num) hsol
  norm_num at htr hγ
  exact ⟨htr, hγ⟩

/-- Explicit non-Boolean bounded-entry real completion rank lower bound (`K = 5` on the gap). -/
example :
    let M : Matrix (BitString 1200) (BitString 1200) ℝ :=
      Matrix.of fun x y =>
        if (hammingDist x y : ℝ) ≤ 300 then (-1 : ℝ)
        else if 900 ≤ (hammingDist x y : ℝ) then (1 : ℝ)
        else (5 : ℝ)
    (64 : ℝ) ≤ 25 * (M.rank : ℝ) := by
  intro M
  have h := two_rpow_le_mul_rank_of_gapHamming_pmOne_bounded (n := 1200) (g := 300) (K := 5)
    (by norm_num) (by norm_num) (by norm_num) (M := M)
    (fun x y hd => by
      have h1 : (hammingDist x y : ℝ) ≤ 300 := by linarith
      simp only [M, Matrix.of_apply, h1, ↓reduceIte])
    (fun x y hd => by
      have h1 : ¬ (hammingDist x y : ℝ) ≤ 300 := by linarith
      have h2 : (900 : ℝ) ≤ hammingDist x y := by linarith
      simp only [M, Matrix.of_apply, h1, h2, ↓reduceIte])
    (fun x y => by simp only [M, Matrix.of_apply]; split_ifs <;> norm_num)
  norm_num at h
  exact h

/-- Explicit deterministic communication depth lower bound at linear gap `g = 250` (`n = 1000`). -/
example (p : Protocol (BitString 1000) (BitString 1000) Bool)
    (hp : ∀ x y, GapHammingRel 1000 250 x y (p.run x y)) : 5 ≤ p.depth := by
  have h := Protocol.depth_ge_of_solves_gapHammingRel (n := 1000) (g := 250)
    (by norm_num) (by norm_num) (by norm_num) p hp
  omega

/-- Explicit `γ₂^3` approximate factorization norm lower bound at `n = 400, g = √400 = 20`. -/
example :
    let maj : BitString 400 → BitString 400 → Bool := fun x y => decide (2 * hammingDist x y ≤ 400)
    (2 : ℝ≥0∞) ≤ gamma2Approx 3 (signMatrix ℝ maj) := by
  intro maj
  have hsq : Real.sqrt (400 : ℝ) = 20 := by
    rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsol : ∀ x y : BitString 400, GapHammingRel 400 (Real.sqrt 400) x y (maj x y) :=
    fun x y => by
      rw [hsq]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp only [maj, decide_eq_true_eq]
        have h1 : (2 * hammingDist x y : ℝ) ≤ 400 := by linarith
        exact_mod_cast h1
      · simp only [maj, decide_eq_false_iff_not, not_le]
        have h1 : (400 : ℝ) < (2 * hammingDist x y : ℝ) := by linarith
        exact_mod_cast h1
  have h := sqrt_div_ten_le_gamma2Approx_three_of_gapHammingRel (n := 400) (by norm_num) hsol
  rw [Nat.cast_ofNat, hsq] at h
  norm_num at h
  exact h
