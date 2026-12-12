/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy across compressor blocks

Choose enough shrinking steps to absorb the fixed degree-refresh factor. For successive
blocks, adding a fixed multiple of the squared position count to the energy makes the
quarter contraction exact. Taking square roots gives the required factor of two per block.

## Main results

* `exists_quarter_block` chooses the block length for a fixed refresh cost.
* `exists_sqrt_energy_bound` proves the uniform depth estimate for the recurrence
  in [OpenAI2026EuclideanSpectrum, `build/compressor.tex`, lines 514–539].
-/

public section

namespace Cslib.Circuits.Frontier.Compressor

/-- Choose a positive block length before any of the individual shrinking degrees. -/
theorem exists_quarter_block {ρ H : ℝ} (hp : 0 ≤ ρ) (hr : ρ < 1) (hH : 0 < H) :
    ∃ s : ℕ, 0 < s ∧ H * ρ ^ s ≤ 1 / 4 := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 1 / (4 * H)) hr
  refine ⟨k + 1, Nat.succ_pos _, ?_⟩
  have hpow : ρ ^ (k + 1) ≤ ρ ^ k := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hp _) hr.le
  have := (lt_div_iff₀ (by positivity)).mp (hpow.trans_lt hk)
  linarith

/-- Iterating the physical block-energy bound gives the square-root decay at every
depth. The hidden additive constant depends only on the shrinkage of positions and the
one-block error. -/
theorem exists_sqrt_energy_bound {κ c : ℝ} (hκ : 2 < κ) (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P E : ℕ → ℝ), (∀ i, 0 ≤ P i) → (∀ i, 0 ≤ E i) →
      (∀ i, P (i + 1) ≤ P i / κ) → (∀ i, E (i + 1) ≤ E i / 4 + c * P i ^ 2) →
      ∀ T, (2 : ℝ) ^ T * √(E T) ≤ √(E 0) + C * P 0 := by
  have hk : 0 < κ := lt_trans (by norm_num) hκ
  have hgap : 0 < 1 / 4 - 1 / κ ^ 2 := by
    apply sub_pos.mpr
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hκ, sq_nonneg (κ - 2)]
  let D := c / (1 / 4 - 1 / κ ^ 2)
  have hD : 0 ≤ D := div_nonneg hc hgap.le
  have hpay : c + D / κ ^ 2 = D / 4 := by
    have hh : D * (1 / 4 - 1 / κ ^ 2) = c := div_mul_cancel₀ _ hgap.ne'
    rw [← hh]
    ring
  refine ⟨√D, Real.sqrt_nonneg _, fun P E hP hE pos step T => ?_⟩
  let potential i := E i + D * P i ^ 2
  have one (i) : 4 * potential (i + 1) ≤ potential i := by
    have hp := pow_le_pow_left₀ (hP _) (pos i) 2
    rw [div_pow] at hp
    have hmul := mul_le_mul_of_nonneg_left hp hD
    have hbudget : c * P i ^ 2 + D * (P i ^ 2 / κ ^ 2) = D / 4 * P i ^ 2 := by
      rw [← hpay]
      ring
    dsimp only [potential]
    linarith only [step i, hmul, hbudget]
  have run (t : ℕ) : (4 : ℝ) ^ t * potential t ≤ potential 0 := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (one t) (by positivity)).trans ih
  have hs : ((2 : ℝ) ^ T * √(E T)) ^ 2 ≤ potential 0 := by
    rw [mul_pow, Real.sq_sqrt (hE _), ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hD (sq_nonneg _)))
      (by positivity)).trans (run T)
  have h₀ : potential 0 ≤ (√(E 0) + √D * P 0) ^ 2 := by
    dsimp only [potential]
    rw [add_sq, mul_pow, Real.sq_sqrt (hE _), Real.sq_sqrt hD]
    linarith only [mul_nonneg (mul_nonneg (Real.sqrt_nonneg (E 0)) (Real.sqrt_nonneg D)) (hP 0)]
  exact (sq_le_sq₀ (by positivity) (add_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (hP 0)))).mp (hs.trans h₀)

end Cslib.Circuits.Frontier.Compressor
