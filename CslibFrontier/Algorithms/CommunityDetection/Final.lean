/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.CommunityDetection.Spectral
import CslibFrontier.Probability.StochasticBlockModel.Recovery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact spectral recovery in the dense two-community stochastic block model

The centered leading-eigenvector algorithm with one weighted cleanup step recovers the hidden
labels, up to global swap, with failure probability at most
`2 exp (-n) + 2 n exp (-d² n / 2)` when `d = (p-q)/2 > 0` and `200 < d³ n`.
The guarantee is uniform over labelings and hence over every prior on labels. Neither balance
nor independence between the spectral estimate and the cleanup votes is assumed.

These are complete probability guarantees for the exact mathematical eigenvector specification.
They do not assert a native running-time certificate or a sharp sparse recovery threshold.
The finite condition uses the shared symmetric quadratic-net bound `‖N‖ ≤ (5/2) √n`,
followed by sign rounding and a deterministic cleanup margin. The constants are sufficient,
not claimed optimal.
-/

public section

namespace Cslib.Algorithms.CommunityDetection

open Finset Real BitString Probability.StochasticBlockModel
open scoped unitInterval

variable {n : ℕ}

private theorem gap_pos_of_cube_mul_gt {d : ℝ} {n : ℕ} (h : 200 < d ^ 3 * (n : ℝ)) :
    0 < d := by
  by_contra hle
  have hcube : d ^ 3 ≤ 0 := by nlinarith [sq_nonneg d]
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hcube (Nat.cast_nonneg n)]

private theorem dense_parameters {d : ℝ} (hd : 0 < d) (hsize : 200 < d ^ 3 * (n : ℝ)) :
    0 < n ∧ 16 * n * ((5 / 2) * sqrt n / (d * n)) ^ 2 < d * n / 2 := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by norm_num [h] at hsize
  have hbudget : 16 * n * ((5 / 2) * sqrt n / (d * n)) ^ 2 = 100 / d ^ 2 := by
    simp only [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    field_simp
    ring
  refine ⟨hn, ?_⟩
  rw [hbudget]
  apply (div_lt_iff₀ (sq_pos_of_pos hd)).mpr
  nlinarith only [hsize]

/-- On the high-probability noise and row-margin events, the explicit dense-size condition
makes one spectral rounding step and one cleanup step recover the hidden labels up to swap. -/
theorem recoverSpectral_sample_eq_or_not (p q : I) (g : Fin n → Bool) (ω : Coins n)
    (hsize : 200 < (gap p q) ^ 3 * (n : ℝ))
    (hnoise : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (noise p q g ω)‖ ≤ (5 / 2) * sqrt n)
    (hmargin : ∀ i, gap p q * n / 2 <
      signVal (g i) * ∑ j, shiftedCenteredAdjacency p q (sample ω) i j * signVal (g j)) :
    recoverSpectral p q (sample ω) = g ∨
      recoverSpectral p q (sample ω) = fun i => !g i := by
  have hd : 0 < gap p q := gap_pos_of_cube_mul_gt hsize
  obtain ⟨hn, hbudget⟩ := dense_parameters hd hsize
  apply recoverSpectral_eq_or_not_of_opNorm_le p q (sample ω) g hn hd
  · simpa only [shiftedCenteredAdjacency_sample p q g ω, add_sub_cancel_left] using hnoise
  · exact fun i => hbudget.trans (hmargin i)

/-- The actual conditional SBM law satisfies the finite exact-recovery bound, uniformly over
all hidden labelings. The output is compared with the labels modulo a global swap. -/
theorem coinLaw_recoverSpectral_failure_le (p q : I) (g : Fin n → Bool)
    (hsize : 200 < (gap p q) ^ 3 * (n : ℝ)) :
    ((coinLaw p q g).toOuterMeasure {ω |
      ¬ (recoverSpectral p q (sample ω) = g ∨
        recoverSpectral p q (sample ω) = fun i => !g i)}).toReal ≤
      2 * exp (-(n : ℝ)) + 2 * n * exp (-(gap p q) ^ 2 * n / 2) := by
  apply coinLaw_failure_le_of_noise_margin p q g _ (gap_pos_of_cube_mul_gt hsize).le
  intro ω hnoise hmargin hfail
  exact hfail (recoverSpectral_sample_eq_or_not p q g ω hsize hnoise hmargin)

open scoped Classical in
/-- The exact spectral solver recovers the hidden labels under any prior, with the displayed
finite failure bound. Only the graph is observed; `p` and `q` are fixed public parameters.
This is a distributional-search probability guarantee, not a computational-model certificate. -/
theorem searchProblem_recoverSpectral_failure_le (p q : I)
    (prior : PMF (Fin n → Bool)) (hsize : 200 < (gap p q) ^ 3 * (n : ℝ)) :
    ((searchProblem p q prior).experiment (fun G => PMF.pure (recoverSpectral p q G))
      false).toReal ≤
        2 * exp (-(n : ℝ)) + 2 * n * exp (-(gap p q) ^ 2 * n / 2) := by
  apply searchProblem_failure_le_of_fixedLabels p q prior (fun G => recoverSpectral p q G)
  intro g
  simp only [← recoverSpectral_eq_classical]
  exact coinLaw_recoverSpectral_failure_le p q g hsize

open scoped Classical in
-- Non-vacuity check: at p = 3/4, q = 1/4, n = 12864, the finite spectral failure bound is < 1.
private example (prior : PMF (Fin 12864 → Bool)) :
    let within : I := ⟨3 / 4, by constructor <;> norm_num⟩
    let between : I := ⟨1 / 4, by constructor <;> norm_num⟩
    ((searchProblem within between prior).experiment
      (fun G => PMF.pure (recoverSpectral within between G)) false).toReal < 1 := by
  intro within between
  have h := searchProblem_recoverSpectral_failure_le within between prior
    (by norm_num [gap, within, between])
  norm_num [gap, within, between] at h
  have h1 : 2 * exp (-12864) < 1 / 2 := by
    rw [exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
    linarith [add_one_le_exp (12864 : ℝ)]
  have h2 : 25728 * exp (-402) < 1 / 2 := by
    have hexp := sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 402) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
    rw [exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
    linarith
  linarith

end Cslib.Algorithms.CommunityDetection
