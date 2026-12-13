/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.CommunityDetection.Program
public import CslibFrontier.Probability.StochasticBlockModel.Model
public import CslibFrontier.Computability.Probabilistic.PPT
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Algorithms.CommunityDetection.PowerAnalysis
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.StochasticBlockModel.Recovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Native polynomial-time exact recovery for dense community detection

For every fixed real pair of probabilities `p > q`, there are two fixed natural parameters
such that one native polynomial-time program recovers the hidden labels up to global swap,
with failure tending to zero under every sequence of label priors. Neither the graph size nor
the prior selects the program. The probabilities need not be rational or have computable real
representations: the machine contains only its two finite integer constants.

Put `d = (p-q)/2`. Choose a positive natural `D` with `32 ≤ D*d` and take
`c = floor(D²*(p+q)/2)`. The program forms `D²*A-c*(J-I)`, searches integer power columns at
threshold `D*n`, rounds signs, and performs one weighted vote. For `2*D²+25*D³ ≤ n`, the
failure probability is at most `2 exp(-n) + 2 n exp(-d²*n/2)`. The squared residual estimate
allows a fraction of incorrect signs proportional to the gap before cleanup. Together with the
`(5/2) √n` noise bound, this gives a cubic rather than quartic size condition in `D`.

The input encoding is a framed unary vertex count followed by the full row-major adjacency
word, of length `n²+2n+1` on canonical graphs. The output uses `encList encBool` and contains
one label per vertex. The presentation `DenseGraphInput.ofGraph` and indexed output reads
specify the meanings of these representations; they are not uncharged primitives of the
program. Every matrix operation and integer comparison belongs to `recoverInput` and its
unconditional native certificate from `Program`.

This is an original dense-regime computational theorem for the exact integer-power algorithm.
It does not claim to compute an exact real eigenvector or to attain sparse recovery thresholds.
-/

public section

namespace Cslib.Algorithms.CommunityDetection

open Filter Real BitString Probability Probability.StochasticBlockModel Turing.MultiTapeTM
open scoped Topology unitInterval

private theorem choose_integer_parameters (p q : I) (hpq : (q : ℝ) < p) :
    ∃ D c : ℕ, 32 ≤ (D : ℝ) * gap p q ∧
      |(D : ℝ) ^ 2 * midpoint p q - c| ≤ 1 := by
  have hd : 0 < gap p q := by dsimp [gap]; linarith
  obtain ⟨D, hD⟩ := exists_nat_gt (32 / gap p q)
  have hlarge : 32 < (D : ℝ) * gap p q := (div_lt_iff₀ hd).mp hD
  have hm₀ : 0 ≤ midpoint p q := by
    have hp := p.property.1
    have hq := q.property.1
    dsimp [Cslib.Probability.StochasticBlockModel.midpoint]
    linarith
  exact ⟨D, ⌊(D : ℝ) ^ 2 * midpoint p q⌋₊, hlarge.le,
    Nat.abs_sub_floor_le (mul_nonneg (sq_nonneg (D : ℝ)) hm₀)⟩

private theorem power_size_parameters {D n : ℕ} {d : ℝ}
    (hD : 0 < D) (hgap : 32 ≤ (D : ℝ) * d) (hd : d ≤ 1 / 2)
    (hsize : 2 * D ^ 2 + 25 * D ^ 3 ≤ n) :
    0 < n ∧ 64 * ((D : ℝ) ^ 2 * ((5 / 2) * sqrt n) + n + D ^ 2) ^ 2 ≤
      d * (D * n) ^ 2 := by
  have hDsq : 0 < D ^ 2 := pow_pos hD _
  have hn : 0 < n := by omega
  have hD64 : (64 : ℝ) ≤ D := by
    have h := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
    linarith only [hgap, h]
  have hscale : 2 * (D : ℝ) ^ 2 ≤ n := by
    exact_mod_cast (show 2 * D ^ 2 ≤ n by omega)
  have hlarge : 25 * (D : ℝ) ^ 3 ≤ n := by
    exact_mod_cast (show 25 * D ^ 3 ≤ n by omega)
  let noiseBudget : ℝ := (D : ℝ) ^ 2 * ((5 / 2) * sqrt n)
  let centeringBudget : ℝ := n + (D : ℝ) ^ 2
  have hnoise : noiseBudget ^ 2 ≤ (D : ℝ) / 4 * (n : ℝ) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hlarge
      (by positivity : 0 ≤ (D : ℝ) * (n : ℝ))
    dsimp only [noiseBudget]
    rw [mul_pow, mul_pow, sq_sqrt (Nat.cast_nonneg n)]
    nlinarith only [h]
  have hcentering : centeringBudget ^ 2 ≤ 9 / 4 * (n : ℝ) ^ 2 := by
    have h : centeringBudget ≤ 3 * (n : ℝ) / 2 := by
      dsimp only [centeringBudget]
      linarith only [hscale]
    have hs := (sq_le_sq₀ (by positivity : 0 ≤ centeringBudget)
      (by positivity : 0 ≤ 3 * (n : ℝ) / 2)).mpr h
    nlinarith only [hs]
  have hreserve : 54 * (n : ℝ) ^ 2 ≤ (D : ℝ) * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hD64] : (54 : ℝ) ≤ D) (sq_nonneg _)
  have hresidual : (noiseBudget + centeringBudget) ^ 2 ≤
      (D : ℝ) / 2 * (n : ℝ) ^ 2 := by
    nlinarith only [hnoise, hcentering, hreserve, sq_nonneg (noiseBudget - 2 * centeringBudget)]
  refine ⟨hn, ?_⟩
  have h := mul_le_mul_of_nonneg_right hgap
    (by positivity : 0 ≤ (D : ℝ) * (n : ℝ) ^ 2)
  change 64 * (noiseBudget + (n : ℝ) + (D : ℝ) ^ 2) ^ 2 ≤ _
  change (noiseBudget + ((n : ℝ) + (D : ℝ) ^ 2)) ^ 2 ≤ _ at hresidual
  nlinarith only [hresidual, h]

open scoped Classical in
private theorem recoverInput_correct_on_good_events {n : ℕ}
    (params : PowerParameters) (p q : I) (g : Fin n → Bool) (ω : Coins n)
    (hresolution : 32 ≤ (params.resolution : ℝ) * gap p q)
    (hcenter : |(params.resolution : ℝ) ^ 2 * midpoint p q - params.center| ≤ 1)
    (hsize : 2 * params.resolution ^ 2 + 25 * params.resolution ^ 3 ≤ n)
    (hnoise : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (noise p q g ω)‖ ≤ (5 / 2) * sqrt n)
    (hmargin : ∀ i, gap p q * n / 2 <
      signVal (g i) * ∑ j, shiftedCenteredAdjacency p q (sample ω) i j * signVal (g j)) :
    (fun i : Fin n =>
      (recoverInput params (DenseGraphInput.ofGraph (sample ω))).getD i.val false) = g ∨
    (fun i : Fin n =>
      (recoverInput params (DenseGraphInput.ofGraph (sample ω))).getD i.val false) =
        fun i => !g i := by
  have hD : 0 < params.resolution := Nat.pos_of_ne_zero fun h => by
    norm_num [h] at hresolution
  have hd : gap p q ≤ 1 / 2 := by dsimp [gap]; linarith [p.property.2, q.property.1]
  obtain ⟨_, hbudget⟩ := power_size_parameters hD hresolution hd hsize
  simp only [recoverInput_ofGraph, List.getD_ofFn, ← recoverPower_eq_classical]
  exact recoverPower_sample_eq_or_not_of_bounds params p q g ω hcenter
    ((5 / 2) * sqrt n) hnoise (by linarith) hbudget hmargin

open scoped Classical in
/-- The actual finite integer program recovers the SBM labels up to swap with the stated
failure bound whenever its fixed centering parameters and the graph size satisfy these explicit
sufficient inequalities. Its runtime certificate is unconditional and supplied by `Program`. -/
theorem recoverInput_failure_le {n : ℕ} (params : PowerParameters) (p q : I)
    (prior : PMF (Fin n → Bool))
    (hresolution : 32 ≤ (params.resolution : ℝ) * gap p q)
    (hcenter : |(params.resolution : ℝ) ^ 2 * midpoint p q - params.center| ≤ 1)
    (hsize : 2 * params.resolution ^ 2 + 25 * params.resolution ^ 3 ≤ n) :
    ((searchProblem p q prior).experiment
      (fun G => PMF.pure (fun i : Fin n =>
        (recoverInput params (DenseGraphInput.ofGraph G)).getD i.val false)) false).toReal ≤
      2 * exp (-(n : ℝ)) + 2 * n * exp (-(gap p q) ^ 2 * n / 2) := by
  have hd : 0 < gap p q := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg _)
  apply searchProblem_failure_le_of_fixedLabels p q prior
    (fun G i => (recoverInput params (DenseGraphInput.ofGraph G)).getD i.val false)
  intro g
  apply coinLaw_failure_le_of_noise_margin p q g _ hd.le
  intro ω hnoise hmargin hfail
  exact hfail (recoverInput_correct_on_good_events params p q g ω hresolution
    hcenter hsize hnoise hmargin)

open scoped Classical in
/-- For each fixed real pair `p > q`, one native strict PPT program with two finite integer
constants has vanishing actual recovery failure under every sequence of label priors. The
constants and machine are fixed before the size and prior vary; the program observes only the
dense graph and its dimension, and returns labels up to global swap. -/
theorem exists_recoverInput_ppt_tendsto_failure (p q : I) (hpq : (q : ℝ) < p) :
    ∃ params : PowerParameters,
      IsPPTOn encDenseGraphInput (encList encBool) (fun x => pure (recoverInput params x)) ∧
      ∀ prior : ∀ n, PMF (Fin n → Bool),
        Tendsto (fun n => (searchProblem p q (prior n)).experiment
          (fun G => PMF.pure (fun i : Fin n =>
            (recoverInput params (DenseGraphInput.ofGraph G)).getD i.val false)) false)
          atTop (𝓝 0) := by
  obtain ⟨D, c, hresolution, hcenter⟩ := choose_integer_parameters p q hpq
  let params : PowerParameters := ⟨D, c⟩
  refine ⟨params, (computableInPolyTime_recoverInput params).isPPTOn, ?_⟩
  intro prior
  apply tendsto_searchProblem_failure_of_eventually_noise_margin p q
    (fun n G i => (recoverInput params (DenseGraphInput.ofGraph G)).getD i.val false) prior hpq
  filter_upwards [eventually_ge_atTop (2 * D ^ 2 + 25 * D ^ 3)] with n hn
  intro g ω hnoise hmargin
  exact recoverInput_correct_on_good_events params p q g ω hresolution
    hcenter hn hnoise hmargin

open scoped Classical in
-- Non-vacuity check: at p = 3/4, q = 1/4, D = 128, c = 8192, n = 52461568, failure is < 1.
private example (prior : PMF (Fin 52461568 → Bool)) :
    let within : I := ⟨3 / 4, by constructor <;> norm_num⟩
    let between : I := ⟨1 / 4, by constructor <;> norm_num⟩
    ((searchProblem within between prior).experiment
      (fun G => PMF.pure (fun i : Fin 52461568 =>
        (recoverInput ⟨128, 8192⟩ (DenseGraphInput.ofGraph G)).getD i.val false)) false).toReal <
      1 := by
  intro within between
  have h := recoverInput_failure_le ⟨128, 8192⟩ within between prior
    (by norm_num [gap, within, between])
    (by norm_num [Cslib.Probability.StochasticBlockModel.midpoint, within, between]) (by norm_num)
  refine h.trans_lt ?_
  norm_num [gap, within, between]
  have h1 : 2 * exp (-52461568) < 1 / 2 := by
    rw [exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
    linarith [add_one_le_exp (52461568 : ℝ)]
  have h2 : 104923136 * exp (-1639424) < 1 / 2 := by
    have hexp := sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1639424) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
    rw [exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
    linarith
  linarith

end Cslib.Algorithms.CommunityDetection
