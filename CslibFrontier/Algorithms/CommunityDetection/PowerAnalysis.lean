/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.CommunityDetection.Algorithm
public import CslibFrontier.Probability.StochasticBlockModel.Model
public import Mathlib.Analysis.CStarAlgebra.Matrix
import CslibFrontier.Algorithms.CommunityDetection.IntegerCentering
import CslibFrontier.Algorithms.IntegerPower.Approximation
import CslibFrontier.Foundations.Data.BitString.SignWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Deterministic correctness with integer centering

The integer matrix `B = D² A - c (J-I)` differs from `D²` times the ideal shifted centered
matrix by `(D² m-c) J + (c-D² p) I`, where `m=(p+q)/2`. When `D * gap ≥ 2` and `c` approximates
`D² m` within one, `c ≤ D²` holds automatically and this additional perturbation has operator norm
at most `n+D²`. The same quantity bounds the change in every true-label row margin.

The shared integer power search therefore gives approximate labels whenever the squared total
residual is at most `gap / 64` times the squared growth threshold `D n`. Its sign rounding then
makes at most `gap * n / 8` errors, which weighted-vote cleanup corrects. This is a deterministic
step: the stochastic block model supplies the noise and row-margin bounds separately, without
any independence requirement between the two stages.
-/

public section

namespace Cslib.Algorithms.CommunityDetection

open Finset Matrix BitString Probability.StochasticBlockModel
open scoped RealInnerProductSpace unitInterval

variable {n : ℕ}

private theorem ones_apply_bound (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of (fun _ _ => (1 : ℝ))) y‖ ≤
      (n : ℝ) * ‖y‖ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let u := NormedSpace.normalize (signWord (fun _ : Fin n => false))
  have hu : ‖u‖ = 1 := norm_normalize_signWord _
  have hact : Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of (fun _ _ => (1 : ℝ))) y =
      ((n : ℝ) * inner ℝ u y) • u := by
    have h := signWord_rankOne_apply (fun _ : Fin n => false) 1 y
    change (Matrix.of (fun _ _ => (1 : ℝ))).toEuclideanLin y = _
    simpa only [signVal_false, one_smul, Fintype.card_fin, one_mul, Matrix.vecMulVec, u] using h
  rw [hact, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), hu,
    mul_one]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [hu, one_mul] using abs_real_inner_le_norm u y) (Nat.cast_nonneg n)

private theorem integerMatrix_residual_le (params : PowerParameters) (p q : I)
    (g : Fin n → Bool) (ω : Coins n) (hn : 0 < n)
    (hc : params.center ≤ params.resolution ^ 2)
    (hcenter : |(params.resolution : ℝ) ^ 2 * midpoint p q - params.center| ≤ 1)
    {r : ℝ} (hnoise : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (noise p q g ω)‖ ≤ r)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((integerMatrix params (sample ω)).map (Int.castRingHom ℝ)) y -
      (((params.resolution : ℝ) ^ 2 * gap p q * n) *
        inner ℝ (NormedSpace.normalize (signWord g)) y) •
          NormedSpace.normalize (signWord g)‖ ≤
      ((params.resolution : ℝ) ^ 2 * r + n + (params.resolution : ℝ) ^ 2) * ‖y‖ := by
  let S : ℝ := (params.resolution : ℝ) ^ 2
  let a : ℝ := S * midpoint p q - params.center
  let b : ℝ := (params.center : ℝ) - S * p
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun _ _ => 1)
  have heq : Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((integerMatrix params (sample ω)).map (Int.castRingHom ℝ)) y -
      ((S * gap p q * n) * inner ℝ (NormedSpace.normalize (signWord g)) y) •
        NormedSpace.normalize (signWord g) =
      S • (Matrix.toEuclideanCLM (𝕜 := ℝ) (noise p q g ω) y) +
        a • (Matrix.toEuclideanCLM (𝕜 := ℝ) J y) + b • y := by
    have hsig : Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((S * gap p q) • Matrix.vecMulVec (fun i => signVal (g i))
          (fun i => signVal (g i))) y =
        ((S * gap p q * n) * inner ℝ (NormedSpace.normalize (signWord g)) y) •
          NormedSpace.normalize (signWord g) := by
      change ((S * gap p q) • Matrix.vecMulVec (fun i => signVal (g i))
        (fun i => signVal (g i))).toEuclideanLin y = _
      simpa only [Fintype.card_fin] using signWord_rankOne_apply g (S * gap p q) y
    rw [integerMatrix_cast_eq params p q, shiftedCenteredAdjacency_sample, smul_add, smul_smul,
      map_add, map_add, map_add, add_apply, add_apply, add_apply, hsig]
    simp only [map_smul, smul_apply, map_one, one_apply_eq_self]
    abel
  have hN : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (noise p q g ω) y‖ ≤ r * ‖y‖ :=
    (ContinuousLinearMap.le_opNorm _ y).trans (mul_le_mul_of_nonneg_right hnoise (norm_nonneg y))
  have hJ : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) J y‖ ≤ (n : ℝ) * ‖y‖ := ones_apply_bound hn y
  have hI : |b| ≤ S := abs_diagonal_error_le params p hc
  rw [heq]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  dsimp only [S, a] at hI ⊢
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (params.resolution : ℝ))]
  nlinarith [mul_le_mul_of_nonneg_left hN (sq_nonneg (params.resolution : ℝ)),
    mul_le_mul_of_nonneg_right hcenter (norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) J y)),
    mul_le_mul_of_nonneg_right hI (norm_nonneg y)]

/-- Deterministic recovery by the exact integer algorithm. The centering error, spectral
residual and true-label margins are explicit; the distributional analysis proves these premises
with probability tending to one for fixed `p > q`. -/
theorem recoverPower_sample_eq_or_not_of_bounds (params : PowerParameters) (p q : I)
    (g : Fin n → Bool) (ω : Coins n)
    (hcenter : |(params.resolution : ℝ) ^ 2 * midpoint p q - params.center| ≤ 1)
    (r : ℝ) (hnoise : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (noise p q g ω)‖ ≤ r)
    (hDgap : 2 ≤ (params.resolution : ℝ) * gap p q)
    (hsize : 64 * ((params.resolution : ℝ) ^ 2 * r + n +
      (params.resolution : ℝ) ^ 2) ^ 2 ≤
        gap p q * ((params.resolution : ℝ) * n) ^ 2)
    (hmargin : ∀ i, gap p q * n / 2 <
      signVal (g i) * ∑ j, shiftedCenteredAdjacency p q (sample ω) i j * signVal (g j)) :
    recoverPower params (sample ω) = g ∨ recoverPower params (sample ω) = fun i => !g i := by
  let S : ℝ := (params.resolution : ℝ) ^ 2
  let k : ℕ := params.resolution * n
  let R : ℝ := S * r + n + S
  let a : ℝ := S * gap p q * n
  let v := NormedSpace.normalize (signWord g)
  let M := integerMatrix params (sample ω)
  have hr : 0 ≤ r := (norm_nonneg _).trans hnoise
  have hD : 0 < params.resolution := Nat.pos_of_ne_zero fun h => by norm_num [h] at hDgap
  have hd : 0 < gap p q := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg _)
  have hd1 : gap p q ≤ 1 := by dsimp [gap]; linarith [p.property.2, q.property.1]
  have hmid : midpoint p q < 1 := by
    dsimp [Probability.StochasticBlockModel.midpoint, gap] at hd ⊢
    linarith [p.property.2]
  have hc : params.center ≤ params.resolution ^ 2 :=
    center_le_resolution_sq params hD hmid (by linarith [(abs_le.mp hcenter).1])
  have hS : 0 < S := by positivity
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
    have : 0 < S * r + S := by positivity
    simp only [h, Nat.cast_zero, add_zero, mul_zero, zero_pow two_ne_zero] at hsize
    nlinarith
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hk : 0 < k := Nat.mul_pos hD hn
  have hkR : (k : ℝ) = params.resolution * n := Nat.cast_mul _ _
  have hbound : 64 * R ^ 2 ≤ gap p q * (k : ℝ) ^ 2 := by simpa only [hkR] using hsize
  have hReighth : R ≤ (k : ℝ) / 8 :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp (by
      nlinarith only [hbound, mul_le_mul_of_nonneg_right hd1 (sq_nonneg (k : ℝ))])
  have hsignalSize : 2 * (k : ℝ) ≤ a := by
    have h := mul_le_mul_of_nonneg_right hDgap (by positivity : 0 ≤ (params.resolution : ℝ) * n)
    dsimp only [a, S]
    nlinarith only [h, hkR]
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (M.map (Int.castRingHom ℝ))
  have hv : ‖v‖ = 1 := norm_normalize_signWord g
  have hresidual (y : EuclideanSpace ℝ (Fin n)) :
      ‖T y - (a * inner ℝ v y) • v‖ ≤ R * ‖y‖ :=
    integerMatrix_residual_le params p q g ω hn hc hcenter hnoise y
  have hgain : 2 * ((k : ℝ) ^ 2 / 4) ≤ ‖T v‖ ^ 2 := by
    have hsig : ‖T v - a • v‖ ≤ R := by
      simpa only [real_inner_self_eq_norm_sq, hv, one_pow, mul_one] using hresidual v
    have htri := norm_sub_norm_le (a • v) (T v)
    rw [norm_smul_of_nonneg (by positivity : 0 ≤ a), hv, mul_one, norm_sub_rev] at htri
    nlinarith [sq_nonneg (‖T v‖ - k)]
  have hM : (M.map (Int.castRingHom ℝ)).IsHermitian :=
    Matrix.IsHermitian.ext fun i j => by
      simp [M, integerMatrix, Matrix.map_apply, eq_comm, (sample ω).adj_comm]
  obtain ⟨s, hs, hclose⟩ := IntegerPower.recoveredVector_alignment M hk hM hv hgain hresidual
  obtain ⟨g', hg', herr⟩ := exists_eq_or_not_hammingDist_signRound_le g _ hs (hclose.trans (by
    rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith only [hbound] : 8 * (R / (k : ℝ)) ^ 2 ≤ gap p q / 8))
  simp only [signRound_normalize, Fintype.card_fin] at herr
  refine cleanup_eq_or_not_of_margin hg'
    (fun i j => abs_integerMatrix_le params (sample ω) hc i j) fun i => ?_
  have he := (abs_le.mp (abs_integerMatrix_margin_sub_le params p q (sample ω) g hcenter i)).1
  have ht := mul_lt_mul_of_pos_left (hmargin i) hS
  have hcost := mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ 2 * S)
  have hSr : 0 ≤ S * r := by positivity
  dsimp only [M, S, R, a, k, powerLabels] at he ht hcost hReighth hsignalSize hSr ⊢
  nlinarith only [he, ht, hcost, hReighth, hsignalSize, hSr]

end Cslib.Algorithms.CommunityDetection
