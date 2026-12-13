/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.CommunityDetection.Algorithm
public import CslibFrontier.Probability.StochasticBlockModel.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer centering and row-margin transfer

The exactly represented matrix `B = D² A - c (J-I)` differs from `D²` times the ideal shifted
centered matrix by `(D² m-c) J + (c-D² p) I`, where `m=(p+q)/2`. Whenever `c` approximates `D² m`
within one, the change in every true-label row margin is at most `n+D²`, and when `0 < D` and
`m < 1` the bound `c ≤ D²` follows automatically. This deterministic comparison lets integer
arithmetic reuse the stochastic block model's row-margin concentration theorem without requiring
rational edge probabilities.
-/

public section

namespace Cslib.Algorithms.CommunityDetection

open Finset Matrix BitString Probability.StochasticBlockModel
open scoped unitInterval

variable {n : ℕ}

/-- Integer centering differs from the ideal shifted matrix by a constant rank-one matrix
and a scalar diagonal matrix. -/
theorem integerMatrix_cast_eq (params : PowerParameters) (p q : I)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (integerMatrix params G).map (Int.castRingHom ℝ) =
      (params.resolution : ℝ) ^ 2 • shiftedCenteredAdjacency p q G +
      ((params.resolution : ℝ) ^ 2 * midpoint p q - params.center) •
        Matrix.of (fun _ _ => (1 : ℝ)) +
      ((params.center : ℝ) - (params.resolution : ℝ) ^ 2 * p) • 1 := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [integerMatrix, shiftedCenteredAdjacency, centeredAdjacency, gap,
      Probability.StochasticBlockModel.midpoint]
    ring
  · by_cases ha : G.Adj i j <;>
      simp [integerMatrix, Matrix.map_apply, shiftedCenteredAdjacency, centeredAdjacency,
        SimpleGraph.adjMatrix, hij, ha, gap, Probability.StochasticBlockModel.midpoint] <;> ring

/-- When `0 < D` and `m < 1`, any centering integer satisfying `c ≤ D² m + 1`
automatically satisfies `c ≤ D²`. -/
theorem center_le_resolution_sq (params : PowerParameters)
    (hD : 0 < params.resolution) {m : ℝ} (hm : m < 1)
    (hcenter : (params.center : ℝ) ≤ (params.resolution : ℝ) ^ 2 * m + 1) :
    params.center ≤ params.resolution ^ 2 := by
  have hS : (0 : ℝ) < (params.resolution : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hD)
  have hlt : (params.center : ℝ) < (params.resolution : ℝ) ^ 2 + 1 := by
    linarith [mul_lt_of_lt_one_right hS hm]
  have hnat : params.center < params.resolution ^ 2 + 1 := by exact_mod_cast hlt
  omega

/-- Centering within the scaled probability interval bounds every integer matrix entry. -/
theorem abs_integerMatrix_le (params : PowerParameters)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : params.center ≤ params.resolution ^ 2) (i j : Fin n) :
    |((integerMatrix params G i j : ℤ) : ℝ)| ≤ (params.resolution : ℝ) ^ 2 := by
  have hc' : (params.center : ℝ) ≤ (params.resolution : ℝ) ^ 2 := by exact_mod_cast hc
  have hcz : (0 : ℝ) ≤ params.center := Nat.cast_nonneg _
  by_cases hij : i = j
  · simp [integerMatrix, hij]
  · by_cases ha : G.Adj i j
    · simp only [integerMatrix, hij, ite_false, ha, ite_true, Int.cast_sub, Int.cast_pow,
        Int.cast_natCast]
      rw [abs_of_nonneg (sub_nonneg.mpr hc')]
      linarith
    · simpa [integerMatrix, hij, ha] using hc'

/-- The diagonal correction between integer and ideal centering has magnitude at most `D²`. -/
theorem abs_diagonal_error_le (params : PowerParameters) (p : I)
    (hc : params.center ≤ params.resolution ^ 2) :
    |(params.center : ℝ) - (params.resolution : ℝ) ^ 2 * p| ≤
      (params.resolution : ℝ) ^ 2 := by
  have hc' : (params.center : ℝ) ≤ (params.resolution : ℝ) ^ 2 := by exact_mod_cast hc
  have hp0 := mul_nonneg (sq_nonneg (params.resolution : ℝ)) p.property.1
  have hp1 := mul_le_mul_of_nonneg_left p.property.2 (sq_nonneg (params.resolution : ℝ))
  have hcz : (0 : ℝ) ≤ params.center := Nat.cast_nonneg _
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Replacing exact real centering by an integer numerator changes every true-label row
margin by at most `n+D²`, for every graph and every labeling. -/
theorem abs_integerMatrix_margin_sub_le (params : PowerParameters) (p q : I)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (g : Fin n → Bool)
    (hcenter : |(params.resolution : ℝ) ^ 2 * midpoint p q - params.center| ≤ 1)
    (i : Fin n) :
    |signVal (g i) * ∑ j, (integerMatrix params G).map (Int.castRingHom ℝ) i j * signVal (g j) -
        (params.resolution : ℝ) ^ 2 *
          (signVal (g i) * ∑ j, shiftedCenteredAdjacency p q G i j * signVal (g j))| ≤
      (n : ℝ) + (params.resolution : ℝ) ^ 2 := by
  let S : ℝ := (params.resolution : ℝ) ^ 2
  let a : ℝ := S * midpoint p q - params.center
  let b : ℝ := (params.center : ℝ) - S * p
  have hrow := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ =>
    (M.mulVec fun j => signVal (g j)) i) (integerMatrix_cast_eq params p q G)
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at hrow
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul] at hrow
  have heq : signVal (g i) *
        ∑ j, (integerMatrix params G).map (Int.castRingHom ℝ) i j * signVal (g j) -
      S * (signVal (g i) * ∑ j, shiftedCenteredAdjacency p q G i j * signVal (g j)) =
        signVal (g i) * (a * ∑ j, signVal (g j)) + b := by
    calc
      _ = signVal (g i) * (a * ∑ j, signVal (g j)) + b * (signVal (g i) * signVal (g i)) := by
        rw [hrow]
        dsimp only [S, a, b]
        ring
      _ = _ := by rw [signVal_mul_self, mul_one]
  rw [heq]
  by_cases hc : params.center ≤ params.resolution ^ 2
  · have hsum : |∑ j : Fin n, signVal (g j)| ≤ (n : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (by simp)
    refine (abs_add_le _ _).trans (add_le_add ?_ (abs_diagonal_error_le params p hc))
    calc
      |signVal (g i) * (a * ∑ j, signVal (g j))| =
          |a| * |∑ j, signVal (g j)| := by simp only [abs_mul, abs_signVal, one_mul]
      _ ≤ 1 * |∑ j, signVal (g j)| := mul_le_mul_of_nonneg_right hcenter (abs_nonneg _)
      _ ≤ n := by simpa only [one_mul] using hsum
  · have hc_ge : (params.resolution : ℝ) ^ 2 + 1 ≤ (params.center : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (not_le.mp hc)
    have hpS : S * p ≤ S := mul_le_of_le_one_right (sq_nonneg _) p.property.2
    have hqS : S * q ≤ S := mul_le_of_le_one_right (sq_nonneg _) q.property.2
    have hmid : S * midpoint p q = (S * p + S * q) / 2 := by
      dsimp [Probability.StochasticBlockModel.midpoint]
      ring
    have hlo : -1 ≤ a := (abs_le.mp hcenter).1
    have ha : a = -1 := by linarith
    have hb : b = 1 := by linarith
    rw [ha, hb, ← Finset.add_sum_erase _ _ (mem_univ i)]
    have hsimp :
        signVal (g i) * (-1 * (signVal (g i) + ∑ j ∈ univ.erase i, signVal (g j))) + 1 =
          -(signVal (g i) * ∑ j ∈ univ.erase i, signVal (g j)) := by
      have hsq : signVal (g i) * signVal (g i) = 1 := signVal_mul_self (g i)
      linarith
    rw [hsimp, abs_neg, abs_mul, abs_signVal, one_mul]
    have hcard : ((univ.erase i).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ (univ.erase i)).trans (by simp)
    have hsum : |∑ j ∈ univ.erase i, signVal (g j)| ≤ ((univ.erase i).card : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (by simp)
    linarith [sq_nonneg (params.resolution : ℝ)]

end Cslib.Algorithms.CommunityDetection
