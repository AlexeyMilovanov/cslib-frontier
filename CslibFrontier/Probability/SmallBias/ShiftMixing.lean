/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.SmallBias.ViolaLowDegree
public import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Foundations.BooleanAnalysis.Influence
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Variance
import CslibFrontier.Foundations.Probability.FourierFooling
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.Ring

/-!
# Mixing of small-bias XOR sums under a uniform shift

Choose one entry independently and uniformly from each of several lists of bit strings.
For which shifts does the fraction of tuples whose shifted XOR lies in a fixed set differ
substantially from the density of that set? Counting tuples retains the multiplicity of
repeated entries and of collisions between sums.

Averaging a translated function multiplies each Fourier coefficient by the corresponding
bias. The variance therefore contracts by the square of the maximum nontrivial bias. For
independent lists the biases multiply. Applying the variance bound to an indicator gives a
density estimate for exceptional shifts, including the factor `p * (1 - p)` for a set of
density `p`. This is a direct application of the library's Fourier and small-bias results.

## Main results

* `Cslib.BitString.isSmallBias_xorDist` allows different bias bounds for the summands.
* `Cslib.BitString.IsSmallBias.expect_sq_shift_sub_le` bounds the mean square deviation
  for any real test on the cube.
* `Cslib.BitString.sq_mul_dens_bad_xor_shifts_le` bounds the density of exceptional shifts
  for a product of finite lists.
-/

public section

namespace Cslib.BitString

open Finset Cslib.Probability
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- The bias bound for an XOR of independent sources is the product of the individual
bounds. The empty XOR is constant and has bound one. -/
theorem isSmallBias_xorDist {X : Fin d → PMF (ι → Bool)} {ε : Fin d → ℝ}
    (hX : ∀ i, IsSmallBias (ε i) (X i)) :
    IsSmallBias (∏ i, ε i) (xorDist X) := by
  induction d with
  | zero =>
    rw [Fin.prod_univ_zero]
    exact isSmallBias_one _
  | succ d ih =>
    rw [Fin.prod_univ_succ, xorDist_succ, ← xorPMF_eq]
    exact isSmallBias_xorPMF (hX 0) (ih (X := fun i => X i.succ)
      (ε := fun i => ε i.succ) fun i => hX i.succ)

/-- Under a uniform shift, the mean square error of averaging `f` with an `ε`-biased source
is at most `ε²` times the uniform variance of `f`. -/
theorem IsSmallBias.expect_sq_shift_sub_le {X : PMF (ι → Bool)} {ε : ℝ} (hX : IsSmallBias ε X)
    (f : (ι → Bool) → ℝ) :
    (𝔼 u, (PMF.expect X (fun x => f (u + x)) - 𝔼 y, f y) ^ 2) ≤
      ε ^ 2 * 𝔼 u, (f u - 𝔼 y, f y) ^ 2 := by
  let g := fun u => PMF.expect X (fun x => f (u + x))
  have hcoeff (S : Finset ι) : fourierCoeff g S = bias X S * fourierCoeff f S := by
    rw [show g = fun u => ∑ x, (X x).toReal * f (u + x) from rfl,
      fourierCoeff_sum_mul (fun x => (X x).toReal) (fun x u => f (u + x))]
    simp only [fourierCoeff_comp_add, bias, sum_mul, mul_assoc]
  have hmean : (𝔼 u, g u) = 𝔼 u, f u := by
    simpa using hcoeff ∅
  change (𝔼 u, (g u - 𝔼 y, f y) ^ 2) ≤ _
  rw [← hmean, expect_sub_expect_sq_eq_sum_fourierCoeff_sq, hmean,
    expect_sub_expect_sq_eq_sum_fourierCoeff_sq, mul_sum]
  refine sum_le_sum fun S hS => ?_
  rw [hcoeff, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (sq_le_sq.mpr ((hX S (ne_empty_iff_nonempty.mp (mem_filter.mp hS).2)).trans
      (le_abs_self ε))) (sq_nonneg _)

/-- For each shift, take the fraction of independent index tuples whose shifted XOR lies
in `A`. The fraction of shifts for which this differs from the uniform density by at least
`δ` is bounded in terms of the list biases. Clearing the denominator allows `δ = 0`. -/
theorem sq_mul_dens_bad_xor_shifts_le {σ : Type*} [Fintype σ] [Nonempty σ]
    (g : Fin d → σ → ι → Bool) {ε : Fin d → ℝ}
    (hg : ∀ i, IsSmallBias (ε i) ((PMF.uniformOfFintype σ).map (g i)))
    (A : Finset (ι → Bool)) {δ : ℝ} (hδ : 0 ≤ δ) :
    δ ^ 2 * (dens {u : ι → Bool |
        δ ≤ |(dens {s : Fin d → σ | u + ∑ i, g i (s i) ∈ A} : ℝ) - A.dens|} : ℝ) ≤
      (∏ i, ε i) ^ 2 * ((A.dens : ℝ) * (1 - A.dens)) := by
  have hb := isSmallBias_xorDist hg
  rw [← map_sum_uniformOfFintype_eq_xorDist g] at hb
  have h := hb.expect_sq_shift_sub_le (fun x => if x ∈ A then 1 else 0)
  rw [Fintype.expect_sub_expect_sq (fun x => if x ∈ A then 1 else 0),
    Fintype.expect_boole_mem_sq, Fintype.expect_boole_mem] at h
  simp only [PMF.expect, PMF.sum_uniformOfFintype_map_mul, Fintype.expect_boole] at h
  rw [show (A.dens : ℝ) * (1 - A.dens) = A.dens - (A.dens : ℝ) ^ 2 by ring]
  refine le_trans ?_ h
  let err := fun u : ι → Bool => (dens {s : Fin d → σ | u + ∑ i, g i (s i) ∈ A} : ℝ) - A.dens
  have heq : univ.filter (fun u => δ ≤ |err u|) = univ.filter (fun u => δ ^ 2 ≤ err u ^ 2) := by
    ext u
    simp [sq_le_sq, abs_of_nonneg hδ]
  rw [heq]
  exact Fintype.mul_dens_filter_le_expect (fun u => sq_nonneg (err u)) (δ ^ 2)

end Cslib.BitString
