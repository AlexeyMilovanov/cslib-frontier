/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Christian Reitwiessner
-/

module
-- upstream: candidate (Mathlib, Mathlib/Topology/Algebra/InfiniteSum/ENNReal.lean)

public import CslibFrontier.Init
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Infinite sums in `ℝ≥0∞`

Provides helper identities for `ℝ≥0∞`-valued `tsum`:

* monotone convergence (`ENNReal.tsum_iSup_of_monotone`), commuting `tsum` with the supremum of a
  monotone sequence of `ℝ≥0∞`-valued functions;
* the Cauchy product formula (`ENNReal.tsum_mul_tsum_eq_tsum_sum_range`), requiring no summability
  side conditions in `ℝ≥0∞`.

## Main results

* `ENNReal.tsum_iSup_of_monotone`: the exchange of `tsum` and a monotone `iSup`.
* `ENNReal.tsum_mul_tsum_eq_tsum_sum_range`: the Cauchy product formula in `ℝ≥0∞`.
-/

public section

open scoped ENNReal

namespace ENNReal

/-- Monotone convergence for `ℝ≥0∞`-valued sums: `tsum` commutes with a monotone `iSup`. -/
theorem tsum_iSup_of_monotone {α : Type*} {f : ℕ → α → ℝ≥0∞}
    (hf : ∀ a, Monotone fun n => f n a) :
    (∑' a, ⨆ n, f n a) = ⨆ n, ∑' a, f n a := by
  rw [tsum_eq_iSup_sum]
  simp_rw [finsetSum_iSup_of_monotone hf]
  rw [iSup_comm]
  simp_rw [← tsum_eq_iSup_sum]

/-- The Cauchy product formula in `ℝ≥0∞`, where every family is summable. -/
theorem tsum_mul_tsum_eq_tsum_sum_range (f g : ℕ → ℝ≥0∞) :
    (∑' n, f n) * ∑' n, g n = ∑' n, ∑ k ∈ Finset.range (n + 1), f k * g (n - k) := by
  simp_rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun k l => f k * g l,
    ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [← tsum_prod' (f := fun p : ℕ × ℕ => f p.1 * g p.2),
    ← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq, tsum_sigma']
  exact tsum_congr fun _ => Finset.tsum_subtype _ fun ij : ℕ × ℕ => f ij.1 * g ij.2

end ENNReal
