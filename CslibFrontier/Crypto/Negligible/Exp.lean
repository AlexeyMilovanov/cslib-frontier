/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Negligible
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Tactic.Negligible

/-!
# Exponential Negligibility Bounds

Superpolynomial decay in `k : ℕ` for coerced real exponential functions
`Real.toNNReal (c * Real.exp (-(k : ℝ) / a))` when `0 < a`.

## Main results

* `Cslib.Crypto.negligible_toNNReal_mul_exp_neg_div`: `Real.toNNReal (c * Real.exp (-k / a))`
  is negligible in `k` for every `c : ℝ` and `0 < a`.
-/

public section

namespace Cslib.Crypto

open scoped NNReal

/-- Real exponential decay `c * Real.exp (-(k : ℝ) / a)` coerced to `ℝ≥0` is negligible in
`k : ℕ` for every `c : ℝ` and positive scale `a > 0`. -/
theorem negligible_toNNReal_mul_exp_neg_div (c : ℝ) {a : ℝ} (ha : 0 < a) :
    Negligible fun k : ℕ => Real.toNNReal (c * Real.exp (-(k : ℝ) / a)) := by
  have hr : Real.exp (-1 / a) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) ha)
  have hgeo : Negligible fun k : ℕ => (Real.toNNReal (Real.exp (-1 / a))) ^ k :=
    negligible_geometric (Real.toNNReal_lt_one.mpr hr)
  have hle : ∀ k : ℕ, Real.toNNReal (c * Real.exp (-(k : ℝ) / a)) ≤
      Real.toNNReal c * (Real.toNNReal (Real.exp (-1 / a))) ^ k := fun k => by
    rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_mul, NNReal.coe_pow,
      Real.coe_toNNReal _ (Real.exp_pos _).le, Real.coe_toNNReal']
    have hk : Real.exp (-(k : ℝ) / a) = Real.exp (-1 / a) ^ k := by
      rw [← Real.exp_natCast_mul]
      ring_nf
    rw [hk]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  negligible using hle

end Cslib.Crypto
