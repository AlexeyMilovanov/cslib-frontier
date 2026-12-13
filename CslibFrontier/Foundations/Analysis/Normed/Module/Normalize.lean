/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Normed/Module/Normalize.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Norm bounds for normalized vectors

Basic norm estimates for `NormedSpace.normalize` that hold unconditionally, including at `0`
where `NormedSpace.normalize 0 = 0` and division by `0` gives `0`.

## Main results

* `NormedSpace.norm_normalize_le_one`: normalization maps into the closed unit ball.
* `NormedSpace.norm_sub_normalize_le`: compare `f (normalize v)` to `normalize u` via
  `‖f v - u‖ / ‖v‖` and the norm ratio error `|‖u‖ / ‖v‖ - 1|`.
-/

public section

namespace NormedSpace

/-- Normalization maps the space into the closed unit ball. -/
theorem norm_normalize_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : ‖NormedSpace.normalize v‖ ≤ 1 := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [NormedSpace.norm_normalize hv]

/-- Applying a real-linear map to a normalized vector approximates another normalized vector
in terms of the unnormalized residual divided by `‖v‖` and the relative norm error
`|‖u‖ / ‖v‖ - 1|`. Holds unconditionally, including at `v = 0` (`normalize 0 = 0`, `x / 0 = 0`). -/
theorem norm_sub_normalize_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E →ₗ[ℝ] E) (v u : E) :
    ‖f (NormedSpace.normalize v) - NormedSpace.normalize u‖ ≤
      ‖f v - u‖ / ‖v‖ + |‖u‖ / ‖v‖ - 1| := by
  let c := ‖v‖⁻¹
  have hdiff : f (NormedSpace.normalize v) - c • u = c • (f v - u) := by
    rw [NormedSpace.normalize, map_smul, smul_sub]
  have hscale : c • u = (‖u‖ / ‖v‖) • NormedSpace.normalize u := by
    rw [div_eq_mul_inv, mul_comm, ← smul_smul, NormedSpace.norm_smul_normalize]
  have hrem : c • u - NormedSpace.normalize u = (‖u‖ / ‖v‖ - 1) • NormedSpace.normalize u := by
    rw [sub_smul, one_smul, hscale]
  have h := norm_sub_le (f (NormedSpace.normalize v) - c • u) (NormedSpace.normalize u - c • u)
  have hc : 0 ≤ c := inv_nonneg.mpr (norm_nonneg _)
  rw [sub_sub_sub_cancel_right, hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc,
    norm_sub_rev (NormedSpace.normalize u), hrem, norm_smul, Real.norm_eq_abs] at h
  exact h.trans (by
    rw [div_eq_inv_mul ‖f v - u‖]
    exact add_le_add le_rfl
      (mul_le_of_le_one_right (abs_nonneg _) (NormedSpace.norm_normalize_le_one u)))

end NormedSpace
