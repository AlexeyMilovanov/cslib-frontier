/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.Geodesic

/-!
# Inductive means in CAT(0) spaces

The *inductive mean* of points `x₀, x₁, …` of a complete CAT(0) space moves from the previous mean
towards the next point by the fraction `1 / (k + 1)`: `S₀ = x₀`,
`S_k = geod S_{k-1} x_k (1 / (k + 1))` (`Cslib.CAT0.imean`). By convexity of the distance along
geodesics (`Cslib.CAT0.dist_geod_geod_le_add`), inductive means of two sequences are at most the
mean distance of the terms apart (`Cslib.CAT0.dist_imean_le`); by the inequality of Bruhat and Tits,
the squared distance from any point to the inductive mean is at most the mean squared distance to
the terms (`Cslib.CAT0.dist_imean_sq_le`). These replace the barycenter in the smoothing step of
[OpenAI2026HamiltonianPermanent, proof of Lemma 6.3], where the unsquared contraction is needed.

## Main definitions

* `Cslib.CAT0.imean`.

## Main results

* `Cslib.CAT0.dist_geod_geod_le_add`, `Cslib.CAT0.dist_imean_le`, `Cslib.CAT0.dist_imean_sq_le`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 6.3
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.CAT0

variable {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y]

/-- Reversing a geodesic. -/
private theorem geod_symm (a b : Y) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    geod a b t = geod b a (1 - t) := by
  refine eq_geod_of_dist (by linarith) (by linarith) ?_ ?_
  · rw [dist_comm, dist_geod_right a b h0 h1, dist_comm]
  · rw [dist_comm, dist_geod_left a b h0 h1, dist_comm]; ring

/-- **Busemann convexity**: `|geod a b t, geod a' b' t| ≤ (1 - t) |a a'| + t |b b'|`. -/
theorem dist_geod_geod_le_add (a b a' b' : Y) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    dist (geod a b t) (geod a' b' t) ≤ (1 - t) * dist a a' + t * dist b b' := by
  have e1 := dist_geod_geod_le a b b' h0 h1
  have e2 : dist (geod a b' t) (geod a' b' t) ≤ (1 - t) * dist a a' := by
    rw [geod_symm a b' h0 h1, geod_symm a' b' h0 h1]
    exact dist_geod_geod_le b' a a' (by linarith) (by linarith)
  linarith [dist_triangle (geod a b t) (geod a b' t) (geod a' b' t)]

/-- The inductive mean of the first `k + 1` terms of a sequence. -/
@[expose] noncomputable def imean (x : ℕ → Y) : ℕ → Y
  | 0 => x 0
  | k + 1 => geod (imean x k) (x (k + 1)) (1 / ((k : ℝ) + 2))

private theorem le_running_average (a f : ℕ → ℝ) (h0 : a 0 = f 0)
    (step : ∀ k : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t = 1 / (k + 2 : ℝ) →
      a (k + 1) ≤ (1 - t) * a k + t * f (k + 1)) (k : ℕ) :
    a k ≤ (∑ j ∈ range (k + 1), f j) / ((k : ℝ) + 1) := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    have ht : 1 / ((k : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    refine (step k _ (by positivity) ht rfl).trans ?_
    refine (add_le_add_left (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr ht)) _).trans ?_
    rw [sum_range_succ _ (k + 1)]
    push_cast
    exact le_of_eq (by field_simp; ring)

/-- The distance between inductive means is bounded by the mean distance. -/
theorem dist_imean_le (x y : ℕ → Y) :
    ∀ k : ℕ, dist (imean x k) (imean y k) ≤
      (∑ j ∈ range (k + 1), dist (x j) (y j)) / ((k : ℝ) + 1) := by
  refine le_running_average (fun i => dist (imean x i) (imean y i))
    (fun i => dist (x i) (y i)) rfl ?_
  rintro k t h₀ h₁ rfl
  exact dist_geod_geod_le_add _ _ _ _ h₀ h₁

/-- Squared distance to an inductive mean is bounded by the mean squared distance. -/
theorem dist_imean_sq_le (x : ℕ → Y) (z : Y) :
    ∀ k : ℕ, dist z (imean x k) ^ 2 ≤ (∑ j ∈ range (k + 1), dist z (x j) ^ 2) / ((k : ℝ) + 1) := by
  refine le_running_average (fun i => dist z (imean x i) ^ 2) (fun i => dist z (x i) ^ 2) rfl ?_
  rintro k t h₀ h₁ rfl
  exact (isPointAt_geod (imean x k) (x (k + 1)) h₀ h₁ z).trans
    (sub_le_self _ (mul_nonneg (mul_nonneg h₀ (sub_nonneg.mpr h₁)) (sq_nonneg _)))

end Cslib.CAT0
