/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# Three-Point Quadratic Vanishing over Commutative Rings

A quadratic expression `a₀ + a₁ * x + a₂ * x ^ 2` over any commutative ring that vanishes at three
points with pairwise invertible differences has all three coefficients equal to zero.

## Main results

* `Cslib.quad_zero_of_three_unit_diff`: three-point quadratic vanishing under pairwise
  unit-difference hypotheses over any `[CommRing R]`.
-/

public section

namespace Cslib

/-- Over any commutative ring, a quadratic polynomial `a₀ + a₁ x + a₂ x²` vanishing at three
points with pairwise invertible differences is identically zero. -/
theorem quad_zero_of_three_unit_diff {R : Type*} [CommRing R] {a₀ a₁ a₂ x₀ x₁ x₂ : R}
    (hu10 : IsUnit (x₁ - x₀)) (hu20 : IsUnit (x₂ - x₀)) (hu21 : IsUnit (x₂ - x₁))
    (h0 : a₀ + a₁ * x₀ + a₂ * x₀ ^ 2 = 0)
    (h1 : a₀ + a₁ * x₁ + a₂ * x₁ ^ 2 = 0)
    (h2 : a₀ + a₁ * x₂ + a₂ * x₂ ^ 2 = 0) :
    a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 := by
  have hl1 : a₁ + a₂ * (x₁ + x₀) = 0 := hu10.mul_right_eq_zero.mp <| by
    calc (x₁ - x₀) * (a₁ + a₂ * (x₁ + x₀))
        = (a₀ + a₁ * x₁ + a₂ * x₁ ^ 2) - (a₀ + a₁ * x₀ + a₂ * x₀ ^ 2) := by ring
      _ = 0 := by rw [h1, h0, sub_zero]
  have hl2 : a₁ + a₂ * (x₂ + x₀) = 0 := hu20.mul_right_eq_zero.mp <| by
    calc (x₂ - x₀) * (a₁ + a₂ * (x₂ + x₀))
        = (a₀ + a₁ * x₂ + a₂ * x₂ ^ 2) - (a₀ + a₁ * x₀ + a₂ * x₀ ^ 2) := by ring
      _ = 0 := by rw [h2, h0, sub_zero]
  have ha₂ : a₂ = 0 := hu21.mul_right_eq_zero.mp <| by
    calc (x₂ - x₁) * a₂ = (a₁ + a₂ * (x₂ + x₀)) - (a₁ + a₂ * (x₁ + x₀)) := by ring
      _ = 0 := by rw [hl2, hl1, sub_zero]
  have ha₁ : a₁ = 0 := by simpa only [ha₂, zero_mul, add_zero] using hl1
  exact ⟨by simpa only [ha₁, ha₂, zero_mul, add_zero] using h0, ha₁, ha₂⟩

end Cslib
