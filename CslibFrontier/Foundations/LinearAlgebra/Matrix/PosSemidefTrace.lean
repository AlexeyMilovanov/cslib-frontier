/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, traces of products of positive semidefinite matrices)

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.Order

/-!
# Traces of products of positive semidefinite matrices

The product of positive semidefinite matrices need not be positive semidefinite, but its trace
is nonnegative. Factor one matrix as `Cᴴ C` and rotate the trace to the positive sandwich `C A Cᴴ`.
For complex matrices, nonnegativity in `ComplexOrder` also asserts that the imaginary part is zero.

## Main results

* `Matrix.PosSemidef.trace_mul_nonneg`: the trace of a product of positive semidefinite matrices
  is nonnegative, over either the real or the complex numbers.
* `Matrix.PosSemidef.re_trace_mul_nonneg`: real-part form `0 ≤ RCLike.re (A * B).trace`.
* `Matrix.PosSemidef.trace_mul_eq_zero_iff`: vanishing trace is equivalent to vanishing product.
* `Matrix.trace_mul_transpose_mul_eq_sum`: `tr(Θ vᵀ v)` equals the row-wise quadratic sum
  `∑ r, v r ⬝ᵥ Θ *ᵥ v r` over any commutative semiring.
* `Matrix.trace_mul_transpose_mul_eq_zero_iff`: definite `±Θ ≻ 0` non-vanishing of `tr(Θ vᵀ v)`.
* `Matrix.abs_trace_mul_transpose_mul_ge`: `τ * tr(vᵀ v) ≤ |tr(Θ vᵀ v)|` for `τ • 1 ≤ Θ` or
  `Θ ≤ -(τ • 1)`.
-/

public section

namespace Matrix.PosSemidef

open scoped MatrixOrder ComplexOrder

/-- The trace of the product of two positive semidefinite matrices is nonnegative. -/
theorem trace_mul_nonneg {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    {A B : Matrix ι ι 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  classical
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.star_eq_conjTranspose]
  exact (hA.mul_mul_conjTranspose_same C).trace_nonneg

/-- The real part of the trace of the product of two positive semidefinite matrices is
nonnegative. -/
theorem re_trace_mul_nonneg {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    {A B : Matrix ι ι 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ RCLike.re (A * B).trace :=
  (RCLike.nonneg_iff.mp (hA.trace_mul_nonneg hB)).1

/-- Two positive semidefinite matrices have zero product exactly when it has zero trace. -/
theorem trace_mul_eq_zero_iff {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    {A B : Matrix ι ι 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A * B).trace = 0 ↔ A * B = 0 := by
  classical
  refine ⟨fun h => ?_, fun h => by rw [h, Matrix.trace_zero]⟩
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  obtain ⟨D, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  simp only [Matrix.star_eq_conjTranspose] at h ⊢
  have ht : ((C * Dᴴ)ᴴ * (C * Dᴴ)).trace = (Cᴴ * C * (Dᴴ * D)).trace := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm D]
    simp only [Matrix.mul_assoc]
  have hz := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (ht.trans h)
  calc
    _ = Cᴴ * (C * Dᴴ) * D := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hz, Matrix.mul_zero, Matrix.zero_mul]

end Matrix.PosSemidef

namespace Matrix

open scoped MatrixOrder

/-- The trace `tr(Θ vᵀ v)` equals the sum of the quadratic forms `v_r ⬝ᵥ Θ *ᵥ v_r` over the rows
`r` of `v`. -/
theorem trace_mul_transpose_mul_eq_sum {ι κ R : Type*} [Fintype ι] [Fintype κ] [CommSemiring R]
    (Θ : Matrix κ κ R) (v : Matrix ι κ R) :
    (Θ * (vᵀ * v)).trace = ∑ r : ι, v r ⬝ᵥ Θ *ᵥ v r := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]

/-- Definite-`Θ` non-vanishing: if `Θ` is positive definite or negative definite, then
`tr(Θ vᵀ v) = 0 ↔ v = 0`. -/
theorem trace_mul_transpose_mul_eq_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Θ : Matrix κ κ ℝ} (hΘ : Θ.PosDef ∨ (-Θ).PosDef) (v : Matrix ι κ ℝ) :
    (Θ * (vᵀ * v)).trace = 0 ↔ v = 0 := by
  have hpos {M : Matrix κ κ ℝ} (hM : M.PosDef) (hz : (M * (vᵀ * v)).trace = 0) : v = 0 := by
    rw [trace_mul_transpose_mul_eq_sum] at hz
    have heach := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => by
      simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg (v r)).mp hz
    ext r c
    have hr : v r = 0 := by
      by_contra hne
      have hlt := hM.dotProduct_mulVec_pos hne
      simp only [star_trivial] at hlt
      exact hlt.ne' (heach r (Finset.mem_univ r))
    simp only [hr, Pi.zero_apply, Matrix.zero_apply]
  refine ⟨fun hz => hΘ.elim (hpos · hz)
    (hpos · (by rw [Matrix.neg_mul, Matrix.trace_neg, hz, neg_zero])), fun hv => by
      simp only [hv, Matrix.transpose_zero, Matrix.mul_zero, Matrix.trace_zero]⟩

/-- Quantitative definite lower bound: if `τ • 1 ≤ Θ` or `Θ ≤ -(τ • 1)`, then
`τ * tr(vᵀ v) ≤ |tr(Θ vᵀ v)|`. -/
theorem abs_trace_mul_transpose_mul_ge {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {Θ : Matrix κ κ ℝ} {τ : ℝ}
    (hΘ : τ • (1 : Matrix κ κ ℝ) ≤ Θ ∨ Θ ≤ -(τ • (1 : Matrix κ κ ℝ))) (v : Matrix ι κ ℝ) :
    τ * (vᵀ * v).trace ≤ |(Θ * (vᵀ * v)).trace| := by
  have hrow_ge {M : Matrix κ κ ℝ} (hM : τ • (1 : Matrix κ κ ℝ) ≤ M) :
      τ * (vᵀ * v).trace ≤ (M * (vᵀ * v)).trace := by
    have hdiff : (M - τ • (1 : Matrix κ κ ℝ)).PosSemidef := Matrix.le_iff.mp hM
    have hnn : 0 ≤ ((M - τ • (1 : Matrix κ κ ℝ)) * (vᵀ * v)).trace := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hdiff.trace_mul_nonneg (Matrix.posSemidef_conjTranspose_mul_self v)
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul] at hnn
    exact sub_nonneg.mp hnn
  rcases hΘ with hpos | hneg
  · exact (hrow_ge hpos).trans (le_abs_self _)
  · have hneg' : τ • (1 : Matrix κ κ ℝ) ≤ -Θ := by
      rw [Matrix.le_iff] at hneg ⊢
      simpa only [sub_neg_eq_add, neg_sub_left, add_comm] using hneg
    have h := hrow_ge hneg'
    rw [Matrix.neg_mul, Matrix.trace_neg] at h
    exact h.trans (neg_le_abs _)

end Matrix
