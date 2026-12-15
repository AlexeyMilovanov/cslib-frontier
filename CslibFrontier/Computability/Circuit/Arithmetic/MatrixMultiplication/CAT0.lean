/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.StrassenRank
public import CslibFrontier.Foundations.Geometry.CAT0.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Exact
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Perimeter
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Curvature.Curvature

/-!
# A complete CAT(0) space attaining the matrix multiplication exponent

This is an original deduction from the maximum perimeter formula and the price-preserving
realization of a finite spectral point. Pairwise distances give the perimeter, but alone
they do not specify the shared-label rate used to normalize it. The simultaneous realization
preserves in particular the price of the binary diagonal.

The spaces carry a compatible spectral system over the given field. The theorem makes
no assertion about arbitrary CAT(0) metrics or the numerical value of the exponent.
-/

public section

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

open Cslib.CAT0 PartyTensor

/-- The division-free matrix multiplication exponent is the greatest perimeter of three
sites with unit shared-bit rate in a complete CAT(0) spectral space over the field. -/
theorem isGreatest_cat0_perimeter (K : Type) [Field K] :
    IsGreatest {r : ℝ | ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteCAT0Space X)
      (_ : DecidableEq X) (S : SpectralSpace K X) (z : Fin 3 → X),
      S.delta (Finset.univ.image z) = 1 ∧
      dist (z 0) (z 2) + dist (z 0) (z 1) + dist (z 1) (z 2) = r} (omega K) := by
  constructor
  · obtain ⟨F, hF⟩ := (isGreatest_perimeter K).1
    have h : (unit K (Fin 3) 2).entry (fun _ => (0 : Fin 2)) ≠ 0 := by
      rw [unit_entry_of fun _ _ => rfl]
      exact one_ne_zero
    obtain ⟨X, m, hX, e, S, z, hd, hp⟩ :=
      Separation.Curvature.exists_completeCAT0Space_of_spectralPoint F.toSpectralPoint
    specialize hp _ _ h
    refine ⟨X, m, hX, e, S, z, ?_, by simpa only [hd] using hF⟩
    rw [S.price_unit_two, F.toSpectralPoint_apply, F.map_unit] at hp
    apply mul_right_cancel₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    simpa using hp
  · rintro _ ⟨X, m, hX, e, S, z, h, rfl⟩
    simpa only [h, mul_one] using perimeter_le_omega_mul_delta S z

/-- Complete CAT(0) spectral spaces give an exact geometric criterion for the uniform
nonscalar multiplication bound. One triangle works simultaneously at all positive sizes. -/
theorem nonscalarMulCost_bound_iff_exists_cat0_triangle (K : Type) [Field K] (τ : ℝ) :
    (∀ n : ℕ, 1 ≤ n → ∀ C : Circuit (arithSignature K) (n * n + n * n) (n * n),
      ComputesMatMul K C → (n : ℝ) ^ τ ≤ 2 * (C.nonscalarMulCost : ℝ)) ↔
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteCAT0Space X)
      (_ : DecidableEq X) (S : SpectralSpace K X) (z : Fin 3 → X),
      S.delta (Finset.univ.image z) = 1 ∧
      τ ≤ dist (z 0) (z 2) + dist (z 0) (z 1) + dist (z 1) (z 2) := by
  rw [← le_omega_iff_forall_nonscalarMulCost]
  obtain ⟨⟨X, m, hX, e, S, z, h, he⟩, upper⟩ := isGreatest_cat0_perimeter K
  refine ⟨fun hτ => ⟨X, m, hX, e, S, z, h, hτ.trans_eq he.symm⟩, ?_⟩
  rintro ⟨Y, g, hY, d, Q, w, hw, ht⟩
  exact ht.trans (upper ⟨Y, g, hY, d, Q, w, hw, rfl⟩)

end Cslib.Circuits.Arithmetic.MatrixMultiplication
