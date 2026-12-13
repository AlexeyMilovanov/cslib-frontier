/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
import CslibFrontier.Foundations.Geometry.CAT0.Geodesic

/-!
# Spare Hilbert coordinates for the diagonal-price estimate

A complete CAT(0) space supplies unit-speed segments. Its product with the real
sequence space `ℓ²` supplies all finite-dimensional orthogonal directions used in
the diagonal price bound [OpenAI2026HamiltonianPermanent, Lemma 2.2].

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Lemma 2.2][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.DiagonalRate

/-- The real sequence Hilbert space used as the spare coordinates. -/
abbrev SpareHilbert := lp (fun _ : ℕ => ℝ) 2

/-- Each finite-dimensional real Euclidean space embeds linearly and isometrically into ℓ². -/
theorem exists_euclidean_spare (k : ℕ) :
    Nonempty (EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] SpareHilbert) := by
  classical
  let B : HilbertBasis ℕ ℝ SpareHilbert := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  let U := OrthonormalBasis.span B.orthonormal (Finset.range k)
  let e : ↥(Finset.range k) ≃ Fin k := Finset.equivFinOfCardEq (Finset.card_range k)
  exact ⟨(Submodule.subtypeₗᵢ _).comp (U.reindex e).repr.symm.toLinearIsometry⟩

/-- Arclength parameterization of the segment between two points of a complete CAT(0) space. -/
theorem exists_arclength {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y] (a b : Y) :
    ∃ γ : ℝ → Y, γ 0 = a ∧ γ (dist a b) = b ∧
      ∀ s ∈ Set.Icc 0 (dist a b), ∀ t ∈ Set.Icc 0 (dist a b), dist (γ s) (γ t) = |s - t| := by
  refine ⟨CAT0.ray a b, CAT0.ray_zero a b, CAT0.ray_dist a b, ?_⟩
  intro s hs t ht
  rcases le_total s t with h | h
  · rw [CAT0.dist_ray_ray_self a b hs.1 h ht.2, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  · rw [dist_comm, CAT0.dist_ray_ray_self a b ht.1 h hs.2, abs_of_nonneg (sub_nonneg.mpr h)]

end Cslib.DiagonalRate
