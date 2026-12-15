/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierOrder
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierIsomorphism
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierProductPrice

/-!
# Adding and deleting suppliers

At nonnegative rates, adding zero subspaces in extra parties leaves the exterior value unchanged.
Identify the original ambient space with its direct sum with the zero space and use
the direct-sum rule. Enlarging these subspaces gives monotonicity under arbitrary additions.

## Main results

* `supplierExteriorValue_finrank_zero` and `finiteSupplierExteriorValue_finrank_zero`
  give zero value for a zero-dimensional target.
* `finiteSupplierExteriorValue_map` proves invariance under a linear equivalence.
* `finiteSupplierExteriorValue_add_zero` permits extra zero suppliers.
* `finiteSupplierExteriorValue_mono` and `finiteSupplierExteriorValue_le_add` bound the
  value after enlarging or appending suppliers.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 8, Exterior price rules][OpenAI2026HamiltonianPermanent]
-/

public section

open Module Finset

namespace Cslib.PartyTensor
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E] {n : ℕ}

/-- The exterior value is zero when the target has dimension zero. All sector degrees and
logarithmic prices vanish, including for the empty family. -/
theorem supplierExteriorValue_finrank_zero (A : Fin n → Submodule K E) (F : SpectralPoint K (Fin n))
    (r : ℝ) (θ : Fin n → ℝ) (hE : finrank K E = 0) :
    supplierExteriorValue A F r θ = 0 := by
  have hs (w : SupplierSectorIndex A) : w.score F r θ = 0 := by
    have hsum := w.sum_degree
    rw [hE, Nat.mul_zero] at hsum
    have hd (i : Fin n) : w.degree i = 0 := Nat.eq_zero_of_le_zero (hsum ▸
      (single_le_sum (f := w.degree) (fun j _ => Nat.zero_le _) (mem_univ i)))
    have hA (i : Fin n) : finrank K (A i) = 0 :=
      Nat.eq_zero_of_le_zero ((A i).finrank_le.trans_eq hE)
    have hlog : Real.log (F w.tensor) = 0 :=
      le_antisymm (by simpa [hA] using (w.price_bounds F).2) (Real.log_nonneg (w.price_bounds F).1)
    simp [SupplierSectorIndex.score, hd, hlog]
  cases isEmpty_or_nonempty (SupplierSectorIndex A) <;>
    simp [supplierExteriorValue, hs, Real.sSup_empty]

/-- A finite family of suppliers in a zero-dimensional target has zero exterior value. -/
theorem finiteSupplierExteriorValue_finrank_zero {J : Type} [Fintype J] [DecidableEq J]
    (A : J → Submodule K E) (F : SpectralPoint K J) (r : ℝ)
    (θ : J → ℝ) (hE : finrank K E = 0) : finiteSupplierExteriorValue A F r θ = 0 :=
  supplierExteriorValue_finrank_zero _ _ r _ hE

/-- A linear change of target coordinates preserves the exterior value for an arbitrary finite
supplier family. -/
theorem finiteSupplierExteriorValue_map {H : Type*} {J : Type} [AddCommGroup H] [Module K H]
    [FiniteDimensional K H] [Fintype J] [DecidableEq J] (e : E ≃ₗ[K] H) (A : J → Submodule K E)
    (F : SpectralPoint K J) (r : ℝ) (θ : J → ℝ) :
    finiteSupplierExteriorValue (fun i => (A i).map e.toLinearMap) F r θ =
      finiteSupplierExteriorValue A F r θ :=
  supplierExteriorValue_map e (A ∘ (Fintype.equivFin J).symm) _ r _

/-- Appending any finite family of zero suppliers preserves the exterior value of a spanning
family at nonnegative rates, with arbitrary biases on the appended suppliers. -/
theorem finiteSupplierExteriorValue_add_zero {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (A : I → Submodule K E) (F : SpectralPoint K (I ⊕ J))
    {r : ℝ} (hr : 0 ≤ r) (θ : I ⊕ J → ℝ)
    (hA : ⨆ i, A i = ⊤) :
    finiteSupplierExteriorValue (Sum.elim A (fun _ : J => ⊥)) F r θ =
      finiteSupplierExteriorValue A (F.pull Sum.inl) r (θ ∘ Sum.inl) := by
  let Z := Fin 0 → K
  let B : J → Submodule K Z := fun _ => ⊥
  let D := Sum.elim (fun i => (A i).map (LinearMap.inl K E Z))
    (fun j => (B j).map (LinearMap.inr K E Z))
  let e : (E × Z) ≃ₗ[K] E := LinearEquiv.prodUnique
  have hz : finrank K Z = 0 := by simp [Z]
  have hB : ⨆ j, B j = ⊤ := Subsingleton.elim _ _
  have hD : (fun i => (D i).map e.toLinearMap) = Sum.elim A (fun _ : J => ⊥) := by
    funext i
    cases i with
    | inl i =>
      change ((A i).map _).map e.toLinearMap = A i
      rw [← Submodule.map_comp]
      exact Submodule.map_id _
    | inr j => simp [D, B]
  have hZ : finiteSupplierExteriorValue B (F.pull Sum.inr) r (θ ∘ Sum.inr) = 0 :=
    finiteSupplierExteriorValue_finrank_zero B _ r _ hz
  rw [← hD, finiteSupplierExteriorValue_map e D F r θ,
    finiteSupplierExteriorValue_productSummands A B F hr θ hA hB, hZ, add_zero]

/-- Enlarging each supplied subspace preserves or increases the exterior value of a spanning
finite family at nonnegative rates. -/
theorem finiteSupplierExteriorValue_mono {I : Type} [Fintype I] [DecidableEq I]
    (A B : I → Submodule K E) (hAB : ∀ i, A i ≤ B i) (F : SpectralPoint K I)
    {r : ℝ} (hr : 0 ≤ r) (θ : I → ℝ) (hA : ⨆ i, A i = ⊤) :
    finiteSupplierExteriorValue A F r θ ≤ finiteSupplierExteriorValue B F r θ := by
  let e := (Fintype.equivFin I).symm
  have he : ⨆ i, (A ∘ e) i = ⊤ := (e.surjective.iSup_comp A).trans hA
  exact supplierExteriorValue_mono _ _ _ (fun i => hAB (e i)) he hr _

/-- Appending any finite family of suppliers preserves or increases the exterior value of a
spanning family at nonnegative rates. -/
theorem finiteSupplierExteriorValue_le_add {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (A : I → Submodule K E) (B : J → Submodule K E)
    (F : SpectralPoint K (I ⊕ J)) {r : ℝ} (hr : 0 ≤ r)
    (θ : I ⊕ J → ℝ) (hA : ⨆ i, A i = ⊤) :
    finiteSupplierExteriorValue A (F.pull Sum.inl) r (θ ∘ Sum.inl) ≤
      finiteSupplierExteriorValue (Sum.elim A B) F r θ := by
  rw [← finiteSupplierExteriorValue_add_zero A F hr θ hA]
  refine finiteSupplierExteriorValue_mono _ _ ?_ F hr θ ?_
  · rintro (i | j) <;> simp
  · simp [iSup_sum, hA]

end Cslib.PartyTensor
