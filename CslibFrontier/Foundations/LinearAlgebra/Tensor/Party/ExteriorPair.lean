/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierSector
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.WireExponent
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Perfect pairings as placed two-party tensors

A perfect pairing has the restriction class of the unit tensor in any two bases. For
complementary exterior powers of an `n`-dimensional space, the corresponding wire has
dimension `n.choose p`. The spectral value is this dimension raised to the wire exponent
between the two parties. This is the pairing step used in the exterior-power construction
of [OpenAI2026HamiltonianPermanent, Section 10.2].
-/

public section

open Module

namespace Cslib.PartyTensor

/-- A two-party multilinear form induced by a perfect pairing has the restriction class of
the unit tensor. The original two bases can have unrelated index types. -/
theorem multilinearTensor_equiv_unit_of_perfectPair {K : Type*} [CommSemiring K]
    {X : Fin 2 → Type*} [∀ i, AddCommMonoid (X i)] [∀ i, Module K (X i)]
    {α : Fin 2 → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (F : MultilinearMap (RingHom.id K) X K) (b : ∀ i, Basis (α i) K (X i))
    (D : X 0 →ₗ[K] X 1 →ₗ[K] K) [D.IsPerfPair] (h : ∀ x, F x = D (x 0) (x 1)) :
    AntisymmRel (· ≤ ·) (multilinearTensor F (fun i => b i))
      (unit K (Fin 2) (Fintype.card (α 1))) := by
  let n := Fintype.card (α 1)
  let c : Basis (Fin n) K (X 1) := (b 1).reindex (Fintype.equivFin _)
  let d : ∀ i, Basis (Fin n) K (X i) :=
    Fin.cases (c.dualBasis.map D.toPerfPair.symm) (fun i => Fin.cases c (fun j => j.elim0) i)
  have he : AntisymmRel (· ≤ ·) (multilinearTensor F (fun i => b i))
      (multilinearTensor F (fun i => d i)) :=
    ⟨multilinearTensor_le_basis F _ d, multilinearTensor_le_basis F _ b⟩
  apply he.trans
  apply antisymmRel_of_equiv (fun _ => Equiv.refl (Fin n))
  intro x
  change Fin 2 → Fin n at x
  change F (fun i => d i (x i)) = (unit K (Fin 2) n).entry x
  rw [h, unit_entry]
  change D ((c.dualBasis.map D.toPerfPair.symm) (x 0)) (c (x 1)) = _
  by_cases hx : x 0 = x 1 <;> simp [Fin.forall_fin_two, hx, Ne.symm]

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

private theorem project_wedge {a b d : ℕ} (h : a + b = d) (vol : ⋀[K]^d E ≃ₗ[K] K)
    (x : ⋀[K]^a E) (y : ⋀[K]^b E) :
    vol (DirectSum.decompose (fun j : ℕ => ⋀[K]^j E)
      ((x : ExteriorAlgebra K E) * (y : ExteriorAlgebra K E)) d) =
      ((exteriorPower.wedge K E a b).compr₂ (h ▸ vol)) x y := by
  subst d
  apply congrArg vol
  apply Subtype.ext
  exact DirectSum.decompose_of_mem_same _ (SetLike.mul_mem_graded x.property y.property)

/-- In two complementary degrees the general top-degree form is the wedge pairing
precomposed with the two supplied maps. -/
theorem exteriorSectorForm_two {X : Fin 2 → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]
    (A : ∀ i, X i →ₗ[K] E) (p : Fin 2 → ℕ) (vol : ⋀[K]^(finrank K E) E ≃ₗ[K] K)
    (h : p 0 + p 1 = finrank K E) (x : ∀ i, ⋀[K]^(p i) (X i)) :
    exteriorSectorForm A p vol x = exteriorPower.wedgePairing vol h
      (exteriorPower.map (p 0) (A 0) (x 0)) (exteriorPower.map (p 1) (A 1) (x 1)) := by
  change vol (DirectSum.decompose (fun j : ℕ => ⋀[K]^j E) (List.ofFn
    (fun i => (exteriorPower.map (p i) (A i) (x i) : ExteriorAlgebra K E))).prod _) = _
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Fin.succ_zero_eq_one]
  exact project_wedge h vol _ _

/-- In complementary degrees the full two-party sector is a wire of binomial dimension. -/
theorem exteriorSectorTensor_id_equiv_unit [FiniteDimensional K E] (p : Fin 2 → ℕ)
    (vol : ⋀[K]^(finrank K E) E ≃ₗ[K] K) (h : p 0 + p 1 = finrank K E) :
    AntisymmRel (· ≤ ·) (exteriorSectorTensor (fun _ : Fin 2 => LinearMap.id (R := K) (M := E))
      p vol) (unit K (Fin 2) ((finrank K E).choose (p 0))) := by
  have he := multilinearTensor_equiv_unit_of_perfectPair
    (exteriorSectorForm (fun _ : Fin 2 => LinearMap.id (R := K) (M := E)) p vol)
    (fun i => finBasis K (⋀[K]^(p i) E)) (exteriorPower.wedgePairing vol h) (fun x => by
      simp only [exteriorSectorForm_two _ _ _ h, exteriorPower.map_id, LinearMap.id_apply])
  rw [Fintype.card_fin, exteriorPower.finrank_eq,
    show p 1 = finrank K E - p 0 by omega, Nat.choose_symm (by omega)] at he
  exact he

/-- A spectral point evaluates the full complementary sector by its wire exponent. -/
theorem SpectralPoint.apply_wedgePairing {I : Type} [Fintype I] [DecidableEq I]
    (F : SpectralPoint K I) (y z : I) [FiniteDimensional K E] (p : Fin 2 → ℕ)
    (vol : ⋀[K]^(finrank K E) E ≃ₗ[K] K) (h : p 0 + p 1 = finrank K E) :
    F (push ![y, z] (exteriorSectorTensor (fun _ : Fin 2 => LinearMap.id (R := K) (M := E))
      p vol)) = ((finrank K E).choose (p 0) : ℝ) ^ F.wireExponent y z := by
  rw [F.congr ((exteriorSectorTensor_id_equiv_unit p vol h).image (monotone_push ![y, z]))]
  exact F.apply_wire y z (Nat.choose_pos (by omega))

end Cslib.PartyTensor
