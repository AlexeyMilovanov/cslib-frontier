/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierSector
import Mathlib.LinearAlgebra.ExteriorAlgebra.Product

/-!
# Exterior sectors in complementary summands

The product volume evaluates an ordered wedge in complementary summands as the product
of its separate top-degree evaluations. Thus for a system obtained by concatenating two
supplier lists in a direct sum, every exterior sector form factors, at every degree.

`topFunctional` evaluates the selected degree. The volume `productVolume` factors on
homogeneous inputs by `topFunctional_product_homogeneous`, yielding
`exteriorSectorForm_productSummands` for the concatenation.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 8, Exterior price rules][OpenAI2026HamiltonianPermanent]
-/

public section

open Module TensorProduct

namespace Cslib.PartyTensor
variable {K : Type*} {E : Type*} {H : Type*} [Field K]
    [AddCommGroup E] [Module K E] [AddCommGroup H] [Module K H]

/-- Apply a volume form after projecting to degree `finrank K E`.
For infinite-dimensional spaces this selects degree zero. -/
@[expose] noncomputable def topFunctional (v : ⋀[K]^(finrank K E) E ≃ₗ[K] K) :
    ExteriorAlgebra K E →ₗ[K] K :=
  v.toLinearMap.comp ((DFinsupp.lapply _).comp
    (DirectSum.decomposeLinearEquiv (fun j : ℕ => ⋀[K]^j E)).toLinearMap)

/-- A top-degree vector is evaluated by the original volume form. -/
theorem topFunctional_coe (v : ⋀[K]^(finrank K E) E ≃ₗ[K] K) (a : ⋀[K]^(finrank K E) E) :
    topFunctional v a = v a := by
  apply congrArg v
  apply Subtype.ext
  exact DirectSum.decompose_of_mem_same (fun j : ℕ => ⋀[K]^j E) a.property

private noncomputable def productFunctional (v : ⋀[K]^(finrank K E) E ≃ₗ[K] K)
    (w : ⋀[K]^(finrank K H) H ≃ₗ[K] K) : ExteriorAlgebra K (E × H) →ₗ[K] K :=
  (TensorProduct.lift ((LinearMap.mul K K).compl₁₂ (topFunctional v) (topFunctional w))).comp
    ((GradedTensorProduct.of K (fun j : ℕ => ⋀[K]^j E)
      (fun j : ℕ => ⋀[K]^j H)).symm.toLinearMap.comp
      (ExteriorAlgebra.prodEquivTensor K E H).toLinearEquiv.toLinearMap)

private theorem productFunctional_apply (v : ⋀[K]^(finrank K E) E ≃ₗ[K] K)
    (w : ⋀[K]^(finrank K H) H ≃ₗ[K] K) (a : ExteriorAlgebra K E) (b : ExteriorAlgebra K H) :
    productFunctional v w (ExteriorAlgebra.map (LinearMap.inl K E H) a *
      ExteriorAlgebra.map (LinearMap.inr K E H) b) = topFunctional v a * topFunctional w b := by
  rw [← ExteriorAlgebra.prodEquivTensor_symm_tmul]
  simp only [productFunctional, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    AlgEquiv.toLinearEquiv_apply, AlgEquiv.apply_symm_apply, GradedTensorProduct.of_symm_of,
    TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply']

private theorem map_list_ofFn {Z : Type*} [AddCommGroup Z] [Module K Z] {l : ℕ}
    (g : Z →ₗ[K] E × H) (u : Fin l → ExteriorAlgebra K Z) :
    (List.ofFn fun i => ExteriorAlgebra.map g (u i)).prod =
      ExteriorAlgebra.map g (List.ofFn u).prod := by
  rw [map_list_prod, List.map_ofFn]
  rfl

variable [FiniteDimensional K E] [FiniteDimensional K H]

private theorem topProduct_mem (a : ⋀[K]^(finrank K E) E) (b : ⋀[K]^(finrank K H) H) :
    ExteriorAlgebra.map (LinearMap.inl K E H) a * ExteriorAlgebra.map (LinearMap.inr K E H) b ∈
      ⋀[K]^(finrank K (E × H)) (E × H) := by
  rw [Module.finrank_prod]
  simpa only [exteriorPower.coe_map] using SetLike.mul_mem_graded
    (exteriorPower.map (finrank K E) (LinearMap.inl K E H) a).property
    (exteriorPower.map (finrank K H) (LinearMap.inr K E H) b).property

/-- The product volume on a direct sum of target spaces, normalized by the ordered
wedge of a top vector in the first summand and one in the second. -/
noncomputable def productVolume (v : ⋀[K]^(finrank K E) E ≃ₗ[K] K)
    (w : ⋀[K]^(finrank K H) H ≃ₗ[K] K) : ⋀[K]^(finrank K (E × H)) (E × H) ≃ₗ[K] K := by
  let L := (productFunctional v w).comp (⋀[K]^(finrank K (E × H)) (E × H)).subtype
  have hs : Function.Surjective L := by
    intro k
    use ⟨_, topProduct_mem (v.symm k) (w.symm 1)⟩
    change productFunctional v w _ = _
    rw [Submodule.subtype_apply, productFunctional_apply, topFunctional_coe, topFunctional_coe]
    simp
  exact LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp : finrank K (⋀[K]^(finrank K (E × H)) (E × H)) = finrank K K)).mpr hs, hs⟩

private theorem productVolume_apply (v : ⋀[K]^(finrank K E) E ≃ₗ[K] K)
    (w : ⋀[K]^(finrank K H) H ≃ₗ[K] K) (a : ⋀[K]^(finrank K E) E) (b : ⋀[K]^(finrank K H) H) :
    productVolume v w ⟨_, topProduct_mem a b⟩ = v a * w b := by
  change productFunctional v w _ = _
  rw [Submodule.subtype_apply, productFunctional_apply, topFunctional_coe, topFunctional_coe]

omit [FiniteDimensional K E] in
private theorem topFunctional_eq_zero_of_degree_ne (v : ⋀[K]^(finrank K E) E ≃ₗ[K] K)
    {p : ℕ} (a : ⋀[K]^p E) (hp : p ≠ finrank K E) : topFunctional v a = 0 := by
  change v _ = 0
  rw [← map_zero v]
  apply congrArg v
  apply Subtype.ext
  exact DirectSum.decompose_of_mem_ne (fun j : ℕ => ⋀[K]^j E) a.property hp

private theorem homogeneous_zero_of_large_degree {p : ℕ} (a : ⋀[K]^p E) (hp : finrank K E < p) :
    a = 0 := by
  have hf : finrank K (⋀[K]^p E) = 0 := by simp [Nat.choose_eq_zero_of_lt hp]
  have := (Module.finrank_eq_zero_iff_of_free K _).mp hf
  exact Subsingleton.elim _ _

/-- Ordered wedges in complementary summands factor under the product volume, at all degrees. -/
theorem topFunctional_product_homogeneous (v : ⋀[K]^(finrank K E) E ≃ₗ[K] K)
    (w : ⋀[K]^(finrank K H) H ≃ₗ[K] K) {p q : ℕ} (a : ⋀[K]^p E) (b : ⋀[K]^q H) :
    topFunctional (productVolume v w) (ExteriorAlgebra.map (LinearMap.inl K E H) a *
      ExteriorAlgebra.map (LinearMap.inr K E H) b) = topFunctional v a * topFunctional w b := by
  have hmem : ExteriorAlgebra.map (LinearMap.inl K E H) a *
      ExteriorAlgebra.map (LinearMap.inr K E H) b ∈ ⋀[K]^(p + q) (E × H) := by
    simpa only [exteriorPower.coe_map] using SetLike.mul_mem_graded
      (exteriorPower.map p (LinearMap.inl K E H) a).property
      (exteriorPower.map q (LinearMap.inr K E H) b).property
  by_cases hp : p = finrank K E
  · by_cases hq : q = finrank K H
    · subst p q
      exact (topFunctional_coe _ ⟨_, topProduct_mem a b⟩).trans ((productVolume_apply v w a b).trans
        (congrArg₂ (· * ·) (topFunctional_coe v a).symm (topFunctional_coe w b).symm))
    · rw [topFunctional_eq_zero_of_degree_ne w b hq, mul_zero]
      apply topFunctional_eq_zero_of_degree_ne _ (⟨_, ?_⟩ : ⋀[K]^(p + q) (E × H))
      · rw [Module.finrank_prod, hp]
        omega
      · exact hmem
  rw [topFunctional_eq_zero_of_degree_ne v a hp, zero_mul]
  by_cases htot : p + q = finrank K (E × H)
  · rw [Module.finrank_prod] at htot
    rcases lt_or_gt_of_ne hp with h | h
    · rw [homogeneous_zero_of_large_degree b (by omega)]
      simp
    · rw [homogeneous_zero_of_large_degree a h]
      simp
  apply topFunctional_eq_zero_of_degree_ne _ (⟨_, ?_⟩ : ⋀[K]^(p + q) (E × H)) htot
  exact hmem

private theorem topFunctional_append {n m : ℕ} (v : ⋀[K]^(finrank K E) E ≃ₗ[K] K)
    (w : ⋀[K]^(finrank K H) H ≃ₗ[K] K) (p : Fin n → ℕ) (q : Fin m → ℕ)
    (x : ∀ i, ⋀[K]^(p i) E) (y : ∀ i, ⋀[K]^(q i) H) :
    topFunctional (productVolume v w) (List.ofFn (Fin.append
      (fun i => ExteriorAlgebra.map (LinearMap.inl K E H) (x i))
      (fun i => ExteriorAlgebra.map (LinearMap.inr K E H) (y i)))).prod =
      topFunctional v (List.ofFn (fun i => (x i : ExteriorAlgebra K E))).prod *
      topFunctional w (List.ofFn (fun i => (y i : ExteriorAlgebra K H))).prod := by
  rw [List.ofFn_fin_append, List.prod_append]
  rw [map_list_ofFn, map_list_ofFn]
  exact topFunctional_product_homogeneous v w
    ⟨_, SetLike.list_prod_ofFn_mem_graded (A := fun j : ℕ => ⋀[K]^j E) p _
      (fun i => (x i).property)⟩
    ⟨_, SetLike.list_prod_ofFn_mem_graded (A := fun j : ℕ => ⋀[K]^j H) q _
      (fun i => (y i).property)⟩

/-- A sector with its first suppliers in the left summand and its remaining suppliers in the
right summand factors into the two exterior forms, including sectors below or above top degree. -/
theorem exteriorSectorForm_productSummands {n m : ℕ} {Z : Fin (n + m) → Type*}
    [∀ i, AddCommGroup (Z i)] [∀ i, Module K (Z i)]
    (A : ∀ i : Fin n, Z (i.castAdd m) →ₗ[K] E) (B : ∀ i : Fin m, Z (i.natAdd n) →ₗ[K] H)
    (C : ∀ i, Z i →ₗ[K] E × H)
    (hA : ∀ i, C (i.castAdd m) = (LinearMap.inl K E H).comp (A i))
    (hB : ∀ i, C (i.natAdd n) = (LinearMap.inr K E H).comp (B i))
    (v : ⋀[K]^(finrank K E) E ≃ₗ[K] K) (w : ⋀[K]^(finrank K H) H ≃ₗ[K] K)
    (p : Fin (n + m) → ℕ) (x : ∀ i, ⋀[K]^(p i) (Z i)) :
    exteriorSectorForm C p (productVolume v w) x =
      exteriorSectorForm A (fun i => p (i.castAdd m)) v (fun i => x (i.castAdd m)) *
      exteriorSectorForm B (fun i => p (i.natAdd n)) w (fun i => x (i.natAdd n)) := by
  let a (i : Fin n) := exteriorPower.map (p (i.castAdd m)) (A i) (x (i.castAdd m))
  let b (i : Fin m) := exteriorPower.map (p (i.natAdd n)) (B i) (x (i.natAdd n))
  let z (i : Fin (n + m)) : ExteriorAlgebra K (E × H) := exteriorPower.map (p i) (C i) (x i)
  change topFunctional (productVolume v w) (List.ofFn z).prod = _
  refine Eq.trans ?_ (topFunctional_append v w _ _ a b)
  apply congrArg (fun t => topFunctional (productVolume v w) (List.ofFn t).prod)
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [z, Fin.append_left, hA, a, exteriorPower.coe_map, ← ExteriorAlgebra.map_comp_map,
      AlgHom.comp_apply]
  · simp only [z, Fin.append_right, hB, b, exteriorPower.coe_map, ← ExteriorAlgebra.map_comp_map,
      AlgHom.comp_apply]

end Cslib.PartyTensor
