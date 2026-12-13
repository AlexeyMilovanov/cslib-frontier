/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierSector
import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Nonzero exterior sectors for spanning suppliers

Choose a basis from the images of the local maps and assign each basis vector to a supplier.
The wedge of each supplier's assigned vectors is a homogeneous input. Their product is the
top basis vector up to sign, so the sector tensor has a nonzero coordinate
[OpenAI2026HamiltonianPermanent, Section 8]. This also applies after taking any number of copies.

`exists_nonzero_exteriorSectorTensor` treats spanning families of maps.
`exists_nonzero_supplierSector` specializes it to copies of subspace inclusions.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 8][OpenAI2026HamiltonianPermanent]
-/

public section

open Module Finset Set Set.powersetCard
namespace Cslib.PartyTensor

variable {K : Type*} {E : Type*} [Field K] [AddCommGroup E] [Module K E]

private theorem basis_block_prod {ι : Type*} [LinearOrder ι] (B : Basis ι K E) {m : ℕ}
    (S : Fin m → Finset ι) (hS : Pairwise fun i j => Disjoint (S i) (S j)) :
    ∃ u : ℤˣ, (List.ofFn fun i => B.ExteriorAlgebra (S i)).prod =
      u • B.ExteriorAlgebra (univ.biUnion S) := by
  classical
  induction m with
  | zero =>
    refine ⟨1, ?_⟩
    have he := ExteriorAlgebra.basis_apply_ofCard B (s := (∅ : Finset ι)) (n := 0) rfl
    simp [he, ExteriorAlgebra.ιMulti_family]
  | succ m ih =>
    let T := fun i : Fin m => S i.succ
    obtain ⟨u, hu⟩ := ih T (fun i j hij => hS (Fin.succ_injective m |>.ne hij))
    have hd : Disjoint (S 0) (univ.biUnion T) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun i _ => hS (Fin.succ_ne_zero i).symm
    let a := ofCard (s := S 0) rfl
    let b := ofCard (s := univ.biUnion T) rfl
    have hmul := ExteriorAlgebra.basis_mul_of_disjoint B a b hd
    have hU : univ.biUnion S = S 0 ∪ univ.biUnion T := by
      ext j
      simp [Fin.exists_fin_succ, T]
    change B.ExteriorAlgebra (S 0) * B.ExteriorAlgebra (univ.biUnion T) =
      (permOfDisjoint (s := a) (t := b) hd).sign •
        B.ExteriorAlgebra ((S 0).disjUnion (univ.biUnion T) hd) at hmul
    rw [Finset.disjUnion_eq_union] at hmul
    refine ⟨u * (permOfDisjoint (s := a) (t := b) hd).sign, ?_⟩
    rw [List.ofFn_succ, List.prod_cons, hU, show
      (List.ofFn fun i : Fin m => B.ExteriorAlgebra (S i.succ)).prod = _ from hu]
    rw [mul_smul_comm, hmul, mul_smul]

variable {n : ℕ} {X : Fin n → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)] [∀ i, FiniteDimensional K (X i)]

private theorem exists_nonzero_of_basis {ι : Type*} [Finite ι] [LinearOrder ι]
    (B : Basis ι K E) (A : ∀ i, X i →ₗ[K] E) (idx : ι → Fin n)
    (hA : ∀ j, B j ∈ LinearMap.range (A (idx j)))
    (vol : ⋀[K]^(finrank K E) E ≃ₗ[K] K) :
    ∃ p x, (exteriorSectorTensor A p vol).entry x ≠ 0 := by
  classical
  let := Fintype.ofFinite ι
  let S := fun i : Fin n => univ.filter fun j => idx j = i
  let s := fun i => ofCard (s := S i) rfl
  let ord := fun i => ofFinEmbEquiv.symm (s i)
  have hi (i) (k : Fin (S i).card) : idx (ord i k) = i := by
    have h := (mem_range_ofFinEmbEquiv_symm_iff_mem (s i) _).mp ⟨k, rfl⟩
    exact (mem_filter.mp h).2
  have hl (i) (k : Fin (S i).card) : B (ord i k) ∈ LinearMap.range (A i) := by
    exact (congrArg (fun j => LinearMap.range (A j)) (hi i k)) ▸ hA (ord i k)
  choose f hf using hl
  let v := fun i => exteriorPower.ιMulti K (S i).card (f i)
  have hv (i) : (exteriorPower.map (S i).card (A i) (v i) : ExteriorAlgebra K E) =
      B.ExteriorAlgebra (S i) := by
    rw [ExteriorAlgebra.basis_apply_ofCard B (s := S i) rfl]
    change ((exteriorPower.map _ (A i)) (exteriorPower.ιMulti _ _ _) : ExteriorAlgebra K E) = _
    rw [exteriorPower.map_apply_ιMulti]
    exact congrArg (ExteriorAlgebra.ιMulti K (S i).card) (funext (hf i))
  have hpair : Pairwise fun i j => Disjoint (S i) (S j) := fun i j hij =>
    Finset.disjoint_left.mpr fun k hk hk' => hij ((mem_filter.mp hk).2.symm.trans
      (mem_filter.mp hk').2)
  have hU : univ.biUnion S = Finset.univ := by
    ext j
    simp [S]
  obtain ⟨u, hu⟩ := basis_block_prod B S hpair
  rw [hU, ← B.coe_topVector] at hu
  have hprod : (List.ofFn fun i => (exteriorPower.map (S i).card (A i) (v i) :
      ExteriorAlgebra K E)).prod = ((u • B.topVector : ⋀[K]^(finrank K E) E) :
        ExteriorAlgebra K E) := by
    simpa only [hv, SetLike.val_smul_of_tower] using hu
  have hvol : exteriorSectorForm A (fun i => (S i).card) vol v ≠ 0 := by
    change vol (DirectSum.decompose (fun j : ℕ => ⋀[K]^j E)
      (List.ofFn fun i => (exteriorPower.map (S i).card (A i) (v i) : ExteriorAlgebra K E)).prod
      (finrank K E)) ≠ 0
    rw [hprod]
    simp only [DirectSum.decompose_coe, DirectSum.of_eq_same, ne_eq, EmbeddingLike.map_eq_zero_iff]
    rw [smul_eq_zero_iff_eq]
    simpa only [EmbeddingLike.map_eq_zero_iff, ne_eq] using
      (exteriorPower.isUnit_apply_topVector vol B).ne_zero
  refine ⟨fun i => (S i).card, ?_⟩
  by_contra! hzero
  have he : exteriorSectorForm A (fun i => (S i).card) vol = 0 :=
    Basis.ext_multilinear (fun i => finBasis K (⋀[K]^(S i).card (X i))) hzero
  exact hvol (by rw [he]; rfl)

/-- A spanning list of local maps admits a fixed-degree sector with a nonzero coordinate. -/
theorem exists_nonzero_exteriorSectorTensor (A : ∀ i, X i →ₗ[K] E)
    (hA : ⨆ i, LinearMap.range (A i) = ⊤) (vol : ⋀[K]^(finrank K E) E ≃ₗ[K] K) :
    ∃ p x, (exteriorSectorTensor A p vol).entry x ≠ 0 := by
  classical
  have : FiniteDimensional K E := LinearMap.finiteDimensional_of_surjective
    (⨆ i, LinearMap.range (A i)).subtype (by rw [Submodule.range_subtype, hA])
  let U := ⋃ i, (LinearMap.range (A i) : Set E)
  obtain ⟨S, hS, hspan, hli⟩ := exists_linearIndependent K U
  have htop : Submodule.span K S = ⊤ := by
    rw [hspan, Submodule.span_iUnion]
    simpa using hA
  let B : Basis S K E := Basis.mk hli (by simpa using htop.ge)
  let := FiniteDimensional.fintypeBasisIndex B
  let : LinearOrder S := linearOrderOfSTO WellOrderingRel
  have hmem (j : S) : ∃ i, B j ∈ LinearMap.range (A i) := by
    simpa [B, U] using hS j.property
  choose idx hidx using hmem
  exact exists_nonzero_of_basis B A idx hidx vol

/-- In every copy count, spanning subspaces supply at least one nonzero exterior sector. -/
theorem exists_nonzero_supplierSector [FiniteDimensional K E] (A : Fin n → Submodule K E)
    (hA : ⨆ i, A i = ⊤) (h : ℕ) (vol : ⋀[K]^(finrank K (Fin h → E)) (Fin h → E) ≃ₗ[K] K) :
    ∃ p x, (supplierSector A h p vol).entry x ≠ 0 := by
  let f := fun i => LinearMap.piMap (fun _ : Fin h => (A i).subtype)
  apply exists_nonzero_exteriorSectorTensor f _ vol
  apply eq_top_iff.mpr
  rw [← LinearMap.iSup_range_single K (fun _ : Fin h => E)]
  refine iSup_le fun j => ?_
  rw [← Submodule.map_top, ← hA, Submodule.map_iSup]
  refine iSup_le fun i => le_iSup_of_le i ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨Pi.single j (⟨x, hx⟩ : A i), funext fun k => ?_⟩
  exact LinearMap.apply_single (fun _ : Fin h => (A i).subtype) j k ⟨x, hx⟩

end Cslib.PartyTensor
