/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierExteriorValue
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierOrder
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierIsomorphism
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierProductSectors

/-!
# Combining copy blocks of an exterior sector

Wedge each supplier's inputs in two independent blocks of copies. A single permutation
gathers all first-block factors before the second-block factors, with a fixed sign for
each choice of local degrees. The product volume then evaluates the two top exterior
vectors separately. This realizes the product of the sector tensors as a restriction of
the sector on the combined copies and makes the unnormalized biased price superadditive.
The restriction works in all degrees, including when a sector vanishes.

## Main definitions

* `SupplierSectorIndex.combine` concatenates two nonzero sectors, adding their local degrees.

## Main results

* `exteriorSectorTensor_mul_le_prodMap` restricts a product of local maps.
* `supplierSector_mul_le_add` specializes this to two blocks of copies.
* `SupplierSectorIndex.le_score_combine` gives the resulting superadditive score bound.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 8, Exterior price rules][OpenAI2026HamiltonianPermanent]
-/

public section

open Module

namespace Cslib.PartyTensor
variable {K E H : Type*} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup H] [Module K H]

variable [FiniteDimensional K E] [FiniteDimensional K H]

omit [FiniteDimensional K E] in
private theorem interleave_wedges {m : ℕ} (p q : Fin m → ℕ) :
    ∃ s : ℤˣ, ∀ (a : ∀ i, ⋀[K]^(p i) E) (b : ∀ i, ⋀[K]^(q i) E),
      (List.ofFn fun i => (a i : ExteriorAlgebra K E) * b i).prod =
        s • ((List.ofFn fun i => (a i : ExteriorAlgebra K E)).prod *
          (List.ofFn fun i => (b i : ExteriorAlgebra K E)).prod) := by
  let l := List.finRange m
  let d : Fin m ⊕ Fin m → ℕ := Sum.elim p q
  let f (i : Fin m) : List (Fin m ⊕ Fin m) := [.inl i]
  let g (i : Fin m) : List (Fin m ⊕ Fin m) := [.inr i]
  obtain ⟨s, hs⟩ := perm_wedge_prod (K := K) (E := E) d (List.flatMap_append_perm l f g).symm
  refine ⟨s, fun a b => ?_⟩
  let v : ∀ i, ⋀[K]^(d i) E := fun i => match i with | .inl j => a j | .inr j => b j
  have h := hs v
  let coeff := fun i => (v i : ExteriorAlgebra K E)
  have hpair (t : List (Fin m)) :
      ((t.flatMap (fun i => f i ++ g i)).map coeff).prod =
        (t.map fun i => (a i : ExteriorAlgebra K E) * b i).prod := by
    induction t with
    | nil => rfl
    | cons i t ih =>
      simp only [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_cons,
        List.prod_cons]
      simp [f, g, coeff, v]
  change _ = s • ((l.flatMap f ++ l.flatMap g).map coeff).prod at h
  rw [hpair, List.map_append, List.prod_append] at h
  simpa only [f, g, ← List.map_eq_flatMap, List.map_map, ← List.ofFn_eq_map, l, List.map_ofFn,
    Function.comp_def, coeff, v] using h

private noncomputable def blockWedge {a b : ℕ} (x : ⋀[K]^a E) (y : ⋀[K]^b H) :
    ⋀[K]^(a + b) (E × H) :=
  ⟨_, SetLike.mul_mem_graded (exteriorPower.map a (LinearMap.inl K E H) x).property
    (exteriorPower.map b (LinearMap.inr K E H) y).property⟩

omit [FiniteDimensional K E] [FiniteDimensional K H] in
private theorem map_blockWedge {X Y : Type*} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (A : X →ₗ[K] E) (B : Y →ₗ[K] H) {a b : ℕ}
    (x : ⋀[K]^a X) (y : ⋀[K]^b Y) :
    exteriorPower.map (a + b) (A.prodMap B) (blockWedge x y) =
      blockWedge (exteriorPower.map a A x) (exteriorPower.map b B y) := by
  apply Subtype.ext
  simp only [exteriorPower.coe_map, blockWedge, map_mul]
  simp only [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  have hl : (A.prodMap B).comp (LinearMap.inl K X Y) = (LinearMap.inl K E H).comp A := by
    ext z : 1
    simp
  have hr : (A.prodMap B).comp (LinearMap.inr K X Y) = (LinearMap.inr K E H).comp B := by
    ext z : 1
    simp
  rw [hl, hr]

variable {n : ℕ} {X Y : Fin n → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Module K (Y i)]

private theorem form_product_blocks (A : ∀ i, X i →ₗ[K] E) (B : ∀ i, Y i →ₗ[K] H)
    (p q : Fin n → ℕ)
    (v : ⋀[K]^(finrank K E) E ≃ₗ[K] K) (w : ⋀[K]^(finrank K H) H ≃ₗ[K] K) :
    ∃ s : ℤˣ, ∀ (x : ∀ i, ⋀[K]^(p i) (X i)) (y : ∀ i, ⋀[K]^(q i) (Y i)),
      exteriorSectorForm (fun i => (A i).prodMap (B i)) (p + q) (productVolume v w)
          (fun i => blockWedge (x i) (y i)) =
        s • (exteriorSectorForm A p v x * exteriorSectorForm B q w y) := by
  obtain ⟨s, hs⟩ := interleave_wedges (K := K) (E := E × H) p q
  refine ⟨s, fun x y => ?_⟩
  let a := fun i => exteriorPower.map (p i) (A i) (x i)
  let b := fun i => exteriorPower.map (q i) (B i) (y i)
  let f := LinearMap.inl K E H
  let g := LinearMap.inr K E H
  let ax := (List.ofFn (fun i => (a i : ExteriorAlgebra K E))).prod
  let by' := (List.ofFn (fun i => (b i : ExteriorAlgebra K H))).prod
  have ha : ax ∈ ⋀[K]^((List.ofFn p).sum) E :=
    SetLike.list_prod_ofFn_mem_graded (A := fun j : ℕ => ⋀[K]^j E) p _ (fun i => (a i).property)
  have hb : by' ∈ ⋀[K]^((List.ofFn q).sum) H :=
    SetLike.list_prod_ofFn_mem_graded (A := fun j : ℕ => ⋀[K]^j H) q _ (fun i => (b i).property)
  have hm := hs (fun i => exteriorPower.map _ f (a i)) (fun i => exteriorPower.map _ g (b i))
  have hprod :
      (List.ofFn (fun i => (exteriorPower.map _ ((A i).prodMap (B i))
        (blockWedge (x i) (y i)) : ExteriorAlgebra K (E × H)))).prod =
        s • (ExteriorAlgebra.map f ax * ExteriorAlgebra.map g by') := by
    simp only [map_blockWedge]
    simp only [blockWedge, exteriorPower.coe_map] at hm ⊢
    simpa only [ax, by', map_list_prod (ExteriorAlgebra.map f),
      map_list_prod (ExteriorAlgebra.map g),
      List.map_ofFn, Function.comp_def, a, b, f, g, exteriorPower.coe_map] using hm
  change topFunctional (productVolume v w) (List.ofFn (fun i =>
    (exteriorPower.map _ ((A i).prodMap (B i)) (blockWedge (x i) (y i)) :
      ExteriorAlgebra K (E × H)))).prod = s • (topFunctional v ax * topFunctional w by')
  rw [hprod, ← topFunctional_product_homogeneous v w ⟨ax, ha⟩ ⟨by', hb⟩]
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [f, g]

variable [∀ i, FiniteDimensional K (X i)] [∀ i, FiniteDimensional K (Y i)]

/-- Wedging two independent blocks at each supplier restricts their combined sector to
the tensor product of the two original sectors at arbitrary degrees. -/
theorem exteriorSectorTensor_mul_le_prodMap [Nonempty (Fin n)] (A : ∀ i, X i →ₗ[K] E)
    (B : ∀ i, Y i →ₗ[K] H) (p q : Fin n → ℕ)
    (v : ⋀[K]^(finrank K E) E ≃ₗ[K] K)
    (w : ⋀[K]^(finrank K H) H ≃ₗ[K] K) (u : ⋀[K]^(finrank K (E × H)) (E × H) ≃ₗ[K] K) :
    exteriorSectorTensor A p v * exteriorSectorTensor B q w ≤
      exteriorSectorTensor (fun i => (A i).prodMap (B i)) (p + q) u := by
  let T := exteriorSectorTensor A p v * exteriorSectorTensor B q w
  let C := fun i => (A i).prodMap (B i)
  let G := exteriorSectorForm C (p + q) (productVolume v w)
  let a := fun i => finBasis K (⋀[K]^(p i) (X i))
  let b := fun i => finBasis K (⋀[K]^(q i) (Y i))
  let l (i) (j : T.Index i) := blockWedge (a i j.1) (b i j.2)
  obtain ⟨s, hs⟩ := form_product_blocks A B p q v w
  let c : K := s • (1 : K)
  have hc : c ≠ 0 := by rcases Int.units_eq_one_or s with rfl | rfl <;> simp [c]
  have hentry : multilinearTensor G l = T.withEntry (fun x => c * T.entry x) := by
    apply congrArg T.withEntry
    funext x
    have he := hs (fun i => a i (x i).1) (fun i => b i (x i).2)
    change G (fun i => l i (x i)) = c * T.entry x
    refine he.trans ?_
    change s • T.entry x = c * T.entry x
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp [c]
  have hl := multilinearTensor_le_basis G l (fun i => finBasis K (⋀[K]^((p + q) i) (X i × Y i)))
  rw [hentry] at hl
  exact (antisymmRel_withEntry_mul T (isUnit_iff_ne_zero.mpr hc)).2.trans (hl.trans
    (exteriorSectorTensor_volume_equiv C (p + q) (productVolume v w) u).1)

private def splitCopies (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (h k : ℕ) :
    (Fin (h + k) → V) ≃ₗ[K] (Fin h → V) × (Fin k → V) :=
  (LinearEquiv.funCongrLeft K V finSumFinEquiv).trans
    (LinearEquiv.sumPiEquivProdPi K (Fin h) (Fin k) (fun _ => V))

/-- The combined copy sector restricts to the product of the two original copy
sectors [OpenAI2026HamiltonianPermanent, Section 8.1]. -/
theorem supplierSector_mul_le_add (A : Fin n → Submodule K E)
    (h k : ℕ) (p q : Fin n → ℕ) :
    supplierSector A h p (topVolume K (Fin h → E)) *
      supplierSector A k q (topVolume K (Fin k → E)) ≤
        supplierSector A (h + k) (p + q) (topVolume K (Fin (h + k) → E)) := by
  obtain rfl | hn := eq_or_ne n 0
  · apply le_of_entry_eq (fun i => Fin.elim0 i)
    intro x
    rw [mul_entry, supplierSector_entry_fin_zero, supplierSector_entry_fin_zero,
      supplierSector_entry_fin_zero, Nat.add_mul]
    by_cases hh : h * finrank K E = 0 <;> simp [hh]
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  let a (j : ℕ) (i : Fin n) := LinearMap.piMap (fun _ : Fin j => (A i).subtype)
  let C (i) := (a h i).prodMap (a k i)
  let e := splitCopies K E h k
  let l (i) := splitCopies K (A i) h k
  let u := topVolume K ((Fin h → E) × (Fin k → E))
  let v := topVolume K (Fin (h + k) → E)
  have hl (i) : C i = (e.toLinearMap.comp (a (h + k) i)).comp (l i).symm.toLinearMap := by
    have he : e.toLinearMap.comp (a (h + k) i) = (C i).comp (l i).toLinearMap := rfl
    rw [he]
    apply LinearMap.ext
    intro x
    exact (congrArg (C i) ((l i).apply_symm_apply x)).symm
  have hmul := exteriorSectorTensor_mul_le_prodMap (a h) (a k) p q
    (topVolume K (Fin h → E)) (topVolume K (Fin k → E)) u
  refine hmul.trans (le_trans ?_ (exteriorSectorTensor_postcomp_equiv e (a (h + k))
    (p + q) v u).1)
  change exteriorSectorTensor C (p + q) u ≤ _
  simpa only [← hl] using exteriorSectorTensor_comp_le
    (fun i => e.toLinearMap.comp (a (h + k) i)) (fun i => (l i).symm.toLinearMap) (p + q) u

namespace SupplierSectorIndex

variable {A : Fin n → Submodule K E}

/-- The nonzero sector obtained by combining the copies and degrees of two nonzero sectors. -/
@[expose] def combine (w z : SupplierSectorIndex A) : SupplierSectorIndex A where
  copies := w.copies + z.copies
  copies_pos := Nat.add_pos_left w.copies_pos _
  degree := w.degree + z.degree
  nonzero := by
    obtain ⟨x, hx⟩ := w.nonzero
    obtain ⟨y, hy⟩ := z.nonzero
    have h := supplierSector_mul_le_add A w.copies z.copies w.degree z.degree
    obtain ⟨_, z, hz⟩ := (CoveredBy.single h).exists_entry_ne_zero
      (x := fun i => (x i, y i)) (mul_ne_zero hx hy)
    exact ⟨z, hz⟩

/-- The biased sector price before dividing by the number of copies is superadditive
under concatenation of two nonzero copy blocks. -/
theorem le_score_combine (w z : SupplierSectorIndex A) (F : SpectralPoint K (Fin n))
    {r : ℝ} (hr : 0 ≤ r) (θ : Fin n → ℝ) :
    w.copies * w.score F r θ + z.copies * z.score F r θ ≤
      (w.combine z).copies * (w.combine z).score F r θ := by
  have hw := zero_lt_one.trans_le (w.price_bounds F).1
  have hz := zero_lt_one.trans_le (z.price_bounds F).1
  have hu := Real.log_le_log (mul_pos hw hz) (F.map_mul w.tensor z.tensor ▸
    F.monotone (supplierSector_mul_le_add A w.copies z.copies w.degree z.degree))
  rw [Real.log_mul hw.ne' hz.ne'] at hu
  have h := mul_le_mul_of_nonneg_left hu hr
  have hw' : (w.copies : ℝ) ≠ 0 := by exact_mod_cast w.copies_pos.ne'
  have hz' : (z.copies : ℝ) ≠ 0 := by exact_mod_cast z.copies_pos.ne'
  have hv' : ((w.combine z).copies : ℝ) ≠ 0 := by exact_mod_cast (w.combine z).copies_pos.ne'
  simp only [score, mul_div_cancel₀ _ hw', mul_div_cancel₀ _ hz', mul_div_cancel₀ _ hv']
  change _ ≤ r * Real.log ((F ((w.combine z).tensor))) +
    ∑ i, θ i * ((w.degree i + z.degree i : ℕ) : ℝ)
  simp only [Nat.cast_add, mul_add, Finset.sum_add_distrib]
  change r * (Real.log (F w.tensor) + Real.log (F z.tensor)) ≤
    r * Real.log (F (w.combine z).tensor) at h
  linarith

end SupplierSectorIndex
end Cslib.PartyTensor
