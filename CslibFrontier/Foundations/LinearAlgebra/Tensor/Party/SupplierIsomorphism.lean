/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierExteriorValue

/-!
# Change of target for supplier exterior values

A linear equivalence on the target carries each homogeneous sector to the corresponding
sector of the image suppliers. Changing the top-degree volume scales all coordinates by
one invertible scalar, which any supplier can absorb.

These are supporting lemmas for the supplier construction in
[OpenAI2026HamiltonianPermanent, Section 8].

## Main results

* `exteriorSectorTensor_postcomp_equiv` transports a sector through a target isomorphism.
* `nonempty_supplierSectorIndex_iff` characterizes the spanning families.
* `supplierExteriorValue_map` preserves the value at arbitrary rates and biases.
-/

public section

open Module Finset
namespace Cslib.PartyTensor

variable {K : Type*} [Field K]
variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module K E]
variable {X : Fin n → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]
    [∀ i, FiniteDimensional K (X i)]

/-- Any two top-degree volume forms differ by an invertible scalar, hence give the
same restriction class for a nonempty list of suppliers. -/
theorem exteriorSectorTensor_volume_equiv [Nonempty (Fin n)] (A : ∀ i, X i →ₗ[K] E) (p : Fin n → ℕ)
    (v w : ⋀[K]^(finrank K E) E ≃ₗ[K] K) :
    AntisymmRel (· ≤ ·) (exteriorSectorTensor A p v) (exteriorSectorTensor A p w) := by
  let c := v (w.symm 1)
  have hc : c ≠ 0 := by simp [c]
  have he (x : ⋀[K]^(finrank K E) E) : v x = c * w x := by
    calc
      v x = v (w.symm ((w x) • (1 : K))) := by simp
      _ = c * w x := by rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  let T := exteriorSectorTensor A p w
  have hentry : exteriorSectorTensor A p v = T.withEntry (fun x => c * T.entry x) := by
    have hfun : (exteriorSectorTensor A p v).entry = fun x => c * T.entry x := by
      funext x
      apply he
    exact congrArg T.withEntry hfun
  rw [hentry]
  exact antisymmRel_withEntry_mul T (isUnit_iff_ne_zero.mpr hc)

variable {H : Type*} [AddCommGroup H] [Module K H]

private theorem map_project (f : E →ₗ[K] H) (d : ℕ) (x : ExteriorAlgebra K E) :
    exteriorPower.map d f ((DirectSum.decompose (fun j : ℕ => ⋀[K]^j E) x) d) =
      (DirectSum.decompose (fun j : ℕ => ⋀[K]^j H) (ExteriorAlgebra.map f x)) d := by
  induction x using DirectSum.Decomposition.inductionOn (fun j : ℕ => ⋀[K]^j E) with
  | zero => simp
  | @homogeneous i m =>
    apply Subtype.ext
    rw [exteriorPower.coe_map]
    have hm := (exteriorPower.map _ f m).property
    rw [exteriorPower.coe_map] at hm
    by_cases hd : i = d
    · subst d
      rw [DirectSum.decompose_of_mem_same (fun j : ℕ => ⋀[K]^j E) m.property,
        DirectSum.decompose_of_mem_same (fun j : ℕ => ⋀[K]^j H) hm]
    · rw [DirectSum.decompose_of_mem_ne (fun j : ℕ => ⋀[K]^j E) m.property hd, map_zero,
        DirectSum.decompose_of_mem_ne (fun j : ℕ => ⋀[K]^j H) hm hd]
  | add x y hx hy => simp [hx, hy]

omit [∀ i, FiniteDimensional K (X i)] in
private theorem sectorForm_postcomp_apply (f : E →ₗ[K] H) (A : ∀ i, X i →ₗ[K] E)
    (p : Fin n → ℕ) (w : ⋀[K]^(finrank K H) H ≃ₗ[K] K) (x : ∀ i, ⋀[K]^(p i) (X i)) :
    exteriorSectorForm (fun i => f.comp (A i)) p w x =
      w (exteriorPower.map (finrank K H) f ((DirectSum.decompose (fun j : ℕ => ⋀[K]^j E)
        (List.ofFn (fun i => (exteriorPower.map (p i) (A i) (x i) : ExteriorAlgebra K E))).prod)
        (finrank K H))) := by
  change w ((DirectSum.decompose (fun j : ℕ => ⋀[K]^j H) (List.ofFn (fun i =>
    (exteriorPower.map (p i) (f.comp (A i)) (x i) : ExteriorAlgebra K H))).prod) _) = _
  rw [map_project, map_list_prod (ExteriorAlgebra.map f), List.map_ofFn]
  simp [Function.comp_def]

private noncomputable def pullVolume {a b : ℕ} (h : a = b) (e : E ≃ₗ[K] H)
    (w : ⋀[K]^b H ≃ₗ[K] K) : ⋀[K]^a E ≃ₗ[K] K :=
  (LinearEquiv.ofBijective (exteriorPower.map a e.toLinearMap)
    ⟨exteriorPower.map_injective_field e.injective,
      exteriorPower.map_surjective e.surjective⟩).trans (h.symm ▸ w)

private theorem pullVolume_project {a b : ℕ} (h : a = b) (e : E ≃ₗ[K] H)
    (w : ⋀[K]^b H ≃ₗ[K] K) (x : ExteriorAlgebra K E) :
    pullVolume h e w ((DirectSum.decompose (fun j : ℕ => ⋀[K]^j E) x) a) =
      w ((DirectSum.decompose (fun j : ℕ => ⋀[K]^j H)
        (ExteriorAlgebra.map e.toLinearMap x)) b) := by
  subst b
  exact congrArg w (map_project e.toLinearMap a x)

omit [∀ i, FiniteDimensional K (X i)] in
private theorem exteriorSectorForm_postcomp (e : E ≃ₗ[K] H) (A : ∀ i, X i →ₗ[K] E)
    (p : Fin n → ℕ) (w : ⋀[K]^(finrank K H) H ≃ₗ[K] K) :
    exteriorSectorForm (fun i => e.toLinearMap.comp (A i)) p w =
      exteriorSectorForm A p (pullVolume e.finrank_eq e w) := by
  ext x
  rw [sectorForm_postcomp_apply, map_project]
  exact (pullVolume_project e.finrank_eq e w _).symm

/-- Changing target coordinates and choosing a new volume preserves the restriction
class of a sector. -/
theorem exteriorSectorTensor_postcomp_equiv [Nonempty (Fin n)] (e : E ≃ₗ[K] H)
    (A : ∀ i, X i →ₗ[K] E) (p : Fin n → ℕ) (v : ⋀[K]^(finrank K E) E ≃ₗ[K] K)
    (w : ⋀[K]^(finrank K H) H ≃ₗ[K] K) :
    AntisymmRel (· ≤ ·) (exteriorSectorTensor (fun i => e.toLinearMap.comp (A i)) p w)
      (exteriorSectorTensor A p v) := by
  unfold exteriorSectorTensor
  rw [exteriorSectorForm_postcomp]
  exact exteriorSectorTensor_volume_equiv A p _ v

variable [FiniteDimensional K E] [FiniteDimensional K H]

omit [∀ i, FiniteDimensional K (X i)] [FiniteDimensional K H] in
/-- A sector vanishes if every local map factors through a space of dimension smaller
than the target. -/
private theorem exteriorSectorForm_eq_zero_of_factor (f : E →ₗ[K] H) (A : ∀ i, X i →ₗ[K] E)
    (p : Fin n → ℕ) (w : ⋀[K]^(finrank K H) H ≃ₗ[K] K) (hlt : finrank K E < finrank K H) :
    exteriorSectorForm (fun i => f.comp (A i)) p w = 0 := by
  have : Subsingleton (⋀[K]^(finrank K H) E) :=
    (Module.finrank_zero_iff (R := K)).mp (by
      rw [exteriorPower.finrank_eq, Nat.choose_eq_zero_of_lt hlt])
  ext x
  rw [sectorForm_postcomp_apply, Subsingleton.elim (DirectSum.decompose _ _ _) 0, map_zero,
    map_zero]
  rfl

/-- A positive-copy exterior sector is nonzero for some degree vector exactly when the
supplier list spans its target. -/
theorem nonempty_supplierSectorIndex_iff (A : Fin n → Submodule K E) :
    Nonempty (SupplierSectorIndex A) ↔ ⨆ i, A i = ⊤ := by
  refine ⟨?_, SupplierSectorIndex.nonempty_of_spanning⟩
  rintro ⟨s⟩
  by_contra hA
  let U := ⨆ i, A i
  let a (i) := LinearMap.piMap (fun _ : Fin s.copies => Submodule.inclusion (le_iSup A i))
  let f := LinearMap.piMap (fun _ : Fin s.copies => U.subtype)
  have hlt : finrank K (Fin s.copies → U) < finrank K (Fin s.copies → E) := by
    simpa [Module.finrank_pi_fintype] using
      Nat.mul_lt_mul_of_pos_left (Submodule.finrank_lt hA) s.copies_pos
  obtain ⟨x, hx⟩ := s.nonzero
  apply hx
  change exteriorSectorForm (fun i => f.comp (a i)) s.degree _ _ = 0
  rw [exteriorSectorForm_eq_zero_of_factor _ _ _ _ hlt]
  rfl

/-- For a nonspanning list the real supremum defining the exterior value is empty. -/
theorem supplierExteriorValue_of_not_spanning (A : Fin n → Submodule K E)
    (hA : ⨆ i, A i ≠ ⊤) (F : SpectralPoint K (Fin n)) (r : ℝ) (θ : Fin n → ℝ) :
    supplierExteriorValue A F r θ = 0 := by
  have : IsEmpty (SupplierSectorIndex A) :=
    not_nonempty_iff.mp (fun h => hA ((nonempty_supplierSectorIndex_iff A).mp h))
  simp [supplierExteriorValue, Real.sSup_empty]

/-- The copied sectors of the image suppliers mutually restrict with the original sectors,
at the same copy count and local degrees. -/
private theorem supplierSector_map_equiv [Nonempty (Fin n)] (e : E ≃ₗ[K] H)
    (A : Fin n → Submodule K E) (h : ℕ) (p : Fin n → ℕ)
    (v : ⋀[K]^(finrank K (Fin h → E)) (Fin h → E) ≃ₗ[K] K)
    (w : ⋀[K]^(finrank K (Fin h → H)) (Fin h → H) ≃ₗ[K] K) :
    AntisymmRel (· ≤ ·) (supplierSector (fun i => (A i).map e.toLinearMap) h p w)
      (supplierSector A h p v) := by
  let B := fun i => (A i).map e.toLinearMap
  let a := fun i => LinearMap.piMap (fun _ : Fin h => (A i).subtype)
  let b := fun i => LinearMap.piMap (fun _ : Fin h => (B i).subtype)
  let u : (Fin h → E) ≃ₗ[K] (Fin h → H) := LinearEquiv.piCongrRight fun _ => e
  let l (i) : (Fin h → A i) ≃ₗ[K] (Fin h → B i) :=
    LinearEquiv.piCongrRight fun _ => e.submoduleMap (A i)
  have he (i) : u.toLinearMap.comp (a i) = (b i).comp (l i).toLinearMap := rfl
  have hi (i) : (u.toLinearMap.comp (a i)).comp (l i).symm.toLinearMap = b i := by
    apply LinearMap.ext
    intro x
    rw [he]
    exact congrArg (b i) ((l i).apply_symm_apply x)
  have hc := exteriorSectorTensor_postcomp_equiv u a p v w
  change AntisymmRel (· ≤ ·) (exteriorSectorTensor b p w) (exteriorSectorTensor a p v)
  refine ⟨le_trans ?_ hc.1, le_trans hc.2 ?_⟩
  · simpa only [hi] using exteriorSectorTensor_comp_le (fun i => u.toLinearMap.comp (a i))
      (fun i => (l i).symm.toLinearMap) p w
  · exact exteriorSectorTensor_comp_le b (fun i => (l i).toLinearMap) p w

/-- With no suppliers the value is zero at any rate. The nonspanning case uses
the real supremum of the empty set. -/
theorem supplierExteriorValue_fin_zero (A : Fin 0 → Submodule K E) (F : SpectralPoint K (Fin 0))
    (r : ℝ) (θ : Fin 0 → ℝ) : supplierExteriorValue A F r θ = 0 := by
  have h (w : SupplierSectorIndex A) : Real.log (F w.tensor) = 0 := by
    obtain ⟨hl, hu⟩ := w.price_bounds F
    exact le_antisymm (by simpa using hu) (Real.log_nonneg hl)
  cases isEmpty_or_nonempty (SupplierSectorIndex A) <;>
    simp [supplierExteriorValue, SupplierSectorIndex.score, h, Real.sSup_empty]

private theorem score_mem_range_of_equiv (A : Fin n → Submodule K E)
    (B : Fin n → Submodule K H) (F : SpectralPoint K (Fin n)) (r : ℝ) (θ : Fin n → ℝ)
    (w : SupplierSectorIndex A)
    (he : AntisymmRel (· ≤ ·) w.tensor
      (supplierSector B w.copies w.degree (topVolume K _))) :
    w.score F r θ ∈ Set.range fun v : SupplierSectorIndex B => v.score F r θ := by
  obtain ⟨x, hx⟩ := w.nonzero
  obtain ⟨_, hnz⟩ := (CoveredBy.single he.1).exists_entry_ne_zero hx
  let v : SupplierSectorIndex B := ⟨w.copies, w.copies_pos, w.degree, hnz⟩
  refine ⟨v, ?_⟩
  simp only [SupplierSectorIndex.score, F.congr he]
  rfl

/-- Transporting all suppliers along a linear equivalence preserves their exterior value. -/
theorem supplierExteriorValue_map (e : E ≃ₗ[K] H) (A : Fin n → Submodule K E)
    (F : SpectralPoint K (Fin n)) (r : ℝ) (θ : Fin n → ℝ) :
    supplierExteriorValue (fun i => (A i).map e.toLinearMap) F r θ =
      supplierExteriorValue A F r θ := by
  by_cases hn : n = 0
  · subst n
    simp [supplierExteriorValue_fin_zero]
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  let B := fun i => (A i).map e.toLinearMap
  have he (h : ℕ) (p : Fin n → ℕ) :=
    supplierSector_map_equiv e A h p (topVolume K (Fin h → E)) (topVolume K (Fin h → H))
  apply congrArg sSup
  ext t
  constructor
  · rintro ⟨w, rfl⟩
    exact score_mem_range_of_equiv B A F r θ w (he _ _)
  · rintro ⟨w, rfl⟩
    exact score_mem_range_of_equiv A B F r θ w (he _ _).symm

end Cslib.PartyTensor
