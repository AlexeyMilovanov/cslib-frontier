/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierExteriorValue
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierProductSectors
import Mathlib.LinearAlgebra.ExteriorAlgebra.Product

/-!
# Exterior values on finite supplier families

Permuting fixed-degree exterior inputs changes their ordered wedge product by a sign
depending only on the degrees and the permutation. Returning the tensor legs to their
original parties preserves the restriction class, since a single leg can absorb the sign.
Consequently any enumeration of a finite supplier family gives the same biased value.

For an empty set of admissible sectors the real supremum is zero.

## Main definitions

* `finiteSupplierExteriorValue` evaluates a finite family using an enumeration.

## Main results

* `exteriorSectorTensor_perm` transports the ordered wedge tensor back to its original parties.
* `finiteSupplierExteriorValue_eq_enumeration` allows any enumeration.
* `finiteSupplierExteriorValue_reindex` transports along a bijection of finite types.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 8, Equation (8.1)][OpenAI2026HamiltonianPermanent]
-/

public section

open Module
namespace Cslib.PartyTensor

section

variable {K : Type*} {E : Type*} [CommRing K] [AddCommGroup E] [Module K E]

private theorem graded_mul_swap {i j : ℕ} (a : ⋀[K]^i E) (b : ⋀[K]^j E) :
    (a : ExteriorAlgebra K E) * b = ((-1 : ℤˣ) ^ (j * i)) • ((b : ExteriorAlgebra K E) * a) := by
  let d : E × E →ₗ[K] E := LinearMap.coprod LinearMap.id LinearMap.id
  have h := congrArg (ExteriorAlgebra.map d) (ExteriorAlgebra.map_inl_inr_anticomm K i j a b)
  simpa only [Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    map_zsmul, map_mul, ← AlgHom.comp_apply,
    ExteriorAlgebra.map_comp_map, LinearMap.coprod_inl, LinearMap.coprod_inr,
    ExteriorAlgebra.map_id, AlgHom.id_apply, d] using h

/-- Reordering homogeneous factors changes their product by one sign for all inputs
of the given degrees. -/
theorem perm_wedge_prod {J : Type*} (p : J → ℕ) {l l' : List J} (h : l.Perm l') :
    ∃ u : ℤˣ, ∀ v : ∀ i, ⋀[K]^(p i) E,
      (l.map (fun i => (v i : ExteriorAlgebra K E))).prod =
        u • (l'.map (fun i => (v i : ExteriorAlgebra K E))).prod := by
  induction h with
  | nil => exact ⟨1, fun _ => by simp⟩
  | cons a _ ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨s, fun v => by simp only [List.map_cons, List.prod_cons, hs v, mul_smul_comm]⟩
  | swap a b l =>
    refine ⟨(-1 : ℤˣ) ^ (p a * p b), fun v => ?_⟩
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    rw [graded_mul_swap (v b) (v a), smul_mul_assoc]
  | trans _ _ ih ih' =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := ih'
    exact ⟨s * t, fun v => by rw [hs v, ht v, mul_smul]⟩

end

variable {K : Type*} {E : Type*} [Field K] [AddCommGroup E] [Module K E]
variable {n : ℕ} {X : Fin n → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]

private theorem sectorForm_perm (e : Equiv.Perm (Fin n)) (A : ∀ i, X i →ₗ[K] E) (p : Fin n → ℕ)
    (v : ⋀[K]^(finrank K E) E ≃ₗ[K] K) :
    ∃ s : ℤˣ, ∀ x : ∀ i, ⋀[K]^(p i) (X i),
      exteriorSectorForm (fun i => A (e i)) (p ∘ e) v (fun i => x (e i)) =
        s • exteriorSectorForm A p v x := by
  obtain ⟨s, hs⟩ := perm_wedge_prod (K := K) (E := E) p (e.map_finRange_perm)
  refine ⟨s, fun x => ?_⟩
  let y := fun i => exteriorPower.map (p i) (A i) (x i)
  let L := topFunctional v
  change L (List.ofFn (fun i => (y (e i) : ExteriorAlgebra K E))).prod =
    s • L (List.ofFn (fun i => (y i : ExteriorAlgebra K E))).prod
  have h := hs y
  simp only [← List.ofFn_eq_map, List.map_ofFn] at h
  rw [show (List.ofFn (fun i => (y (e i) : ExteriorAlgebra K E))).prod = _ from h]
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

private theorem push_perm_equiv {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (e : Equiv.Perm J) (T : PartyTensor K J) (b : (∀ i, T.Index (e i)) → K)
    (s : ℤˣ) (hs : ∀ x : ∀ i, T.Index i, b (fun i => x (e i)) = s • T.entry x) :
    AntisymmRel (· ≤ ·)
      (push e ({ Index := fun i => T.Index (e i), entry := b } : PartyTensor K J)) T := by
  let W : PartyTensor K J := { Index := fun i => T.Index (e i), entry := b }
  let c : K := s • (1 : K)
  have hc : c ≠ 0 := by rcases Int.units_eq_one_or s with rfl | rfl <;> simp [c]
  let U := T.withEntry (fun x => c * T.entry x)
  let pack (q : J) (x : T.Index q) (j : {i : J // e i = q}) : T.Index (e j.val) :=
    j.property.symm ▸ x
  have hb (q : J) : Function.Bijective (pack q) := by
    obtain ⟨i, rfl⟩ := e.surjective q
    refine ⟨fun _ _ h => congrFun h ⟨i, rfl⟩, fun x => ⟨x ⟨i, rfl⟩, ?_⟩⟩
    funext ⟨j, hj⟩
    have := e.injective hj
    subst j
    rfl
  refine (antisymmRel_of_equiv (s := U) (t := push e W)
    (fun q => Equiv.ofBijective (pack q) (hb q)) ?_).symm.trans
    (antisymmRel_withEntry_mul T (isUnit_iff_ne_zero.mpr hc))
  intro x
  change c * T.entry x = b (fun i => x (e i))
  rw [hs x]
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [c]

variable [∀ i, FiniteDimensional K (X i)]

/-- Permuting the suppliers and then returning the legs to their original parties
preserves the restriction class of every exterior sector. -/
theorem exteriorSectorTensor_perm (e : Equiv.Perm (Fin n))
    (A : ∀ i, X i →ₗ[K] E) (p : Fin n → ℕ) (v : ⋀[K]^(finrank K E) E ≃ₗ[K] K) :
    AntisymmRel (· ≤ ·) (push e (exteriorSectorTensor (fun i => A (e i)) (p ∘ e) v))
      (exteriorSectorTensor A p v) := by
  rcases isEmpty_or_nonempty (Fin n) with h | h
  · rw [Subsingleton.elim e (Equiv.refl _)]
    exact antisymmRel_push_id _
  obtain ⟨s, hs⟩ := sectorForm_perm e A p v
  apply push_perm_equiv e (exteriorSectorTensor A p v) _ s
  intro x
  exact hs (fun i => finBasis K (⋀[K]^(p i) (X i)) (x i))

variable [FiniteDimensional K E]

/-- Renumbering the suppliers, their biases and the parties of the spectral point
together preserves the exterior value. -/
theorem supplierExteriorValue_perm (e : Equiv.Perm (Fin n)) (A : Fin n → Submodule K E)
    (F : SpectralPoint K (Fin n)) (r : ℝ) (θ : Fin n → ℝ) :
    supplierExteriorValue (A ∘ e) (F.pull e) r (θ ∘ e) = supplierExteriorValue A F r θ := by
  let T (h) (p : Fin n → ℕ) := supplierSector A h p (topVolume K (Fin h → E))
  let S (h) (q : Fin n → ℕ) := supplierSector (A ∘ e) h q (topVolume K (Fin h → E))
  have hsect (h) (p q : Fin n → ℕ) (he : q = p ∘ e) :
      AntisymmRel (· ≤ ·) (push e (S h q)) (T h p) := by
    subst q
    exact exteriorSectorTensor_perm e (fun i => LinearMap.piMap (fun _ : Fin h => (A i).subtype))
      p (topVolume K (Fin h → E))
  have hnz (h) (p q : Fin n → ℕ) (he : q = p ∘ e) :
      (∃ x, (S h q).entry x ≠ 0) ↔ ∃ x, (T h p).entry x ≠ 0 := by
    rw [← exists_push_entry_ne_zero_iff e (S h q)]
    constructor <;> rintro ⟨x, hx⟩
    · exact ((CoveredBy.single (hsect h p q he).1).exists_entry_ne_zero hx).choose_spec
    · exact ((CoveredBy.single (hsect h p q he).2).exists_entry_ne_zero hx).choose_spec
  have hscore (h) (p q : Fin n → ℕ) (he : q = p ∘ e) :
      (r * Real.log (F.pull e (S h q)) + ∑ i, (θ ∘ e) i * q i) / h =
        (r * Real.log (F (T h p)) + ∑ i, θ i * p i) / h := by
    subst q
    rw [SpectralPoint.pull_apply, F.congr (hsect h p _ rfl)]
    exact congrArg (fun b => (r * Real.log (F (T h p)) + b) / h)
      (Equiv.sum_comp e (fun i => θ i * p i))
  apply congrArg sSup
  ext t
  constructor
  · rintro ⟨w, rfl⟩
    let p := w.degree ∘ e.symm
    have he : w.degree = p ∘ e := by funext i; simp [p]
    let v : SupplierSectorIndex A :=
      ⟨w.copies, w.copies_pos, p, (hnz _ p _ he).mp w.nonzero⟩
    exact ⟨v, (hscore w.copies p _ he).symm⟩
  · rintro ⟨w, rfl⟩
    let v : SupplierSectorIndex (A ∘ e) :=
      ⟨w.copies, w.copies_pos, w.degree ∘ e, (hnz _ _ _ rfl).mpr w.nonzero⟩
    exact ⟨v, hscore w.copies w.degree _ rfl⟩

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Equation (8.1) for a family indexed by an arbitrary finite type, using a finite
enumeration to take the ordered product in the exterior algebra. -/
@[expose] noncomputable def finiteSupplierExteriorValue (A : J → Submodule K E)
    (F : SpectralPoint K J) (r : ℝ) (θ : J → ℝ) : ℝ :=
  let e := (Fintype.equivFin J).symm
  supplierExteriorValue (A ∘ e) (F.pull e) r (θ ∘ e)

/-- Any enumeration computes the same exterior value. The permutation contributes a
single sign depending only on the sector degrees. -/
theorem finiteSupplierExteriorValue_eq_enumeration (e : Fin n ≃ J) (A : J → Submodule K E)
    (F : SpectralPoint K J) (r : ℝ) (θ : J → ℝ) :
    finiteSupplierExteriorValue A F r θ = supplierExteriorValue (A ∘ e) (F.pull e) r (θ ∘ e) := by
  have hc : n = Fintype.card J := by simpa using Fintype.card_congr e
  subst n
  let g := (Fintype.equivFin J).symm
  let u := e.trans g.symm
  have he : g ∘ u = e := by funext i; simp [u]
  have h := supplierExteriorValue_perm u (A ∘ g) (F.pull g) r (θ ∘ g)
  rw [Function.comp_assoc, Function.comp_assoc, SpectralPoint.pull_comp, he] at h
  exact h.symm

/-- Relabeling the parties of a finite supplier family by a bijection preserves its value. -/
theorem finiteSupplierExteriorValue_reindex {I : Type} [Fintype I] [DecidableEq I]
    (e : I ≃ J) (A : J → Submodule K E) (F : SpectralPoint K J) (r : ℝ) (θ : J → ℝ) :
    finiteSupplierExteriorValue (A ∘ e) (F.pull e) r (θ ∘ e) =
      finiteSupplierExteriorValue A F r θ := by
  let g := (Fintype.equivFin I).symm
  rw [finiteSupplierExteriorValue_eq_enumeration (g.trans e) A F r θ]
  change supplierExteriorValue _ ((F.pull e).pull g) _ _ = _
  rw [SpectralPoint.pull_comp]
  rfl

end Cslib.PartyTensor
