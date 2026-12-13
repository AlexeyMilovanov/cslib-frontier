/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WireCoverEntries
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# One finite field for fixed wire tables

For a finite collection of base directions over the algebraic closure of a prime field,
all entries of all local maps simultaneously lie in one finite extension. The literal
entry equations can consequently be checked over one Galois field, including in
characteristic two.
-/

public section

namespace Cslib.PartyTensor

open Circuits.Arithmetic.Separation.Prices (binaryWireProduct)

private theorem exists_scalar_field {p : ℕ} [Fact p.Prime] {ι : Type*} [Finite ι]
    (a : ι → AlgebraicClosure (ZMod p)) :
    ∃ d : ℕ, 0 < d ∧ ∃ (φ : GaloisField p d →+* AlgebraicClosure (ZMod p))
      (b : ι → GaloisField p d), ∀ i, φ (b i) = a i := by
  classical
  let T := IntermediateField.adjoin (ZMod p) (Set.range a)
  let : Finite (Set.range a) := (Set.finite_range a).to_subtype
  let : FiniteDimensional (ZMod p) T := inferInstanceAs
    (FiniteDimensional (ZMod p) (IntermediateField.adjoin (ZMod p) (Set.range a)))
  let : Finite T := Module.finite_of_finite (ZMod p)
  let : Fintype T := Fintype.ofFinite T
  let : CharP T p := charP_of_injective_algebraMap (algebraMap (ZMod p) T).injective p
  obtain ⟨d, _, hcard⟩ := FiniteField.card T p
  let e : T ≃ₐ[ZMod p] GaloisField p d := GaloisField.algEquivGaloisFieldOfFintype p d hcard
  let b (i : ι) : T := ⟨a i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)⟩
  refine ⟨d, d.property, T.subtype.comp e.symm.toRingEquiv.toRingHom,
    fun i => e (b i), fun i => ?_⟩
  change ((e.symm (e (b i)) : T) : AlgebraicClosure (ZMod p)) = a i
  rw [e.symm_apply_apply]

/-- Enlarge an existing finite coefficient field to include a specified finite list of
algebraic-closure entries. Both field embeddings refer to the same lifted scalars. -/
private theorem exists_joint_scalar_field {p n : ℕ} [Fact p.Prime] {ι : Type*} [Finite ι]
    (ι₀ : GaloisField p n →+* AlgebraicClosure (ZMod p)) (a : ι → AlgebraicClosure (ZMod p)) :
    ∃ d : ℕ, 0 < d ∧ ∃ (φ : GaloisField p n →+* GaloisField p d)
      (ψ : GaloisField p d →+* AlgebraicClosure (ZMod p)) (b : ι → GaloisField p d),
      (∀ x, ψ (φ x) = ι₀ x) ∧ ∀ i, ψ (b i) = a i := by
  obtain ⟨d, hd, ψ, c, hc⟩ := exists_scalar_field (Sum.elim ι₀ a)
  let f (x : GaloisField p n) := c (.inl x)
  have hf (x) : ψ (f x) = ι₀ x := hc (.inl x)
  let φ : GaloisField p n →+* GaloisField p d :=
    { toFun := f
      map_one' := ψ.injective (by rw [hf, map_one, map_one])
      map_zero' := ψ.injective (by rw [hf, map_zero, map_zero])
      map_mul' := fun x y => ψ.injective (by rw [hf, map_mul, map_mul, hf, hf])
      map_add' := fun x y => ψ.injective (by rw [hf, map_add, map_add, hf, hf]) }
  exact ⟨d, hd, φ, ψ, fun i => c (.inr i), hf, fun i => hc (.inr i)⟩

/-- A family of coefficient fields for physical tables. After the port entries have
been chosen, one may enlarge their coefficient field to include the shrinking entries
without changing any of the identities already proved. -/
structure TableFields (𝕜 : Type) [Field 𝕜] where
  /-- The candidate fields indexed by a size parameter. -/
  carrier : ℕ → Type
  /-- Field operations for each parameter. -/
  [field : ∀ d, Field (carrier d)]
  /-- Transport an existing field and realize a finite list of additional entries. -/
  extend : ∀ {ι : Type} [Finite ι] (e : ℕ) (a : ι → 𝕜),
    ∃ d : ℕ, 0 < d ∧ ∃ (_ : carrier e →+* carrier d)
      (ψ : carrier d →+* 𝕜) (b : ι → carrier d), ∀ i, ψ (b i) = a i

attribute [instance] TableFields.field

/-- Keep the original coefficients, as for algebraic numbers in characteristic zero. -/
@[expose] def TableFields.constant (𝕜 : Type) [Field 𝕜] : TableFields 𝕜 where
  carrier _ := 𝕜
  extend _ a := ⟨1, by decide, RingHom.id _, RingHom.id _, a, fun _ => rfl⟩

/-- Realize all entries over one finite extension in positive characteristic. -/
@[expose] noncomputable def TableFields.galois (p : ℕ) [Fact p.Prime] :
    TableFields (AlgebraicClosure (ZMod p)) where
  carrier := GaloisField p
  extend e a := by
    let lift : GaloisField p e →ₐ[ZMod p] AlgebraicClosure (ZMod p) := IsAlgClosed.lift
    obtain ⟨d, hd, φ, ψ, b, _, hb⟩ := exists_joint_scalar_field lift.toRingHom a
    exact ⟨d, hd, φ, ψ, b, hb⟩

variable {I E S J : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
  [Fintype S] [DecidableEq S] [Finite J]

/-- One coefficient field supplies the exact bit-indexed matrices for an entire finite
family of wire covers. The extension degree may depend on that family. -/
theorem exists_finite_wire_tables {𝕜 : Type} [Field 𝕜] (𝒯 : TableFields 𝕜)
    (src dst : E → I) (a z : S → I) (b : J → E → ℕ)
    {κ : J → Type} [∀ j, Fintype (κ j)] (w : (j : J) → κ j → S → ℕ)
    (h : ∀ j, (binaryWireProduct 𝕜 src dst (b j)).CoveredBy
      (fun k => binaryWireProduct _ a z (w j k))) :
    ∃ d : ℕ, 0 < d ∧ ∃ L : (j : J) → (k : κ j) → (v : I) → WireEnds src dst (b j) v →
        ((e : {e // a e = v ∨ z e = v}) → BitString (w j k e.val)) → 𝒯.carrier d,
      ∀ j x, wireKernel src dst (b j) x =
        ∑ k, ∑ y : (e : S) → BitString (w j k e), ∏ v, L j k v (x v) (fun e => y e.val) := by
  classical
  choose tables ht using fun j => exists_entries_of_width_cover src dst a z (b j) (w j) (h j)
  let Entries := Σ j, Σ k : κ j, Σ v : I, WireEnds src dst (b j) v ×
    ((e : {e // a e = v ∨ z e = v}) → BitString (w j k e.val))
  let raw := fun (⟨j, k, v, x, y⟩ : Entries) => tables j k v x y
  obtain ⟨d, hd, _, φ, coeff, hφ⟩ := 𝒯.extend 1 raw
  refine ⟨d, hd, fun j k v x y => coeff ⟨j, k, v, x, y⟩, fun j x => ?_⟩
  have hc (j k v x y) : φ (coeff ⟨j, k, v, x, y⟩) = tables j k v x y :=
    hφ ⟨j, k, v, x, y⟩
  apply φ.injective
  simp only [wireKernel, map_prod, map_sum, apply_ite φ, map_one, map_zero, hc]
  exact ht j x

end Cslib.PartyTensor
