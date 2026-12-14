/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PortRefreshConversion
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartyConversion

/-!
# A common coefficient field for shrinking and refreshing

The two kinds of base table must be evaluated in one field before iterating the
compressor. Adjoin all coefficients of the finitely many six-party equations along with
the entire coefficient field already supporting the port tables. Evaluation over the resulting
extension preserves both kinds of identity.

## Main definitions

* `RefreshTable.map` transports all entries using a single coefficient homomorphism.

## Main results

* `Represents.map` preserves the identity of a port table.
* `exists_binary_compressor_tables` chooses one field for all the required identities.
-/

@[expose] public section

namespace Cslib.RotationMap.RefreshTable

variable {V D : Type} {K F : Type*} {G : RotationMap V D} {b : RefreshTie V → ℕ}
  [CommSemiring K] [CommSemiring F]

/-- Apply a coefficient homomorphism to every port table, retaining its widths and term count. -/
def map (S : RefreshTable G b K) (φ : K →+* F) : RefreshTable G b F where
  count := S.count
  width := S.width
  entry k v x y := φ (S.entry k v x y)

/-- A true port table identity stays true in the common field. -/
theorem Represents.map [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    {S : RefreshTable G b K} (h : S.Represents) (φ : K →+* F) : (S.map φ).Represents := by
  intro y
  have he := congrArg φ (h y)
  simp only [PartyTensor.wireKernel, map_prod, map_sum, apply_ite φ, map_one, map_zero] at he
  exact he

end Cslib.RotationMap.RefreshTable

namespace Cslib.Circuits.Frontier.SixPartyLayout

open RotationMap PartyTensor

/-- One coefficient field simultaneously solves all six-party equations
and represents every port base table. The extension embedding gives the actual entries of
the transported port tables, so the same scalars can be reused throughout a block. -/
theorem exists_binary_compressor_tables {𝕜 : Type} [Field 𝕜] (𝒯 : TableFields 𝕜)
    {I V D : Type} {J : Type*} [Finite I] [Fintype V]
    [DecidableEq V] [Fintype D] [DecidableEq D] {G : RotationMap V D} {n : ℕ}
    (shape : I → BaseShape) (base : I → Demand → ℕ)
    (h : ∀ i, ∃ a : EntryIndex (shape i).width (base i) → 𝕜,
      ∀ x, MvPolynomial.eval₂ (Int.castRingHom _) a ((shape i).equation (base i) x) = 0)
    (port : J → RefreshTie V → ℕ) (S : (j : J) → RefreshTable G (port j) (𝒯.carrier n))
    (hS : ∀ j, (S j).Represents) :
    ∃ d : ℕ, 0 < d ∧ ∃ (φ : 𝒯.carrier n →+* 𝒯.carrier d)
      (a : (i : I) → EntryIndex (shape i).width (base i) → 𝒯.carrier d),
      (∀ i x, MvPolynomial.eval₂ (Int.castRingHom _) (a i)
        ((shape i).equation (base i) x) = 0) ∧
        ∀ j, ((S j).map φ).Represents := by
  classical
  choose raw hraw using h
  let values (x : Σ i, EntryIndex (shape i).width (base i)) := raw x.1 x.2
  obtain ⟨d, hd, φ, ψ, b, hb⟩ := 𝒯.extend n values
  let a (i : I) (k : EntryIndex (shape i).width (base i)) := b ⟨i, k⟩
  refine ⟨d, hd, φ, a, fun i x => ψ.injective ?_, fun j => (hS j).map φ⟩
  rw [map_zero, MvPolynomial.hom_eval₂]
  have hi (k) : ψ (a i k) = raw i k := hb ⟨i, k⟩
  have hcast : ψ.comp (Int.castRingHom (𝒯.carrier d)) = Int.castRingHom _ :=
    Subsingleton.elim _ _
  simp only [hi, hcast]
  exact hraw i x

end Cslib.Circuits.Frontier.SixPartyLayout
