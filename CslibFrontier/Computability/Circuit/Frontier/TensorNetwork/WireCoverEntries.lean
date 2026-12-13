/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Prices.Law
public import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# Bit-string entries of finite wire covers

A restriction of a wire tensor is a sum over a single shared bit string per supply edge.
The demand legs keep distinct exterior fields even when two endpoints have the same party.

`incidentLeg` selects a party's supply strings and `sum_wire_entries` contracts the supply.
`WireEnds` and `wireKernel` describe the two demand fields per edge.
`exists_entries_of_width_cover` writes the kernel as a sum of products of local tables.
-/

public section

namespace Cslib.PartyTensor

open Finset
open Circuits.Arithmetic.Separation.Prices (binaryWireProduct)

variable {I E : Type} {K : Type*} [DecidableEq I] [Fintype E] [DecidableEq E] [CommSemiring K]

/-- Supply index at a party when every incident wire carries one shared bit string. -/
@[expose] def incidentLeg (src dst : E → I) (w : E → ℕ) (p : I)
    (x : (e : {e // src e = p ∨ dst e = p}) → BitString (w e.val)) :
    (binaryWireProduct K src dst w).Index p := fun e j =>
  BitString.equivFin _ (x ⟨e, by
    obtain ⟨j, hj⟩ := j
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr hj⟩)

omit [Fintype E] [DecidableEq E] in
/-- The placed wire is the equality indicator on its two endpoint coordinates. -/
private theorem wire_entry (d : ℕ) (src dst : I) (y : ∀ p, (wire K d src dst).Index p) :
    (wire K d src dst).entry y =
      @ite K _ (instDecidableEqFin d (y src ⟨0, rfl⟩) (y dst ⟨1, rfl⟩)) 1 0 :=
  unit_two_entry (K := K) (fun j => y (![src, dst] j) ⟨j, rfl⟩)

private def endpoints (src dst : E → I) (w : E → ℕ) :
    ((p : I) → (binaryWireProduct K src dst w).Index p) ≃
      ((e : E) → Fin 2 → Fin (2 ^ w e)) :=
  (Equiv.piComm fun p e => {j : Fin 2 // ![src e, dst e] j = p} → Fin (2 ^ w e)).trans
    (Equiv.piCongrRight fun e =>
      (Equiv.piCongrFiberwise (γ₁ := fun _ => Fin (2 ^ w e))
        (f := (![src e, dst e] : Fin 2 → I)) fun _ => Equiv.refl _).symm)

variable [Fintype I]

/-- Contracting arbitrary local matrices against the binary wires sums only one string per
edge. Each local factor sees precisely the edges incident at its party. -/
theorem sum_wire_entries (src dst : E → I) (w : E → ℕ)
    (L : (p : I) → (binaryWireProduct K src dst w).Index p → K) :
    (∑ y, (∏ p, L p (y p)) * (binaryWireProduct K src dst w).entry y) =
      ∑ z : (e : E) → BitString (w e), ∏ p, L p (incidentLeg src dst w p (fun e => z e.val)) := by
  classical
  let g (z : (e : E) → Fin 2 → Fin (2 ^ w e)) := ∏ p, L p ((endpoints src dst w).symm z p)
  calc
    _ = ∑ z, g z * ∏ e, (unit K (Fin 2) (2 ^ w e)).entry (z e) := by
      refine Fintype.sum_equiv (endpoints src dst w) _ _ fun y => ?_
      simp only [g, Equiv.symm_apply_apply]
      rfl
    _ = _ := by
      rw [sum_mul_prod_unit]
      symm
      exact Fintype.sum_equiv (Equiv.piCongrRight fun e => BitString.equivFin (w e))
        _ _ fun _ => rfl

/-- The exterior demand fields at one party, including both ends of every incident loop. -/
abbrev WireEnds (src dst : E → I) (b : E → ℕ) (p : I) :=
  (e : E) → {j : Fin 2 // ![src e, dst e] j = p} → BitString (b e)

/-- The demand tensor on literal exterior fields: one equality indicator per edge. -/
@[expose] def wireKernel (src dst : E → I) (b : E → ℕ) (y : (p : I) → WireEnds src dst b p) : K :=
  ∏ e, if y (src e) e ⟨0, rfl⟩ = y (dst e) e ⟨1, rfl⟩ then 1 else 0

/-- A cover indexed by any finite type between binary wire products yields tables on
explicit exterior and incident bit strings, including zero-width wires and self-loops. -/
theorem exists_entries_of_width_cover {S : Type} [Fintype S] [DecidableEq S]
    {κ : Type} [Fintype κ]
    (src dst : E → I) (a z : S → I) (b : E → ℕ) (w : κ → S → ℕ)
    (h : (binaryWireProduct K src dst b).CoveredBy (fun k => binaryWireProduct K a z (w k))) :
    ∃ L : (k : κ) → (p : I) → WireEnds src dst b p →
        ((e : {e // a e = p ∨ z e = p}) → BitString (w k e.val)) → K,
      ∀ x, wireKernel src dst b x =
        ∑ k, ∑ y : (e : S) → BitString (w k e), ∏ p, L k p (x p) (fun e => y e.val) := by
  classical
  let leg (p : I) (x : WireEnds src dst b p) : (binaryWireProduct K src dst b).Index p :=
    fun e j => BitString.equivFin _ (x e j)
  obtain ⟨M, hm⟩ := h
  refine ⟨fun k p x y => M k p (leg p x) (incidentLeg _ _ _ p y), fun x => ?_⟩
  have hker : wireKernel src dst b x =
      (binaryWireProduct K src dst b).entry (fun p => leg p (x p)) := by
    apply prod_congr rfl
    intro e _
    rw [wire_entry]
    change _ = (if BitString.equivFin (b e) (x (src e) e ⟨0, rfl⟩) =
        BitString.equivFin (b e) (x (dst e) e ⟨1, rfl⟩) then (1 : K) else 0)
    simp
  rw [hker, hm]
  exact sum_congr rfl fun k _ => sum_wire_entries _ _ (w k) (fun p => M k p (leg p (x p)))

end Cslib.PartyTensor
