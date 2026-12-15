/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.WirePower
public import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# Bit-string entries of finite wire covers

A restriction of a wire tensor is a sum over a single shared bit string per supply edge.
The demand legs keep distinct exterior fields even when two endpoints have the same party.

A supply string is shared between the two ends, even for a loop.
`WireEnds` and `wireKernel` describe the two demand fields per edge.
`binaryWireProduct_coveredBy_iff` is an original characterization of covers by exact local
table identities.
-/

public section

namespace Cslib.PartyTensor

open Finset

variable {I E : Type} {K : Type*} [DecidableEq I] [Fintype E] [DecidableEq E] [CommSemiring K]

/-- The exterior demand fields at one party, including both ends of every incident loop. -/
abbrev WireEnds (src dst : E → I) (b : E → ℕ) (p : I) :=
  (e : E) → {j : Fin 2 // ![src e, dst e] j = p} → BitString (b e)

/-- Supply one string per incident edge, using that string at both ends of each loop. -/
@[expose] def WireEnds.ofIncident (src dst : E → I) (w : E → ℕ) (p : I)
    (x : (e : {e // src e = p ∨ dst e = p}) → BitString (w e.val)) :
    WireEnds src dst w p := fun e j => x ⟨e, by
  have h : p ∈ Set.range (![src e, dst e] : Fin 2 → I) := ⟨j.val, j.property⟩
  rw [Matrix.range_cons_cons_empty] at h
  exact Or.imp Eq.symm Eq.symm h⟩

private def incidentLeg (src dst : E → I) (w : E → ℕ) (p : I)
    (x : (e : {e // src e = p ∨ dst e = p}) → BitString (w e.val)) :
    (binaryWireProduct K src dst w).Index p := fun e j =>
  BitString.equivFin _ (WireEnds.ofIncident src dst w p x e j)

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
private theorem sum_wire_entries (src dst : E → I) (w : E → ℕ)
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

/-- The demand tensor on literal exterior fields: one equality indicator per edge. -/
@[expose] def wireKernel (src dst : E → I) (b : E → ℕ) (y : (p : I) → WireEnds src dst b p) : K :=
  ∏ e, if y (src e) e ⟨0, rfl⟩ = y (dst e) e ⟨1, rfl⟩ then 1 else 0

/-- A finite family of binary wire products covers the demand exactly when local tables
realize its kernel. A supply loop carries one shared string, while a demand loop tests
two independent exterior strings. Widths can be zero on either side. -/
theorem binaryWireProduct_coveredBy_iff {S : Type} [Fintype S] [DecidableEq S]
    {κ : Type} [Fintype κ] {src dst : E → I} {a z : S → I} {b : E → ℕ} {w : κ → S → ℕ} :
    (binaryWireProduct K src dst b).CoveredBy (fun k => binaryWireProduct K a z (w k)) ↔
    ∃ L : (k : κ) → (p : I) → WireEnds src dst b p →
        ((e : {e // a e = p ∨ z e = p}) → BitString (w k e.val)) → K,
      ∀ x, wireKernel src dst b x =
        ∑ k, ∑ y : (e : S) → BitString (w k e), ∏ p, L k p (x p) (fun e => y e.val) := by
  classical
  let leg (p : I) : WireEnds src dst b p ≃ (binaryWireProduct K src dst b).Index p :=
    Equiv.piCongrRight fun e => Equiv.arrowCongr (Equiv.refl _) (BitString.equivFin (b e))
  have hker (x) : wireKernel (K := K) src dst b x =
      (binaryWireProduct K src dst b).entry (fun p => leg p (x p)) := by
    apply prod_congr rfl
    intro e _
    rw [wire_entry]
    change _ = (if BitString.equivFin (b e) (x (src e) e ⟨0, rfl⟩) =
        BitString.equivFin (b e) (x (dst e) e ⟨1, rfl⟩) then (1 : K) else 0)
    simp
  constructor
  · rintro ⟨M, hm⟩
    refine ⟨fun k p x y => (M k).matrix p (leg p x) (incidentLeg _ _ _ p y), fun x => ?_⟩
    rw [hker, hm]
    exact sum_congr rfl fun k _ =>
      sum_wire_entries _ _ (w k) (fun p => (M k).matrix p (leg p (x p)))
  · rintro ⟨L, hL⟩
    -- Either end reads the shared string on the diagonal supporting a supply loop.
    let read (k : κ) (p : I) (y : (binaryWireProduct K a z (w k)).Index p)
        (e : {e // a e = p ∨ z e = p}) : BitString (w k e.val) :=
      (BitString.equivFin _).symm (y e.val
        (if h : a e.val = p then ⟨0, h⟩ else ⟨1, e.property.resolve_left h⟩))
    have hread (k p y) : read k p (incidentLeg a z (w k) p y) = y :=
      funext fun e => (BitString.equivFin _).symm_apply_apply (y e)
    refine ⟨fun k => ⟨fun p => Matrix.of fun x y => L k p ((leg p).symm x) (read k p y)⟩,
      fun u => ?_⟩
    obtain ⟨x, rfl⟩ := (Equiv.piCongrRight leg).surjective u
    refine (hker x).symm.trans ((hL x).trans (sum_congr rfl fun k _ => ?_))
    symm
    refine (sum_wire_entries a z (w k)
      (fun p y => L k p ((leg p).symm (leg p (x p))) (read k p y))).trans ?_
    simp only [Equiv.symm_apply_apply, hread]

-- Two exterior ends of a loop must agree. Selecting one shared supply label keeps the
-- identity valid even in characteristic two and when either loop has width zero.
private example (b w : ℕ) :
    (binaryWireProduct K (id : Unit → Unit) id (fun _ => b)).CoveredBy
      (fun _ : Unit => binaryWireProduct _ id id (fun _ => w)) := by
  classical
  refine binaryWireProduct_coveredBy_iff.mpr ⟨fun _ _ x y =>
    if y ⟨(), Or.inl rfl⟩ = 0 then
      (if x () ⟨0, rfl⟩ = x () ⟨1, rfl⟩ then 1 else 0) else 0, fun x => ?_⟩
  simp only [Fintype.sum_unique, Fintype.prod_unique]
  rw [sum_eq_single (0 : Unit → BitString w)]
  · simp [wireKernel]
  · exact fun y _ hy => ite_eq_right fun h => hy (funext fun _ => h)
  · simp

end Cslib.PartyTensor
