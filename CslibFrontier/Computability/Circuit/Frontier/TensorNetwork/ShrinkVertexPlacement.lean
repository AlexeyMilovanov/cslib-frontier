/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkRoleSites

/-!
# Moving whole old vertices in the shrinking layouts

The same placement applies to every incident label of an old tensor. At each new
position the thick and thin preimages have equal size. Their union contains
precisely the number of consumed lanes, independently of the order of the base.

## Main definitions

* `OldPosition` forgets the incident label, and `representative` supplies a canonical one.
* `relocate` places the old vertex at the site of its representative dart.

## Main results

* `relocate_oldPosition` identifies the placement of every incident dart.
* `card_relocate` gives the exact number of old vertices at a site.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

variable {X T L : Type*} {d : ℕ} (G : Geometry X T L d) [AddGroup T]

/-- An old vertex, with no incident-arc coordinate. -/
abbrev OldPosition (X T L : Type*) (d : ℕ) :=
  X × ((Fin (2 * d + 1) → Bool) × (Fin d × (T × L)))

/-- Forget the incident label of a dart. -/
@[expose] def oldPosition : Dart X T L d → OldPosition X T L d
  | ((x, _), lane) => (x, lane)

/-- Use the consumed lane slot as a representative incident label of the old vertex. -/
@[expose] def representative : OldPosition X T L d → Dart X T L d
  | (x, mask, h, lane) => ((x, h), mask, h, lane)

/-- Move the old tensor once, including all its incoming and outgoing fields. -/
@[expose] def relocate (first : Bool) (u : OldPosition X T L d) := G.place first (representative u)

/-- Every incident dart moves to the image of its actual old tensor. -/
theorem relocate_oldPosition (first : Bool) (e : Dart X T L d) :
    G.relocate first (oldPosition e) = G.place first e := rfl

private def thickCoordinates :
    OldPosition X T L d ≃ Position X T L × ((Fin (2 * d + 1) → Bool) × Fin d) where
  toFun
    | (x, mask, h, lane) => ((x, lane), mask, h)
  invFun
    | ((x, lane), mask, h) => (x, mask, h, lane)
  left_inv _ := rfl
  right_inv _ := rfl

private def thinCoordinates : OldPosition X T L d ≃ Bundle X T L d × (Fin (2 * d + 1) → Bool) where
  toFun
    | (x, mask, h, t, g) => (((x, h), t + G.offset x, g), mask)
  invFun
    | (((x, h), t, g), mask) => (x, mask, h, t - G.offset x, g)
  left_inv := by
    rintro ⟨x, mask, h, t, g⟩
    simp
  right_inv := by
    rintro ⟨⟨⟨x, h⟩, t, g⟩, mask⟩
    simp

private def vertexClass (flag : Bool) (u : OldPosition X T L d) :=
  G.thick (representative u) = flag

omit [AddGroup T] in
private theorem thickCount (v : Position X T L) :
    Nat.card {u // G.vertexClass true u ∧ packed (representative u) = v} =
      d * 2 ^ (2 * d + 1 - 1) := by
  let H := thickCoordinates (X := X) (T := T) (L := L) (d := d)
  change Nat.card {u // G.vertexClass true u ∧ (H u).1 = v} = _
  rw [Nat.card_congr (bundleResidualEquiv H v _)]
  let test (m : Fin (2 * d + 1) → Bool) := m (G.color v.1) = true
  change Nat.card {a : (Fin (2 * d + 1) → Bool) × Fin d // test a.1} = _
  rw [Nat.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (p := test)), Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]
  simp only [test, card_one_endpoint, Fintype.card_fin]

private theorem thinCount (first : Bool) (v : Position X T L) :
    Nat.card {u // G.vertexClass false u ∧ G.thinSite first (representative u) = v} =
      d * 2 ^ (2 * d + 1 - 1) := by
  let H := G.thinCoordinates
  let p := G.vertexClass false
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p
    (fun u => G.thinSite first (representative u) = v))]
  apply card_projected (fun u : Subtype p => (H u.val).1) (G.endSlots first) v
  intro b
  rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p (fun u => (H u).1 = b)),
    Nat.card_congr (bundleResidualEquiv H b p)]
  change Nat.card {mask : Fin (2 * d + 1) → Bool // mask (G.color (bundleBase b)) = false} = _
  rw [Nat.card_eq_fintype_card, card_one_endpoint, Fintype.card_fin]

/-- The number of old vertices at each site equals the packing ratio in either layout. -/
theorem card_relocate (first : Bool) (v : Position X T L) :
    Nat.card {u // G.relocate first u = v} = 2 ^ (2 * d + 1) * d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [OldPosition]
  let eqv : {u // G.relocate first u = v} ≃
      {u // G.vertexClass true u ∧ packed (representative u) = v} ⊕
        {u // G.vertexClass false u ∧ G.thinSite first (representative u) = v} := by
    let p (u : OldPosition X T L d) := G.relocate first u = v
    let t (u : OldPosition X T L d) := G.thick (representative u) = true
    refine (Equiv.sumCompl fun u : Subtype p => t u.val).symm.trans
      (Equiv.sumCongr ((Equiv.subtypeSubtypeEquivSubtypeInter p t).trans ?_)
        ((Equiv.subtypeSubtypeEquivSubtypeInter p (fun u => ¬t u)).trans ?_))
    all_goals
      refine Equiv.subtypeEquivRight fun u => ?_
      cases h : G.thick (representative u) <;> simp [p, t, vertexClass, relocate, place, h]
  have hp : d * 2 ^ (2 * d + 1 - 1) ≠ 0 := Nat.mul_ne_zero hd.ne' (pow_ne_zero _ two_ne_zero)
  have := Nat.finite_of_card_ne_zero ((G.thickCount v).trans_ne hp)
  have := Nat.finite_of_card_ne_zero ((G.thinCount first v).trans_ne hp)
  rw [Nat.card_congr eqv, Nat.card_sum, G.thickCount, G.thinCount, Nat.add_sub_cancel,
    pow_succ, ← Nat.mul_add, ← Nat.mul_two, Nat.mul_comm d]

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry
