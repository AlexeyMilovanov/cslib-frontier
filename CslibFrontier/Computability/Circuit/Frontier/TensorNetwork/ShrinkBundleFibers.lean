/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkEndpointCounts
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Which physical old arcs belong to a shrinking bundle

A non-thick–thick wire is assigned at its thin end, with the outgoing end winning
when both are thin. The directed base permutation and the translated mask bits give
an explicit bijection from the actual assigned arcs to the counted incidence types.

## Main definitions

* `Belongs` assigns a dart to its thin endpoint, preferring its source when both are thin.
* `assignedFiberEquiv` identifies the assigned darts with the counted mask and slot choices.

## Main results

* `card_assignedFiber` counts the three kinds of dart with a thin endpoint.
* `card_thickFiber` counts the complementary thick pairs in source order.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

variable {E B A : Type*}

/-- Membership of an old arc in a specified thin-end bundle. -/
def Belongs (move : Equiv.Perm E) (thick : E → Bool) (key : E → B) (b : B) (e : E) : Prop :=
  if thick e then thick (move e) = false ∧ key (move e) = b else key e = b

/-- Split by whether the bundle owns the outgoing or the incoming end. -/
def splitAtThin (move : Equiv.Perm E) (thick : E → Bool) (key : E → B) (b : B) :
    {e // Belongs move thick key b e} ≃ {e // thick e = false ∧ key e = b} ⊕
      {z // (thick z = false ∧ thick (move.symm z) = true) ∧ key z = b} where
  toFun := fun ⟨e, he⟩ => if h : thick e then
    .inr ⟨move e, by simpa [Belongs, h] using he⟩
    else .inl ⟨e, by simpa [Belongs, h] using he⟩
  invFun
    | .inl ⟨e, he, hkey⟩ => ⟨e, by simpa [Belongs, he] using hkey⟩
    | .inr ⟨z, ⟨hz, hs⟩, hkey⟩ => ⟨move.symm z, by simp [Belongs, hz, hs, hkey]⟩
  left_inv := by
    rintro ⟨e, he⟩
    cases h : thick e <;> simp [h]
  right_inv := by
    rintro (⟨e, he, hkey⟩ | ⟨z, ⟨hz, hs⟩, hkey⟩) <;> simp [*]

/-- Recover the residual coordinates of a constrained fiber in a product numbering. -/
def bundleResidualEquiv (atEnd : E ≃ B × A) (b : B) (p : E → Prop) :
    {e // p e ∧ (atEnd e).1 = b} ≃ {a // p (atEnd.symm (b, a))} where
  toFun := fun ⟨e, h, hb⟩ => ⟨(atEnd e).2, by simpa [← hb] using h⟩
  invFun := fun ⟨a, h⟩ => ⟨atEnd.symm (b, a), h, by simp⟩
  left_inv := by rintro ⟨e, h, hb⟩; apply Subtype.ext; simp [← hb]
  right_inv := by rintro ⟨a, h⟩; apply Subtype.ext; simp

/-- Base dart, color bits, assigned lane slot, binary tag, and remaining lane. -/
abbrev ShrinkDart (X C H T L : Type*) := (X × H) × ((C → Bool) × (H × (T × L)))

/-- Number the bundle assigned to an endpoint by its own lane slot. Only its tag
receives the base offset. The residual pair identifies the incident slot and full mask. -/
def atBundle {X C H T L : Type*} [AddGroup T] (offset : X → T) :
    ShrinkDart X C H T L ≃ ((X × H) × (T × L)) × (H × (C → Bool)) where
  toFun
    | ((x, i), mask, h, t, g) => (((x, h), t + offset x, g), i, mask)
  invFun
    | (((x, h), t, g), i, mask) => ((x, i), mask, h, t - offset x, g)
  left_inv := by rintro ⟨⟨x, i⟩, mask, h, t, g⟩; simp
  right_inv := by rintro ⟨⟨⟨x, h⟩, t, g⟩, i, mask⟩; simp

/-- XOR translation on the consumed color bits. -/
def maskTranslation {C : Type*} (bits : C → Bool) : Equiv.Perm (C → Bool) where
  toFun m c := xor (m c) (bits c)
  invFun m c := xor (m c) (bits c)
  left_inv m := funext fun c => by simp
  right_inv m := funext fun c => by simp

/-- The old physical routing can translate every lane coordinate on each base arc.
Arbitrary permutations of the slot, tag or residual lane do not affect endpoint counts. -/
def oldDartRoute {X C H T L : Type*} (base : Equiv.Perm (X × H))
    (mask : X × H → C → Bool) (slots : X × H → Equiv.Perm H)
    (tags : X × H → Equiv.Perm T) (rest : X × H → Equiv.Perm L) :
    Equiv.Perm (ShrinkDart X C H T L) :=
  Equiv.prodShear base fun e =>
    (maskTranslation (mask e)).prodCongr ((slots e).prodCongr ((tags e).prodCongr (rest e)))

/-- Read the thickness of this endpoint at the color of its own base vertex. -/
def isThick {X C H T L : Type*} (color : X → C) : ShrinkDart X C H T L → Bool
  | ((x, _), mask, _) => mask (color x)

variable {X T L : Type*} [AddGroup T] {d : ℕ}

/-- Source base vertex of a labeled bundle. -/
def bundleBase : (X × Fin d) × (T × L) → X
  | ((x, _), _) => x

/-- The actual directed wires assigned to a specified bundle are in bijection with the
outgoing thin and incoming mixed incidences, at the translated masks of their true arcs. -/
def assignedFiberEquiv (base : Equiv.Perm (X × Fin d)) (color : X → Fin (2 * d + 1))
    (mask : X × Fin d → Fin (2 * d + 1) → Bool) (slots : X × Fin d → Equiv.Perm (Fin d))
    (tags : X × Fin d → Equiv.Perm T) (rest : X × Fin d → Equiv.Perm L)
    (offset : X → T) (b : (X × Fin d) × (T × L)) :
    {e // Belongs (oldDartRoute base mask slots tags rest) (isThick color)
      (fun e => (atBundle offset e).1) b e} ≃
      Assigned d (color (bundleBase b)) (fun i => color (base.symm (bundleBase b, i)).1)
        (fun i => mask (base.symm (bundleBase b, i))) :=
  let move := oldDartRoute base mask slots tags rest
  let atEnd := atBundle (C := Fin (2 * d + 1)) (L := L) (H := Fin d) offset
  let thick := isThick (T := T) (L := L) (H := Fin d) color
  (splitAtThin move thick (fun e => (atEnd e).1) b).trans <|
    Equiv.sumCongr
      ((bundleResidualEquiv atEnd b (fun e => thick e = false)).trans
        { toFun := fun ⟨⟨i, m⟩, hm⟩ => (i, ⟨m, hm⟩)
          invFun := fun (i, ⟨m, hm⟩) => ⟨(i, m), hm⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl })
      ((bundleResidualEquiv atEnd b
        (fun e => thick e = false ∧ thick (move.symm e) = true)).trans
        { toFun := fun ⟨⟨i, m⟩, hm⟩ => ⟨i, m, Prod.ext hm.1 hm.2⟩
          invFun := fun ⟨i, ⟨m, hm⟩⟩ =>
            ⟨(i, m), congrArg Prod.fst hm, congrArg Prod.snd hm⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl })

/-- Every actual assigned CD fiber has exactly three quarters of the consumed lanes. -/
theorem card_assignedFiber (base : Equiv.Perm (X × Fin d))
    (color : X → Fin (2 * d + 1)) (proper : ∀ e, color (base e).1 ≠ color e.1)
    (mask : X × Fin d → Fin (2 * d + 1) → Bool) (slots : X × Fin d → Equiv.Perm (Fin d))
    (tags : X × Fin d → Equiv.Perm T) (rest : X × Fin d → Equiv.Perm L)
    (offset : X → T) (b : (X × Fin d) × (T × L)) :
    Nat.card {e // Belongs (oldDartRoute base mask slots tags rest) (isThick color)
      (fun e => (atBundle offset e).1) b e} = 3 * ((2 ^ (2 * d + 1) * d) / 4) := by
  rw [Nat.card_congr (assignedFiberEquiv base color mask slots tags rest offset b),
    Nat.card_eq_fintype_card]
  apply card_assigned
  intro i
  simpa using proper (base.symm (bundleBase b, i))

/-- Keep the original outgoing incidence, tag and residual lane when numbering a
thick–thick bundle. Its mask and consumed slot range over the entire bundle. -/
def atThickBundle {C : Type*} :
    ShrinkDart X C (Fin d) T L ≃ ((X × Fin d) × (T × L)) × ((C → Bool) × Fin d) where
  toFun
    | (a, mask, h, t, g) => ((a, t, g), mask, h)
  invFun
    | ((a, t, g), mask, h) => (a, mask, h, t, g)
  left_inv _ := rfl
  right_inv _ := rfl

omit [AddGroup T] in
/-- Exactly one quarter of the consumed lanes give actual thick–thick wires in the
source ordering of each base dart. Their destination mask is translated by that dart. -/
theorem card_thickFiber (base : Equiv.Perm (X × Fin d))
    (color : X → Fin (2 * d + 1)) (proper : ∀ e, color (base e).1 ≠ color e.1)
    (mask : X × Fin d → Fin (2 * d + 1) → Bool) (slots : X × Fin d → Equiv.Perm (Fin d))
    (tags : X × Fin d → Equiv.Perm T) (rest : X × Fin d → Equiv.Perm L)
    (b : (X × Fin d) × (T × L)) :
    let move := oldDartRoute base mask slots tags rest
    Nat.card {e // (isThick color e = true ∧ isThick color (move e) = true) ∧
      (atThickBundle e).1 = b} = (2 ^ (2 * d + 1) * d) / 4 := by
  dsimp only
  let move := oldDartRoute base mask slots tags rest
  let p e := isThick color e = true ∧ isThick color (move e) = true
  let test := endpointBits (color (bundleBase b)) (color (base b.1).1) (mask b.1)
  let eqv : {a // p (atThickBundle.symm (b, a))} ≃
      {m : Fin (2 * d + 1) → Bool // test m = (true, true)} × Fin d :=
    { toFun := fun ⟨⟨m, i⟩, hm⟩ => (⟨m, Prod.ext hm.1 hm.2⟩, i)
      invFun := fun (⟨m, hm⟩, i) => ⟨(m, i), congrArg Prod.fst hm, congrArg Prod.snd hm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr ((bundleResidualEquiv atThickBundle b p).trans eqv), Nat.card_eq_fintype_card]
  exact card_endpoint_slots _ _ (proper b.1).symm _ _ _

end Cslib.Circuits.Frontier.ShrinkPacking
