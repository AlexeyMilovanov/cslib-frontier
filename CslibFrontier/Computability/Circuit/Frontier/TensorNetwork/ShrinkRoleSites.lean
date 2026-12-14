/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkBundleFibers

/-!
# Placing the original positions and counting bundle endpoints

A motif is an actual old arc with at least one thin end. Its designated thin end selects
one bundle. The two ends of that bundle are the A and B sites. Both layouts place a
whole old position at a single new site, independently of its incident arc label.

## Main definitions

* `Geometry` records the routing, coloring and lane transport of the old graph.
* `Geometry.place` places the old vertex in either layout.
* `Geometry.assignedBundle` assigns each motif to its designated thin endpoint's bundle.

## Main results

* `Geometry.place_thinEnd` identifies the site of the designated thin endpoint.
* `Geometry.card_assignedBundle` counts the motifs assigned to each bundle.
* `Geometry.card_bundleEnd` counts each type of bundle endpoint at every site.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

/-- A shrinking step with the actual routing data of the old graph. -/
structure Geometry (X T L : Type*) (d : ℕ) where
  /-- Permutation from outgoing to incoming base slots. -/
  base : Equiv.Perm (X × Fin d)
  /-- Color selecting the thickness bit of each vertex. -/
  color : X → Fin (2 * d + 1)
  /-- Adjacent bases have different colors. -/
  proper : ∀ e, color (base e).1 ≠ color e.1
  /-- Translation of the color bits along each old arc. -/
  mask : X × Fin d → Fin (2 * d + 1) → Bool
  /-- Transport of the consumed slot coordinate. -/
  slots : X × Fin d → Equiv.Perm (Fin d)
  /-- Transport of the tag coordinate. -/
  tags : X × Fin d → Equiv.Perm T
  /-- Transport of the remaining lane. -/
  rest : X × Fin d → Equiv.Perm L
  /-- Offset used when a thin position chooses its bundle. -/
  offset : X → T

namespace Geometry

variable {X T L : Type*} {d : ℕ} (G : Geometry X T L d)

/-- An incident label and all lane coordinates of an old position. -/
abbrev Dart (X T L : Type*) (d : ℕ) := ShrinkDart X (Fin (2 * d + 1)) (Fin d) T L
/-- A base arc with its packed tag and remaining lane. -/
abbrev Bundle (X T L : Type*) (d : ℕ) := (X × Fin d) × (T × L)
/-- A vertex after the shrinking step. -/
abbrev Position (X T L : Type*) := X × (T × L)

/-- Dart transport on the old graph including all its lane coordinates. -/
def move : Equiv.Perm (Dart X T L d) := oldDartRoute G.base G.mask G.slots G.tags G.rest

/-- The old endpoint's thickness. -/
abbrev thick := isThick (T := T) (L := L) (H := Fin d) G.color

/-- Original position with the consumed mask and slot dropped, for a thick endpoint. -/
def packed : Dart X T L d → Position X T L
  | ((x, _), _, _, t, g) => (x, t, g)

/-- Number all bundles by the position and slot at the chosen end, source for `true`
and destination for `false`. -/
def endSlots (first : Bool) : Bundle X T L d ≃ Position X T L × Fin d :=
  let order : Bundle X T L d ≃ Position X T L × Fin d :=
    { toFun := fun ((x, i), lane) => ((x, lane), i)
      invFun := fun ((x, lane), i) => ((x, i), lane)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  if first then order else
    (Equiv.prodShear G.base fun e => (G.tags e).prodCongr (G.rest e)).trans order

variable [AddGroup T]

/-- Number the old position's potential thin-end bundle using its own lane slot. -/
def key (e : Dart X T L d) : Bundle X T L d := (atBundle G.offset e).1

/-- Thin endpoints select the indicated end of their bundle in the common layout. -/
def thinSite (first : Bool) (e : Dart X T L d) : Position X T L :=
  (G.endSlots first (G.key e)).1

/-- Placement of a whole original vertex, agreeing for all incident labels. -/
def place (first : Bool) (e : Dart X T L d) : Position X T L :=
  if G.thick e then packed e else G.thinSite first e

/-- A demand between roles C and D, indexed by its original outgoing dart. -/
abbrev Motif := {e : Dart X T L d // G.thick e = false ∨ G.thick (G.move e) = false}

/-- Source of the CD demand, choosing the old source on thin–thin arcs. -/
def thinEnd (m : G.Motif) : Dart X T L d := if G.thick m.val then G.move m.val else m.val

/-- The opposite old endpoint of a CD occurrence. -/
def otherEnd (m : G.Motif) : Dart X T L d := if G.thick m.val then m.val else G.move m.val

/-- The bundle containing this occurrence of a demand between C and D. -/
def assignedBundle (m : G.Motif) := G.key (G.thinEnd m)

/-- The layout places C precisely at its selected bundle end. -/
theorem place_thinEnd (first : Bool) (m : G.Motif) :
    G.place first (G.thinEnd m) = (G.endSlots first (G.assignedBundle m)).1 := by
  have hm := m.property
  unfold place thinEnd assignedBundle thinSite
  cases h : G.thick m.val <;> simp_all [thinEnd]

/-- The designated thin-end map has exactly three quarters of the consumed lane
count in every bundle. -/
theorem card_assignedBundle (b : Bundle X T L d) :
    Nat.card {m : G.Motif // G.assignedBundle m = b} = 3 * (2 ^ (2 * d + 1) * d / 4) := by
  refine (Nat.card_congr ?_).trans (card_assignedFiber G.base G.color G.proper G.mask
    G.slots G.tags G.rest G.offset b)
  refine (Equiv.subtypeSubtypeEquivSubtypeExists _ _).trans (Equiv.subtypeEquivRight ?_)
  intro e
  change (∃ _ : G.thick e = false ∨ G.thick (G.move e) = false,
    G.key (if G.thick e then G.move e else e) = b) ↔ Belongs G.move G.thick G.key b e
  cases h : G.thick e <;> simp [Belongs, h]

/-- Projecting a uniformly counted bundle family to a site multiplies its multiplicity
by the number of incident slots. If one bundle above the site has an infinite fiber,
the site fiber is also infinite and both natural cardinalities vanish. -/
theorem card_projected {M B P : Type*} (key : M → B) (ord : B ≃ P × Fin d)
    (v : P) (q : ℕ) (hcount : ∀ b, Nat.card {m // key m = b} = q) :
    Nat.card {m // (ord (key m)).1 = v} = d * q := by
  let eqv : {m : M // (ord (key m)).1 = v} ≃
      Σ i : Fin d, {m : M // key m = ord.symm (v, i)} :=
    { toFun := fun ⟨m, hm⟩ => ⟨(ord (key m)).2, m,
        ord.injective (by simp [← hm])⟩
      invFun := fun ⟨i, m, hm⟩ => ⟨m, by simp [hm]⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨i, m, hm⟩
        have hi : (ord (key m)).2 = i := by simp [hm]
        cases hi
        rfl }
  rw [Nat.card_congr eqv]
  by_cases hf : ∀ i : Fin d, Finite {m : M // key m = ord.symm (v, i)}
  · rw [Nat.card_sigma]
    simp only [hcount, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  obtain ⟨i, hi⟩ := not_forall.mp hf
  have : Infinite {m : M // key m = ord.symm (v, i)} := ⟨hi⟩
  have : Infinite (Σ i : Fin d, {m : M // key m = ord.symm (v, i)}) :=
    Infinite.of_injective (Sigma.mk i) sigma_mk_injective
  rw [← hcount (ord.symm (v, i)), Nat.card_eq_zero_of_infinite,
    Nat.card_eq_zero_of_infinite, Nat.mul_zero]

/-- Count A occurrences at a source site or B occurrences at a destination site.
Each site has exactly `d` bundles in either numbering. -/
theorem card_bundleEnd (first : Bool) (v : Position X T L) :
    Nat.card {m : G.Motif // (G.endSlots first (G.assignedBundle m)).1 = v} =
      d * (3 * ((2 ^ (2 * d + 1) * d) / 4)) := by
  exact card_projected G.assignedBundle (G.endSlots first) v _ G.card_assignedBundle

end Geometry

end Cslib.Circuits.Frontier.ShrinkPacking
