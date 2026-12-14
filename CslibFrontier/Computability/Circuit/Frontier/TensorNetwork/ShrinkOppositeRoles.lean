/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkRoleSites
import Mathlib.Basic.Finite.Sum

/-!
# Counting the opposite endpoints of the shrinking motifs

A thick opposite endpoint occurs on a mixed wire in either orientation. A thin
opposite endpoint is the destination of a thin–thin wire and uses its own bundle.
Each class contributes one quarter of the consumed lanes at every incident slot.

## Main results

* `card_otherEnd` counts the opposite endpoints at a given site in either layout.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

variable {X T L : Type*} {d : ℕ} (G : Geometry X T L d)

private def step (forward : Bool) := if forward then G.move else G.move.symm

private def baseStep (forward : Bool) := if forward then G.base else G.base.symm

private def stepMask (forward : Bool) (a : X × Fin d) :=
  G.mask (if forward then a else G.base.symm a)

private theorem different (f : Bool) (a : X × Fin d) :
    G.color a.1 ≠ G.color (G.baseStep f a).1 := by
  cases f
  · simpa [baseStep] using G.proper (G.base.symm a)
  · exact (G.proper a).symm

private def pattern (forward x y : Bool) (e : Dart X T L d) :=
  G.thick e = x ∧ G.thick (G.step forward e) = y

private theorem card_packedBundle (f x y : Bool) (b : Bundle X T L d) :
    Nat.card {e // G.pattern f x y e ∧ (atThickBundle e).1 = b} =
      (2 ^ (2 * d + 1) * d) / 4 := by
  let test := endpointBits (G.color (bundleBase b)) (G.color (G.baseStep f b.1).1)
    (G.stepMask f b.1)
  have bits (m : Fin (2 * d + 1) → Bool) (h : Fin d) :
      G.pattern f x y (atThickBundle.symm (b, m, h)) ↔ test m = (x, y) := by
    rw [Prod.ext_iff]
    cases f <;> rfl
  let eqv : {a // G.pattern f x y (atThickBundle.symm (b, a))} ≃
      {m // test m = (x, y)} × Fin d :=
    (Equiv.subtypeEquivRight fun a : (Fin (2 * d + 1) → Bool) × Fin d =>
      bits a.1 a.2).trans (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun m => test m = (x, y)))
  rw [Nat.card_congr ((bundleResidualEquiv atThickBundle b _).trans eqv), Nat.card_eq_fintype_card]
  exact card_endpoint_slots _ _ (G.different f b.1) _ _ _

private theorem card_thinBundle [AddGroup T] (b : Bundle X T L d) :
    Nat.card {e // G.pattern false false false e ∧ G.key e = b} =
      (2 ^ (2 * d + 1) * d) / 4 := by
  let a (i : Fin d) := (bundleBase b, i)
  let test (i : Fin d) := endpointBits (G.color (bundleBase b))
    (G.color (G.baseStep false (a i)).1) (G.stepMask false (a i))
  let eqv : {w // G.pattern false false false ((atBundle G.offset).symm (b, w))} ≃
      Σ i : Fin d, {m // test i m = (false, false)} :=
    (Equiv.subtypeEquivRight fun _ => Prod.ext_iff.symm).trans
      (Equiv.subtypeProdEquivSigmaSubtype fun i m => test i m = (false, false))
  unfold Geometry.key
  rw [Nat.card_congr ((bundleResidualEquiv (atBundle G.offset) b _).trans eqv),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hc (i : Fin d) : Fintype.card {m // test i m = (false, false)} = 2 ^ (2 * d + 1 - 2) := by
    simpa only [Fintype.card_fin] using
      card_endpoint _ _ (G.different false (a i)) (G.stepMask false (a i)) false false
  have hslots := card_endpoint_slots _ _ (G.different false b.1) (G.stepMask false b.1)
    false false
  rw [Fintype.card_prod, card_endpoint _ _ (G.different false b.1)] at hslots
  simpa only [hc, Fintype.card_fin, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
    Nat.mul_comm d] using hslots

private theorem card_mixedSite (f : Bool) (v : Position X T L) :
    Nat.card {e // G.pattern f true false e ∧ packed e = v} =
      d * ((2 ^ (2 * d + 1) * d) / 4) := by
  let p := G.pattern f true false
  let key (e : Subtype p) := (atThickBundle e.val).1
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p (fun e => packed e = v))]
  apply card_projected key (G.endSlots true) v
  intro b
  rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p (fun e => (atThickBundle e).1 = b))]
  exact G.card_packedBundle f true false b

variable [AddGroup T]

private theorem card_thinSite (first : Bool) (v : Position X T L) :
    Nat.card {e // G.pattern false false false e ∧ G.thinSite first e = v} =
      d * ((2 ^ (2 * d + 1) * d) / 4) := by
  let p := G.pattern false false false
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p (fun e => G.thinSite first e = v))]
  apply card_projected (fun e : Subtype p => G.key e.val) (G.endSlots first) v
  intro b
  rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p (fun e => G.key e = b))]
  exact G.card_thinBundle b

private def splitOther (first : Bool) (v : Position X T L) :
    {m : G.Motif // G.place first (G.otherEnd m) = v} ≃
      {e // G.pattern true true false e ∧ packed e = v} ⊕
        {z // G.pattern false true false z ∧ packed z = v} ⊕
          {z // G.pattern false false false z ∧ G.thinSite first z = v} where
  toFun := fun ⟨⟨e, hm⟩, hv⟩ =>
    if h : G.thick e then .inl ⟨e, ⟨h, hm.resolve_left (by simp [h])⟩, by
      simpa [otherEnd, place, h] using hv⟩
    else if hz : G.thick (G.move e) then .inr (.inl ⟨G.move e, ⟨hz, by simpa [step] using h⟩,
      by simpa [otherEnd, place, h, hz] using hv⟩)
    else .inr (.inr ⟨G.move e, ⟨by simpa using hz, by simpa [step] using h⟩,
      by simpa [otherEnd, place, h, hz] using hv⟩)
  invFun
    | .inl ⟨e, ⟨he, hz⟩, hv⟩ => ⟨⟨e, Or.inr hz⟩, by simpa [otherEnd, place, he] using hv⟩
    | .inr (.inl ⟨z, ⟨hz, he⟩, hv⟩) => ⟨⟨G.move.symm z, Or.inl he⟩, by
        change G.thick (G.move.symm z) = false at he
        simpa [otherEnd, place, he, hz] using hv⟩
    | .inr (.inr ⟨z, ⟨hz, he⟩, hv⟩) => ⟨⟨G.move.symm z, Or.inl he⟩, by
        change G.thick (G.move.symm z) = false at he
        simpa [otherEnd, place, he, hz] using hv⟩
  left_inv := by
    rintro ⟨⟨e, hm⟩, hv⟩
    by_cases h : G.thick e = true
    · simp [h]
    · by_cases hz : G.thick (G.move e) = true <;> simp [h, hz]
  right_inv := by
    rintro (⟨e, ⟨he, hz⟩, hv⟩ | (⟨z, ⟨hz, he⟩, hv⟩ | ⟨z, ⟨hz, he⟩, hv⟩))
    · simp [he]
    all_goals
      change G.thick (G.move.symm z) = false at he
      simp [he, hz]

/-- In either layout every position holds exactly as many opposite endpoints as
A or B endpoints, even when the two thin ends choose different bundles. -/
theorem card_otherEnd (first : Bool) (v : Position X T L) :
    Nat.card {m : G.Motif // G.place first (G.otherEnd m) = v} =
      d * (3 * ((2 ^ (2 * d + 1) * d) / 4)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Motif, Dart, ShrinkDart]
  have h4 : 4 ≤ 2 ^ (2 * d + 1) * d :=
    (Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ 2 * d + 1 by omega)).trans
      (Nat.le_mul_of_pos_right _ hd)
  have hp := (Nat.mul_pos hd (Nat.div_pos h4 (by decide))).ne'
  have ha := G.card_mixedSite true v
  have hb := G.card_mixedSite false v
  have hc := G.card_thinSite first v
  have := Nat.finite_of_card_ne_zero (ha.trans_ne hp)
  have := Nat.finite_of_card_ne_zero (hb.trans_ne hp)
  have := Nat.finite_of_card_ne_zero (hc.trans_ne hp)
  rw [Nat.card_congr (G.splitOther first v), Nat.card_sum, Nat.card_sum, ha, hb, hc,
    Nat.mul_left_comm d 3]
  omega

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry
