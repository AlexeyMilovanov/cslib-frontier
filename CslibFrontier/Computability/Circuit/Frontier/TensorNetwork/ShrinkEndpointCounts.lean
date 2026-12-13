/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Counting thick and thin endpoints of the shrinking step

The two endpoint colors on a base arc select distinct mask bits. A displacement can
flip the destination bit and permute the slot coordinate. The same quarter of the
lanes realizes each pair of endpoint types, including after fixing the source slot.

## Main definitions

* `endpointBits` reads the two mask coordinates. The type `Assigned` fixes a source
  bit and records the remaining slot and mask choices.

## Main results

* `card_one_endpoint` and `card_endpoint` count masks with prescribed endpoint tests.
* `card_endpoint_slots` and `card_assigned` count the corresponding lane assignments.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

variable {C : Type*}

/-- The endpoint tests on an arc, expressed in source lane coordinates. -/
def endpointBits (a b : C) (shift : C → Bool) (mask : C → Bool) : Bool × Bool :=
  (mask a, xor (mask b) (shift b))

variable [DecidableEq C]

/-- The free coordinates of a mask whose two endpoint tests have been specified. -/
private def endpointEquiv (a b : C) (hab : a ≠ b) (shift : C → Bool) (x y : Bool) :
    {m : C → Bool // endpointBits a b shift m = (x, y)} ≃
      ({i : C // ¬ (i = a ∨ i = b)} → Bool) where
  toFun m i := m.val i.val
  invFun rest :=
    ⟨fun i => if ha : i = a then x else if hb : i = b then xor y (shift b)
      else rest ⟨i, not_or_intro ha hb⟩, by
      simp [endpointBits, hab.symm]⟩
  left_inv := by
    rintro ⟨m, hm⟩
    apply Subtype.ext
    funext i
    have hx := congrArg Prod.fst hm
    have hy := congrArg Prod.snd hm
    change m a = x at hx
    change xor (m b) (shift b) = y at hy
    by_cases ha : i = a
    · subst i
      simp [hx]
    by_cases hb : i = b
    · subst i
      simp [ha, ← hy]
    · simp [ha, hb]
  right_inv := by
    intro m
    funext i
    have ha : i.val ≠ a := fun h => i.property (Or.inl h)
    have hb : i.val ≠ b := fun h => i.property (Or.inr h)
    simp [ha, hb]

variable [Fintype C]

/-- A fixed thickness at one endpoint leaves all other mask bits free. -/
theorem card_one_endpoint (a : C) (x : Bool) :
    Fintype.card {m : C → Bool // m a = x} = 2 ^ (Fintype.card C - 1) := by
  let e : {m : C → Bool // m a = x} ≃ ({i : C // i ≠ a} → Bool) :=
    { toFun := fun m i => m.val i.val
      invFun := fun t => ⟨fun i => if h : i = a then x else t ⟨i,h⟩, by simp⟩
      left_inv := by
        rintro ⟨m, hm⟩
        apply Subtype.ext
        funext i
        by_cases h : i = a <;> simp [h, hm]
      right_inv := by intro t; funext i; simp [i.property] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
  congr 1
  simp

/-- Exactly two coordinates are fixed, even when the arc translates every mask bit. -/
theorem card_endpoint (a b : C) (hab : a ≠ b) (shift : C → Bool) (x y : Bool) :
    Fintype.card {m : C → Bool // endpointBits a b shift m = (x, y)} =
      2 ^ (Fintype.card C - 2) := by
  rw [Fintype.card_congr (endpointEquiv a b hab shift x y), Fintype.card_fun,
    Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_subtype_eq_or_eq_of_ne hab]

/-- Slot labels are independent of the two mask coordinates, so each of the four
endpoint types supplies precisely one quarter of the consumed lanes. -/
theorem card_endpoint_slots {d : ℕ} (a b : Fin (2 * d + 1)) (hab : a ≠ b)
    (shift : Fin (2 * d + 1) → Bool) (x y : Bool) :
    Fintype.card ({m : Fin (2 * d + 1) → Bool // endpointBits a b shift m = (x, y)} × Fin d) =
      (2 ^ (2 * d + 1) * d) / 4 := by
  have hd : 0 < d := by
    by_contra! h
    exact hab (Fin.ext (by omega))
  rw [Fintype.card_prod, card_endpoint a b hab shift x y, Fintype.card_fin, Fintype.card_fin]
  let k := 2 * d + 1 - 2
  have hk : 2 * d + 1 = k + 2 := by dsimp [k]; omega
  conv_rhs => rw [hk, pow_add]
  change _ = _ * 4 * d / 4
  rw [Nat.mul_right_comm, Nat.mul_div_cancel _ (by decide)]

/-- Wires assigned to a specified thin-source bundle. All outgoing incidences at a
thin position count; an incoming incidence counts precisely when the other end is thick.
The incoming mask is expressed at its receiving endpoint after inverse translation. -/
abbrev Assigned (d : ℕ) (a : Fin (2 * d + 1)) (prev : Fin d → Fin (2 * d + 1))
    (shift : Fin d → Fin (2 * d + 1) → Bool) :=
  (Fin d × {m : Fin (2 * d + 1) → Bool // m a = false}) ⊕
    (Σ i : Fin d, {m : Fin (2 * d + 1) → Bool //
      endpointBits a (prev i) (shift i) m = (false, true)})

/-- Every specified bundle receives precisely three quarters of the consumed lane count
as its `CD` demands. The colors and translations may differ on each incoming incidence. -/
theorem card_assigned {d : ℕ} (a : Fin (2 * d + 1))
    (prev : Fin d → Fin (2 * d + 1))
    (hp : ∀ i, a ≠ prev i) (shift : Fin d → Fin (2 * d + 1) → Bool) :
    Fintype.card (Assigned d a prev shift) = 3 * ((2 ^ (2 * d + 1) * d) / 4) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Assigned]
  simp only [Assigned, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_one_endpoint,
    Fintype.card_sigma, card_endpoint _ _ (hp _) _ _ _, Finset.sum_const, Finset.card_univ,
    Nat.nsmul_eq_mul]
  let k := 2 * d + 1 - 2
  have hk : 2 * d + 1 = k + 2 := by dsimp [k]; omega
  rw [hk]
  rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
  rw [pow_add, pow_add]
  change d * (2 ^ k * 2) + d * 2 ^ k = 3 * (2 ^ k * 4 * d / 4)
  rw [Nat.mul_right_comm (2 ^ k) 4 d, Nat.mul_div_cancel _ (by decide)]
  ring

end Cslib.Circuits.Frontier.ShrinkPacking
