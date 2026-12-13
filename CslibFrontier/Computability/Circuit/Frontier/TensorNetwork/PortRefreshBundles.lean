/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartySelectors
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

/-!
# External wire bundles in the port refresh

An external arc carries the old wires in source-port order. The destination accesses that
same string through the old port bijection via `destinationSegment`.

## Main results

* `prod_tie` combines the equality indicators `tie` for a family of segments.
* `contract_bundle` and `contract_bundles` recover the endpoint equalities after summing
  over one arc or a family of arcs.
* `external_energy_le` bounds the increase in quadratic energy by the restored degree.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.PortRefresh

open Finset SixPartyLayout

variable {R : Type*} {n : ℕ} {J : Type*} [Fintype J]

/-- Literal equality indicator for two bit strings. -/
def tie [Zero R] [One R] {b : ℕ} (x y : BitString b) : R := if x = y then 1 else 0

/-- All segment ties pass exactly when the complete fields agree. -/
theorem prod_tie [CommMonoidWithZero R] {I : Type*} [Fintype I] (w : I → ℕ)
    (x y : (i : I) → BitString (w i)) :
    (∏ i, tie (R := R) (x i) (y i)) = if x = y then 1 else 0 :=
  (Fintype.prod_boole (p := fun i => x i = y i)).trans (if_congr funext_iff.symm rfl rfl)

/-- At the receiving port, use the inverse port permutation to locate the source segment. -/
def destinationSegment (arrival : Fin n ≃ J) (w : Fin n → ℕ)
    (z : BitString (∑ i, w i)) (j : J) : BitString (w (arrival.symm j)) :=
  sliceFields w z (arrival.symm j)

variable [CommSemiring R]

/-- Contract one external bundle, preserving the source order at both ends. -/
theorem contract_bundle (arrival : Fin n ≃ J) (w : Fin n → ℕ) (x : (i : Fin n) → BitString (w i))
    (y : (j : J) → BitString (w (arrival.symm j))) :
    (∑ z : BitString (∑ i, w i),
        (∏ i, tie (R := R) (x i) (sliceFields w z i)) *
        (∏ j, tie (y j) (destinationSegment arrival w z j))) =
      ∏ j, tie (x (arrival.symm j)) (y j) := by
  let dst (t : (i : Fin n) → BitString (w i)) := ∏ j, tie (R := R) (y j) (t (arrival.symm j))
  calc
    _ = ∑ t : (i : Fin n) → BitString (w i), (if x = t then 1 else 0) * dst t := by
      apply Fintype.sum_equiv (sliceFields w)
      intro z
      rw [prod_tie]
      rfl
    _ = dst x := by simp
    _ = _ := by
      apply prod_congr rfl
      intro j _
      simp only [tie, eq_comm]

/-- Bundles for different external arcs carry independent strings, even if several arcs
join the same pair of blocks. -/
theorem contract_bundles {E : Type*} [Fintype E] [DecidableEq E] (arrival : E → Fin n ≃ J)
    (w : E → Fin n → ℕ) (x : (e : E) → (i : Fin n) → BitString (w e i))
    (y : (e : E) → (j : J) → BitString (w e ((arrival e).symm j))) :
    (∑ z : (e : E) → BitString (∑ i, w e i), ∏ e,
        (∏ i, tie (R := R) (x e i) (sliceFields (w e) (z e) i)) *
        (∏ j, tie (y e j) (destinationSegment (arrival e) (w e) (z e) j))) =
      ∏ e, ∏ j, tie (x e ((arrival e).symm j)) (y e j) := by
  let term (e : E) (z : BitString (∑ i, w e i)) :=
    (∏ i, tie (R := R) (x e i) (sliceFields (w e) z i)) *
      (∏ j, tie (y e j) (destinationSegment (arrival e) (w e) z j))
  exact (Fintype.prod_sum term).symm.trans
    (prod_congr rfl fun e _ => contract_bundle (arrival e) (w e) (x e) (y e))

/-- Concatenating all source segments costs at most the restored degree times their
old energy, for the new arc mass `n * p / d₀`. -/
theorem external_energy_le {E : Type*} [Fintype E] (w : E → Fin n → ℕ)
    {p : ℝ} (hp : 0 < p) (hn : 0 < n) {d₀ : ℕ} (hd : 0 < d₀) :
    (∑ e, ((∑ i, w e i : ℕ) : ℝ) ^ 2 / (n * p / d₀)) ≤
      d₀ * (∑ e, ∑ i, (w e i : ℝ) ^ 2 / p) := by
  rw [mul_sum]
  apply sum_le_sum
  intro e _
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd' : 0 < (d₀ : ℝ) := by exact_mod_cast hd
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => (w e i : ℝ))
  rw [card_univ, Fintype.card_fin] at h
  rw [Nat.cast_sum, ← sum_div, div_le_iff₀ (by positivity)]
  convert h using 1
  field_simp

end Cslib.Circuits.Frontier.PortRefresh
