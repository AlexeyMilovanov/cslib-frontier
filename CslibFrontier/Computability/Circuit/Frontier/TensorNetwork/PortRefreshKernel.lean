/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PortRefreshBundles
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PortRefreshConversion

/-!
# Reconstructing old wires from the dense port ties

Each base dart gives an external bundle. For every old wire, its source and destination
bits occur in exactly one tie in each of the two dense layers. The destination uses the
inverse base-dart and port permutations, so no uniformity of widths on a lane is needed.

## Main definitions

* `BundlePlan` specifies the two routing permutations and the width of each source field.

## Main results

* `BundlePlan.contract_dense_ties` recovers the direct equality checks on old wires.
* `BundlePlan.dense_energy` counts each old squared width twice.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.PortRefresh

open Finset RotationMap PartyTensor SixPartyLayout

/-- Base routing, port arrivals and individual old widths of the external bundles. The
base labels may include the remaining lane coordinate. -/
structure BundlePlan (X : Type*) (n : ℕ) where
  /-- Send an outgoing base slot to its unique incoming slot. -/
  base : Equiv.Perm (X × Fin n)
  /-- Destination ports indexed by the original source-port order. -/
  arrival : X × Fin n → Equiv.Perm (Fin n)
  /-- Old bit width at each base dart and source port. -/
  width : X × Fin n → Fin n → ℕ

namespace BundlePlan

variable {X K : Type*} {n : ℕ} (P : BundlePlan X n)

/-- Width of the outgoing or incoming tie from an old port to the designated bundle port. -/
def blockWidth (x : X) : RefreshTie (Fin n) → ℕ
  | (t, j, k) => if t = 0 then P.width (x, k) j else
      let e := P.base.symm (x, k)
      P.width e ((P.arrival e).symm j)

/-- Old exterior fields in outgoing source order. -/
abbrev OutFields := (e : X × Fin n) → (j : Fin n) → BitString (P.width e j)

/-- Old exterior fields at the destination ports. -/
abbrev InFields := (e : X × Fin n) → (j : Fin n) → BitString (P.width e ((P.arrival e).symm j))

/-- One concatenated string per external bundle. -/
abbrev Bundles := (e : X × Fin n) → BitString (∑ j, P.width e j)

/-- The old field and the corresponding segment at the designated bundle port are the
two exterior fields of a dense tie. Both are retained for ties within a single port. -/
def blockEnds (out : P.OutFields) (inc : P.InFields) (z : P.Bundles) (x : X) (v : Fin n) :
    WireEnds tieSrc tieDst (P.blockWidth x) v := by
  rintro ⟨t, j, k⟩ l
  dsimp only [blockWidth]
  split
  · exact ![out (x, k) j, sliceFields (P.width (x, k)) (z (x, k)) j] l.val
  · let e := P.base.symm (x, k)
    exact ![inc e j, destinationSegment (P.arrival e) (P.width e) (z e) j] l.val

variable [CommSemiring K]

private theorem block_kernel (out : P.OutFields) (inc : P.InFields) (z : P.Bundles) (x : X) :
    wireKernel (K := K) tieSrc tieDst (P.blockWidth x) (P.blockEnds out inc z x) =
      (∏ k, ∏ j, tie (out (x, k) j) (sliceFields (P.width (x, k)) (z (x, k)) j)) *
      (∏ k, let e := P.base.symm (x, k)
        ∏ j, tie (inc e j) (destinationSegment (P.arrival e) (P.width e) (z e) j)) := by
  classical
  simp only [wireKernel, Fintype.prod_prod_type, Fin.prod_univ_two]
  congr 1 <;> rw [prod_comm] <;> rfl

variable [Fintype X]

open scoped Classical in
/-- Summing the external wires against all dense tie kernels restores the old wire
equalities, with one old half-wire at each actual port. -/
theorem contract_dense_ties (out : P.OutFields) (inc : P.InFields) :
    (∑ z : P.Bundles, ∏ x, wireKernel (K := K) tieSrc tieDst (P.blockWidth x)
        (P.blockEnds out inc z x)) =
      ∏ e, ∏ j, tie (out e ((P.arrival e).symm j)) (inc e j) := by
  classical
  rw [← contract_bundles P.arrival P.width out inc]
  refine sum_congr (by ext; simp) fun z _ => ?_
  let fromOld (e : X × Fin n) := ∏ j, tie (R := K) (out e j) (sliceFields (P.width e) (z e) j)
  let toOld (e : X × Fin n) := ∏ j, tie (R := K) (inc e j)
    (destinationSegment (P.arrival e) (P.width e) (z e) j)
  calc
    _ = (∏ e, fromOld e) * (∏ e, toOld (P.base.symm e)) := by
      simp only [P.block_kernel, prod_mul_distrib, Fintype.prod_prod_type, fromOld, toOld]
    _ = _ := by
      rw [P.base.symm.prod_comp toOld, ← prod_mul_distrib]

/-- Each old width occurs once in each dense tie layer. -/
theorem dense_energy (P : BundlePlan X n) :
    (∑ x, ∑ a, (P.blockWidth x a : ℝ) ^ 2) = 2 * ∑ e, ∑ j, (P.width e j : ℝ) ^ 2 := by
  classical
  let H (e : X × Fin n) := ∑ j, (P.width e j : ℝ) ^ 2
  have hblock (x : X) : (∑ a, (P.blockWidth x a : ℝ) ^ 2) =
      (∑ k, H (x, k)) + ∑ k, H (P.base.symm (x, k)) := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, blockWidth, ite_true, Fin.isValue,
      one_ne_zero, ite_false]
    congr 1
    · exact sum_comm
    · rw [sum_comm]
      exact sum_congr rfl fun k _ => (P.arrival (P.base.symm (x, k))).symm.sum_comp
        (fun j => (P.width (P.base.symm (x, k)) j : ℝ) ^ 2)
  calc
    _ = (∑ e, H e) + ∑ e, H (P.base.symm e) := by
      simp only [hblock, sum_add_distrib, Fintype.sum_prod_type]
    _ = _ := by rw [P.base.symm.sum_comp H, two_mul]

end BundlePlan

end Cslib.Circuits.Frontier.PortRefresh
