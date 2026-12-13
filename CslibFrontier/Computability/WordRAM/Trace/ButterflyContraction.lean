/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyRoute
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Contraction of the physical cyclic butterfly

The arc labels alone determine the bits of all occupied bucket slots. Local relays compare
bits at adjacent physical positions, and unused slots are pinned to zero. At a bucket the
outgoing bits come from the first cursor and the incoming bits from the last cursor.
Multiplying arbitrary bucket factors and summing over these physical arc labels gives
the original contraction over the occupied source slots.

`bucketEquiv` identifies physical routings with assignments on occupied slots.
`contraction_eq` transfers the sum of bucket products along this equivalence.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  §14.3, proof of Theorem 14.1(2), “Routing the rows” (p. 61)][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly

variable {h : ℕ} {S : Type*}
local notation "Lane" => Fin (2 ^ h)

/-- Destination lane of one actual stay or flip arc at its active coordinate. -/
@[expose] def nextLane (mask : Lane) (k : Fin h) (x : Lane) : Lane :=
  ⟨x.val ^^^ (if mask.val.testBit k.val then 2 ^ k.val else 0),
    Nat.xor_lt_two_pow x.isLt (by
      split
      · exact Nat.pow_lt_pow_right Nat.one_lt_two k.isLt
      · exact Nat.two_pow_pos _)⟩

/-- The predecessor of a physical arc is recovered by the same single-coordinate flip. -/
theorem nextLane_twice (mask : Lane) (k : Fin h) (x : Lane) :
    nextLane mask k (nextLane mask k x) = x := by
  apply Fin.ext
  simp [nextLane]

private theorem nextLane_route (mask : Lane) (k : Fin h) (x : Lane) :
    nextLane mask k (route mask k.val x) = route mask (k.val + 1) x := by
  apply Fin.ext
  exact (route_step mask x k.val).symm

/-- The bit launched by the source bucket at cursor zero. -/
@[expose] def launchBit (hh : 0 < h) (mask : S → Lane) (arcs : ArcBits h S) (x : Lane) (s : S) :
    Bool := arcs ⟨0, hh⟩ x ((mask s).val.testBit 0) s

/-- Actual incoming cell of the last arc, addressed by the destination bucket. -/
@[expose] def arrivalBit (hh : 0 < h) (mask : S → Lane) (arcs : ArcBits h S) (x : Lane) (s : S) :
    Bool :=
  let k : Fin h := ⟨h - 1, by omega⟩
  arcs k (nextLane (mask s) k x) ((mask s).val.testBit k.val) s

/-- Local constraints on physical arcs only. An adjacent relay reads one source and
one destination lane; it uses the bit of the prescribed mask at that cursor. -/
structure Local (hh : 0 < h) (mask : S → Lane) (occupied : Lane → S → Bool)
    (arcs : ArcBits h S) : Prop where
  /-- An absent bucket slot launches zero. -/
  vacant : ∀ x s, occupied x s = false → launchBit hh mask arcs x s = false
  /-- Consecutive outgoing arcs agree at the lane where the preceding arc ended. -/
  relay : ∀ (k j : Fin h), j.val = k.val + 1 → ∀ x s,
    arcs j (nextLane (mask s) k x) ((mask s).val.testBit j.val) s =
      arcs k x ((mask s).val.testBit k.val) s
  /-- The other physical arc for this slot is zero. -/
  padding : ∀ k x side s, side ≠ (mask s).val.testBit k.val → arcs k x side s = false

private theorem Local.isRouting {hh : 0 < h} {mask : S → Lane} {occupied : Lane → S → Bool}
    {arcs : ArcBits h S} (hl : Local hh mask occupied arcs) :
    IsRouting mask occupied (launchBit hh mask arcs) arcs := by
  constructor
  · rintro ⟨k, hk⟩ rfl x s
    change launchBit hh mask arcs x s = _
    cases hv : occupied x s
    · simp [hl.vacant x s hv]
    · simp
  · intro k j hj x s
    simpa only [nextLane_route, ← hj] using hl.relay k j hj (route (mask s) k.val x) s
  · exact hl.padding

private theorem IsRouting.local {hh : 0 < h} {mask : S → Lane} {occupied data : Lane → S → Bool}
    {arcs : ArcBits h S} (ha : IsRouting mask occupied data arcs) :
    Local hh mask occupied arcs := by
  constructor
  · intro x s hv
    simpa [launchBit, hv] using ha.launch ⟨0, hh⟩ rfl x s
  · intro k j hj x s
    have eq := ha.relay k j hj ((route (mask s) k.val).symm x) s
    rw [hj, ← nextLane_route, Equiv.apply_symm_apply] at eq
    simpa only [hj] using eq
  · exact ha.padding

/-- A destination-side read of a checked route gives the original source-side bit at
the lane recovered by the full mask. -/
theorem Local.arrival_eq {hh : 0 < h} {mask : S → Lane} {occupied : Lane → S → Bool}
    {arcs : ArcBits h S} (hl : Local hh mask occupied arcs) (dst : Lane) (s : S) :
    arrivalBit hh mask arcs dst s =
      launchBit hh mask arcs ((route (mask s) h).symm dst) s := by
  let k : Fin h := ⟨h - 1, by omega⟩
  let x := (route (mask s) h).symm dst
  have hk : k.val + 1 = h := by dsimp [k]; omega
  have he : nextLane (mask s) k (route (mask s) k.val x) = dst := by
    rw [nextLane_route, hk, Equiv.apply_symm_apply]
  change arcs k (nextLane (mask s) k dst) _ s = launchBit hh mask arcs x s
  rw [← he, nextLane_twice]
  have ha := hl.isRouting.along k x s
  cases hv : occupied x s
  · simpa [hv, hl.vacant x s hv] using ha
  · simpa [hv] using ha

/-- A bucket stores only its occupied bits, with its vacant positions uniquely zero. -/
abbrev BucketBits (occupied : Lane → S → Bool) :=
  {data : Lane → S → Bool // ∀ x s, occupied x s = false → data x s = false}

/-- Physical checked arc assignments are in bijection with the bucket bits alone.
There is no extra independent copy of the source assignment in the routed sum. -/
def bucketEquiv (hh : 0 < h) (mask : S → Lane) (occupied : Lane → S → Bool) :
    {arcs : ArcBits h S // Local hh mask occupied arcs} ≃ BucketBits occupied where
  toFun a := ⟨launchBit hh mask a.val, a.property.vacant⟩
  invFun d := ⟨routeBits mask occupied d.val, (isRouting_routeBits mask occupied d.val).local⟩
  left_inv := by
    intro a
    apply Subtype.ext
    exact (existsUnique_routing mask occupied (launchBit hh mask a.val)).unique
      (isRouting_routeBits ..) a.property.isRouting
  right_inv := by
    intro d
    apply Subtype.ext
    funext x s
    change launchBit hh mask (routeBits mask occupied d.val) x s = d.val x s
    have ht := (isRouting_routeBits mask occupied d.val).launch ⟨0, hh⟩ rfl x s
    cases hv : occupied x s
    · simpa [launchBit, hv, d.property x s hv] using ht
    · simpa [launchBit, hv] using ht

/-- The forward equivalence reads the physical bit launched at each bucket. -/
theorem bucketEquiv_apply (hh : 0 < h) (mask : S → Lane) (occupied : Lane → S → Bool)
    (a : {arcs : ArcBits h S // Local hh mask occupied arcs}) :
    ((bucketEquiv hh mask occupied) a).val = launchBit hh mask a.val := by
  unfold bucketEquiv
  rfl

/-- The inverse routes the prescribed bucket values through the occupied slots. -/
theorem bucketEquiv_symm_apply (hh : 0 < h) (mask : S → Lane) (occupied : Lane → S → Bool)
    (d : BucketBits occupied) :
    ((bucketEquiv hh mask occupied).symm d).val = routeBits mask occupied d.val := by
  unfold bucketEquiv
  rfl

/-- The product of bucket factors, evaluated on their two physical ports, has the same
contraction before and after routing. Each bucket may use its own factor. -/
theorem contraction_eq {M : Type*} [AddCommMonoid M] [CommMonoid M] (hh : 0 < h) (mask : S → Lane)
    (occupied : Lane → S → Bool) [Fintype (BucketBits occupied)]
    [Fintype {arcs : ArcBits h S // Local hh mask occupied arcs}]
    (factor : Lane → (S → Bool) → (S → Bool) → M) :
    ∑ a : {arcs : ArcBits h S // Local hh mask occupied arcs},
      ∏ x : Lane, factor x (launchBit hh mask a.val x) (arrivalBit hh mask a.val x) =
    ∑ d : BucketBits occupied, ∏ x : Lane, factor x (d.val x)
      (fun s => d.val ((route (mask s) h).symm x) s) := by
  let e := bucketEquiv hh mask occupied
  let weight (d : BucketBits occupied) :=
    ∏ x : Lane, factor x (d.val x) (fun s => d.val ((route (mask s) h).symm x) s)
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (e.sum_comp weight)
  apply Finset.prod_congr rfl
  intro x _
  change factor x _ _ = factor x (launchBit hh mask a.val x) _
  congr 1
  funext s
  exact a.property.arrival_eq x s

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly
