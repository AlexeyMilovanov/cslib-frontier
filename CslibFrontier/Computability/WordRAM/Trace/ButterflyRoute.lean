/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.LawfulXor.Equiv

/-!
# Routing trace rows on the cyclic butterfly

A row link specifies an XOR mask. Its high bits select the lane displacement and
its low bits select the offset within the destination bucket. At cursor `k`, exactly
the first `k` mask bits have been applied. Each local step either stays in its lane
or traverses the arc that flips the active coordinate. Relay bits and padding are
forced by the bucket data, including when the mask is zero.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  §14.3, proof of Theorem 14.1(2), “Routing the rows” (p. 61)][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly

/-- The physical lane after `cursor` successive stay-or-flip steps. The same
permutation recovers the original lane at every relay. -/
@[expose] def route {h : ℕ} (mask : Fin (2 ^ h)) (cursor : ℕ) : Equiv.Perm (Fin (2 ^ h)) :=
  Equiv.xor ⟨mask.val % 2 ^ cursor, (Nat.mod_le _ _).trans_lt mask.isLt⟩

private theorem route_val {h : ℕ} (mask x : Fin (2 ^ h)) (k : ℕ) :
    (route mask k x).val = x.val ^^^ (mask.val % 2 ^ k) := by
  rw [route, Equiv.xor_apply, Fin.xor_val_of_two_pow, Nat.xor_comm]

/-- Physical address at the bucket where a route starts. -/
theorem route_zero {h : ℕ} (mask x : Fin (2 ^ h)) : route mask 0 x = x := by
  apply Fin.ext
  simp [route_val, Nat.mod_one]

/-- Address at the destination bucket after one circuit of the cursors. -/
theorem route_end {h : ℕ} (mask x : Fin (2 ^ h)) :
    (route mask h x).val = x.val ^^^ mask.val := by
  simp [route_val, Nat.mod_eq_of_lt mask.isLt]

private theorem prefix_succ (mask k : ℕ) :
    mask % 2 ^ (k + 1) = mask % 2 ^ k ^^^ (if mask.testBit k then 2 ^ k else 0) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rcases lt_trichotomy j k with hj | hj | hj
  · have h₁ : j < k + 1 := by omega
    have h₂ : k ≠ j := by omega
    cases hm : mask.testBit k
    · simp [hj, h₁]
    · simp [hj, h₁, h₂]
  · subst j
    cases hm : mask.testBit k
    · simp [hm]
    · simp [hm]
  · have h₁ : ¬ j < k + 1 := by omega
    have h₂ : ¬ j < k := by omega
    cases hm : mask.testBit k
    · simp [h₁, h₂]
    · simp [h₁, h₂, Nat.ne_of_lt hj]

/-- Consecutive relay addresses agree or differ in exactly the active cursor bit. -/
theorem route_step {h : ℕ} (mask x : Fin (2 ^ h)) (k : ℕ) :
    (route mask (k + 1) x).val = (route mask k x).val ^^^
      (if mask.val.testBit k then 2 ^ k else 0) := by
  rw [route_val, route_val, prefix_succ, Nat.xor_assoc]

/-- A physical arc cell is indexed by cursor, source lane, stay/flip choice and
reserved slot. A slot can encode a row offset, exchange type and bit number. -/
abbrev ArcBits (h : ℕ) (S : Type*) := Fin h → Fin (2 ^ h) → Bool → S → Bool

/-- Local launch, relay and zero-padding equations for the two physical arcs.
The source of each slot and its destination are fixed independently of its value. -/
structure IsRouting {h : ℕ} {S : Type*} (mask : S → Fin (2 ^ h))
    (occupied data : Fin (2 ^ h) → S → Bool) (arcs : ArcBits h S) : Prop where
  /-- The first cursor reads its own bucket, with absent slots pinned to zero. -/
  launch : ∀ (k : Fin h), k.val = 0 → ∀ x s,
    arcs k x ((mask s).val.testBit k.val) s = (occupied x s && data x s)
  /-- Consecutive traversed arcs carry the same bit at their common relay. -/
  relay : ∀ (k j : Fin h), j.val = k.val + 1 → ∀ x s,
    arcs j (route (mask s) j.val x) ((mask s).val.testBit j.val) s =
      arcs k (route (mask s) k.val x) ((mask s).val.testBit k.val) s
  /-- The other outgoing arc for the same slot is pinned to zero. -/
  padding : ∀ k x side s, side ≠ (mask s).val.testBit k.val → arcs k x side s = false

/-- Read a routed slot by undoing the already-traversed coordinates at its physical lane.
Only the prescribed outgoing side is occupied. -/
@[expose] def routeBits {h : ℕ} {S : Type*} (mask : S → Fin (2 ^ h))
    (occupied data : Fin (2 ^ h) → S → Bool) : ArcBits h S :=
  fun k lane side s =>
    let x := (route (mask s) k.val).symm lane
    if side = (mask s).val.testBit k.val then occupied x s && data x s else false

/-- The explicit route satisfies all local checks. -/
theorem isRouting_routeBits {h : ℕ} {S : Type*} (mask : S → Fin (2 ^ h))
    (occupied data : Fin (2 ^ h) → S → Bool) : IsRouting mask occupied data
      (routeBits mask occupied data) := by
  constructor
  · intro k hk x s
    have hx : (route (mask s) k.val).symm x = x := by
      apply (route (mask s) k.val).injective
      simp [hk, route_zero]
    simp [routeBits, hx]
  · intro k j _ x s
    simp [routeBits]
  · intro k x side s hside
    simp [routeBits, hside]

/-- For each slot, every traversed arc carries its initial bucket value. -/
theorem IsRouting.along {h : ℕ} {S : Type*} {mask : S → Fin (2 ^ h)}
    {occupied data : Fin (2 ^ h) → S → Bool} {arcs : ArcBits h S}
    (ha : IsRouting mask occupied data arcs) (k : Fin h) (x : Fin (2 ^ h)) (s : S) :
    arcs k (route (mask s) k.val x) ((mask s).val.testBit k.val) s =
      (occupied x s && data x s) := by
  obtain ⟨k, hk⟩ := k
  induction k with
  | zero => simpa only [route_zero] using ha.launch ⟨0, hk⟩ rfl x s
  | succ k ih =>
    have hl : k < h := by omega
    exact (ha.relay ⟨k, hl⟩ ⟨k + 1, hk⟩ rfl x s).trans (ih hl)

/-- Every assignment of bucket bits extends in precisely one way to all physical arcs.
Consequently neither relay choices nor surplus capacity multiply a trace's count. -/
theorem existsUnique_routing {h : ℕ} {S : Type*} (mask : S → Fin (2 ^ h))
    (occupied data : Fin (2 ^ h) → S → Bool) :
    ∃! arcs, IsRouting mask occupied data arcs := by
  refine ⟨routeBits mask occupied data, isRouting_routeBits .., ?_⟩
  intro arcs ha
  funext k lane side s
  by_cases hs : side = (mask s).val.testBit k.val
  · subst side
    simpa [routeBits] using ha.along k ((route (mask s) k.val).symm lane) s
  · simpa [routeBits, hs] using ha.padding k lane side s hs

/-- The last incoming bit at a destination agrees with the occupied bit at the source
bucket obtained by applying its full XOR mask. -/
theorem IsRouting.delivers {h : ℕ} {S : Type*} {mask : S → Fin (2 ^ h)}
    {occupied data : Fin (2 ^ h) → S → Bool} {arcs : ArcBits h S}
    (ha : IsRouting mask occupied data arcs) (k : Fin h) (hk : k.val + 1 = h)
    (x : Fin (2 ^ h)) (s : S) :
    let lane := route (mask s) k.val x
    let side := (mask s).val.testBit k.val
    (lane.val ^^^ (if side then 2 ^ k.val else 0)) = x.val ^^^ (mask s).val ∧
      arcs k lane side s = (occupied x s && data x s) := by
  refine ⟨?_, ha.along k x s⟩
  rw [← route_step, hk, route_end]

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly
