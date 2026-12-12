/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.OTCombiner.Receiver
public import CslibFrontier.Crypto.Protocols.MPC.OTCombiner.Sender

/-!
# (2, 3)-Robust OT Combiner

This module composes the `(1, 2)`-sender-privacy combiner (`senderOTCombiner`) and the
`(1, 2)`-receiver-privacy combiner (`receiverOTCombiner`) into a `(2, 3)`-robust batch OT
combiner over any finite additive commutative group `R`, tolerating up to one arbitrarily leaky
candidate oracle (`.senderLeaky`, `.receiverLeaky`, or `.bothLeaky`).

## Main definitions

* `rc3SubSchedule`, `robust23SubSchedule`: composed sub-schedules for the 3-candidate receiver
  stage and pairwise sender-privacy stage.
* `robust23OTBatchProtocol`: unwrapped `(2, 3)`-robust OT combiner realizing
  `batchOTFunctionality k R`.
* `AtMostOneFaulty`: predicate asserting that at least two of three candidate OT oracles are
  `.ideal`.

## Main results

* `perfectSemiHonestPrivate_robust23OTBatchProtocol`: full 4-coalition `PerfectSemiHonestPrivate`
  realizing `batchOTFunctionality k R` whenever `AtMostOneFaulty mode` holds.

## Implementation notes

* The protocol layers three stages via `Protocol.compose`:
  1. Three pairwise `senderOTCombiner` sub-protocols on `(0, 1)`, `(1, 2)`, and `(2, 0)` upgrade
     any `AtMostOneFaulty` triple into three sender-private virtual candidates, at least one of
     which is also receiver-private.
  2. `rc3OTProtocol` applies `receiverOTCombiner` across `(0, 1)` and then with `2` to recover
     full ideal privacy.
  3. `unleakOTProtocol` strips the auxiliary leakage slots to realize `batchOTFunctionality k R`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Probability

/-! ### Sub-schedules and fault predicate -/

/-- Schedule for `rc3OTProtocol`: one `receiverOTSchedule` on candidates `0, 1` followed by one
direct `singleOTSchedule` on candidate `2`. -/
@[expose, reducible] def rc3SubSchedule (k : ℕ) (L : Type) :
    Bool → Schedule 2 (leakyBatchOTSpec (Fin 3) k L)
  | false => receiverOTSchedule (Fin 3) 0 1 k L
  | true => singleOTSchedule (Fin 3) 2 k L

/-- Schedule for `robust23OTProtocol`: three pairwise `senderOTSchedule` instances over `{0,1}`,
`{1,2}`, and `{2,0}`. -/
@[expose, reducible] def robust23SubSchedule (k : ℕ) (L : Type) :
    Fin 3 → Schedule 2 (leakyBatchOTSpec (Fin 3) k L)
  | ⟨0, _⟩ => senderOTSchedule (Fin 3) 0 1 k L
  | ⟨1, _⟩ => senderOTSchedule (Fin 3) 1 2 k L
  | ⟨2, _⟩ => senderOTSchedule (Fin 3) 2 0 k L

/-- At-most-one-faulty predicate on 3 candidate OT oracles: at least 2 of the 3 candidates are
`.ideal`, while the single faulty oracle may be arbitrarily leaky (`bothLeaky`, `senderLeaky`, or
`receiverLeaky`). -/
@[expose] def AtMostOneFaulty (mode : Fin 3 → OTLeakage) : Prop :=
  ∀ i j : Fin 3, i ≠ j → mode i = .ideal ∨ mode j = .ideal

private def rc3MidLeakage (mode : Fin 3 → OTLeakage) : Bool → OTLeakage
  | false => rcLeakage (mode 0) (mode 1)
  | true => mode 2

private def scPairLeakage (mode : Fin 3 → OTLeakage) : Fin 3 → OTLeakage
  | ⟨0, _⟩ => scLeakage (mode 0) (mode 1)
  | ⟨1, _⟩ => scLeakage (mode 1) (mode 2)
  | ⟨2, _⟩ => scLeakage (mode 2) (mode 0)

private theorem senderPrivate_or_of_atMostOneFaulty {mode : Fin 3 → OTLeakage}
    (hfault : AtMostOneFaulty mode) {i j : Fin 3} (hij : i ≠ j) :
    (mode i).senderPrivate = true ∨ (mode j).senderPrivate = true := by
  rcases hfault i j hij with h | h
  · exact Or.inl (by simp [h, OTLeakage.senderPrivate])
  · exact Or.inr (by simp [h, OTLeakage.senderPrivate])

/-! ### Composed `(2, 3)`-robust protocol and security -/

section RobustCombiner

variable (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R]

private noncomputable def rc3OTProtocol :=
  @Protocol.compose 2 (leakyBatchOTSpec Bool k R) (leakyBatchOTSpec (Fin 3) k R)
    (receiverOTSchedule Bool false true k R) (rc3SubSchedule k R)
    ((batchOTSpec k R).Query ()) (receiverOTCoins k R) ((leakyBatchOTSpec Unit k R).Answer ())
    (fun b => match b with | false => receiverOTCoins k R | true => fun _ => Unit)
    (receiverOTCombiner Bool false true k R)
    (fun b => match b with
      | false => receiverOTCombiner (Fin 3) 0 1 k R
      | true => singleLeakyOTProtocol (Fin 3) 2 k R)

private noncomputable def robust23Sub :
    (i : Fin 3) → Protocol 2 (leakyBatchOTSpec (Fin 3) k R) (robust23SubSchedule k R i)
      ((batchOTSpec k R).Query ()) (senderOTCoins k R)
      ((leakyBatchOTSpec Unit k R).Answer ())
  | ⟨0, _⟩ => senderOTCombiner (Fin 3) 0 1 k R
  | ⟨1, _⟩ => senderOTCombiner (Fin 3) 1 2 k R
  | ⟨2, _⟩ => senderOTCombiner (Fin 3) 2 0 k R

private noncomputable def robust23SubSim (mode : Fin 3 → OTLeakage) :
    (i : Fin 3) → (J : Finset (Fin 2)) →
      CoalitionSimulator (robust23SubSchedule k R i) ((batchOTSpec k R).Query ())
        (senderOTCoins k R) ((leakyBatchOTSpec Unit k R).Answer ()) J
  | ⟨0, _⟩ => senderOTCombinerSim (Fin 3) 0 1 k R (mode 0) (mode 1)
  | ⟨1, _⟩ => senderOTCombinerSim (Fin 3) 1 2 k R (mode 1) (mode 2)
  | ⟨2, _⟩ => senderOTCombinerSim (Fin 3) 2 0 k R (mode 2) (mode 0)

private noncomputable def robust23OTProtocol :=
  @Protocol.compose 2 (leakyBatchOTSpec (Fin 3) k R) (leakyBatchOTSpec (Fin 3) k R)
    _ (robust23SubSchedule k R) _ _ _ (fun _ => senderOTCoins k R)
    (rc3OTProtocol k R) (robust23Sub k R)

/-- Unwrapped `(2, 3)`-robust OT combiner realizing `batchOTFunctionality k R`. -/
noncomputable def robust23OTBatchProtocol :
    Protocol 2 (leakyBatchOTSpec (Fin 3) k R)
      (Schedule.compose
        (fun _ =>
          Schedule.compose (robust23SubSchedule k R)
            (Schedule.compose (rc3SubSchedule k R)
              (receiverOTSchedule Bool false true k R)))
        (singleOTSchedule Unit () k R))
      ((batchOTSpec k R).Query ())
      (Schedule.ComposedCoins
        (fun _ =>
          Schedule.ComposedCoins (fun _ => senderOTCoins k R)
            (Schedule.ComposedCoins
              (fun b => Bool.casesOn b (receiverOTCoins k R) (fun _ => Unit))
              (receiverOTCoins k R)
              (receiverOTSchedule Bool false true k R))
            (Schedule.compose (rc3SubSchedule k R)
              (receiverOTSchedule Bool false true k R)))
        (fun _ => Unit)
        (singleOTSchedule Unit () k R))
      ((batchOTSpec k R).Answer ()) :=
  (unleakOTProtocol Unit () k R).compose (fun _ => robust23OTProtocol k R)

/-- Whenever at most 1 of the 3 candidate OT oracles is faulty (even `.bothLeaky`),
`robust23OTBatchProtocol k R` achieves full 4-coalition `PerfectSemiHonestPrivate` realizing
`batchOTFunctionality k R`. -/
theorem perfectSemiHonestPrivate_robust23OTBatchProtocol (mode : Fin 3 → OTLeakage)
    (hfault : AtMostOneFaulty mode) :
    ∃ S, PerfectSemiHonestPrivate (robust23OTBatchProtocol k R) (otBehaviorWorld k R mode)
      (batchOTFunctionality k R) S := by
  -- Stage 1: pairwise sender-privacy combiners yield three sender-private virtual candidates.
  have hmidSp : ∀ i : Fin 3, (scPairLeakage mode i).senderPrivate = true := fun i => by
    fin_cases i <;> exact scLeakage_senderPrivate _ _
  have hS2 : ∀ i : Fin 3, PerfectSemiHonestPrivate (robust23Sub k R i)
      (otBehaviorWorld k R mode) (fun x => otBehaviorWorld k R (scPairLeakage mode) i x)
      (robust23SubSim k R mode i) := fun i => by
    fin_cases i
    · exact perfectSemiHonestPrivate_senderOTCombiner (Fin 3) 0 1 k R mode
        (senderPrivate_or_of_atMostOneFaulty hfault (by decide))
    · exact perfectSemiHonestPrivate_senderOTCombiner (Fin 3) 1 2 k R mode
        (senderPrivate_or_of_atMostOneFaulty hfault (by decide))
    · exact perfectSemiHonestPrivate_senderOTCombiner (Fin 3) 2 0 k R mode
        (senderPrivate_or_of_atMostOneFaulty hfault (by decide))
  -- Stage 2: 3-candidate receiver-privacy stage eliminates all remaining choice-bit leakage.
  have hmidIdeal :
      (rcLeakage (scPairLeakage mode 0) (scPairLeakage mode 1)).receiverPrivate = true ∨
        (scPairLeakage mode 2).receiverPrivate = true := by
    rcases hfault 0 1 (by decide) with h0 | h1
    · rcases hfault 1 2 (by decide) with h1 | h2 <;>
        simp [scPairLeakage, scLeakage, rcLeakage, *, OTLeakage.receiverPrivate]
    · rcases hfault 0 2 (by decide) with h0 | h2 <;>
        simp [scPairLeakage, scLeakage, rcLeakage, *, OTLeakage.receiverPrivate]
  have houter := perfectSemiHonestPrivate_receiverOTCombiner Bool false true k R
    (rc3MidLeakage (scPairLeakage mode)) (rcLeakage_senderPrivate _ _) (hmidSp 2)
  have hrcOutIdeal :
      rcLeakage (rc3MidLeakage (scPairLeakage mode) false)
        (rc3MidLeakage (scPairLeakage mode) true) = .ideal :=
    (rcLeakage_eq_ideal_iff _ _).mpr hmidIdeal
  rw [hrcOutIdeal] at houter
  let rc3SubSim : (op : (leakyBatchOTSpec Bool k R).Op) →
      (J : Finset (Fin ((leakyBatchOTSpec Bool k R).arity op))) →
      CoalitionSimulator (rc3SubSchedule k R op) ((leakyBatchOTSpec Bool k R).Query op)
        (match (motive := (b : (leakyBatchOTSpec Bool k R).Op) →
            Fin ((leakyBatchOTSpec Bool k R).arity b) → Type) op with
          | false => receiverOTCoins k R
          | true => fun _ => Unit)
        ((leakyBatchOTSpec Bool k R).Answer op) J
    | false => receiverOTCombinerSim (Fin 3) 0 1 k R
        (scPairLeakage mode 0) (scPairLeakage mode 1)
    | true => singleLeakyOTSim (Fin 3) 2 k R
  have hS3 : PerfectSemiHonestPrivate (rc3OTProtocol k R)
      (otBehaviorWorld k R (scPairLeakage mode))
      (fun x => otBehaviorWorld k R (fun _ => .ideal) () x) _ :=
    PerfectSemiHonestPrivate.compose (S₂ := rc3SubSim) houter fun b => by
      cases b
      · exact perfectSemiHonestPrivate_receiverOTCombiner (Fin 3) 0 1 k R
          (scPairLeakage mode) (hmidSp 0) (hmidSp 1)
      · exact perfectSemiHonestPrivate_singleLeakyOT (Fin 3) 2 k R (scPairLeakage mode)
  -- Stage 3: unwrap the ideal leaky-OT interface to `batchOTFunctionality k R`.
  exact ⟨_, PerfectSemiHonestPrivate.compose
    (perfectSemiHonestPrivate_unleakOT Unit () k R (fun _ => .ideal) rfl)
    (fun _ => PerfectSemiHonestPrivate.compose hS3 hS2)⟩

end RobustCombiner

end Cslib.Crypto.Protocols.MPC
