/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.OTCombiner.Receiver
public import CslibFrontier.Crypto.Protocols.MPC.OTCombiner.Sender
import CslibFrontier.Tactic.SuppCases

/-!
# Counterexamples for Naive (1, 2)-OT Combiner Compositions

This module defines the naive `2×2` compositions `rcOfSCProtocol` (`RC(SC, SC)`) and
`scOfRCProtocol` (`SC(RC, RC)`), together with explicit view extractors refuting
`PerfectSemiHonestPrivate` for:

* `rcOfSCProtocol` against a corrupt sender (`I = {0}`) when candidate `false` is `.receiverLeaky`;
* `senderBatchOTCombiner` against a corrupt receiver (`I = {1}`) when neither candidate is
  sender-private;
* `scOfRCProtocol` against a corrupt receiver (`I = {1}`) when candidate `false` is `.senderLeaky`.

## Main definitions

* `rcOfSCProtocol`, `scOfRCProtocol`: direct `2×2` compositions of `receiverOTCombiner` and
  `senderOTCombiner`.
* `rcOfSCInput`, `scOfRCInput`: canonical input tuples over `ZMod 2` fixing one party's input and
  functionality output while varying the honest party's secret.
* `rcOfSCExtractChoice`, `senderBatchExtractUnchosen`, `receiverUnchosenAt`,
  `scOfRCExtractUnchosen`: exposed computable view extractors recovering the honest party's secret
  from supported corrupted views.

## Main results

* `rcOfSCInput_restrict_zero`, `rcOfSCInput_answer_eq`, `scOfRCInput_restrict_one`,
  `scOfRCInput_answer_eq`: agreement lemmas for the counterexample input pairs.
* `rcOfSC_extractChoice`, `rcOfSC_leaks_to_corrupt_sender`: choice-bit recovery and privacy
  refutation for `rcOfSCProtocol 1 (ZMod 2)`.
* `senderBatchOTCombiner_extractUnchosen`, `senderBatchOTCombiner_leaks_to_corrupt_receiver`:
  unchosen-message recovery and privacy refutation for `senderBatchOTCombiner`.
* `scOfRC_extractUnchosen`, `scOfRC_leaks_to_corrupt_receiver`: unchosen-message recovery and
  privacy refutation for `scOfRCProtocol 1 (ZMod 2)`.

## Implementation notes

* All three extraction proofs unpack protocol composition layers uniformly via
  `mem_support_realJoint_unleakOT_compose`, `mem_support_realJoint_senderOTCombiner_compose`, and
  `mem_support_realJoint_receiverOTCombiner_compose`, avoiding multi-layer simulator unfolding and
  large `simp only` blocks.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Probability

/-! ### Direct `2×2` combiner compositions -/

section DirectCompositions

variable (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R]

/-- Direct `2×2` composition `RC(SC(false, true), SC(false, true))` over 2 candidate OT oracles. -/
noncomputable def rcOfSCProtocol :=
  (unleakOTProtocol Unit () k R).compose fun _ =>
    (receiverOTCombiner Bool false true k R).compose (fun _ => senderOTCombiner Bool false true k R)

/-- Direct `2×2` composition `SC(RC(false, true), RC(false, true))` over 2 candidate OT oracles. -/
noncomputable def scOfRCProtocol :=
  (unleakOTProtocol Unit () k R).compose fun _ =>
    (senderOTCombiner Bool false true k R).compose (fun _ => receiverOTCombiner Bool false true k R)

end DirectCompositions

/-! ### Canonical input tuples and generic refutation helper -/

/-- Sender-zeros input tuple for `rcOfSCProtocol 1 (ZMod 2)` parameterized by choice bit `c`. -/
@[expose] def rcOfSCInput (c : Fin 1 → Bool) :
    (s : Fin 2) → (batchOTSpec 1 (ZMod 2)).Query () s :=
  Fin.cases (fun _ _ => 0) (fun _ => c)

/-- Any two `rcOfSCInput` tuples induce the same corrupt-sender input restriction `{0}`. -/
theorem rcOfSCInput_restrict_zero (c₀ c₁ : Fin 1 → Bool) :
    ({0} : Finset (Fin 2)).restrict (rcOfSCInput c₀) =
      ({0} : Finset (Fin 2)).restrict (rcOfSCInput c₁) := by
  funext ⟨i, hi⟩
  fin_cases i
  · rfl
  · exact absurd hi (by decide)

/-- Any two `rcOfSCInput` tuples produce the same ideal `batchOTAnswer` (all zeros). -/
theorem rcOfSCInput_answer_eq (c₀ c₁ : Fin 1 → Bool) :
    batchOTAnswer (rcOfSCInput c₀) = batchOTAnswer (rcOfSCInput c₁) := by
  funext s
  fin_cases s <;> rfl

/-- Receiver-false input tuple for batch OT over `ZMod 2` parameterized by sender table `m`. -/
@[expose] def scOfRCInput (m : Fin 1 → Bool → ZMod 2) :
    (s : Fin 2) → (batchOTSpec 1 (ZMod 2)).Query () s :=
  Fin.cases m (fun _ _ => false)

/-- Any two `scOfRCInput` tuples induce the same corrupt-receiver input restriction `{1}`. -/
theorem scOfRCInput_restrict_one (m₀ m₁ : Fin 1 → Bool → ZMod 2) :
    ({1} : Finset (Fin 2)).restrict (scOfRCInput m₀) =
      ({1} : Finset (Fin 2)).restrict (scOfRCInput m₁) := by
  funext ⟨i, hi⟩
  fin_cases i
  · exact absurd hi (by decide)
  · rfl

/-- When `m₀ 0 false = m₁ 0 false`, `batchOTAnswer` agrees on `scOfRCInput m₀` and
`scOfRCInput m₁`. -/
theorem scOfRCInput_answer_eq (m₀ m₁ : Fin 1 → Bool → ZMod 2)
    (h0 : m₀ 0 false = m₁ 0 false) :
    batchOTAnswer (scOfRCInput m₀) = batchOTAnswer (scOfRCInput m₁) := by
  funext s
  fin_cases s
  · rfl
  · funext j
    fin_cases j
    exact h0

section GenericRefutation

variable {spec : MultiOracleSpec} {sc : Schedule 2 spec} {Coins : Fin 2 → Type}

private theorem idealJoint_batchOT_eq_of_eq {I : Finset (Fin 2)}
    (sim : CoalitionSimulator sc ((batchOTSpec 1 (ZMod 2)).Query ()) Coins
      ((batchOTSpec 1 (ZMod 2)).Answer ()) I)
    {x₀ x₁ : (s : Fin 2) → (batchOTSpec 1 (ZMod 2)).Query () s}
    (hx : I.restrict x₀ = I.restrict x₁) (hout : batchOTAnswer x₀ = batchOTAnswer x₁) :
    ProbComp.eval (idealJoint (batchOTFunctionality 1 (ZMod 2)) I sim x₀) =
      ProbComp.eval (idealJoint (batchOTFunctionality 1 (ZMod 2)) I sim x₁) := by
  simp only [idealJoint, batchOTFunctionality, Functionality.ofDeterministic, pure_bind, hx, hout]

private theorem not_perfectSemiHonestPrivate_of_distinguisher
    {P : Protocol 2 spec sc ((batchOTSpec 1 (ZMod 2)).Query ()) Coins
      ((batchOTSpec 1 (ZMod 2)).Answer ())}
    {W : MultiOracleWorld spec} {I : Finset (Fin 2)}
    {x₀ x₁ : (s : Fin 2) → (batchOTSpec 1 (ZMod 2)).Query () s}
    (hx : I.restrict x₀ = I.restrict x₁)
    (hout : batchOTAnswer x₀ = batchOTAnswer x₁)
    {α : Type}
    (extract : ((i : I) → PartyView ((batchOTSpec 1 (ZMod 2)).Query ()) Coins sc i.val) → α)
    {a₀ a₁ : α} (hne : a₀ ≠ a₁)
    (hext₀ : ∀ y ∈ ((P.realJoint W I x₀).map (extract ∘ Prod.fst)).support, y = a₀)
    (hext₁ : ∀ y ∈ ((P.realJoint W I x₁).map (extract ∘ Prod.fst)).support, y = a₁) :
    ¬ ∃ S, PerfectSemiHonestPrivate P W (batchOTFunctionality 1 (ZMod 2)) S := by
  rintro ⟨S, hS⟩
  have hideal := idealJoint_batchOT_eq_of_eq (S I) hx hout
  have hreal : P.realJoint W I x₀ = P.realJoint W I x₁ := by
    rw [← hS I x₀, ← hS I x₁, hideal]
  obtain ⟨y, hy₀⟩ := PMF.support_nonempty ((P.realJoint W I x₀).map (extract ∘ Prod.fst))
  have hy₁ : y ∈ ((P.realJoint W I x₁).map (extract ∘ Prod.fst)).support := by
    rwa [← hreal]
  exact hne ((hext₀ y hy₀).symm.trans (hext₁ y hy₁))

private theorem not_perfectSemiHonestPrivate_of_unchosen_extract
    (P : Protocol 2 spec sc ((batchOTSpec 1 (ZMod 2)).Query ()) Coins
      ((batchOTSpec 1 (ZMod 2)).Answer ()))
    (W : MultiOracleWorld spec)
    (extract :
      ((i : ({1} : Finset (Fin 2))) →
        PartyView ((batchOTSpec 1 (ZMod 2)).Query ()) Coins sc i.val) → Option (ZMod 2))
    (hext : ∀ m : Fin 1 → Bool → ZMod 2,
      ∀ y ∈ ((P.realJoint W {1} (scOfRCInput m)).map (extract ∘ Prod.fst)).support,
        y = some (m 0 true)) :
    ¬ ∃ S, PerfectSemiHonestPrivate P W (batchOTFunctionality 1 (ZMod 2)) S :=
  not_perfectSemiHonestPrivate_of_distinguisher
    (I := {1})
    (x₀ := scOfRCInput (fun _ bit => if bit then 0 else 0))
    (x₁ := scOfRCInput (fun _ bit => if bit then 1 else 0))
    (scOfRCInput_restrict_one _ _) (scOfRCInput_answer_eq _ _ rfl)
    extract (a₀ := some 0) (a₁ := some 1) (by decide) (hext _) (hext _)

end GenericRefutation

/-! ### Counterexample 1: `RC(SC, SC)` leaks receiver choice bit to corrupt sender -/

/-- Explicit corrupt-sender extractor recovering receiver choice bit `c 0` from the leaked
views of `rcOfSCProtocol 1 (ZMod 2)`. -/
@[expose] def rcOfSCExtractChoice :
    ((i : ({0} : Finset (Fin 2))) →
      PartyView ((batchOTSpec 1 (ZMod 2)).Query ())
        (Schedule.ComposedCoins (fun _ =>
          Schedule.ComposedCoins (fun _ => senderOTCoins 1 (ZMod 2))
            (receiverOTCoins 1 (ZMod 2)) (receiverOTSchedule Bool false true 1 (ZMod 2)))
          (fun _ => Unit) (singleOTSchedule Unit () 1 (ZMod 2)))
        (Schedule.compose
          (fun _ => Schedule.compose (fun _ => senderOTSchedule Bool false true 1 (ZMod 2))
            (receiverOTSchedule Bool false true 1 (ZMod 2)))
          (singleOTSchedule Unit () 1 (ZMod 2))) i.val) → Option Bool :=
  fun v =>
    let (r0, _, _, _, r4, _, _, ()) := (v ⟨0, Finset.mem_singleton_self 0⟩).received
    let ml0 : Option (Fin 1 → Bool) := r0 0 rfl
    let ml1 : Option (Fin 1 → Bool) := r4 0 rfl
    match ml0, ml1 with
    | some b0, some b1 => some (xor (b0 0) (b1 0))
    | _, _ => none

/-- On every supported corrupt-sender view of `rcOfSCProtocol 1 (ZMod 2)` when candidate `false` is
`.receiverLeaky`, `rcOfSCExtractChoice` recovers `some (c 0)`. -/
theorem rcOfSC_extractChoice (c : Fin 1 → Bool) :
    ∀ y ∈ (((rcOfSCProtocol 1 (ZMod 2)).realJoint
        (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .receiverLeaky)) {0}
        (rcOfSCInput c)).map (rcOfSCExtractChoice ∘ Prod.fst)).support,
      y = some (c 0) := by
  intro y hy
  -- Peel `unleakOTProtocol` and `receiverOTCombiner` to reach the three `senderOTCombiner` calls.
  supp_cases hy with ⟨⟨vTop, ansTop⟩, hTop, rfl⟩
  obtain ⟨vMid, ansMid, hMid, rfl⟩ := mem_support_realJoint_unleakOT_compose _ _ _ _ hTop
  obtain ⟨pads, b₀, vA0, ansA0, vA1, ansA1, vB, ansB, _, hA0, _, hB, rfl⟩ :=
    mem_support_realJoint_receiverOTCombiner_compose Bool false true 1 (ZMod 2) _ _ _ _ hMid
  -- Candidate `false` is `.receiverLeaky`, so calls `A0` and `B` leak `b₀` and `c ⊕ b₀`.
  have h0Sub : (0 : Fin 2) ∈ Composition.subCoalition (Function.Embedding.refl (Fin 2))
      (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0}) := by
    simp [Composition.mem_subCoalition]
  have hLeakA0 := senderOTCombiner_round0_leak_eq Bool false true 1 (ZMod 2)
    (fun b => if b then .ideal else .receiverLeaky) rfl _ h0Sub _ hA0
  have hLeakB := senderOTCombiner_round0_leak_eq Bool false true 1 (ZMod 2)
    (fun b => if b then .ideal else .receiverLeaky) rfl _ h0Sub _ hB
  -- Combine the two leaked shares by XOR to recover `c 0`.
  change (match (vA0 ⟨0, h0Sub⟩).received.1 0 rfl, (vB ⟨0, h0Sub⟩).received.1 0 rfl with
    | some b0, some b1 => some (xor (b0 0) (b1 0))
    | _, _ => none) = some (c 0)
  rw [hLeakA0, hLeakB]
  change some (xor (b₀ 0) (xor (c 0) (b₀ 0))) = some (c 0)
  cases c 0 <;> cases b₀ 0 <;> rfl

/-- Counterexample: `RC(SC(false, true), SC(false, true))` fails receiver privacy (`I = {0}`) when
candidate `false` is `.receiverLeaky` and candidate `true` is `.ideal`: sender `0`'s view leaks
choice-bit shares `b₀, b₀, b₁` across the 3 `SC` calls (`xor b₀ b₁ = x 1`), distinguishing `x 1 = 0`
from `x 1 = 1` despite identical `{0}`-inputs and outputs. -/
theorem rcOfSC_leaks_to_corrupt_sender :
    ¬ ∃ S, PerfectSemiHonestPrivate (rcOfSCProtocol 1 (ZMod 2))
      (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .receiverLeaky))
      (batchOTFunctionality 1 (ZMod 2)) S :=
  not_perfectSemiHonestPrivate_of_distinguisher
    (I := {0}) (x₀ := rcOfSCInput fun _ => false) (x₁ := rcOfSCInput fun _ => true)
    (rcOfSCInput_restrict_zero _ _) (rcOfSCInput_answer_eq _ _)
    rcOfSCExtractChoice (a₀ := some false) (a₁ := some true) (by decide)
    (rcOfSC_extractChoice _) (rcOfSC_extractChoice _)

/-! ### Counterexample 2: `senderBatchOTCombiner` leaks unchosen message when both leak -/

/-- Explicit corrupt-receiver extractor recovering the unchosen sender message `m 0 true` in
`senderBatchOTCombiner`. -/
@[expose] def senderBatchExtractUnchosen :
    ((i : ({1} : Finset (Fin 2))) →
      PartyView ((batchOTSpec 1 (ZMod 2)).Query ())
        (Schedule.ComposedCoins (fun _ => senderOTCoins 1 (ZMod 2)) (fun _ => Unit)
          (singleOTSchedule Unit () 1 (ZMod 2)))
        (Schedule.compose (fun _ => senderOTSchedule Bool false true 1 (ZMod 2))
          (singleOTSchedule Unit () 1 (ZMod 2))) i.val) → Option (ZMod 2) :=
  fun v =>
    let (r0, r1, ()) := (v ⟨1, Finset.mem_singleton_self 1⟩).received
    let p0 : (Fin 1 → ZMod 2) × Option (Fin 1 → Bool → ZMod 2) := r0 1 rfl
    let p1 : (Fin 1 → ZMod 2) × Option (Fin 1 → Bool → ZMod 2) := r1 1 rfl
    match p0.snd, p1.snd with
    | some t0, some t1 => some (t0 0 true + t1 0 true)
    | _, _ => none

/-- Whenever both candidates fail sender privacy, `senderBatchExtractUnchosen` recovers
`some (m 0 true)` on every supported corrupt-receiver view of `senderBatchOTCombiner`. -/
theorem senderBatchOTCombiner_extractUnchosen (mode : Bool → OTLeakage)
    (hsp0 : (mode false).senderPrivate = false) (hsp1 : (mode true).senderPrivate = false)
    (m : Fin 1 → Bool → ZMod 2) :
    ∀ y ∈ (((senderBatchOTCombiner Bool false true 1 (ZMod 2)).realJoint
        (otBehaviorWorld 1 (ZMod 2) mode) {1}
        (scOfRCInput m)).map (senderBatchExtractUnchosen ∘ Prod.fst)).support,
      y = some (m 0 true) := by
  intro y hy
  supp_cases hy with ⟨⟨vTop, ansTop⟩, hTop, rfl⟩
  rw [senderBatchOTCombiner_eq] at hTop
  obtain ⟨vSub, ansSub, hSub, rfl⟩ := mem_support_realJoint_unleakOT_compose _ _ _ _ hTop
  have h1Sub : (1 : Fin 2) ∈ Composition.subCoalition (Function.Embedding.refl (Fin 2)) {1} := by
    simp [Composition.mem_subCoalition]
  have hsum :=
    senderOTCombiner_unchosen_sum_eq Bool false true 1 (ZMod 2) mode hsp0 hsp1 _ h1Sub _ hSub
  rcases hrec : (vSub ⟨1, h1Sub⟩).received with ⟨r0, r1, ⟨⟩⟩
  rw [hrec] at hsum
  obtain ⟨t0, t1, ht0, ht1, hadd⟩ := hsum
  change (match (vSub ⟨1, h1Sub⟩).received with
    | (r0, r1, ()) =>
      match (r0 1 rfl).snd, (r1 1 rfl).snd with
      | some t0, some t1 => some (t0 0 true + t1 0 true)
      | _, _ => none) = some (m 0 true)
  rw [hrec]
  dsimp only
  rw [ht0, ht1]
  exact congrArg some (hadd 0 true)

/-- Counterexample: `senderBatchOTCombiner` fails sender privacy (`I = {1}`) whenever neither
candidate is sender-private (e.g., both `.senderLeaky` or `.bothLeaky`), since the corrupted
receiver recovers both additive share tables `r` and `m - r`. -/
theorem senderBatchOTCombiner_leaks_to_corrupt_receiver (mode : Bool → OTLeakage)
    (hsp0 : (mode false).senderPrivate = false) (hsp1 : (mode true).senderPrivate = false) :
    ¬ ∃ S, PerfectSemiHonestPrivate (senderBatchOTCombiner Bool false true 1 (ZMod 2))
      (otBehaviorWorld 1 (ZMod 2) mode) (batchOTFunctionality 1 (ZMod 2)) S :=
  not_perfectSemiHonestPrivate_of_unchosen_extract _ _ senderBatchExtractUnchosen
    (senderBatchOTCombiner_extractUnchosen mode hsp0 hsp1)

/-! ### Counterexample 3: `SC(RC, RC)` leaks unchosen message to corrupt receiver -/

/-- Helper extracting the unchosen sender message in a single `receiverOTCombiner` sub-call
from corrupt receiver coins `b₀`, candidate oracle answers, and masked table `table`. -/
@[expose] def receiverUnchosenAt (b₀ : Fin 1 → Bool)
    (p0 p1 p2 : (Fin 1 → ZMod 2) × Option (Fin 1 → Bool → ZMod 2))
    (table : Bool → Bool → Fin 1 → ZMod 2) : Option (ZMod 2) :=
  match p0.snd, p1.snd with
  | some r₀₀, some r₀₁ =>
    some (table (!(b₀ 0)) (b₀ 0) 0 -
      (if b₀ 0 then r₀₁ 0 (!(b₀ 0)) else r₀₀ 0 (!(b₀ 0))) - p2.fst 0)
  | _, _ => none

private def receiverViewUnchosen
    (v1 : PartyView ((batchOTSpec 1 (ZMod 2)).Query ()) (receiverOTCoins 1 (ZMod 2))
      (receiverOTSchedule Bool false true 1 (ZMod 2)) 1) : Option (ZMod 2) :=
  let (r0, r1, r2, msg, ()) := v1.received
  receiverUnchosenAt v1.coins (r0 1 rfl) (r1 1 rfl) (r2 1 rfl) (msg rfl)

private theorem realJoint_receiverOTCombiner_senderLeaky_extractUnchosen
    (m : Fin 1 → Bool → ZMod 2) (J : Finset (Fin 2)) (h1 : (1 : Fin 2) ∈ J) {v ans}
    (hv : (v, ans) ∈ ((receiverOTCombiner Bool false true 1 (ZMod 2)).realJoint
        (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .senderLeaky)) J
        (scOfRCInput m)).support) :
    receiverViewUnchosen (v ⟨1, h1⟩) = some (m 0 true) := by
  have hExt :=
    receiverOTCombiner_unchosen_of_not_senderPrivate Bool false true 1 (ZMod 2)
      (fun b => if b then .ideal else .senderLeaky) rfl J h1 (scOfRCInput m) hv
  rcases hrec : (v ⟨1, h1⟩).received with ⟨r0, r1, r2, msg, ⟨⟩⟩
  rw [hrec] at hExt
  obtain ⟨r₀₀, r₀₁, hr0, hr1, hval⟩ := hExt
  change receiverUnchosenAt (v ⟨1, h1⟩).coins
      ((match (v ⟨1, h1⟩).received with | (r0, _, _, _, ()) => r0) 1 rfl)
      ((match (v ⟨1, h1⟩).received with | (_, r1, _, _, ()) => r1) 1 rfl)
      ((match (v ⟨1, h1⟩).received with | (_, _, r2, _, ()) => r2) 1 rfl)
      ((match (v ⟨1, h1⟩).received with | (_, _, _, msg, ()) => msg) rfl) = some (m 0 true)
  rw [hrec]
  dsimp only [receiverUnchosenAt]
  rw [hr0, hr1]
  refine congrArg some ?_
  have h0 := hval 0
  cases hb : (v ⟨1, h1⟩).coins 0 <;> rw [hb] at h0 <;> exact h0

/-- Explicit corrupt-receiver extractor recovering the unchosen sender message `m 0 true` in
`scOfRCProtocol 1 (ZMod 2)`. -/
@[expose] def scOfRCExtractUnchosen :
    ((i : ({1} : Finset (Fin 2))) →
      PartyView ((batchOTSpec 1 (ZMod 2)).Query ())
        (Schedule.ComposedCoins (fun _ =>
          Schedule.ComposedCoins (fun _ => receiverOTCoins 1 (ZMod 2))
            (senderOTCoins 1 (ZMod 2)) (senderOTSchedule Bool false true 1 (ZMod 2)))
          (fun _ => Unit) (singleOTSchedule Unit () 1 (ZMod 2)))
        (Schedule.compose
          (fun _ => Schedule.compose (fun _ => receiverOTSchedule Bool false true 1 (ZMod 2))
            (senderOTSchedule Bool false true 1 (ZMod 2)))
          (singleOTSchedule Unit () 1 (ZMod 2))) i.val) → Option (ZMod 2) :=
  fun v =>
    let v1 := v ⟨1, Finset.mem_singleton_self 1⟩
    let ((), (subOuter, ())) := v1.coins
    let ((), (slot0, slot1, ())) := subOuter 1 rfl
    let (rA0, rA1, rA2, msgA, rB0, rB1, rB2, msgB, ()) := v1.received
    match receiverUnchosenAt (slot0 1 rfl) (rA0 1 rfl) (rA1 1 rfl) (rA2 1 rfl) (msgA rfl),
          receiverUnchosenAt (slot1 1 rfl) (rB0 1 rfl) (rB1 1 rfl) (rB2 1 rfl) (msgB rfl) with
    | some mA1, some mB1 => some (mA1 + mB1)
    | _, _ => none

/-- When candidate `false` is `.senderLeaky` and `true` is `.ideal`, `scOfRCExtractUnchosen`
recovers `some (m 0 true)` on every supported corrupt-receiver view of `scOfRCProtocol`. -/
theorem scOfRC_extractUnchosen (m : Fin 1 → Bool → ZMod 2) (y : Option (ZMod 2))
    (hy : y ∈ (((scOfRCProtocol 1 (ZMod 2)).realJoint
        (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .senderLeaky)) {1}
        (scOfRCInput m)).map (scOfRCExtractUnchosen ∘ Prod.fst)).support) :
    y = some (m 0 true) := by
  -- Peel `unleakOTProtocol` and `senderOTCombiner` to reach the two `receiverOTCombiner` calls.
  supp_cases hy with ⟨⟨vTop, ansTop⟩, hTop, rfl⟩
  obtain ⟨vMid, ansMid, hMid, rfl⟩ := mem_support_realJoint_unleakOT_compose _ _ _ _ hTop
  obtain ⟨r, vA, ansA, vB, ansB, hA, hB, rfl⟩ :=
    mem_support_realJoint_senderOTCombiner_compose Bool false true 1 (ZMod 2) _ _ _ _ hMid
  -- Each `receiverOTCombiner` call leaks its additive share of `m 0 true`.
  have h1Sub : (1 : Fin 2) ∈ Composition.subCoalition (Function.Embedding.refl (Fin 2))
      (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {1}) := by
    simp [Composition.mem_subCoalition]
  have hExtA := realJoint_receiverOTCombiner_senderLeaky_extractUnchosen r _ h1Sub hA
  have hExtB := realJoint_receiverOTCombiner_senderLeaky_extractUnchosen
    (fun j bit => m j bit - r j bit) _ h1Sub hB
  -- Sum the two extracted shares to recover `m 0 true`.
  change (match receiverViewUnchosen (vA ⟨1, h1Sub⟩), receiverViewUnchosen (vB ⟨1, h1Sub⟩) with
    | some mA1, some mB1 => some (mA1 + mB1)
    | _, _ => none) = some (m 0 true)
  rw [hExtA, hExtB]
  exact congrArg some (by abel)

/-- Counterexample: `SC(RC(false, true), RC(false, true))` fails sender privacy (`I = {1}`) when
candidate `false` is `.senderLeaky` and candidate `true` is `.ideal`. -/
theorem scOfRC_leaks_to_corrupt_receiver :
    ¬ ∃ S, PerfectSemiHonestPrivate (scOfRCProtocol 1 (ZMod 2))
      (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .senderLeaky))
      (batchOTFunctionality 1 (ZMod 2)) S :=
  not_perfectSemiHonestPrivate_of_unchosen_extract _ _ scOfRCExtractUnchosen scOfRC_extractUnchosen

end Cslib.Crypto.Protocols.MPC
