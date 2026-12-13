/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVSS.Concrete
import Mathlib.Tactic.NormNum.Prime

/-!
# UC verifiable secret sharing protocol and functionality tests
-/

set_option linter.privateModule false

/-!
## Concrete Behavioral and Codec Tests for `UCVSS/Protocol`

Strict private `module` test suite exercising
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCVSS/Protocol.lean` over the concrete Schnorr
group `(23, 11, 2)` (`n = 3, t = 1`, `dealer = 0`):

1. **Share codecs and domain boundaries (`codec23`, `shareDom`):** concrete round-trip encoding and
   decoding on `ZMod 11`, plus rejection of malformed bitstrings (`[false]`, out-of-range length
   `11`).
2. **Complaint detection & resolution validation (`hasComplaint`, `validResMap`):** concrete
   acceptance of valid resolution shares and rejection of tampered (`+ 1`) or missing shares via
   `schnorrGroups.smul_generator_injective`.
3. **Honest-dealer trace, bad-share complaint, open/reconstruction threshold, & negative
   boundaries:** checks dealer commit/share emission, honest share verification
   (`stepPartyCheckPure`), bad-share complaint emission (`bad_share_triggers_complaint`),
   corrupt party-`2` complaint routing (`VSSNetState.stepRouted`), dealer resolution
   (`stepDealerResolvePure`), honest `.dealt` finalization (`stepFinishDealPure`), opening and
   threshold reconstruction filtering tampered shares
   (`open_reconstruction_threshold_and_verified_filter`), non-dealer write rejection on `fvssNet`,
   premature check/open no-ops, corrupt-dealer commit-abort, and invalid-resolution abort
   (`finishDealOfReplies`).
-/
namespace CslibFrontierTests.Crypto.UCVSS

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.UCVSS
open Cslib.Crypto.Protocols.SecretSharing

/-! ### 1. Concrete `(23, 11, 2)` Schnorr group, parameters, and share codec -/

private def d23 : schnorrGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private abbrev Q23 : Type := ZMod (schnorrGroups.order d23)
private abbrev G23 : Type := schnorrGroups.Carrier d23

private instance : NeZero (schnorrGroups.order d23) := ⟨by decide⟩

private def g23 : G23 := schnorrGroups.generator d23

private noncomputable def params23 : Shamir.Params Q23 (Fin 3) where
  threshold := 1
  threshold_lt_card := by simp only [Fintype.card_fin]; omega
  point i := ((i.val + 1 : ℕ) : Q23)
  point_injective := fun i j h => by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  point_nonzero i := by fin_cases i <;> decide

/-- Concrete unary-length (`< 11`) `ShareCodec` on `Q23 = ZMod 11` for test isolation. -/
private def codec23 : ShareCodec Q23 where
  enc x := List.replicate x.val true
  dec w := if h : w.all id ∧ w.length < schnorrGroups.order d23 then
    some (w.length : Q23) else none
  dec_enc x := by
    have hall : (List.replicate x.val true).all id = true := by simp [List.all_replicate]
    have hlt : (List.replicate x.val true).length < schnorrGroups.order d23 := by
      simpa using ZMod.val_lt x
    rw [dite_eq_left_of_eq_true (eq_true ⟨hall, hlt⟩)]
    simp

private theorem codec23_concrete_and_malformed :
    codec23.enc (0 : Q23) = [] ∧
      codec23.enc (4 : Q23) = [true, true, true, true] ∧
      codec23.dec [] = some (0 : Q23) ∧
      codec23.dec [true, true, true, true] = some (4 : Q23) ∧
      shareDom codec23 0 [true, true, true, true] = true ∧
      codec23.dec [false] = none ∧
      codec23.dec (List.replicate 11 true) = none ∧
      shareDom codec23 0 [false] = false ∧
      shareDom codec23 0 (List.replicate 11 true) = false :=
  ⟨rfl, rfl, by decide, by decide, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 2. Complaint detection and Feldman resolution validation (`validResMap`) -/

private theorem hasComplaint_concrete :
    hasComplaint (fun _ : Fin 3 => some false) = false ∧
      hasComplaint (Function.update (fun _ : Fin 3 => some false) 2 (some true)) = true :=
  ⟨rfl, rfl⟩

private theorem not_verifyShare_succ (r : Shamir.Randomness params23) (s : Q23) (j : Fin 3) :
    ¬ Shamir.Feldman.verifyShare params23 g23 (Shamir.Feldman.commit params23 g23 r s) j
      (Shamir.share params23 r s j + 1) := by
  intro hv
  have hgood := Shamir.Feldman.verifyShare_commit params23 g23 r s j
  have hsm : (Shamir.share params23 r s j + 1) • g23 = (Shamir.share params23 r s j) • g23 :=
    hv.trans hgood.symm
  have heq := schnorrGroups.smul_generator_injective d23 hsm
  simp at heq

private theorem validResMap_bad1_false (r : Shamir.Randomness params23) (s : Q23) :
    validResMap params23 g23 (Shamir.Feldman.commit params23 g23 r s)
      (Function.update (fun _ => some false) 1 (some true))
      (fun j => if j = 1 then some (Shamir.share params23 r s 1 + 1) else none) = false := by
  simp [validResMap, List.finRange, not_verifyShare_succ r s 1]

private theorem validResMap_d23_accepts_good_and_rejects_tampered :
    let r : Shamir.Randomness params23 := fun _ => 3
    let C_vec := Shamir.Feldman.commit params23 g23 r (4 : Q23)
    let compl : Fin 3 → Option Bool := Function.update (fun _ => some false) 1 (some true)
    let goodRes : Fin 3 → Option Q23 :=
      fun j => if j = 1 then some (Shamir.share params23 r 4 1) else none
    let badRes : Fin 3 → Option Q23 :=
      fun j => if j = 1 then some (Shamir.share params23 r 4 1 + 1) else none
    let missingRes : Fin 3 → Option Q23 := fun _ => none
    validResMap params23 g23 C_vec compl goodRes = true ∧
      validResMap params23 g23 C_vec compl badRes = false ∧
      validResMap params23 g23 C_vec compl missingRes = false := by
  intro r C_vec compl goodRes badRes missingRes
  have hgood : Shamir.Feldman.verifyShare params23 g23 C_vec 1 (Shamir.share params23 r 4 1) :=
    Shamir.Feldman.verifyShare_commit params23 g23 r 4 1
  refine ⟨?_, validResMap_bad1_false r 4, ?_⟩
  · rw [validResMap, List.all_eq_true]; intro j _
    fin_cases j <;> simp [compl, goodRes, hgood]
  · simp [validResMap, List.finRange, compl, missingRes]

/-! ### 3. Honest-dealer trace with corrupt complaint (`C = {2}`) and negative boundaries -/

private theorem stepRouted_inl {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (C : Finset (Fin n)) (i : Fin n) (x : VSSSubIn n F G t)
    (stN : VSSNetState n F G t) :
    stN.stepRouted dealer codec C (.inl (i, x)) =
      if i ∈ C then (.inl (stN.onInput dealer codec i x).1, (stN.onInput dealer codec i x).2)
      else (.inl none, stN) :=
  routedPure_inl C _ _ i x stN

private theorem stepRouted_inr {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (C : Finset (Fin n)) (b : VSSNetBackQ n F G t)
    (stN : VSSNetState n F G t) :
    stN.stepRouted dealer codec C (.inr b) =
      (.inr (stN.onBackdoor b).1, (stN.onBackdoor b).2) := rfl

private theorem honest_dealer_step1 (κ : ℕ) :
    let C : Finset (Fin 3) := {2}
    let r : Shamir.Randomness params23 := fun _ => 3
    let st0 : VSSHybridState 3 Q23 G23 params23 := { dealerInput := some 4 }
    let stN0 := VSSNetState.init 3 0 Q23 G23 1 κ C
    let p1 := stepDealerWithRand 0 params23 g23 codec23 r 4 st0 stN0
    p1.1.dealerSent = true ∧
      p1.2.commitBcast.submitted = some (Shamir.Feldman.commit params23 g23 r 4) ∧
      (p1.2.shareChan 0).msg = some (codec23.enc (Shamir.share params23 r 4 0)) ∧
      (p1.2.shareChan 1).msg = some (codec23.enc (Shamir.share params23 r 4 1)) := by
  intro C r st0 stN0 p1
  refine ⟨rfl, rfl, ?_, ?_⟩ <;>
    simp [p1, stepDealerWithRand, sendSharesNet, List.finRange, VSSNetState.onInput,
      SmtState.input, shareDom, codec23.dec_enc, stN0, VSSNetState.init]

private theorem honest_dealer_fake_complaint_to_dealt (κ : ℕ) :
    let C : Finset (Fin 3) := {2}
    let r : Shamir.Randomness params23 := fun _ => 3
    let st0 : VSSHybridState 3 Q23 G23 params23 := { dealerInput := some 4 }
    let stN0 := VSSNetState.init 3 0 Q23 G23 1 κ C
    let p1 := stepDealerWithRand 0 params23 g23 codec23 r 4 st0 stN0
    let stN2 := (p1.2.stepRouted 0 codec23 C (.inr (.commitB .finalize))).2
    let stN3 := (stN2.stepRouted 0 codec23 C (.inr (.commitB (.deliver 0)))).2
    let stN4 := (stN3.stepRouted 0 codec23 C (.inr (.commitB (.deliver 1)))).2
    let stN5 := (stN4.stepRouted 0 codec23 C (.inr (.shareB 0 .arm))).2
    let stN6 := (stN5.stepRouted 0 codec23 C (.inr (.shareB 1 .arm))).2
    let stN7 := flushSharesNet 0 codec23 (List.finRange 3) stN6
    let stN8 := (stN7.stepRouted 0 codec23 C (.inr (.shareB 0 .deliver))).2
    let stN9 := (stN8.stepRouted 0 codec23 C (.inr (.shareB 1 .deliver))).2
    let p10 := stepPartyCheckPure 0 params23 g23 codec23 0 p1.1 stN9
    let p11 := stepPartyCheckPure 0 params23 g23 codec23 1 p10.1 p10.2
    let stN12 := (p11.2.stepRouted 0 codec23 C (.inl (2, .sendComplain true))).2
    let stN13 := (stN12.stepRouted 0 codec23 C (.inr (.complainB 0 .finalize))).2
    let stN14 := (stN13.stepRouted 0 codec23 C (.inr (.complainB 1 .finalize))).2
    let stN15 := (stN14.stepRouted 0 codec23 C
      (.inr (.complainB 2 (.corruptBroadcast (some true))))).2
    let stN16 := (stN15.stepRouted 0 codec23 C (.inr (.complainB 0 (.deliver 0)))).2
    let stN17 := (stN16.stepRouted 0 codec23 C (.inr (.complainB 1 (.deliver 0)))).2
    let stN18 := (stN17.stepRouted 0 codec23 C (.inr (.complainB 2 (.deliver 0)))).2
    let p19 := stepDealerResolvePure 0 params23 codec23 p11.1 stN18
    let stN20 := (p19.2.stepRouted 0 codec23 C (.inr (.complainB 0 (.deliver 1)))).2
    let stN21 := (stN20.stepRouted 0 codec23 C (.inr (.complainB 1 (.deliver 1)))).2
    let stN22 := (stN21.stepRouted 0 codec23 C (.inr (.complainB 2 (.deliver 1)))).2
    let stN23 := (stN22.stepRouted 0 codec23 C (.inr (.resolveB .finalize))).2
    let stN24 := (stN23.stepRouted 0 codec23 C (.inr (.resolveB (.deliver 1)))).2
    let p25 := stepFinishDealPure 0 params23 g23 codec23 1 p19.1 stN24
    p10.1.checked 0 = true ∧
      p11.1.checked 1 = true ∧
      p19.1.dealerResolved = true ∧
      p25.1.dealOut 1 = some true ∧
      p25.1.partyView 1 = some .dealt := by
  intro C r st0 stN0 p1 stN2 stN3 stN4 stN5 stN6 stN7 stN8 stN9 p10 p11 stN12 stN13 stN14 stN15
    stN16 stN17 stN18 p19 stN20 stN21 stN22 stN23 stN24 p25
  have hchk0 : p10.1.checked 0 = true ∧ (p10.2.complainBcast 0).submitted = some false := by
    simp [p10, stepPartyCheckPure, p1, stepDealerWithRand, sendSharesNet, shareDom,
      Option.isNone, r, C, st0, stN0, VSSNetState.init, stN9, stN8, stN7, stN6, stN5, stN4, stN3,
      stN2, flushSharesNet, List.finRange, VSSNetState.stepRouted, routedPure, routeNet,
      VSSNetState.onInput, VSSNetState.onBackdoor, BroadcastState.onInput,
      BroadcastState.onBackdoor, SmtState.input, SmtState.backdoor, Option.map,
      codec23.dec_enc, Shamir.Feldman.verifyShare_commit]
  have hchk1 : p11.1.checked 1 = true ∧ (p11.2.complainBcast 1).submitted = some false := by
    simp [p11, stepPartyCheckPure, p10, p1, stepDealerWithRand, sendSharesNet, shareDom,
      Option.isNone, r, C, st0, stN0, VSSNetState.init, stN9, stN8, stN7, stN6, stN5, stN4, stN3,
      stN2, flushSharesNet, List.finRange, VSSNetState.stepRouted, routedPure, routeNet,
      VSSNetState.onInput, VSSNetState.onBackdoor, BroadcastState.onInput,
      BroadcastState.onBackdoor, SmtState.input, SmtState.backdoor, Option.map,
      codec23.dec_enc, Shamir.Feldman.verifyShare_commit]
  have hres : p19.1.dealerResolved = true := by
    simp [p19, stepDealerResolvePure, p11, stepPartyCheckPure, p10, p1, stepDealerWithRand,
      sendSharesNet, shareDom, Option.isNone, st0, stN0, VSSNetState.init, C, r, stN18, stN17,
      stN16, stN15, stN14, stN13, stN12, stN9, stN8, stN7, stN6, stN5, stN4, stN3, stN2,
      flushSharesNet, SmtState.input, SmtState.backdoor, codec23.dec_enc,
      Shamir.Feldman.verifyShare_commit, VSSNetState.stepRouted, routedPure, routeNet,
      VSSNetState.onInput, VSSNetState.onBackdoor, BroadcastState.onInput,
      BroadcastState.onBackdoor, Option.map, pollComplainMap, hasComplaint, List.finRange,
      Fin.forall_fin_succ]
  have hfin : p25.1.dealOut 1 = some true ∧ p25.1.openOut 1 = none := by
    simp [p25, stepFinishDealPure, finishDealOfReplies, validResMap, p19, stepDealerResolvePure,
      C, r, stN24, stN23, stN22, stN21, stN20, stN18, stN17, stN16, stN15, stN14, stN13, stN12,
      p11, stepPartyCheckPure, p10, p1, stepDealerWithRand, sendSharesNet, shareDom, Option.isNone,
      st0, stN0, VSSNetState.init, stN9, stN8, stN7, stN6, stN5, stN4, stN3, stN2, flushSharesNet,
      SmtState.input, SmtState.backdoor, codec23.dec_enc, Shamir.Feldman.verifyShare_commit,
      VSSNetState.stepRouted, routedPure, routeNet, VSSNetState.onInput, VSSNetState.onBackdoor,
      BroadcastState.onInput, BroadcastState.onBackdoor, Option.map, pollComplainMap, hasComplaint,
      List.finRange, Fin.forall_fin_succ]
  refine ⟨?_, hchk1.1, hres, hfin.1, ?_⟩
  · exact hchk0.1
  · simp [VSSHybridState.partyView, hfin.1, hfin.2]

private theorem negative_protocol_and_subroutine_boundaries (κ : ℕ) :
    let st0 : VSSHybridState 3 Q23 G23 params23 := {}
    let stN0 := VSSNetState.init 3 0 Q23 G23 1 κ {0}
    let stNAbort := ((((stN0.stepRouted 0 codec23 {0}
      (.inr (.commitB (.corruptBroadcast none)))).2).stepRouted 0 codec23 {0}
      (.inr (.commitB (.deliver 1)))).2)
    (stN0.onInput 0 codec23 1 (.sendShare 0 [])).2 = stN0 ∧
      (stN0.onInput 0 codec23 1 (.sendCommit fun _ => 0)).2 = stN0 ∧
      (stepPartyCheckPure 0 params23 g23 codec23 1 st0 stN0).1.checked 1 = false ∧
      (stepOpenPure 0 params23 codec23 1 { st0 with openReq := fun _ => true } stN0).1.openSent 1 =
        false ∧
      (stepFinishDealPure 0 params23 g23 codec23 1 st0 stNAbort).1.partyView 1 =
        some .aborted := by
  intro st0 stN0 stNAbort
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  simp [stepFinishDealPure, st0, stNAbort, VSSNetState.stepRouted, routedPure, routeNet,
    VSSNetState.onInput, VSSNetState.onBackdoor, BroadcastState.onInput,
    BroadcastState.onBackdoor, Option.map, VSSHybridState.partyView, stN0, VSSNetState.init]

private theorem bad_share_triggers_complaint (κ : ℕ) :
    let C : Finset (Fin 3) := {0}
    let r : Shamir.Randomness params23 := fun _ => 3
    let C_vec := Shamir.Feldman.commit params23 g23 r (4 : Q23)
    let badShare := Shamir.share params23 r 4 1 + 1
    let st0 : VSSHybridState 3 Q23 G23 params23 := {}
    let stN0 := VSSNetState.init 3 0 Q23 G23 params23.threshold κ C
    let stN1 := (stN0.stepRouted 0 codec23 C (.inr (.commitB (.corruptBroadcast (some C_vec))))).2
    let stN2 := (stN1.stepRouted 0 codec23 C (.inr (.commitB (.deliver 1)))).2
    let stN3 := (stN2.stepRouted 0 codec23 C (.inl (0, .sendShare 1 (codec23.enc badShare)))).2
    let stN4 := (stN3.stepRouted 0 codec23 C (.inr (.shareB 1 .arm))).2
    let stN5 := (stN4.stepRouted 0 codec23 C (.inl (0, .flushShare 1))).2
    let stN6 := (stN5.stepRouted 0 codec23 C (.inr (.shareB 1 .deliver))).2
    let p7 := stepPartyCheckPure 0 params23 g23 codec23 1 st0 stN6
    p7.1.checked 1 = true ∧
      p7.1.partyShare 1 = none ∧
      (p7.2.complainBcast 1).submitted = some true := by
  intro C r C_vec badShare st0 stN0 stN1 stN2 stN3 stN4 stN5 stN6 p7
  have hbad : ¬Shamir.Feldman.verifyShare params23 g23 C_vec 1 badShare :=
    not_verifyShare_succ r 4 1
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [p7, stepPartyCheckPure, st0, stN6, stN5, stN4, stN3, stN2, stN1, stN0, VSSNetState.init,
      stepRouted_inl, stepRouted_inr, VSSNetState.onInput, VSSNetState.onBackdoor,
      BroadcastState.onInput, BroadcastState.onBackdoor, SmtState.input, SmtState.backdoor,
      shareDom, codec23.dec_enc, C, hbad, Option.isNone, Option.map]

private theorem reconstructFromOpens_one_good_one_bad (r : Shamir.Randomness params23) (s : Q23) :
    let C_vec := Shamir.Feldman.commit params23 g23 r s
    let f₁ : Fin 3 → Option Q23 := fun j =>
      if j = 0 then some (Shamir.share params23 r s 0)
      else if j = 2 then some (Shamir.share params23 r s 2 + 1)
      else none
    reconstructFromOpens params23 g23 C_vec f₁ = none := by
  intro C_vec f₁
  have hbad2 :
      ¬Shamir.Feldman.verifyShare params23 g23 C_vec 2 (Shamir.share params23 r s 2 + 1) :=
    not_verifyShare_succ r s 2
  dsimp only [reconstructFromOpens]
  split_ifs with hcard1
  · exfalso
    refine absurd (hcard1.trans (Finset.card_le_card (t := ({0} : Finset (Fin 3))) ?_)) (by
      simp [params23])
    intro j hj
    replace hj := (Finset.mem_filter.mp hj).2
    fin_cases j
    · simp
    · simp [f₁] at hj
    · simp [f₁, hbad2] at hj
  · rfl

private theorem reconstructFromOpens_two_good_one_bad (r : Shamir.Randomness params23) (s : Q23) :
    let C_vec := Shamir.Feldman.commit params23 g23 r s
    let f₂ : Fin 3 → Option Q23 := fun j =>
      if j = 2 then some (Shamir.share params23 r s 2 + 1) else some (Shamir.share params23 r s j)
    reconstructFromOpens params23 g23 C_vec f₂ = some s := by
  intro C_vec f₂
  have hver0 : Shamir.Feldman.verifyShare params23 g23 C_vec 0 (Shamir.share params23 r s 0) :=
    Shamir.Feldman.verifyShare_commit params23 g23 r s 0
  have hver1 : Shamir.Feldman.verifyShare params23 g23 C_vec 1 (Shamir.share params23 r s 1) :=
    Shamir.Feldman.verifyShare_commit params23 g23 r s 1
  dsimp only [reconstructFromOpens]
  split_ifs with hcard2
  · congr 1
    refine schnorrGroups.smul_generator_injective d23
      ((Shamir.Feldman.reconstruct_smul_eq_commit_zero_of_verified params23 g23 C_vec hcard2 _
        ?_).trans (Shamir.Feldman.commit_zero params23 g23 r s))
    rintro ⟨j, hj⟩
    have hj' := (Finset.mem_filter.mp hj).2
    cases hfj : f₂ j with
    | none => simp [hfj] at hj'
    | some σ =>
      rw [hfj] at hj'
      dsimp only at hj' ⊢
      split_ifs at hj' ⊢ with hok
      · exact hok
      · simp at hj'
  · exfalso
    refine hcard2 (le_trans (by simp [params23])
      (Finset.card_le_card (s := ({0, 1} : Finset (Fin 3))) ?_))
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · simp [Finset.mem_filter, f₂, hver0]
    · simp [Finset.mem_filter, f₂, hver1]

private theorem open_reconstruction_threshold_and_verified_filter (κ : ℕ) :
    let C : Finset (Fin 3) := {2}
    let r : Shamir.Randomness params23 := fun _ => 3
    let C_vec := Shamir.Feldman.commit params23 g23 r (4 : Q23)
    let stH : VSSHybridState 3 Q23 G23 params23 :=
      { dealOut := fun j => if j = 2 then none else some true
        dealCommit := fun _ => some C_vec
        partyShare := fun j => some (Shamir.share params23 r 4 j)
        openReq := fun _ => true }
    let stN0 := VSSNetState.init 3 0 Q23 G23 1 κ C
    let p0 := stepOpenPure 0 params23 codec23 0 stH stN0
    let p1 := stepOpenPure 0 params23 codec23 1 p0.1 p0.2
    let stN1 := (p1.2.stepRouted 0 codec23 C (.inr (.openB 0 .finalize))).2
    let stN2 := (stN1.stepRouted 0 codec23 C (.inr (.openB 0 (.deliver 1)))).2
    let stN3 := (stN2.stepRouted 0 codec23 C
      (.inr (.openB 2 (.corruptBroadcast (some (Shamir.share params23 r 4 2 + 1)))))).2
    let stN4 := (stN3.stepRouted 0 codec23 C (.inr (.openB 2 (.deliver 1)))).2
    let pOne := stepFinishOpenPure params23 g23 1 p1.1 stN4
    let stN5 := (stN4.stepRouted 0 codec23 C (.inr (.openB 1 .finalize))).2
    let stN6 := (stN5.stepRouted 0 codec23 C (.inr (.openB 1 (.deliver 1)))).2
    let pTwo := stepFinishOpenPure params23 g23 1 p1.1 stN6
    p0.1.openSent 0 = true ∧
      p1.1.openSent 1 = true ∧
      pOne.1.openOut 1 = none ∧
      pOne.1.partyView 1 = some .dealt ∧
      pTwo.1.openOut 1 = some 4 ∧
      pTwo.1.partyView 1 = some (.reconstructed 4) := by
  intro C r C_vec stH stN0 p0 p1 stN1 stN2 stN3 stN4 pOne stN5 stN6 pTwo
  have hpoll4 : pollOpenMap 1 stN4 = fun j =>
      if j = 0 then some (Shamir.share params23 r 4 0)
      else if j = 2 then some (Shamir.share params23 r 4 2 + 1)
      else none := by
    ext j; fin_cases j <;>
      simp [pollOpenMap, stN4, stN3, stN2, stN1, p1, p0, stepOpenPure, stH, stN0,
        VSSNetState.init, VSSNetState.stepRouted, routedPure, routeNet, VSSNetState.onInput,
        VSSNetState.onBackdoor, BroadcastState.onInput, BroadcastState.onBackdoor, Option.isNone,
        Option.map, C]
  have hpoll6 : pollOpenMap 1 stN6 = fun j =>
      if j = 2 then some (Shamir.share params23 r 4 2 + 1)
      else some (Shamir.share params23 r 4 j) := by
    ext j; fin_cases j <;>
      simp [pollOpenMap, stN6, stN5, stN4, stN3, stN2, stN1, p1, p0, stepOpenPure, stH, stN0,
        VSSNetState.init, VSSNetState.stepRouted, routedPure, routeNet, VSSNetState.onInput,
        VSSNetState.onBackdoor, BroadcastState.onInput, BroadcastState.onBackdoor, Option.isNone,
        Option.map, C]
  have hrecOne : reconstructFromOpens params23 g23 C_vec (pollOpenMap 1 stN4) = none := by
    rw [hpoll4]; exact reconstructFromOpens_one_good_one_bad r 4
  have hrecTwo : reconstructFromOpens params23 g23 C_vec (pollOpenMap 1 stN6) = some 4 := by
    rw [hpoll6]; exact reconstructFromOpens_two_good_one_bad r 4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [pOne, pTwo, stepFinishOpenPure, p1, p0, stepOpenPure, stH, hrecOne, hrecTwo,
      VSSHybridState.partyView]

private theorem invalid_resolution_forces_abort :
    let r : Shamir.Randomness params23 := fun _ => 3
    let C_vec := Shamir.Feldman.commit params23 g23 r (4 : Q23)
    let compl : Fin 3 → Option Bool := Function.update (fun _ => some false) 1 (some true)
    let badRes : Fin 3 → Option Q23 :=
      fun j => if j = 1 then some (Shamir.share params23 r 4 1 + 1) else none
    let st0 : VSSHybridState 3 Q23 G23 params23 := {}
    let st1 := finishDealOfReplies params23 g23 1 st0 C_vec compl
      (some (.resolveOut (.delivered (some badRes))))
    st1.dealOut 1 = some false ∧ st1.partyView 1 = some .aborted := by
  intro r C_vec compl badRes st0 st1
  have hval : validResMap params23 g23 C_vec compl badRes = false := validResMap_bad1_false r 4
  refine ⟨?_, ?_⟩ <;> simp [st1, st0, finishDealOfReplies, hval, VSSHybridState.partyView]

end CslibFrontierTests.Crypto.UCVSS

/-!
## Executable Trace and Module-Client Tests for Ideal VSS (`fvss`)

Strict private `module` test suite exercising
`CslibFrontier/Crypto/Protocols/UC/Functionality/VSS.lean`:

1. **Honest deal, open, and reconstruction trace (`n = 3, dealer = 0, C = {2}`)**: checks receipt
   delivery (`.dealt`), rejection of premature `deliverOpen` before `honestOpen` and `openReq`,
   unlocking of `openedSecret` on the first honest `openReq`, and consistent `.reconstructed 42`.
2. **Honest-dealer non-preemption, write-once `submitted`, early delivery, receipt-before-open, and
   corrupt-only `openReq` isolation**: checks that non-dealer `.deal 99`, second dealer `.deal 43`,
   `finalizeDeal` before `deal`, `deliverDeal 1` before `finalizeDeal`, `corruptDeal none` against
   an honest dealer, honest `.openReq` after `finalizeDeal` but before `deliverDeal 1`, and corrupt
   party `2`'s `.openReq`/`.deliverOpen 2` all fail to overwrite, pre-empt, or reveal the secret.
3. **Corrupt-dealer consistent reconstruction and binding (`n = 3, dealer = 0, C = {0}`)**: checks
   that once a corrupt dealer latches `some 77`, later `corruptDeal none`/`some 99` are ignored and
   both honest parties reconstruct `77`.
4. **Corrupt-dealer unanimous abort (`n = 3, dealer = 0, C = {0}`)**: checks that latching `none`
   delivers `.aborted` to both honest parties and turns later `corruptDeal`/`openReq`/`deliverOpen`
   into no-ops.
5. **Deal-phase parity-leakage privacy witness**: exercises `fvss_deal_privacy` with non-constant
   parity leakage `fun s : ℕ => s % 2` on distinct secrets `2` and `4` along a 4-query
   environment/adversary program `parityDealProg`.
6. **Commitment-leakage separation for `fvssCommitted`**: checks that `fvssCommitted 3 0 ℕ ℕ 1`
   produces distinct backdoor `.poll` replies for secrets `2` and `5`.
-/
namespace CslibFrontierTests.Crypto.UCVSSFunctionality

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC

private def runStep {n : ℕ} {S L : Type} (dealer : Fin n) (leak : S → L)
    (st : VSSState n S) (act : (Fin n × VSSInput S) ⊕ VSSBackQ n S) : VSSState n S :=
  match act with
  | .inl (i, x) => (st.onInput dealer i x).2
  | .inr q => (st.onBackdoor dealer leak q).2

private def runTrace {n : ℕ} {S L : Type} (dealer : Fin n) (leak : S → L)
    (init : VSSState n S) (acts : List ((Fin n × VSSInput S) ⊕ VSSBackQ n S)) : VSSState n S :=
  acts.foldl (runStep dealer leak) init

/-! ### 1. Honest deal + open + reconstruct (`n = 3, dealer = 0, C = {2}`) -/

private def honestAfterDeal : VSSState 3 ℕ :=
  runTrace (0 : Fin 3) (fun _ : ℕ => ()) { corrupt := ({2} : Finset (Fin 3)) }
    [ .inl (0, .deal 42),
      .inr .finalizeDeal,
      .inr (.deliverDeal 0),
      .inr (.deliverDeal 1),
      .inr (.deliverOpen 0) ]

private def honestAfterParty1Open : VSSState 3 ℕ :=
  runTrace (0 : Fin 3) (fun _ : ℕ => ()) honestAfterDeal
    [ .inl (1, .openReq),
      .inr (.deliverOpen 0),
      .inr (.deliverOpen 1) ]

private def honestAfterBothOpen : VSSState 3 ℕ :=
  runTrace (0 : Fin 3) (fun _ : ℕ => ()) honestAfterParty1Open
    [ .inl (0, .openReq),
      .inr (.deliverOpen 0) ]

private theorem honestDeal_open_reconstruct_trace :
    honestAfterDeal.partyView 0 = some .dealt ∧
      honestAfterDeal.partyView 1 = some .dealt ∧
      (honestAfterDeal.status fun _ => ()).openedSecret = none ∧
      honestAfterParty1Open.honestOpen = true ∧
      (honestAfterParty1Open.status fun _ => ()).openedSecret = some 42 ∧
      honestAfterParty1Open.partyView 0 = some .dealt ∧
      honestAfterParty1Open.partyView 1 = some (.reconstructed 42) ∧
      honestAfterBothOpen.partyView 0 = some (.reconstructed 42) ∧
      honestAfterBothOpen.partyView 1 = some (.reconstructed 42) := by
  decide

/-! ### 2. Non-preemption, write-once `submitted`, early delivery, receipt-before-open -/

private def honestPreemptAttempt : VSSState 3 ℕ :=
  runTrace (0 : Fin 3) (fun _ : ℕ => ()) { corrupt := ({2} : Finset (Fin 3)) }
    [ .inl (1, .deal 99),
      .inr .finalizeDeal,
      .inr (.deliverDeal 1),
      .inr (.corruptDeal none),
      .inl (1, .openReq) ]

private def receiptBeforeOpenAttempt : VSSState 3 ℕ :=
  runTrace (0 : Fin 3) (fun _ : ℕ => ()) honestPreemptAttempt
    [ .inl (0, .deal 42),
      .inl (0, .deal 43),
      .inr .finalizeDeal,
      .inl (1, .openReq),
      .inr (.deliverOpen 1) ]

private def corruptOnlyOpenAttempt : VSSState 3 ℕ :=
  runTrace (0 : Fin 3) (fun _ : ℕ => ()) receiptBeforeOpenAttempt
    [ .inr (.deliverDeal 2),
      .inl (2, .openReq),
      .inr (.deliverOpen 2) ]

private theorem honestDealer_negative_rules_and_isolation :
    honestPreemptAttempt.submitted = none ∧
      honestPreemptAttempt.dealOutcome = none ∧
      honestPreemptAttempt.dealtDelivered = ∅ ∧
      honestPreemptAttempt.openReqs = ∅ ∧
      honestPreemptAttempt.honestOpen = false ∧
      receiptBeforeOpenAttempt.submitted = some 42 ∧
      receiptBeforeOpenAttempt.dealOutcome = some (some 42) ∧
      receiptBeforeOpenAttempt.honestOpen = false ∧
      receiptBeforeOpenAttempt.openReqs = ∅ ∧
      receiptBeforeOpenAttempt.openDelivered = ∅ ∧
      receiptBeforeOpenAttempt.partyView 1 = none ∧
      corruptOnlyOpenAttempt.honestOpen = false ∧
      (corruptOnlyOpenAttempt.status fun _ => ()).openedSecret = none ∧
      corruptOnlyOpenAttempt.openDelivered = ∅ ∧
      corruptOnlyOpenAttempt.partyView 2 = some .dealt := by
  decide

/-! ### 3. Corrupt-dealer consistent reconstruction & binding (`C = {0}`) -/

private def corruptDealtState : VSSState 3 ℕ :=
  runTrace (0 : Fin 3) (fun _ : ℕ => ()) { corrupt := ({0} : Finset (Fin 3)) }
    [ .inr (.corruptDeal (some 77)),
      .inr (.deliverDeal 1),
      .inr (.deliverDeal 2),
      .inr (.corruptDeal none),
      .inr (.corruptDeal (some 99)) ]

private def corruptReconstructedState : VSSState 3 ℕ :=
  runTrace (0 : Fin 3) (fun _ : ℕ => ()) corruptDealtState
    [ .inl (1, .openReq),
      .inl (2, .openReq),
      .inr (.deliverOpen 1),
      .inr (.deliverOpen 2) ]

private theorem corruptDealer_consistent_and_binding :
    corruptDealtState.dealOutcome = some (some 77) ∧
      corruptDealtState.partyView 1 = some .dealt ∧
      corruptDealtState.partyView 2 = some .dealt ∧
      corruptReconstructedState.partyView 1 = some (.reconstructed 77) ∧
      corruptReconstructedState.partyView 2 = some (.reconstructed 77) := by
  decide

/-! ### 4. Corrupt-dealer unanimous abort (`C = {0}`) -/

private def corruptAbortedState : VSSState 3 ℕ :=
  runTrace (0 : Fin 3) (fun _ : ℕ => ()) { corrupt := ({0} : Finset (Fin 3)) }
    [ .inr (.corruptDeal none),
      .inr (.deliverDeal 1),
      .inr (.deliverDeal 2),
      .inr (.corruptDeal (some 77)),
      .inl (1, .openReq),
      .inr (.deliverOpen 1) ]

private theorem corruptDealer_unanimous_abort :
    corruptAbortedState.dealOutcome = some none ∧
      corruptAbortedState.partyView 1 = some .aborted ∧
      corruptAbortedState.partyView 2 = some .aborted ∧
      corruptAbortedState.openReqs = ∅ ∧
      corruptAbortedState.openDelivered = ∅ := by
  decide

/-! ### 5. Deal-phase parity-leakage privacy witness -/

private def parityDealProg :
    VSSProg 3 ℕ ℕ (Option (VSSOutput ℕ) × RoutedNetR (VSSOutput ℕ) (VSSBackR 3 ℕ ℕ)) := do
  let _ ← queryAdv (.inr .finalizeDeal)
  let _ ← queryAdv (.inr (.deliverDeal 1))
  let back ← queryAdv (.inr .poll)
  let out1 ← queryParty 1 .poll
  return (out1, back)

/-- Under non-constant parity leakage `· % 2`, secrets `2` and `4` induce the exact same output
computation along the 4-query deal-phase program `parityDealProg`. -/
private theorem fvss_parity_deal_privacy (κ : ℕ) :
    (Prod.fst <$> (corruptRouter ({2} : Finset (Fin 3))
        ((fvss 3 (0 : Fin 3) ℕ ℕ (· % 2)).toProtocol κ {2})).runFrom parityDealProg
        (({ corrupt := ({2} : Finset (Fin 3)) } : VSSState 3 ℕ).onInput 0 0 (.deal 2)).2) =
      (Prod.fst <$> (corruptRouter ({2} : Finset (Fin 3))
        ((fvss 3 (0 : Fin 3) ℕ ℕ (· % 2)).toProtocol κ {2})).runFrom parityDealProg
        (({ corrupt := ({2} : Finset (Fin 3)) } : VSSState 3 ℕ).onInput 0 0 (.deal 4)).2) := by
  refine fvss_deal_privacy (0 : Fin 3) (· % 2) κ {2} (by decide) parityDealProg ?_
  dsimp only [parityDealProg]
  refine (ProbOracleComp.QueriesSatisfy.query trivial).bind fun _ => ?_
  refine (ProbOracleComp.QueriesSatisfy.query trivial).bind fun _ => ?_
  refine (ProbOracleComp.QueriesSatisfy.query trivial).bind fun _ => ?_
  refine (ProbOracleComp.QueriesSatisfy.query trivial).bind fun _ => ?_
  exact OracleComp.QueriesSatisfy.pure _

/-! ### 6. Commitment leakage witness for `fvssCommitted` -/

/-- In `fvssCommitted 3 0 ℕ ℕ (1 : ℕ)`, backdoor `.poll` produces distinct replies for secrets `2`
and `5`, witnessing that `fvssCommitted` leaks `s • (1 : ℕ)`. -/
private theorem fvssCommitted_leaks_commitment :
    let F := fvssCommitted 3 (0 : Fin 3) ℕ ℕ (1 : ℕ)
    let st2 := (({ corrupt := ({2} : Finset (Fin 3)) } : VSSState 3 ℕ).onInput 0 0 (.deal 2)).2
    let st5 := (({ corrupt := ({2} : Finset (Fin 3)) } : VSSState 3 ℕ).onInput 0 0 (.deal 5)).2
    ((F.onBackdoor .poll st2).eval).map Prod.fst ≠
      ((F.onBackdoor .poll st5).eval).map Prod.fst := by
  intro F st2 st5 h
  have hpure : PMF.pure (st2.onBackdoor (0 : Fin 3) (fun s : ℕ => s • (1 : ℕ)) .poll).1 =
      PMF.pure (st5.onBackdoor (0 : Fin 3) (fun s : ℕ => s • (1 : ℕ)) .poll).1 := by
    simpa only [F, fvssCommitted, fvss, ProbComp.eval_pure, PMF.pure_map] using h
  have hmem : (st2.onBackdoor (0 : Fin 3) (fun s : ℕ => s • (1 : ℕ)) .poll).1 ∈
      (PMF.pure (st5.onBackdoor (0 : Fin 3) (fun s : ℕ => s • (1 : ℕ)) .poll).1).support := by
    rw [← hpure, PMF.mem_support_pure_iff]
  rw [PMF.mem_support_pure_iff] at hmem
  have hst : (st2.status (fun s : ℕ => s • (1 : ℕ))).submittedLeak =
      (st5.status (fun s : ℕ => s • (1 : ℕ))).submittedLeak :=
    congrArg VSSStatus.submittedLeak (VSSBackR.status.inj hmem)
  have hsmul : (2 : ℕ) • (1 : ℕ) = (5 : ℕ) • (1 : ℕ) := by
    simpa only [st2, st5, VSSState.onInput, VSSState.status, Option.isNone_none, and_self,
      ↓reduceIte, Option.map_some, Option.some.injEq] using hst
  revert hsmul
  decide

end CslibFrontierTests.Crypto.UCVSSFunctionality

namespace CslibFrontierTests.Crypto.UCVSS

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.UCVSS
open scoped NNReal

private def simHiding23 : Adversary 3
    (RoutedNetQ 3 (VSSInput Q23) (VSSFullNetQ 3 Q23 G23 params23.threshold))
    (RoutedNetR (VSSOutput Q23) (VSSFullNetR 3 Q23 G23 params23.threshold))
    (RoutedNetQ 3 (VSSInput Q23) (VSSBackQ 3 Q23))
    (RoutedNetR (VSSOutput Q23) (VSSBackR 3 Q23 Unit)) := fun _ _ =>
  { State := Bool
    init := pure false
    handle := fun q s => match q with
      | .inl _ => pure (.inr (.inl .ack), s)
      | .inr (.inl .stepDealer) => do
        let _ ← Cslib.ProbOracleComp.query (.inr .poll)
        return (.inr (.inl .ack), true)
      | .inr (.inr (.inr (.commitB .poll))) =>
        let C_vec? := if s then some (fun (_ : Fin (params23.threshold + 1)) => g23) else none
        return (.inr (.inr (.inr (.commitR (.status C_vec? C_vec? ∅)))), s)
      | .inr _ => return (.inr (.inl .ack), s) }

example :
    Game.succProbability
        (ucDummyGame (vssProtocol 3 0 Q23 G23 params23 g23 codec23)
          (commitLeakTest 3 0 Q23 G23 params23.threshold g23) 0) = 1 ∧
      Game.succProbability
        (ucGame (fvssHiding 3 0 Q23).toProtocol simHiding23
          (commitLeakTest 3 0 Q23 G23 params23.threshold g23) 0) = 1 / 2 ∧
      Game.advantage
        (ucDummyGame (vssProtocol 3 0 Q23 G23 params23 g23 codec23)
          (commitLeakTest 3 0 Q23 G23 params23.threshold g23) 0)
        (ucGame (fvssHiding 3 0 Q23).toProtocol simHiding23
          (commitLeakTest 3 0 Q23 G23 params23.threshold g23) 0) = 1 / 2 ∧
      ¬ Game.IndistinguishableWithin
        (ucDummyGame (vssProtocol 3 0 Q23 G23 params23 g23 codec23))
        (ucGame (fvssHiding 3 0 Q23).toProtocol simHiding23)
        ucWithinCalls (fun _ _ => (1 / 4 : ℝ≥0)) ∧
      ¬ EmulatesDummyWithin (vssProtocol 3 0 Q23 G23 params23 g23 codec23)
        (fvssHiding 3 0 Q23).toProtocol 1 (fun _ _ => (1 / 4 : ℝ≥0)) ∧
      ¬ RealizesWithin (vssProtocol 3 0 Q23 G23 params23 g23 codec23)
        (fvssHiding 3 0 Q23) 1 (fun _ _ _ => (1 / 4 : ℝ≥0)) ∧
      ¬ Realizes (vssProtocol 3 0 Q23 G23 params23 g23 codec23) (fvssHiding 3 0 Q23) := by
  have hg : g23 ≠ 0 := SchnorrGroup.generator_ne_zero d23
  have hreal :
      Game.succProbability
        (ucDummyGame (vssProtocol 3 0 Q23 G23 params23 g23 codec23)
          (commitLeakTest 3 0 Q23 G23 params23.threshold g23) 0) = 1 :=
    succProbability_vssProtocol_commitLeakTest 3 0 Q23 G23 params23 hg codec23 0
  have hideal :
      Game.succProbability
        (ucGame (fvssHiding 3 0 Q23).toProtocol simHiding23
          (commitLeakTest 3 0 Q23 G23 params23.threshold g23) 0) = 1 / 2 :=
    succProbability_fvssHiding_commitLeakTest 3 0 Q23 G23 params23.threshold g23 simHiding23 0
  have hadv :
      Game.advantage
        (ucDummyGame (vssProtocol 3 0 Q23 G23 params23 g23 codec23)
          (commitLeakTest 3 0 Q23 G23 params23.threshold g23) 0)
        (ucGame (fvssHiding 3 0 Q23).toProtocol simHiding23
          (commitLeakTest 3 0 Q23 G23 params23.threshold g23) 0) = 1 / 2 :=
    advantage_vssProtocol_fvssHiding_commitLeakTest 3 0 Q23 G23 params23 hg codec23 simHiding23 0
  refine ⟨hreal, hideal, hadv,
    not_vssProtocol_indistinguishableWithin_fvssHiding 3 0 Q23 G23 params23 hg codec23
      simHiding23 (fun _ _ => (1 / 4 : ℝ≥0)) 0 (by norm_num),
    not_vssProtocol_emulatesDummyWithin_fvssHiding 3 0 Q23 G23 params23 hg codec23
      1 (fun _ _ => (1 / 4 : ℝ≥0)) 0 (by norm_num),
    not_vssProtocol_realizesWithin_fvssHiding 3 0 Q23 G23 params23 hg codec23
      1 (fun _ _ _ => (1 / 4 : ℝ≥0)) 0 (by norm_num),
    not_vssProtocol_realizes_fvssHiding 3 0 Q23 G23 params23 hg codec23⟩

end CslibFrontierTests.Crypto.UCVSS
