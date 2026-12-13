/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Crypto.Protocols.MPC.GMW.ProbDDH
import CslibFrontier.Tactic.RealizePPT

/-!
# Tests for Plain-Model Fair-Coin `PrimeOrderGroupFamily` DDH-GMW

External-module non-vacuity and concrete round-count witnesses for
`CslibFrontier.Crypto.Protocols.MPC.GMW.ProbDDH` on a 2-party AND circuit and a 2-party randomized
AND circuit over any `PrimeOrderGroupFamily` `F`:

* Corrupted receiver `I = {1}` has `9` receiver-corrupted and `0` sender-corrupted OT rounds on the
  2-party AND circuit (`27` and `0` on the randomized circuit), instantiating
  `advantage_gmwDDHOTProb_le` and `advantage_gmwDDHOTProbRandomized_le`.
* Corrupted sender `I = {0}` has `0` receiver-corrupted and `9` sender-corrupted OT rounds on the
  2-party AND circuit, instantiating the unconditional statistical bound
  `advantage_gmwDDHOTProb_of_receiverRounds_empty` (`≤ 9 * (2 / 2 ^ nSec)`) and
  `negligible_advantage_gmwDDHOTProb_of_receiverRounds_empty`.
* Empty coalition `I = ∅` instantiates `advantage_gmwDDHOTProb_empty` (`= 0`).
* Under `F.DDH setup`, corrupted receiver `I = {1}` instantiates both uniform strict-PPT
  asymptotic corollaries (`DDH.negligible_advantage_gmwDDHOTProb` and
  `DDH.negligible_advantage_gmwDDHOTProbRandomized`) with external `module` distinguishers
  reading jointly both parties' outputs (honest `0` and corrupted `1`) and the corrupted party's
  encoded view (`ddhOTComposedViewWords`, `encDDHOTComposedViews` — received transcript and coins)
  across parameters `(nSec, d)`.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Probability Cslib.Circuits Cslib.Crypto.Protocols.MPC
open Turing.MultiTapeTM
open scoped NNReal

private def twoPartyAndCircuit : Circuit Boolean.signature (2 * 1) (2 * 1) where
  size := 1
  program := Program.empty.gate ⟨Boolean.Op.and, fun j => Wire.input j⟩
  outputs := fun _ => Wire.gate 0

private def twoPartyMaskCircuit : Circuit Boolean.signature (2 * 1 + 1) (2 * 1) where
  size := 1
  program := Program.empty.gate
    ⟨Boolean.Op.and,
      Fin.cases (Wire.input (⟨0, by decide⟩ : Fin (2 * 1 + 1)))
        (fun _ => Wire.input (⟨2, by decide⟩ : Fin (2 * 1 + 1)))⟩
  outputs := fun _ => Wire.gate 0

/-- Concrete witness for deterministic fair-coin DDH-GMW on `twoPartyAndCircuit` across all three
nontrivial regimes: `I = {1}` (`9` receiver rounds, `0` sender rounds), `I = {0}` (`0` receiver
rounds, `9` sender rounds, unconditional `9 * (2 / 2 ^ nSec)` bound and `Negligible`), and `I = ∅`
(exact `0` advantage). -/
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (nSec : ℕ)
    (x : (nSec : ℕ) → F.Desc → (i : Fin 2) → BitString 1) :
    (receiverOracleRounds ({1} : Finset (Fin 2)) (gmwOT12Schedule 2 1 1 twoPartyAndCircuit)).card =
        9 ∧
    (senderOracleRounds ({0} : Finset (Fin 2)) (gmwOT12Schedule 2 1 1 twoPartyAndCircuit)).card =
        9 ∧
    (∀ D₁, setupSemiHonestAdvantage (setup nSec)
        (fun d => gmwDDHOTProbProtocol F nSec d 2 1 1 twoPartyAndCircuit) (fun _ => noOracleWorld)
        (fun _ => .ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit)) {1}
        (fun d => gmwDDHOTProbSim F nSec d 2 1 1 twoPartyAndCircuit {1}) (x nSec) (D₁ nSec) ≤
      (∑ j ∈ receiverOracleRounds {1} (gmwOT12Schedule 2 1 1 twoPartyAndCircuit),
        Game.advantage
          (F.ddhRealGame setup (F.roundEnvToDDHDistinguisher
            (ddhOTProbRoundEnvProg F
              (fun d => gmwGroupOTProtocol (F.generator d) 2 1 1 twoPartyAndCircuit)
              {1} x D₁ j)) nSec)
          (F.ddhRandomGame setup (F.roundEnvToDDHDistinguisher
            (ddhOTProbRoundEnvProg F
              (fun d => gmwGroupOTProtocol (F.generator d) 2 1 1 twoPartyAndCircuit)
              {1} x D₁ j)) nSec)) +
        (9 : ℝ≥0) * (14 / 2 ^ nSec)) ∧
    (∀ D₀ : ℕ → _,
      setupSemiHonestAdvantage (setup nSec)
        (fun d => gmwDDHOTProbProtocol F nSec d 2 1 1 twoPartyAndCircuit) (fun _ => noOracleWorld)
        (fun _ => .ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit)) {0}
        (fun d => gmwDDHOTProbSim F nSec d 2 1 1 twoPartyAndCircuit {0}) (x nSec) (D₀ nSec) ≤
          (9 : ℝ≥0) * (2 / 2 ^ nSec) ∧
      Negligible fun k =>
        setupSemiHonestAdvantage (setup k)
          (fun d => gmwDDHOTProbProtocol F k d 2 1 1 twoPartyAndCircuit) (fun _ => noOracleWorld)
          (fun _ => .ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit)) {0}
          (fun d => gmwDDHOTProbSim F k d 2 1 1 twoPartyAndCircuit {0}) (x k) (D₀ k)) ∧
    (∀ Dₑ, setupSemiHonestAdvantage (setup nSec)
        (fun d => gmwDDHOTProbProtocol F nSec d 2 1 1 twoPartyAndCircuit) (fun _ => noOracleWorld)
        (fun _ => .ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit)) ∅
        (fun d => gmwDDHOTProbSim F nSec d 2 1 1 twoPartyAndCircuit ∅) (x nSec) Dₑ = 0) := by
  have hrecv1 : (receiverOracleRounds ({1} : Finset (Fin 2))
      (gmwOT12Schedule 2 1 1 twoPartyAndCircuit)).card = 9 := by decide
  have hsend1 : (senderOracleRounds ({1} : Finset (Fin 2))
      (gmwOT12Schedule 2 1 1 twoPartyAndCircuit)).card = 0 := by decide
  have hrecv0 : receiverOracleRounds ({0} : Finset (Fin 2))
      (gmwOT12Schedule 2 1 1 twoPartyAndCircuit) = ∅ := by decide
  have hsend0 : (senderOracleRounds ({0} : Finset (Fin 2))
      (gmwOT12Schedule 2 1 1 twoPartyAndCircuit)).card = 9 := by decide
  refine ⟨hrecv1, hsend0, fun D₁ => ?_, fun D₀ => ⟨?_, ?_⟩,
    advantage_gmwDDHOTProb_empty F (setup nSec) nSec 2 1 1 twoPartyAndCircuit (x nSec)⟩
  · simpa only [hrecv1, hsend1, Nat.cast_zero, zero_mul, add_zero, Nat.cast_ofNat] using
      advantage_gmwDDHOTProb_le F setup nSec 2 1 1 twoPartyAndCircuit {1} x D₁
  · simpa only [hsend0, Nat.cast_ofNat] using
      advantage_gmwDDHOTProb_of_receiverRounds_empty F (setup nSec) nSec 2 1 1 twoPartyAndCircuit
        {0} hrecv0 (x nSec) (D₀ nSec)
  · exact negligible_advantage_gmwDDHOTProb_of_receiverRounds_empty F setup 2 1 1
      twoPartyAndCircuit {0} hrecv0 x D₀

/-- Concrete non-triviality (`< 1`) witness at admitted security parameters `nSec = 5` (`I = {0}`,
pointwise `PMF.pure d`, statistical bound `9 * (2 / 2 ^ 5) = 18 / 32 < 1`) and `nSec = 7`
(`I = {1}`, statistical slack `9 * (14 / 2 ^ 7) = 126 / 128 < 1`). -/
example (F : PrimeOrderGroupFamily) (d : F.Desc) (x : F.Desc → (i : Fin 2) → BitString 1) :
    (∀ D, setupSemiHonestAdvantage (PMF.pure d)
        (fun d' => gmwDDHOTProbProtocol F 5 d' 2 1 1 twoPartyAndCircuit) (fun _ => noOracleWorld)
        (fun _ => .ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit)) {0}
        (fun d' => gmwDDHOTProbSim F 5 d' 2 1 1 twoPartyAndCircuit {0}) x D ≤
      (9 : ℝ≥0) * (2 / 2 ^ 5)) ∧
    (9 : ℝ≥0) * (2 / 2 ^ 5) < 1 ∧
    (9 : ℝ≥0) * (14 / 2 ^ 7) < 1 := by
  have hrecv0 : receiverOracleRounds ({0} : Finset (Fin 2))
      (gmwOT12Schedule 2 1 1 twoPartyAndCircuit) = ∅ := by decide
  have hsend0 : (senderOracleRounds ({0} : Finset (Fin 2))
      (gmwOT12Schedule 2 1 1 twoPartyAndCircuit)).card = 9 := by decide
  refine ⟨fun D => ?_, by norm_num, by norm_num⟩
  simpa only [hsend0, Nat.cast_ofNat] using
    advantage_gmwDDHOTProb_of_receiverRounds_empty F (PMF.pure d) 5 2 1 1 twoPartyAndCircuit {0}
      hrecv0 x D

/-- Concrete witness for randomized fair-coin DDH-GMW on `twoPartyMaskCircuit` at proper coalition
`I = {1}` (`27` receiver rounds, `0` sender rounds). -/
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (nSec : ℕ)
    (x : (nSec : ℕ) → F.Desc → (i : Fin 2) → BitString 1) :
    let sc₀ := gmwOT12Schedule 2 (1 + 1) 1 (twoPartyMaskCircuit.comp (xorPreludeCircuit 2 1 1))
    (receiverOracleRounds ({1} : Finset (Fin 2)) sc₀).card = 27 ∧
    (senderOracleRounds ({1} : Finset (Fin 2)) sc₀).card = 0 ∧
    ∀ D, setupSemiHonestAdvantage (setup nSec)
        (fun d => gmwDDHOTProbRandomizedProtocol F nSec d 2 1 1 1 twoPartyMaskCircuit)
        (fun _ => noOracleWorld)
        (fun _ => randomizedCircuitFunctionality 2 1 1 1 twoPartyMaskCircuit) {1}
        (fun d => gmwDDHOTProbRandomizedSim F nSec d 2 1 1 1 twoPartyMaskCircuit {1})
        (x nSec) (D nSec) ≤
      (∑ j ∈ receiverOracleRounds {1} sc₀,
        Game.advantage
          (F.ddhRealGame setup (F.roundEnvToDDHDistinguisher
            (ddhOTProbRoundEnvProg F
              (fun d => gmwGroupOTRandomizedProtocol (F.generator d) 2 1 1 1 twoPartyMaskCircuit)
              {1} x D j)) nSec)
          (F.ddhRandomGame setup (F.roundEnvToDDHDistinguisher
            (ddhOTProbRoundEnvProg F
              (fun d => gmwGroupOTRandomizedProtocol (F.generator d) 2 1 1 1 twoPartyMaskCircuit)
              {1} x D j)) nSec)) +
        (27 : ℝ≥0) * (14 / 2 ^ nSec) := by
  intro sc₀
  have hI : ({1} : Finset (Fin 2)) ≠ Finset.univ := by decide
  have hrecv : (receiverOracleRounds ({1} : Finset (Fin 2)) sc₀).card = 27 := by decide
  have hsend : (senderOracleRounds ({1} : Finset (Fin 2)) sc₀).card = 0 := by decide
  refine ⟨hrecv, hsend, fun D => ?_⟩
  simpa only [sc₀, hrecv, hsend, Nat.cast_zero, zero_mul, add_zero, Nat.cast_ofNat] using
    advantage_gmwDDHOTProbRandomized_le F setup nSec 2 1 1 1 twoPartyMaskCircuit hI x D

/-- Helper certifying a uniform strict-PPT distinguisher on `encDDHOTComposedGuessInput` that XORs
honest party `0`'s output bit, corrupted party `1`'s output bit, and any polynomial-time Boolean
predicate on party `1`'s encoded view `PlainViewWords`, exercising joint `(view_I, out)`
visibility across the external `module` boundary. -/
private theorem isPPTOn_xorOutputViewBit {F : PrimeOrderGroupFamily}
    {sc₀ : Schedule 2 (otSpec Bool)} {Coins₀ : Fin 2 → Type}
    (encCoins₀ : (i : Fin 2) → Coins₀ i ↪ List Bool)
    (encMsg : sc₀.OuterMessageEncodings)
    {bitOfView : PlainViewWords → Bool}
    (hbit : ComputableInPolyTime bitOfView encPlainViewWords encBool) :
    IsPPTOn
      (encDDHOTComposedGuessInput (F := F) (fun _ _ => encBitString 1)
        (fun _ => encUnitComposedCoins (sc₀ := sc₀) encCoins₀) (fun _ _ => encBitString 1)
        (fun d => Schedule.OuterMessageEncodings.compose
          (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ()) sc₀ encMsg) {1})
      encBool fun y =>
        pure (xor (xor (y.outputs 0 0) (y.outputs 1 0))
          (bitOfView (ddhOTComposedViewWords F (fun _ => encBitString 1)
            (encUnitComposedCoins (sc₀ := sc₀) encCoins₀)
            (Schedule.OuterMessageEncodings.compose
              (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier y.desc)) (fun _ => ()) sc₀ encMsg)
            1 (y.views ⟨1, by decide⟩)))) := by
  let encG := encDDHOTComposedGuessInput (F := F) (fun _ _ => encBitString 1)
    (fun _ => encUnitComposedCoins (sc₀ := sc₀) encCoins₀) (fun _ _ => encBitString 1)
    (fun d => Schedule.OuterMessageEncodings.compose
      (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ()) sc₀ encMsg) {1}
  have hout := (encDDHOTComposedGuessInput_outputs_polyTime (F := F) (fun _ _ => encBitString 1)
    (fun _ => encUnitComposedCoins (sc₀ := sc₀) encCoins₀) (fun _ _ => encBitString 1)
    (fun d => Schedule.OuterMessageEncodings.compose
      (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ()) sc₀ encMsg)
    {1} .id').of_enc_eq
    (encD := encDPi fun _ : Fin 2 => encBitString 1)
    (g := fun y => y.outputs) fun _ => rfl
  have hbitAt : ∀ i : Fin 2, ComputableInPolyTime (fun y => y.outputs i 0) encG encBool := fun i =>
    (ComputableInPolyTime.of_finite (encIn := encBitString 1) (encOut := encBool)
      (fun v : BitString 1 => v 0)).comp
      ((ComputableInPolyTime.dpi_apply (fun _ : Fin 2 => encBitString 1) i).comp hout)
  have _ := hbitAt 0
  have _ := hbitAt 1
  have hviews := (encDDHOTComposedGuessInput_views_polyTime (F := F) (fun _ _ => encBitString 1)
    (fun _ => encUnitComposedCoins (sc₀ := sc₀) encCoins₀) (fun _ _ => encBitString 1)
    (fun d => Schedule.OuterMessageEncodings.compose
      (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ()) sc₀ encMsg)
    {1} .id').of_enc_eq
    (encD := encPi encPlainViewWords)
    (g := fun y (i : ({1} : Finset (Fin 2))) =>
      ddhOTComposedViewWords F (fun _ => encBitString 1)
        (encUnitComposedCoins (sc₀ := sc₀) encCoins₀)
        (Schedule.OuterMessageEncodings.compose
          (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier y.desc)) (fun _ => ()) sc₀ encMsg)
        i.val (y.views i)) fun _ => rfl
  have _ := (ComputableInPolyTime.pi_apply encPlainViewWords
    (⟨1, by decide⟩ : ({1} : Finset (Fin 2)))).comp hviews
  realize_ppt

/-- External `module` non-vacuity witness for `isPPT_ddhOTProbRoundEnvProg`,
`DDH.negligible_advantage_gmwDDHOTProb`, and `DDH.negligible_advantage_gmwDDHOTProbRandomized` on
`twoPartyAndCircuit` and `twoPartyMaskCircuit` with corrupted receiver `{1}`, reading jointly both
parties' outputs (honest `0` and corrupted `1`) and the corrupted party's encoded view
(`ddhOTComposedViewWords`, `encDDHOTComposedViews`) across parameters `(nSec, d)`. -/
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (hDDH : F.DDH setup) :
    let x : (nSec : ℕ) → F.Desc → (i : Fin 2) → BitString 1 := fun nSec d i _ =>
      Fin.cases (decide (nSec % 2 = 1)) (fun _ => (F.encDesc d).headD false) i
    let D : (nSec : ℕ) → (d : F.Desc) → _ → ProbComp Bool := fun _ d r =>
      let vw := ddhOTComposedViewWords F (fun _ => encBitString 1)
        (encUnitComposedCoins (gmwOT12CoinsEnc 2 1 1 twoPartyAndCircuit))
        (Schedule.OuterMessageEncodings.compose
          (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ()) _
          (gmwOT12MessageEncodings 2 1 1 twoPartyAndCircuit))
        1 (r.1 ⟨1, by decide⟩)
      pure (xor (xor (r.2 0 0) (r.2 1 0)) ((vw.received.headD []).headD false))
    let DR : (nSec : ℕ) → (d : F.Desc) → _ → ProbComp Bool := fun _ d r =>
      let vw := ddhOTComposedViewWords F (fun _ => encBitString 1)
        (encUnitComposedCoins (gmwOT12RandomizedCoinsEnc 2 1 1 1 twoPartyMaskCircuit))
        (Schedule.OuterMessageEncodings.compose
          (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ()) _
          (gmwOT12MessageEncodings 2 (1 + 1) 1
            (twoPartyMaskCircuit.comp (xorPreludeCircuit 2 1 1))))
        1 (r.1 ⟨1, by decide⟩)
      pure (xor (xor (r.2 0 0) (r.2 1 0)) (vw.coins.headD false))
    (Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec)
        (fun d => gmwDDHOTProbProtocol F nSec d 2 1 1 twoPartyAndCircuit)
        (fun _ => noOracleWorld)
        (fun _ => .ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit)) {1}
        (fun d => gmwDDHOTProbSim F nSec d 2 1 1 twoPartyAndCircuit {1}) (x nSec) (D nSec)) ∧
    (Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec)
        (fun d => gmwDDHOTProbRandomizedProtocol F nSec d 2 1 1 1 twoPartyMaskCircuit)
        (fun _ => noOracleWorld)
        (fun _ => randomizedCircuitFunctionality 2 1 1 1 twoPartyMaskCircuit) {1}
        (fun d => gmwDDHOTProbRandomizedSim F nSec d 2 1 1 1 twoPartyMaskCircuit {1})
        (x nSec) (DR nSec)) := by
  let x : (nSec : ℕ) → F.Desc → (i : Fin 2) → BitString 1 := fun nSec d i _ =>
    Fin.cases (decide (nSec % 2 = 1)) (fun _ => (F.encDesc d).headD false) i
  have hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi fun _ : Fin 2 => encBitString 1) := by
    refine ComputableInPolyTime.dpi fun i =>
      (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBitString 1)
        (fun b (_ : Fin 1) => b)).comp ?_
    fin_cases i
    · change ComputableInPolyTime (fun p : ℕ × F.Desc => decide (p.1 % 2 = 1))
        (encProd encUnary F.encDesc) encBool
      realize_ppt
    · change ComputableInPolyTime (fun p : ℕ × F.Desc => (F.encDesc p.2).headD false)
        (encProd encUnary F.encDesc) encBool
      realize_ppt
  have hD := isPPTOn_xorOutputViewBit (F := F) (gmwOT12CoinsEnc 2 1 1 twoPartyAndCircuit)
    (gmwOT12MessageEncodings 2 1 1 twoPartyAndCircuit)
    (bitOfView := fun w => (w.received.headD []).headD false) (by realize_ppt)
  have hDR := isPPTOn_xorOutputViewBit (F := F)
    (gmwOT12RandomizedCoinsEnc 2 1 1 1 twoPartyMaskCircuit)
    (gmwOT12MessageEncodings 2 (1 + 1) 1 (twoPartyMaskCircuit.comp (xorPreludeCircuit 2 1 1)))
    (bitOfView := fun w => w.coins.headD false) (by realize_ppt)
  exact ⟨DDH.negligible_advantage_gmwDDHOTProb hDDH 2 1 1 twoPartyAndCircuit {1} hx hD,
    DDH.negligible_advantage_gmwDDHOTProbRandomized hDDH 2 1 1 1 twoPartyMaskCircuit
      (by decide) hx hDR⟩
