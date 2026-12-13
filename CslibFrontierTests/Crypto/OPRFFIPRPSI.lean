/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Protocols.OPRF.FIPR
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.NoZeroSMulDivisors.Basic

set_option linter.privateModule false

/-!
# Concrete Executable and Non-Vacuity Witnesses for FIPR (2005) OPRF-PSI

Tests:
* Executable `decide` checks for ideal PSI outputs (`psiAnswer`), OPRF-PSI receiver computation
  (`oprfPSIReceiverOut`, `oprfPSIOutputs`), and cross-collision detection (`HasPSICrossCollision`).
* External `module` transparency checks (without `import all`) confirming clients can unfold all
  exposed statement definitions in `OPRF/FIPR/PSI.lean`.
* Fixed-group non-vacuity witnesses on `G = ZMod 5`, `q = 5`, `g = 1`, `L = 2`, `B = 3`, `mY = 2`
  and non-cyclic `G = ZMod 5 × ZMod 5`, `g = (1, 0)` (no generator-surjectivity assumption),
  covering `nrUnitEval_collision_prob_eq` (`2 / 5`), `rfPSI_crossCollision_prob_le` (`2 / 5 < 1`),
  `nrUnitPSI_error_prob_le_stat` (`4 / 5 < 1`), `oprfPSI_senderView_eq_sim`,
  `semiHonestAdvantage_rfPSI_le`, `semiHonestAdvantage_oprfPSIDDHOT_ne_receiver_le_stat`, and
  `semiHonestAdvantage_oprfPSIDDHOT_receiver_le`.
* `PrimeOrderGroupFamily` non-vacuity witness on `schnorrGroups` at `(23, 11, 2)`, `L = 2, B = 4`,
  `mY = 2, maxX = 2` exercising `nrUnitPSI_error_prob_family_le`,
  `advantage_oprfPSIDDHOTProb_ne_receiver_le_stat` (`8 / 11 < 1` and `(2 * (2 * 4)) * (2 / 2 ^ 6)
  < 1`), and `advantage_oprfPSIDDHOTProb_receiver_le`.
-/

namespace CslibFrontierTests.Crypto.OPRFFIPRPSI

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Composition
open Cslib.Crypto.Protocols.OPRF.FIPR Cslib.Probability
open scoped ENNReal NNReal

/-! ### Executable `decide` checks -/

private def sampleUnit5 (a : ℕ) (h : Nat.Coprime a 5) : (ZMod 5)ˣ :=
  ZMod.unitOfCoprime a h

private def b00 : BitString 2 := fun _ => false
private def b10 : BitString 2 := fun i => i.val == 0
private def b11 : BitString 2 := fun _ => true

private lemma b00_ne_b11 : b00 ≠ b11 := fun h => by
  have := congrFun h 0
  simp [b00, b11] at this

example :
    let k : NRUnitKey 5 2 :=
      { base := (2 : ZMod 5)
        factors := Fin.cases (sampleUnit5 3 (by decide)) (fun _ => sampleUnit5 4 (by decide)) }
    let kZero : NRUnitKey 5 2 := { base := 0, factors := k.factors }
    let Xset : Finset (BitString 2) := {b00, b11}
    let y : Fin 3 → BitString 2 := ![b10, b11, b11]
    let x : (i : Fin 2) → PSIIn (BitString 2) 3 i := fun i => match i with
      | ⟨0, _⟩ => Xset
      | ⟨1, _⟩ => y
    psiAnswer x 1 = ({b11}, 2) ∧
    ¬ HasPSICrossCollision (nrUnitEval (1 : ZMod 5) k) Xset y ∧
    oprfPSIOutputs (nrUnitEval (1 : ZMod 5) k) x 1 = ({b11}, 2) ∧
    HasPSICrossCollision (nrUnitEval (1 : ZMod 5) kZero) Xset y ∧
    oprfPSIOutputs (nrUnitEval (1 : ZMod 5) kZero) x 1 = ({b10, b11}, 2) := by
  decide

/-! ### External `module` unfolding checks (without `import all`) -/

example {K X Y : Type} (F : K → X → Y) (x : (i : Fin 2) → (batchOPRFSpec 2 K X Y).Query () i) :
    oprfWorld F () = oprfFunctionality F ∧
    batchOPRFAnswer (t := 2) F x 0 = () ∧
    batchOPRFAnswer (t := 2) F x 1 = (fun j => F (x 0) (x 1 j)) ∧
    batchOPRFFunctionality (t := 2) F x = pure (batchOPRFAnswer (t := 2) F x) ∧
    batchOPRFWorld (t := 2) F () = batchOPRFFunctionality (t := 2) F ∧
    seqOPRFReceived (K := K) (X := X) (Y := Y) 0 0 Fin.elim0 = () ∧
    oprfVecRoundAnswers (t := 2) (K := K) (X := X) (Y := Y) 0 () = (fun _ => ()) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example (k : NRUnitKey 5 2) (x : (i : Fin 2) → PSIIn (BitString 2) 2 i)
    (F : PrimeOrderGroupFamily) (d : F.Desc) (test : (BitString 2 → F.Carrier d) → PMF Bool) :
    psiFunctionality x = pure (psiAnswer x) ∧
    oprfPSICoinsOf k 0 = k ∧ oprfPSICoinsOf k 1 = () ∧
    (oprfPSIReceived (mY := 2) (K := NRUnitKey 5 2) (X := BitString 2) (G := ZMod 5)
      (fun _ => 0) (∅, 0) 1).2.1 rfl = (∅, 0) ∧
    (oprfPSIReceiverJoint (K := NRUnitKey 5 2) (nrUnitEval (1 : ZMod 5) k) x).2 =
      oprfPSIOutputs (nrUnitEval (1 : ZMod 5) k) x ∧
    psiCrossCollisionTest (x 0) (x 1) (nrUnitEval (1 : ZMod 5) k) =
      PMF.pure (decide (HasPSICrossCollision (nrUnitEval (1 : ZMod 5) k) (x 0) (x 1))) ∧
    nrFnIdealGame F d 2 test =
      (PMF.uniformOfFintype (BitString 2 → ZMod (F.order d))).bind
        (fun R => test fun a => R a • F.generator d) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Fixed-group non-vacuity witnesses on `ZMod 5` and non-cyclic `ZMod 5 × ZMod 5` -/

private local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

example (x : (i : Fin 2) → PSIIn (BitString 2) 2 i) :
    (((PMF.uniformOfFintype (NRUnitKey 5 2)).bind fun k =>
        PMF.pure (decide (nrUnitEval (1 : ZMod 5) k b00 = nrUnitEval (1 : ZMod 5) k b11))) true =
      2 / (5 : ℝ≥0∞)) ∧
    ((2 : ℝ≥0) / (5 : ℝ≥0) < 1) ∧
    ((4 : ℝ≥0) / (5 : ℝ≥0) < 1) ∧
    (Game.succProbability ((PMF.uniformOfFintype (BitString 2 → ZMod 5)).bind fun R =>
        psiCrossCollisionTest (x 0) (x 1) (fun a => R a • (1 : ZMod 5))) ≤
      ((2 * (x 0).card : ℕ) : ℝ≥0) / (5 : ℝ≥0)) ∧
    (Game.succProbability (((oprfPSIProtocol (1 : ZMod 5) 5 2 2).evalWith
          (batchOPRFWorld (nrUnitEval (1 : ZMod 5))) x).map fun r =>
          decide (r.2 1 ≠ psiAnswer x 1)) ≤
      ((2 * (2 * (x 0).card) : ℕ) : ℝ≥0) / (5 : ℝ≥0)) ∧
    (((oprfPSIProtocolOf 2 (ProbComp.uniform (NRUnitKey 5 2)) (nrUnitEval (1 : ZMod 5))).evalWith
        (batchOPRFWorld (nrUnitEval (1 : ZMod 5))) x).map
        (fun r => ({0} : Finset (Fin 2)).restrict r.1) =
      ProbComp.eval (oprfPSISimOf (1 : ZMod 5) 5 2 (ProbComp.uniform (NRUnitKey 5 2))
        (nrUnitEval (1 : ZMod 5)) {0}
        (({0} : Finset (Fin 2)).restrict x) (({0} : Finset (Fin 2)).restrict (psiAnswer x)))) ∧
    (∀ (I : Finset (Fin 2)) D,
      semiHonestAdvantage (rfPSIProtocol (1 : ZMod 5) 5 2 2)
          (batchOPRFWorld (fun R a => R a • (1 : ZMod 5))) psiFunctionality I
          (rfPSISim (1 : ZMod 5) 5 2 2 I) x D ≤
        ((2 * (x 0).card : ℕ) : ℝ≥0) / (5 : ℝ≥0)) := by
  have hg : (1 : ZMod 5) ≠ 0 := one_ne_zero
  have hinj := smul_left_injective (ZMod 5) hg
  exact ⟨nrUnitEval_collision_prob_eq (q := 5) hg b00_ne_b11,
    by norm_num, by norm_num,
    rfPSI_crossCollision_prob_le hinj (x 0) (x 1),
    nrUnitPSI_error_prob_le_stat (q := 5) hg x,
    oprfPSI_senderView_eq_sim (1 : ZMod 5) 5 2 _ _ x,
    fun I D => semiHonestAdvantage_rfPSI_le (1 : ZMod 5) 5 hinj I x D⟩

example (x : (i : Fin 2) → PSIIn (BitString 2) 2 i) (D : _ → ProbComp Bool) :
    semiHonestAdvantage (oprfPSIDDHOTProtocol (1 : ZMod 5) 5 2 3 2) noOracleWorld
        psiFunctionality {1} (oprfPSIDDHOTSim (1 : ZMod 5) 5 2 3 2 {1}) x D ≤
      Game.advantage
        ((PMF.uniformOfFintype (NRUnitKey 5 2)).bind fun k => ProbComp.eval
          (composeDistinguisher (oprfPSIProtocol (1 : ZMod 5) 5 2 2)
            (fun _ => seqBatchOPRFSim 2 (NRUnitKey 5 2) (BitString 2) (ZMod 5)) {1} x
            (composeDistinguisher (oprfPSISeqOPRFProtocol (1 : ZMod 5) 5 2 2)
              (fun _ => fiprOPRFGroupOTSim (1 : ZMod 5) 5 2 3) {1} x
              (composeDistinguisher (oprfPSIGroupOTProtocol (1 : ZMod 5) 5 2 3 2)
                (fun _ => ddhOTSimAll (1 : ZMod 5) 5) {1} x D))
            (oprfPSIReceiverJoint (K := NRUnitKey 5 2) (nrUnitEval (1 : ZMod 5) k) x)))
        ((PMF.uniformOfFintype (BitString 2 → ZMod 5)).bind fun R => ProbComp.eval
          (composeDistinguisher (oprfPSIProtocol (1 : ZMod 5) 5 2 2)
            (fun _ => seqBatchOPRFSim 2 (NRUnitKey 5 2) (BitString 2) (ZMod 5)) {1} x
            (composeDistinguisher (oprfPSISeqOPRFProtocol (1 : ZMod 5) 5 2 2)
              (fun _ => fiprOPRFGroupOTSim (1 : ZMod 5) 5 2 3) {1} x
              (composeDistinguisher (oprfPSIGroupOTProtocol (1 : ZMod 5) 5 2 3 2)
                (fun _ => ddhOTSimAll (1 : ZMod 5) 5) {1} x D))
            (oprfPSIReceiverJoint (K := NRUnitKey 5 2) (fun a => R a • (1 : ZMod 5)) x))) +
      ((2 * (x 0).card : ℕ) : ℝ≥0) / (5 : ℝ≥0) +
      ∑ j ∈ Finset.range (2 * (2 * 3)), ddhAdvantage 5 (1 : ZMod 5)
        (roundEnvToFixedDDHDistinguisher (1 : ZMod 5) 5
          (fixedDDHOTRoundEnvProg (1 : ZMod 5) 5
            (oprfPSIGroupOTProtocol (1 : ZMod 5) 5 2 3 2) {1} x D j)) :=
  semiHonestAdvantage_oprfPSIDDHOT_receiver_le (1 : ZMod 5) 5 2 3 2
    (by decide) (smul_left_injective (ZMod 5) (one_ne_zero : (1 : ZMod 5) ≠ 0))
    (fun y => ⟨y, by simp⟩) x D

/-- Non-cyclic group witness (`G = ZMod 5 × ZMod 5`, `g = (1, 0)`): `g` does not generate `G`,
yet `semiHonestAdvantage_oprfPSIDDHOT_ne_receiver_le_stat` still holds without `hgen`. -/
example (x : (i : Fin 2) → PSIIn (BitString 2) 2 i) :
    (¬ ∀ y : ZMod 5 × ZMod 5, ∃ k : ZMod 5, k • ((1 : ZMod 5), (0 : ZMod 5)) = y) ∧
    (∀ D,
      semiHonestAdvantage (oprfPSIDDHOTProtocol ((1 : ZMod 5), (0 : ZMod 5)) 5 2 3 2)
          noOracleWorld psiFunctionality {0}
          (oprfPSIDDHOTSim ((1 : ZMod 5), (0 : ZMod 5)) 5 2 3 2 {0}) x D ≤
        ((2 * (2 * (x 0).card) : ℕ) : ℝ≥0) / (5 : ℝ≥0)) :=
  ⟨by decide,
    fun D => semiHonestAdvantage_oprfPSIDDHOT_ne_receiver_le_stat (q := 5) (B := 3)
      (g := ((1 : ZMod 5), (0 : ZMod 5))) (by simp) (by decide) (by decide) x D⟩

/-! ### Unconditional `PrimeOrderGroupFamily` witness on `schnorrGroups` at `(23, 11, 2)` -/

private def schnorrD0 : schnorrGroups.Desc :=
  ⟨23, 11, 2, by decide, by decide, by decide, by decide, by decide⟩

example (nSec : ℕ) :
    ∃ (F : PrimeOrderGroupFamily) (d₀ : F.Desc), F = schnorrGroups ∧ F.order d₀ = 11 ∧
      (((2 * (2 * 2) : ℕ) : ℝ≥0) / (11 : ℝ≥0) < 1) ∧
      (((2 * (2 * 4) : ℕ) : ℝ≥0) * (2 / 2 ^ 6) < 1) ∧
      (∀ (x : (i : Fin 2) → PSIIn (BitString 2) 2 i),
        Game.succProbability (((oprfPSIProtocol (F.generator d₀) (F.order d₀) 2 2).evalWith
              (batchOPRFWorld (nrUnitEval (F.generator d₀))) x).map fun r =>
              decide (r.2 1 ≠ psiAnswer x 1)) ≤
          Game.advantage (nrUnitFnRealGame F d₀ 2 (psiCrossCollisionTest (x 0) (x 1)))
            (nrFnIdealGame F d₀ 2 (psiCrossCollisionTest (x 0) (x 1))) +
          ((2 * (x 0).card : ℕ) : ℝ≥0) / (11 : ℝ≥0)) ∧
      (∀ (x : (d : F.Desc) → (i : Fin 2) → PSIIn (BitString 2) 2 i),
        (x d₀ 0).card ≤ 2 →
        ∀ D, setupSemiHonestAdvantage (PMF.pure d₀)
            (fun d => oprfPSIDDHOTProbProtocol F nSec d 2 4 2) (fun _ => noOracleWorld)
            (fun _ => psiFunctionality) {0}
            (fun d => oprfPSIDDHOTProbSim F nSec d 2 4 2 {0}) x D ≤
          ((2 * (2 * 2) : ℕ) : ℝ≥0) * (∑' d, (PMF.pure d₀) d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
          ((2 * (2 * 4) : ℕ) : ℝ≥0) * (2 / 2 ^ nSec)) := by
  have hB : ∀ d ∈ (PMF.pure schnorrD0).support, schnorrGroups.order d ≤ 2 ^ 4 := fun d hd => by
    rw [PMF.support_pure, Set.mem_singleton_iff] at hd
    exact hd ▸ (by decide : schnorrGroups.order schnorrD0 ≤ 2 ^ 4)
  refine ⟨schnorrGroups, schnorrD0, rfl, rfl, by norm_num, by norm_num,
    fun x => nrUnitPSI_error_prob_family_le schnorrGroups schnorrD0 2 2 x,
    fun x hx D => ?_⟩
  have h := advantage_oprfPSIDDHOTProb_ne_receiver_le_stat schnorrGroups (PMF.pure schnorrD0) nSec
    2 4 2 2 hB (by decide) x (fun d hd => by
      rw [PMF.support_pure, Set.mem_singleton_iff] at hd
      exact hd ▸ hx) D
  simpa using h

example (nSec : ℕ)
    (x : (n : ℕ) → (d : schnorrGroups.Desc) → (i : Fin 2) → PSIIn (BitString 2) 2 i)
    (D : (n : ℕ) → (d : schnorrGroups.Desc) → _ → ProbComp Bool)
    (hx : (x nSec schnorrD0 0).card ≤ 2) :
    setupSemiHonestAdvantage (PMF.pure schnorrD0)
        (fun d => oprfPSIDDHOTProbProtocol schnorrGroups nSec d 2 4 2) (fun _ => noOracleWorld)
        (fun _ => psiFunctionality) {1}
        (fun d => oprfPSIDDHOTProbSim schnorrGroups nSec d 2 4 2 {1}) (x nSec) (D nSec) ≤
      Game.advantage
        ((PMF.pure schnorrD0).bind fun d => nrUnitFnRealGame schnorrGroups d 2 fun f =>
          ProbComp.eval
            (composeDistinguisher
              (oprfPSIProtocol (schnorrGroups.generator d) (schnorrGroups.order d) 2 2)
              (fun _ => seqBatchOPRFSim 2 (NRUnitKey (schnorrGroups.order d) 2) (BitString 2)
                (schnorrGroups.Carrier d)) {1} (x nSec d)
              (composeDistinguisher
                (oprfPSISeqOPRFProtocol (schnorrGroups.generator d) (schnorrGroups.order d) 2 2)
                (fun _ => fiprOPRFGroupOTSim (schnorrGroups.generator d)
                  (schnorrGroups.order d) 2 4)
                {1} (x nSec d)
                (composeDistinguisher
                  (oprfPSIGroupOTProtocol (schnorrGroups.generator d)
                    (schnorrGroups.order d) 2 4 2)
                  (fun _ => schnorrGroups.ddhOTProbSimAll nSec d) {1} (x nSec d) (D nSec d)))
              (oprfPSIReceiverJoint (K := NRUnitKey (schnorrGroups.order d) 2) f (x nSec d))))
        ((PMF.pure schnorrD0).bind fun d => nrFnIdealGame schnorrGroups d 2 fun f =>
          ProbComp.eval
            (composeDistinguisher
              (oprfPSIProtocol (schnorrGroups.generator d) (schnorrGroups.order d) 2 2)
              (fun _ => seqBatchOPRFSim 2 (NRUnitKey (schnorrGroups.order d) 2) (BitString 2)
                (schnorrGroups.Carrier d)) {1} (x nSec d)
              (composeDistinguisher
                (oprfPSISeqOPRFProtocol (schnorrGroups.generator d) (schnorrGroups.order d) 2 2)
                (fun _ => fiprOPRFGroupOTSim (schnorrGroups.generator d)
                  (schnorrGroups.order d) 2 4)
                {1} (x nSec d)
                (composeDistinguisher
                  (oprfPSIGroupOTProtocol (schnorrGroups.generator d)
                    (schnorrGroups.order d) 2 4 2)
                  (fun _ => schnorrGroups.ddhOTProbSimAll nSec d) {1} (x nSec d) (D nSec d)))
              (oprfPSIReceiverJoint (K := NRUnitKey (schnorrGroups.order d) 2) f (x nSec d)))) +
      ((2 * 2 : ℕ) : ℝ≥0) *
        (∑' d, (PMF.pure schnorrD0) d * (schnorrGroups.order d : ℝ≥0∞)⁻¹).toNNReal +
      ((∑ j ∈ Finset.range (2 * (2 * 4)),
        Game.advantage
          (schnorrGroups.ddhRealGame (fun _ => PMF.pure schnorrD0)
            (schnorrGroups.roundEnvToDDHDistinguisher
              (ddhOTProbRoundEnvProg schnorrGroups
                (fun d => oprfPSIGroupOTProtocol (schnorrGroups.generator d)
                  (schnorrGroups.order d) 2 4 2) {1} x D j)) nSec)
          (schnorrGroups.ddhRandomGame (fun _ => PMF.pure schnorrD0)
            (schnorrGroups.roundEnvToDDHDistinguisher
              (ddhOTProbRoundEnvProg schnorrGroups
                (fun d => oprfPSIGroupOTProtocol (schnorrGroups.generator d)
                  (schnorrGroups.order d) 2 4 2) {1} x D j)) nSec)) +
        ((2 * (2 * 4) : ℕ) : ℝ≥0) * (14 / 2 ^ nSec)) :=
  advantage_oprfPSIDDHOTProb_receiver_le schnorrGroups (fun _ => PMF.pure schnorrD0) nSec 2 4 2 2 x
    (fun d hd => by
      rw [PMF.support_pure, Set.mem_singleton_iff] at hd
      exact hd ▸ (by decide : schnorrGroups.order schnorrD0 ≤ 2 ^ 4))
    (fun d hd => by
      rw [PMF.support_pure, Set.mem_singleton_iff] at hd
      exact hd ▸ hx) D

end CslibFrontierTests.Crypto.OPRFFIPRPSI
