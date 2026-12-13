/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Protocols.OPRF.FIPR

set_option linter.privateModule false

/-!
# Concrete Executable and Non-Vacuity Witnesses for FIPR (2005) OPRF

Tests:
* Executable `decide` checks for computable unit bit-decomposition round-tripping
  (`bitsToZModUnits`/`zmodUnitsToBits` via `BitString.equivFin`) in `(ZMod 5)ˣ` and `(ZMod 11)ˣ`,
  and unit-exponent Naor–Reingold evaluation (`nrUnitEval`) on `ZMod 5` and `ZMod 11`.
* External `module` transparency checks (without `import all`) confirming clients can unfold
  `oprfAnswer`, `oprfFunctionality`, `fiprCoinsOf`, `fiprMaskedUnits`, `fiprSenderMsg`,
  `fiprReceived`, `encodedBitOTRoundAns`, `nrUnitFnRealGame`, `nrFnRealGame`, and
  `nrUnitWordRealGame`.
* Fixed-group non-vacuity witness on `G = ZMod 5`, `q = 5`, `g = 1`, `L = 2`, `B = 3` covering
  `perfectSemiHonestPrivate_fiprOPRFBatch`, `perfectSemiHonestPrivate_fiprOPRFGroupOT`,
  `semiHonestAdvantage_fiprOPRFDDHOT_eq_zero_of_ne_receiver`, and
  `semiHonestAdvantage_fiprOPRFDDHOT_eq_mul_ddhAdvantage`, plus a non-cyclic witness on
  `G = ZMod 5 × ZMod 5`, `g = (1, 0)` where `g` does not generate `G` yet
  `semiHonestAdvantage_fiprOPRFDDHOT_eq_zero_of_ne_receiver` still holds.
* `PrimeOrderGroupFamily` non-vacuity witness on `schnorrGroups` at `(23, 11, 2)`, `L = 2, B = 4`
  exercising `advantage_nrUnitFn_nrFn_le` (`2 / 11 < 1`), `advantage_fiprOPRFDDHOTProb_sender_le`
  (`(2 * 4) * (2 / 2 ^ 5) < 1`), `advantage_fiprOPRFDDHOTProb_eq_zero_of_ne`, and
  `negligible_advantage_fiprOPRFDDHOTProb_of_ne_receiver`.
-/

namespace CslibFrontierTests.Crypto.OPRFFIPR

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Composition
open Cslib.Crypto.Protocols.OPRF.FIPR Cslib.Probability
open scoped NNReal

/-! ### Executable `decide` checks -/

private def sampleUnit5 (a : ℕ) (h : Nat.Coprime a 5) : (ZMod 5)ˣ :=
  ZMod.unitOfCoprime a h

private def sampleUnit11 (a : ℕ) (h : Nat.Coprime a 11) : (ZMod 11)ˣ :=
  ZMod.unitOfCoprime a h

example : ∀ u : (ZMod 5)ˣ, bitsToZModUnits 5 3 (zmodUnitsToBits 5 3 u) = u := by
  decide

example : ∀ u : (ZMod 11)ˣ, bitsToZModUnits 11 4 (zmodUnitsToBits 11 4 u) = u := by
  decide

example :
    let k : NRUnitKey 5 2 :=
      { base := (2 : ZMod 5)
        factors := Fin.cases (sampleUnit5 3 (by decide)) (fun _ => sampleUnit5 4 (by decide)) }
    nrUnitEval (1 : ZMod 5) k (fun _ => false) = (2 : ZMod 5) ∧
    nrUnitEval (1 : ZMod 5) k (fun i => i.val == 0) = (1 : ZMod 5) ∧
    nrUnitEval (1 : ZMod 5) k (fun _ => true) = (4 : ZMod 5) := by
  decide

example :
    let k : NRUnitKey 11 2 :=
      { base := (3 : ZMod 11)
        factors := Fin.cases (sampleUnit11 2 (by decide)) (fun _ => sampleUnit11 5 (by decide)) }
    nrUnitEval (1 : ZMod 11) k (fun _ => true) = (8 : ZMod 11) := by
  decide

/-! ### External `module` unfolding checks (without `import all`) -/

example {K X Y : Type} (F : K → X → Y) (x : (i : Fin 2) → (oprfSpec K X Y).Query () i) :
    oprfAnswer F x 0 = () ∧ oprfAnswer F x 1 = F (x 0) (x 1) ∧
    oprfFunctionality F x = pure (oprfAnswer F x) :=
  ⟨rfl, rfl, rfl⟩

example (r : Fin 2 → (ZMod 5)ˣ) (k : NRUnitKey 5 2) (x : BitString 2) :
    fiprCoinsOf r 0 = r ∧ fiprCoinsOf r 1 = () ∧
    fiprMaskedUnits k r x 0 = (if x 0 then r 0 * k.factors 0 else r 0) ∧
    fiprSenderMsg (1 : ZMod 5) k r =
      (k.base * (((∏ j : Fin 2, r j)⁻¹ : (ZMod 5)ˣ) : ZMod 5)) • (1 : ZMod 5) ∧
    (fiprReceived (G := ZMod 5) r (1 : ZMod 5) 1).2.1 rfl = (1 : ZMod 5) ∧
    encodedBitOTRoundAns (1 : ZMod 5) (zmodUnitsToBits 5 3) 1 (r 0) 0 =
      bitToGroup (1 : ZMod 5) (zmodUnitsToBits 5 3 (r 0) 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example (F : PrimeOrderGroupFamily) (d : F.Desc) (L : ℕ)
    (test : (BitString L → F.Carrier d) → PMF Bool) (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ)
    (adv : OracleDistinguisher) (n : ℕ) :
    nrUnitFnRealGame F d L test =
      (PMF.uniformOfFintype (NRUnitKey (F.order d) L)).bind
        (fun k => test (nrUnitEval (F.generator d) k)) ∧
    nrFnRealGame F d L test =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun α₀ =>
        (PMF.uniformOfFintype (Fin L → ZMod (F.order d))).bind fun α =>
          test (F.naorReingoldEval d α₀ α)) ∧
    nrUnitWordRealGame F setup inLen adv n =
      (do
        let d' ← setup n
        let k ← PMF.uniformOfFintype (NRUnitKey (F.order d') (inLen n))
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun request =>
            PMF.pure (F.naorReingoldFunctionOracle d' (nrUnitEval (F.generator d') k) request.2))
          (adv n (F.encDesc d'))) :=
  ⟨rfl, rfl, rfl⟩

/-! ### Unconditional fixed-group non-vacuity witnesses on `ZMod 5` and `ZMod 5 × ZMod 5` -/

example :
    PerfectSemiHonestPrivate (fiprOPRFBatchProtocol (1 : ZMod 5) 5 2) (batchOTWorld 2 (ZMod 5)ˣ)
      (oprfFunctionality (nrUnitEval (1 : ZMod 5))) (fiprOPRFBatchSim (1 : ZMod 5) 5 2) ∧
    PerfectSemiHonestPrivate (fiprOPRFGroupOTProtocol (1 : ZMod 5) 5 2 3) (otWorld (ZMod 5))
      (oprfFunctionality (nrUnitEval (1 : ZMod 5))) (fiprOPRFGroupOTSim (1 : ZMod 5) 5 2 3) ∧
    (∀ (x : (i : Fin 2) → (oprfSpec (NRUnitKey 5 2) (BitString 2) (ZMod 5)).Query () i) D,
      semiHonestAdvantage (fiprOPRFDDHOTProtocol (1 : ZMod 5) 5 2 3) noOracleWorld
        (oprfFunctionality (nrUnitEval (1 : ZMod 5))) {0}
        (fiprOPRFDDHOTSim (1 : ZMod 5) 5 2 3 {0}) x D = 0) ∧
    (∀ (I : Finset (Fin 2))
      (x : (i : Fin 2) → (oprfSpec (NRUnitKey 5 2) (BitString 2) (ZMod 5)).Query () i) D,
      semiHonestAdvantage (fiprOPRFDDHOTProtocol (1 : ZMod 5) 5 2 3) noOracleWorld
        (oprfFunctionality (nrUnitEval (1 : ZMod 5))) I
        (fiprOPRFDDHOTSim (1 : ZMod 5) 5 2 3 I) x D =
      ((2 * 3 : ℕ) : ℝ≥0) * ddhAdvantage 5 (1 : ZMod 5)
        (fixedDDHOTHybridDistinguisher (1 : ZMod 5) 5
          (fiprOPRFGroupOTProtocol (1 : ZMod 5) 5 2 3) I x D)) :=
  ⟨perfectSemiHonestPrivate_fiprOPRFBatch (1 : ZMod 5) 5 2,
    perfectSemiHonestPrivate_fiprOPRFGroupOT (by decide) (by decide),
    fun x D => semiHonestAdvantage_fiprOPRFDDHOT_eq_zero_of_ne_receiver (1 : ZMod 5) 5 2 3
      (by decide) (by decide) (by decide) x D,
    fun I x D => semiHonestAdvantage_fiprOPRFDDHOT_eq_mul_ddhAdvantage (1 : ZMod 5) 5 2 3
      (by decide) (by decide) (fun y => ⟨y, by simp⟩) I x D⟩

/-- Non-cyclic group witness (`G = ZMod 5 × ZMod 5`, `g = (1, 0)`): `g` does not generate `G`,
yet `semiHonestAdvantage_fiprOPRFDDHOT_eq_zero_of_ne_receiver` still holds without `hgen`. -/
example :
    (¬ ∀ y : ZMod 5 × ZMod 5, ∃ k : ZMod 5, k • ((1 : ZMod 5), (0 : ZMod 5)) = y) ∧
    (∀ (x : (i : Fin 2) → (oprfSpec (NRUnitKey 5 2) (BitString 2) (ZMod 5 × ZMod 5)).Query () i) D,
      semiHonestAdvantage (fiprOPRFDDHOTProtocol ((1 : ZMod 5), (0 : ZMod 5)) 5 2 3) noOracleWorld
        (oprfFunctionality (nrUnitEval ((1 : ZMod 5), (0 : ZMod 5)))) {0}
        (fiprOPRFDDHOTSim ((1 : ZMod 5), (0 : ZMod 5)) 5 2 3 {0}) x D = 0) :=
  ⟨by decide,
    fun x D => semiHonestAdvantage_fiprOPRFDDHOT_eq_zero_of_ne_receiver
      ((1 : ZMod 5), (0 : ZMod 5)) 5 2 3 (by decide) (by decide) (by decide) x D⟩

/-! ### Unconditional `PrimeOrderGroupFamily` witness on `schnorrGroups` at `(23, 11, 2)` -/

example (nSec : ℕ) :
    ∃ (F : PrimeOrderGroupFamily) (d₀ : F.Desc), F = schnorrGroups ∧ F.order d₀ = 11 ∧
      ((2 : ℝ≥0) / (11 : ℝ≥0) < 1) ∧
      (((2 * 4 : ℕ) : ℝ≥0) * (2 / 2 ^ 5) < 1) ∧
      (∀ test : (BitString 2 → F.Carrier d₀) → PMF Bool,
        Game.advantage (nrUnitFnRealGame F d₀ 2 test) (nrFnRealGame F d₀ 2 test) ≤
          (2 : ℝ≥0) / (11 : ℝ≥0)) ∧
      (∀ (x : (d : F.Desc) → (i : Fin 2) →
          (oprfSpec (NRUnitKey (F.order d) 2) (BitString 2) (F.Carrier d)).Query () i) D,
        setupSemiHonestAdvantage (PMF.pure d₀) (fun d => fiprOPRFDDHOTProbProtocol F nSec d 2 4)
            (fun _ => noOracleWorld) (fun d => oprfFunctionality (nrUnitEval (F.generator d))) {0}
            (fun d => fiprOPRFDDHOTProbSim F nSec d 2 4 {0}) x D ≤
          ((2 * 4 : ℕ) : ℝ≥0) * (2 / 2 ^ nSec)) ∧
      (∀ (x : (d : F.Desc) → (i : Fin 2) →
          (oprfSpec (NRUnitKey (F.order d) 2) (BitString 2) (F.Carrier d)).Query () i) D,
        setupSemiHonestAdvantage (PMF.pure d₀) (fun d => fiprOPRFDDHOTProbProtocol F nSec d 2 4)
            (fun _ => noOracleWorld) (fun d => oprfFunctionality (nrUnitEval (F.generator d))) ∅
            (fun d => fiprOPRFDDHOTProbSim F nSec d 2 4 ∅) x D = 0) ∧
      (∀ (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) →
          (oprfSpec (NRUnitKey (F.order d) 2) (BitString 2) (F.Carrier d)).Query () i)
        (D : (n : ℕ) → _),
        Negligible fun k =>
          setupSemiHonestAdvantage (PMF.pure d₀) (fun d => fiprOPRFDDHOTProbProtocol F k d 2 4)
            (fun _ => noOracleWorld) (fun d => oprfFunctionality (nrUnitEval (F.generator d))) {0}
            (fun d => fiprOPRFDDHOTProbSim F k d 2 4 {0}) (x k) (D k)) := by
  let d₀ : schnorrGroups.Desc :=
    ⟨23, 11, 2, by decide, by decide, by decide, by decide, by decide⟩
  have hB : ∀ d ∈ (PMF.pure d₀).support, schnorrGroups.order d ≤ 2 ^ 4 := fun d hd => by
    rw [PMF.support_pure, Set.mem_singleton_iff] at hd
    exact hd ▸ (by decide : schnorrGroups.order d₀ ≤ 2 ^ 4)
  exact ⟨schnorrGroups, d₀, rfl, rfl, by norm_num, by norm_num,
    fun test => advantage_nrUnitFn_nrFn_le schnorrGroups d₀ 2 test,
    fun x D => advantage_fiprOPRFDDHOTProb_sender_le schnorrGroups (fun _ => PMF.pure d₀)
      nSec 2 4 hB x D,
    fun x D => advantage_fiprOPRFDDHOTProb_eq_zero_of_ne schnorrGroups (fun _ => PMF.pure d₀)
      nSec 2 4 hB (by decide) (by decide) x D,
    fun x D => negligible_advantage_fiprOPRFDDHOTProb_of_ne_receiver schnorrGroups
      (fun _ => PMF.pure d₀) (fun _ => 2) (fun _ => 4) (PolynomiallyBounded.const 2)
      (PolynomiallyBounded.const 4) (fun _ => hB) (by decide) x D⟩

end CslibFrontierTests.Crypto.OPRFFIPR
