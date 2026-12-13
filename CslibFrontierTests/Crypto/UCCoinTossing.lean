/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Composition
import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing
import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing.Certificates
import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing.Concrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.CoinTossing
import CslibFrontier.Crypto.Protocols.UC.Functionality.CoinTossingConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.Commitment
import CslibFrontier.Crypto.Protocols.UC.Norm
import Mathlib.Tactic.NormNum

/-!
# UC coin tossing and PPT tests
-/

set_option linter.privateModule false

/-!
## Module-mode client tests for UC Coin Tossing

Exercises `unifBool`, `fcoin`, `coinTossHybrid`, `coinTossProtocol`, `coinTossSim`, behavioral
scenarios (honest uniformity/agreement, selective delivery and explicit abort by corrupted
committer `0`, non-abortability and forged-bit rejection, `C = {1}` unbiasedness), all realization
theorems, and `compose_trans` via public exports and the shared port/kernel evaluation laws.
-/
namespace CslibFrontierTests.Crypto.UCCoinTossing

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped ENNReal NNReal

private abbrev CTEnv := Environment 2 CoinTossInput CoinTossOutput
  (RoutedNetQ 2 CoinTossInput CoinTossFullNetQ) (RoutedNetR CoinTossOutput CoinTossFullNetR)
private abbrev qA := queryAdv (n := 2) (In := CoinTossInput) (Out := CoinTossOutput)
  (AdvQ := RoutedNetQ 2 CoinTossInput CoinTossFullNetQ)
  (AdvR := RoutedNetR CoinTossOutput CoinTossFullNetR)
private abbrev qFcom (bq : CommitmentBackdoor) := qA (.inr (.inr (.inr bq)))
private abbrev qNet (nq : CoinTossNetQ) := qA (.inr (.inl nq))
private abbrev qCom (i : Fin 2) (x : CommitmentInput) := qA (.inr (.inr (.inl (i, x))))

private theorem eval_bind_bool (f : Bool → Bool) :
    (unifBool.eval.bind fun c => PMF.pure (f c)) true =
      (if f false then (2 : ℝ≥0∞)⁻¹ else 0) + (if f true then (2 : ℝ≥0∞)⁻¹ else 0) := by
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [PMF.pure_apply, eq_comm (a := true), add_comm]

local macro "run_ideal_step" : tactic =>
  `(tactic| simp only [qFcom, qNet, qCom, qA, queryParty, queryAdv,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      coinTossIdealStep_inl, coinTossIdealStep_inr_inr,
      runFcoin_pure, runFcoin_bind, runFcoin_sample, runFcoin_q_inl, runFcoin_q_inr,
      pollFcoin, coinTossSim, simEnsureReceiverBit, simFinishOpen, syncHonestCommitter,
      ValComState.applyDeliverCommit, ValComState.applyDeliverOpen, ValComState.applyOpen,
      ValComState.receiverView, ValComState.backdoorView,
      fcoin, StateT.run, ValComState.committed, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, PMF.map, PMF.pure_bind, PMF.bind_bind, PMF.bind_const,
      PMF.pure_apply_self, Finset.notMem_empty, Finset.mem_singleton, not_false_eq_true,
      ↓reduceIte, decide_true, decide_false, Bool.false_eq_true, Bool.not_true, Bool.not_false,
      Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.or_true, Bool.or_false,
      Bool.true_or, Bool.false_or, Bool.false_xor, Bool.true_xor, Bool.xor_false, Bool.xor_true,
      Bool.not_not, Option.bind_some, Option.getD_some, Option.map_some, Option.isNone_none,
      Option.isNone_some, Option.isSome_some, Option.isSome_none, reduceCtorEq, Fin.isValue,
      show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide, eq_self, ne_eq,
      beq_self_eq_true, bne_self_eq_false, and_self, true_and, and_true, false_and, and_false,
      or_self, true_or, or_true, false_or, or_false, not_true_eq_false, Function.comp_def])

local macro "run_ideal" e:ident : tactic =>
  `(tactic| (rw [eval_exec_fcoin_coinTossSim]; simp only [$e:ident]; run_ideal_step))

-- 1. `unifBool` & `fcoin` non-vacuity, hiding, and budget witnesses.
example : unifBool.IsQueryBounded 1 ∧ unifBool.eval true = (2 : ℝ≥0∞)⁻¹ ∧
    unifBool.eval false = (2 : ℝ≥0∞)⁻¹ ∧ fcoin.toProtocol.PolyBounded 1 ∧
    coinTossHybrid.PolyBounded 3 ∧ coinTossProtocol.PolyBounded 4 ∧
    coinTossSim.PolyBounded 4 ∧
    ∀ κ C, (corruptRouter C (fcoin.toProtocol κ C)).IsBounded 1 :=
  ⟨unifBool_isQueryBounded, eval_unifBool_apply true, eval_unifBool_apply false,
    fcoin_polyBounded, coinTossHybrid_polyBounded, coinTossProtocol_polyBounded,
    coinTossSim_polyBounded, corruptRouter_fcoin_isBounded⟩

private def fcoinStatus (C : Finset (Fin 2)) : ProbComp (Option CoinTossStatus) := do
  let s0 ← fcoin.init 0 C
  let (_, s1) ← (fcoin.onInput 0 .toss).run s0
  let (_, s2) ← (fcoin.onInput 1 .toss).run s1
  return (← (fcoin.onBackdoor .query).run s2).1

example : (fcoinStatus {1}).eval (some ⟨true, true, none⟩) = 1 ∧
    (fcoinStatus ∅).eval (some ⟨true, true, none⟩) = 1 ∧
    ((fcoinStatus {0}).eval.map fun o => (o.bind CoinTossStatus.coin).isSome) true = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [fcoinStatus, fcoin, StateT.run, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
      PMF.pure_bind, PMF.bind_bind, PMF.bind_const, PMF.pure_apply_self, Finset.notMem_empty,
      Finset.mem_singleton, show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide,
      decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, Bool.true_and, Bool.false_and,
      Bool.true_or, Bool.false_or, Option.isNone_none, Option.bind_some, Option.isSome_some,
      Function.comp_def]

-- 2. Honest completeness, uniformity, and agreement (`C = ∅`).
private def honestTossEnv (p : Option CoinTossOutput → Option CoinTossOutput → Bool) : CTEnv :=
  fun _ _ => do
    let _ ← queryParty 0 .toss; let _ ← queryParty 1 .toss; let _ ← qFcom .deliverCommit
    let b := match ← qNet .readBit with | .inr (.inl (.bitMsg (some b))) => b | _ => false
    let _ ← qNet (.deliverBit b); let _ ← qFcom .deliverOpen
    return p (← queryParty 0 .query) (← queryParty 1 .query)

example (κ : ℕ) (z : List Bool) :
    (∀ b : Bool, (exec coinTossProtocol (dummyAdversary 2 _ _) ∅
      (honestTossEnv fun o0 _ => decide (o0 = some (.coin b))) κ z).eval true = (2 : ℝ≥0∞)⁻¹) ∧
    (exec coinTossProtocol (dummyAdversary 2 _ _) ∅ (honestTossEnv fun o0 o1 =>
      decide (o0 = o1 ∧ o0 ≠ none ∧ o0 ≠ some .abort)) κ z).eval true = 1 :=
  ⟨fun b => by rw [eval_exec_coinToss_eq]; run_ideal honestTossEnv
               rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, PMF.bind_apply, PMF.bind_apply,
                 tsum_fintype, tsum_fintype, Fintype.sum_bool, Fintype.sum_bool]
               cases b <;> simp [PMF.pure_apply, ENNReal.inv_two_add_inv_two],
   by rw [eval_exec_coinToss_eq]; run_ideal honestTossEnv
      rw [eval_bind_bool]; simp [ENNReal.inv_two_add_inv_two]⟩

-- 3. Selective delivery/abort (`C = {0}`), non-abortability & forged bit (`C = ∅`),
-- unbiasedness (`C = {1}`).
private def selectiveAbortEnv (target : Option CoinTossOutput) : CTEnv := fun _ _ => do
  let _ ← queryParty 1 .toss; let _ ← qCom 0 (.commit false); let _ ← qFcom .deliverCommit
  let b1 := match ← qNet .readBit with | .inr (.inl (.bitMsg (some b))) => b | _ => false
  if b1 then let _ ← qCom 0 .openCom; let _ ← qFcom .deliverOpen else let _ ← qNet .abort1
  return decide ((← queryParty 1 .query) = target)

private def forgedAbortEnv : CTEnv := fun _ _ => do
  let _ ← queryParty 0 .toss; let _ ← queryParty 1 .toss
  let _ ← qNet .abort0; let _ ← qNet .abort1
  let _ ← qNet (.deliverBit false); let _ ← qNet (.deliverBit true)
  return decide ((← queryParty 0 .query) = none ∧ (← queryParty 1 .query) = none)

private def wrongBitAuthEnv : CTEnv := fun _ _ => do
  let _ ← queryParty 0 .toss; let _ ← queryParty 1 .toss; let _ ← qFcom .deliverCommit
  let b := match ← qNet .readBit with | .inr (.inl (.bitMsg (some b))) => b | _ => false
  let _ ← qNet (.deliverBit (!b))
  let mid0 ← queryParty 0 .query
  let _ ← qNet (.deliverBit b); let _ ← qFcom .deliverOpen
  let o0 ← queryParty 0 .query; let o1 ← queryParty 1 .query
  return decide (mid0 = none ∧ o0 = o1 ∧ o0 ≠ none ∧ o0 ≠ some .abort)

private def corruptRecvEnv (b1 target : Bool) : CTEnv := fun _ _ => do
  let _ ← queryParty 0 .toss; let _ ← qNet (.deliverBit b1)
  return decide ((← queryParty 0 .query) = some (.coin target))

example (κ : ℕ) (z : List Bool) :
    (∀ t ∈ [some (.coin true), some .abort],
      (exec coinTossProtocol (dummyAdversary 2 _ _) {0} (selectiveAbortEnv t) κ z).eval true =
        (2 : ℝ≥0∞)⁻¹ ∧
      (exec fcoin.toProtocol coinTossSim {0} (selectiveAbortEnv t) κ z).eval true = (2 : ℝ≥0∞)⁻¹ ∧
      advantage coinTossProtocol fcoin.toProtocol (dummyAdversary 2 _ _) coinTossSim {0}
        (selectiveAbortEnv t) κ z = 0) ∧
    (exec coinTossProtocol (dummyAdversary 2 _ _) ∅ forgedAbortEnv κ z).eval true = 1 ∧
    (exec coinTossProtocol (dummyAdversary 2 _ _) ∅ wrongBitAuthEnv κ z).eval true = 1 ∧
    (∀ b1 t : Bool, (exec coinTossProtocol (dummyAdversary 2 _ _) {1}
      (corruptRecvEnv b1 t) κ z).eval true = (2 : ℝ≥0∞)⁻¹) := by
  refine ⟨fun t ht => ?_, ?_, ?_, fun b1 t => ?_⟩
  · have hi : (exec fcoin.toProtocol coinTossSim {0} (selectiveAbortEnv t) κ z).eval true =
        (2 : ℝ≥0∞)⁻¹ := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> (
        run_ideal selectiveAbortEnv
        rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
        run_ideal_step
        simp [PMF.pure_apply])
    exact ⟨by rw [eval_exec_coinToss_eq, hi], hi, advantage_coinToss_eq_zero _ _ _ _⟩
  · rw [eval_exec_coinToss_eq]; run_ideal forgedAbortEnv
  · rw [eval_exec_coinToss_eq]; run_ideal wrongBitAuthEnv
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, PMF.bind_apply, PMF.bind_apply,
      tsum_fintype, tsum_fintype, Fintype.sum_bool, Fintype.sum_bool]
    simp only [Bool.not_true, Bool.not_false]
    run_ideal_step
    simp [PMF.pure_apply, ENNReal.inv_two_add_inv_two]
  · rw [eval_exec_coinToss_eq]; run_ideal corruptRecvEnv; rw [eval_bind_bool]
    cases t <;> simp

-- 4. All 4 corruption sets and realization hierarchy.
example (Z : CTEnv) (κ : ℕ) (z : List Bool) (x : ℕ) :
    (∀ C ∈ ([∅, {0}, {1}, {0, 1}] : List (Finset (Fin 2))),
      (exec coinTossProtocol (dummyAdversary 2 _ _) C Z κ z).eval =
        (exec fcoin.toProtocol coinTossSim C Z κ z).eval ∧
      advantage coinTossProtocol fcoin.toProtocol (dummyAdversary 2 _ _) coinTossSim C Z κ z = 0) ∧
    EmulatesDummyWithin coinTossProtocol fcoin.toProtocol 4 (fun _ _ => 0) ∧
    EmulatesBlackBoxWithin coinTossProtocol fcoin.toProtocol 4 (fun _ _ _ => 0) ∧
    RealizesWithin coinTossProtocol fcoin (compSimPoly 4) (fun _ _ _ => 0) ∧
    (compSimPoly 4).eval x = 5 * x + 4 ∧ Realizes coinTossProtocol fcoin :=
  ⟨fun C _ => ⟨eval_exec_coinToss_eq C Z κ z, advantage_coinToss_eq_zero C Z κ z⟩,
   emulatesDummyWithin_coinToss, emulatesBlackBoxWithin_coinToss, realizesWithin_coinToss,
   by simp only [eval_compSimPoly, Polynomial.eval_ofNat]; omega, realizes_coinToss⟩

-- 5. Generic `compose_trans` witnesses (self + bit-flipping `flipFcom`).
example : Realizes (compose coinTossHybrid fcom.toProtocol) fcoin ∧
    RealizesWithin (compose coinTossHybrid fcom.toProtocol) fcoin
      ((compSimPoly 4).comp (Polynomial.X + compSimPoly (Polynomial.X.comp (Polynomial.X + 1) + 1)))
      (fun _ _ _ => 0) :=
  ⟨realizes_compose_coinToss (Emulates.refl fcom.toProtocol),
   realizesWithin_compose_coinToss (EmulatesWithin.refl fcom.toProtocol)⟩

private def flipIn : CommitmentInput → CommitmentInput | .commit b => .commit (!b) | x => x
private def flipOut : CommitmentOutput → CommitmentOutput | .opened b => .opened (!b) | x => x
private def flipSt : CommitmentState → CommitmentState
  | .idle => .idle | .active b p => .active (!b) p

private def flipFcom : Protocol 2 CommitmentInput CommitmentOutput
    CommitmentBackdoor (Option CommitmentOutput) := fun κ C => {
  State := CommitmentState, init := pure .idle
  handle
    | .inl (i, x) => fun s => (fun p => (p.1.map flipOut, p.2)) <$>
        ((fcom.toProtocol κ C).handle (.inl (i, flipIn x))).run s
    | .inr q => (fcom.toProtocol κ C).handle (.inr q) }

private def flipSim : FcomAdversary (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
    (RoutedNetR CommitmentOutput (Option CommitmentOutput)) := fun _ _ => {
  State := PUnit, init := pure .unit
  handle
    | .inl p => fun s => (·, s) <$> queryNet (.inl p)
    | .inr q => fun s => (fun r => (Sum.map id (Option.map flipOut) r, s)) <$> queryNet (.inr q) }

local macro "flip_simp" : tactic =>
  `(tactic| (
    simp only [flipFcom, fcom, fcomVal, IdealFunctionality.toProtocol, flipIn, flipOut, flipSt,
      ValComState.committed, ValComState.receiverView, ValComState.backdoorView,
      ValComState.applyOpen, ValComState.applyDeliverCommit, ValComState.applyDeliverOpen,
      ValComState.stepInput, ValComState.stepBackdoor, StateT.run,
      ProbOracleComp.sample_pure, map_pure, Sum.map_inr, Option.map_some, Option.map_none,
      Option.getD_some, Option.getD_none, Bool.not_not, Bool.false_eq_true, Bool.and_true,
      Bool.and_false, Bool.true_and, Bool.false_and, ↓reduceIte, Fin.isValue,
      show (1 : Fin 2) ≠ 0 by decide, Prod.map, id_eq]
    rfl))

private theorem flipFcom_realizes : Realizes flipFcom fcom := by
  have hD : EmulatesDummyWithin flipFcom fcom.toProtocol 1 (fun _ _ => 0) := by
    refine ⟨flipSim, fun _ _ => by rw [Polynomial.eval_one]; exact
        ⟨OracleComp.IsCostBounded.pure _ 1, fun q _ => by
          cases q <;> exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
            (OracleComp.IsCostBounded.query _) |>.mono (by simp)⟩,
      fun C Z _ _ κ z => ?_⟩
    have hst : ∀ q s, ((corruptRouter C (flipFcom κ C)).handle q).run (flipSt s.2) =
        Prod.map id (fun p => flipSt p.2) <$>
          ((execMachine fcom.toProtocol flipSim κ C).handle q).run s := by
      intro q ⟨_, s⟩; rcases q with ⟨i, x⟩ | ⟨i, x⟩ | bq
      · by_cases hi : i ∈ C
        · erw [corruptRouter_handle_inl_of_mem C _ hi, execMachine_handle_inl_of_mem _ _ _ _ hi,
            StateT.run_pure, map_pure]; rfl
        · erw [corruptRouter_handle_inl_of_notMem C _ hi,
            execMachine_handle_inl_of_notMem _ _ _ _ hi]
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> cases x <;>
            rcases s with _ | ⟨_, ⟨_ | _, _ | _, _ | _⟩⟩ <;> flip_simp
      · by_cases hi : i ∈ C
        · erw [corruptRouter_handle_inr_inl_of_mem C _ hi, StateT.run_map, execMachine_handle_inr]
          dsimp only [flipSim, StateT.run]
          rw [liftNet, Machine.liftRightProgram_map, Machine.liftRightProgram_query,
            Machine.runFrom_map, Machine.runFrom_query,
            corruptRouter_handle_inr_inl_of_mem C _ hi]
          erw [StateT.run_map]
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> cases x <;>
            rcases s with _ | ⟨_, ⟨_ | _, _ | _, _ | _⟩⟩ <;> flip_simp
        · erw [corruptRouter_handle_inr_inl_of_notMem C _ hi, StateT.run_pure,
            execMachine_handle_inr]
          dsimp only [flipSim, StateT.run]
          rw [liftNet, Machine.liftRightProgram_map, Machine.liftRightProgram_query,
            Machine.runFrom_map, Machine.runFrom_query,
            corruptRouter_handle_inr_inl_of_notMem C _ hi]
          erw [StateT.run_pure]; flip_simp
      · erw [corruptRouter_handle_inr_inr, StateT.run_map, execMachine_handle_inr]
        dsimp only [flipSim, StateT.run]
        rw [liftNet, Machine.liftRightProgram_map, Machine.liftRightProgram_query,
          Machine.runFrom_map, Machine.runFrom_query, corruptRouter_handle_inr_inr]
        erw [StateT.run_map]
        cases bq <;> rcases s with _ | ⟨_, ⟨_ | _, _ | _, _ | _⟩⟩ <;> flip_simp
    have heq : exec flipFcom (dummyAdversary 2 _ _) C Z κ z =
        exec fcom.toProtocol flipSim C Z κ z := by
      rw [exec_dummyAdversary, exec]
      have hrun := Machine.runFrom_map_state (corruptRouter C (flipFcom κ C))
        (execMachine fcom.toProtocol flipSim κ C) (fun p => flipSt p.2) hst (Z κ z) (.unit, .idle)
      change Machine.closeProgram ((corruptRouter C (flipFcom κ C)).link (Z κ z)) =
        Machine.closeProgram ((execMachine fcom.toProtocol flipSim κ C).link (Z κ z))
      simp only [Machine.link, corruptRouter, flipFcom, execMachine, Machine.comp, flipSim,
        liftAdversary, Machine.liftRight, fcom, IdealFunctionality.toProtocol, flipSt,
        ProbOracleComp.sample_pure, pure_bind] at hrun ⊢
      rw [hrun, Functor.map_map]; rfl
    rw [advantage, heq, Game.advantage_self]
  exact hD.emulatesWithin.emulates fun _ _ => negligible_zero

example : Realizes (compose coinTossHybrid flipFcom) fcoin :=
  realizes_compose_coinToss flipFcom_realizes

end CslibFrontierTests.Crypto.UCCoinTossing

/-!
## Module-mode client tests for strict-PPT UC Coin Tossing

Exercises concrete bit-level round-trips and off-image fallback decoding for all four certified
word ports (`coinTossPartyPort`, `coinTossBackPort`, `coinTossIdealNetPort`,
`coinTossRealNetPort`), instantiates `coinTossSimCertificate`, `coinTossSim_isReplyBounded`,
`coinTossSim_boundedState`, `isPPT_compSim_coinTossSim`, `eval_exec_coinToss_compSim_eq`,
`coinToss_witness`, and `coinToss_emulatesOn` with both `dummyAdversary` (at
`ctl := coinTossRealNetPort`) and a concrete stateful non-dummy strict-PPT scheduler adversary (at
a `Bool` control port), and checks non-vacuous fair-coin execution (`2⁻¹` probability for both
`some (.coin false)` and `some (.coin true)`) for honest-party (`C = ∅`) strict-PPT environments
(#8377, #5293).
-/

section

namespace CslibFrontierTests.Crypto.UCCoinTossingPPT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

private abbrev RealNetQ := RoutedNetQ 2 CoinTossInput CoinTossFullNetQ
private abbrev RealNetR := RoutedNetR CoinTossOutput CoinTossFullNetR

/-! ### 1. Concrete bit-level encodings, round-trips, and off-image fallbacks -/

-- Universal round-trip laws on every port.
example (q₁ : Fin 2 × CoinTossInput) (r₁ : Option CoinTossOutput)
    (q₂ : CoinTossBackdoor) (r₂ : Option CoinTossStatus)
    (q₃ : RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
    (r₃ : RoutedNetR CoinTossOutput (Option CoinTossStatus))
    (q₄ : RealNetQ) (r₄ : RealNetR) :
    coinTossPartyPort.queryDecoder.decode (coinTossPartyPort.query q₁) = q₁ ∧
    coinTossPartyPort.replyDecoder.decode (coinTossPartyPort.reply r₁) = r₁ ∧
    coinTossBackPort.queryDecoder.decode (coinTossBackPort.query q₂) = q₂ ∧
    coinTossBackPort.replyDecoder.decode (coinTossBackPort.reply r₂) = r₂ ∧
    coinTossIdealNetPort.queryDecoder.decode (coinTossIdealNetPort.query q₃) = q₃ ∧
    coinTossIdealNetPort.replyDecoder.decode (coinTossIdealNetPort.reply r₃) = r₃ ∧
    coinTossRealNetPort.queryDecoder.decode (coinTossRealNetPort.query q₄) = q₄ ∧
    coinTossRealNetPort.replyDecoder.decode (coinTossRealNetPort.reply r₄) = r₄ :=
  ⟨coinTossPartyPort.queryDecoder.decode_enc q₁,
   coinTossPartyPort.replyDecoder.decode_enc r₁,
   coinTossBackPort.queryDecoder.decode_enc q₂,
   coinTossBackPort.replyDecoder.decode_enc r₂,
   coinTossIdealNetPort.queryDecoder.decode_enc q₃,
   coinTossIdealNetPort.replyDecoder.decode_enc r₃,
   coinTossRealNetPort.queryDecoder.decode_enc q₄,
   coinTossRealNetPort.replyDecoder.decode_enc r₄⟩

-- Explicit bit-level encodings and off-image fallback decoding for `coinTossPartyPort`.
example :
    coinTossPartyPort.query (0, .toss) = [false, false] ∧
    coinTossPartyPort.query (0, .query) = [false, true] ∧
    coinTossPartyPort.query (1, .toss) = [true, true, false, false] ∧
    coinTossPartyPort.query (1, .query) = [true, true, false, true] ∧
    coinTossPartyPort.queryDecoder.decode [] = (0, .toss) ∧
    coinTossPartyPort.queryDecoder.decode [true, true] = (1, .toss) ∧
    coinTossPartyPort.queryDecoder.decode [true, true, true, true, false, true] = (0, .query) ∧
    coinTossPartyPort.reply none = [] ∧
    coinTossPartyPort.reply (some .abort) = [true] ∧
    coinTossPartyPort.reply (some (.coin false)) = [true, true, false] ∧
    coinTossPartyPort.reply (some (.coin true)) = [true, true, true] ∧
    coinTossPartyPort.replyDecoder.decode [false] = some .abort ∧
    coinTossPartyPort.replyDecoder.decode [true, false] = some (.coin false) ∧
    coinTossPartyPort.replyDecoder.decode [true, true] = some (.coin false) := by
  decide

-- Explicit bit-level encodings and off-image fallback decoding for `coinTossBackPort`.
example :
    coinTossBackPort.query .query = [] ∧
    coinTossBackPort.query .deliver0 = [true, false, false] ∧
    coinTossBackPort.query .deliver1 = [true, false, true] ∧
    coinTossBackPort.query .abort0 = [true, true, false] ∧
    coinTossBackPort.query .abort1 = [true, true, true] ∧
    coinTossBackPort.queryDecoder.decode [false] = .deliver0 ∧
    coinTossBackPort.queryDecoder.decode [true] = .deliver0 ∧
    coinTossBackPort.queryDecoder.decode [true, true] = .abort0 ∧
    coinTossBackPort.reply none = [] ∧
    coinTossBackPort.reply (some ⟨false, false, none⟩) =
      [true, true, false, false, true, false, false] ∧
    coinTossBackPort.reply (some ⟨true, false, some true⟩) =
      [true, true, true, false, true, false, false, true, true] ∧
    coinTossBackPort.replyDecoder.decode [false] = some ⟨false, false, none⟩ ∧
    coinTossBackPort.replyDecoder.decode [true] = some ⟨false, false, none⟩ := by
  decide

-- Explicit bit-level checks and off-image fallbacks for `coinTossIdealNetPort`.
example :
    coinTossIdealNetPort.query (.inl (0, .toss)) = [false, false, false] ∧
    coinTossIdealNetPort.query (.inl (1, .query)) = [false, true, true, false, true] ∧
    coinTossIdealNetPort.query (.inr .query) = [true] ∧
    coinTossIdealNetPort.query (.inr .deliver0) = [true, true, false, false] ∧
    coinTossIdealNetPort.query (.inr .abort1) = [true, true, true, true] ∧
    coinTossIdealNetPort.queryDecoder.decode [] = .inl (0, .toss) ∧
    coinTossIdealNetPort.queryDecoder.decode [true, false] = .inr .deliver0 ∧
    coinTossIdealNetPort.reply (.inl none) = [false] ∧
    coinTossIdealNetPort.reply (.inl (some (.coin true))) = [false, true, true, true] ∧
    coinTossIdealNetPort.reply (.inr none) = [true] ∧
    coinTossIdealNetPort.reply (.inr (some ⟨true, true, some false⟩)) =
      [true, true, true, true, false, true, true, false, true, false] ∧
    coinTossIdealNetPort.replyDecoder.decode [] = .inl none ∧
    coinTossIdealNetPort.replyDecoder.decode [true, false] = .inr (some ⟨false, false, none⟩) := by
  decide

-- Explicit bit-level query checks and off-image fallbacks for `coinTossRealNetPort`.
example :
    coinTossRealNetPort.query (.inl (0, .toss)) = [false, false, false] ∧
    coinTossRealNetPort.query (.inr (.inl .readBit)) = [true, false] ∧
    coinTossRealNetPort.query (.inr (.inl (.deliverBit false))) =
      [true, false, true, false, false] ∧
    coinTossRealNetPort.query (.inr (.inl (.deliverBit true))) = [true, false, true, false, true] ∧
    coinTossRealNetPort.query (.inr (.inl .abort0)) = [true, false, true, true, false] ∧
    coinTossRealNetPort.query (.inr (.inl .abort1)) = [true, false, true, true, true] ∧
    coinTossRealNetPort.query (.inr (.inr (.inl (0, .commit false)))) =
      [true, true, false, false, false, false] ∧
    coinTossRealNetPort.query (.inr (.inr (.inl (0, .commit true)))) =
      [true, true, false, false, false, true] ∧
    coinTossRealNetPort.query (.inr (.inr (.inl (0, .openCom)))) =
      [true, true, false, false, true, false] ∧
    coinTossRealNetPort.query (.inr (.inr (.inl (1, .query)))) =
      [true, true, false, true, true, false, true, true] ∧
    coinTossRealNetPort.query (.inr (.inr (.inr .query))) = [true, true, true] ∧
    coinTossRealNetPort.query (.inr (.inr (.inr .deliverCommit))) =
      [true, true, true, true, false] ∧
    coinTossRealNetPort.query (.inr (.inr (.inr .deliverOpen))) = [true, true, true, true, true] ∧
    coinTossRealNetPort.queryDecoder.decode [] = .inl (0, .toss) ∧
    coinTossRealNetPort.queryDecoder.decode [true] = .inr (.inl .readBit) ∧
    coinTossRealNetPort.queryDecoder.decode [true, true] = .inr (.inr (.inl (0, .commit false))) ∧
    coinTossRealNetPort.queryDecoder.decode [true, true, true, false] =
      .inr (.inr (.inr .deliverCommit)) := by
  repeat first | apply And.intro | rfl

-- Explicit bit-level reply checks and off-image fallbacks for `coinTossRealNetPort`.
example :
    coinTossRealNetPort.reply (.inl none) = [false] ∧
    coinTossRealNetPort.reply (.inl (some .abort)) = [false, true] ∧
    coinTossRealNetPort.reply (.inl (some (.coin true))) = [false, true, true, true] ∧
    coinTossRealNetPort.reply (.inr (.inl .ack)) = [true, false] ∧
    coinTossRealNetPort.reply (.inr (.inl (.bitMsg none))) = [true, false, true] ∧
    coinTossRealNetPort.reply (.inr (.inl (.bitMsg (some false)))) =
      [true, false, true, true, false] ∧
    coinTossRealNetPort.reply (.inr (.inl (.bitMsg (some true)))) =
      [true, false, true, true, true] ∧
    coinTossRealNetPort.reply (.inr (.inr (.inl none))) = [true, true, false] ∧
    coinTossRealNetPort.reply (.inr (.inr (.inl (some .receipt)))) = [true, true, false, true] ∧
    coinTossRealNetPort.reply (.inr (.inr (.inl (some (.opened false))))) =
      [true, true, false, true, true, false] ∧
    coinTossRealNetPort.reply (.inr (.inr (.inl (some (.opened true))))) =
      [true, true, false, true, true, true] ∧
    coinTossRealNetPort.reply (.inr (.inr (.inr none))) = [true, true, true] ∧
    coinTossRealNetPort.reply (.inr (.inr (.inr (some .receipt)))) = [true, true, true, true] ∧
    coinTossRealNetPort.reply (.inr (.inr (.inr (some (.opened true))))) =
      [true, true, true, true, true, true] ∧
    coinTossRealNetPort.replyDecoder.decode [] = .inl none ∧
    coinTossRealNetPort.replyDecoder.decode [true] = .inr (.inl .ack) ∧
    coinTossRealNetPort.replyDecoder.decode [true, true] = .inr (.inr (.inl none)) ∧
    coinTossRealNetPort.replyDecoder.decode [true, true, true, false] =
      .inr (.inr (.inr (some .receipt))) := by
  repeat first | apply And.intro | rfl

/-! ### 2. Concrete non-dummy strict-PPT adversary and honest environments (`C = ∅`) -/

private def bitCtlPort : WordPort Bool Bool := ⟨encBool, Decoder.bool, encBool, Decoder.bool⟩

private def extractBit : RealNetR → Bool
  | .inr (.inl (.bitMsg (some b))) => b
  | _ => false

private def isCoin (target : Bool) : Option CoinTossOutput → Bool
  | some (.coin b) => b == target
  | _ => false

/-- Stateful non-dummy real adversary over `bitCtlPort`: on `false`, schedules the complete honest
Blum message sequence and caches receiver `1`'s bit; on `true`, returns the cached bit. -/
private def scheduleAdv :
    ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR Bool Bool :=
  fun _ _ => {
    State := Bool
    init := pure false
    handle q s :=
      if q then
        pure (s, s)
      else do
        let _ ← queryNet (.inr (.inr (.inr .deliverCommit)))
        let r ← queryNet (.inr (.inl .readBit))
        let b := extractBit r
        let _ ← queryNet (.inr (.inl (.deliverBit b)))
        let _ ← queryNet (.inr (.inr (.inr .deliverOpen)))
        return (b, b) }

private def scheduleEnv (target : Bool) : Environment 2 CoinTossInput CoinTossOutput Bool Bool :=
  fun _ _ => do
    let _ ← queryParty 0 .toss
    let _ ← queryParty 1 .toss
    let _ ← queryAdv false
    let o0 ← queryParty 0 .query
    return isCoin target o0

private def honestDummyEnv (target : Bool) :
    Environment 2 CoinTossInput CoinTossOutput RealNetQ RealNetR :=
  fun _ _ => do
    let _ ← queryParty 0 .toss
    let _ ← queryParty 1 .toss
    let _ ← queryAdv (.inr (.inr (.inr .deliverCommit)))
    let r ← queryAdv (.inr (.inl .readBit))
    let b := extractBit r
    let _ ← queryAdv (.inr (.inl (.deliverBit b)))
    let _ ← queryAdv (.inr (.inr (.inr .deliverOpen)))
    let o0 ← queryParty 0 .query
    return isCoin target o0

private abbrev chParty : Unit ⊕ Unit := .inl ()
private abbrev chAdv : Unit ⊕ Unit := .inr ()

private theorem finite_realNetR : Finite RealNetR := by
  have : Finite CoinTossOutput := finite_coinTossOutput
  have : Finite CoinTossNetR := finite_coinTossNetR
  have : Finite CommitmentOutput := finite_commitmentOutput
  infer_instance

private theorem isPPT_constQuery {Op α : Type} [DecidableEq Op] [Finite Op]
    {encIn : α ↪ List Bool} (op : Op) (req : List Bool) {lim : α → ℕ}
    (hlim : ComputableInPolyTime lim encIn encUnary) :
    IsOraclePPTOn (Operation := Op) encIn encBits
      (fun a => List.take (lim a) <$>
        ProbOracleComp.query (spec := fun _ : Op × List Bool => List Bool) (op, req)) :=
  IsOraclePPTOn.query_take op
    (ComputableInPolyTime.const (encIn := encIn) (encOut := encBits) req) hlim

private theorem isPPT_ignoreThen {Op α β : Type} [DecidableEq Op] [Finite Op]
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} (op : Op) (req : List Bool) {lim : α → ℕ}
    (hlim : ComputableInPolyTime lim encIn encUnary) {k : α → FunctionOracleComp Op β}
    (hk : IsOraclePPTOn (Operation := Op) encIn encOut k) :
    IsOraclePPTOn (Operation := Op) encIn encOut (fun a => do
      let _ ← List.take (lim a) <$>
        ProbOracleComp.query (spec := fun _ : Op × List Bool => List Bool) (op, req)
      k a) :=
  (isPPT_constQuery op req hlim).bind_with (hk.preprocess (ComputableInPolyTime.fst encIn encBits))

private theorem scheduleAdv_isPPT : scheduleAdv.IsPPT coinTossRealNetPort bitCtlPort := by
  have : Finite RealNetR := finite_realNetR
  let CallT := PPTParam 2 × (Unit × List Bool) × List Bool
  let encCall := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hlim : ComputableInPolyTime (fun x : CallT => x.1.replyBound) encCall encUnary := by
    unfold CallT encCall encHandlerCall; fun_prop
  have hq : ComputableInPolyTime (fun x : CallT => Decoder.bool.decode x.2.1.2) encCall encBool :=
    Decoder.bool.computableInPolyTime.comp (by unfold CallT encCall encHandlerCall; fun_prop)
  have hs : ComputableInPolyTime (fun x : CallT => Decoder.bool.decode x.2.2) encCall encBool :=
    Decoder.bool.computableInPolyTime.comp (by unfold CallT encCall encHandlerCall; fun_prop)
  have hextract : ComputableInPolyTime
      (fun w : List Bool => extractBit (coinTossRealNetPort.replyDecoder.decode w))
      encBits encBool :=
    (ComputableInPolyTime.of_finite extractBit).comp
      coinTossRealNetPort.replyDecoder.computableInPolyTime
  have hlim' : ComputableInPolyTime (fun p : CallT × Bool => p.1.1.replyBound)
      (encProd encCall encBool) encUnary :=
    hlim.comp (ComputableInPolyTime.fst encCall encBool)
  let cont : CallT → Bool → FunctionOracleComp Unit (List Bool × List Bool) := fun x b => do
    let _ ← List.take x.1.replyBound <$> ProbOracleComp.query
      ((), coinTossRealNetPort.query (.inr (.inl (.deliverBit b))))
    let _ ← List.take x.1.replyBound <$> ProbOracleComp.query
      ((), coinTossRealNetPort.query (.inr (.inr (.inr .deliverOpen))))
    return (encBool b, encBool b)
  have hCont : IsOraclePPTOn (Operation := Unit) (encProd encCall encBool)
      (encProd encBits encBits) (fun p => cont p.1 p.2) :=
    IsOraclePPTOn.finite_cases (tagEncoding := encBool) (tag := Prod.snd)
      (branch := fun b p => cont p.1 b) (ComputableInPolyTime.snd encCall encBool) fun b =>
        isPPT_ignoreThen () (coinTossRealNetPort.query (.inr (.inl (.deliverBit b)))) hlim' <|
          isPPT_ignoreThen () (coinTossRealNetPort.query (.inr (.inr (.inr .deliverOpen)))) hlim' <|
            (ComputableInPolyTime.const (encIn := encProd encCall encBool)
              (encOut := encProd encBits encBits) (encBool b, encBool b)).isPPTOn.isOraclePPTOn
                (Operation := Unit) |>.congr fun _ _ _ _ => rfl
  let hRead := (isPPT_constQuery () (coinTossRealNetPort.query (.inr (.inl .readBit))) hlim).map
    hextract
  have hFalse := isPPT_ignoreThen ()
    (coinTossRealNetPort.query (.inr (.inr (.inr .deliverCommit)))) hlim
    (hRead.bind_with (second := cont) hCont)
  have hTrue : IsOraclePPTOn (Operation := Unit) encCall (encProd encBits encBits)
      (fun x => pure (encBool (Decoder.bool.decode x.2.2), encBool (Decoder.bool.decode x.2.2))) :=
    ((hs.encoding_comp.prod hs.encoding_comp).isPPTOn.isOraclePPTOn (Operation := Unit)).congr
      fun _ _ _ _ => rfl
  refine ⟨{
    codec := fun _ _ => ⟨encBool, Decoder.bool.decode, Decoder.bool.decode_enc⟩
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
      (encBool false)).isPPTOn
    normalize := Decoder.bool.computableInPolyTime.encoding_comp.comp
      (ComputableInPolyTime.snd (encPPTParam 2) encBits)
    handle := (IsOraclePPTOn.cond hq hTrue hFalse).congr fun x _ _ _ => by
      dsimp only [wordHandle]
      erw [ProbOracleComp.runWith_map]
      cases hqb : Decoder.bool.decode x.2.1.2 <;>
        (simp only [hqb, ↓reduceIte, Bool.false_eq_true, cont, scheduleAdv, bitCtlPort,
          StateT.run, ProbOracleComp.lowerWith, WordInterface.net, WordInterface.lowerQuery,
          queryNet, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
          ProbOracleComp.simulate_pure, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map,
          PMF.bind_map, Function.comp_def]
         rfl)
    growth _ _ := 0
    growth_poly := PolyBounded.const 0
    preserve _ _ _ r hr := by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      exact le_rfl }⟩

private theorem scheduleEnv_isPPT (target : Bool) :
    (scheduleEnv target).IsPPT coinTossPartyPort bitCtlPort := by
  have : Finite CoinTossOutput := finite_coinTossOutput
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
  have hcoin : ComputableInPolyTime
      (fun w : List Bool => isCoin target (coinTossPartyPort.replyDecoder.decode w))
      encBits encBool :=
    (ComputableInPolyTime.of_finite (isCoin target)).comp
      coinTossPartyPort.replyDecoder.computableInPolyTime
  have hprog :=
    isPPT_ignoreThen chParty (coinTossPartyPort.query (0, .toss)) hlim <|
      isPPT_ignoreThen chParty (coinTossPartyPort.query (1, .toss)) hlim <|
        isPPT_ignoreThen chAdv (bitCtlPort.query false) hlim <|
          (isPPT_constQuery chParty (coinTossPartyPort.query (0, .query)) hlim).map hcoin
  exact hprog.congr fun _ _ _ _ => by
    simp [scheduleEnv, chParty, chAdv, queryParty, queryAdv, ProbOracleComp.lowerWith,
      WordInterface.exec, WordInterface.sum, WordInterface.net, WordInterface.lowerQuery,
      map_eq_bind_pure_comp, bind_assoc]

private theorem honestDummyEnv_isPPT (target : Bool) :
    (honestDummyEnv target).IsPPT coinTossPartyPort coinTossRealNetPort := by
  have : Finite RealNetR := finite_realNetR
  have : Finite CoinTossOutput := finite_coinTossOutput
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
  have hextract : ComputableInPolyTime
      (fun w : List Bool => extractBit (coinTossRealNetPort.replyDecoder.decode w))
      encBits encBool :=
    (ComputableInPolyTime.of_finite extractBit).comp
      coinTossRealNetPort.replyDecoder.computableInPolyTime
  have hcoin : ComputableInPolyTime
      (fun w : List Bool => isCoin target (coinTossPartyPort.replyDecoder.decode w))
      encBits encBool :=
    (ComputableInPolyTime.of_finite (isCoin target)).comp
      coinTossPartyPort.replyDecoder.computableInPolyTime
  have hlim' : ComputableInPolyTime (fun p : EnvParam × Bool => p.1.replyBound)
      (encProd encEnvParam encBool) encUnary :=
    hlim.comp (ComputableInPolyTime.fst encEnvParam encBool)
  let cont : EnvParam → Bool → FunctionOracleComp (Unit ⊕ Unit) Bool := fun e b => do
    let _ ← List.take e.replyBound <$> ProbOracleComp.query
      (chAdv, coinTossRealNetPort.query (.inr (.inl (.deliverBit b))))
    let _ ← List.take e.replyBound <$> ProbOracleComp.query
      (chAdv, coinTossRealNetPort.query (.inr (.inr (.inr .deliverOpen))))
    (fun w => isCoin target (coinTossPartyPort.replyDecoder.decode w)) <$>
      (List.take e.replyBound <$> ProbOracleComp.query
        (chParty, coinTossPartyPort.query (0, .query)))
  have hCont : IsOraclePPTOn (Operation := Unit ⊕ Unit) (encProd encEnvParam encBool) encBool
      (fun p => cont p.1 p.2) :=
    IsOraclePPTOn.finite_cases (tagEncoding := encBool) (tag := Prod.snd)
      (branch := fun b p => cont p.1 b) (ComputableInPolyTime.snd encEnvParam encBool) fun b =>
        isPPT_ignoreThen chAdv (coinTossRealNetPort.query (.inr (.inl (.deliverBit b)))) hlim' <|
          isPPT_ignoreThen chAdv
            (coinTossRealNetPort.query (.inr (.inr (.inr .deliverOpen)))) hlim' <|
            (isPPT_constQuery chParty (coinTossPartyPort.query (0, .query)) hlim').map hcoin
  let hRead := (isPPT_constQuery chAdv
    (coinTossRealNetPort.query (.inr (.inl .readBit))) hlim).map hextract
  have hprog :=
    isPPT_ignoreThen chParty (coinTossPartyPort.query (0, .toss)) hlim <|
      isPPT_ignoreThen chParty (coinTossPartyPort.query (1, .toss)) hlim <|
        isPPT_ignoreThen chAdv
          (coinTossRealNetPort.query (.inr (.inr (.inr .deliverCommit)))) hlim
          (hRead.bind_with (second := cont) hCont)
  exact hprog.congr fun _ _ _ _ => by
    simp [honestDummyEnv, cont, chParty, chAdv, queryParty, queryAdv, ProbOracleComp.lowerWith,
      WordInterface.exec, WordInterface.sum, WordInterface.net, WordInterface.lowerQuery,
      map_eq_bind_pure_comp, bind_assoc]

private theorem absorb_scheduleEnv (target : Bool) :
    absorbAdversary (∅ : Finset (Fin 2)) scheduleAdv (scheduleEnv target) =
      honestDummyEnv target := by
  funext κ z
  simp only [absorbAdversary, scheduleEnv, honestDummyEnv, scheduleAdv, liftAdversary,
    Machine.link, Machine.liftRight, queryParty, queryAdv, queryNet, StateT.run,
    ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.runFrom_pure, Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
    Machine.liftRightProgram_pure, Bool.false_eq_true, ↓reduceIte, map_bind, bind_assoc,
    map_pure]
  rfl

private theorem eval_honestDummyEnv (target : Bool) (κ : ℕ) (z : List Bool) :
    (exec coinTossProtocol (dummyAdversary 2 _ _) ∅ (honestDummyEnv target) κ z).eval true =
      (2 : ℝ≥0∞)⁻¹ := by
  rw [eval_exec_coinToss_eq, eval_exec_fcoin_coinTossSim]
  simp only [honestDummyEnv, queryParty, queryAdv, extractBit, isCoin,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    coinTossIdealStep_inl, coinTossIdealStep_inr_inr,
    runFcoin_pure, runFcoin_bind, runFcoin_sample, runFcoin_q_inr,
    pollFcoin, coinTossSim, simEnsureReceiverBit, simFinishOpen, syncHonestCommitter,
    ValComState.applyDeliverCommit, ValComState.applyDeliverOpen, fcoin, StateT.run,
    ValComState.committed, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map, PMF.pure_bind, PMF.bind_bind, PMF.bind_const, Finset.notMem_empty,
    not_false_eq_true, ↓reduceIte, decide_false, Bool.false_eq_true, Bool.not_true,
    Bool.not_false, Bool.and_true, Bool.or_true, Bool.false_or, Option.bind_some,
    Option.getD_some, Option.map_some, Option.isNone_none, show (1 : Fin 2) ≠ 0 by decide,
    and_self, false_or, eq_self, Function.comp_def]
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  cases target <;> simp [PMF.pure_apply]

/-! ### 3. End-to-end instantiation of `coinToss_emulatesOn` and certificates -/

-- Direct check of `coinTossSimCertificate` bounds, `compSim` closure, and the `handle true`
-- cache-read branch of `scheduleAdv` from an arbitrary supplied state bit `b`.
example (κ : ℕ) (C : Finset (Fin 2)) (s : CoinTossSimState) (b : Bool) :
    ((coinTossSimCertificate.codec κ C).enc s).length ≤ 25 ∧
    Machine.IsReplyBounded coinTossSim
      (WordInterface.net coinTossIdealNetPort) (WordInterface.net coinTossRealNetPort) ∧
    (compSim coinTossSim scheduleAdv).IsPPT coinTossIdealNetPort bitCtlPort ∧
    ((scheduleAdv κ C).handle true).run b = pure (b, b) :=
  ⟨coinTossSim_boundedState κ C s, coinTossSim_isReplyBounded,
    isPPT_compSim_coinTossSim bitCtlPort scheduleAdv_isPPT, rfl⟩

-- Non-vacuous instantiation with `dummyAdversary` at `ctl := coinTossRealNetPort`, confirming
-- probability `2⁻¹` for both `some (.coin false)` and `some (.coin true)` under `C = ∅`.
example (target : Bool) (κ : ℕ) (z : List Bool) :
    (∃ S, Computational.Witness coinTossPartyPort coinTossRealNetPort
        (coinTossSource RealNetQ RealNetR) (coinTossTarget RealNetQ RealNetR)
        coinTossProtocol fcoin.toProtocol (dummyAdversary 2 RealNetQ RealNetR) S ∧
      (coinTossTarget RealNetQ RealNetR).Tests coinTossPartyPort coinTossRealNetPort S ∅
        (honestDummyEnv target) ∧
      Computational.Close
        (exec coinTossProtocol (dummyAdversary 2 RealNetQ RealNetR) ∅ (honestDummyEnv target))
        (exec fcoin.toProtocol S ∅ (honestDummyEnv target))) ∧
    (exec coinTossProtocol (dummyAdversary 2 _ _) ∅ (honestDummyEnv target) κ z).eval true =
      (2 : ℝ≥0∞)⁻¹ :=
  ⟨let hElig : (coinTossSource RealNetQ RealNetR).Eligible coinTossRealNetPort
      (dummyAdversary 2 RealNetQ RealNetR) :=
    ⟨Adversary.isPPT_dummyAdversary 2 coinTossRealNetPort, trivial⟩
   let hTest : (coinTossSource RealNetQ RealNetR).Tests coinTossPartyPort coinTossRealNetPort
      (dummyAdversary 2 RealNetQ RealNetR) ∅ (honestDummyEnv target) :=
    ⟨honestDummyEnv_isPPT target, trivial⟩
   match coinToss_emulatesOn coinTossRealNetPort (dummyAdversary 2 RealNetQ RealNetR) hElig with
   | ⟨S, hW⟩ =>
     ⟨S, hW, hW.carry ∅ (honestDummyEnv target) hTest, hW.close ∅ (honestDummyEnv target) hTest⟩,
   eval_honestDummyEnv target κ z⟩

-- Existential instantiation of `coinToss_emulatesOn` with the non-dummy `scheduleAdv` at
-- `ctl := bitCtlPort` for both `target : Bool`.
example (target : Bool) :
    ∃ S, Computational.Witness coinTossPartyPort bitCtlPort
        (coinTossSource Bool Bool) (coinTossTarget Bool Bool)
        coinTossProtocol fcoin.toProtocol scheduleAdv S ∧
      (coinTossTarget Bool Bool).Eligible bitCtlPort S ∧
      (coinTossTarget Bool Bool).Tests coinTossPartyPort bitCtlPort S ∅ (scheduleEnv target) ∧
      Computational.Close
        (exec coinTossProtocol scheduleAdv ∅ (scheduleEnv target))
        (exec fcoin.toProtocol S ∅ (scheduleEnv target)) := by
  have hElig : (coinTossSource Bool Bool).Eligible bitCtlPort scheduleAdv :=
    ⟨scheduleAdv_isPPT, trivial⟩
  have hTest : (coinTossSource Bool Bool).Tests coinTossPartyPort bitCtlPort
      scheduleAdv ∅ (scheduleEnv target) :=
    ⟨scheduleEnv_isPPT target, trivial⟩
  obtain ⟨S, hW⟩ := coinToss_emulatesOn bitCtlPort scheduleAdv hElig
  exact ⟨S, hW, hW.eligible, hW.carry ∅ (scheduleEnv target) hTest,
    hW.close ∅ (scheduleEnv target) hTest⟩

/-- Non-vacuous fair-coin execution witness on a non-dummy `Bool` control port (`C = ∅`, honest
schedule without invoking the separate cache-read command): exhibits a strict-PPT adversary `A`,
its designated `compSim coinTossSim A` simulator witness `S`, and strict-PPT environments
`Z target` checking `some (.coin target)` with exact pointwise law equality
(`eval_exec_coinToss_compSim_eq`), zero sampled advantage on empty auxiliary input, and probability
`2⁻¹` for both `target = false` and `target = true` (#8377, #5293). -/
theorem coinToss_nonvacuous_fairCoin :
    let ctl : WordPort Bool Bool := ⟨encBool, Decoder.bool, encBool, Decoder.bool⟩
    ∃ (A : ExecAdversary 2 CoinTossInput CoinTossOutput
        CoinTossFullNetQ CoinTossFullNetR Bool Bool)
      (S : ExecAdversary 2 CoinTossInput CoinTossOutput
        CoinTossBackdoor (Option CoinTossStatus) Bool Bool)
      (Z : Bool → Environment 2 CoinTossInput CoinTossOutput Bool Bool),
      (coinTossSource Bool Bool).Eligible ctl A ∧
      Computational.Witness coinTossPartyPort ctl
        (coinTossSource Bool Bool) (coinTossTarget Bool Bool)
        coinTossProtocol fcoin.toProtocol A S ∧
      ∀ target κ z,
        (coinTossSource Bool Bool).Tests coinTossPartyPort ctl A ∅ (Z target) ∧
        (coinTossTarget Bool Bool).Tests coinTossPartyPort ctl S ∅ (Z target) ∧
        (exec coinTossProtocol A ∅ (Z target) κ z).eval =
          (exec fcoin.toProtocol S ∅ (Z target) κ z).eval ∧
        Game.advantage
          (Computational.sampled (exec coinTossProtocol A ∅ (Z target)) (fun _ => pure []) κ)
          (Computational.sampled (exec fcoin.toProtocol S ∅ (Z target)) (fun _ => pure []) κ) = 0 ∧
        (exec coinTossProtocol A ∅ (Z target) κ z).eval true = (2 : ℝ≥0∞)⁻¹ ∧
        (exec fcoin.toProtocol S ∅ (Z target) κ z).eval true = (2 : ℝ≥0∞)⁻¹ := by
  have hElig : (coinTossSource Bool Bool).Eligible bitCtlPort scheduleAdv :=
    ⟨scheduleAdv_isPPT, trivial⟩
  have hW := coinToss_witness bitCtlPort hElig
  refine ⟨scheduleAdv, compSim coinTossSim scheduleAdv, scheduleEnv, hElig, hW,
    fun target κ z => ?_⟩
  have hTest : (coinTossSource Bool Bool).Tests coinTossPartyPort bitCtlPort
      scheduleAdv ∅ (scheduleEnv target) :=
    ⟨scheduleEnv_isPPT target, trivial⟩
  have hEq := eval_exec_coinToss_compSim_eq scheduleAdv ∅ (scheduleEnv target) κ z
  have hReal :
      (exec coinTossProtocol scheduleAdv ∅ (scheduleEnv target) κ z).eval true =
        (2 : ℝ≥0∞)⁻¹ := by
    rw [exec_eq_exec_dummy coinTossProtocol scheduleAdv, absorb_scheduleEnv]
    exact eval_honestDummyEnv target κ z
  have hAdv :
      Game.advantage
        (Computational.sampled (exec coinTossProtocol scheduleAdv ∅ (scheduleEnv target))
          (fun _ => pure []) κ)
        (Computational.sampled
          (exec fcoin.toProtocol (compSim coinTossSim scheduleAdv) ∅ (scheduleEnv target))
          (fun _ => pure []) κ) = 0 := by
    simp only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind,
      eval_exec_coinToss_compSim_eq scheduleAdv ∅ (scheduleEnv target) κ [], Game.advantage_self]
  exact ⟨hTest, hW.carry ∅ (scheduleEnv target) hTest, hEq, hAdv, hReal, hEq ▸ hReal⟩

end CslibFrontierTests.Crypto.UCCoinTossingPPT

end

/-!
## Module-mode client tests for concrete `fcoin` bounds and separations
-/

section ConcreteCoinTossing

namespace CslibFrontierTests.Crypto.UCCoinTossingConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped ENNReal NNReal

private def fcoinWith (coinDraw : ProbComp Bool) :
    IdealFunctionality 2 CoinTossInput CoinTossOutput CoinTossBackdoor (Option CoinTossStatus) where
  State := CoinTossState
  init := fcoin.init
  onInput i x s :=
    if i = 0 then match x with
      | .toss =>
        if s.started0 then pure (none, s)
        else if s.started1 && s.coin.isNone then do
          let c ← coinDraw; return (none, { s with started0 := true, coin := some c })
        else pure (none, { s with started0 := true })
      | .query => (fcoin.onInput 0 .query).run s
    else match x with
      | .toss =>
        if s.started1 then pure (none, s)
        else if s.started0 && s.coin.isNone then do
          let c ← coinDraw; return (none, { s with started1 := true, coin := some c })
        else pure (none, { s with started1 := true })
      | .query => (fcoin.onInput 1 .query).run s
  onBackdoor := fcoin.onBackdoor

private noncomputable def coinGuessGameWith (coinDraw : ProbComp Bool) {AdvQ AdvR : Type}
    (A : FcoinAdversary AdvQ AdvR) (C : Finset (Fin 2)) (z : List Bool)
    (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR) (κ : ℕ) : Game :=
  (Machine.closeEval do
    let s ← ProbOracleComp.sample (execMachine (fcoinWith coinDraw).toProtocol A κ C).init
    (execMachine (fcoinWith coinDraw).toProtocol A κ C).runFrom (Z κ z) s).map
    fun ⟨g, _, sF⟩ => match sF.coin with
      | some c => decide (g = c && !sF.deliv0)
      | none => false

private def probeAdv :
    FcoinAdversary (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
      (RoutedNetR CoinTossOutput (Option CoinTossStatus)) := fun _ _ =>
  { State := Unit
    init := pure ()
    handle := fun q => StateT.lift do
      let _ ← queryNet (.inr .query)
      queryNet q }

private def sampleEnv :
    Environment 2 CoinTossInput CoinTossOutput (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
      (RoutedNetR CoinTossOutput (Option CoinTossStatus)) := fun _ _ => do
  let _ ← queryParty 0 .toss
  let _ ← queryAdv (.inl (1, .toss))
  let _ ← queryAdv (.inr .deliver0)
  let r ← queryParty 0 .query
  pure (match r with | some (.coin b) => b | _ => false)

private def postDelivEnv :
    Environment 2 CoinTossInput CoinTossOutput (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
      (RoutedNetR CoinTossOutput (Option CoinTossStatus)) := fun _ _ => do
  let _ ← queryParty 0 .toss
  let _ ← queryAdv (.inl (1, .toss))
  let _ ← queryAdv (.inr .deliver0)
  let _ ← queryParty 0 .query
  pure true

private def corrupt0GuessAttack :
    Environment 2 CoinTossInput CoinTossOutput (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
      (RoutedNetR CoinTossOutput (Option CoinTossStatus)) := fun _ _ => do
  let _ ← queryAdv (.inl (0, .toss))
  let _ ← queryParty 1 .toss
  let r ← queryAdv (.inr .query)
  pure (match r with | .inr (some st) => st.coin.getD false | _ => false)

private def ucState (coinDraw : ProbComp Bool) {AdvQ AdvR : Type} (A : FcoinAdversary AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2)) (a : (A κ C).State) (s : CoinTossState) :
    (execMachine (fcoinWith coinDraw).toProtocol A κ C).State :=
  (a, s)

private theorem eval_fcoinWith_init {AdvQ AdvR : Type} (coinDraw : ProbComp Bool)
    (A : FcoinAdversary AdvQ AdvR) (κ : ℕ) (C : Finset (Fin 2))
    (a : (A κ C).State) (hA : (A κ C).init = pure a) :
    (execMachine (fcoinWith coinDraw).toProtocol A κ C).init.eval =
      PMF.pure (ucState coinDraw A κ C a
        { corrupt0 := decide ((0 : Fin 2) ∈ C), corrupt1 := decide ((1 : Fin 2) ∈ C) }) := by
  dsimp only [execMachine, Machine.comp, corruptRouter, fcoinWith, fcoin,
    IdealFunctionality.toProtocol, liftAdversary, Machine.liftRight, ucState]
  rw [hA]
  uc_norm

private theorem fcoinWith_toss0_run {AdvQ AdvR : Type} (coinDraw : ProbComp Bool)
    (A : FcoinAdversary AdvQ AdvR) (κ : ℕ) (a : (A κ ({1} : Finset (Fin 2))).State) :
    ((execMachine (fcoinWith coinDraw).toProtocol A κ ({1} : Finset (Fin 2))).handle
        (.inl (0, .toss))).run
        (ucState coinDraw A κ {1} a { corrupt0 := false, corrupt1 := true }) =
      pure (none, ucState coinDraw A κ {1} a
        { corrupt0 := false, corrupt1 := true, started0 := true }) := by
  rw [execMachine_handle_inl_of_notMem _ _ _ _ (by decide)]
  dsimp only [IdealFunctionality.toProtocol, fcoinWith, fcoin, StateT.run, StateT.pure, ucState]
  uc_norm

private theorem fcoinWith_probe_toss1_run (coinDraw : ProbComp Bool) (κ : ℕ) :
    Machine.closeEval
        (((execMachine (fcoinWith coinDraw).toProtocol probeAdv κ ({1} : Finset (Fin 2))).handle
            (.inr (.inl (1, .toss)))).run
          (ucState coinDraw probeAdv κ {1} ()
            { corrupt0 := false, corrupt1 := true, started0 := true })) =
      coinDraw.eval.map fun c =>
        (.inl none, ucState coinDraw probeAdv κ {1} ()
          { corrupt0 := false, corrupt1 := true, started0 := true, started1 := true,
            coin := some c }) := by
  rw [execMachine_handle_inr]
  dsimp only [probeAdv, liftAdversary, Machine.liftRight, ucState]
  uc_norm
  dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fcoinWith, fcoin]
  simp only [show (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) by decide, show (1 : Fin 2) ≠ 0 by decide,
    ↓reduceIte, StateT.run_map]
  dsimp only [StateT.run]
  uc_norm [Option.isNone_none, Bool.false_eq_true, Bool.true_and, ↓reduceIte, PMF.bind_pure_comp]

private theorem fcoinWith_query0_run {AdvQ AdvR : Type} (coinDraw : ProbComp Bool)
    (A : FcoinAdversary AdvQ AdvR) (κ : ℕ) (a : (A κ ({1} : Finset (Fin 2))).State)
    (c : Bool) :
    ((execMachine (fcoinWith coinDraw).toProtocol A κ ({1} : Finset (Fin 2))).handle
        (.inl (0, .query))).run
        (ucState coinDraw A κ {1} a
          { corrupt0 := false, corrupt1 := true, started0 := true, started1 := true,
            coin := some c, deliv0 := true }) =
      pure (some (.coin c), ucState coinDraw A κ {1} a
        { corrupt0 := false, corrupt1 := true, started0 := true, started1 := true,
          coin := some c, deliv0 := true }) := by
  rw [execMachine_handle_inl_of_notMem _ _ _ _ (by decide)]
  dsimp only [IdealFunctionality.toProtocol, fcoinWith, fcoin, StateT.run, StateT.pure, ucState]
  simp

private theorem execMachine_probeAdv_deliver0 (coinDraw : ProbComp Bool) (κ : ℕ) (c : Bool) :
    ((execMachine (fcoinWith coinDraw).toProtocol probeAdv κ ({1} : Finset (Fin 2))).handle
        (.inr (.inr .deliver0))).run
        (ucState coinDraw probeAdv κ {1} ()
          { corrupt0 := false, corrupt1 := true, started0 := true, started1 := true,
            coin := some c }) =
      pure (.inr none, ucState coinDraw probeAdv κ {1} ()
        { corrupt0 := false, corrupt1 := true, started0 := true, started1 := true,
          coin := some c, deliv0 := true }) := by
  rw [execMachine_handle_inr]
  dsimp only [probeAdv, liftAdversary, Machine.liftRight, ucState]
  uc_norm

private theorem eval_fcoinWith_probeAdv_runFrom (coinDraw : ProbComp Bool) (κ : ℕ)
    (ret : Option CoinTossOutput → Bool) :
    Machine.closeEval
        ((execMachine (fcoinWith coinDraw).toProtocol probeAdv κ ({1} : Finset (Fin 2))).runFrom
          (do
            let _ ← queryParty 0 .toss
            let _ ← queryAdv (.inl (1, .toss))
            let _ ← queryAdv (.inr .deliver0)
            let r ← queryParty 0 .query
            pure (ret r))
          (ucState coinDraw probeAdv κ {1} () { corrupt0 := false, corrupt1 := true })) =
      coinDraw.eval.map fun c =>
        (ret (some (.coin c)),
          ucState coinDraw probeAdv κ {1} ()
            { corrupt0 := false, corrupt1 := true, started0 := true, started1 := true,
              coin := some c, deliv0 := true }) := by
  dsimp only [queryParty, queryAdv]
  rw [Machine.runFrom_query_bind_of_pure _ (fcoinWith_toss0_run coinDraw probeAdv κ ()),
    Machine.closeEval_runFrom_query_bind, fcoinWith_probe_toss1_run coinDraw κ, PMF.bind_map]
  refine congrArg (PMF.bind coinDraw.eval) (funext fun c => ?_)
  rw [Function.comp_apply,
    Machine.runFrom_query_bind_of_pure _ (execMachine_probeAdv_deliver0 coinDraw κ c),
    Machine.runFrom_query_bind_of_pure _ (fcoinWith_query0_run coinDraw probeAdv κ () c),
    Machine.runFrom_pure, Machine.closeEval_pure]
  rfl

private theorem succProbability_corrupt0GuessAttack_eq_one (κ : ℕ) (z : List Bool) :
    Game.succProbability
        (coinGuessGame (dummyAdversary 2 _ _) {0} z corrupt0GuessAttack κ) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  change coinGuessGameWith unifBool (dummyAdversary 2 _ _) {0} z corrupt0GuessAttack κ =
    PMF.pure true
  let A := dummyAdversary 2 (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
    (RoutedNetR CoinTossOutput (Option CoinTossStatus))
  let a : (A κ ({0} : Finset (Fin 2))).State := (.unit : PUnit)
  have hinit :
      (execMachine (fcoinWith unifBool).toProtocol A κ ({0} : Finset (Fin 2))).init.eval =
        PMF.pure (ucState unifBool A κ {0} a { corrupt0 := true, corrupt1 := false }) := by
    have h0 := eval_fcoinWith_init unifBool A κ {0} a rfl
    simpa only [show decide ((0 : Fin 2) ∈ ({0} : Finset (Fin 2))) = true by decide,
      show decide ((1 : Fin 2) ∈ ({0} : Finset (Fin 2))) = false by decide] using h0
  have hs1 :
      ((execMachine (fcoinWith unifBool).toProtocol A κ ({0} : Finset (Fin 2))).handle
          (.inr (.inl (0, .toss)))).run
          (ucState unifBool A κ {0} a { corrupt0 := true, corrupt1 := false }) =
        pure (.inl none, ucState unifBool A κ {0} a
          { corrupt0 := true, corrupt1 := false, started0 := true }) := by
    rw [execMachine_handle_inr]
    dsimp only [A, dummyAdversary, liftAdversary, Machine.id, ucState]
    uc_norm
  have hs2 :
      Machine.closeEval
          (((execMachine (fcoinWith unifBool).toProtocol A κ ({0} : Finset (Fin 2))).handle
              (.inl (1, .toss))).run
            (ucState unifBool A κ {0} a
              { corrupt0 := true, corrupt1 := false, started0 := true })) =
        unifBool.eval.map fun c =>
          (none, ucState unifBool A κ {0} a
            { corrupt0 := true, corrupt1 := false, started0 := true, started1 := true,
              coin := some c }) := by
    rw [execMachine_handle_inl_of_notMem _ _ _ _ (by decide), Machine.closeEval_map]
    dsimp only [IdealFunctionality.toProtocol, fcoinWith, fcoin, StateT.run, StateT.pure, ucState]
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      Option.isNone_none, Bool.false_eq_true, Bool.true_and]
    uc_norm [PMF.bind_pure_comp]
  dsimp only [coinGuessGameWith, corrupt0GuessAttack, queryParty, queryAdv]
  rw [Machine.closeEval_bind, Machine.closeEval_sample, hinit, PMF.pure_bind,
    Machine.runFrom_query_bind_of_pure _ hs1, Machine.closeEval_runFrom_query_bind, hs2,
    PMF.bind_map, PMF.map_bind, ← PMF.bind_const unifBool.eval (PMF.pure true)]
  refine congrArg (PMF.bind unifBool.eval) (funext fun c => ?_)
  have hq0 :
      ((execMachine (fcoinWith unifBool).toProtocol A κ ({0} : Finset (Fin 2))).handle
          (.inr (.inr .query))).run
          (ucState unifBool A κ {0} a
            { corrupt0 := true, corrupt1 := false, started0 := true, started1 := true,
              coin := some c }) =
        pure (.inr (some ⟨true, true, some c⟩), ucState unifBool A κ {0} a
          { corrupt0 := true, corrupt1 := false, started0 := true, started1 := true,
            coin := some c }) := by
    rw [execMachine_handle_inr]
    dsimp only [A, dummyAdversary, liftAdversary, Machine.id, ucState]
    uc_norm
  rw [Function.comp_apply, Machine.runFrom_query_bind_of_pure _ hq0, Machine.runFrom_pure,
    Machine.closeEval_pure, PMF.pure_map]
  simp [ucState]

/-- `{1}`-corrupt non-dummy execution and post-delivery boundary: `probeAdv` with `sampleEnv`
recovers the fair coin (`succProbability = 1 / 2`), whereas `postDelivEnv` wins `coinGuessGame`
with probability `0` (`deliv0 = true`). -/
example (κ : ℕ) (z : List Bool) :
    (exec fcoin.toProtocol probeAdv {1} sampleEnv κ z).eval = unifBool.eval ∧
      Game.succProbability (exec fcoin.toProtocol probeAdv {1} sampleEnv κ z).eval = 1 / 2 ∧
      coinGuessGame probeAdv {1} z postDelivEnv κ = PMF.pure false := by
  have hfcoin : fcoinWith unifBool = fcoin := rfl
  have heval : (exec fcoin.toProtocol probeAdv {1} sampleEnv κ z).eval = unifBool.eval := by
    rw [← hfcoin, exec, Machine.eval_run_eq_bind_closeEval,
      eval_fcoinWith_init unifBool probeAdv κ {1} () rfl]
    simp only [show decide ((0 : Fin 2) ∈ ({1} : Finset (Fin 2))) = false by decide,
      show decide ((1 : Fin 2) ∈ ({1} : Finset (Fin 2))) = true by decide, PMF.pure_bind]
    dsimp only [sampleEnv]
    rw [eval_fcoinWith_probeAdv_runFrom unifBool κ _, PMF.map_comp]
    exact PMF.map_id _
  have hPost : coinGuessGame probeAdv {1} z postDelivEnv κ = PMF.pure false := by
    change coinGuessGameWith unifBool probeAdv {1} z postDelivEnv κ = PMF.pure false
    dsimp only [coinGuessGameWith, postDelivEnv, queryParty, queryAdv]
    have hinit := eval_fcoinWith_init unifBool probeAdv κ {1} () rfl
    simp only [show decide ((0 : Fin 2) ∈ ({1} : Finset (Fin 2))) = false by decide,
      show decide ((1 : Fin 2) ∈ ({1} : Finset (Fin 2))) = true by decide] at hinit
    rw [Machine.closeEval_bind, Machine.closeEval_sample, hinit, PMF.pure_bind,
      eval_fcoinWith_probeAdv_runFrom unifBool κ (fun _ => true), PMF.map_comp]
    dsimp only [Function.comp_def, ucState]
    simp only [Bool.not_true, Bool.and_false]
    exact PMF.map_const _ false
  refine ⟨heval, ?_, hPost⟩
  rw [Game.succProbability_eq_iff_apply_true_eq, heval, eval_unifBool_apply]
  norm_num

/-- Tightness at `1 / 2` and necessity of `(0 : Fin 2) ∉ C`: for every `b`, `coinGuessAttack b`
achieves exact `1 / 2` on honest `fcoin`, `{1}`-corrupt `probeAdv` also attains `≤ 1 / 2` (and in
fact `= 1 / 2` on a pre-delivery guess), while corrupting committer `0` lets `corrupt0GuessAttack`
succeed with probability `1 > 1 / 2`. -/
example (κ : ℕ) (z : List Bool) (b : Bool) :
    let preDelivProbeEnv :
        Environment 2 CoinTossInput CoinTossOutput (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
          (RoutedNetR CoinTossOutput (Option CoinTossStatus)) := fun _ _ => do
      let _ ← queryParty 0 .toss
      let _ ← queryAdv (.inl (1, .toss))
      pure b
    Game.succProbability
          (coinGuessGame (dummyAdversary 2 _ _) ∅ z (coinGuessAttack b) κ) = 1 / 2 ∧
      Game.succProbability (coinGuessGame probeAdv {1} z preDelivProbeEnv κ) ≤ 1 / 2 ∧
      (1 / 2 : ℝ≥0) <
        Game.succProbability (coinGuessGame (dummyAdversary 2 _ _) {0} z corrupt0GuessAttack κ) ∧
      Game.succProbability
          (coinGuessGame (dummyAdversary 2 _ _) {0} z corrupt0GuessAttack κ) = 1 := by
  intro preDelivProbeEnv
  refine ⟨succProbability_coinGuessAttack_eq_half b κ z,
    succProbability_coinGuessGame_le_half probeAdv (by decide) z preDelivProbeEnv κ,
    ?_, succProbability_corrupt0GuessAttack_eq_one κ z⟩
  rw [succProbability_corrupt0GuessAttack_eq_one]
  norm_num

/-- Biased-coin counterexample (`fcoinWith (pure b)`): replacing fair `unifBool` with a constant
coin lets `coinGuessAttack b` win with probability `1 > 1 / 2` before delivery. -/
example (b : Bool) (κ : ℕ) (z : List Bool) :
    Game.succProbability
        (coinGuessGameWith (pure b) (dummyAdversary 2 _ _) ∅ z (coinGuessAttack b) κ) = 1 ∧
      (1 / 2 : ℝ≥0) <
        Game.succProbability
          (coinGuessGameWith (pure b) (dummyAdversary 2 _ _) ∅ z (coinGuessAttack b) κ) := by
  let M := execMachine (fcoinWith (pure b)).toProtocol (dummyAdversary 2 _ _) κ ∅
  let s0 : CoinTossState := { corrupt0 := false, corrupt1 := false }
  let s1 : CoinTossState := { s0 with started0 := true }
  let s0M : M.State := ((), s0)
  let s1M : M.State := ((), s1)
  have hinit : M.init = pure s0M := by
    dsimp only [M, execMachine, Machine.comp, corruptRouter, fcoinWith, fcoin,
      IdealFunctionality.toProtocol, dummyAdversary, liftAdversary, s0M]
    simp only [Finset.notMem_empty, decide_false, pure_bind]; rfl
  have hs1 : (M.handle (.inl (0, .toss))).run s0M = pure (none, s1M) := by
    have hstep := execMachine_handle_inl_of_notMem (fcoinWith (pure b)).toProtocol
      (dummyAdversary 2 _ _) κ ∅ (i := (0 : Fin 2)) (Finset.notMem_empty _) .toss s0M
    rw [hstep]
    uc_norm [IdealFunctionality.toProtocol, fcoinWith, fcoin, StateT.run, s0M, s1M, s0, s1]
  have hs2 :
      (M.handle (.inl (1, .toss))).run s1M =
        pure (none, ((), { s1 with started1 := true, coin := some b })) := by
    have hstep := execMachine_handle_inl_of_notMem (fcoinWith (pure b)).toProtocol
      (dummyAdversary 2 _ _) κ ∅ (i := (1 : Fin 2)) (Finset.notMem_empty _) .toss s1M
    rw [hstep]
    dsimp only [IdealFunctionality.toProtocol, fcoinWith, fcoin, StateT.run, s1M, s0, s1]
    simp only [show (1 : Fin 2) ≠ 0 by decide, Option.isNone_none, ↓reduceIte,
      Bool.false_eq_true, Bool.true_and, pure_bind]
    rfl
  have hprob :
      Game.succProbability
          (coinGuessGameWith (pure b) (dummyAdversary 2 _ _) ∅ z (coinGuessAttack b) κ) = 1 := by
    rw [Game.succProbability_eq_one_iff]
    change (Machine.closeEval do
      let s ← ProbOracleComp.sample M.init
      M.runFrom (coinGuessAttack b κ z) s).map
      (fun ⟨g, _, sF⟩ => match sF.coin with
        | some c => decide (g = c && !sF.deliv0)
        | none => false) = PMF.pure true
    dsimp only [coinGuessAttack]
    rw [Machine.closeEval_bind, hinit, Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_bind,
      Machine.runFrom_query_bind_of_pure M hs1, Machine.runFrom_query_bind_of_pure M hs2,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    simp [s1, s0]
  exact ⟨hprob, by rw [hprob]; norm_num⟩

end CslibFrontierTests.Crypto.UCCoinTossingConcrete

end ConcreteCoinTossing

/-!
## Concrete composition and end-to-end bounds for `CoinTossing/Concrete`

Exercises `CoinTossing/Concrete.lean` (`coinToss_compose_dummy_advantage_eq`,
`coinToss_roCommit_dummy_indistinguishableWithin`, `coinToss_roCommit_indistinguishableWithin`,
`coinToss_crsCommit_dummy_advantage_le`, `coinToss_crsCommit_advantage_le`, and
`coinToss_crsCommit_corrupt_indistinguishableWithin`) on concrete numerical security parameters
and boundary regimes (`< 1` vs `≥ 1`), with `0` new public exports.
-/

section ConcreteComposedCoinTossing

namespace CslibFrontierTests.Crypto.UCCoinTossingComposedConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal

private def saltBits128 : ℕ → ℕ := fun _ => 128

private def outBits256 : ℕ → ℕ := fun _ => 256

private def d23 : schnorrGroups.Desc :=
  ⟨23, 11, 2, by decide, by decide, by decide, by decide, by decide⟩

-- 1. End-to-end `ROCommitment -> CoinTossing`: `128`-bit salt / `256`-bit RO gives `< 1` concrete
-- error at `q = 2 ^ 30` (dummy adversary) and at `qA = 1, qZ = 2 ^ 29` (general adversary).
example :
    Game.IndistinguishableWithin
      (ucDummyGame (compose coinTossHybrid (roCommitProtocol saltBits128 outBits256)))
      (ucGame fcoin.toProtocol (coinTossComposedDummySim (roCommitSim saltBits128 outBits256)))
      (fun κ qZ test => ucWithinCalls κ qZ test ∧ qZ ≤ 2 ^ 30)
      (fun _ _ => 1 / (2 : ℝ≥0) ^ 95) ∧
    (1 / (2 : ℝ≥0) ^ 95 : ℝ≥0) < 1 := by
  refine ⟨?_, by rw [← NNReal.coe_lt_coe]; push_cast; norm_num⟩
  have h := coinToss_roCommit_dummy_indistinguishableWithin saltBits128 outBits256
    (fun κ qZ test => ucWithinCalls κ qZ test ∧ qZ ≤ 2 ^ 30) (fun _ qZ => qZ)
    (fun _ _ _ hw => hw.1)
  refine fun κ qZ test hw => (h κ qZ test hw).trans ?_
  unfold roCommitConcreteDummyError saltBits128 outBits256
  have hb : ucAbsorbBound qZ 3 ≤ 5 * 2 ^ 30 + 4 := by unfold ucAbsorbBound; omega
  refine max_le ?_ ?_
  · refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right hb 1))
      (by positivity)).trans ?_
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  · refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose 2 hb))
      (by positivity)).trans ?_
    rw [← NNReal.coe_le_coe]; push_cast; norm_num [Nat.choose_two_right]

example {AdvQ AdvR : Type}
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput
      (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (CoinTossNetR ⊕ RoutedNetR CommitmentOutput ROCommitFullNetR) AdvQ AdvR)
    (hA : ∀ κ C, (A κ C).IsBounded 1) :
    Game.IndistinguishableWithin
      (ucGame (compose coinTossHybrid (roCommitProtocol saltBits128 outBits256)) A)
      (ucGame fcoin.toProtocol
        (compSim (coinTossComposedDummySim (roCommitSim saltBits128 outBits256)) A))
      (fun κ qZ test => ucWithinCalls κ qZ test ∧ qZ ≤ 2 ^ 29)
      (fun _ _ => 1 / (2 : ℝ≥0) ^ 94) ∧
    (1 / (2 : ℝ≥0) ^ 94 : ℝ≥0) < 1 := by
  refine ⟨?_, by rw [← NNReal.coe_lt_coe]; push_cast; norm_num⟩
  have h := coinToss_roCommit_indistinguishableWithin saltBits128 outBits256 A (fun _ => 1) hA
    (fun κ qZ test => ucWithinCalls κ qZ test ∧ qZ ≤ 2 ^ 29) (fun _ qZ => qZ)
    (fun _ _ _ hw => hw.1)
  refine fun κ qZ test hw => (h κ qZ test hw).trans ?_
  unfold roCommitConcreteDummyError saltBits128 outBits256
  have hb : ucAbsorbBound (ucAbsorbBound qZ 1) 3 ≤ 15 * 2 ^ 29 + 14 := by
    unfold ucAbsorbBound; omega
  refine max_le ?_ ?_
  · refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right hb 1))
      (by positivity)).trans ?_
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  · refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose 2 hb))
      (by positivity)).trans ?_
    rw [← NNReal.coe_le_coe]; push_cast; norm_num [Nat.choose_two_right]

-- 2. Parameter-regime boundary on `roCommitConcreteDummyError _ _ _ (ucAbsorbBound 2 3)`:
-- `outBits = 8` keeps the error strictly below `1`, while `outBits = 6` exceeds `1`.
example (κ : ℕ) :
    roCommitConcreteDummyError (fun _ => 6) (fun _ => 8) κ (ucAbsorbBound 2 3) = 91 / 256 ∧
    roCommitConcreteDummyError (fun _ => 6) (fun _ => 8) κ (ucAbsorbBound 2 3) < 1 ∧
    (1 : ℝ≥0) < roCommitConcreteDummyError (fun _ => 6) (fun _ => 6) κ (ucAbsorbBound 2 3) := by
  unfold roCommitConcreteDummyError ucAbsorbBound
  rw [← NNReal.coe_inj, ← NNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
  push_cast
  norm_num [Nat.choose_two_right]

-- 3. End-to-end `CRSCommitment -> CoinTossing` on `d23` (`order = 11`): `C = {0, 1}` exact `0`,
-- `C = {0}` boundary (`< 1` at `κ = 1` vs `> 1` at `κ = 0`), and `dummy` / general `draw` bounds.
example {AdvQ AdvR : Type}
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput
      (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (CoinTossNetR ⊕ RoutedNetR CommitmentOutput CRSCommitFullNetR) AdvQ AdvR)
    (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR)
    (draw : Computational.Sampler) :
    Game.IndistinguishableWithin
      (ucGame (compose coinTossHybrid (crsCommitProtocol schnorrGroups (fun _ => d23))) A)
      (ucGame fcoin.toProtocol
        (compSim (coinTossComposedDummySim (crsCommitSim schnorrGroups (fun _ => d23))) A))
      (fun _ (_ : Unit) test => test.corrupted = {0, 1}) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin
      (ucGame (compose coinTossHybrid (crsCommitProtocol schnorrGroups (fun _ => d23))) A)
      (ucGame fcoin.toProtocol
        (compSim (coinTossComposedDummySim (crsCommitSim schnorrGroups (fun _ => d23))) A))
      (fun _ (_ : Unit) test => test.corrupted = {0})
      (fun κ _ => (11 : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ) ∧
    ((11 : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ 1 < 1) ∧
    ((1 : ℝ≥0) < (11 : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ 0) ∧
    Game.advantage
      (Computational.sampled
        (exec (compose coinTossHybrid (crsCommitProtocol schnorrGroups (fun _ => d23))) A {0} Z)
        draw 1)
      (Computational.sampled
        (exec fcoin.toProtocol
          (compSim (coinTossComposedDummySim (crsCommitSim schnorrGroups (fun _ => d23))) A) {0} Z)
        draw 1) ≤ (11 : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ 1 := by
  have h01 := coinToss_crsCommit_corrupt_indistinguishableWithin schnorrGroups (fun _ => d23) A
    {0, 1} (by decide) (fun _ (_ : Unit) test => test.corrupted = {0, 1}) (fun _ _ _ h => h)
  have h0 := coinToss_crsCommit_corrupt_indistinguishableWithin schnorrGroups (fun _ => d23) A
    {0} (by decide) (fun _ (_ : Unit) test => test.corrupted = {0}) (fun _ _ _ h => h)
  have hgen := coinToss_crsCommit_advantage_le schnorrGroups (fun _ => d23) A {0} Z draw 1
  simp only [show (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) by decide,
    show (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) by decide,
    show (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) by decide, ↓reduceIte] at h01 h0 hgen
  refine ⟨h01, h0, ?_, ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe]; push_cast; norm_num
  · rw [← NNReal.coe_lt_coe]; push_cast; norm_num
  · simpa [schnorrGroups, d23] using hgen

-- 4. Pointwise advantage equality and dummy-adversary `d23` bound on a concrete `draw`.
example (Z : Environment 2 CoinTossInput CoinTossOutput
      (RoutedNetQ 2 CoinTossInput (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ))
      (RoutedNetR CoinTossOutput (CoinTossNetR ⊕ RoutedNetR CommitmentOutput CRSCommitFullNetR)))
    (κ : ℕ) :
    advantage (compose coinTossHybrid (crsCommitProtocol schnorrGroups (fun _ => d23)))
      fcoin.toProtocol (dummyAdversary 2 _ _)
      (coinTossComposedDummySim (crsCommitSim schnorrGroups (fun _ => d23))) {0} Z κ [] =
      advantage (crsCommitProtocol schnorrGroups (fun _ => d23)) fcom.toProtocol
        (dummyAdversary 2 _ _) (crsCommitSim schnorrGroups (fun _ => d23)) {0}
        (absorbHybrid {0} coinTossHybrid Z) κ [] ∧
    Game.advantage
      (Computational.sampled
        (exec (compose coinTossHybrid (crsCommitProtocol schnorrGroups (fun _ => d23)))
          (dummyAdversary 2 _ _) {0} Z) (fun n => (ProbComp.unifFin n).map fun x => [x.val = 0]) 2)
      (Computational.sampled
        (exec fcoin.toProtocol
          (coinTossComposedDummySim (crsCommitSim schnorrGroups (fun _ => d23))) {0} Z)
        (fun n => (ProbComp.unifFin n).map fun x => [x.val = 0]) 2) ≤
      (11 : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ 2 := by
  have heq := coinToss_compose_dummy_advantage_eq (crsCommitProtocol schnorrGroups (fun _ => d23))
    (crsCommitSim schnorrGroups (fun _ => d23)) {0} Z κ []
  have hle := coinToss_crsCommit_dummy_advantage_le schnorrGroups (fun _ => d23) {0} Z
    (fun n => (ProbComp.unifFin n).map fun x => [x.val = 0]) 2
  simp only [show (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) by decide,
    show (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) by decide, ↓reduceIte] at hle
  exact ⟨heq, by simpa [schnorrGroups, d23] using hle⟩

end CslibFrontierTests.Crypto.UCCoinTossingComposedConcrete

end ConcreteComposedCoinTossing
