/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.HDWallet
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.RealizePPT

/-!
# Tests and External `module` Client for Additive HD Key Derivation

Executable `decide` checks, negative boundary witnesses, exact concrete `ZMod 7` random-oracle
probability evaluations, and temporary external `module` usability client checks (without
`import all`) exercising the composite-order `HardenedROM` and `MultiChildPRF` public interfaces in
`CslibFrontier.Crypto.Protocols.HDWallet`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.HDWallet

open Cslib Probability Cslib.Crypto.Protocols.HDWallet
open scoped NNReal

private def sampleTweak (pk : ZMod 7) (cc : ℕ) (i : ℕ) : TweakOut 7 ℕ :=
  ⟨pk + (cc : ZMod 7) + (i : ZMod 7) + 1, cc + i + 1⟩

private def sampleHardTweak (sk : ZMod 7) (cc : ℕ) (i : ℕ) : TweakOut 7 ℕ :=
  ⟨sk * 2 + (cc : ZMod 7) + (i : ZMod 7) + 3, cc * 3 + i + 7⟩

private def rootXprv : ExtPrivKey 7 ℕ := ⟨4, 10⟩
private def gen7 : ZMod 7 := 3

/-- Executable `decide` check for concrete mixed-path chain-code derivation. -/
example :
    (deriveMixedPath gen7 sampleTweak sampleHardTweak rootXprv
      [.normal 1, .hardened 2, .normal 4]).chainCode = 50 := by
  decide

/-- Negative boundaries: wrong chain code, wrong index, degenerate `g = 0` collision, composite
`ZMod 6` subgroup collapse, and unhardened suffix recovery after a mixed prefix (`midXprv ≠
rootXprv`). -/
example :
    recoverParentXprv sampleTweak ⟨(toExtPubKey gen7 rootXprv).pk, 99⟩ 2
          (ckdPriv gen7 sampleTweak rootXprv 2).sk ≠ rootXprv ∧
      recoverParentXprv sampleTweak (toExtPubKey gen7 rootXprv) 3
          (ckdPriv gen7 sampleTweak rootXprv 2).sk ≠ rootXprv ∧
      (toExtPubKey (q := 7) (0 : ZMod 7) ⟨1, 10⟩ = toExtPubKey (q := 7) (0 : ZMod 7) ⟨5, 10⟩ ∧
        (⟨1, 10⟩ : ExtPrivKey 7 ℕ) ≠ ⟨5, 10⟩) ∧
      (toExtPubKey (q := 6) (3 : ZMod 6) ⟨1, 5⟩ = toExtPubKey (q := 6) (3 : ZMod 6) ⟨3, 5⟩ ∧
        (⟨1, 5⟩ : ExtPrivKey 6 ℕ) ≠ ⟨3, 5⟩) ∧
      (let midXprv := deriveMixedPath gen7 sampleTweak sampleHardTweak rootXprv
          [.normal 1, .hardened 2]
        let fullPath := [.normal 1, .hardened 2, .normal 4]
        recoverRootXprv gen7 sampleTweak (toExtPubKey gen7 midXprv) [4]
            (deriveMixedPath gen7 sampleTweak sampleHardTweak rootXprv fullPath).sk = midXprv ∧
          midXprv ≠ rootXprv) := by
  simp only [ne_eq, ExtPrivKey.ext_iff, ExtPubKey.ext_iff]
  decide

/-- Negative boundary for raw concatenation vs self-delimiting padding: raw concatenation collides
(`[true] ++ [false, true] = [true, false] ++ [true]`), while `hdPRFInput` keeps them distinct. -/
example :
    [true] ++ [false, true] = [true, false] ++ [true] ∧
      hdPRFInput 3 [true] [false, true] ≠ hdPRFInput 3 [true, false] [true] ∧
      (hdPRFInput 3 [true, false] [true]).length = 8 := by
  decide

/-- Exact concrete probability evaluation over `ZMod 7` for `hardenedPredictGame` and
`hardenedPredictHitGame`: a querying adversary achieves `predict = 1` and `hit = 1`. -/
example :
    let xprv7 : ExtPrivKey 7 Unit := ⟨4, ()⟩
    let adv1 : ExtPubKey (ZMod 7) Unit → ZMod 7 →
        ProbOracleComp (fun _ : HardQuery 7 Unit (ZMod 7) => TweakOut 7 Unit) (ZMod 7) :=
      fun xpub idx => do
        let out ← ProbOracleComp.query ⟨4, (), idx⟩
        return xpub.pk + out.delta • gen7
    Crypto.Game.succProbability (ProbComp.eval (hardenedPredictGame gen7 xprv7 1 adv1)) = 1 ∧
    Crypto.Game.succProbability (ProbComp.eval (hardenedPredictHitGame gen7 xprv7 1 adv1)) = 1 := by
  classical
  intro xprv7 adv1
  refine ⟨?_, ?_⟩
  · have hev : ProbComp.eval (hardenedPredictGame gen7 xprv7 1 adv1) = PMF.pure true := by
      simp only [hardenedPredictGame, adv1, xprv7, toExtPubKey, ckdPrivHardened,
        ProbOracleComp.runLog, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
        ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure]
      simp only [StateT.run, map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
        add_smul, decide_true, PMF.bind_const]
    exact Crypto.Game.succProbability_eq_one_iff.mpr hev
  · have hev : ProbComp.eval (hardenedPredictHitGame gen7 xprv7 1 adv1) = PMF.pure true := by
      simp only [hardenedPredictHitGame, adv1, xprv7,
        ProbOracleComp.runLog, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
        ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure]
      simp only [StateT.run, map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
        List.nil_append, List.map_cons, List.mem_cons, true_or, decide_true, PMF.bind_const]
    exact Crypto.Game.succProbability_eq_one_iff.mpr hev

/-- Exact concrete hit-event evaluation over `ZMod 7` for `hardenedSiblingPredictHitGame`: a
non-querying adversary achieves `hit = 0`. -/
example :
    let xprv7 : ExtPrivKey 7 Unit := ⟨4, ()⟩
    let adv2 : ExtPubKey (ZMod 7) Unit → ZMod 7 → ZMod 7 → ExtPrivKey 7 Unit →
        ProbOracleComp (fun _ : HardQuery 7 Unit (ZMod 7) => TweakOut 7 Unit) (ZMod 7) :=
      fun xpub _ _ _ => pure xpub.pk
    Crypto.Game.succProbability
        (ProbComp.eval (hardenedSiblingPredictHitGame gen7 xprv7 0 1 adv2)) = 0 := by
  classical
  intro xprv7 adv2
  refine Crypto.Game.succProbability_eq_zero_iff.mpr ?_
  simp only [hardenedSiblingPredictHitGame, adv2, xprv7,
    ProbOracleComp.runLog, ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind, List.map_nil, List.not_mem_nil, decide_false, PMF.bind_const]

/-- Exact concrete probability evaluation over `ZMod 7` for `hardenedSiblingPredictGame`: a
non-querying adversary achieves `predict = 1 / 7`, matching the `hit + 1 / q` bound with
equality. -/
example :
    let xprv7 : ExtPrivKey 7 Unit := ⟨4, ()⟩
    let adv2 : ExtPubKey (ZMod 7) Unit → ZMod 7 → ZMod 7 → ExtPrivKey 7 Unit →
        ProbOracleComp (fun _ : HardQuery 7 Unit (ZMod 7) => TweakOut 7 Unit) (ZMod 7) :=
      fun xpub _ _ _ => pure xpub.pk
    Crypto.Game.succProbability
        (ProbComp.eval (hardenedSiblingPredictGame gen7 xprv7 0 1 adv2)) = 1 / 7 := by
  classical
  intro xprv7 adv2
  have hiff (v : TweakOut 7 Unit) :
      ((4 : ZMod 7) • gen7 = (4 + v.delta) • gen7) ↔ v = ⟨0, ()⟩ := by
    rcases v with ⟨d, ⟨⟩⟩
    simp only [TweakOut.mk.injEq, and_true]
    revert d
    decide
  rw [Crypto.Game.succProbability_eq_iff_apply_true_eq]
  have hsub : ProbComp.eval (hardenedSiblingPredictGame gen7 xprv7 0 1 adv2) =
      (PMF.uniformOfFintype (TweakOut 7 Unit)).bind fun v => PMF.pure (decide (v = ⟨0, ()⟩)) := by
    rw [← PMF.uniformOfFintype_pi_map_eval
        (π := fun _ : HardQuery 7 Unit (ZMod 7) => TweakOut 7 Unit) ⟨4, (), 1⟩, PMF.bind_map]
    simp only [hardenedSiblingPredictGame, adv2, xprv7, toExtPubKey, ckdPrivHardened,
      ProbOracleComp.runLog, ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind, Function.comp_def]
    refine congrArg₂ PMF.bind
      (congrArg₂ (@PMF.uniformOfFintype _) (Subsingleton.elim _ _) (Subsingleton.elim _ _))
      (funext fun H => congrArg PMF.pure (decide_eq_decide.mpr (hiff (H ⟨4, (), 1⟩))))
  have hcard : Fintype.card (TweakOut 7 Unit) = 7 := by decide
  rw [hsub, PMF.bind_pure_decide_eq_apply_true', PMF.uniformOfFintype_apply, hcard]
  simp [one_div]

/-- External `module` usability client for composite-order hardened ROM bounds (`ZMod 6` with
generator `1`, which does not satisfy `Fact (Nat.Prime 6)`): a non-querying adversary succeeds
with probability at most `1 / 6`. -/
example :
    let xprv6 : ExtPrivKey 6 Unit := ⟨2, ()⟩
    let adv0 : ExtPubKey (ZMod 6) Unit → ZMod 6 →
        ProbOracleComp (fun _ : HardQuery 6 Unit (ZMod 6) => TweakOut 6 Unit) (ZMod 6) :=
      fun xpub _ => pure xpub.pk
    Crypto.Game.succProbability (ProbComp.eval (hardenedPredictGame (1 : ZMod 6) xprv6 1 adv0)) ≤
      1 / 6 := by
  classical
  intro xprv6 adv0
  have hhit : Crypto.Game.succProbability
      (ProbComp.eval (hardenedPredictHitGame (1 : ZMod 6) xprv6 1 adv0)) = 0 := by
    refine Crypto.Game.succProbability_eq_zero_iff.mpr ?_
    simp only [hardenedPredictHitGame, adv0, xprv6, ProbOracleComp.runLog,
      ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, List.map_nil, List.not_mem_nil, decide_false, PMF.bind_const]
  have hbound := succProbability_hardenedPredict_le_hit (1 : ZMod 6)
    (fun a b h => by simpa using h) xprv6 1 adv0
  simpa only [hhit, zero_add, Nat.cast_ofNat] using hbound

/-- External `module` usability client exercising the public `MultiChildPRF` surface without
`import all`: certifies `IsOraclePPT` for the non-exposed reduction `hdToPRFDistinguisher` via
`isOraclePPT_hdToPRFDistinguisher` and applies `advantage_hdMultiChild_le` in `ℝ≥0` to a concrete
zero-length family (`0 ≤ n + n` strictly exercising the weakened `≤` length hypothesis). -/
example (F : Crypto.PrimeOrderGroupFamily) (desc : ℕ → F.Desc) (bound : ℕ → ℕ)
    (hdesc : Turing.MultiTapeTM.ComputableInPolyTime desc
      Turing.MultiTapeTM.encUnary F.encDesc)
    (hbound_pt : Turing.MultiTapeTM.ComputableInPolyTime bound
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
    (n : ℕ) (hbound : ∀ x : F.Carrier (desc n), (F.encode (desc n) x).length ≤ bound n) :
    let indices : ∀ _ : ℕ, Fin 1 ↪ BitString 1 :=
      fun _ => ⟨fun _ _ => false, fun i j _ => Subsingleton.elim i j⟩
    let A : Crypto.Distinguisher := fun _ w => pure (w.headD false)
    let family : List Bool → List Bool → List Bool := fun _ _ => []
    IsOraclePPT Turing.MultiTapeTM.encBool
        (hdToPRFDistinguisher F desc bound id id (fun _ => 1) (fun _ => 1) indices A) ∧
      Crypto.Game.advantage
        (Crypto.distinguishingGame
          (hdRealChildren F desc bound id (fun _ => 1) (fun _ => 1) family indices n) (A n))
        (Crypto.distinguishingGame (hdIdealChildren F desc id (fun _ => 1) n) (A n)) ≤
        Crypto.Game.advantage
          (ProbComp.eval (Crypto.prfRealGame (fun m => (2 * bound m + 1) + 1) family
            (hdToPRFDistinguisher F desc bound id id (fun _ => 1) (fun _ => 1) indices A) n))
          (ProbComp.eval (Crypto.prfIdealGame (fun m => (2 * bound m + 1) + 1)
            (fun m => m + m)
            (hdToPRFDistinguisher F desc bound id id (fun _ => 1) (fun _ => 1) indices A) n)) +
        (1 : ℝ≥0) * ((F.order (desc n) : ℝ≥0) / 2 ^ n) := by
  intro indices A family
  have hidx_pt : Turing.MultiTapeTM.ComputableInPolyTime
      (fun m => List.ofFn fun i : Fin 1 => List.ofFn (indices m i))
      Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) := by
    have hconst : (fun m : ℕ => List.ofFn fun i : Fin 1 => List.ofFn (indices m i)) =
        fun _ => [[false]] := by
      funext m
      decide
    rw [hconst]
    realize_ppt
  have hA : IsPPT Turing.MultiTapeTM.encBool A := by
    unfold A
    realize_ppt
  refine ⟨isOraclePPT_hdToPRFDistinguisher F desc bound id id (fun _ => 1) (fun _ => 1) indices A
      hdesc hbound_pt (by realize_ppt) (by realize_ppt) hidx_pt hA, ?_⟩
  simpa only [Nat.cast_one, id_eq] using
    advantage_hdMultiChild_le F desc bound id id (fun _ => 1) (fun _ => 1) family indices A n
      hbound fun _ _ _ _ => Nat.zero_le _

end CslibFrontierTests.Crypto.HDWallet
