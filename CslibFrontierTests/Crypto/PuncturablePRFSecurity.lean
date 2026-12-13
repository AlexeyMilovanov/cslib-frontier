/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Computational.PuncturablePRF.Security
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Crypto.Primitives.PuncturablePRF
import Mathlib.Data.Fin.VecNotation

set_option linter.privateModule false

/-!
# Checked Tests for Finite and Word-Level GGM Puncturable PRFs and Selective Security

Exercises `CslibFrontier.Crypto.Primitives.PuncturablePRF` (absorbed from `PuncturablePRF`),
`CslibFrontier.Crypto.Computational.PuncturablePRF.Scheme`, and
`CslibFrontier.Crypto.Computational.PuncturablePRF.Security` as a client:

1. **Finite depth-`3` and word-level depth-`2` puncturing & boundaries:** concrete depth-`3`
   `toyPRG3` puncturing (`ggmPuncture`, `ggmEvalPunc`) and localized co-path subtree corruption,
   plus depth-`2` `toyBitPRG` checks via `decide`, length-mismatch / malformed-copath rejection
   boundaries, and surplus-output truncation invariance.
2. **Encoding separation & out-of-domain stage-1 guard:** concrete `encPuncturedKeyWord` /
   `encPuncturedChallenge` separation checks, and `badLenAdversary` choosing `x*` of length
   `≠ inLen n` yielding `0` advantage in `pprfSelectiveRealGame` vs. `pprfSelectiveIdealGame`.
3. **Negative non-vacuity (`zeroDoubler`, `zeroStretcher`):** the constant-zero doubler
   `seed ↦ replicate (2 * seed.length) false` achieves advantage `≥ 1 / 2` for all `n ≥ 1`
   against `zeroTargetAdversary`, refuting `GGM.SelectivePuncturedSecure zeroDoubler id` and
   `ComputationallyIndistinguishable`, and witnessing nonzero `pprfHopDistinguisher` advantage.
   The strict-stretch constant-zero generator `zeroStretcher`
   (`seed ↦ replicate (2 * seed.length + 1) false`) satisfies all structural fields of
   `PseudorandomGenerator` (`polyTime`, `length_eq`, and `stretch` including `0 < 2 * 0 + 1`)
   and truncates to `zeroDoubler`, genuinely refuting
   `PseudorandomGenerator zeroStretcher (fun n => 2 * n + 1)` via
   `PseudorandomGenerator.ggmSelectivePuncturedSecure`.
4. **Co-path boundary and negative non-vacuity:** `pprfCopathRealGame` and `pprfCopathIdealGame`
   (Claim B.2 of Ghoshal, Zhou, Shi and Peng) both output `false` at a point of the wrong length,
   even when the second stage would accept; and `zeroCopathAdversary` distinguishes
   `ggmPunctureWord zeroDoubler` from uniform co-path seeds with advantage `≥ 1 / 2` for all
   `n ≥ 1`, refuting `GGM.CopathSecure zeroDoubler id`.
-/

namespace CslibFrontierTests.Crypto.PuncturablePRFSecurity

open Cslib Cslib.Crypto Cslib.Crypto.GGM Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Finite depth-3 puncturing, subtree corruption, and word-level boundaries -/

private def toyPRG3 : PRG.Generator (BitString 3) (BitString 6) where
  toFun s i :=
    if h : i.val < 3 then xor (s ⟨i.val, by omega⟩) (decide (i.val = 0))
    else xor (s ⟨(i.val - 3 + 1) % 3, Nat.mod_lt _ (by omega)⟩) (s ⟨i.val - 3, by omega⟩)

private def testSeed3 : BitString 3 := ![true, false, true]
private def testPoint3 : BitString 3 := ![true, false, true]

example :
    let pk := ggmPuncture toyPRG3 testSeed3 testPoint3
    let corruptCopath : Fin 3 → BitString 3 := fun i =>
      if i = 1 then fun b => if b = 0 then !(pk.copath i b) else pk.copath i b
      else pk.copath i
    let pkCorrupt : PuncturedKey 3 3 := ⟨pk.puncturedPoint, corruptCopath⟩
    (∀ x : BitString 3,
      ggmEvalPunc toyPRG3 pk x =
        if x = testPoint3 then none else some (GGM.evalBits toyPRG3 testSeed3 x)) ∧
      GGM.evalBits toyPRG3 testSeed3 ![false, false, false] ≠
        GGM.evalBits toyPRG3 testSeed3 testPoint3 ∧
      ggmEvalPunc toyPRG3 pkCorrupt ![true, true, false] ≠
        some (GGM.evalBits toyPRG3 testSeed3 ![true, true, false]) ∧
      ggmEvalPunc toyPRG3 pkCorrupt ![true, true, true] ≠
        some (GGM.evalBits toyPRG3 testSeed3 ![true, true, true]) ∧
      ggmEvalPunc toyPRG3 pkCorrupt ![false, false, true] =
        some (GGM.evalBits toyPRG3 testSeed3 ![false, false, true]) := by
  decide

private def toyBitPRG : PRG.Generator (BitString 2) (BitString 4) :=
  ⟨fun s => Fin.cons (s 0) (Fin.cons (!(s 1)) (Fin.cons (!(s 0)) (Fin.cons (s 1) Fin.elim0)))⟩

private def toyGen : List Bool → List Bool :=
  listGenerator toyBitPRG

example :
    let pk := ggmPunctureWord toyGen [true, false] [false, true]
    pk.puncturedPoint = [false, true] ∧
      pk.copath.length = 2 ∧
      ggmEvalPuncWord toyGen pk [false, true] = none ∧
      ggmEvalPuncWord toyGen pk [false, false] =
        some (GGM.eval toyGen [true, false] [false, false]) ∧
      ggmEvalPuncWord toyGen pk [true, false] = some (GGM.eval toyGen [true, false] [true, false]) ∧
      ggmEvalPuncWord toyGen pk [true, true] = some (GGM.eval toyGen [true, false] [true, true]) ∧
      ggmEvalPuncWord toyGen pk [false] = none ∧
      ggmEvalPuncWord toyGen pk [false, true, false] = none ∧
      ggmEvalPuncWord toyGen ⟨[false, true], [[true, true]]⟩ [true, true] = none ∧
      ggmEvalPuncWord (fun s => toyGen s ++ [true, true])
        (ggmPunctureWord (fun s => toyGen s ++ [true, true]) [true, false] [false, true])
        [true, true] = some (GGM.eval toyGen [true, false] [true, true]) := by
  decide

/-! ### 2. Encoding separation and out-of-domain stage-1 target guard -/

example :
    encPuncturedKeyWord ⟨[false, true], [[true, false], [false, false]]⟩ ≠
        encPuncturedKeyWord ⟨[false], [[true, false], [false, false]]⟩ ∧
      encPuncturedChallenge ⟨⟨[false, true], [[true, false]]⟩, [true, true]⟩ ≠
        encPuncturedChallenge ⟨⟨[false, true], [[true, false]]⟩, [true, false]⟩ := by
  decide

private noncomputable def badLenAdversary :
    ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool Unit := fun _ =>
  ⟨fun _ => pure ([], ()), fun _ _ => pure true⟩

private theorem twoStageIsPPT_badLenAdversary :
    TwoStage.IsPPT encUnit encBits encPuncturedChallenge encBool encUnit badLenAdversary := by
  refine ⟨?_, ?_⟩
  · exact (ComputableInPolyTime.const (encIn := encProd encUnary encUnit) ([], ())).isPPTOn
  · exact (ComputableInPolyTime.const
      (encIn := encProd encUnary (encProd encUnit encPuncturedChallenge)) true).isPPTOn

private theorem advantage_badLenAdversary_eq_zero (generator : List Bool → List Bool) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (pprfSelectiveRealGame generator (fun m => m + 1) badLenAdversary n))
        (ProbComp.eval (pprfSelectiveIdealGame generator (fun m => m + 1) badLenAdversary n)) =
      0 := by
  have hreal : ProbComp.eval (pprfSelectiveRealGame generator (fun m => m + 1) badLenAdversary n) =
      PMF.pure false := by
    simp [pprfSelectiveRealGame, badLenAdversary]
  have hideal :
      ProbComp.eval (pprfSelectiveIdealGame generator (fun m => m + 1) badLenAdversary n) =
        PMF.pure false := by
    simp [pprfSelectiveIdealGame, badLenAdversary]
  simp [hreal, hideal, Game.advantage]

/-! ### 3. Negative non-vacuity check: constant-zero doubler and stretcher -/

private def zeroDoubler (seed : List Bool) : List Bool :=
  List.replicate (2 * seed.length) false

private theorem computableInPolyTime_zeroDoubler :
    ComputableInPolyTime zeroDoubler encBits encBits := by
  change ComputableInPolyTime (fun seed : List Bool => List.replicate (2 * seed.length) false)
    encBits encBits
  fun_prop

private noncomputable def zeroTargetAdversary :
    ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool Unit := fun n =>
  ⟨fun _ => pure (List.replicate n false, ()),
   fun _ ch => pure (decide (ch.value = List.replicate n false))⟩

private theorem twoStageIsPPT_zeroTargetAdversary :
    TwoStage.IsPPT encUnit encBits encPuncturedChallenge encBool encUnit zeroTargetAdversary := by
  refine ⟨?_, ?_⟩
  · change IsPPTOn (encProd encUnary encUnit) (encProd encBits encUnit)
      (fun p => pure (List.replicate p.1 false, ()))
    exact (by fun_prop : ComputableInPolyTime (fun p : ℕ × Unit => (List.replicate p.1 false, ()))
      (encProd encUnary encUnit) (encProd encBits encUnit)).isPPTOn
  · change IsPPTOn (encProd encUnary (encProd encUnit encPuncturedChallenge)) encBool
      (fun p => pure (decide (p.2.2.value = List.replicate p.1 false)))
    exact (by fun_prop :
      ComputableInPolyTime (fun p : ℕ × Unit × PuncturedChallenge =>
          decide (p.2.2.value = List.replicate p.1 false))
        (encProd encUnary (encProd encUnit encPuncturedChallenge)) encBool).isPPTOn

private theorem eval_zeroDoubler_replicate (key : List Bool) {k : ℕ} (hk : 1 ≤ k) :
    GGM.eval zeroDoubler key (List.replicate k false) = List.replicate key.length false := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [List.replicate_succ, GGM.eval_cons]
  have hfirst : GGM.child zeroDoubler key false = List.replicate key.length false := by
    simp only [GGM.child, GGM.selectChild, zeroDoubler, Bool.false_eq_true, ↓reduceIte,
      List.take_replicate, min_eq_left (by omega : key.length ≤ 2 * key.length)]
  rw [hfirst]
  clear hk
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [List.replicate_succ, GGM.eval_cons]
      have hstep : GGM.child zeroDoubler (List.replicate key.length false) false =
          List.replicate key.length false := by
        simp only [GGM.child, GGM.selectChild, zeroDoubler, Bool.false_eq_true, ↓reduceIte,
          List.length_replicate, List.take_replicate,
          min_eq_left (by omega : key.length ≤ 2 * key.length)]
      simpa only [hstep] using ih

private theorem uniformList_replicate_false_le_half {n : ℕ} (hn : 1 ≤ n) :
    (PMF.bind (BitString.uniformList n) (fun y =>
        PMF.pure (decide (y = List.replicate n false))) true).toReal ≤ 1 / 2 := by
  have hprob : PMF.bind (BitString.uniformList n) (fun y =>
      PMF.pure (decide (y = List.replicate n false))) true =
      ((2 ^ n : ℕ) : ENNReal)⁻¹ := by
    rw [BitString.uniformList, PMF.bind_map, PMF.bind_apply]
    dsimp only [Function.comp_def]
    have hsingle : ∀ x : BitString n,
        (PMF.uniformOfFintype (BitString n)) x *
            (PMF.pure (decide (List.ofFn x = List.replicate n false))) true =
          if x = (fun _ => false) then ((2 ^ n : ℕ) : ENNReal)⁻¹ else 0 := by
      intro x
      by_cases hx : x = (fun _ => false)
      · subst hx
        simp [PMF.uniformOfFintype_apply]
      · have hne : List.ofFn x ≠ List.replicate n false := by
          intro heq
          apply hx
          funext i
          have hget := congrArg (fun l : List Bool => l.getD i.val false) heq
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
            Option.getD_some, Option.getD_some, List.getElem_ofFn, List.getElem_replicate] at hget
          exact hget
        simp [hx, hne]
    simp only [hsingle]
    rw [tsum_eq_single (fun _ : Fin n => false) fun _ hb => by simp [hb]]
    simp
  rw [hprob, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hpow : (2 : ℝ) ≤ (2 ^ n : ℕ) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hpow

private theorem advantage_pprfSelective_zeroDoubler_ge {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ≥0) ≤
      Game.advantage
        (ProbComp.eval (pprfSelectiveRealGame zeroDoubler id zeroTargetAdversary n))
        (ProbComp.eval (pprfSelectiveIdealGame zeroDoubler id zeroTargetAdversary n)) := by
  have hreal :
      ProbComp.eval (pprfSelectiveRealGame zeroDoubler id zeroTargetAdversary n) true = 1 := by
    simp only [pprfSelectiveRealGame, zeroTargetAdversary, id_eq, List.length_replicate, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, pure_bind, BitString.eval_sampleList, PMF.bind_apply]
    have hterm (key : List Bool) :
        (BitString.uniformList n) key *
            (PMF.pure (decide (GGM.eval zeroDoubler key (List.replicate n false) =
              List.replicate n false))) true =
          (BitString.uniformList n) key := by
      by_cases hk : (BitString.uniformList n) key = 0
      · simp [hk]
      · have hlen := BitString.length_of_mem_support_uniformList (by simpa using hk)
        simp [eval_zeroDoubler_replicate key hn, hlen]
    rw [tsum_congr hterm]
    exact PMF.tsum_coe _
  have hideal :
      ProbComp.eval (pprfSelectiveIdealGame zeroDoubler id zeroTargetAdversary n) =
        PMF.bind (BitString.uniformList n)
          (fun y => PMF.pure (decide (y = List.replicate n false))) := by
    simp only [pprfSelectiveIdealGame, zeroTargetAdversary, id_eq, List.length_replicate,
      ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, pure_bind, BitString.eval_sampleList]
    have hconst :
        (fun a : List Bool =>
          PMF.bind (BitString.uniformList n) fun y =>
            PMF.pure (decide
              ((PuncturedChallenge.mk
                (ggmPunctureWord zeroDoubler a (List.replicate n false)) y).value =
                List.replicate n false))) =
          fun _ : List Bool =>
            PMF.bind (BitString.uniformList n) fun y =>
              PMF.pure (decide (y = List.replicate n false)) := by
      funext a
      congr 1
    rw [hconst, PMF.bind_const]
  rw [← NNReal.coe_le_coe]
  simp only [Game.coe_advantage, Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, hreal,
    ENNReal.toReal_one, hideal]
  have hle := uniformList_replicate_false_le_half hn
  rw [abs_of_nonneg (by linarith)]
  push_cast
  linarith

private theorem not_selectivePuncturedSecure_zeroDoubler :
    ¬ GGM.SelectivePuncturedSecure zeroDoubler id := by
  intro hsec
  have hneg := hsec encUnit zeroTargetAdversary twoStageIsPPT_zeroTargetAdversary
  have hhalf : ¬ Negligible fun n => Game.advantage
      (ProbComp.eval (pprfSelectiveRealGame zeroDoubler id zeroTargetAdversary n))
      (ProbComp.eval (pprfSelectiveIdealGame zeroDoubler id zeroTargetAdversary n)) :=
    not_negligible_of_eventually_ge (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
      ((Filter.eventually_ge_atTop 1).mono fun _ hn => advantage_pprfSelective_zeroDoubler_ge hn)
  exact hhalf hneg

/-- `zeroDoubler` is not computationally indistinguishable from uniform `2 * n`-bit words,
exercising `GGM.selectivePuncturedSecure_of_indistinguishable` against `zeroTargetAdversary`. -/
private theorem not_indistinguishable_zeroDoubler :
    ¬ ComputationallyIndistinguishable (generatorEnsemble zeroDoubler)
        (fun n => BitString.uniformList (2 * n)) := fun hind =>
  not_selectivePuncturedSecure_zeroDoubler
    (GGM.selectivePuncturedSecure_of_indistinguishable
      computableInPolyTime_zeroDoubler hind ComputableInPolyTime.id')

/-- Constant-zero generator with strict expansion `2 * n + 1` at every seed length (including
`n = 0`), matching `PseudorandomGenerator.exists_pseudorandomFunction`'s `2 * n + 1` convention. -/
private def zeroStretcher (seed : List Bool) : List Bool :=
  List.replicate (2 * seed.length + 1) false

/-- `zeroStretcher` satisfies all structural fields of `PseudorandomGenerator` (`polyTime`,
`length_eq`, and strict `stretch` at every `n`, including `0 < 2 * 0 + 1`), yet refutes
`PseudorandomGenerator zeroStretcher (fun n => 2 * n + 1)` via `ggmSelectivePuncturedSecure`
because truncating to `2 * n` bits recovers `zeroDoubler`. -/
private theorem not_pseudorandomGenerator_zeroStretcher :
    ComputableInPolyTime zeroStretcher encBits encBits ∧
      (∀ word, (zeroStretcher word).length = 2 * word.length + 1) ∧
      (∀ n, n < 2 * n + 1) ∧
      ¬ PseudorandomGenerator zeroStretcher (fun n => 2 * n + 1) := by
  refine ⟨?_, fun _ => List.length_replicate, fun _ => by omega, fun hprg => ?_⟩
  · change ComputableInPolyTime
      (fun seed : List Bool => List.replicate (2 * seed.length + 1) false) encBits encBits
    fun_prop
  · have htrunc : (fun seed => (zeroStretcher seed).take (2 * seed.length)) = zeroDoubler := by
      funext seed
      simp [zeroStretcher, zeroDoubler]
    have hsec : GGM.SelectivePuncturedSecure zeroStretcher id :=
      hprg.ggmSelectivePuncturedSecure (fun _ => by omega) ComputableInPolyTime.id'
    exact not_selectivePuncturedSecure_zeroDoubler fun encσ adversary hA => by
      simpa only [← htrunc, GGM.pprfSelectiveRealGame_truncate,
        GGM.pprfSelectiveIdealGame_truncate] using hsec encσ adversary hA

private theorem pprfHopDistinguisher_zeroDoubler_nonZero {n : ℕ} (hn : 1 ≤ n) :
    ¬ (Game.advantage
          (ProbComp.eval (prgRealGame zeroDoubler
            (pprfHopDistinguisher zeroDoubler id false zeroTargetAdversary) n))
          (ProbComp.eval (prgIdealGame (fun m => 2 * m)
            (pprfHopDistinguisher zeroDoubler id false zeroTargetAdversary) n)) = 0 ∧
        Game.advantage
          (ProbComp.eval (prgRealGame zeroDoubler
            (pprfHopDistinguisher zeroDoubler id true zeroTargetAdversary) n))
          (ProbComp.eval (prgIdealGame (fun m => 2 * m)
            (pprfHopDistinguisher zeroDoubler id true zeroTargetAdversary) n)) = 0) := by
  intro ⟨h0, h1⟩
  have hle := advantage_pprfSelective_le zeroDoubler id zeroTargetAdversary n
  have hge := advantage_pprfSelective_zeroDoubler_ge hn
  rw [h0, h1, add_zero, mul_zero] at hle
  have hpos : (1 / 2 : ℝ≥0) ≤ 0 := hge.trans hle
  norm_num at hpos

/-! ### 4. Co-path experiments: wrong-length guard and negative non-vacuity -/

/-- An adversary that chooses the empty point and always accepts. -/
private noncomputable def badLenCopathAdversary :
    ℕ → TwoStage Unit (List Bool) PuncturedKeyWord Bool Unit := fun _ =>
  ⟨fun _ => pure ([], ()), fun _ _ => pure true⟩

/-- Both co-path experiments output `false` at a point of the wrong length, although the second
stage always accepts. -/
example (generator : List Bool → List Bool) (n : ℕ) :
    ProbComp.eval (pprfCopathRealGame generator (fun m => m + 1) badLenCopathAdversary n) =
        PMF.pure false ∧
      ProbComp.eval (pprfCopathIdealGame (fun m => m + 1) badLenCopathAdversary n) =
        PMF.pure false := by
  constructor <;> simp [pprfCopathRealGame, pprfCopathIdealGame, badLenCopathAdversary]

/-- Two-stage PPT co-path adversary targeting `List.replicate n false` and checking whether the
first co-path sibling seed is all-`false`. -/
private noncomputable def zeroCopathAdversary :
    ℕ → TwoStage Unit (List Bool) PuncturedKeyWord Bool Unit := fun n =>
  ⟨fun _ => pure (List.replicate n false, ()),
   fun _ pk => pure (decide (pk.copath.headD [] = List.replicate n false))⟩

private theorem twoStageIsPPT_zeroCopathAdversary :
    TwoStage.IsPPT encUnit encBits encPuncturedKeyWord encBool encUnit zeroCopathAdversary := by
  refine ⟨?_, ?_⟩
  · change IsPPTOn (encProd encUnary encUnit) (encProd encBits encUnit)
      (fun p => pure (List.replicate p.1 false, ()))
    exact (by fun_prop : ComputableInPolyTime (fun p : ℕ × Unit => (List.replicate p.1 false, ()))
      (encProd encUnary encUnit) (encProd encBits encUnit)).isPPTOn
  · change IsPPTOn (encProd encUnary (encProd encUnit encPuncturedKeyWord)) encBool
      (fun p => pure (decide (p.2.2.copath.headD [] = List.replicate p.1 false)))
    exact (by fun_prop :
      ComputableInPolyTime (fun p : ℕ × Unit × PuncturedKeyWord =>
          decide (p.2.2.copath.headD [] = List.replicate p.1 false))
        (encProd encUnary (encProd encUnit encPuncturedKeyWord)) encBool).isPPTOn

private theorem advantage_pprfCopath_zeroDoubler_ge {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ≥0) ≤
      Game.advantage
        (ProbComp.eval (pprfCopathRealGame zeroDoubler id zeroCopathAdversary n))
        (ProbComp.eval (pprfCopathIdealGame id zeroCopathAdversary n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hreal :
      ProbComp.eval (pprfCopathRealGame zeroDoubler id zeroCopathAdversary (m + 1)) true = 1 := by
    simp only [pprfCopathRealGame, zeroCopathAdversary, id_eq, List.length_replicate, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, pure_bind, BitString.eval_sampleList, PMF.bind_apply]
    have hterm (key : List Bool) :
        (BitString.uniformList (m + 1)) key *
            (PMF.pure (decide
              ((ggmPunctureWord zeroDoubler key (List.replicate (m + 1) false)).copath.headD [] =
                List.replicate (m + 1) false))) true =
          (BitString.uniformList (m + 1)) key := by
      by_cases hk : (BitString.uniformList (m + 1)) key = 0
      · simp [hk]
      · have hlen := BitString.length_of_mem_support_uniformList (by simpa using hk)
        have hhead :
            (ggmPunctureWord zeroDoubler key (List.replicate (m + 1) false)).copath.headD [] =
              List.replicate (m + 1) false := by
          have hcop :
              (ggmPunctureWord zeroDoubler key (List.replicate (m + 1) false)).copath =
                GGM.child zeroDoubler key true ::
                  (ggmPunctureWord zeroDoubler (GGM.child zeroDoubler key false)
                    (List.replicate m false)).copath := by
            simpa only [List.replicate_succ, Bool.not_false] using
              ggmPunctureWord_cons zeroDoubler key false (List.replicate m false)
          rw [hcop, List.headD_cons]
          simp only [GGM.child, GGM.selectChild, zeroDoubler, ↓reduceIte,
            List.drop_replicate, List.take_replicate, hlen,
            show 2 * (m + 1) - (m + 1) = m + 1 by omega, min_self]
        rw [hhead]
        simp
    rw [tsum_congr hterm]
    exact PMF.tsum_coe _
  have hideal :
      ProbComp.eval (pprfCopathIdealGame id zeroCopathAdversary (m + 1)) =
        PMF.bind (BitString.uniformList (m + 1))
          (fun y => PMF.pure (decide (y = List.replicate (m + 1) false))) := by
    simp only [pprfCopathIdealGame, zeroCopathAdversary, id_eq, List.length_replicate, ↓reduceIte,
      OracleComp.replicate_succ, bind_assoc, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, pure_bind, BitString.eval_sampleList, PMF.bind_map, Function.comp_def]
    congr 1
    funext y
    trans (ProbComp.eval (OracleComp.replicate m (BitString.sampleList (m + 1)))).bind
        (fun _ => PMF.pure (decide (y = List.replicate (m + 1) false)))
    · congr 1
    · exact PMF.bind_const _ _
  rw [← NNReal.coe_le_coe]
  simp only [Game.coe_advantage, Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, hreal,
    ENNReal.toReal_one, hideal]
  have hle := uniformList_replicate_false_le_half hn
  rw [abs_of_nonneg (by linarith)]
  push_cast
  linarith

/-- Negative non-vacuity for `GGM.CopathSecure`: the constant-zero doubler fails co-path
pseudorandomness against `zeroCopathAdversary`. -/
private theorem not_copathSecure_zeroDoubler :
    ¬ GGM.CopathSecure zeroDoubler id := by
  intro hsec
  have hneg := hsec encUnit zeroCopathAdversary twoStageIsPPT_zeroCopathAdversary
  have hhalf : ¬ Negligible fun n => Game.advantage
      (ProbComp.eval (pprfCopathRealGame zeroDoubler id zeroCopathAdversary n))
      (ProbComp.eval (pprfCopathIdealGame id zeroCopathAdversary n)) :=
    not_negligible_of_eventually_ge (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
      ((Filter.eventually_ge_atTop 1).mono fun _ hn => advantage_pprfCopath_zeroDoubler_ge hn)
  exact hhalf hneg

end CslibFrontierTests.Crypto.PuncturablePRFSecurity
