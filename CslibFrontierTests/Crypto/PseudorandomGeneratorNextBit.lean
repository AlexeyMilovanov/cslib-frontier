/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.PseudorandomGenerator.Concrete
import CslibFrontier.Crypto.Computational.PseudorandomGenerator.NextBit
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.RealizePPT

/-!
# Checked tests for uniform Yao next-bit unpredictability and pseudorandom generators

Exercises `CslibFrontier.Crypto.Computational.PseudorandomGenerator.NextBit` as a client:

1. **Concrete non-vacuity and full-output position coverage (`appendFalse`):** extending a seed
   by one trailing `false` bit (`seed ↦ seed ++ [false]`) leaves every proper prefix purely
   uniform, yet fails both `NextBitUnpredictable` (guessing index `n` with `false` gives exact
   success probability `1` and guessing advantage `1 / 2`) and
   `NextBitUnpredictableRandomIndex` (always guessing `false` gives exact guessing advantage
   `1 / (2 * (n + 1))`), refuting `PseudorandomGenerator` via both Yao equivalences.
2. **Out-of-range stage-1 index guard:** a two-stage predictor that outputs an index `≥ length n`
   receives guessing advantage `0` in `nextBitExperiment`.
3. **Non-stretching separation:** `generator := id` and `length := id` satisfy both
   `NextBitUnpredictable id id` and `NextBitUnpredictableRandomIndex id id` with zero advantage
   for every adversary (even unbounded), isolating the stretch requirement of
   `pseudorandomGenerator_iff_nextBitUnpredictable`.
4. **Positive indistinguishability without strict stretch (`nonEmptyId`):** `nonEmptyId` is
   non-stretching for `n ≥ 1`, yet
   `computationallyIndistinguishable_of_nextBitUnpredictableRandomIndex` establishes
   `ComputationallyIndistinguishable` against `BitString.uniformList (max n 1)`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.PseudorandomGeneratorNextBit

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Trailing-zero generator fails both next-bit notions and `PseudorandomGenerator` -/

/-- Append a predictable trailing `false` bit to the seed. Every prefix of length `< n` is uniform,
so only predicting index `n` (the stretched bit) breaks next-bit unpredictability. -/
def appendFalse (seed : List Bool) : List Bool := seed ++ [false]

private noncomputable def twoStageLastFalse (n : ℕ) :
    TwoStage Unit ℕ (List Bool) Bool Unit where
  choose _ := pure (n, ())
  guess _ _ := pure false

private theorem isPPT_twoStageLastFalse :
    TwoStage.IsPPT encUnit encNat encBits encBool encUnit twoStageLastFalse where
  choose := by
    change IsPPTOn (encProd encUnary encUnit) (encProd encNat encUnit) fun x => pure (x.1, ())
    ppt
  guess := by
    change IsPPTOn (encProd encUnary (encProd encUnit encBits)) encBool fun _ => pure false
    ppt

private theorem eval_nextBitExperiment_appendFalse_twoStageLastFalse (n : ℕ) :
    ProbComp.eval (nextBitExperiment appendFalse (· + 1) (twoStageLastFalse n) n) =
      PMF.pure true := by
  simp only [nextBitExperiment, twoStageLastFalse, Nat.lt_add_one, ↓reduceIte, pure_bind,
    ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]
  have hcongr :
      ((BitString.uniformList n).bind fun seed =>
        PMF.pure (decide (false = (appendFalse seed).getD n false))) =
      (BitString.uniformList n).bind fun _ => PMF.pure true := by
    refine Probability.PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_
    have hlen := BitString.length_of_mem_support_uniformList hseed
    simp [appendFalse, List.getD_eq_getElem?_getD, hlen]
  rw [hcongr, PMF.bind_const]

/-- **`appendFalse` is not two-stage next-bit unpredictable**, hence not a `PseudorandomGenerator`
by `pseudorandomGenerator_iff_nextBitUnpredictable`. -/
theorem not_nextBitUnpredictable_appendFalse :
    ¬ NextBitUnpredictable appendFalse (· + 1) := by
  intro h
  have hneg := h encUnit twoStageLastFalse isPPT_twoStageLastFalse
  have hadv (n : ℕ) :
      Game.guessingAdvantage
        (ProbComp.eval (nextBitExperiment appendFalse (· + 1) (twoStageLastFalse n) n)) =
        1 / 2 := by
    rw [eval_nextBitExperiment_appendFalse_twoStageLastFalse]
    ext
    rw [Game.coe_guessingAdvantage, Game.coe_succProbability, PMF.pure_apply]
    norm_num
  exact not_negligible_const (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) (hneg.congr hadv)

example : ¬ PseudorandomGenerator appendFalse (· + 1) := by
  intro hPRG
  exact not_nextBitUnpredictable_appendFalse
    ((pseudorandomGenerator_iff_nextBitUnpredictable appendFalse (· + 1)).mp hPRG).2.2.2

/-- Random-index predictor that always outputs `false`. -/
private noncomputable def constFalsePredictor : Distinguisher := fun _ _ => pure false

private theorem isPPT_constFalsePredictor : IsPPT encBool constFalsePredictor := by
  unfold constFalsePredictor
  ppt

private theorem not_negligible_inv_two_mul_add_one :
    ¬ Negligible (fun n : ℕ => 1 / (2 * ((n : ℝ≥0) + 1))) := by
  intro hneg
  have hlim := (hneg 1).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0) < 1 / 4))
  rcases (Filter.eventually_atTop.mp hlim) with ⟨N, hN⟩
  let m := max N 1
  have hm := hN m (le_max_left N 1)
  have hmpos : 1 ≤ m := le_max_right N 1
  have hm_real : ((m : ℝ) ^ 1 * (1 / (2 * ((m : ℝ) + 1)))) < 1 / 4 := by
    simpa using show ((m ^ 1 * (1 / (2 * ((m : ℝ≥0) + 1))) : ℝ≥0) : ℝ) < (1 / 4 : ℝ≥0) from
      hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
  have hden : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
  rw [pow_one, mul_one_div, div_lt_iff₀ hden] at hm_real
  linarith

private theorem succProbability_nextBitPredictionGame_appendFalse_constFalse (n : ℕ) :
    (Game.succProbability
      (nextBitPredictionGame appendFalse (· + 1) constFalsePredictor n) : ℝ) =
      1 / 2 + 1 / (2 * ((n : ℝ) + 1)) := by
  have hpos : 0 < n + 1 := Nat.succ_pos n
  simp only [nextBitPredictionGame, hpos, ↓reduceDIte, constFalsePredictor, ProbComp.eval_pure,
    PMF.monad_bind_eq_bind, PMF.pure_bind]
  rw [PMF.bind_comm (BitString.uniformList n) (PMF.uniformOfFintype (Fin (n + 1)))]
  have hslice (i : Fin (n + 1)) :
      ((BitString.uniformList n).bind fun seed =>
        PMF.pure (decide (false = (appendFalse seed).getD i.val false))) true =
        if i.val < n then (2 : ℝ≥0∞)⁻¹ else 1 := by
    split_ifs with hi
    · have hleft :
          ((BitString.uniformList n).bind fun seed =>
            PMF.pure (decide (false = (appendFalse seed).getD i.val false))) =
          ((BitString.uniformList n).bind fun seed =>
            (PMF.pure false : PMF Bool).map fun guess =>
              decide (guess = seed.getD i.val false)) := by
        refine Probability.PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_
        have hlen := BitString.length_of_mem_support_uniformList hseed
        simp [appendFalse, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (lt_of_lt_of_eq hi hlen.symm)]
      rw [hleft, uniformList_bind_take_getD_eq_uniform_bool hi (fun _ => PMF.pure false),
        PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
    · have hin : i.val = n := by omega
      have hpure :
          ((BitString.uniformList n).bind fun seed =>
            PMF.pure (decide (false = (appendFalse seed).getD i.val false))) =
          (BitString.uniformList n).bind fun _ => PMF.pure true := by
        refine Probability.PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_
        have hlen := BitString.length_of_mem_support_uniformList hseed
        simp [appendFalse, hin, List.getD_eq_getElem?_getD, hlen]
      rw [hpure, PMF.bind_const, PMF.pure_apply_self]
  rw [Game.coe_succProbability, PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [← Finset.mul_sum, Finset.sum_congr rfl fun i _ => by convert hslice i, Fin.sum_univ_castSucc]
  have hcast (j : Fin n) :
      (if (j.castSucc : Fin (n + 1)).val < n then (2 : ℝ≥0∞)⁻¹ else 1) =
      (2 : ℝ≥0∞)⁻¹ := by
    simp [j.isLt]
  have hlast : (if (Fin.last n : Fin (n + 1)).val < n then (2 : ℝ≥0∞)⁻¹ else 1) = 1 := by
    simp
  rw [Finset.sum_congr rfl fun j _ => hcast j, hlast, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_one]
  norm_num [Nat.cast_add]
  field_simp
  ring

/-- **`appendFalse` is not random-index next-bit unpredictable**, hence not a
`PseudorandomGenerator` by `pseudorandomGenerator_iff_nextBitUnpredictableRandomIndex`. -/
theorem not_nextBitUnpredictableRandomIndex_appendFalse :
    ¬ NextBitUnpredictableRandomIndex appendFalse (· + 1) := by
  intro h
  have hneg := h constFalsePredictor isPPT_constFalsePredictor
  have hadv (n : ℕ) :
      Game.guessingAdvantage (nextBitPredictionGame appendFalse (· + 1) constFalsePredictor n) =
        1 / (2 * ((n : ℝ≥0) + 1)) := by
    ext
    rw [Game.coe_guessingAdvantage, succProbability_nextBitPredictionGame_appendFalse_constFalse]
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_add,
      NNReal.coe_natCast]
    rw [add_sub_cancel_left, abs_of_pos (by positivity)]
  exact not_negligible_inv_two_mul_add_one (hneg.congr hadv)

example : ¬ PseudorandomGenerator appendFalse (· + 1) := by
  intro hPRG
  exact not_nextBitUnpredictableRandomIndex_appendFalse
    ((pseudorandomGenerator_iff_nextBitUnpredictableRandomIndex appendFalse (· + 1)).mp
      hPRG).2.2.2

/-! ### 2. Out-of-range stage-1 index guard check -/

private noncomputable def outOfRangeTwoStage (length : ℕ → ℕ) (n : ℕ) :
    TwoStage Unit ℕ (List Bool) Bool Unit where
  choose _ := pure (length n, ())
  guess _ _ := pure false

/-- A two-stage adversary returning index `length n` (out of `[0, length n)`) is routed to a
fair coin, so its guessing advantage in `nextBitExperiment` is `0`. -/
example (generator : List Bool → List Bool) (length : ℕ → ℕ) (n : ℕ) :
    Game.guessingAdvantage
      (ProbComp.eval (nextBitExperiment generator length (outOfRangeTwoStage length n) n)) = 0 := by
  have heval :
      ProbComp.eval (nextBitExperiment generator length (outOfRangeTwoStage length n) n) =
        PMF.uniformOfFintype Bool := by
    simp [nextBitExperiment, outOfRangeTwoStage, ProbComp.eval_uniform]
  rw [heval]
  ext
  rw [Game.coe_guessingAdvantage, Game.coe_succProbability]
  norm_num [PMF.uniformOfFintype_apply]

/-! ### 3. Non-stretching separation: `id` is next-bit unpredictable but not a PRG -/

/-- Even an unbounded two-stage adversary gets zero guessing advantage against the non-stretching
identity generator `id`. -/
theorem guessingAdvantage_nextBitExperiment_id {σ : Type}
    (adversary : TwoStage Unit ℕ (List Bool) Bool σ) (n : ℕ) :
    Game.guessingAdvantage (ProbComp.eval (nextBitExperiment id id adversary n)) = 0 := by
  have heval :
      ProbComp.eval (nextBitExperiment id id adversary n) = PMF.uniformOfFintype Bool := by
    simp only [nextBitExperiment, id_eq, ProbComp.eval_bind, BitString.eval_sampleList]
    trans (ProbComp.eval (adversary.choose ())).bind fun _ => PMF.uniformOfFintype Bool
    · refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨i, state⟩ _ => ?_
      split_ifs with hi
      · have hmap :
            ((BitString.uniformList n).bind fun seed =>
              (ProbComp.eval (adversary.guess state (seed.take i))).bind fun guess =>
                PMF.pure (decide (guess = seed.getD i false))) =
            ((BitString.uniformList n).bind fun seed =>
              (ProbComp.eval (adversary.guess state (seed.take i))).map
                fun guess => decide (guess = seed.getD i false)) := by
          refine Probability.PMF.bind_congr_on_support _ _ _ fun seed _ => rfl
        simpa only [ProbComp.eval_bind, ProbComp.eval_pure] using
          hmap.trans (uniformList_bind_take_getD_eq_uniform_bool hi fun prefixWord =>
            ProbComp.eval (adversary.guess state prefixWord))
      · simp [ProbComp.eval_uniform]
    · simp
  rw [heval]
  ext
  rw [Game.coe_guessingAdvantage, Game.coe_succProbability]
  norm_num [PMF.uniformOfFintype_apply]

/-- **`id` satisfies `NextBitUnpredictable id id`** (without stretch). -/
theorem nextBitUnpredictable_id : NextBitUnpredictable id id := by
  intro _ _ adversary _
  exact negligible_zero.congr fun n => (guessingAdvantage_nextBitExperiment_id (adversary n) n).symm

/-- **`id` satisfies `NextBitUnpredictableRandomIndex id id`** (without stretch). -/
theorem nextBitUnpredictableRandomIndex_id : NextBitUnpredictableRandomIndex id id := by
  intro predictor _
  refine negligible_zero.congr fun n => ?_
  have heval : nextBitPredictionGame id id predictor n = PMF.uniformOfFintype Bool := by
    simp only [nextBitPredictionGame, id_eq, PMF.monad_bind_eq_bind]
    split_ifs with hpos
    · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hpos
      rw [PMF.bind_comm (BitString.uniformList n) (PMF.uniformOfFintype (Fin n))]
      have hslice (i : Fin n) :
          ((BitString.uniformList n).bind fun seed =>
            (ProbComp.eval (predictor n (seed.take i.val))).bind fun guess =>
              PMF.pure (decide (guess = seed.getD i.val false))) =
            PMF.uniformOfFintype Bool := by
        have hmap :
            ((BitString.uniformList n).bind fun seed =>
              (ProbComp.eval (predictor n (seed.take i.val))).bind fun guess =>
                PMF.pure (decide (guess = seed.getD i.val false))) =
            ((BitString.uniformList n).bind fun seed =>
              (ProbComp.eval (predictor n (seed.take i.val))).map
                fun guess => decide (guess = seed.getD i.val false)) := rfl
        exact hmap.trans (uniformList_bind_take_getD_eq_uniform_bool i.isLt fun prefixWord =>
          ProbComp.eval (predictor n prefixWord))
      trans (PMF.uniformOfFintype (Fin n)).bind fun _ => PMF.uniformOfFintype Bool
      · exact Probability.PMF.bind_congr_on_support _ _ _ fun i _ => hslice i
      · simp
    · rfl
  rw [heval]
  symm
  ext
  rw [Game.coe_guessingAdvantage, Game.coe_succProbability]
  norm_num [PMF.uniformOfFintype_apply]

/-- Yet `id` is not a `PseudorandomGenerator`, isolating the strict-stretch requirement. -/
example : ¬ PseudorandomGenerator id id := fun h => absurd (h.stretch 0) (Nat.lt_irrefl _)

/-! ### 4. Positive indistinguishability without strict stretch -/

private def nonEmptyId (seed : List Bool) : List Bool :=
  if seed.length < 1 then [false] else seed

private theorem computableInPolyTime_nonEmptyId :
    ComputableInPolyTime nonEmptyId encBits encBits := by
  unfold nonEmptyId
  have hcond : ComputableInPolyTime (fun seed : List Bool => decide (seed.length < 1))
      encBits encBool :=
    ComputableInPolyTime.unary_lt' ComputableInPolyTime.length_bits
      (ComputableInPolyTime.const 1)
  have hid : ComputableInPolyTime (fun seed : List Bool => seed) encBits encBits := by fun_prop
  simpa only [decide_eq_true_eq] using
    ComputableInPolyTime.ite hcond (ComputableInPolyTime.const [false]) hid

private theorem length_nonEmptyId (seed : List Bool) :
    (nonEmptyId seed).length = max seed.length 1 := by
  unfold nonEmptyId
  cases h : seed.length <;> simp [h]

/-- `nonEmptyId` is non-stretching at `n ≥ 1`, yet
`computationallyIndistinguishable_of_nextBitUnpredictableRandomIndex` establishes
computational indistinguishability from `NextBitUnpredictableRandomIndex`. -/
example : ComputationallyIndistinguishable (generatorEnsemble nonEmptyId)
    (fun n => BitString.uniformList (max n 1)) := by
  refine computationallyIndistinguishable_of_nextBitUnpredictableRandomIndex
    computableInPolyTime_nonEmptyId length_nonEmptyId (fun n => by omega) ?_
  intro predictor _ d
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hmax : max n 1 = n := Nat.max_eq_left hn
  have hpos : 0 < max n 1 := by omega
  have heval : nextBitPredictionGame nonEmptyId (fun m => max m 1) predictor n =
      PMF.uniformOfFintype Bool := by
    simp only [nextBitPredictionGame, hpos, ↓reduceDIte, PMF.monad_bind_eq_bind]
    have : Nonempty (Fin (max n 1)) := ⟨⟨0, hpos⟩⟩
    rw [PMF.bind_comm (BitString.uniformList n) (PMF.uniformOfFintype (Fin (max n 1)))]
    trans (PMF.uniformOfFintype (Fin (max n 1))).bind fun _ => PMF.uniformOfFintype Bool
    · refine Probability.PMF.bind_congr_on_support _ _ _ fun i _ => ?_
      have hcongr :
          ((BitString.uniformList n).bind fun seed =>
            (ProbComp.eval (predictor n ((nonEmptyId seed).take i.val))).bind fun guess =>
              PMF.pure (decide (guess = (nonEmptyId seed).getD i.val false))) =
          ((BitString.uniformList n).bind fun seed =>
            (ProbComp.eval (predictor n (seed.take i.val))).map
              fun guess => decide (guess = seed.getD i.val false)) := by
        refine Probability.PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_
        have hlen := BitString.length_of_mem_support_uniformList hseed
        have hne : nonEmptyId seed = seed := by
          simp [nonEmptyId, hlen, Nat.ne_of_gt hn]
        simp only [hne]
        rfl
      exact hcongr.trans (uniformList_bind_take_getD_eq_uniform_bool (i.isLt.trans_eq hmax)
        fun prefixWord => ProbComp.eval (predictor n prefixWord))
    · simp
  have hadv : Game.guessingAdvantage (nextBitPredictionGame nonEmptyId (fun m => max m 1)
      predictor n) = 0 := by
    rw [heval]
    ext
    rw [Game.coe_guessingAdvantage, Game.coe_succProbability]
    norm_num [PMF.uniformOfFintype_apply]
  simp [hadv]

/-! ### 5. Concrete finite-control bounds, strict `< 1` regimes, and separation witnesses -/

/-- Strict `< 1` regime examples for `modWordControlError` and `parallelControlError`. -/
example (kGlue sGlue c d : ℕ) (B : Probability.ControlTime.ControlProfile) :
    modWordControlError (fun _ _ => (1 / 4 : ℝ≥0)) (fun _ => 3) (fun _ => 4)
      kGlue sGlue c d 0 B < 1 := by
  unfold modWordControlError
  norm_num

example (kGlue sGlue c d : ℕ) (B : Probability.ControlTime.ControlProfile) :
    parallelControlError (fun _ _ => (1 / 8 : ℝ≥0)) (fun _ => 2)
      kGlue sGlue c d 0 B < 1 := by
  unfold parallelControlError
  have hdy : (dyadicSize 2 : ℝ≥0) ≤ 6 := by
    exact_mod_cast (show dyadicSize 2 ≤ 2 * (2 + 1) from Probability.dyadicSize_le 2)
  have hmul : (dyadicSize 2 : ℝ≥0) * (1 / 8 : ℝ≥0) ≤ 6 * (1 / 8 : ℝ≥0) :=
    mul_le_mul_of_nonneg_right hdy (by positivity)
  exact lt_of_le_of_lt hmul (by norm_num)

/-- Concrete LFSR refutations under both `WithinDistinguisherControl` and `WithinControlTimeUpTo`
for constant taps `[true]` and stretch `fun n => n + 1`. -/
example :
    ¬ Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval
          (prgRealGame (PRG.LFSR.wordGenerator (fun _ => [true]) (· + 1)) adversary n))
        (fun adversary n => ProbComp.eval (prgIdealGame (· + 1) adversary n))
        WithinDistinguisherControl (fun _ _ => (1 / 4 : ℝ≥0)) :=
  not_prg_controlWithin_lfsr (fun _ => [true]) (· + 1)
    (PRG.LFSR.computableInPolyTime_wordGenerator (ComputableInPolyTime.const [true]) (by fun_prop))
    fun _ _ => ⟨0, Nat.lt_succ_self 0, by norm_num⟩

example :
    ¬ Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval
          (prgRealGame (PRG.LFSR.wordGenerator (fun _ => [true]) (· + 1)) adversary n))
        (fun adversary n => ProbComp.eval (prgIdealGame (· + 1) adversary n))
        (Game.WithinControlTimeUpTo encBool (· + 1)) (fun _ _ => (1 / 4 : ℝ≥0)) :=
  PRG.LFSR.not_indistinguishableWithin_wordGenerator
    (PRG.LFSR.computableInPolyTime_wordGenerator (ComputableInPolyTime.const [true]) (by fun_prop))
    fun _ _ _ _ => ⟨0, Nat.lt_succ_self 0, by norm_num⟩

/-- Concrete `padZeroBit` single-stage and two-stage finite-control refutations at
`1 / 4 < 1 / 2`. -/
example :
    ¬ Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (prgRealGame padZeroBit adversary n))
        (fun adversary n => ProbComp.eval (prgIdealGame (· + 1) adversary n))
        WithinDistinguisherControl (fun _ _ => (1 / 4 : ℝ≥0)) :=
  not_prg_controlWithin_padZeroBit fun _ _ => ⟨0, by norm_num⟩

example :
    ¬ Game.IndistinguishableWithin
        (fun (A : ℕ → TwoStage Unit ℕ (List Bool) Bool Unit) n =>
          ProbComp.eval (nextBitExperiment padZeroBit (· + 1) (A n) n))
        (fun _ _ => PMF.uniformOfFintype Bool)
        (WithinTwoStageNextBitControl encUnit)
        (fun _ _ => (1 / 4 : ℝ≥0)) :=
  not_nextBitExperiment_twoStageControl_padZeroBit fun _ _ _ => ⟨0, by norm_num⟩

example :
    ¬ Game.IndistinguishableWithin
        (fun (A : ℕ → TwoStage Unit ℕ (List Bool) Bool Unit) n =>
          ProbComp.eval (nextBitExperiment padZeroBit (· + 1) (A n) n))
        (fun _ _ => PMF.uniformOfFintype Bool)
        (TwoStageControlWithin encUnit encNat encBits encBool encUnit)
        (fun _ _ => (1 / 4 : ℝ≥0)) :=
  not_nextBitExperiment_twoStageControlWithin_padZeroBit fun _ _ => ⟨0, by norm_num⟩

/-- Concrete modular-reduction overflow separation (`L = 1`, `m = 3`): exact advantage `1 / 3` and
refutation of `WithinDistinguisherControl` below `1 / 3`. -/
example (n : ℕ) :
    Game.advantage
      (distinguishingGame ((BitString.uniformList 1).map (modWord 3))
        (modOverflowDistinguisher (fun _ => 1) n))
      (distinguishingGame ((PMF.uniformOfFintype (Fin 3)).map fun i => encNat i.val)
        (modOverflowDistinguisher (fun _ => 1) n)) = 1 / 3 := by
  let _ : ∀ k : ℕ, NeZero ((fun _ : ℕ => 3) k) := fun _ => ⟨by norm_num⟩
  have h := advantage_modWord_modOverflowDistinguisher (fun _ => 1) (fun _ => 3) (n := n)
    (by decide : 2 ^ 1 ≤ 3)
  refine h.trans (NNReal.eq ?_)
  rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
  norm_num

example :
    ¬ Game.IndistinguishableWithin
        (fun adversary n => distinguishingGame ((BitString.uniformList 1).map (modWord 3))
          (adversary n))
        (fun adversary n => distinguishingGame
          ((PMF.uniformOfFintype (Fin 3)).map fun i => encNat i.val) (adversary n))
        WithinDistinguisherControl (fun _ _ => (1 / 4 : ℝ≥0)) := by
  let _ : ∀ k : ℕ, NeZero ((fun _ : ℕ => 3) k) := fun _ => ⟨by norm_num⟩
  exact not_modWord_controlWithin_of_overflow (fun _ => 1) (fun _ => 3)
    (ComputableInPolyTime.const 1) fun _ _ => ⟨0, by decide, by
      rw [← NNReal.coe_lt_coe, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
      norm_num⟩

/-- Efficiency of the non-PRG concrete counterexample generators `padZeroBit` and
`constZeroGenerator`, and non-stretching identity `id` vs stretching `constZeroGenerator` concrete
separation. -/
example : ComputableInPolyTime padZeroBit encBits encBits ∧
    ComputableInPolyTime constZeroGenerator encBits encBits :=
  ⟨by realize_ppt [padZeroBit], by realize_ppt [constZeroGenerator]⟩

example (adversary : Distinguisher) (n : ℕ) :
    Game.advantage (ProbComp.eval (prgRealGame id adversary n))
      (ProbComp.eval (prgIdealGame id adversary n)) = 0 := by
  simp [eval_prgRealGame, eval_prgIdealGame, generatorEnsemble, PMF.map_id]

example :
    ¬ Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (prgRealGame constZeroGenerator adversary n))
        (fun adversary n => ProbComp.eval (prgIdealGame (· + 1) adversary n))
        WithinDistinguisherControl (fun _ _ => (1 / 4 : ℝ≥0)) :=
  not_prg_controlWithin_constZeroGenerator fun _ _ => ⟨0, by norm_num⟩

end CslibFrontierTests.Crypto.PseudorandomGeneratorNextBit
