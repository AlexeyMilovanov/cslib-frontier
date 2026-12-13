/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Data.Code.LTCodes.Bounds
import CslibFrontier.Foundations.Data.Code.LTCodes.Ensemble
import CslibFrontier.Foundations.Data.Code.LTCodes.Peeling
import Mathlib.Analysis.Complex.ExponentialBounds

set_option linter.privateModule false

/-!
# Tests: LT Codes Executable Peeling, Release Step, and Analytic Regime Witness

Concrete `decide` and numerical witnesses verifying:

1. 3-symbol peeling completeness and encoding injectivity over `ZMod 2`, paired with a stopping-set
   failure witness (`Finset.univ`) and a non-stopping subset boundary check (`{0, 2}`).
2. `releaseStep` checks by `decide` and exact `releaseTimePMF` marginal evaluations (`1 / 3`) under
   `idealSolitonPMF` at `K = 3`.
3. A non-vacuous parameter witness checking that `K = 2 ^ 46`, `R = 2 ^ 34`, `δ = 1 / 4`
   simultaneously satisfy the Robust Soliton overhead, expected-degree, Phase 1A, Phase 1B, and
   Phase 2 bounds.
-/

namespace CslibFrontierTests.Code.LTCodes

open Cslib.Code.LTCodes

/-- Concrete 3-symbol peeling-complete graph over `K = 3`: `{0}`, `{0, 1}`, `{1, 2}`. -/
private def ltWitnessGraphK3Good : Fin 3 → Finset (Fin 3)
  | 0 => {0}
  | 1 => {0, 1}
  | 2 => {1, 2}

/-- Concrete 2-symbol non-recoverable stopping-set graph over `K = 3`: `{0, 1}`, `{1, 2}`. -/
private def ltWitnessGraphK3Bad : Fin 2 → Finset (Fin 3)
  | 0 => {0, 1}
  | 1 => {1, 2}

-- 3-symbol peeling recovery and encoding injectivity verified on `x = ![1, 0, 1]` over `ZMod 2`,
-- paired with a 2-symbol stopping-set failure example (`¬ ltPeelComplete` and
-- `IsStoppingSet Finset.univ`) and a non-stopping subset witness (`¬ IsStoppingSet ... {0, 2}`).
private example :
    let x : Fin 3 → ZMod 2 := fun | 0 => 1 | 1 => 0 | 2 => 1
    ltPeelComplete ltWitnessGraphK3Good ∧
    (∀ i : Fin 3, (ltPeel (ltEncode ltWitnessGraphK3Good x)).recovered i = some (x i)) ∧
    Function.Injective
      (fun y : Fin 3 → ZMod 2 => fun j => (ltEncode ltWitnessGraphK3Good y j).value) ∧
    (∀ U : Finset (Fin 3), ¬ IsStoppingSet ltWitnessGraphK3Good U) ∧
    ¬ ltPeelComplete ltWitnessGraphK3Bad ∧
    IsStoppingSet ltWitnessGraphK3Bad Finset.univ ∧
    ¬ IsStoppingSet ltWitnessGraphK3Bad {0, 2} := by
  have hgood : ltPeelComplete ltWitnessGraphK3Good := by
    unfold ltPeelComplete
    decide
  refine ⟨hgood, by decide,
    ltEncode_injective_of_ltPeelComplete (F := ZMod 2) hgood,
    (ltPeelComplete_iff_no_stoppingSet ltWitnessGraphK3Good).mp hgood,
    (by
      unfold ltPeelComplete
      decide), ?_, ?_⟩
  · refine ⟨Finset.univ_nonempty, fun j => ?_⟩
    fin_cases j <;> decide
  · intro ⟨_, hno1⟩
    exact hno1 0 (by decide)

-- Non-vacuous parameter witness showing `K = 2 ^ 46`, `R = 2 ^ 34`, `δ = 1 / 4` simultaneously
-- satisfy overhead, expected-degree, Phase 1A, Phase 1B, and Phase 2 bounds.
private example :
    let K : ℕ := 2 ^ 46
    let R : ℝ := (2 ^ 34 : ℝ)
    let δ : ℝ := (1 / 4 : ℝ)
    robustSolitonNorm K R δ ≤ 1 + (1 + 48 * Real.log 2) / 2 ^ 12 ∧
      ∑ d ∈ Finset.Icc 1 K, (d : ℝ) * robustSoliton K R δ d ≤ 2 + 96 * Real.log 2 ∧
      1 + R / ((2 ^ 35 : ℝ) + 1) ≤
        (K : ℝ) * robustSolitonNorm K R δ * ltReleaseProb K (robustSoliton K R δ) (2 ^ 35) ∧
      1 + (1 : ℝ) / 18 ≤
        (K : ℝ) * robustSolitonNorm K R δ * ltReleaseProb K (robustSoliton K R δ) (2 ^ 33) ∧
      Real.log ((K : ℝ) / (2 ^ 20 : ℝ)) + Real.log (R / δ) - 3 / 4 ≤
        (K : ℝ) * robustSolitonNorm K R δ * ltCoverageProb K (robustSoliton K R δ) (2 ^ 20) := by
  intro K R δ
  have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hδ : 0 < δ := by norm_num [δ]
  have hδR : δ < R := by norm_num [δ, R]
  have hR8 : 8 ≤ R := by norm_num [R]
  have hRK : R ≤ (K : ℝ) := by norm_num [K, R]
  have hlogRδ : Real.log (R / δ) = 36 * Real.log 2 := by
    rw [show R / δ = (2 : ℝ) ^ (36 : ℕ) by norm_num [R, δ], Real.log_pow]
    norm_num
  have hlogKR : Real.log ((K : ℝ) / R) = 12 * Real.log 2 := by
    rw [show (K : ℝ) / R = (2 : ℝ) ^ (12 : ℕ) by norm_num [K, R], Real.log_pow]
    norm_num
  have hlogKδ : Real.log ((K : ℝ) / δ) = 48 * Real.log 2 := by
    rw [show (K : ℝ) / δ = (2 : ℝ) ^ (48 : ℕ) by norm_num [K, δ], Real.log_pow]
    norm_num
  have hlog : 8 ≤ Real.log (R / δ) := by
    rw [hlogRδ]
    linarith
  have hov := robustSoliton_overhead_le hδ hδR hRK
  rw [hlogKR, hlogRδ] at hov
  have hov' : robustSolitonNorm K R δ ≤ 1 + (1 + 48 * Real.log 2) / 2 ^ 12 := by
    convert hov using 2
    dsimp [K, R]
    ring
  have hdeg := expectedDegree_robustSoliton_le_log hδ (by norm_num [δ]) hδR hRK
  rw [hlogKδ] at hdeg
  have hdeg' : ∑ d ∈ Finset.Icc 1 K, (d : ℝ) * robustSoliton K R δ d ≤ 2 + 96 * Real.log 2 := by
    linarith
  have h1A := robustSoliton_release_ge_phase1A (K := K) (L := 2 ^ 35) (R := R) (δ := δ)
    (by norm_num [K]) hδ hδR (by norm_num [R]) (by norm_num [K, R]) hlog
  have h1B := robustSoliton_release_ge_phase1B (K := K) (L := 2 ^ 33) (R := R) (δ := δ)
    hδ hR8 (by norm_num [K, R]) hlog
    (by
      rw [hlogRδ]
      have hpos : (0 : ℝ) < 8 * (36 * Real.log 2) := by positivity
      rw [div_le_iff₀ hpos]
      dsimp [R]
      nlinarith)
    (by norm_num [R])
  have h2 := robustSoliton_cov_sum_ge (K := K) (L := 2 ^ 20) (R := R) (δ := δ)
    (by norm_num) hδ hlog (by
      rw [hlogRδ]
      dsimp [K, R]
      nlinarith)
    (by
      rw [hlogRδ]
      have hpos : (0 : ℝ) < 4 * (36 * Real.log 2) := by positivity
      rw [le_div_iff₀ hpos]
      dsimp [R]
      nlinarith)
  exact ⟨hov', hdeg',
    by
      convert h1A using 2
      norm_num,
    h1B,
    by
      convert h2 using 2
      norm_num⟩

-- Concrete `releaseStep` checks by `decide` and exact `releaseTimePMF` marginal evaluations
-- (`1 / 3`) at steps `0` and `1` under `idealSolitonPMF` at `K = 3`.
private example :
    let hK : 1 ≤ 3 := by decide
    releaseStep hK ({0} : Finset (Fin 3)) = 0 ∧
    releaseStep hK ({0, 2} : Finset (Fin 3)) = 1 ∧
    (releaseTimePMF hK (idealSolitonPMF hK) 0).toReal = 1 / 3 ∧
    (releaseTimePMF hK (idealSolitonPMF hK) 1).toReal = 1 / 3 := by
  intro hK
  have hzero : (releaseTimePMF hK (idealSolitonPMF hK) 0).toReal = 1 / 3 := by
    change (releaseTimePMF hK (idealSolitonPMF hK) ⟨0, hK⟩).toReal = 1 / 3
    rw [releaseTimePMF_zero_toReal hK (idealSolitonPMF hK), idealSolitonPMF_toReal]
    norm_num [idealSoliton]
  have hsucc : (releaseTimePMF hK (idealSolitonPMF hK) 1).toReal = 1 / 3 := by
    rw [releaseTimePMF_succ_toReal hK (idealSolitonPMF hK) (t := 1) (by decide),
      show 3 - (1 : Fin 3).val = 2 by decide]
    have hw : ltReleaseProb 3 (fun d => if h : d ∈ Finset.Icc 1 3 then
          (idealSolitonPMF hK ⟨d, h⟩).toReal else 0) 2 =
        ltReleaseProb 3 (idealSoliton 3) 2 := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd' := Finset.mem_Icc.mp hd
      have hm : d ∈ Finset.Icc 1 3 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp only [hm, ↓reduceDIte, idealSolitonPMF_toReal]
    rw [hw]
    simpa using idealSoliton_release_prob_eq (K := 3) (L := 2) (by decide) (by decide)
  exact ⟨by decide, by decide, hzero, hsucc⟩

end CslibFrontierTests.Code.LTCodes
