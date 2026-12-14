/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PIR.SmoothConverse.Concrete
import CslibFrontier.Crypto.Game.CloseTo
import Mathlib.Tactic.FinCases

/-!
# Concrete tests for PIR smooth-code converse bounds and threshold attacks

Private behavioral tests (`0` exported declarations) exercising:
* `Cslib.Crypto.Protocols.PIR.not_indistinguishableWithin_serverPrivacyGame_of_sep` on
  `echoQueryPIR`;
* `Cslib.Crypto.Protocols.PIR.not_serverPrivacyGame_indistinguishableWithin_of_card_lt` on zero
  (`Fin 5`) and non-constant positive (`Fin 17`, `δ 0 0 = 1 / 2`) concrete error surfaces;
* `Cslib.Crypto.Protocols.PIR.isStatPrivateAt_of_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.PIR.indistinguishableWithin_serverPrivacyGame_of_isStatPrivate`, and
  `Cslib.Crypto.Protocols.PIR.isSmoothDecoder_of_indistinguishableWithin` on a 3-index Bernoulli
  scheme (`1 / 2, 1 / 4, 3 / 4`) that satisfies `1 / 4`-privacy around `i₀ = 0` and pairwise
  `1 / 2`-privacy while failing both `0`-privacy around `i₀ = 0` and pairwise `1 / 4`-privacy
  (`1 / 2 > 1 / 4`).
-/

set_option linter.privateModule false

namespace Cslib.Crypto.Protocols.ConcretePirSmoothConverseTests

open Cslib.Crypto
open Cslib.Crypto.Protocols.PIR
open scoped NNReal ENNReal

/-- Single-server fixture whose query sends `i : ι` in the clear and returns `x q`. -/
private def echoQueryPIR (ι : Type) : Scheme ι Unit PUnit ι Bool Bool where
  query i := pure (PUnit.unit, fun _ => i)
  answer _ x q := x q
  reconstruct _ _ ans := ans ()

private theorem isCorrect_echoQueryPIR (ι : Type) : (echoQueryPIR ι).IsCorrect :=
  (echoQueryPIR ι).isCorrect_iff_eval_run.mpr fun x i => by
    rw [IndexedScheme.eval_run]
    simp [echoQueryPIR, ProbComp.eval_pure, PMF.map, PMF.pure_bind]

private theorem support_serverQuery_echoQuery {ι : Type} (i q : ι)
    (hq : q ∈ (ProbComp.eval ((echoQueryPIR ι).serverQuery () i)).support) : q = i := by
  rw [IndexedScheme.eval_serverQuery] at hq
  simp only [echoQueryPIR, ProbComp.eval_pure, PMF.map, Function.comp_def, PMF.pure_bind,
    PMF.support_pure, Set.mem_singleton_iff] at hq
  exact hq

private theorem pir_echoQuery_and_converse_threshold_broken :
    (echoQueryPIR (Fin 5)).IsCorrect ∧
    ¬ Game.IndistinguishableWithin
        (serverPrivacyGame (echoQueryPIR (Fin 5)) () 0)
        (serverPrivacyGame (echoQueryPIR (Fin 5)) () 1)
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ (∀ s i₀ i₁, Game.IndistinguishableWithin
        (serverPrivacyGame (echoQueryPIR (Fin 5)) s i₀)
        (serverPrivacyGame (echoQueryPIR (Fin 5)) s i₁)
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (0 : ℝ≥0))) := by
  refine ⟨isCorrect_echoQueryPIR (Fin 5), ?_, ?_⟩
  · refine not_indistinguishableWithin_serverPrivacyGame_of_sep
      (p := fun q : Fin 5 => decide (q = 1)) (n := 0) (r := ()) ?_ ?_ trivial (by norm_num)
    · intro q hq
      rw [support_serverQuery_echoQuery 0 q hq]
      decide
    · intro q hq
      rw [support_serverQuery_echoQuery 1 q hq]
      decide
  · exact not_serverPrivacyGame_indistinguishableWithin_of_card_lt (echoQueryPIR (Fin 5))
      (n := 0) (r := ()) (ε := 1 / 2) (by norm_num) (isCorrect_echoQueryPIR (Fin 5)).recovers
      (by norm_num) (fun _ => trivial)

private theorem pir_nonzero_delta_threshold_concrete :
    ¬ (∀ s i₀ i₁, Game.IndistinguishableWithin
        (serverPrivacyGame (echoQueryPIR (Fin 17)) s i₀)
        (serverPrivacyGame (echoQueryPIR (Fin 17)) s i₁)
        (fun (_ : ℕ) (_ : ℕ) _ => True)
        (fun n _ => if n = 0 then (1 / 2 : ℝ≥0) else 1)) :=
  not_serverPrivacyGame_indistinguishableWithin_of_card_lt (echoQueryPIR (Fin 17))
    (n := 0) (r := 0) (ε := 1 / 2) (by norm_num) (isCorrect_echoQueryPIR (Fin 17)).recovers
    (by norm_num) (fun _ => trivial)

private noncomputable def threeIndexCoinBias (i : Fin 3) : ℚ :=
  if i = 0 then 1 / 2 else if i = 1 then 1 / 4 else 3 / 4

private noncomputable def threeIndexCoinPIR :
    Scheme (Fin 3) Unit Bool Bool (Option (Fin 3 → Bool)) Bool where
  query i := do
    let q ← ProbComp.bernoulliRat (threeIndexCoinBias i)
    let guess ← ProbComp.bernoulliRat (1 / 2)
    pure (guess, fun _ => q)
  answer _ x q := if q then some x else none
  reconstruct i guess ans := match ans () with | some x => x i | none => guess

private theorem eval_serverQuery_threeIndexCoinPIR (i : Fin 3) :
    ProbComp.eval (threeIndexCoinPIR.serverQuery () i) =
      ProbComp.eval (ProbComp.bernoulliRat (threeIndexCoinBias i)) := by
  rw [IndexedScheme.eval_serverQuery]
  simp only [threeIndexCoinPIR, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
    PMF.pure_map, PMF.bind_const, PMF.bind_pure]

private theorem toReal_bernoulliRat_threeIndexCoinBias (i : Fin 3) :
    (ProbComp.eval (ProbComp.bernoulliRat (threeIndexCoinBias i)) true).toReal =
      (threeIndexCoinBias i : ℝ) := by
  have hmem : threeIndexCoinBias i ∈ Set.Icc (0 : ℚ) 1 := by
    fin_cases i <;> norm_num [threeIndexCoinBias]
  exact ProbComp.toReal_eval_bernoulliRat_true_of_mem_Icc hmem.1 hmem.2

private theorem toReal_serverQuery_threeIndexCoinPIR (i : Fin 3) :
    (ProbComp.eval (threeIndexCoinPIR.serverQuery () i) true).toReal =
      (threeIndexCoinBias i : ℝ) := by
  rw [eval_serverQuery_threeIndexCoinPIR, toReal_bernoulliRat_threeIndexCoinBias]

private theorem indistinguishableWithin_threeIndexCoinPIR_ref :
    ∀ s i, Game.IndistinguishableWithin
      (serverPrivacyGame threeIndexCoinPIR s i)
      (serverPrivacyGame threeIndexCoinPIR s 0)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) := by
  intro s i n _ adv _
  rcases s with ⟨⟩
  refine advantage_serverPrivacyGame_le_of_closeTo ?_ adv n
  rw [Game.closeTo_iff_advantage_le, Game.advantage, ← NNReal.coe_le_coe, coe_nnDist]
  change dist (Game.succProbability (ProbComp.eval (threeIndexCoinPIR.serverQuery () i)) : ℝ)
    (Game.succProbability (ProbComp.eval (threeIndexCoinPIR.serverQuery () 0)) : ℝ) ≤ 1 / 4
  simp only [Game.succProbability, Real.dist_eq]
  change |(ProbComp.eval (threeIndexCoinPIR.serverQuery () i) true).toReal -
    (ProbComp.eval (threeIndexCoinPIR.serverQuery () 0) true).toReal| ≤ 1 / 4
  rw [toReal_serverQuery_threeIndexCoinPIR, toReal_serverQuery_threeIndexCoinPIR]
  fin_cases i <;> norm_num [threeIndexCoinBias]

private theorem eval_run_threeIndexCoinPIR (x : Fin 3 → Bool) (i : Fin 3) :
    ProbComp.eval (threeIndexCoinPIR.run x i) =
      (ProbComp.eval (ProbComp.bernoulliRat (threeIndexCoinBias i))).bind fun q =>
        if q then PMF.pure (x i) else ProbComp.eval (ProbComp.bernoulliRat (1 / 2)) := by
  rw [IndexedScheme.eval_run]
  simp only [threeIndexCoinPIR, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind]
  refine congrArg _ (funext fun q => ?_)
  cases q
  · simp [PMF.pure_map, PMF.bind_pure]
  · simp [PMF.pure_map, PMF.bind_const]

private theorem recovers_threeIndexCoinPIR : threeIndexCoinPIR.Recovers (1 / 8) := by
  intro x i
  rw [eval_run_threeIndexCoinPIR, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, PMF.pure_apply_self, mul_one]
  have hne : (ProbComp.eval (ProbComp.bernoulliRat (1 / 2)) (x i) : ℝ≥0∞) ≠ ⊤ :=
    PMF.apply_ne_top _ _
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) hne),
    ENNReal.toReal_mul, ProbComp.toReal_eval_bernoulliRat_false,
    toReal_bernoulliRat_threeIndexCoinBias]
  have hguess : (ProbComp.eval (ProbComp.bernoulliRat (1 / 2)) (x i)).toReal = 1 / 2 := by
    cases x i
    · rw [ProbComp.toReal_eval_bernoulliRat_false]; norm_num
    · rw [ProbComp.toReal_eval_bernoulliRat_true_of_mem_Icc (by norm_num) (by norm_num)]; norm_num
  have hge : (1 / 4 : ℝ) ≤ threeIndexCoinBias i := by
    fin_cases i <;> norm_num [threeIndexCoinBias]
  have hmax : min (max (threeIndexCoinBias i : ℝ) 0) 1 = threeIndexCoinBias i := by
    fin_cases i <;> norm_num [threeIndexCoinBias]
  rw [hguess, hmax]
  linarith

private theorem pir_threeIndexCoin_ref_vs_pairwise :
    threeIndexCoinPIR.IsStatPrivateAt 0 (1 / 4 : ℝ≥0) ∧
    ¬ threeIndexCoinPIR.IsStatPrivate (1 / 4 : ℝ≥0) ∧
    ¬ threeIndexCoinPIR.IsStatPrivateAt 0 (0 : ℝ≥0) ∧
    threeIndexCoinPIR.IsStatPrivate (1 / 2 : ℝ≥0) ∧
    Game.IndistinguishableWithin
      (serverPrivacyGame threeIndexCoinPIR () 2)
      (serverPrivacyGame threeIndexCoinPIR () 1)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    Code.IsSmoothDecoder (smoothCode threeIndexCoinPIR 0) 1 2 0
      (smoothDecoder threeIndexCoinPIR 0) := by
  have href : threeIndexCoinPIR.IsStatPrivateAt 0 (1 / 4 : ℝ≥0) :=
    isStatPrivateAt_of_indistinguishableWithin (n := 0) (r := ()) (fun _ => trivial)
      indistinguishableWithin_threeIndexCoinPIR_ref
  have hpair_half : threeIndexCoinPIR.IsStatPrivate (1 / 2 : ℝ≥0) := fun s i i' => by
    have hsum : ((1 / 4 : ℝ≥0) : ℝ≥0∞) + ((1 / 4 : ℝ≥0) : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_add]
      norm_num
    simpa only [hsum] using (href s i).trans (href s i').symm
  refine ⟨href, ?_, ?_, hpair_half,
    indistinguishableWithin_serverPrivacyGame_of_isStatPrivate hpair_half () 2 1, ?_⟩
  · intro hpriv
    have h21 := hpriv () 2 1 {true}
    rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at h21
    have h21r := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, ENNReal.coe_ne_top⟩) h21
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.coe_ne_top,
      ENNReal.coe_toReal,
      toReal_serverQuery_threeIndexCoinPIR, toReal_serverQuery_threeIndexCoinPIR] at h21r
    norm_num [threeIndexCoinBias] at h21r
  · intro hzero
    have h20 := hzero () 2 {true}
    rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton,
      ENNReal.coe_zero, add_zero] at h20
    have h20r := ENNReal.toReal_mono (PMF.apply_ne_top _ _) h20
    rw [toReal_serverQuery_threeIndexCoinPIR, toReal_serverQuery_threeIndexCoinPIR] at h20r
    norm_num [threeIndexCoinBias] at h20r
  · have hsm := isSmoothDecoder_of_indistinguishableWithin threeIndexCoinPIR 0 (n := 0) (r := ())
      (fun _ => trivial) indistinguishableWithin_threeIndexCoinPIR_ref recovers_threeIndexCoinPIR
    rw [Fintype.card_unique] at hsm
    norm_num at hsm
    exact hsm

end Cslib.Crypto.Protocols.ConcretePirSmoothConverseTests
