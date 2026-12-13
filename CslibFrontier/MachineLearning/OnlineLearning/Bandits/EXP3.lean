/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.Bandits.EXP3Gamma
public import CslibFrontier.MachineLearning.OnlineLearning.Bandits.ImportanceWeighted
public import CslibFrontier.MachineLearning.OnlineLearning.Hedge
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Probability.PMF.Simplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Loss-based `EXP3` for adversarial multi-armed bandits

This module formalizes **loss-based pure-exponential `EXP3`** (`exp3Policy`,
[BubeckCesaBianchi2012, §3.1, Theorem 3.1], locator not re-verified against primary PDF) as a
genuine partial-information `RandomizedPolicy` taking only `List (BanditStep ι)` as input, and
re-exports the shared importance-weighted estimator (`Bandits.ImportanceWeighted`) and reward-based
`γ`-mixed `Exp3` (`Bandits.EXP3Gamma`).

Along every realized arm trajectory, `exp3Policy η` updates weights multiplicatively by
`exp (-η ℓ̃_t(i))` with no uniform mixing, so its weights and probabilities coincide with
`OnlineLearning.Experts.weight` / `prob` for `hedgeFactor η` (`exp3Weight_eq_experts_weight`,
`exp3Prob_eq_experts_prob`). Averaging the nonnegative-loss Hedge inequality
`Experts.hedge_regret_le_of_nonneg` over `trajectoryPMF` yields
`E.pseudoRegret (exp3Policy η) T ≤ η T K / 2 + ln K / η` (`exp3_pseudoRegret_le`), and tuning
`η = √(2 ln K / (T K))` (`exp3Rate`) gives `E.pseudoRegret ≤ √(2 T K ln K)` for every horizon
`T : ℕ` (`exp3_pseudoRegret_le_sqrt`).

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.Bandits.exp3Weight`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.exp3Prob`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.exp3Policy`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.exp3Rate`: loss-based `EXP3` and its tuned rate
  `√(2 ln K / (T K))`.

## Main results

* `Cslib.MachineLearning.OnlineLearning.Bandits.exp3_regret_le_sq`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.exp3_pseudoRegret_le`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.exp3_pseudoRegret_le_sqrt`: finite-time second-order
  and `√(2 T K ln K)` pseudo-regret bounds of loss-based `EXP3`
  ([BubeckCesaBianchi2012, Theorem 3.1], locator not re-verified against primary PDF).

## References

* [P. Auer, N. Cesa-Bianchi, Y. Freund, R. E. Schapire, *The Nonstochastic Multiarmed Bandit
  Problem*][AuerCesaBianchiFreundSchapire2002]
* [S. Bubeck, N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-Armed Bandit
  Problems*][BubeckCesaBianchi2012]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.Bandits

open Finset Real
open scoped BigOperators

/-! ### Loss-based `EXP3` ([BubeckCesaBianchi2012, Theorem 3.1]) -/

section LossEXP3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One-round multiplicative weight update of loss-based `EXP3` from a bandit observation `step`. -/
private noncomputable def exp3Step (η : ℝ) (w : ι → ℝ) (step : BanditStep ι) (i : ι) : ℝ :=
  w i * Experts.hedgeFactor η (importanceWeightedEst (fun j => w j / ∑ k, w k) step i)

/-- Cumulative exponential weights of loss-based `EXP3` after observing transcript `hist`. -/
noncomputable def exp3Weight (η : ℝ) (hist : List (BanditStep ι)) : ι → ℝ :=
  hist.foldl (exp3Step η) (fun _ => 1)

/-- Arm-selection probability distribution of loss-based `EXP3` after observing `hist`. -/
noncomputable def exp3Prob (η : ℝ) (hist : List (BanditStep ι)) (i : ι) : ℝ :=
  exp3Weight η hist i / ∑ j, exp3Weight η hist j

@[simp]
theorem exp3Weight_nil (η : ℝ) (i : ι) :
    exp3Weight η ([] : List (BanditStep ι)) i = 1 := by
  simp [exp3Weight]

theorem exp3Weight_append_singleton (η : ℝ) (hist : List (BanditStep ι)) (step : BanditStep ι)
    (i : ι) :
    exp3Weight η (hist ++ [step]) i =
      exp3Weight η hist i *
        Experts.hedgeFactor η (importanceWeightedEst (exp3Prob η hist) step i) := by
  simp [exp3Weight, exp3Step, exp3Prob]

theorem exp3Weight_pos (η : ℝ) (hist : List (BanditStep ι)) (i : ι) :
    0 < exp3Weight η hist i := by
  induction hist using List.reverseRecOn with
  | nil => simp
  | append_singleton hist step ih =>
    rw [exp3Weight_append_singleton, Experts.hedgeFactor_apply]
    exact mul_pos ih (exp_pos _)

theorem sum_exp3Weight_pos [Nonempty ι] (η : ℝ) (hist : List (BanditStep ι)) :
    0 < ∑ j, exp3Weight η hist j :=
  sum_pos (fun j _ => exp3Weight_pos η hist j) univ_nonempty

theorem exp3Prob_pos [Nonempty ι] (η : ℝ) (hist : List (BanditStep ι)) (i : ι) :
    0 < exp3Prob η hist i :=
  div_pos (exp3Weight_pos η hist i) (sum_exp3Weight_pos η hist)

theorem exp3Prob_nonneg (η : ℝ) (hist : List (BanditStep ι)) (i : ι) :
    0 ≤ exp3Prob η hist i :=
  div_nonneg (exp3Weight_pos η hist i).le (sum_nonneg fun j _ => (exp3Weight_pos η hist j).le)

@[simp]
theorem exp3Prob_nil (η : ℝ) (i : ι) :
    exp3Prob η ([] : List (BanditStep ι)) i = 1 / Fintype.card ι := by
  simp [exp3Prob]

theorem sum_exp3Prob [Nonempty ι] (η : ℝ) (hist : List (BanditStep ι)) :
    ∑ i, exp3Prob η hist i = 1 := by
  simp only [exp3Prob, ← sum_div]
  exact div_self (sum_exp3Weight_pos η hist).ne'

/-- Loss-based `EXP3` as a partial-information `RandomizedPolicy`
([BubeckCesaBianchi2012, §3.1], locator not re-verified against primary PDF). -/
noncomputable def exp3Policy [Nonempty ι] (η : ℝ) : RandomizedPolicy ι where
  play hist := Cslib.Probability.PMF.ofRealWeights ⟨exp3Prob_nonneg η hist, sum_exp3Prob η hist⟩

@[simp]
theorem toReal_exp3Policy_play [Nonempty ι] (η : ℝ) (hist : List (BanditStep ι)) (i : ι) :
    ((exp3Policy η).play hist i).toReal = exp3Prob η hist i :=
  Cslib.Probability.PMF.ofRealWeights_toReal _ i

/-- Sequence of importance-weighted loss vectors reconstructed along an infinite arm sequence
`I : ℕ → ι` on loss table `ℓ : ℕ → ι → ℝ`. -/
noncomputable def exp3EstLossSeq (η : ℝ) (ℓ : ℕ → ι → ℝ) (I : ℕ → ι) (t : ℕ) : ι → ℝ :=
  importanceWeightedEst (exp3Prob η (List.ofFn fun r : Fin t => ⟨I r, ℓ r (I r)⟩))
    ⟨I t, ℓ t (I t)⟩

theorem exp3EstLossSeq_apply (η : ℝ) (ℓ : ℕ → ι → ℝ) (I : ℕ → ι) (t : ℕ) (i : ι) :
    exp3EstLossSeq η ℓ I t i =
      importanceWeightedEst (exp3Prob η (List.ofFn fun r : Fin t => ⟨I r, ℓ r (I r)⟩))
        ⟨I t, ℓ t (I t)⟩ i := by
  rw [exp3EstLossSeq]

/-- Along every realized arm sequence `I`, `exp3Weight` equals `Experts.weight` for `hedgeFactor η`
on the estimated loss sequence `exp3EstLossSeq`. -/
theorem exp3Weight_eq_experts_weight (η : ℝ) (ℓ : ℕ → ι → ℝ) (I : ℕ → ι) (t : ℕ) :
    exp3Weight η (List.ofFn fun r : Fin t => ⟨I r, ℓ r (I r)⟩) =
      Experts.weight (Experts.hedgeFactor η) (exp3EstLossSeq η ℓ I) t := by
  induction t with
  | zero =>
    funext i
    simp [Experts.weight_zero]
  | succ t ih =>
    funext i
    rw [List.ofFn_succ_last, exp3Weight_append_singleton, Experts.weight_succ, ← ih]
    rfl

/-- Along every realized arm sequence `I`, `exp3Prob` equals `Experts.prob` for `hedgeFactor η` on
`exp3EstLossSeq`. -/
theorem exp3Prob_eq_experts_prob (η : ℝ) (ℓ : ℕ → ι → ℝ) (I : ℕ → ι) (t : ℕ) :
    exp3Prob η (List.ofFn fun r : Fin t => ⟨I r, ℓ r (I r)⟩) =
      Experts.prob (Experts.hedgeFactor η) (exp3EstLossSeq η ℓ I) t := by
  funext i
  simp only [exp3Prob, Experts.prob, Experts.potential, exp3Weight_eq_experts_weight]

/-- Expected cumulative estimated loss of arm `i` equals its true cumulative loss
`∑_{t < T} ℓ t i`. -/
private theorem expected_sum_estLoss_eq [Nonempty ι] (η : ℝ) (ℓ : ℕ → ι → ℝ) (T : ℕ) (i : ι) :
    (∑ traj : Fin T → ι, (trajectoryPMF (exp3Policy η) ℓ T traj).toReal *
      ∑ t : Fin T, importanceWeightedEst (exp3Prob η (prefixHistory ℓ traj t.val t.isLt.le))
        ⟨traj t, ℓ t (traj t)⟩ i) =
      ∑ t ∈ range T, ℓ t i :=
  expected_sum_importanceWeightedEst_eq (exp3Policy η) (exp3Prob η)
    (toReal_exp3Policy_play η) (fun hist a => (exp3Prob_pos η hist a).ne') ℓ T i

/-- Expected cumulative variance proxy `∑_t ℓ_t(I_t)² / p_t(I_t)` equals `∑_{t < T} ∑_a ℓ_t(a)²`. -/
private theorem expected_sum_sq_div_prob_eq [Nonempty ι] (η : ℝ) (ℓ : ℕ → ι → ℝ) (T : ℕ) :
    (∑ traj : Fin T → ι, (trajectoryPMF (exp3Policy η) ℓ T traj).toReal *
      ∑ t : Fin T,
        ℓ t (traj t) ^ 2 / exp3Prob η (prefixHistory ℓ traj t.val t.isLt.le) (traj t)) =
      ∑ t ∈ range T, ∑ a : ι, ℓ t a ^ 2 :=
  expected_sum_sq_div_probFn_eq (exp3Policy η) (exp3Prob η)
    (toReal_exp3Policy_play η) (fun hist a => (exp3Prob_pos η hist a).ne') ℓ T

/-- Pathwise Hedge inequality along a realized arm trajectory `traj` for loss-based `EXP3`. -/
private theorem exp3_pathwise_le_sq [Nonempty ι] {η : ℝ} (hη : 0 < η) {ℓ : ℕ → ι → ℝ} {T : ℕ}
    (hℓ : ∀ s < T, ∀ a, 0 ≤ ℓ s a) (traj : Fin T → ι) (i : ι) :
    (∑ t : Fin T, ℓ t (traj t)) ≤
      (∑ t : Fin T, importanceWeightedEst (exp3Prob η (prefixHistory ℓ traj t.val t.isLt.le))
        ⟨traj t, ℓ t (traj t)⟩ i) +
        (η / 2) * (∑ t : Fin T,
          ℓ t (traj t) ^ 2 / exp3Prob η (prefixHistory ℓ traj t.val t.isLt.le) (traj t)) +
        log (Fintype.card ι) / η := by
  let I : ℕ → ι := fun s => if hs : s < T then traj ⟨s, hs⟩ else i
  have hpre : ∀ t : Fin T,
      (List.ofFn fun r : Fin t.val => (⟨I r, ℓ r (I r)⟩ : BanditStep ι)) =
        prefixHistory ℓ traj t.val t.isLt.le := fun t => by
    rw [prefixHistory_def]
    congr 1
    funext r
    have hr : r.val < T := r.isLt.trans t.isLt
    simp [I, hr]
  have hest_nonneg : ∀ s < T, ∀ j, 0 ≤ exp3EstLossSeq η ℓ I s j := fun s hs j =>
    importanceWeightedEst_nonneg (exp3Prob_nonneg η _ _) (hℓ s hs (I s)) j
  have hest (t : Fin T) : exp3EstLossSeq η ℓ I t =
      importanceWeightedEst (exp3Prob η (prefixHistory ℓ traj t.val t.isLt.le))
        ⟨traj t, ℓ t (traj t)⟩ := by
    rw [exp3EstLossSeq, hpre t, show I t.val = traj t by simp [I, t.isLt]]
  have hprob (t : Fin T) : Experts.prob (Experts.hedgeFactor η) (exp3EstLossSeq η ℓ I) t =
      exp3Prob η (prefixHistory ℓ traj t.val t.isLt.le) := by
    rw [← exp3Prob_eq_experts_prob, hpre t]
  have hp (hist : List (BanditStep ι)) (a : ι) : exp3Prob η hist a ≠ 0 :=
    (exp3Prob_pos η hist a).ne'
  simpa only [← Fin.sum_univ_eq_sum_range, hprob, hest, sum_mul_importanceWeightedEst (hp _ _),
    sum_mul_sq_importanceWeightedEst (hp _ _)] using
    Experts.hedge_regret_le_of_nonneg (T := T) hη hest_nonneg i

/-- **Second-order regret of `EXP3`** (step of [BubeckCesaBianchi2012, Theorem 3.1], locator not
re-verified against primary PDF): for any `η > 0`, nonnegative losses `ℓ`, and arm `i`,
`𝔼[∑_{t < T} ℓ_t(I_t)] ≤ ∑_{t < T} ℓ_t(i) + (η / 2) ∑_{t < T} ∑_a ℓ_t(a)² + ln K / η`. -/
theorem exp3_regret_le_sq [Nonempty ι] {η : ℝ} (hη : 0 < η) {ℓ : ℕ → ι → ℝ} {T : ℕ}
    (hℓ : ∀ s < T, ∀ a, 0 ≤ ℓ s a) (i : ι) :
    expectedTotal (exp3Policy η) ℓ T ≤
      ∑ t ∈ range T, ℓ t i + (η / 2) * ∑ t ∈ range T, ∑ a : ι, ℓ t a ^ 2 +
        log (Fintype.card ι) / η := by
  rw [expectedTotal_def]
  calc ∑ traj : Fin T → ι, (trajectoryPMF (exp3Policy η) ℓ T traj).toReal *
        ∑ t : Fin T, ℓ t (traj t)
      ≤ ∑ traj : Fin T → ι, (trajectoryPMF (exp3Policy η) ℓ T traj).toReal *
          ((∑ t : Fin T, importanceWeightedEst (exp3Prob η (prefixHistory ℓ traj t.val t.isLt.le))
            ⟨traj t, ℓ t (traj t)⟩ i) +
            (η / 2) * (∑ t : Fin T,
              ℓ t (traj t) ^ 2 / exp3Prob η (prefixHistory ℓ traj t.val t.isLt.le) (traj t)) +
            log (Fintype.card ι) / η) :=
        sum_le_sum fun traj _ =>
          mul_le_mul_of_nonneg_left (exp3_pathwise_le_sq hη hℓ traj i) ENNReal.toReal_nonneg
    _ = ∑ t ∈ range T, ℓ t i + (η / 2) * ∑ t ∈ range T, ∑ a : ι, ℓ t a ^ 2 +
          log (Fintype.card ι) / η := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
        congr 1
        congr 1
        · exact expected_sum_estLoss_eq η ℓ T i
        · rw [← expected_sum_sq_div_prob_eq η ℓ T, mul_sum]
          exact sum_congr rfl fun _ _ => by ring

/-- **Untuned pseudo-regret of `EXP3`** ([BubeckCesaBianchi2012, proof of Theorem 3.1], locator not
re-verified against primary PDF): for `[0, 1]`-bounded losses and any `η > 0`,
`E.pseudoRegret (exp3Policy η) T ≤ η * T * K / 2 + ln K / η`. -/
theorem exp3_pseudoRegret_le [Nonempty ι] (E : ObliviousBandit ι) {η : ℝ} (hη : 0 < η) (T : ℕ) :
    E.pseudoRegret (exp3Policy η) T ≤
      η * T * Fintype.card ι / 2 + log (Fintype.card ι) / η := by
  refine E.pseudoRegret_le_of_forall fun i => ?_
  rw [E.regretAt_def]
  have hsq_le : ∑ t ∈ range T, ∑ a : ι, E.loss t a ^ 2 ≤ T * Fintype.card ι := by
    calc ∑ t ∈ range T, ∑ a : ι, E.loss t a ^ 2
        ≤ ∑ _t ∈ range T, ∑ _a : ι, (1 : ℝ) := sum_le_sum fun t _ => sum_le_sum fun a _ => by
          have h01 := E.mem_unitInterval t a
          nlinarith [h01.1, h01.2]
      _ = T * Fintype.card ι := by simp
  have hmain := exp3_regret_le_sq (T := T) hη (fun s _ a => (E.mem_unitInterval s a).1) i
  linarith [mul_le_mul_of_nonneg_left hsq_le (by positivity : (0 : ℝ) ≤ η / 2)]

/-- Horizon-tuned learning rate `√(2 ln K / (T K))` for loss-based `EXP3` (`1` in the trivial cases
`K ≤ 1` or `T = 0`). -/
noncomputable def exp3Rate (K T : ℕ) : ℝ :=
  if K ≤ 1 ∨ T = 0 then 1 else √(2 * log K / (T * K))

theorem exp3Rate_of_two_le {K T : ℕ} (hK : 2 ≤ K) (hT : 0 < T) :
    exp3Rate K T = √(2 * log K / (T * K)) := by
  have hnot : ¬ (K ≤ 1 ∨ T = 0) := by omega
  simp [exp3Rate, hnot]

/-- **Pseudo-regret of `EXP3`** ([BubeckCesaBianchi2012, Theorem 3.1, eq. (3.2)], locator not
re-verified against primary PDF): on any `K`-armed oblivious bandit environment `E` with `[0, 1]`
losses and any horizon `T : ℕ`, `EXP3` with learning rate `exp3Rate K T` satisfies
`E.pseudoRegret ≤ √(2 T K ln K)`. -/
theorem exp3_pseudoRegret_le_sqrt [Nonempty ι] (E : ObliviousBandit ι) (T : ℕ) :
    E.pseudoRegret (exp3Policy (exp3Rate (Fintype.card ι) T)) T ≤
      √(2 * T * Fintype.card ι * log (Fintype.card ι)) := by
  set K := Fintype.card ι with hKdef
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · refine E.pseudoRegret_le_of_forall fun i => ?_
    simp [E.regretAt_def]
  by_cases hK : K ≤ 1
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hK
    refine (E.pseudoRegret_le_of_forall fun i => ?_).trans (sqrt_nonneg _)
    rw [E.regretAt_def, expectedTotal_eq_sum_of_subsingleton, sub_self]
  · have hK2 : 2 ≤ K := by omega
    have hL : 0 < log K := log_pos (by exact_mod_cast hK2)
    have hTK : (0 : ℝ) < T * K := by positivity
    rw [exp3Rate_of_two_le hK2 hT]
    have hη_eq : √(2 * log K / (T * K)) = √(log K / ((T * K : ℝ) / 2)) := by
      congr 1; ring
    have hη : 0 < √(2 * log K / (T * K)) := sqrt_pos.mpr (div_pos (by positivity) hTK)
    refine (exp3_pseudoRegret_le E hη T).trans_eq ?_
    rw [← hKdef, hη_eq]
    have hbal := Real.sqrt_div_mul_add_div_sqrt_div hL (by positivity : (0 : ℝ) < (T * K : ℝ) / 2)
    have hrhs : 2 * √((T * K : ℝ) / 2 * log K) = √(2 * T * K * log K) := by
      have h2 : (2 : ℝ) = √4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
      calc 2 * √((T * K : ℝ) / 2 * log K)
          = √4 * √((T * K : ℝ) / 2 * log K) := congrArg (· * _) h2
        _ = √(4 * ((T * K : ℝ) / 2 * log K)) := (sqrt_mul (by norm_num) _).symm
        _ = √(2 * T * K * log K) := by congr 1; ring
    linarith

end LossEXP3

end Cslib.MachineLearning.OnlineLearning.Bandits
