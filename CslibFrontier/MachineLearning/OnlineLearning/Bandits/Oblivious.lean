/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.Bandits.Basic
import CslibFrontier.Probability.Azuma
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.Linarith

/-!
# Oblivious-adversarial multi-armed bandit protocol

An oblivious adversary fixes a feedback table `env : ℕ → ι → ℝ` (losses or rewards, typically in
`[0, 1]`) before interaction begins. Running a `RandomizedPolicy ι` for `T` rounds induces the
sequential arm-trajectory distribution `trajectoryPMF pol env T : PMF (Fin T → ι)` and expected
cumulative feedback `expectedTotal pol env T` ([AuerCesaBianchiFreundSchapire2002, §2];
[BubeckCesaBianchi2012, §1.1, §3]).

Since the best single-arm comparator is deterministic against an oblivious environment, expected
regret coincides with pseudo-regret (`ObliviousBandit.pseudoRegret_eq_expectedRegret`,
`ObliviousBandit.pseudoRegret_eq_sup_regretAt`). This module also provides the trajectory prefix
helper `prefixHistory` and reward-table regret definitions `bestCumReward` /
`obliviousRewardRegret` used by loss-based and reward-based `EXP3`.

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.Bandits.historyOfArms`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.prefixHistory`: transcript reconstruction along an
  oblivious feedback table.
* `Cslib.MachineLearning.OnlineLearning.Bandits.trajectoryPMF`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.expectedTotal`: sequential arm-trajectory `PMF` and
  expected cumulative feedback on an oblivious table.
* `Cslib.MachineLearning.OnlineLearning.Bandits.ObliviousBandit`: `[0, 1]`-loss oblivious
  adversarial bandit environment and its regret / pseudo-regret.
* `Cslib.MachineLearning.OnlineLearning.Bandits.bestCumReward`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.obliviousRewardRegret`: hindsight maximum cumulative
  reward and expected weak regret on oblivious reward tables.

## Main results

* `Cslib.MachineLearning.OnlineLearning.Bandits.expectedTotal_succ`: one-step conditional
  expectation recursion for `expectedTotal`.
* `Cslib.MachineLearning.OnlineLearning.Bandits.expectedTotal_eq_sum_of_subsingleton`: single-arm
  boundary identity.
* `Cslib.MachineLearning.OnlineLearning.Bandits.ObliviousBandit.pseudoRegret_eq_expectedRegret`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.ObliviousBandit.pseudoRegret_eq_sup_regretAt`:
  equivalence of oblivious expected regret, pseudo-regret, and worst-comparator regret.

## References

* [P. Auer, N. Cesa-Bianchi, Y. Freund, R. E. Schapire, *The Nonstochastic Multiarmed Bandit
  Problem*][AuerCesaBianchiFreundSchapire2002]
* [S. Bubeck, N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-Armed Bandit
  Problems*][BubeckCesaBianchi2012]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.Bandits

open Finset
open scoped BigOperators

/-! ### Oblivious-adversarial bandit protocol -/

section Oblivious

/-- Reconstruct the bandit transcript observed along arm sequence `traj : Fin T → ι` against an
oblivious feedback table `env : ℕ → ι → ℝ`. Only `env t (traj t)` is recorded at round `t`. -/
def historyOfArms {ι : Type*} (env : ℕ → ι → ℝ) {T : ℕ} (traj : Fin T → ι) :
    List (BanditStep ι) :=
  List.ofFn fun t => ⟨traj t, env t (traj t)⟩

theorem historyOfArms_def {ι : Type*} (env : ℕ → ι → ℝ) {T : ℕ} (traj : Fin T → ι) :
    historyOfArms env traj = List.ofFn fun t => ⟨traj t, env t (traj t)⟩ := by
  rw [historyOfArms]

@[simp]
theorem historyOfArms_zero {ι : Type*} (env : ℕ → ι → ℝ) (traj : Fin 0 → ι) :
    historyOfArms env traj = [] := by
  simp [historyOfArms]

theorem historyOfArms_snoc {ι : Type*} (env : ℕ → ι → ℝ) {T : ℕ} (traj : Fin T → ι) (a : ι) :
    historyOfArms env (Fin.snoc (α := fun _ => ι) traj a) =
      historyOfArms env traj ++ [⟨a, env T a⟩] := by
  rw [historyOfArms, List.ofFn_succ']
  simp [historyOfArms, Fin.snoc_castSucc, Fin.snoc_last]

@[simp]
theorem length_historyOfArms {ι : Type*} (env : ℕ → ι → ℝ) {T : ℕ} (traj : Fin T → ι) :
    (historyOfArms env traj).length = T := by
  simp [historyOfArms]

/-- Prefix of a finite trajectory `traj : Fin T → ι` of length `s ≤ T` against oblivious feedback
table `env : ℕ → ι → ℝ`. -/
def prefixHistory {ι : Type*} (env : ℕ → ι → ℝ) {T : ℕ} (traj : Fin T → ι) (s : ℕ) (hs : s ≤ T) :
    List (BanditStep ι) :=
  List.ofFn fun r : Fin s => ⟨traj ⟨r.val, r.isLt.trans_le hs⟩,
    env r.val (traj ⟨r.val, r.isLt.trans_le hs⟩)⟩

theorem prefixHistory_def {ι : Type*} (env : ℕ → ι → ℝ) {T : ℕ} (traj : Fin T → ι) (s : ℕ)
    (hs : s ≤ T) :
    prefixHistory env traj s hs =
      List.ofFn fun r : Fin s => ⟨traj ⟨r.val, r.isLt.trans_le hs⟩,
        env r.val (traj ⟨r.val, r.isLt.trans_le hs⟩)⟩ := by
  rw [prefixHistory]

@[simp]
theorem prefixHistory_zero {ι : Type*} (env : ℕ → ι → ℝ) {T : ℕ} (traj : Fin T → ι)
    (h0 : 0 ≤ T) :
    prefixHistory env traj 0 h0 = [] := by
  simp [prefixHistory]

theorem prefixHistory_succ {ι : Type*} (env : ℕ → ι → ℝ) {T s : ℕ} (traj : Fin T → ι)
    (hs : s + 1 ≤ T) :
    prefixHistory env traj (s + 1) hs =
      prefixHistory env traj s (Nat.le_of_succ_le hs) ++
        [⟨traj ⟨s, hs⟩, env s (traj ⟨s, hs⟩)⟩] :=
  List.ofFn_succ_last

theorem prefixHistory_snoc_of_le {ι : Type*} (env : ℕ → ι → ℝ) {T s : ℕ} (traj : Fin T → ι)
    (a : ι) {hs : s ≤ T} (hs' : s ≤ T + 1) :
    prefixHistory env (Fin.snoc (α := fun _ => ι) traj a) s hs' = prefixHistory env traj s hs := by
  unfold prefixHistory
  congr 1
  funext r
  have hcast : (⟨r.val, r.isLt.trans_le hs'⟩ : Fin (T + 1)) =
      (⟨r.val, r.isLt.trans_le hs⟩ : Fin T).castSucc := rfl
  rw [hcast, Fin.snoc_castSucc]

theorem prefixHistory_snoc_last {ι : Type*} (env : ℕ → ι → ℝ) {T : ℕ} (traj : Fin T → ι) (a : ι)
    (hT : T ≤ T + 1) :
    prefixHistory env (Fin.snoc (α := fun _ => ι) traj a) T hT = historyOfArms env traj := by
  rw [prefixHistory, historyOfArms_def]
  congr 1
  funext r
  have hcast : (⟨r.val, r.isLt.trans_le hT⟩ : Fin (T + 1)) = r.castSucc := rfl
  rw [hcast, Fin.snoc_castSucc]

/-- Sequential arm-trajectory distribution induced by `pol : RandomizedPolicy ι` over `T` rounds
against an oblivious feedback table `env : ℕ → ι → ℝ`, defined via
`Cslib.Probability.PMF.seqProcess`. -/
noncomputable def trajectoryPMF {ι : Type*} (pol : RandomizedPolicy ι) (env : ℕ → ι → ℝ)
    (T : ℕ) : PMF (Fin T → ι) :=
  Cslib.Probability.PMF.seqProcess (fun _ prev => pol.play (historyOfArms env prev)) T

@[simp]
theorem trajectoryPMF_zero {ι : Type*} (pol : RandomizedPolicy ι) (env : ℕ → ι → ℝ) :
    trajectoryPMF pol env 0 = PMF.pure Fin.elim0 := by
  rw [trajectoryPMF, Cslib.Probability.PMF.seqProcess]

theorem trajectoryPMF_succ {ι : Type*} (pol : RandomizedPolicy ι) (env : ℕ → ι → ℝ) (T : ℕ) :
    trajectoryPMF pol env (T + 1) =
      (trajectoryPMF pol env T).bind fun prev =>
        (pol.play (historyOfArms env prev)).map (Fin.snoc (α := fun _ => ι) prev) := by
  rw [trajectoryPMF, Cslib.Probability.PMF.seqProcess]
  rfl

/-- Expected cumulative feedback collected by `pol` over `T` rounds on `env`. -/
noncomputable def expectedTotal {ι : Type*} [Fintype ι] (pol : RandomizedPolicy ι)
    (env : ℕ → ι → ℝ) (T : ℕ) : ℝ :=
  ∑ traj : Fin T → ι, (trajectoryPMF pol env T traj).toReal * ∑ t : Fin T, env t (traj t)

theorem expectedTotal_def {ι : Type*} [Fintype ι] (pol : RandomizedPolicy ι)
    (env : ℕ → ι → ℝ) (T : ℕ) :
    expectedTotal pol env T =
      ∑ traj : Fin T → ι, (trajectoryPMF pol env T traj).toReal * ∑ t : Fin T, env t (traj t) := by
  rw [expectedTotal]

@[simp]
theorem expectedTotal_zero {ι : Type*} [Fintype ι] (pol : RandomizedPolicy ι) (env : ℕ → ι → ℝ) :
    expectedTotal pol env 0 = 0 := by
  simp [expectedTotal]

/-- One-step tower property for `expectedTotal`: round `T`'s expected contribution conditions on the
earlier `T`-round trajectory `prev`. -/
theorem expectedTotal_succ {ι : Type*} [Fintype ι] (pol : RandomizedPolicy ι)
    (env : ℕ → ι → ℝ) (T : ℕ) :
    expectedTotal pol env (T + 1) =
      expectedTotal pol env T +
        ∑ prev : Fin T → ι, (trajectoryPMF pol env T prev).toReal *
          ∑ a : ι, (pol.play (historyOfArms env prev) a).toReal * env T a := by
  unfold expectedTotal
  rw [trajectoryPMF_succ, Cslib.Probability.PMF.sum_bind_mul]
  have hstep (prev : Fin T → ι) :
      (∑ b : Fin (T + 1) → ι,
          (((pol.play (historyOfArms env prev)).map (Fin.snoc (α := fun _ => ι) prev)) b).toReal *
            ∑ t : Fin (T + 1), env t (b t)) =
        (∑ t : Fin T, env t (prev t)) +
          ∑ a : ι, (pol.play (historyOfArms env prev) a).toReal * env T a := by
    rw [Cslib.Probability.PMF.sum_map_mul]
    simp_rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, mul_add,
      sum_add_distrib, ← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  simp only [hstep, mul_add, sum_add_distrib]

theorem expectedTotal_nonneg {ι : Type*} [Fintype ι] (pol : RandomizedPolicy ι)
    {env : ℕ → ι → ℝ} {T : ℕ} (h0 : ∀ t < T, ∀ i, 0 ≤ env t i) :
    0 ≤ expectedTotal pol env T :=
  sum_nonneg fun traj _ => mul_nonneg ENNReal.toReal_nonneg
    (sum_nonneg fun t _ => h0 t t.isLt (traj t))

/-- With a single arm (`Subsingleton ι`), every trajectory picks that arm, so `expectedTotal`
equals the arm's cumulative feedback. -/
theorem expectedTotal_eq_sum_of_subsingleton {ι : Type*} [Fintype ι] [Subsingleton ι]
    (pol : RandomizedPolicy ι) (env : ℕ → ι → ℝ) (T : ℕ) (i : ι) :
    expectedTotal pol env T = ∑ t ∈ range T, env t i := by
  have htraj : ∀ traj : Fin T → ι,
      (∑ t : Fin T, env t (traj t)) = ∑ t ∈ range T, env t i := fun traj => by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun t _ => by rw [Subsingleton.elim (traj t) i]
  simp only [expectedTotal_def, htraj, ← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

/-- An oblivious adversarial `K`-armed bandit environment with `[0, 1]`-bounded losses
([BubeckCesaBianchi2012, §1.1, §3], locator not re-verified against primary PDF). -/
structure ObliviousBandit (ι : Type*) where
  /-- Round-by-round loss assignment fixed before interaction begins. -/
  loss : ℕ → ι → ℝ
  /-- Every arm's loss in every round lies in `[0, 1]`. -/
  mem_unitInterval : ∀ t i, loss t i ∈ Set.Icc (0 : ℝ) 1

namespace ObliviousBandit

variable {ι : Type*} (E : ObliviousBandit ι)

/-- Cumulative loss of fixed arm `i` over the first `T` rounds. -/
def cumLoss (T : ℕ) (i : ι) : ℝ :=
  ∑ t ∈ range T, E.loss t i

/-- Minimum cumulative loss of any single fixed arm in hindsight over `T` rounds. -/
noncomputable def bestCumLoss [Fintype ι] [Nonempty ι] (T : ℕ) : ℝ :=
  univ.inf' univ_nonempty (E.cumLoss T)

/-- Expected cumulative loss of policy `pol` on `E` over `T` rounds. -/
noncomputable def expectedLoss [Fintype ι] (pol : RandomizedPolicy ι) (T : ℕ) : ℝ :=
  expectedTotal pol E.loss T

/-- Expected regret of `pol` against comparator arm `i` over `T` rounds. -/
noncomputable def regretAt [Fintype ι] (pol : RandomizedPolicy ι) (T : ℕ) (i : ι) : ℝ :=
  E.expectedLoss pol T - E.cumLoss T i

theorem regretAt_def [Fintype ι] (pol : RandomizedPolicy ι) (T : ℕ) (i : ι) :
    E.regretAt pol T i = expectedTotal pol E.loss T - ∑ t ∈ range T, E.loss t i := by
  rw [regretAt, expectedLoss, cumLoss]

/-- Pseudo-regret `𝔼[∑_{t < T} ℓ_t(I_t)] - min_{i} ∑_{t < T} ℓ_t(i)` of `pol` over `T` rounds
([BubeckCesaBianchi2012, (1.1), §3], locator not re-verified against primary PDF). -/
noncomputable def pseudoRegret [Fintype ι] [Nonempty ι] (pol : RandomizedPolicy ι) (T : ℕ) : ℝ :=
  E.expectedLoss pol T - E.bestCumLoss T

/-- Expected regret `𝔼[∑_{t < T} ℓ_t(I_t) - min_i ∑_{t < T} ℓ_t(i)]` against an oblivious
environment equals `pseudoRegret` because the hindsight comparator `bestCumLoss` is
deterministic. -/
theorem pseudoRegret_eq_expectedRegret [Fintype ι] [Nonempty ι] (pol : RandomizedPolicy ι)
    (T : ℕ) :
    E.pseudoRegret pol T =
      ∑ traj : Fin T → ι, (trajectoryPMF pol E.loss T traj).toReal *
        ((∑ t : Fin T, E.loss t (traj t)) - E.bestCumLoss T) := by
  simp only [pseudoRegret, expectedLoss, expectedTotal, mul_sub, sum_sub_distrib, ← sum_mul,
    Cslib.Probability.PMF.sum_toReal, one_mul]

/-- `pseudoRegret` equals the maximum of `regretAt pol T i` across all comparator arms `i : ι`. -/
theorem pseudoRegret_eq_sup_regretAt [Fintype ι] [Nonempty ι] (pol : RandomizedPolicy ι)
    (T : ℕ) :
    E.pseudoRegret pol T = univ.sup' univ_nonempty (E.regretAt pol T) := by
  apply le_antisymm
  · obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty (E.cumLoss T)
    have hle := le_sup' (E.regretAt pol T) (mem_univ i)
    unfold pseudoRegret bestCumLoss regretAt at *
    linarith
  · refine (Finset.sup'_le_iff _ _).mpr fun i _ => ?_
    have hle := inf'_le (E.cumLoss T) (mem_univ i)
    unfold pseudoRegret bestCumLoss regretAt at *
    linarith

/-- Bounding `regretAt` uniformly by `B` against every arm `i` bounds `pseudoRegret` by `B`. -/
theorem pseudoRegret_le_of_forall [Fintype ι] [Nonempty ι] {pol : RandomizedPolicy ι} {T : ℕ}
    {B : ℝ} (h : ∀ i : ι, E.regretAt pol T i ≤ B) :
    E.pseudoRegret pol T ≤ B := by
  rw [E.pseudoRegret_eq_sup_regretAt]
  exact (Finset.sup'_le_iff _ _).mpr fun i _ => h i

end ObliviousBandit

/-- Maximum single-arm cumulative reward `G_max = max_i ∑_{t < T} g t i`. -/
noncomputable def bestCumReward {ι : Type*} [Fintype ι] [Nonempty ι] (g : ℕ → ι → ℝ) (T : ℕ) : ℝ :=
  univ.sup' univ_nonempty fun i => ∑ t ∈ range T, g t i

theorem bestCumReward_def {ι : Type*} [Fintype ι] [Nonempty ι] (g : ℕ → ι → ℝ) (T : ℕ) :
    bestCumReward g T = univ.sup' univ_nonempty fun i => ∑ t ∈ range T, g t i := by
  rw [bestCumReward]

theorem bestCumReward_zero {ι : Type*} [Fintype ι] [Nonempty ι] (g : ℕ → ι → ℝ) :
    bestCumReward g 0 = 0 := by
  simp [bestCumReward]

theorem le_bestCumReward {ι : Type*} [Fintype ι] [Nonempty ι] (g : ℕ → ι → ℝ) (T : ℕ) (i : ι) :
    ∑ t ∈ range T, g t i ≤ bestCumReward g T :=
  le_sup' (fun j => ∑ t ∈ range T, g t j) (mem_univ i)

/-- Expected weak regret `G_max - 𝔼[∑_{t < T} g_t(I_t)]` on oblivious rewards `g`. -/
noncomputable def obliviousRewardRegret {ι : Type*} [Fintype ι] [Nonempty ι]
    (pol : RandomizedPolicy ι) (g : ℕ → ι → ℝ) (T : ℕ) : ℝ :=
  bestCumReward g T - expectedTotal pol g T

theorem obliviousRewardRegret_def {ι : Type*} [Fintype ι] [Nonempty ι]
    (pol : RandomizedPolicy ι) (g : ℕ → ι → ℝ) (T : ℕ) :
    obliviousRewardRegret pol g T = bestCumReward g T - expectedTotal pol g T := by
  rw [obliviousRewardRegret]

theorem obliviousRewardRegret_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    (pol : RandomizedPolicy ι) (g : ℕ → ι → ℝ) :
    obliviousRewardRegret pol g 0 = 0 := by
  simp [obliviousRewardRegret, bestCumReward_zero]

end Oblivious

end Cslib.MachineLearning.OnlineLearning.Bandits
