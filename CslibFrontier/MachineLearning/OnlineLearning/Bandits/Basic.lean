/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF

/-!
# Multi-armed bandit transcripts, policies, and per-arm statistics

In a `K`-armed bandit problem (`ι` a finite type of arms), a learner interacts with an environment
over `T` rounds under *partial-information (bandit) feedback*: in each round the learner selects a
single arm `a : ι` and observes **only** the scalar feedback `value : ℝ` (loss or reward) of that
pulled arm (`BanditStep`), never the counterfactual values of the unpulled arms
([AuerCesaBianchiFischer2002, §2]; [AuerCesaBianchiFreundSchapire2002, §2];
[BubeckCesaBianchi2012, §1.1]).

Because both `DeterministicPolicy` (`List (BanditStep ι) → ι`) and `RandomizedPolicy`
(`List (BanditStep ι) → PMF ι`) take only the `List (BanditStep ι)` transcript of earlier rounds,
causality and single-arm bandit feedback are enforced directly by the type signature.

Protocol-specific models build on this core in sibling modules:

* `CslibFrontier.MachineLearning.OnlineLearning.Bandits.Oblivious`: oblivious-adversarial bandit
  trajectories (`trajectoryPMF`, `expectedTotal`), `ObliviousBandit`, and reward/loss regret.
* `CslibFrontier.MachineLearning.OnlineLearning.Bandits.Stochastic`: Borel-measurable policies,
  `StochasticBandit`, `runStochastic`, and Wald's regret decomposition.

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.Bandits.BanditStep`: one round's single-arm observation
  (`arm` and `value`).
* `Cslib.MachineLearning.OnlineLearning.Bandits.DeterministicPolicy`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.RandomizedPolicy`: causal partial-information
  bandit policies.
* `Cslib.MachineLearning.OnlineLearning.Bandits.pullCount`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.feedbackSum`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.empiricalMean`: per-arm statistics of a bandit
  transcript.

## References

* [P. Auer, N. Cesa-Bianchi, P. Fischer, *Finite-Time Analysis of the Multiarmed Bandit
  Problem*][AuerCesaBianchiFischer2002]
* [P. Auer, N. Cesa-Bianchi, Y. Freund, R. E. Schapire, *The Nonstochastic Multiarmed Bandit
  Problem*][AuerCesaBianchiFreundSchapire2002]
* [S. Bubeck, N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-Armed Bandit
  Problems*][BubeckCesaBianchi2012]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.Bandits

open Finset
open scoped BigOperators

/-! ### Bandit transcripts, policies, and per-arm statistics -/

/-- One round's bandit observation: the arm `arm` pulled by the learner and the scalar feedback
`value` (loss or reward) observed on that arm alone. -/
structure BanditStep (ι : Type*) where
  /-- The arm pulled in that round. -/
  arm : ι
  /-- The scalar feedback (loss or reward) observed on `arm` in that round. -/
  value : ℝ

/-- A deterministic partial-information bandit policy: chooses the next arm solely as a function of
the list of `(arm, value)` observations from previous rounds. -/
structure DeterministicPolicy (ι : Type*) where
  /-- Next arm chosen after observing `hist`. -/
  choose : List (BanditStep ι) → ι

/-- A randomized partial-information bandit policy: maps the list of `(arm, value)` observations
from previous rounds to a discrete probability distribution over arms. -/
structure RandomizedPolicy (ι : Type*) where
  /-- Distribution over the next arm after observing `hist`. -/
  play : List (BanditStep ι) → PMF ι

section Stats

variable {ι : Type*} [DecidableEq ι]

/-- Number of times arm `i` was pulled in `hist`. -/
def pullCount (hist : List (BanditStep ι)) (i : ι) : ℕ :=
  hist.countP (fun s => decide (s.arm = i))

/-- Cumulative scalar feedback observed on arm `i` in `hist`. -/
def feedbackSum (hist : List (BanditStep ι)) (i : ι) : ℝ :=
  (hist.map fun s => if s.arm = i then s.value else 0).sum

/-- Empirical mean feedback observed on arm `i` in `hist` (`0` when `pullCount hist i = 0`). -/
noncomputable def empiricalMean (hist : List (BanditStep ι)) (i : ι) : ℝ :=
  feedbackSum hist i / pullCount hist i

theorem empiricalMean_def (hist : List (BanditStep ι)) (i : ι) :
    empiricalMean hist i = feedbackSum hist i / pullCount hist i := by
  rw [empiricalMean]

@[simp]
theorem pullCount_nil (i : ι) : pullCount ([] : List (BanditStep ι)) i = 0 := by
  simp [pullCount]

@[simp]
theorem pullCount_cons (s : BanditStep ι) (hist : List (BanditStep ι)) (i : ι) :
    pullCount (s :: hist) i = pullCount hist i + if s.arm = i then 1 else 0 := by
  simp [pullCount, List.countP_cons]

@[simp]
theorem pullCount_append (h₁ h₂ : List (BanditStep ι)) (i : ι) :
    pullCount (h₁ ++ h₂) i = pullCount h₁ i + pullCount h₂ i := by
  simp [pullCount, List.countP_append]

theorem pullCount_singleton (s : BanditStep ι) (i : ι) :
    pullCount [s] i = if s.arm = i then 1 else 0 := by
  simp [pullCount]

theorem pullCount_le_length (hist : List (BanditStep ι)) (i : ι) :
    pullCount hist i ≤ hist.length :=
  List.countP_le_length

@[simp]
theorem feedbackSum_nil (i : ι) : feedbackSum ([] : List (BanditStep ι)) i = 0 := by
  simp [feedbackSum]

@[simp]
theorem feedbackSum_cons (s : BanditStep ι) (hist : List (BanditStep ι)) (i : ι) :
    feedbackSum (s :: hist) i = (if s.arm = i then s.value else 0) + feedbackSum hist i := by
  simp [feedbackSum]

@[simp]
theorem feedbackSum_append (h₁ h₂ : List (BanditStep ι)) (i : ι) :
    feedbackSum (h₁ ++ h₂) i = feedbackSum h₁ i + feedbackSum h₂ i := by
  simp [feedbackSum, List.map_append, List.sum_append]

theorem feedbackSum_singleton (s : BanditStep ι) (i : ι) :
    feedbackSum [s] i = if s.arm = i then s.value else 0 := by
  simp [feedbackSum]

@[simp]
theorem empiricalMean_nil (i : ι) : empiricalMean ([] : List (BanditStep ι)) i = 0 := by
  simp [empiricalMean]

/-- Across all arms, pull counts partition the transcript length. -/
theorem sum_pullCount_eq_length [Fintype ι] (hist : List (BanditStep ι)) :
    ∑ i : ι, pullCount hist i = hist.length := by
  induction hist with
  | nil => simp
  | cons _ _ ih => simp [pullCount_cons, sum_add_distrib, ih]

/-- Across all arms, per-arm feedback sums partition the total observed feedback. -/
theorem sum_feedbackSum_eq [Fintype ι] (hist : List (BanditStep ι)) :
    ∑ i : ι, feedbackSum hist i = (hist.map BanditStep.value).sum := by
  induction hist with
  | nil => simp
  | cons _ _ ih => simp [feedbackSum_cons, sum_add_distrib, ih]

theorem pullCount_ofFn {n : ℕ} (f : Fin n → BanditStep ι) (i : ι) :
    pullCount (List.ofFn f) i = (univ.filter fun r : Fin n => (f r).arm = i).card := by
  simp [pullCount, List.countP_ofFn]

theorem feedbackSum_ofFn {n : ℕ} (f : Fin n → BanditStep ι) (i : ι) :
    feedbackSum (List.ofFn f) i = ∑ r : Fin n, if (f r).arm = i then (f r).value else 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, feedbackSum_cons, ih, Fin.sum_univ_succ]

end Stats

end Cslib.MachineLearning.OnlineLearning.Bandits
