/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.Hedge
public import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Randomized online learners and Hedge over deterministic experts

Outside the realizable case, no deterministic learner can compete with the best concept of even a
two-element class (`exists_mistakes_eq_length_of_const_mem` in `MistakeBound.Agnostic`), so the
learner randomizes. A randomized learner `RandomizedLearner α` maps the labelled history and the
current instance to the law `PMF Bool` of its prediction. The adversary is *oblivious*: it fixes
the labelled sequence `S` in advance, as in [BenDavidPalShalevShwartz2009, §6].
`expectedMistakes A S` is the sum over the rounds of `S` of the probability that the prediction is
wrong. By linearity of expectation this is the expected number of mistakes of any learner whose
round-`t` prediction, given the history, has the law `A (S.take t) S[t].1`. The learner's own
earlier coin flips need not be modelled, since against an oblivious adversary only these marginal
laws matter. A deterministic learner is the special case `OnlineLearner.toRandomized`
(`expectedMistakes_toRandomized`).

`hedgeLearner η E` runs Hedge [FreundSchapire1997] with learning rate `η` over a finite family of
deterministic learners `E : ι → OnlineLearner α Bool`, with the 0-1 mistake indicators as losses. In
each round it draws an expert from the distribution `Experts.prob (Experts.hedgeFactor η)` of the
experts-setting core `OnlineLearning.MultiplicativeUpdate` and predicts as that expert does. The
losses of earlier rounds are recomputed from the history, so the learner is a genuine online
learner. `expectedMistakes_hedgeLearner` identifies its expected mistakes with Hedge's expected
loss, and `expectedMistakes_hedgeLearner_le` transfers the tuned regret bound
`Experts.hedge_regret_le_sqrt`: on every sequence of at most `T` rounds, with `log N ≤ T` for `N`
experts, the expected mistakes exceed those of every expert by at most `2 √(T log N)`.

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.MistakeBound.RandomizedLearner`: randomized online
  learners.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.expectedMistakes`: the expected number of
  mistakes on a fixed labelled sequence.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.hedgeLearner`: Hedge over deterministic
  experts.

## Main results

* `Cslib.MachineLearning.OnlineLearning.MistakeBound.expectedMistakes_nil`,
  `Cslib.MachineLearning.OnlineLearning.MistakeBound.expectedMistakes_nonneg`,
  `Cslib.MachineLearning.OnlineLearning.MistakeBound.expectedMistakes_append`: empty-sequence,
  nonnegativity, and concatenation properties of `expectedMistakes`.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.expectedMistakes_toRandomized`: deterministic
  learners have `expectedMistakes = mistakes`.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.expectedMistakes_hedgeLearner_le`: the regret
  of Hedge against every expert is at most `2 √(T log N)`.

## References

* [S. Ben-David, D. Pál, S. Shalev-Shwartz, *Agnostic online
  learning*][BenDavidPalShalevShwartz2009]
* [Y. Freund, R. E. Schapire, *A decision-theoretic generalization of on-line learning and an
  application to boosting*][FreundSchapire1997]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.MistakeBound

open Finset

variable {α : Type*}

/-! ### Randomized learners -/

/-- A randomized online learner: after the labelled history `h`, the law of its prediction on the
instance `x`. -/
abbrev RandomizedLearner (α : Type*) := List (α × Bool) → α → PMF Bool

/-- The expected number of mistakes of the randomized learner `A` on the labelled sequence `S`,
fixed in advance: the sum over the rounds of the probability of predicting the wrong label. -/
noncomputable def expectedMistakes (A : RandomizedLearner α) (S : List (α × Bool)) : ℝ :=
  ∑ t : Fin S.length, (A (S.take t) S[t].1 (!S[t].2)).toReal

/-- Unfolding `expectedMistakes` as the round-by-round sum of error probabilities. -/
theorem expectedMistakes_eq (A : RandomizedLearner α) (S : List (α × Bool)) :
    expectedMistakes A S = ∑ t : Fin S.length, (A (S.take t) S[t].1 (!S[t].2)).toReal := by
  rw [expectedMistakes]

/-- Expected mistakes on the empty sequence are zero. -/
@[simp]
theorem expectedMistakes_nil (A : RandomizedLearner α) : expectedMistakes A [] = 0 := by
  rw [expectedMistakes]
  exact Finset.sum_eq_zero fun t _ => Fin.elim0 t

/-- Expected mistakes of a randomized learner are nonnegative. -/
theorem expectedMistakes_nonneg (A : RandomizedLearner α) (S : List (α × Bool)) :
    0 ≤ expectedMistakes A S :=
  sum_nonneg fun _ _ => ENNReal.toReal_nonneg

/-- Expected mistakes on a concatenated sequence `S₁ ++ S₂` split into those on `S₁` plus those on
`S₂` after prefixing the learner's history with `S₁`. -/
theorem expectedMistakes_append (A : RandomizedLearner α) (S₁ S₂ : List (α × Bool)) :
    expectedMistakes A (S₁ ++ S₂) =
      expectedMistakes A S₁ + expectedMistakes (fun h x => A (S₁ ++ h) x) S₂ := by
  unfold expectedMistakes
  have hlen : (S₁ ++ S₂).length = S₁.length + S₂.length := List.length_append
  rw [Fintype.sum_equiv (finCongr hlen)
    (fun t : Fin (S₁ ++ S₂).length =>
      (A ((S₁ ++ S₂).take t) (S₁ ++ S₂)[t].1 (!(S₁ ++ S₂)[t].2)).toReal)
    (fun t : Fin (S₁.length + S₂.length) =>
      (A ((S₁ ++ S₂).take t)
        ((S₁ ++ S₂)[t.val]'(t.isLt.trans_eq hlen.symm)).1
        (!((S₁ ++ S₂)[t.val]'(t.isLt.trans_eq hlen.symm)).2)).toReal)
    fun _ => rfl, Fin.sum_univ_add]
  congr 1
  · refine sum_congr rfl fun t _ => ?_
    simp only [Fin.val_castAdd, List.take_append_of_le_length t.isLt.le,
      List.getElem_append_left t.isLt]
    rfl
  · refine sum_congr rfl fun t _ => ?_
    have htake : (S₁ ++ S₂).take (S₁.length + t.val) = S₁ ++ S₂.take t.val := by
      rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
    have hget : (S₁ ++ S₂)[S₁.length + t.val]'(
        (Fin.natAdd S₁.length t).isLt.trans_eq hlen.symm) = S₂[t.val] := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp
    simp only [Fin.val_natAdd, htake, hget]
    rfl

/-- Appending a single labelled example adds the probability of erring on it to
`expectedMistakes`. -/
theorem expectedMistakes_append_singleton (A : RandomizedLearner α)
    (S : List (α × Bool)) (x : α) (y : Bool) :
    expectedMistakes A (S ++ [(x, y)]) = expectedMistakes A S + (A S x (!y)).toReal := by
  rw [expectedMistakes_append]
  simp [expectedMistakes_eq]

/-- A deterministic learner as a randomized learner. -/
noncomputable def OnlineLearner.toRandomized (A : OnlineLearner α Bool) : RandomizedLearner α :=
  fun h x => PMF.pure (A h x)

theorem expectedMistakes_toRandomized (A : OnlineLearner α Bool) (S : List (α × Bool)) :
    expectedMistakes A.toRandomized S = mistakes A S := by
  rw [expectedMistakes, mistakes_eq_card, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [OnlineLearner.toRandomized, PMF.pure_apply]
  cases A (S.take t) S[t].1 <;> cases S[t].2 <;> simp

/-! ### Hedge over deterministic experts -/

variable {ι : Type*}

/-- The 0-1 loss of the expert `E i` in round `t` of `S`, and `0` after the end of `S`. -/
noncomputable def expertLoss (E : ι → OnlineLearner α Bool) (S : List (α × Bool)) (t : ℕ) (i : ι) :
    ℝ :=
  if h : t < S.length then (if E i (S.take t) S[t].1 = S[t].2 then 0 else 1) else 0

/-- The 0-1 loss of an expert vanishes at and after the end of `S`. -/
theorem expertLoss_eq_zero_of_le (E : ι → OnlineLearner α Bool) (S : List (α × Bool)) {t : ℕ}
    (ht : S.length ≤ t) (i : ι) :
    expertLoss E S t i = 0 := by
  simp [expertLoss, not_lt.mpr ht]

/-- Every expert's 0-1 loss lies in `[0, 1]`. -/
theorem expertLoss_mem_Icc (E : ι → OnlineLearner α Bool) (S : List (α × Bool)) (t : ℕ) (i : ι) :
    expertLoss E S t i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold expertLoss
  split_ifs <;> simp

/-- The loss of round `s` depends only on the first `t > s` rounds. -/
theorem expertLoss_take {E : ι → OnlineLearner α Bool} {S : List (α × Bool)} {t s : ℕ}
    (hs : s < t) :
    expertLoss E (S.take t) s = expertLoss E S s := by
  funext i
  simp only [expertLoss, List.length_take, List.take_take, List.getElem_take]
  by_cases h : s < S.length
  · rw [dite_eq_left (lt_min hs h), dite_eq_left h, min_eq_left hs.le]
  · rw [dite_eq_right (fun h' => h (lt_of_lt_of_le h' (min_le_right _ _))), dite_eq_right h]

/-- The mistakes of an expert are the sum of its losses. -/
theorem mistakes_eq_sum_expertLoss (E : ι → OnlineLearner α Bool) (S : List (α × Bool)) (i : ι) :
    (mistakes (E i) S : ℝ) = ∑ t ∈ range S.length, expertLoss E S t i := by
  rw [mistakes_eq_card, Finset.card_filter, Finset.sum_range]
  push_cast
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [expertLoss, dite_eq_left t.isLt]
  split_ifs <;> simp_all

/-- On a sequence `S` of length at most `T`, an expert's mistakes equal the `T`-round sum of
`expertLoss E S`. -/
theorem mistakes_eq_sum_expertLoss_of_le (E : ι → OnlineLearner α Bool) {T : ℕ}
    (S : List (α × Bool)) (hS : S.length ≤ T) (i : ι) :
    (mistakes (E i) S : ℝ) = ∑ t ∈ range T, expertLoss E S t i := by
  rw [mistakes_eq_sum_expertLoss]
  exact Finset.sum_subset (Finset.range_subset_range.mpr hS) fun t _ ht =>
    expertLoss_eq_zero_of_le E S (by simpa using ht) i

variable [Fintype ι]

private theorem hedgeFactor_pos (η x : ℝ) : 0 < Experts.hedgeFactor η x := by
  rw [Experts.hedgeFactor_apply]
  exact Real.exp_pos _

theorem sum_ofReal_prob_hedgeFactor [Nonempty ι] (η : ℝ) (ℓ : ℕ → ι → ℝ) (t : ℕ) :
    ∑ i, ENNReal.ofReal (Experts.prob (Experts.hedgeFactor η) ℓ t i) = 1 := by
  have hpos : ∀ s < t, ∀ i, 0 < Experts.hedgeFactor η (ℓ s i) := fun _ _ _ => hedgeFactor_pos _ _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Experts.prob_nonneg hpos i),
    Experts.sum_prob hpos, ENNReal.ofReal_one]

/-- **Hedge over deterministic experts** with learning rate `η`: after the history `h`, draw the
expert `i` with Hedge's probability for the 0-1 losses of the experts on `h`, and predict as `E i`
does. -/
noncomputable def hedgeLearner [Nonempty ι] (η : ℝ) (E : ι → OnlineLearner α Bool) :
    RandomizedLearner α := fun h x =>
  (PMF.ofFintype (fun i => ENNReal.ofReal
      (Experts.prob (Experts.hedgeFactor η) (expertLoss E h) h.length i))
    (sum_ofReal_prob_hedgeFactor η _ _)).map fun i => E i h x

/-- The probability that Hedge predicts `b` is the total weight of the experts that predict `b`. -/
theorem toReal_hedgeLearner_apply [Nonempty ι] (η : ℝ) (E : ι → OnlineLearner α Bool)
    (h : List (α × Bool)) (x : α) (b : Bool) :
    (hedgeLearner η E h x b).toReal =
      ∑ i, if E i h x = b then Experts.prob (Experts.hedgeFactor η) (expertLoss E h) h.length i
        else 0 := by
  have hpos : ∀ s < h.length, ∀ i, 0 < Experts.hedgeFactor η (expertLoss E h s i) :=
    fun _ _ _ => hedgeFactor_pos _ _
  rw [hedgeLearner, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hb : E i h x = b
    · rw [ite_eq_left hb.symm, ite_eq_left hb, PMF.ofFintype_apply,
        ENNReal.toReal_ofReal (Experts.prob_nonneg hpos i)]
    · rw [ite_eq_right (Ne.symm hb), ite_eq_right hb, ENNReal.toReal_zero]
  · intro i _
    split <;> simp

/-- The expected mistakes of Hedge are its expected loss in the experts setting. -/
theorem expectedMistakes_hedgeLearner [Nonempty ι] (η : ℝ) (E : ι → OnlineLearner α Bool)
    (S : List (α × Bool)) :
    expectedMistakes (hedgeLearner η E) S =
      ∑ t ∈ range S.length, ∑ i, Experts.prob (Experts.hedgeFactor η) (expertLoss E S) t i *
        expertLoss E S t i := by
  rw [expectedMistakes, Finset.sum_range]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [toReal_hedgeLearner_apply]
  have hlen : (S.take t).length = t := List.length_take_of_le t.isLt.le
  rw [hlen, Experts.prob_congr (fun s hs => expertLoss_take (S := S) hs)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [expertLoss, dite_eq_left t.isLt]
  cases E i (S.take t) S[t].1 <;> cases S[t].2 <;> simp

/-- On a sequence `S` of length at most `T`, `expectedMistakes` of `hedgeLearner` equals the
`T`-round padded experts loss (since `expertLoss E S` vanishes for `t ≥ S.length`). -/
theorem expectedMistakes_hedgeLearner_of_le [Nonempty ι] (η : ℝ) (E : ι → OnlineLearner α Bool)
    {T : ℕ} (S : List (α × Bool)) (hS : S.length ≤ T) :
    expectedMistakes (hedgeLearner η E) S =
      ∑ t ∈ range T, ∑ i, Experts.prob (Experts.hedgeFactor η) (expertLoss E S) t i *
        expertLoss E S t i := by
  rw [expectedMistakes_hedgeLearner]
  exact Finset.sum_subset (Finset.range_subset_range.mpr hS) fun t _ ht => by
    simp [expertLoss_eq_zero_of_le E S (by simpa using ht)]

/-- With a single expert (`Subsingleton ι`), `hedgeLearner` follows it with zero regret. -/
theorem expectedMistakes_hedgeLearner_subsingleton [Nonempty ι] [Subsingleton ι] (η : ℝ)
    (E : ι → OnlineLearner α Bool) (S : List (α × Bool)) (i : ι) :
    expectedMistakes (hedgeLearner η E) S = mistakes (E i) S := by
  rw [expectedMistakes_hedgeLearner, mistakes_eq_sum_expertLoss]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hpos : ∀ s < t, ∀ k, 0 < Experts.hedgeFactor η (expertLoss E S s k) :=
    fun _ _ _ => hedgeFactor_pos _ _
  have hp := Experts.sum_prob (ι := ι) (φ := Experts.hedgeFactor η) (ℓ := expertLoss E S) hpos
  rw [Fintype.sum_subsingleton _ i] at hp ⊢
  rw [hp, one_mul]

/-- **Regret of Hedge over deterministic experts.** For `N` experts and a horizon `T` with
`log N ≤ T`, on every labelled sequence of at most `T` rounds, Hedge with learning rate
`√(log N / T)` makes at most `mistakes (E i) S + 2 √(T log N)` expected mistakes, for every expert
`i`. -/
theorem expectedMistakes_hedgeLearner_le [Nonempty ι] (E : ι → OnlineLearner α Bool) {T : ℕ}
    (hT : Real.log (Fintype.card ι) ≤ T) (S : List (α × Bool)) (hS : S.length ≤ T) (i : ι) :
    expectedMistakes (hedgeLearner (√(Real.log (Fintype.card ι) / T)) E) S ≤
      mistakes (E i) S + 2 * √(T * Real.log (Fintype.card ι)) := by
  rcases Nat.lt_or_eq_of_le (Fintype.card_pos (α := ι)) with h2 | h1
  · rw [expectedMistakes_hedgeLearner_of_le _ E S hS, mistakes_eq_sum_expertLoss_of_le E S hS i]
    have hloss : ∀ s < T, ∀ j, |expertLoss E S s j| ≤ 1 := fun s _ j => by
      have h := expertLoss_mem_Icc E S s j
      exact abs_le.mpr ⟨by linarith [h.1], h.2⟩
    exact Experts.hedge_regret_le_sqrt (by omega) hT hloss i
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp h1.symm.le
    have hlog : Real.log (Fintype.card ι) = 0 := by rw [← h1, Nat.cast_one, Real.log_one]
    rw [expectedMistakes_hedgeLearner_subsingleton, hlog, mul_zero, Real.sqrt_zero, mul_zero,
      add_zero]

end Cslib.MachineLearning.OnlineLearning.MistakeBound
