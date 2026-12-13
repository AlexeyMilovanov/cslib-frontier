/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Randomized
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.RealExpect

/-!
# Adaptive (non-oblivious) adversaries in agnostic online learning

An **adaptive (non-oblivious) adversary** (`AdaptiveAdversary α`) chooses each round's instance
`x_t` and true label `y_t` as a function of the full past transcript `(x_s, ŷ_s, y_s)` — including
the learner's realized past predictions `ŷ_s` — before the learner draws its round-`t` prediction
`ŷ_t` [BenDavidPalShalevShwartz2009, §1 and §6].

Because a `RandomizedLearner α` conditions its round-`t` prediction law only on the observed
example sequence `(x_s, y_s)` (`transcriptExamples τ`), the conditional expected mistake in round
`t` given the past transcript equals the oblivious round-`t` error probability. Iterating this via
the finite-support tower law `Cslib.Probability.PMF.tsum_bind_toReal_mul` shows that the expected
realized mistakes under adaptive play equal the expectation of `expectedMistakes` over the induced
transcript distribution (`adaptive_expectedMistakes_eq`). Consequently, any oblivious pointwise
regret bound transfers without constant loss to expected regret against the best-in-hindsight
mistake count `optMistakes C` under every adaptive adversary (`adaptive_regret_le_of_oblivious`,
[BenDavidPalShalevShwartz2009, §6]).

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.MistakeBound.AdaptiveAdversary`: adaptive adversaries
  choosing `(x_t, y_t)` from the full past transcript.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.transcriptExamples`,
  `Cslib.MachineLearning.OnlineLearning.MistakeBound.transcriptMistakes`: projection to labelled
  examples and realized mistake count of a transcript.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.optMistakes`: best-in-hindsight mistake count
  of a concept class `C` on a labelled sequence `S` (using `Nat.sInf`, so `optMistakes ∅ S = 0`).
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.AdaptiveAdversary.play`: the joint `T`-round
  transcript distribution under adaptive play.

## Main results

* `Cslib.MachineLearning.OnlineLearning.MistakeBound.exists_eq_optMistakes`,
  `Cslib.MachineLearning.OnlineLearning.MistakeBound.optMistakes_le`: basic properties of
  `optMistakes`.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.adaptive_expectedMistakes_eq`: adaptive
  martingale expectation identity.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.adaptive_regret_le_of_oblivious`: zero-loss
  oblivious-to-adaptive regret transfer [BenDavidPalShalevShwartz2009, §6].

## References

* [S. Ben-David, D. Pál, S. Shalev-Shwartz, *Agnostic online
  learning*][BenDavidPalShalevShwartz2009]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.MistakeBound

open PACLearning (ConceptClass)
open Finset
open scoped BigOperators

variable {α : Type*}

/-- An **adaptive (non-oblivious) adversary** for randomized online classification
[BenDavidPalShalevShwartz2009, §1 and §6]: after observing the full past transcript
`τ : List (α × Bool × Bool)` recording `(x_s, ŷ_s, y_s)` — including the learner's realized past
predictions `ŷ_s` — it chooses the next instance `next τ` and true label `label τ` before the
learner draws its round-`t` prediction `ŷ_t`. -/
structure AdaptiveAdversary (α : Type*) where
  /-- The next instance, as a function of the full past transcript including past predictions. -/
  next : List (α × Bool × Bool) → α
  /-- The next true label, chosen from the past transcript before seeing the round-`t` coin flip. -/
  label : List (α × Bool × Bool) → Bool

/-- Strip the learner's realized predictions from an adaptive transcript, leaving the labelled
sequence of examples `(x_s, y_s)`. -/
@[expose] def transcriptExamples (τ : List (α × Bool × Bool)) : List (α × Bool) :=
  τ.map fun (x, _, y) => (x, y)

/-- The realized number of mistakes in an adaptive transcript `τ`. -/
@[expose] def transcriptMistakes (τ : List (α × Bool × Bool)) : ℕ :=
  τ.countP fun (_, pred, y) => pred ≠ y

/-- The best-in-hindsight mistake count of a concept class `C` on a labelled sequence `S`.
Defined via `Nat.sInf`, so by the Lean/Mathlib junk-value convention `optMistakes ∅ S = 0`
(`optMistakes_empty`); meaningful bounds require `C.Nonempty` (as in `exists_eq_optMistakes` and
`adaptive_regret_le_of_oblivious`). -/
@[expose] noncomputable def optMistakes (C : ConceptClass α Bool) (S : List (α × Bool)) : ℕ :=
  sInf {m : ℕ | ∃ c ∈ C, (S.countP fun p => c p.1 ≠ p.2) = m}

/-- For the empty concept class, `optMistakes ∅ S = 0` by the `Nat.sInf ∅ = 0` convention. -/
@[simp] theorem optMistakes_empty (S : List (α × Bool)) :
    optMistakes (∅ : ConceptClass α Bool) S = 0 := by
  simp [optMistakes]

/-- Every nonempty concept class attains its best-in-hindsight mistake count `optMistakes C S`. -/
theorem exists_eq_optMistakes {C : ConceptClass α Bool} (hC : C.Nonempty) (S : List (α × Bool)) :
    ∃ c ∈ C, (S.countP fun p => c p.1 ≠ p.2) = optMistakes C S := by
  obtain ⟨c₀, hc₀⟩ := hC
  exact Nat.sInf_mem (s := {m : ℕ | ∃ c ∈ C, (S.countP fun p => c p.1 ≠ p.2) = m})
    ⟨S.countP fun p => c₀ p.1 ≠ p.2, c₀, hc₀, rfl⟩

/-- `optMistakes C S` is at most the mistake count of any concept `c ∈ C` on `S`. -/
theorem optMistakes_le {C : ConceptClass α Bool} {c : α → Bool} (hc : c ∈ C)
    (S : List (α × Bool)) :
    optMistakes C S ≤ S.countP fun p => c p.1 ≠ p.2 :=
  Nat.sInf_le ⟨c, hc, rfl⟩

/-- The joint distribution over `T`-round transcripts `(x_s, ŷ_s, y_s)` induced by running the
randomized learner `A` against the adaptive adversary `Adv`. -/
@[expose] noncomputable def AdaptiveAdversary.play (Adv : AdaptiveAdversary α)
    (A : RandomizedLearner α) : ℕ → PMF (List (α × Bool × Bool))
  | 0 => PMF.pure []
  | T + 1 => (Adv.play A T).bind fun τ =>
      (A (transcriptExamples τ) (Adv.next τ)).map fun b => τ ++ [(Adv.next τ, b, Adv.label τ)]

private theorem play_support_finite_and_length (Adv : AdaptiveAdversary α)
    (A : RandomizedLearner α) (T : ℕ) :
    (Adv.play A T).support.Finite ∧ ∀ τ ∈ (Adv.play A T).support, τ.length = T := by
  induction T with
  | zero =>
    rw [AdaptiveAdversary.play, PMF.support_pure]
    exact ⟨Set.finite_singleton [], fun τ hτ => by simp [Set.mem_singleton_iff.mp hτ]⟩
  | succ T ih =>
    have hsub : (Adv.play A (T + 1)).support ⊆
        ⋃ τ ∈ (Adv.play A T).support,
          {τ ++ [(Adv.next τ, false, Adv.label τ)], τ ++ [(Adv.next τ, true, Adv.label τ)]} := by
      intro τ' hτ'
      rw [AdaptiveAdversary.play, PMF.mem_support_bind_iff] at hτ'
      rcases hτ' with ⟨τ, hτ, hmap⟩
      rw [PMF.mem_support_map_iff] at hmap
      rcases hmap with ⟨b, _, rfl⟩
      refine Set.mem_biUnion hτ ?_
      cases b <;> simp
    have hfin : (Adv.play A (T + 1)).support.Finite :=
      (ih.1.biUnion fun τ _ => (Set.finite_singleton _).insert _).subset hsub
    refine ⟨hfin, fun τ' hτ' => ?_⟩
    rcases Set.mem_iUnion₂.mp (hsub hτ') with ⟨τ, hτ, hmem⟩
    have hlen := ih.2 τ hτ
    rcases hmem with rfl | rfl <;> simp [hlen]

private theorem summable_play_toReal_mul (Adv : AdaptiveAdversary α) (A : RandomizedLearner α)
    (T : ℕ) (F : List (α × Bool × Bool) → ℝ) :
    Summable fun τ => (Adv.play A T τ).toReal * F τ := by
  classical
  refine summable_of_ne_finset_zero (s := (play_support_finite_and_length Adv A T).1.toFinset)
    fun τ hτ => ?_
  have h0 : Adv.play A T τ = 0 := ((Adv.play A T).apply_eq_zero_iff τ).mpr fun h =>
    hτ ((play_support_finite_and_length Adv A T).1.mem_toFinset.mpr h)
  rw [h0, ENNReal.toReal_zero, zero_mul]

private theorem tsum_play_succ (Adv : AdaptiveAdversary α) (A : RandomizedLearner α) (T : ℕ)
    (F : List (α × Bool × Bool) → ℝ) :
    ∑' τ, (Adv.play A (T + 1) τ).toReal * F τ =
      ∑' τ, (Adv.play A T τ).toReal *
        ∑ b : Bool, (A (transcriptExamples τ) (Adv.next τ) b).toReal *
          F (τ ++ [(Adv.next τ, b, Adv.label τ)]) := by
  rw [AdaptiveAdversary.play, Probability.PMF.tsum_bind_toReal_mul _
    (play_support_finite_and_length Adv A T).1 _ fun _ _ => by
      rw [PMF.support_map]
      exact (Set.toFinite _).image _]
  refine tsum_congr fun τ => congrArg _ ?_
  rw [Probability.PMF.tsum_map_toReal_mul _ (Set.toFinite _), tsum_fintype]

/-- **Adaptive martingale expectation identity**: against any adaptive (non-oblivious) adversary
`Adv`, the expected realized mistakes of a randomized learner `A` over `T` rounds equal the
expectation of its oblivious `expectedMistakes` evaluated on the induced example sequence. -/
theorem adaptive_expectedMistakes_eq (Adv : AdaptiveAdversary α) (A : RandomizedLearner α)
    (T : ℕ) :
    ∑' τ, (Adv.play A T τ).toReal * (transcriptMistakes τ : ℝ) =
      ∑' τ, (Adv.play A T τ).toReal * expectedMistakes A (transcriptExamples τ) := by
  induction T with
  | zero =>
    rw [tsum_eq_single [] (fun τ hτ => by simp [AdaptiveAdversary.play, hτ]),
      tsum_eq_single [] (fun τ hτ => by simp [AdaptiveAdversary.play, hτ])]
    simp [transcriptMistakes, transcriptExamples]
  | succ T ih =>
    rw [tsum_play_succ, tsum_play_succ]
    have hstepL : ∀ τ,
        (∑ b : Bool, (A (transcriptExamples τ) (Adv.next τ) b).toReal *
            (transcriptMistakes (τ ++ [(Adv.next τ, b, Adv.label τ)]) : ℝ)) =
          (transcriptMistakes τ : ℝ) +
            (A (transcriptExamples τ) (Adv.next τ) (!(Adv.label τ))).toReal := fun τ => by
      have hcnt : ∀ b : Bool,
          (transcriptMistakes (τ ++ [(Adv.next τ, b, Adv.label τ)]) : ℝ) =
            (transcriptMistakes τ : ℝ) + if b = !(Adv.label τ) then 1 else 0 := fun b => by
        simp only [transcriptMistakes, List.countP_append, List.countP_singleton, Nat.cast_add]
        cases b <;> cases Adv.label τ <;> simp
      simp_rw [hcnt, mul_add, sum_add_distrib, ← sum_mul, Probability.PMF.sum_toReal, one_mul]
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
    have hstepR : ∀ τ,
        (∑ b : Bool, (A (transcriptExamples τ) (Adv.next τ) b).toReal *
            expectedMistakes A (transcriptExamples (τ ++ [(Adv.next τ, b, Adv.label τ)]))) =
          expectedMistakes A (transcriptExamples τ) +
            (A (transcriptExamples τ) (Adv.next τ) (!(Adv.label τ))).toReal := fun τ => by
      have hex : ∀ b : Bool,
          expectedMistakes A (transcriptExamples (τ ++ [(Adv.next τ, b, Adv.label τ)])) =
            expectedMistakes A (transcriptExamples τ) +
              (A (transcriptExamples τ) (Adv.next τ) (!(Adv.label τ))).toReal := fun b => by
        simp only [transcriptExamples, List.map_append, List.map_singleton]
        exact expectedMistakes_append_singleton A (transcriptExamples τ) (Adv.next τ) (Adv.label τ)
      simp_rw [hex, ← sum_mul, Probability.PMF.sum_toReal, one_mul]
    simp_rw [hstepL, hstepR, mul_add]
    rw [(summable_play_toReal_mul Adv A T _).tsum_add (summable_play_toReal_mul Adv A T _),
      (summable_play_toReal_mul Adv A T _).tsum_add (summable_play_toReal_mul Adv A T _), ih]

/-- **Zero-loss oblivious-to-adaptive regret transfer** [BenDavidPalShalevShwartz2009, §6]: any
randomized learner `A` satisfying an oblivious pointwise regret bound `R` against every `c ∈ C` on
`T`-round sequences achieves the same expected regret bound `R` against `optMistakes C` under every
adaptive (non-oblivious) adversary `Adv`. -/
theorem adaptive_regret_le_of_oblivious (Adv : AdaptiveAdversary α) (A : RandomizedLearner α)
    {C : ConceptClass α Bool} (hC : C.Nonempty) {T : ℕ} {R : ℝ}
    (hobl : ∀ S : List (α × Bool), S.length = T → ∀ c ∈ C,
      expectedMistakes A S ≤ (S.countP fun p => c p.1 ≠ p.2) + R) :
    ∑' τ, (Adv.play A T τ).toReal * (transcriptMistakes τ : ℝ) ≤
      (∑' τ, (Adv.play A T τ).toReal * (optMistakes C (transcriptExamples τ) : ℝ)) + R := by
  rw [adaptive_expectedMistakes_eq, add_comm]
  simpa only [one_mul] using
    Probability.PMF.tsum_toReal_mul_le_affine_of_support (Adv.play A T) (a := R) (b := 1)
      (summable_play_toReal_mul Adv A T _) (summable_play_toReal_mul Adv A T _) fun τ hτ => by
        have hlen : (transcriptExamples τ).length = T := by
          rw [transcriptExamples, List.length_map]
          exact (play_support_finite_and_length Adv A T).2 τ hτ
        obtain ⟨c, hc, hopt⟩ := exists_eq_optMistakes hC (transcriptExamples τ)
        simpa only [hopt, one_mul, add_comm R] using hobl (transcriptExamples τ) hlen c hc

end Cslib.MachineLearning.OnlineLearning.MistakeBound
