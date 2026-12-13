/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Basic

/-!
# Online learner transformations

**Littlestone's Theorem 10** [Littlestone1988, §6] transforms any online learner
`A : OnlineLearner β γ'` along an instance map `T : α → β` and an invertible label equivalence
`e : γ ≃ γ'`. The transformed learner `transformLearner T e A : OnlineLearner α γ` maps the
history `h` pointwise by `Prod.map T e`, queries `A` on `T x`, and pulls the predicted label back
along `e.symm`.

The transformation preserves mistake counts identically on the mapped sequence
(`mistakes_transformLearner`), bounds the mistake bound of `transformLearner T e A` on the
pulled-back concept class `{f | ∃ g ∈ C, f = e.symm ∘ g ∘ T}` by `mistakeBound A C`
(`mistakeBound_transformLearner_le`), and therefore shows that pulling back a concept class along
`(T, e)` cannot increase `optimalMistakeBound` (`optimalMistakeBound_comp_le`).

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.MistakeBound.transformLearner`: online learner pulled back
  along an instance map and label equivalence.

## Main results

* `Cslib.MachineLearning.OnlineLearning.MistakeBound.mistakes_transformLearner`: exact mistake
  invariance under `(T, e)`.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.mistakeBound_transformLearner_le`:
  Littlestone's Theorem 10 for `mistakeBound`.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.optimalMistakeBound_comp_le`: Littlestone's
  Theorem 10 for `optimalMistakeBound`.

## References

* [N. Littlestone, *Learning quickly when irrelevant attributes abound: a new linear-threshold
  algorithm*][Littlestone1988]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.MistakeBound

open PACLearning (ConceptClass)

variable {α β γ γ' : Type*}

/-- Transform an online learner `A : OnlineLearner β γ'` along an instance map `T : α → β` and an
invertible label equivalence `e : γ ≃ γ'` [Littlestone1988, §6, Theorem 10]. -/
def transformLearner (T : α → β) (e : γ ≃ γ') (A : OnlineLearner β γ') : OnlineLearner α γ :=
  fun h x => e.symm (A (h.map (Prod.map T e)) (T x))

@[simp] theorem transformLearner_apply (T : α → β) (e : γ ≃ γ') (A : OnlineLearner β γ')
    (h : List (α × γ)) (x : α) :
    transformLearner T e A h x = e.symm (A (h.map (Prod.map T e)) (T x)) := by rfl

private theorem mistakesFrom_transformLearner [DecidableEq γ] [DecidableEq γ'] (T : α → β)
    (e : γ ≃ γ') (A : OnlineLearner β γ') (h S : List (α × γ)) :
    mistakesFrom (transformLearner T e A) h S =
      mistakesFrom A (h.map (Prod.map T e)) (S.map (Prod.map T e)) := by
  induction S generalizing h with
  | nil => simp
  | cons p S ih =>
    obtain ⟨x, y⟩ := p
    simp only [mistakesFrom_cons, transformLearner_apply, e.symm_apply_eq, List.map_cons,
      List.map_nil, Prod.map_apply, ih, List.map_append]

/-- The transformed learner makes the exact same number of mistakes on `S` as `A` makes on the
transformed sequence `S.map (Prod.map T e)` [Littlestone1988, §6, Theorem 10]. -/
theorem mistakes_transformLearner [DecidableEq γ] [DecidableEq γ'] (T : α → β) (e : γ ≃ γ')
    (A : OnlineLearner β γ') (S : List (α × γ)) :
    mistakes (transformLearner T e A) S = mistakes A (S.map (Prod.map T e)) := by
  simpa [mistakes] using mistakesFrom_transformLearner T e A [] S

/-- **Littlestone's Theorem 10** [Littlestone1988, §6]: transforming `A` along `T : α → β` and
`e : γ ≃ γ'` gives mistake bound on `{f | ∃ g ∈ C, f = e.symm ∘ g ∘ T}` at most
`mistakeBound A C`. -/
theorem mistakeBound_transformLearner_le [DecidableEq γ] [DecidableEq γ'] (T : α → β) (e : γ ≃ γ')
    (A : OnlineLearner β γ') (C : ConceptClass β γ') :
    mistakeBound (transformLearner T e A) {f | ∃ g ∈ C, f = e.symm ∘ g ∘ T} ≤ mistakeBound A C := by
  refine mistakeBound_le_iff.mpr fun S hS => ?_
  obtain ⟨f, ⟨g, hg, rfl⟩, hfS⟩ := realizable_iff.mp hS
  rw [mistakes_transformLearner]
  refine mistakes_le_mistakeBound (realizable_iff.mpr ⟨g, hg, fun p hp => ?_⟩)
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact e.symm_apply_eq.mp (hfS q hq)

/-- Theorem 10 for the optimal mistake bound: pulling back a concept class along `(T, e)` cannot
increase `optimalMistakeBound` [Littlestone1988, §6]. -/
theorem optimalMistakeBound_comp_le [DecidableEq γ] [DecidableEq γ'] (T : α → β) (e : γ ≃ γ')
    (C : ConceptClass β γ') :
    optimalMistakeBound {f | ∃ g ∈ C, f = e.symm ∘ g ∘ T} ≤ optimalMistakeBound C :=
  le_optimalMistakeBound_iff.mpr fun A =>
    (optimalMistakeBound_le (transformLearner T e A) _).trans
      (mistakeBound_transformLearner_le T e A C)

end Cslib.MachineLearning.OnlineLearning.MistakeBound
