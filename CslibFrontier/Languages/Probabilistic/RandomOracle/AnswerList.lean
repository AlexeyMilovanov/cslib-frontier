/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Pre-resolving a finite list of lazy random-oracle queries

`RandomOracle.answerList` sequentially resolves every fresh query in a finite list `qs : List Query`
against a lazy `Cache Response`, preserving any already-populated entries. Two lazy
`RandomOracle.answer` queries always commute (`answer_comm`), and lifting that commutation over
`qs` lets a trailing `RandomOracle.answer` query move before `answerList`
(`answerList_bind_answer`) so game hops can pre-populate future trapdoor queries before a protocol
step executes.

## Main definitions

* `Cslib.RandomOracle.answerList`: sequentially populate every query in `qs` against `cache`
  (unfolding at the head `q :: qs` via `Cslib.RandomOracle.answerList_cons`).

## Main results

* `Cslib.RandomOracle.answer_comm`: two `RandomOracle.answer` calls commute on joint outcome and
  cache.
* `Cslib.RandomOracle.answerList_bind_answer`: commute a trailing `RandomOracle.answer` step before
  `answerList`.
* `Cslib.RandomOracle.answer_update_of_ne`: updating an unrelated cache key commutes with
  `RandomOracle.answer`.
* `Cslib.RandomOracle.answerList_cons_of_some`, `Cslib.RandomOracle.answerList_cons_of_mem`,
  `Cslib.RandomOracle.mem_support_answerList`: cache-hit elimination, idempotence on cached
  elements, and support invariance/coverage of `answerList`.
-/

public section

namespace Cslib.RandomOracle

open Probability

universe u

variable {Query : Type u} {Response : Query → Type u}

/-- Sequentially answer every fresh query in `qs` from `distribution` against `cache`, leaving
already-cached queries unchanged. -/
@[expose] noncomputable def answerList [DecidableEq Query]
    (distribution : (q : Query) → PMF (Response q)) :
    List Query → Cache Response → PMF (Cache Response)
  | [], cache => PMF.pure cache
  | q :: qs, cache =>
    match cache q with
    | some _ => answerList distribution qs cache
    | none => (distribution q).bind fun v =>
        answerList distribution qs (Function.update cache q (some v))

/-- Unfold `answerList` at the head `q :: qs` via a single `RandomOracle.answer` step. -/
theorem answerList_cons [DecidableEq Query] (distribution : (q : Query) → PMF (Response q))
    (q : Query) (qs : List Query) (cache : Cache Response) :
    answerList distribution (q :: qs) cache =
      (answer distribution q cache).bind fun (_, cache') => answerList distribution qs cache' := by
  cases hq : cache q with
  | some _ => simp [answerList, answer, hq]
  | none => simp only [answerList, answer, hq, PMF.bind_map, Function.comp_def]

/-- Two lazy `RandomOracle.answer` queries on `cache` commute, producing the same joint
distribution over both answers and the updated cache. -/
theorem answer_comm [DecidableEq Query] (distribution : (q : Query) → PMF (Response q))
    (q₁ q₂ : Query) (cache : Cache Response) :
    ((answer distribution q₁ cache).bind fun (v₁, cache₁) =>
        (answer distribution q₂ cache₁).map fun (v₂, cache₂) => ((v₁, v₂), cache₂)) =
      (answer distribution q₂ cache).bind fun (v₂, cache₁) =>
        (answer distribution q₁ cache₁).map fun (v₁, cache₂) => ((v₁, v₂), cache₂) := by
  by_cases h12 : q₁ = q₂
  · subst h12; cases h : cache q₁ <;>
      simp only [answer, h, pmf_norm, Function.update_self]
  · cases h1 : cache q₁ <;> cases h2 : cache q₂
    · simp only [answer, h1, h2, Function.update_of_ne h12, Function.update_of_ne (Ne.symm h12),
        pmf_norm]
      pmf_swap with v₂ v₁
      rw [Function.update_comm h12]
    · simp only [answer, h1, h2, Function.update_of_ne (Ne.symm h12), pmf_norm]
      exact PMF.bind_pure_comp _ _
    · simp only [answer, h1, h2, Function.update_of_ne h12, pmf_norm]
      exact (PMF.bind_pure_comp _ _).symm
    · simp only [answer, h1, h2, pmf_norm]

/-- Commuting a trailing `RandomOracle.answer` query before `answerList`. -/
theorem answerList_bind_answer [DecidableEq Query]
    (distribution : (q : Query) → PMF (Response q))
    (qs : List Query) (q : Query) (cache : Cache Response) :
    (answerList distribution qs cache).bind (fun cache₁ => answer distribution q cache₁) =
      (answer distribution q cache).bind fun (v, cache₁) =>
        (answerList distribution qs cache₁).map fun cache₂ => (v, cache₂) := by
  induction qs generalizing cache with
  | nil => simp only [answerList, PMF.pure_bind, PMF.pure_map]; exact (PMF.bind_pure _).symm
  | cons q' qs' ih =>
    simp only [answerList_cons, PMF.bind_bind, ih]
    trans ((answer distribution q' cache).bind fun (v', cache₁) =>
        (answer distribution q cache₁).map fun (v, cache₂) => ((v', v), cache₂)).bind
        fun ((_, v), cache₂) => (answerList distribution qs' cache₂).map fun cache₃ => (v, cache₃)
    · simp only [pmf_norm]
    · rw [answer_comm]; simp only [pmf_norm]

/-- Skip a head query in `answerList` when `cache` already assigns it a value. -/
theorem answerList_cons_of_some [DecidableEq Query]
    (distribution : (q : Query) → PMF (Response q))
    {q : Query} {v : Response q} (qs : List Query) {cache : Cache Response}
    (hq : cache q = some v) :
    answerList distribution (q :: qs) cache = answerList distribution qs cache := by
  rw [answerList_cons, answer_of_some _ cache q v hq, PMF.pure_bind]

/-- A repeated query already present in `qs` leaves `answerList` unchanged. -/
theorem answerList_cons_of_mem [DecidableEq Query]
    (distribution : (q : Query) → PMF (Response q))
    {q : Query} {qs : List Query} (hq : q ∈ qs) (cache : Cache Response) :
    answerList distribution (q :: qs) cache = answerList distribution qs cache := by
  induction qs generalizing cache with
  | nil => nomatch hq
  | cons y ys ih =>
    rcases List.mem_cons.mp hq with rfl | hy
    · cases hq₀ : cache q with
      | some v =>
        rw [answerList_cons_of_some distribution (q :: ys) hq₀,
          answerList_cons_of_some distribution ys hq₀]
      | none =>
        simp only [answerList_cons, answer_of_none _ cache q hq₀, PMF.bind_map, Function.comp_def]
        congr 1
        funext v
        rw [← answerList_cons]
        exact answerList_cons_of_some distribution ys (Function.update_self q (some v) cache)
    · rw [answerList_cons]
      conv_rhs => rw [answerList_cons]
      simp only [answerList_cons]
      have hcomm := congrArg (PMF.bind · fun (_, c) => answerList distribution ys c)
        (answer_comm distribution q y cache)
      simp only [pmf_norm] at hcomm
      rw [hcomm]
      congr 1
      funext ⟨_, cache₁⟩
      rw [← answerList_cons]
      exact ih hy cache₁

/-- Any cache in the support of `answerList distribution qs cache` preserves all entries already in
`cache` and assigns `some` to every query in `qs`. -/
theorem mem_support_answerList [DecidableEq Query]
    (distribution : (q : Query) → PMF (Response q))
    (qs : List Query) (cache : Cache Response) {cache' : Cache Response}
    (hm : cache' ∈ (answerList distribution qs cache).support) :
    (∀ q v, cache q = some v → cache' q = some v) ∧ (∀ q ∈ qs, (cache' q).isSome = true) := by
  induction qs generalizing cache with
  | nil =>
    supp_cases hm [answerList]
    exact ⟨fun _ _ h => h, fun _ hq => nomatch hq⟩
  | cons y ys ih =>
    rw [answerList_cons] at hm
    supp_cases hm with ⟨⟨v, cache₁⟩, hy, hys⟩
    obtain ⟨hkeep, hdom⟩ := ih cache₁ hys
    cases hy₀ : cache y with
    | some v₀ =>
      rw [answer_of_some _ cache y v₀ hy₀] at hy
      supp_cases hy
      exact ⟨hkeep, fun q hq => by
        rcases List.mem_cons.mp hq with hqy | hq'
        · rw [hqy, hkeep _ _ hy₀]
          rfl
        · exact hdom q hq'⟩
    | none =>
      rw [answer_of_none _ cache y hy₀] at hy
      supp_cases hy with ⟨v, -, -, hupd⟩
      subst hupd
      exact ⟨fun q v' hq => hkeep q v' (by
          by_cases hqy : q = y
          · subst hqy
            rw [hy₀] at hq
            cases hq
          · rw [Function.update_of_ne hqy]
            exact hq),
        fun q hq => by
          rcases List.mem_cons.mp hq with hqy | hq'
          · rw [hqy, hkeep y v (Function.update_self y (some v) cache)]
            rfl
          · exact hdom q hq'⟩

/-- Updating an unrelated cache entry commutes with `RandomOracle.answer`. -/
theorem answer_update_of_ne [DecidableEq Query]
    (distribution : (q : Query) → PMF (Response q)) {q target : Query} (hne : q ≠ target)
    (w : Response target) (cache : Cache Response) :
    answer distribution q (Function.update cache target (some w)) =
      (answer distribution q cache).map fun (v, c') =>
        (v, Function.update c' target (some w)) := by
  cases hlk : cache q with
  | some v => simp [answer, Function.update_of_ne hne, hlk]
  | none =>
    simp only [answer, Function.update_of_ne hne, hlk, PMF.map_comp, Function.comp_def]
    congr 1 with v : 1
    rw [Function.update_comm hne]

end Cslib.RandomOracle

end
