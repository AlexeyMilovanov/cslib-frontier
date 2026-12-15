/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.EvalPure
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Probability.Product

/-!
# Independent replies to adaptive queries without repetitions

A program that never repeats a query can draw fresh independent replies or read from
a random table. The proof freezes a single coordinate at each branch. Its continuation
has zero remaining budget for that coordinate, so the frozen value cannot affect later draws.

## Main results

* `evalWith_eq_pi_map_of_isCostBounded` identifies the online law with the pushforward
  of the product law under deterministic evaluation.
-/

public section

namespace Cslib.OracleComp

open Cslib.Probability

variable {ι : Type} [Fintype ι] [DecidableEq ι] {spec : ι → Type}
  [∀ i, Finite (spec i)] {α : Type}

/-- For an adaptive program using each key at most once on every execution path,
the online distribution is the pushforward of the independent product law under
deterministic evaluation. The keys can have different response types and laws. -/
theorem evalWith_eq_pi_map_of_isCostBounded (p : ∀ i, PMF (spec i)) (prog : OracleComp spec α)
    (h : ∀ i, IsCostBounded (fun j => if j = i then 1 else 0) prog 1) :
    evalWith p prog = (PMF.pi p).map fun t => evalPure t prog := by
  suffices aux : ∀ d : ∀ i, PMF (spec i),
      (∀ i, ∃ n, IsCostBounded (fun j => if j = i then 1 else 0) prog n ∧
        n ≤ 1 ∧ (0 < n → p i = d i)) →
      evalWith p prog = (PMF.pi d).map fun t => evalPure t prog from
    aux p fun i => ⟨1, h i, le_rfl, fun _ => rfl⟩
  clear h
  induction prog using OracleComp.induction with
  | pure a =>
    intro d _
    simp [PMF.map_const, Function.const_def]
  | query_bind q cont ih =>
    intro d hd
    obtain ⟨n, hn, hn', heq⟩ := hd q
    have hq := (IsCostBounded.liftBind_iff.mp hn).1
    simp only [↓reduceIte] at hq
    change evalWith p (query q >>= cont) = (PMF.pi d).map fun t => evalPure t (query q >>= cont)
    rw [evalWith_bind, evalWith_query, heq hq]
    simp only [evalPure_bind, evalPure_query]
    have hpair := congrArg
      (PMF.map fun x : spec q × (∀ i, spec i) => evalPure x.2 (cont x.1))
      (PMF.pi_bind_update_pair d q)
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at hpair
    refine Eq.trans ?_ hpair
    congr 1
    funext b
    apply ih b
    intro i
    obtain ⟨m, hm, hm', he⟩ := hd i
    refine ⟨_, (IsCostBounded.liftBind_iff.mp hm).2 b, Nat.sub_le _ _ |>.trans hm', ?_⟩
    intro hp
    by_cases hi : i = q
    · subst i
      simp at hp
      omega
    · rw [Function.update_of_ne hi]
      exact he (by omega)

end Cslib.OracleComp
