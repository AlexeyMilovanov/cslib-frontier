/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution

/-!
# Query budgets of substituted programs

A reduction built with `ProbOracleComp.simulate handler A` keeps `A`'s private samples and replaces
each external query `q` by the program `handler q`. When every handler program costs at most the
cost of the query it replaces, the reduction keeps `A`'s budget. In particular, a reduction whose
handlers each make at most one query makes at most as many queries as `A`, and a handler family
whose external queries all satisfy `p'` yields a substituted program whose external queries all
satisfy `p'`.

## Main results

* `Cslib.ProbOracleComp.isCostBounded_simulate`: substitution preserves cost budgets.
* `Cslib.ProbOracleComp.isQueryBounded_simulate_withSamples`: count private samples as well.
* `Cslib.ProbOracleComp.IsQueryBounded.simulate`: one-query handlers preserve query budgets.
* `Cslib.ProbOracleComp.queriesSatisfy_simulate`: handler query predicates propagate through
  substitution.
-/

public section

namespace Cslib.ProbOracleComp

open OracleComp

universe u v

variable {Query : Type u} {Query' : Type v} {α : Type}
  {spec : Query → Type} {spec' : Query' → Type}

/-- A substituted program costs at most `n` when the original program does and each handler
program costs at most the cost of the query it replaces. Private samples retain their costs. -/
theorem isCostBounded_simulate {coinCost : ℕ → ℕ} {cost : Query → ℕ} {cost' : Query' → ℕ}
    {handler : (q : Query) → ProbOracleComp spec' (spec q)}
    (hhandler : ∀ q, IsCostBounded (Sum.elim coinCost cost') (handler q) (cost q))
    {program : ProbOracleComp spec α} {n : ℕ}
    (h : IsCostBounded (Sum.elim coinCost cost) program n) :
    IsCostBounded (Sum.elim coinCost cost') (ProbOracleComp.simulate handler program) n := by
  rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  refine h.interpret fun q => ?_
  cases q with
  | inl k =>
    change IsCostBounded _ (sample (ProbComp.unifFin k)) (coinCost k)
    rw [sample_eq_liftLeft, ProbComp.unifFin, liftLeft_query]
    exact IsCostBounded.query (cost := Sum.elim coinCost cost') (.inl k)
  | inr q => exact hhandler q

/-- One-call handlers preserve a budget that also charges each private sample one call. -/
theorem isQueryBounded_simulate_withSamples
    {handler : (q : Query) → ProbOracleComp spec' (spec q)}
    (hh : ∀ q, OracleComp.IsQueryBounded (handler q) 1)
    {p : ProbOracleComp spec α} {n : ℕ} (hp : OracleComp.IsQueryBounded p n) :
    OracleComp.IsQueryBounded (simulate handler p) n := by
  have h₁ : Sum.elim (fun _ : ℕ => 1) (fun _ : Query => 1) = fun _ => (1 : ℕ) := by
    funext q
    cases q <;> rfl
  have h₂ : Sum.elim (fun _ : ℕ => 1) (fun _ : Query' => 1) = fun _ => (1 : ℕ) := by
    funext q
    cases q <;> rfl
  simpa only [h₂] using isCostBounded_simulate (coinCost := fun _ => 1) (cost := fun _ => 1)
    (cost' := fun _ => 1) (handler := handler) (program := p) (n := n)
    (fun q => by rw [h₂]; exact hh q) (by rw [h₁]; exact hp)

/-- A substituted program makes at most `n` queries when the original program does and each
handler program makes at most one. -/
theorem IsQueryBounded.simulate {handler : (q : Query) → ProbOracleComp spec' (spec q)}
    (hhandler : ∀ q, (handler q).IsQueryBounded 1) {program : ProbOracleComp spec α} {n : ℕ}
    (h : program.IsQueryBounded n) : (ProbOracleComp.simulate handler program).IsQueryBounded n :=
  isCostBounded_simulate (cost := fun _ => 1) (cost' := fun _ => 1) hhandler h

/-- A substituted program asks only external queries satisfying `p'` when every handler program
does, whatever the original program asks. -/
theorem queriesSatisfy_simulate {p' : Query' → Prop}
    {handler : (q : Query) → ProbOracleComp spec' (spec q)}
    (hhandler : ∀ q, (handler q).QueriesSatisfy p') (program : ProbOracleComp spec α) :
    (ProbOracleComp.simulate handler program).QueriesSatisfy p' := by
  classical
  have h0 : IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 0)) program 0 :=
    IsCostBounded.of_forall_cost_eq_zero (fun q => by cases q <;> rfl) program
  refine (isCostBounded_simulate (cost := fun _ => 0)
    (cost' := fun q : Query' => if p' q then 0 else 1)
    (fun q => (hhandler q).of_le fun r => ?_) h0).of_le fun r => ?_ <;>
  · cases r <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> simp_all

end Cslib.ProbOracleComp
