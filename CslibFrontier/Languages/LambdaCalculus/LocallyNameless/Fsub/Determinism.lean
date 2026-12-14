/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Fsub.Reduction
public import Cslib.Foundations.Relation.Defs
import Cslib.Foundations.Relation.Confluence
import Cslib.Foundations.Relation.Termination

/-!
# Deterministic evaluation of polymorphic terms with subtyping

The existing call-by-value reduction for `Fsub` includes term and type application, let
bindings, and sums. Values do not reduce, and evaluation has at most one next term. Thus
different terminating executions of the same program cannot return different values.

## Main results

* `Term.Value.normal`: values have no reduction step.
* `Term.Red.deterministic`: call-by-value reduction is right unique.
* `Term.Red.unique_value`: terminating evaluations agree on their result.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Fsub.Term

variable {Var : Type*} {t u v : Term Var}

/-- Values have no call-by-value reduction step. -/
theorem Value.normal (h : t.Value) : Relation.Normal Red t := by
  induction h with
  | abs _ | tabs _ => rintro ⟨_, h⟩; cases h
  | inl _ ih =>
    rintro ⟨_, h⟩
    cases h with
    | inl h => exact ih ⟨_, h⟩
  | inr _ ih =>
    rintro ⟨_, h⟩
    cases h with
    | inr h => exact ih ⟨_, h⟩

/-- The call-by-value semantics chooses at most one next term. -/
theorem Red.deterministic : Relator.RightUnique (@Red Var) := by
  intro t u v hu
  induction hu generalizing v <;> intro hv <;> cases hv
  all_goals grind [Value.normal]

/-- Two terminating evaluations of the same term return the same value. -/
theorem Red.unique_value (hu : Relation.ReflTransGen Red t u)
    (hv : Relation.ReflTransGen Red t v) (vu : u.Value) (vv : v.Value) : u = v := by
  obtain ⟨w, huw, hvw⟩ := Relation.RightUnique.to_confluent Red.deterministic hu hv
  exact (vu.normal.reflTransGen_eq huw).trans (vv.normal.reflTransGen_eq hvw).symm

end Cslib.LambdaCalculus.LocallyNameless.Fsub.Term
