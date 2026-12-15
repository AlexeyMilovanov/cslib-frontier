/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution

/-!
# Support and stateful runs of substituted programs

Running `ProbOracleComp.simulate handler A` against a stateful oracle is a stateful run of `A`
itself, in which each external query `q` is answered by running `handler q` against that oracle
from the current state. This lets a reduction built with `simulate` be analysed through
`runWith`, for example with an identical-until-bad bound, without unfolding the substitution.

## Main results

* `Cslib.ProbOracleComp.support_simulate_subset`: substitution cannot add possible results.
* `Cslib.ProbOracleComp.runWith_simulate`: a stateful run of a substituted program.
-/

public section

namespace Cslib.ProbOracleComp

universe u v w

variable {Query : Type u} {Query' : Type v} {State : Type} {α : Type w}
  {spec : Query → Type} {spec' : Query' → Type}

/-- A handler may restrict possible replies to a query. Every result after substitution is
already possible with unrestricted replies to the original queries. -/
theorem support_simulate_subset (handler : (q : Query') → ProbOracleComp spec (spec' q))
    (program : ProbOracleComp spec' α) :
    OracleComp.support (simulate handler program) ⊆ OracleComp.support program := by
  rw [simulate, OracleComp.support, OracleComp.supportWith_substitute]
  exact OracleComp.supportWith_mono (fun _ => Set.subset_univ _) program

/-- Running a substituted program against `oracle` runs the original program against the oracle
that runs each handler program against `oracle`. -/
theorem runWith_simulate (oracle : (q : Query) → StateT State PMF (spec q))
    (handler : (q : Query') → ProbOracleComp spec (spec' q)) (program : ProbOracleComp spec' α)
    (s : State) :
    runWith oracle (simulate handler program) s =
      runWith (fun q => runWith oracle (handler q)) program s := by
  rw [simulate, runWith, OracleComp.runWith_substitute, runWith]
  congr 1 with q state : 2
  cases q with
  | inl n =>
    change runWith oracle (sample (ProbComp.unifFin n)) state =
      (ProbComp.unifOracle n).map (·, state)
    rw [runWith_sample, ProbComp.eval_unifFin]
    rfl
  | inr q => rfl

end Cslib.ProbOracleComp
