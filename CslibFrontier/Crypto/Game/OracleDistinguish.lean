/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Languages.Probabilistic.RandomOracle

/-!
# Distinguishing games with adaptive stateful-oracle access

Definitions, statistical-closeness transfer, and boundary witnesses for distinguishing games with
adaptive stateful-oracle access (used by `CslibFrontier.Crypto.Protocols.MPC.RandomOracle`).

In random-oracle and stateful-oracle security definitions, a distinguisher receives a payload
together with adaptive access to an oracle whose state (for instance, an association-list
random-oracle cache) carries over from the preceding execution.

This module defines that experiment once, parametrically over the stateful oracle handler and state
type:

* `runOracleDistinguisher`: binds a `(payload, state)` distribution into an adaptive
  `ProbOracleComp` distinguisher executed against `oracle`.
* `oracleDistAdvantage`: `Game.advantage` between `idealDist` and `realDist` under `oracle`
  (ideal-first, matching `MPC.semiHonestAdvantage`).
* `OracleAdvBound`: concrete `qD`-query-bounded distinguishing-advantage bound supporting
  distinguisher-dependent reduction bounds.

The `CloseTo` interface lemma `oracleDistAdvantage_le_of_closeTo` lifts
`Game.advantage_bind_le_of_closeTo` directly to `oracleDistAdvantage`.

## Main definitions

* `Cslib.Crypto.Game.runOracleDistinguisher`: adaptive stateful-oracle distinguishing game.
* `Cslib.Crypto.Game.oracleDistAdvantage`: distinguishing advantage between two `(payload, state)`
  distributions under a stateful oracle.
* `Cslib.Crypto.Game.OracleAdvBound`: concrete advantage bound for query-bounded adaptive
  distinguishers.
-/

public section

namespace Cslib.Crypto.Game

open Probability
open scoped Cslib NNReal ENNReal

section Stateful

variable {ι S X : Type} {spec : OracleSpec ι}

/-- Run an adaptive oracle distinguisher `D` on `(x, st)` drawn from `dist`, executing `D x`
against stateful handler `oracle` from state `st` and taking its Boolean output marginal. -/
@[expose] noncomputable def runOracleDistinguisher
    (oracle : (q : ι) → StateT S PMF (spec q)) (dist : PMF (X × S))
    (D : X → ProbOracleComp spec Bool) : Game :=
  dist.bind fun (x, st) => (ProbOracleComp.runWith oracle (D x) st).map Prod.fst

/-- Distinguishing advantage of an adaptive oracle distinguisher `D` between `idealDist` and
`realDist` under stateful handler `oracle` (ideal-first). -/
@[expose] noncomputable def oracleDistAdvantage
    (oracle : (q : ι) → StateT S PMF (spec q)) (idealDist realDist : PMF (X × S))
    (D : X → ProbOracleComp spec Bool) : ℝ≥0 :=
  Game.advantage (runOracleDistinguisher oracle idealDist D)
    (runOracleDistinguisher oracle realDist D)

/-- Statistical closeness `CloseTo` between `(payload, state)` distributions bounds
`oracleDistAdvantage` against every adaptive distinguisher `D`. -/
theorem oracleDistAdvantage_le_of_closeTo (oracle : (q : ι) → StateT S PMF (spec q))
    {idealDist realDist : PMF (X × S)} {ε : ℝ≥0} (hclose : CloseTo idealDist realDist ε)
    (D : X → ProbOracleComp spec Bool) :
    oracleDistAdvantage oracle idealDist realDist D ≤ ε :=
  Game.advantage_bind_le_of_closeTo hclose fun (x, st) =>
    (ProbOracleComp.runWith oracle (D x) st).map Prod.fst

/-- Concrete advantage bound for all `qD`-query-bounded adaptive distinguishers between `idealDist`
and `realDist` under stateful handler `oracle` (unindexed stateful counterpart to
`Game.IndistinguishableWithin`, additionally allowing `D`-dependent reduction bounds; when `bound`
depends on `D`, the statement is a reduction lemma rather than a standalone security claim). -/
@[expose] def OracleAdvBound (oracle : (q : ι) → StateT S PMF (spec q))
    (idealDist realDist : PMF (X × S))
    (bound : ℕ → (X → ProbOracleComp spec Bool) → ℝ≥0) : Prop :=
  ∀ (qD : ℕ) (D : X → ProbOracleComp spec Bool),
    (∀ x, (D x).IsQueryBounded qD) →
      oracleDistAdvantage oracle idealDist realDist D ≤ bound qD D

end Stateful

/-- Non-vacuity witness for `OracleAdvBound`: comparing a uniform payload bit against constant
`true` under `memoize` has tight advantage `2⁻¹`, attained by the 0-query distinguisher returning
the payload bit. -/
private example :
    let oracle := Cslib.memoize (fun _ : Bool => PMF.uniformOfFintype Bool)
    let idealDist : PMF (Bool × List (Bool × Bool)) :=
      (PMF.uniformOfFintype Bool).map fun b => (b, [])
    let realDist : PMF (Bool × List (Bool × Bool)) := PMF.pure (true, [])
    OracleAdvBound oracle idealDist realDist (fun _ _ => 2⁻¹) ∧
      ∃ D : Bool → ProbOracleComp (fun _ : Bool => Bool) Bool,
        (∀ b, (D b).IsQueryBounded 0) ∧
          oracleDistAdvantage oracle idealDist realDist D = 2⁻¹ := by
  intro oracle idealDist realDist
  refine ⟨?_, fun b => pure b, fun _ => OracleComp.IsCostBounded.pure _ _, ?_⟩
  · have hct : CloseTo (PMF.uniformOfFintype Bool) (PMF.pure true) (2⁻¹ : ℝ≥0) :=
      Game.closeTo_iff_advantage_le.2 (by
        rw [Game.advantage_comm, Game.advantage_pure_true_uniformBool])
    have hmap : CloseTo idealDist realDist (2⁻¹ : ℝ≥0) := by
      simpa only [idealDist, realDist, PMF.pure_map] using
        hct.map (fun b => (b, ([] : List (Bool × Bool))))
    exact fun _ D _ => oracleDistAdvantage_le_of_closeTo oracle hmap D
  · have hideal : runOracleDistinguisher oracle idealDist (fun b => pure b) =
        PMF.uniformOfFintype Bool := by
      simp [runOracleDistinguisher, idealDist, ProbOracleComp.runWith_pure, PMF.bind_map,
        Function.comp_def]
    have hreal : runOracleDistinguisher oracle realDist (fun b => pure b) = PMF.pure true := by
      simp [runOracleDistinguisher, realDist, ProbOracleComp.runWith_pure]
    rw [oracleDistAdvantage, hideal, hreal, Game.advantage_comm]
    exact Game.advantage_pure_true_uniformBool

/-- Boundary witness exercising the carried-over oracle state `st`: two laws with identical
payload `()` and distinct cached answers for `()` have advantage `1` against the 1-query
distinguisher querying `()`. (If `D` were run from the empty cache `[]` instead of `st`, both
laws would yield the same uniform bit distribution and advantage `0`.) -/
private example :
    let oracle := Cslib.memoize (fun _ : Unit => PMF.uniformOfFintype Bool)
    let idealDist : PMF (Unit × List (Unit × Bool)) := PMF.pure ((), [((), true)])
    let realDist : PMF (Unit × List (Unit × Bool)) := PMF.pure ((), [((), false)])
    let D : Unit → ProbOracleComp (fun _ : Unit => Bool) Bool := fun _ => ProbOracleComp.query ()
    (∀ u, (D u).IsQueryBounded 1) ∧
      oracleDistAdvantage oracle idealDist realDist D = 1 := by
  intro oracle idealDist realDist D
  refine ⟨fun _ => ProbOracleComp.isCostBounded_query (fun _ => 1) (), ?_⟩
  have hideal : runOracleDistinguisher oracle idealDist D = PMF.pure true := by
    simp [runOracleDistinguisher, idealDist, D, oracle, Cslib.memoize,
      ProbOracleComp.runWith_query]
  have hreal : runOracleDistinguisher oracle realDist D = PMF.pure false := by
    simp [runOracleDistinguisher, realDist, D, oracle, Cslib.memoize,
      ProbOracleComp.runWith_query]
  rw [oracleDistAdvantage, hideal, hreal, Game.advantage_pure_false]
  simp [Game.succProbability]

end Cslib.Crypto.Game
