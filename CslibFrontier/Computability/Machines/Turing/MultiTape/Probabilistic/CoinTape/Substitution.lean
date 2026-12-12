/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.SuppCases

/-!
# Substituting external calls and output bounds in saved-coin replay

Replacing the source machine's query programs commutes with replay as an equality of free
programs. The fixed private tape and all effects of the substituted external calls are retained.
Each replayed coin advances the clock by one step, so any supported output tape grows by at most
the length of the supplied coin tape.

## Main results

* `Turing.MultiTapePTM.interpret_runCoins`: substitution commutes with saved-coin execution.
* `Turing.MultiTapePTM.length_output_runConfigFromCoins_le`,
  `Turing.MultiTapePTM.length_output_runCoins_le`: output-length bounds along saved-coin replay.

## References

Original consequences of the shared interpreter's substitution law.
-/

public section

namespace Turing.MultiTapePTM

open Cslib MultiTapeMachine

variable {k : ℕ} {Symbol State Oracle Query : Type} {spec : OracleSpec Query}
  {input : List Symbol} [DecidableEq Oracle]

/-- Replacing external calls commutes with fixed-coin replay, without changing the coin tape. -/
theorem interpret_runConfigFromCoins_substitute {Query' : Type}
    {target : OracleSpec Query'} (machine : MultiTapePTM k Symbol State Oracle)
    (query : Oracle → List Symbol → OracleComp spec (List Symbol))
    (handler : (q : Query) → OracleComp target (spec q)) (coins : List Bool)
    (cfg : Config k Symbol State Oracle input) :
    OracleComp.interpret handler (machine.runConfigFromCoins query coins cfg) =
      machine.runConfigFromCoins (fun op word => OracleComp.interpret handler (query op word))
        coins cfg := by
  induction coins generalizing cfg with
  | nil => rfl
  | cons bit coins ih =>
    simp only [runConfigFromCoins_cons, interp_norm, runConfigFrom,
      MultiTapeMachine.interpret_runConfigFrom, ih]

/-- Substituting external calls preserves the output and all effects of fixed-coin replay. -/
theorem interpret_runCoins {Query' : Type} {target : OracleSpec Query'}
    (machine : MultiTapePTM k Symbol State Oracle)
    (query : Oracle → List Symbol → OracleComp spec (List Symbol))
    (handler : (q : Query) → OracleComp target (spec q)) (coins : List Bool)
    (input : List Symbol) :
    OracleComp.interpret handler (machine.runCoins query coins input) =
      machine.runCoins (fun op word => OracleComp.interpret handler (query op word))
        coins input := by
  simp only [runCoins, runFromCoins, OracleComp.interpret_map,
    interpret_runConfigFromCoins_substitute]

/-- Replaying `coins` from a configuration writes at most `coins.length` additional symbols to the
output tape on every supported execution path. -/
theorem length_output_runConfigFromCoins_le {OracleState : Type}
    (machine : MultiTapePTM k Symbol State Oracle)
    (query : Oracle → List Symbol → OracleComp spec (List Symbol))
    (oracle : (q : Query) → StateT OracleState PMF (spec q))
    (coins : List Bool) (cfg final : Config k Symbol State Oracle input)
    (s s' : OracleState)
    (h : (final, s') ∈
      ((OracleComp.interpret oracle (machine.runConfigFromCoins query coins cfg)).run s).support) :
    final.tapes.output.length ≤ cfg.tapes.output.length + coins.length := by
  induction coins generalizing cfg s with
  | nil =>
    supp_cases h [runConfigFromCoins, List.foldlM_nil, interp_norm, pmf_norm]
    simp
  | cons bit coins ih =>
    supp_cases h [runConfigFromCoins_cons, interp_norm, pmf_norm] with ⟨⟨mid, smid⟩, h1, h2⟩
    have hstep := MultiTapeMachine.length_output_runConfigFrom_le machine
      (fun choices => choices <$> pure bit) query oracle 1 cfg mid s smid h1
    have hrest := ih mid smid h2
    simp only [List.length_cons]
    omega

/-- Every output word in the support of `machine.runCoins` has length at most `coins.length`. -/
theorem length_output_runCoins_le {OracleState : Type}
    (machine : MultiTapePTM k Symbol State Oracle)
    (query : Oracle → List Symbol → OracleComp spec (List Symbol))
    (oracle : (q : Query) → StateT OracleState PMF (spec q))
    (coins : List Bool) (input w : List Symbol) (s s' : OracleState)
    (h : (w, s') ∈
      ((OracleComp.interpret oracle (machine.runCoins query coins input)).run s).support) :
    w.length ≤ coins.length := by
  supp_cases h [runCoins, runFromCoins, interp_norm, pmf_norm] with ⟨⟨final, smid⟩, hf, heq⟩
  rcases heq with ⟨rfl, rfl⟩
  simpa [MultiTapeMachine.initialConfig] using
    length_output_runConfigFromCoins_le machine query oracle coins
      (machine.initialConfig input) final s smid hf

end Turing.MultiTapePTM
