/-
Copyright (c) 2026 Karn Seth and Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Support

/-!
# Oracle runs with terminal observations

An observation preserved by every step after a state condition becomes true is already known
at the end of any run from that state (`Cslib.ProbOracleComp.map_runWith_of_frozen`).
When two oracles agree up to the point at which they record such an observation, they give
it the same distribution (`Cslib.ProbOracleComp.runWith_map_eq_of_terminal`). Once a monotone
Boolean bad flag becomes `true`, masking a Boolean output with `!bad` gives `PMF.pure false`
(`Cslib.ProbOracleComp.map_runWith_eq_pure_false_of_bad`).
-/

public section

namespace Cslib.ProbOracleComp

/-- From a state in which an observation is frozen, the observation at the end of a run is the
observation of the starting state. -/
theorem map_runWith_of_frozen {Q : Type} {spec : Q → Type} {T Ω β : Type}
    (step : (q : Q) → StateT T PMF (spec q)) (dead : T → Prop) (obs : T → Ω)
    (hdead : ∀ q t, dead t → ∀ a t', (a, t') ∈ (step q t).support → dead t' ∧ obs t' = obs t)
    (prog : ProbOracleComp spec β) (t : T) (ht : dead t) :
    (ProbOracleComp.runWith step prog t).map (fun x => obs x.2) = PMF.pure (obs t) :=
  Probability.PMF.map_eq_pure_iff.mpr fun (a, t') h =>
    (runWith_invariant step (fun s => dead s ∧ obs s = obs t)
      (fun q s hs reply s' hreply =>
        let hnext := hdead q s hs.1 reply s' hreply
        ⟨hnext.1, hnext.2.trans hs.2⟩) prog t ⟨ht, rfl⟩ a t' h).2

/-- Two oracles give the same final observation when their steps agree while the observation
is absent, and any recorded observation is preserved by each subsequent step. -/
theorem runWith_map_eq_of_terminal {Query State Result α : Type}
    {spec : Query → Type} (first second : (q : Query) → State → PMF (spec q × State))
    (observe : State → Option Result)
    (agree : ∀ q s, observe s = none → first q s = second q s)
    (firstStable : ∀ q s r, observe s = some r →
      ∀ a t, (a, t) ∈ (first q s).support → observe t = some r)
    (secondStable : ∀ q s r, observe s = some r →
      ∀ a t, (a, t) ∈ (second q s).support → observe t = some r)
    (program : ProbOracleComp spec α) (s : State) :
    (ProbOracleComp.runWith first program s).map (fun x => observe x.2) =
      (ProbOracleComp.runWith second program s).map (fun x => observe x.2) := by
  have settled (oracle : (q : Query) → State → PMF (spec q × State))
      (stable : ∀ q s r, observe s = some r →
        ∀ a t, (a, t) ∈ (oracle q s).support → observe t = some r)
      (program : ProbOracleComp spec α) (s : State) (r : Result) (hs : observe s = some r) :
      (ProbOracleComp.runWith oracle program s).map (fun x => observe x.2) = PMF.pure (some r) := by
    simpa only [hs] using map_runWith_of_frozen oracle (fun t => observe t = some r)
      observe (fun q t ht a t' hmem =>
        let hnext := stable q t r ht a t' hmem
        ⟨hnext, hnext.trans ht.symm⟩) program s hs
  induction program using ProbOracleComp.induction generalizing s with
  | pure a => simp only [ProbOracleComp.runWith_pure]
  | sample_bind n next ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    exact congrArg _ (funext fun coin => ih coin s)
  | query_bind q next ih =>
    cases hs : observe s with
    | none =>
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind,
        agree q s hs]
      exact congrArg _ (funext fun (a, t) => ih a t)
    | some r =>
      exact (settled first firstStable _ s r hs).trans (settled second secondStable _ s r hs).symm

/-- Once a monotone `bad` flag is `true`, masking a Boolean `ProbOracleComp` output with `!bad`
yields `PMF.pure false`. -/
theorem map_runWith_eq_pure_false_of_bad {Q : Type} {spec : Q → Type} {T : Type}
    (step : (q : Q) → StateT T PMF (spec q)) (bad : T → Bool)
    (habs : ∀ q t, bad t = true → ∀ a t', (a, t') ∈ (step q t).support → bad t' = true)
    (prog : ProbOracleComp spec Bool) (t : T) (ht : bad t = true) :
    (ProbOracleComp.runWith step prog t).map (fun x => x.1 && !bad x.2) = PMF.pure false := by
  rw [Probability.PMF.map_eq_pure_iff]
  intro ⟨res, t'⟩ hmem
  have ht' := ProbOracleComp.runWith_invariant step (fun s => bad s = true) habs prog t ht
    res t' hmem
  simp [ht']

end Cslib.ProbOracleComp
