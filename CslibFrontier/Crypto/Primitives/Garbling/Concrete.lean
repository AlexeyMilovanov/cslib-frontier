/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.TwoStageControl
public import CslibFrontier.Crypto.Primitives.Garbling.FreeXOR.Reduction
public import CslibFrontier.Crypto.Primitives.Garbling.OutputSimulatable
import CslibFrontier.Tactic.Negligible

/-!
# Finite-control garbling recovery, query-count certificates, and refutations

This module packages finite-control asymptotic recovery (`prvIndSecure_of_prvSimWithinControl`)
from `CslibFrontier.Crypto.Game.TwoStageControl`, the adapted Free-XOR reduction query-count
certificate (`FreeXOR.isQueryBounded_adapt_prvSimReduction_of_gateCap`, complementing
`CCR.IsTweakUnique.isQueryBounded` in
`CslibFrontier.Crypto.Primitives.Garbling.CircularCorrelationRobust`), and the concrete
authenticity refutation `PointPermute.not_autWithin_flipForger`.
For certified asymptotic garbling security reductions, see `FoundationsAsymptotic`,
`AdaptiveAsymptotic`, `PointPermute.Privacy`, `HalfGates.PrvSim`, and `FreeXOR.PrvSim`.

## Main results

* `Cslib.Crypto.Garbling.prvIndSecure_of_prvSimWithinControl`: asymptotic `Scheme.PrvIndSecure`
  recovery from `TwoStageControlWithin`-indexed `prv.sim` security.
* `Cslib.Crypto.Garbling.FreeXOR.isQueryBounded_adapt_prvSimReduction_of_gateCap`: concrete
  query-count certificate for adapted Free-XOR reductions with `q ≤ gateCap`.
* `Cslib.Crypto.Garbling.PointPermute.not_autWithin_flipForger`: concrete authenticity refutation.

## References

* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
-/

public section

namespace Cslib.Crypto.Garbling

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped NNReal

/-! ## Finite-control asymptotic recovery -/

section FoundationsConcrete

variable {Fn Λ : Type}

/-- Finite-control asymptotic recovery for [BellareHoangRogaway2012] Proposition 2(1): if `G` has
concrete `prv.sim` security over `TwoStageControlWithin` with error negligible on every
polynomial `TwoStageControlBudget` schedule, and `G` and `Φ.phi` are efficient, then `G`
achieves asymptotic `Scheme.PrvIndSecure`. -/
theorem prvIndSecure_of_prvSimWithinControl [DecidableEq Λ]
    {G : Scheme Fn} {Φ : SideInfo Fn Λ} {encFn : Fn ↪ List Bool} {encΛ : Λ ↪ List Bool}
    (hCompat : Φ.Compatible G) (heff : G.IsEfficient encFn)
    (hphi : ComputableInPolyTime Φ.phi encFn encΛ) (S : ℕ → PrvSimulator Λ)
    {ε : ℕ → TwoStageControlBudget → ℝ≥0}
    (hsim : ∀ {τ : Type} (encτ : τ ↪ List Bool),
      Game.IndistinguishableWithin
        (prvSimGame G Φ S false) (prvSimGame G Φ S true)
        (TwoStageControlWithin encUnit (encQuery Fn encFn) (encSilentOption encPrvView)
          encBool encτ)
        ε)
    (hneg : ∀ budget : ℕ → TwoStageControlBudget, TwoStageControlBudget.IsPolynomial budget →
      Negligible fun k => ε k (budget k)) :
    G.PrvIndSecure Φ encFn := by
  intro τ encτ A hA
  have hnegSim : Negligible fun k => prvSimAdvantage G Φ k (S k) (prvIndToSim G Φ (A k)) :=
    twoStage_indistinguishable_of_controlWithin
      (hsim (encIndToSimState Fn τ encFn encτ)) hneg _ (isPPT_prvIndToSim heff hphi hA)
  negligible using fun k =>
    (prvIndAdvantage_eq_two_mul_prvSimAdvantage_prvIndToSim G Φ hCompat k (S k) (A k)).le

end FoundationsConcrete

/-! ## Concrete query-count certificate -/

section Instantiations

/-- Free-XOR adapted CCR reduction makes at most `8 * gateCap` queries when valid chosen circuits
satisfy `q ≤ gateCap`. -/
theorem FreeXOR.isQueryBounded_adapt_prvSimReduction_of_gateCap {σ : Type}
    (hash : List Bool → List Bool → List Bool) (B : ℕ → PrvSimAdversary ValidCircuit σ)
    (k gateCap : ℕ)
    (hgate : ∀ query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
      query.input.length = query.fn.val.n → query.fn.val.q ≤ gateCap) :
    ((CCR.codec k).adapt (FreeXOR.prvSimReduction hash B k [])).IsQueryBounded (8 * gateCap) := by
  refine (CCR.codec k).isCostBounded_adapt (wordCost := fun _ => 1) (fun _ => le_rfl) ?_
  refine ProbOracleComp.isQueryBounded_of_length_transcript_le
    fun State oracle s s' result transcript hmem => ?_
  obtain ⟨q, st, hqmem, hlen⟩ := FreeXOR.exists_of_mem_support_runWith_prvSimReduction hash B k
    oracle hmem
  rw [hlen]
  split_ifs with hguard
  · have hcount : (FreeXOR.phiXor.phi q.fn).free.count false ≤ q.fn.val.q := by
      have hc := List.count_le_length (a := false) (l := (FreeXOR.phiXor.phi q.fn).free)
      simpa [FreeXOR.phiXor] using hc
    have hqle := hgate q st hqmem hguard.1
    omega
  · exact Nat.zero_le _

end Instantiations

/-! ## Concrete witness refutation -/

section Refutations

/-- Built-in concrete non-vacuity for authenticity: `PointPermute.scheme family` breaks concrete
authenticity at every bound `ε k r < 1` whenever `PointPermute.flipForger` is admitted. -/
theorem PointPermute.not_autWithin_flipForger {family : List Bool → List Bool → List Bool}
    {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → AutAdversary ValidCircuit Unit) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {k : ℕ} {r : Resource}
    (hw : Within k r fun _ => PointPermute.flipForger family) (hlt : ε k r < 1) :
    ¬ Game.SuccWithin
        (fun A k => ProbComp.eval (autExperiment (PointPermute.scheme family) k (A k)))
        Within ε := by
  intro haut
  have h1 : autAdvantage (PointPermute.scheme family) k (PointPermute.flipForger family) = 1 :=
    PointPermute.autAdvantage_flipForger family k
  rw [← h1, autAdvantage, Experiment.succProbability] at hlt
  exact not_lt_of_ge (haut k r _ hw) hlt

end Refutations

end Cslib.Crypto.Garbling
