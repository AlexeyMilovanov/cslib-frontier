/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.OracleDistinguish
public import CslibFrontier.Crypto.Protocols.MPC.TwoParty
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep

/-!
# Two-party simulation in the lazy non-programmable random-oracle model (NPROM)

Definitions and a leakage-boundary witness for semi-honest two-party protocols in the lazy
non-programmable random-oracle model (NPROM).

In the random-oracle model (ROM), a semi-honest distinguisher retains adaptive query access to the
random oracle after observing the corrupted party's view and all parties' primary outputs. Because
`MPC.MultiOracleWorld` is memoryless and does not thread a lazy random-oracle cache across protocol
rounds, this module models the real execution directly as a distribution
`realDist : In₀ → In₁ → PMF ((View × (Out₀ × Out₁)) × List (Q × G))` paired with a
`TwoPartyFunctionality` returning a documented four-field `TwoPartyOutcome` and an explicit
query-only (non-programmable) simulator (`NPROMSimulator`).

Key conventions and model boundaries:

* **Explicit per-party leakage (`TwoPartyOutcome`, `TwoPartyFunctionality`)**: separates each
  party's primary output `(out₀, out₁)` (visible to the distinguisher) from its explicit leakage
  `(leak₀, leak₁)` (given to the corrupt party's simulator).
* **Non-programmable ROM (`NPROMSimulator`)**: given the corrupted party's input, primary output,
  and explicit leakage, the simulator runs against a fresh lazy uniform random oracle
  `Cslib.memoize (fun _ => PMF.uniformOfFintype G)` starting from `[]` without programming override
  entries, returning a simulated view and the queried cache (`twoPartyIdealNPROM`). Note that
  `Cslib.memoize` models a consistent lazy random oracle only when `[LawfulBEq Q]` holds (the
  definitions keep `[BEq Q]` to match `RandomOracle.lean`).
* **Relation to `MPC.semiHonestAdvantage` / `MPC.ProtocolFamily.SemiHonestWithin` /
  `OPRF.FIPR.PSI`**: the generic `MPC` framework models oracle-free or memoryless-world protocols
  over `MPC.Functionality m` (where inputs are fixed and leakage must be folded into `Out` or
  input-length side conditions, as in `CslibFrontier/Crypto/Protocols/OPRF/FIPR/PSI.lean`). The
  oracle-free special case (`qD = 0`) recovers fixed-input semi-honest simulation with explicit
  leakage; stateful lazy-RO caches are kept separate rather than parameterizing
  `MPC.MultiOracleWorld` because `Protocol` rounds do not thread a shared mutable oracle state
  across parties and distinguisher.
* **Relation to `CslibFrontier.Crypto.Protocols.DHPSI.Security`**: `DHPSI.Security` models
  two-stage adaptive-input oracle-PPT semi-honest PSI (`choose` → protocol/simulator → `guess`)
  against a shared lazy cache with asymptotic `Negligible` bounds. Here, inputs `(x₀, x₁)` are
  fixed independently of the oracle (no pre-input `choose` stage), the ideal oracle starts from
  `[]`, distinguishers are query-bounded (`IsQueryBounded qD`) but otherwise unbounded, the
  simulator is explicit with no efficiency condition, `realDist` is caller-supplied (not tied to an
  oracle execution), and the bound is concrete rather than `Negligible`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.TwoPartyOutcome`,
  `Cslib.Crypto.Protocols.MPC.TwoPartyFunctionality`: explicit-leakage two-party outcome record
  and randomized functionality.
* `Cslib.Crypto.Protocols.MPC.NPROMSimulator`: query-only non-programmable random-oracle simulator.
* `Cslib.Crypto.Protocols.MPC.twoPartyIdealNPROM`: party-indexed (`i : Fin 2`) ideal joint
  view-output-cache distribution for a `TwoPartyFunctionality` under an `NPROMSimulator`.
* `Cslib.Crypto.Protocols.MPC.TwoPartyNPROMAdvBound`: concrete advantage-bound predicate for
  two-party NPROM simulation against `qD`-query-bounded adaptive distinguishers.

## References

* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004]; the
  lazy random-oracle (NPROM) and explicit per-party leakage formulation is this library's.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023].
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Probability
open scoped Cslib NNReal

section Simulators

/-- Outcome of a two-party ideal functionality separating each party's primary output from its
explicit simulator leakage. -/
structure TwoPartyOutcome (Out₀ Out₁ Leak₀ Leak₁ : Type) where
  /-- Party 0 primary output (visible to the distinguisher). -/
  out₀ : Out₀
  /-- Party 1 primary output (visible to the distinguisher). -/
  out₁ : Out₁
  /-- Party 0 explicit simulator leakage. -/
  leak₀ : Leak₀
  /-- Party 1 explicit simulator leakage. -/
  leak₁ : Leak₁

/-- Two-party randomized functionality separating primary outputs `(out₀, out₁)` from explicit
per-party leakage `(leak₀, leak₁)`. -/
abbrev TwoPartyFunctionality (In₀ In₁ Out₀ Out₁ Leak₀ Leak₁ : Type) : Type :=
  In₀ → In₁ → ProbComp (TwoPartyOutcome Out₀ Out₁ Leak₀ Leak₁)

/-- A non-programmable random-oracle simulator (NPROM): given the corrupted party's input, primary
output, and explicit leakage, it makes query-only calls to a fresh lazy uniform random oracle
(lazily extending the cache without programming override entries) and returns a simulated view. -/
structure NPROMSimulator (In Out Leak View Q G : Type) where
  /-- Query-only simulation program producing a simulated view. -/
  sim : In → Out → Leak → ProbOracleComp (fun _ : Q => G) View

end Simulators

section TwoPartyRO

variable {In₀ In₁ Out₀ Out₁ Leak₀ Leak₁ View Q G : Type} [BEq Q] [Fintype G] [Nonempty G]

/-- Ideal joint view-output-cache distribution for corrupt party `i : Fin 2` under an NPROM
simulator `S`: evaluate `F x₀ x₁` to obtain `r : TwoPartyOutcome Out₀ Out₁ Leak₀ Leak₁`, run `S` on
party `i`'s input, primary output, and leakage against a fresh lazy uniform random oracle starting
from `[]`, and return `((simView, (r.out₀, r.out₁)), cache)`. -/
@[expose] noncomputable def twoPartyIdealNPROM
    (F : TwoPartyFunctionality In₀ In₁ Out₀ Out₁ Leak₀ Leak₁) (i : Fin 2)
    (S : NPROMSimulator (TwoPartyFamily In₀ In₁ i) (TwoPartyFamily Out₀ Out₁ i)
      (TwoPartyFamily Leak₀ Leak₁ i) View Q G)
    (x₀ : In₀) (x₁ : In₁) :
    PMF ((View × (Out₀ × Out₁)) × List (Q × G)) :=
  (ProbComp.eval (F x₀ x₁)).bind fun r =>
    (ProbOracleComp.runWith (Cslib.memoize fun _ : Q => PMF.uniformOfFintype G)
        (S.sim (twoPartyTuple x₀ x₁ i) (twoPartyTuple r.out₀ r.out₁ i)
          (twoPartyTuple r.leak₀ r.leak₁ i))
        []).map fun (v, cache) => ((v, (r.out₀, r.out₁)), cache)

/-- Concrete two-party non-programmable random-oracle advantage bound for corrupt party `i : Fin 2`
against `qD`-query-bounded (otherwise unbounded) adaptive distinguishers, comparing
`twoPartyIdealNPROM F i S x₀ x₁` to a caller-supplied `realDist x₀ x₁` (not constrained to come
from an oracle execution) under `Cslib.memoize (fun _ => PMF.uniformOfFintype G)` (which requires
`[LawfulBEq Q]` for consistent random-oracle lookup). Meaningful security comes from the concrete
`bound` (and concrete `realDist`) proved by each protocol theorem; when `bound` depends on `D`, the
statement is a reduction lemma rather than a standalone security claim. -/
@[expose] def TwoPartyNPROMAdvBound
    (realDist : In₀ → In₁ → PMF ((View × (Out₀ × Out₁)) × List (Q × G)))
    (F : TwoPartyFunctionality In₀ In₁ Out₀ Out₁ Leak₀ Leak₁) (i : Fin 2)
    (S : NPROMSimulator (TwoPartyFamily In₀ In₁ i) (TwoPartyFamily Out₀ Out₁ i)
      (TwoPartyFamily Leak₀ Leak₁ i) View Q G)
    (Valid : In₀ → In₁ → Prop)
    (bound : In₀ → In₁ → ℕ →
      (View × (Out₀ × Out₁) → ProbOracleComp (fun _ : Q => G) Bool) → ℝ≥0) : Prop :=
  ∀ x₀ x₁, Valid x₀ x₁ →
    Game.OracleAdvBound (Cslib.memoize fun _ : Q => PMF.uniformOfFintype G)
      (twoPartyIdealNPROM F i S x₀ x₁) (realDist x₀ x₁) (bound x₀ x₁)

end TwoPartyRO

section Witnesses

/-- Boundary witness for explicit leakage: when `realDist` reveals party 1's private input bit `x₁`
in party 0's view while `F_none` gives party 0 empty leakage `PUnit`, no NPROM simulator achieves
advantage `0` against the 0-query distinguisher returning the view bit; supplying `leak₀ := x₁`
in `F_leak` makes `0`-advantage simulation immediate. -/
private example :
    let realDist : PUnit → Bool → PMF ((Bool × (PUnit × PUnit)) × List (Bool × Bool)) :=
      fun _ x₁ => PMF.pure ((x₁, (PUnit.unit, PUnit.unit)), [])
    let F_none : TwoPartyFunctionality PUnit Bool PUnit PUnit PUnit PUnit :=
      fun _ _ => pure ⟨PUnit.unit, PUnit.unit, PUnit.unit, PUnit.unit⟩
    let F_leak : TwoPartyFunctionality PUnit Bool PUnit PUnit Bool PUnit :=
      fun _ x₁ => pure ⟨PUnit.unit, PUnit.unit, x₁, PUnit.unit⟩
    let S_leak : NPROMSimulator PUnit PUnit Bool Bool Bool Bool :=
      { sim := fun _ _ l => pure l }
    (¬ ∃ S : NPROMSimulator PUnit PUnit PUnit Bool Bool Bool,
        TwoPartyNPROMAdvBound realDist F_none 0 S (fun _ _ => True) (fun _ _ _ _ => 0)) ∧
      TwoPartyNPROMAdvBound realDist F_leak 0 S_leak (fun _ _ => True) (fun _ _ _ _ => 0) := by
  intro realDist F_none F_leak S_leak
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hS⟩
    let D : Bool × (PUnit × PUnit) → ProbOracleComp (fun _ : Bool => Bool) Bool :=
      fun (v, _) => pure v
    let g := Game.runOracleDistinguisher (X := Bool × (PUnit × PUnit))
      (Cslib.memoize fun _ : Bool => PMF.uniformOfFintype Bool)
    have hD : ∀ r, (D r).IsQueryBounded 0 := fun _ => OracleComp.IsCostBounded.pure _ _
    have h0 : Game.advantage (g (twoPartyIdealNPROM F_none 0 S PUnit.unit false) D)
        (g (realDist PUnit.unit false) D) = 0 :=
      nonpos_iff_eq_zero.mp (hS PUnit.unit false trivial 0 D hD)
    have h1 : Game.advantage (g (twoPartyIdealNPROM F_none 0 S PUnit.unit true) D)
        (g (realDist PUnit.unit true) D) = 0 :=
      nonpos_iff_eq_zero.mp (hS PUnit.unit true trivial 0 D hD)
    have hid : twoPartyIdealNPROM F_none 0 S PUnit.unit false =
        twoPartyIdealNPROM F_none 0 S PUnit.unit true := rfl
    have htri := Game.advantage_triangle
      (g (realDist PUnit.unit false) D)
      (g (twoPartyIdealNPROM F_none 0 S PUnit.unit false) D)
      (g (realDist PUnit.unit true) D)
    rw [Game.advantage_comm (g (realDist PUnit.unit false) D)
      (g (twoPartyIdealNPROM F_none 0 S PUnit.unit false) D), h0, hid, h1, add_zero] at htri
    have hneq : Game.advantage (g (realDist PUnit.unit false) D)
        (g (realDist PUnit.unit true) D) = 1 := by
      simp [g, Game.runOracleDistinguisher, realDist, D, ProbOracleComp.runWith_pure,
        Game.advantage, Game.succProbability, NNReal.nnDist_eq]
    rw [hneq] at htri
    exact absurd htri (by norm_num)
  · intro x₀ x₁ _ _ D' _
    have heq : twoPartyIdealNPROM F_leak 0 S_leak x₀ x₁ = realDist x₀ x₁ := by
      simp [twoPartyIdealNPROM, F_leak, S_leak, realDist, ProbOracleComp.runWith_pure, pmf_norm]
    have hct : CloseTo (twoPartyIdealNPROM F_leak 0 S_leak x₀ x₁) (realDist x₀ x₁) (0 : ℝ≥0) := by
      rw [heq]; exact CloseTo.refl _
    exact Game.oracleDistAdvantage_le_of_closeTo _ hct D'

end Witnesses

end Cslib.Crypto.Protocols.MPC
