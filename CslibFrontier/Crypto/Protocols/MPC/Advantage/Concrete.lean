/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Basic
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Protocols.MPC.WorldPerturbation

/-!
# Concrete `Game.IndistinguishableWithin` wrappers for `m`-party MPC protocols

This module connects `PerfectSemiHonestPrivate` and `PerfectSemiHonestPrivateProper` from
`CslibFrontier/Crypto/Protocols/MPC/Basic.lean` to concrete `Game.IndistinguishableWithin`
security statements over `jointIdealGame` and `jointRealGame`, keeping `Game.Concrete` out of
`CslibFrontier/Crypto/Protocols/MPC/Advantage.lean` and
`CslibFrontier/Crypto/Protocols/MPC/WorldPerturbation.lean`.

## Scope

* **Ideal-world concrete lifts (`#5293`):** `jointIdealGame`, `jointRealGame`, and the theorems
  below lift `PerfectSemiHonestPrivate`, `PerfectSemiHonestPrivateProper`, pointwise ideal-vs-real
  equalities, and per-party coin-sampler `CloseTo` perturbations for unrestricted `noncomputable`
  `ProbComp` coalition simulators `S` without polynomial-time efficiency certificates (`#5293`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.JointDistinguisher`,
  `Cslib.Crypto.Protocols.MPC.jointIdealGame`,
  `Cslib.Crypto.Protocols.MPC.jointRealGame`: concrete `Game` wrappers for `m`-party ideal and
  real joint view-and-output executions.

## Main results

* `Cslib.Crypto.Protocols.MPC.indistinguishableWithin_of_idealJoint_eq`,
  `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivate_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivateProper_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.indistinguishableWithin_of_forall_idealJoint_eq`,
  `Cslib.Crypto.Protocols.MPC.jointReal_eq_of_ideal_eq`,
  `Cslib.Crypto.Protocols.MPC.inputIndistinguishableWithin_of_perfectSemiHonestPrivate`,
  `Cslib.Crypto.Protocols.MPC.inputIndistinguishableWithin_of_perfectSemiHonestPrivateProper`:
  concrete `0`-error `Game.IndistinguishableWithin` lifts for joint simulation and real-vs-real
  input privacy.
* `Cslib.Crypto.Protocols.MPC.perturbedCoins_indistinguishableWithin`: additive `∑ i, ε i`
  `Game.IndistinguishableWithin` stability under per-party `CloseTo` coin-sampler perturbations.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Probability
open scoped ENNReal NNReal

variable {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec} {In Coins Out : Fin m → Type}

/-- Joint view-and-output distinguisher for an `m`-party protocol and static coalition `I`. -/
abbrev JointDistinguisher {m : ℕ} {spec : MultiOracleSpec} (sc : Schedule m spec)
    (In Coins Out : Fin m → Type) (I : Finset (Fin m)) :=
  (((i : I) → PartyView In Coins sc i) × ((i : Fin m) → Out i)) → ProbComp Bool

/-- Concrete ideal joint view-and-output experiment for an `m`-party functionality `f` and
simulator `S` (unrestricted `noncomputable` `ProbComp`, `#5293`). -/
@[expose] noncomputable def jointIdealGame {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (f : Functionality m In Out) (I : Finset (Fin m))
    (S : CoalitionSimulator sc In Coins Out I) (x : (i : Fin m) → In i)
    (D : JointDistinguisher sc In Coins Out I) (_n : ℕ) : Game :=
  ProbComp.eval (idealJoint f I S x >>= D)

/-- Concrete real joint view-and-output experiment for an `m`-party protocol `proto` in oracle
world `W`. -/
@[expose] noncomputable def jointRealGame {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (I : Finset (Fin m)) (x : (i : Fin m) → In i)
    (D : JointDistinguisher sc In Coins Out I) (_n : ℕ) : Game :=
  (proto.realJoint W I x).bind fun r => ProbComp.eval (D r)

/-- Single-instance `0`-error `Game.IndistinguishableWithin` lift when `idealJoint` and
`realJoint` distributions agree (`#5293`). -/
theorem indistinguishableWithin_of_idealJoint_eq
    {proto : Protocol m spec sc In Coins Out} {W : MultiOracleWorld spec}
    {f : Functionality m In Out} {I : Finset (Fin m)}
    {S : CoalitionSimulator sc In Coins Out I} {x : (i : Fin m) → In i}
    (heq : ProbComp.eval (idealJoint f I S x) = proto.realJoint W I x)
    {Resource : Type*}
    (Within : ℕ → Resource → JointDistinguisher sc In Coins Out I → Prop) :
    Game.IndistinguishableWithin (jointIdealGame f I S x) (jointRealGame proto W I x)
      Within (fun _ _ => 0) :=
  fun _ _ D _ => by
    dsimp only [jointIdealGame, jointRealGame]
    rw [ProbComp.eval_bind, heq]
    exact (Game.advantage_self _).le

/-- Any `PerfectSemiHonestPrivate` protocol satisfies `Game.IndistinguishableWithin` with concrete
error `0` against arbitrary `Within` (`#5293`). -/
theorem perfectSemiHonestPrivate_indistinguishableWithin
    {proto : Protocol m spec sc In Coins Out} {W : MultiOracleWorld spec}
    {f : Functionality m In Out} {S : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I}
    (hpriv : PerfectSemiHonestPrivate proto W f S)
    {Resource : Type*} (I : Finset (Fin m))
    (Within : ℕ → Resource → JointDistinguisher sc In Coins Out I → Prop)
    (x : (i : Fin m) → In i) :
    Game.IndistinguishableWithin (jointIdealGame f I (S I) x) (jointRealGame proto W I x)
      Within (fun _ _ => 0) :=
  indistinguishableWithin_of_idealJoint_eq (hpriv I x) Within

/-- Any `PerfectSemiHonestPrivateProper` protocol satisfies `Game.IndistinguishableWithin` with
concrete error `0` against every proper coalition `I ≠ Finset.univ` (`#5293`). -/
theorem perfectSemiHonestPrivateProper_indistinguishableWithin
    {proto : Protocol m spec sc In Coins Out} {W : MultiOracleWorld spec}
    {f : Functionality m In Out} {S : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I}
    (hpriv : PerfectSemiHonestPrivateProper proto W f S)
    {Resource : Type*} (I : Finset (Fin m)) (hI : I ≠ Finset.univ)
    (Within : ℕ → Resource → JointDistinguisher sc In Coins Out I → Prop)
    (x : (i : Fin m) → In i) :
    Game.IndistinguishableWithin (jointIdealGame f I (S I) x) (jointRealGame proto W I x)
      Within (fun _ _ => 0) :=
  indistinguishableWithin_of_idealJoint_eq (hpriv I hI x) Within

/-- Pointwise `0`-error real-vs-real `Game.IndistinguishableWithin` input privacy from equal
simulated ideal executions, equal coalition inputs `I.restrict x₀ = I.restrict x₁`, and equal
functionality output distributions `ProbComp.eval (f x₀) = ProbComp.eval (f x₁)` (`#5293`). -/
theorem jointReal_eq_of_ideal_eq
    {proto : Protocol m spec sc In Coins Out} {W : MultiOracleWorld spec}
    {f : Functionality m In Out} {I : Finset (Fin m)}
    {Resource : Type*} {Within : ℕ → Resource → JointDistinguisher sc In Coins Out I → Prop}
    {S : CoalitionSimulator sc In Coins Out I} {x₀ x₁ : (i : Fin m) → In i}
    (h₀ : ProbComp.eval (idealJoint f I S x₀) = proto.realJoint W I x₀)
    (h₁ : ProbComp.eval (idealJoint f I S x₁) = proto.realJoint W I x₁)
    (hx : I.restrict x₀ = I.restrict x₁)
    (hf : ProbComp.eval (f x₀) = ProbComp.eval (f x₁)) :
    Game.IndistinguishableWithin (jointRealGame proto W I x₀) (jointRealGame proto W I x₁)
      Within (fun _ _ => 0) :=
  fun _ _ D _ => by
    dsimp only [jointRealGame]
    have hreal : proto.realJoint W I x₀ = proto.realJoint W I x₁ := by
      rw [← h₀, ← h₁, eval_idealJoint, eval_idealJoint, hx, hf]
    rw [hreal]
    exact (Game.advantage_self _).le

/-- Real executions of a `PerfectSemiHonestPrivate` protocol on `x₀` and `x₁` are
`0`-indistinguishable whenever `I.restrict x₀ = I.restrict x₁` and
`ProbComp.eval (f x₀) = ProbComp.eval (f x₁)` (`#5293`). -/
theorem inputIndistinguishableWithin_of_perfectSemiHonestPrivate
    {proto : Protocol m spec sc In Coins Out} {W : MultiOracleWorld spec}
    {f : Functionality m In Out} {S : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I}
    (hpriv : PerfectSemiHonestPrivate proto W f S)
    {Resource : Type*} (I : Finset (Fin m))
    (Within : ℕ → Resource → JointDistinguisher sc In Coins Out I → Prop)
    {x₀ x₁ : (i : Fin m) → In i} (hx : I.restrict x₀ = I.restrict x₁)
    (hf : ProbComp.eval (f x₀) = ProbComp.eval (f x₁)) :
    Game.IndistinguishableWithin (jointRealGame proto W I x₀) (jointRealGame proto W I x₁)
      Within (fun _ _ => 0) :=
  jointReal_eq_of_ideal_eq (hpriv I x₀) (hpriv I x₁) hx hf

/-- Real executions of a `PerfectSemiHonestPrivateProper` protocol on `x₀` and `x₁` are
`0`-indistinguishable against every proper coalition `I ≠ Finset.univ` whenever
`I.restrict x₀ = I.restrict x₁` and `ProbComp.eval (f x₀) = ProbComp.eval (f x₁)` (`#5293`). -/
theorem inputIndistinguishableWithin_of_perfectSemiHonestPrivateProper
    {proto : Protocol m spec sc In Coins Out} {W : MultiOracleWorld spec}
    {f : Functionality m In Out} {S : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I}
    (hpriv : PerfectSemiHonestPrivateProper proto W f S)
    {Resource : Type*} (I : Finset (Fin m)) (hI : I ≠ Finset.univ)
    (Within : ℕ → Resource → JointDistinguisher sc In Coins Out I → Prop)
    {x₀ x₁ : (i : Fin m) → In i} (hx : I.restrict x₀ = I.restrict x₁)
    (hf : ProbComp.eval (f x₀) = ProbComp.eval (f x₁)) :
    Game.IndistinguishableWithin (jointRealGame proto W I x₀) (jointRealGame proto W I x₁)
      Within (fun _ _ => 0) :=
  jointReal_eq_of_ideal_eq (hpriv I hI x₀) (hpriv I hI x₁) hx hf

/-- Pointwise `0`-error `Game.IndistinguishableWithin` lift for a parameter-indexed family of
protocols whose `idealJoint` and `realJoint` distributions agree at every security parameter
`n` (`#5293`). -/
theorem indistinguishableWithin_of_forall_idealJoint_eq
    {m : ℕ → ℕ} {spec : ℕ → MultiOracleSpec} {sc : ∀ n, Schedule (m n) (spec n)}
    {In Coins Out : ∀ n, Fin (m n) → Type}
    {proto : ∀ n, Protocol (m n) (spec n) (sc n) (In n) (Coins n) (Out n)}
    {W : ∀ n, MultiOracleWorld (spec n)} {f : ∀ n, Functionality (m n) (In n) (Out n)}
    {I : ∀ n, Finset (Fin (m n))}
    {S : ∀ n, CoalitionSimulator (sc n) (In n) (Coins n) (Out n) (I n)}
    {x : ∀ n, (i : Fin (m n)) → In n i}
    (heq : ∀ n, ProbComp.eval (idealJoint (f n) (I n) (S n) (x n)) =
      (proto n).realJoint (W n) (I n) (x n))
    {Resource : Type*}
    (Within : ℕ → Resource →
      (∀ n, JointDistinguisher (sc n) (In n) (Coins n) (Out n) (I n)) → Prop) :
    Game.IndistinguishableWithin
      (fun D n => jointIdealGame (f n) (I n) (S n) (x n) (D n) n)
      (fun D n => jointRealGame (proto n) (W n) (I n) (x n) (D n) n)
      Within (fun _ _ => 0) :=
  fun n _ D _ => by
    dsimp only [jointIdealGame, jointRealGame]
    rw [ProbComp.eval_bind, heq n]
    exact (Game.advantage_self _).le

/-- Imperfect-randomness transfer for any `m`-party protocol: if each party `i`'s private-coin
sampler `sampleCoins' i` is within `CloseTo` distance `ε i` of `proto.sampleCoins i`, then
ideal-vs-real simulation advantage degrades by at most `∑ i, ε i` (`#5293`). -/
theorem perturbedCoins_indistinguishableWithin
    {proto : Protocol m spec sc In Coins Out} {W : MultiOracleWorld spec}
    {f : Functionality m In Out} {I : Finset (Fin m)}
    {S : CoalitionSimulator sc In Coins Out I} {x : (i : Fin m) → In i}
    (heq : ProbComp.eval (idealJoint f I S x) = proto.realJoint W I x)
    (sampleCoins' : (i : Fin m) → ProbComp (Coins i)) (ε : Fin m → ℝ≥0)
    (hclose : ∀ i, CloseTo (ProbComp.eval (sampleCoins' i))
      (ProbComp.eval (proto.sampleCoins i)) (ε i : ℝ≥0∞))
    {Resource : Type*}
    (Within : ℕ → Resource → JointDistinguisher sc In Coins Out I → Prop) :
    Game.IndistinguishableWithin (jointIdealGame f I S x)
      (jointRealGame { proto with sampleCoins := sampleCoins' } W I x)
      Within (fun _ _ => ∑ i : Fin m, ε i) :=
  fun _ _ D _ => by
    have hle := semiHonestAdvantage_le_add_of_sampleCoinsCloseTo
      proto sampleCoins' W f I S x D hclose
    rw [(semiHonestAdvantage_eq_zero_iff proto W f I S x).mpr heq, zero_add] at hle
    exact hle

end Cslib.Crypto.Protocols.MPC
