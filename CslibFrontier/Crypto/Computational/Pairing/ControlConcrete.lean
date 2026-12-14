/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Finite-control concrete Decision BDH predicates and asymptotic recovery

Provides `WithinDBDHControl` for `PairingGroupFamily.DBDHDistinguisher` over fixed finite
work-tape, control-state, and encoded-input-length step schedules (`ControlProfile`, `#4088`,
`#5285`), together with asymptotic recovery (`dbdh_of_controlWithin`) of
`PairingGroupFamily.DecisionBDH` ([BonehShoup2023], Section 15.6.3.2, Attack Game 15.8 and
Definition 15.12, pp. 649–650).

## Main definitions

* `Cslib.Crypto.PairingGroupFamily.WithinDBDHControl`: finite-control concrete predicate on
  Decision BDH distinguishers over `P.encDBDHInput`.

## Main results

* `Cslib.Crypto.PairingGroupFamily.dbdh_of_controlWithin`: asymptotic recovery of
  `PairingGroupFamily.DecisionBDH` when the concrete error surface is negligible on every
  polynomially bounded step profile.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.6.3.2 (Attack Game 15.8 and Definition 15.12,
  pp. 649–650).
-/

public section

namespace Cslib.Crypto.PairingGroupFamily

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-- Finite-control concrete predicate on Decision BDH distinguishers over `P.encDBDHInput`. -/
abbrev WithinDBDHControl (P : PairingGroupFamily) (n : ℕ) (B : ControlProfile)
    (distinguisher : P.DBDHDistinguisher) : Prop :=
  WithinControlProfile P.encDBDHInput encBool n B fun x =>
    distinguisher x.secParam x.groupParameters x.leftZero x.leftOne x.rightZero x.thirdOne
      x.candidateTarget

/-- Recover asymptotic `PairingGroupFamily.DecisionBDH` from finite-control `WithinDBDHControl`
bounds that are negligible for every polynomially bounded step profile (`#4088`, `#5285`). -/
theorem dbdh_of_controlWithin {P : PairingGroupFamily} {setup : ℕ → PMF P.G₀.Desc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hDBDH : Game.IndistinguishableWithin (P.dbdhRealGame setup) (P.dbdhRandomGame setup)
      (WithinDBDHControl P) ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    P.DecisionBDH setup := by
  intro D hD
  obtain ⟨b, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hD
  exact negligible_of_le (hneg b hb) fun n => hDBDH n b D (hw n)

end Cslib.Crypto.PairingGroupFamily
