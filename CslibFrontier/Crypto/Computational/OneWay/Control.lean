/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Finite-control one-wayness (`WithinInversionControl`)

Specializes `ControlTime.WithinControlProfile` to `Cslib.Crypto.Inverter` over
`encProd encUnary encBits` (`WithinInversionControl`), and provides asymptotic recovery of
`OneWayOn` and `OneWay` from negligible finite-control inversion bounds (`#5285`, `#11120`).

## Main definitions

* `Cslib.Crypto.WithinInversionControl`: finite-control `ControlProfile` admissibility predicate
  for `Cslib.Crypto.Inverter`.

## Main results

* `Cslib.Crypto.oneWayOn_of_controlWithin`: asymptotic `OneWayOn` recovery from finite-control
  `WithinInversionControl` bounds.
* `Cslib.Crypto.oneWay_of_controlWithin`: asymptotic `OneWay` recovery from finite-control
  `WithinInversionControl` bounds.
-/

public section

namespace Cslib.Crypto

open ProbComp Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-- An `Inverter` runs within finite-control profile `B` (`B.tapes`, `B.states`, `B.profile`) on
`encProd encUnary encBits (n, digest)`. -/
abbrev WithinInversionControl (n : ℕ) (B : ControlProfile) (adversary : Inverter) : Prop :=
  WithinControlProfile (encProd encUnary encBits) encBits n B fun p => adversary p.1 p.2

/-- Recover asymptotic `OneWayOn` from finite-control `WithinInversionControl` bounds whose error
surface is negligible for every polynomially bounded step profile (`#11120`). -/
theorem oneWayOn_of_controlWithin {f : List Bool → List Bool}
    {valid : ℕ → List Bool → Bool} {ε : ℕ → ControlProfile → ℝ≥0}
    (hf : ComputableInPolyTime f encBits encBits)
    (hOWF : Game.SuccWithin (fun A n => ProbComp.eval (inversionGameOn f valid A n))
      WithinInversionControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    OneWayOn f valid := by
  refine OneWayOn.of_negligible hf fun adversary hA => ?_
  obtain ⟨B, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
  exact negligible_of_le (hneg B hb) fun n => hOWF n B adversary (hw n)

/-- Recover asymptotic `OneWay` from finite-control `WithinInversionControl` bounds whose error
surface is negligible for every polynomially bounded step profile (`#11120`). -/
theorem oneWay_of_controlWithin {f : List Bool → List Bool} {ε : ℕ → ControlProfile → ℝ≥0}
    (hf : ComputableInPolyTime f encBits encBits)
    (hinv : Game.SuccWithin (fun adversary n => ProbComp.eval (inversionGame f adversary n))
      WithinInversionControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    OneWay f :=
  oneWayOn_true_iff.mp (oneWayOn_of_controlWithin hf (valid := fun _ _ => true) hinv hneg)

end Cslib.Crypto
