/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.QuadraticResiduosity
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.Factoring.Concrete
import CslibFrontier.Crypto.Negligible.Basic

/-!
# Finite-Control Concrete Bounds and Factoring Break for Quadratic Residuosity

Shared finite-control concrete predicate `WithinQRControl`, asymptotic recovery
`quadraticResiduosityHard_of_controlWithin`, and factoring-oracle refutation
`not_quadraticResiduosityHard_of_factoringOracle` over `Cslib.Crypto.qrRealGame` and
`Cslib.Crypto.qrIdealGame`.

## Main definitions

* `Cslib.Crypto.WithinQRControl`: finite-control `ControlTime.ControlProfile` admissibility
  predicate for quadratic-residuosity distinguishers on `encQRInput`.

## Main results

* `Cslib.Crypto.quadraticResiduosityHard_of_controlWithin`: asymptotic recovery of uniform
  strict-PPT `QuadraticResiduosityHard` from finite-control `WithinQRControl` bounds that are
  negligible for every polynomially bounded step profile.
* `Cslib.Crypto.not_quadraticResiduosityHard_of_factoringOracle`: any polynomial-time factoring
  oracle yielding nontrivial factorizations across `(setup n).support` refutes
  `QuadraticResiduosityHard setup` (via `QuadraticResiduosityHard.modulusFactoringHard` and
  `succProbability_modulusFactoringGame_pure_eq_one`, without requiring Blum primes or prime
  bit-length bounds).
-/

public section

namespace Cslib.Crypto

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-- A quadratic-residuosity distinguisher runs within the finite-control profile `B`
(`B.tapes`, `B.states`, `B.profile`) on encoded inputs `encQRInput (n, N, y)`. -/
abbrev WithinQRControl (n : ℕ) (B : ControlProfile)
    (distinguisher : ℕ → ℕ × ℕ → ProbComp Bool) : Prop :=
  WithinControlProfile encQRInput encBool n B fun x => distinguisher x.1 x.2

/-- Recover uniform strict-PPT `QuadraticResiduosityHard` from finite-control concrete
`WithinQRControl` bounds that are negligible for every polynomially bounded step profile
(`#11120`). -/
theorem quadraticResiduosityHard_of_controlWithin {setup : ℕ → PMF ModulusDesc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hQR : Game.IndistinguishableWithin (qrRealGame setup) (qrIdealGame setup)
      WithinQRControl ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    QuadraticResiduosityHard setup := by
  intro D hD
  obtain ⟨b, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hD
  exact negligible_of_le (hneg b hb) fun n => hQR n b D (hw n)

/-- Any polynomial-time factoring oracle returning nontrivial factors of `d.p * d.q` across
`(setup n).support` refutes `QuadraticResiduosityHard setup`. -/
theorem not_quadraticResiduosityHard_of_factoringOracle {setup : ℕ → PMF ModulusDesc}
    {factorN : ℕ → ℕ × ℕ}
    (hfacPoly : ComputableInPolyTime factorN encNat (encProd encNat encNat))
    (hfac : ∀ n, ∀ d ∈ (setup n).support,
      1 < (factorN (d.p * d.q)).1 ∧ 1 < (factorN (d.p * d.q)).2 ∧
        (factorN (d.p * d.q)).1 * (factorN (d.p * d.q)).2 = d.p * d.q) :
    ¬ QuadraticResiduosityHard setup := by
  intro hQR
  refine not_negligible_const (c := 1) one_ne_zero ?_
  have hF : IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      (fun input => (pure (factorN input.2) : ProbComp (ℕ × ℕ))) :=
    (hfacPoly.comp (.snd _ _)).isPPTOn
  refine (hQR.modulusFactoringHard (fun _ N => pure (factorN N)) hF).congr fun n => ?_
  refine succProbability_modulusFactoringGame_pure_eq_one _ (fun _ N => factorN N) n ?_
  intro N hN
  rw [PMF.mem_support_map_iff] at hN
  obtain ⟨d, hd, rfl⟩ := hN
  exact hfac n d hd

end Cslib.Crypto
