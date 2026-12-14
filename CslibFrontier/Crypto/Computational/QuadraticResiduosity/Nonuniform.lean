/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Nonuniform.Basic
public import CslibFrontier.Crypto.Computational.QuadraticResiduosity
import CslibFrontier.Computability.Probabilistic.PPT.Extension

/-!
# Quadratic residuosity against adversaries with advice

`QuadraticResiduosityHard` is equivalent to `ComputationallyIndistinguishable` between the encoded
real and ideal challenge ensembles `qrRealEnsemble` and `qrIdealEnsemble`
(`quadraticResiduosityHard_iff_encoded`). `NonuniformQuadraticResiduosityHard` asks the same pair
to be `NonuniformlyIndistinguishable`: distinguishers may read a polynomially bounded advice word.
It implies `QuadraticResiduosityHard`
(`NonuniformQuadraticResiduosityHard.toQuadraticResiduosityHard`).

This is a definition, not an assertion that the assumption holds.

## Main definitions

* `Cslib.Crypto.NonuniformQuadraticResiduosityHard`: quadratic residuosity hardness against
  distinguishers with polynomial advice.

## Main results

* `Cslib.Crypto.quadraticResiduosityHard_iff_encoded`: uniform `QuadraticResiduosityHard` is
  equivalent to `ComputationallyIndistinguishable` of the encoded ensembles.
* `Cslib.Crypto.NonuniformQuadraticResiduosityHard.toQuadraticResiduosityHard`: nonuniform
  quadratic residuosity hardness implies `QuadraticResiduosityHard`.
* `Cslib.Crypto.NonuniformQuadraticResiduosityHard.negligible_advised`: typed `(N, y)` interface
  for advised strict-PPT distinguishers.

## References

* [D. Boneh, C. Gentry, M. Hamburg, *Space-Efficient Identity Based Encryption Without
  Pairings*][BonehGentryHamburg2007], Section 2.1, Definition 2.2, pp. 3–4 (author full version).
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

/-- Uniform `QuadraticResiduosityHard` is equivalent to `ComputationallyIndistinguishable` of the
encoded challenge ensembles `qrRealEnsemble` and `qrIdealEnsemble`. -/
theorem quadraticResiduosityHard_iff_encoded (setup : ℕ → PMF ModulusDesc) :
    QuadraticResiduosityHard setup ↔
      ComputationallyIndistinguishable (qrRealEnsemble setup) (qrIdealEnsemble setup) := by
  constructor
  · intro h W hW
    have hD : IsPPTOn encModulusChallengeInput encBool
        (fun input => W input.1 (encProd encNat encNat input.2)) :=
      hW.on.preprocess
        (prepare := fun input : ℕ × ℕ × ℕ => (input.1, encProd encNat encNat input.2))
        (ComputableInPolyTime.of_eq fun _ => rfl)
    simpa only [distinguishingGame_qrRealEnsemble, distinguishingGame_qrIdealEnsemble] using
      h (fun k Ny => W k (encProd encNat encNat Ny)) hD
  · intro h D hD
    obtain ⟨W, hW, hWD⟩ := hD.exists_bool_factor (words := encProd encUnary encBits)
      (toWords := fun input : ℕ × ℕ × ℕ => (input.1, encProd encNat encNat input.2)) fun _ => rfl
    let W' : Distinguisher := fun k word => W (k, word)
    have hDeq : D = fun k Ny => W' k (encProd encNat encNat Ny) :=
      funext₂ fun k Ny => hWD (k, Ny)
    rw [hDeq]
    simpa only [distinguishingGame_qrRealEnsemble, distinguishingGame_qrIdealEnsemble] using
      h W' hW

/-- **Nonuniform quadratic residuosity hardness**, novel to this library: the encoded challenge
ensembles `qrRealEnsemble setup` and `qrIdealEnsemble setup` are `NonuniformlyIndistinguishable`
against uniform strict-PPT distinguishers that also read a polynomially bounded advice word.
[BonehGentryHamburg2007], Section 2.1, Definition 2.2, pp. 3–4 (author full version), is the
closest source: this is `QuadraticResiduosityHard` (through `quadraticResiduosityHard_iff_encoded`,
with all of its deviations from the source) strengthened to polynomial-advice distinguishers.
Admitting these distinguishers strengthens `QuadraticResiduosityHard`, which it implies
(`NonuniformQuadraticResiduosityHard.toQuadraticResiduosityHard`); the converse is not claimed.
Plausible: standard nonuniform quadratic residuosity hardness (no known polynomial-size circuit
beats uniform algorithms for factoring or quadratic residuosity on growing RSA moduli), and like
`QuadraticResiduosityHard` it fails for any fixed modulus. -/
def NonuniformQuadraticResiduosityHard (setup : ℕ → PMF ModulusDesc) : Prop :=
  NonuniformlyIndistinguishable (qrRealEnsemble setup) (qrIdealEnsemble setup)

/-- Nonuniform quadratic residuosity hardness implies `QuadraticResiduosityHard`: a uniform
distinguisher ignores empty advice. -/
theorem NonuniformQuadraticResiduosityHard.toQuadraticResiduosityHard
    {setup : ℕ → PMF ModulusDesc} (h : NonuniformQuadraticResiduosityHard setup) :
    QuadraticResiduosityHard setup :=
  (quadraticResiduosityHard_iff_encoded setup).mpr h.computationallyIndistinguishable

/-- Typed `(N, y)` interface for `NonuniformQuadraticResiduosityHard`: every advised uniform
strict-PPT distinguisher on `((1ⁿ, advice), (N, y))` has negligible advantage between `qrRealGame`
and `qrIdealGame`. -/
theorem NonuniformQuadraticResiduosityHard.negligible_advised
    {setup : ℕ → PMF ModulusDesc} (h : NonuniformQuadraticResiduosityHard setup)
    {advice : ℕ → List Bool} (hadvice : PolynomiallyBounded (fun n => (advice n).length))
    {D : (ℕ × List Bool) × (ℕ × ℕ) → ProbComp Bool}
    (hD : IsPPTOn (encProd (encProd encUnary encBits) (encProd encNat encNat)) encBool D) :
    Negligible (fun n => Game.advantage
      (qrRealGame setup (fun k Ny => D ((k, advice k), Ny)) n)
      (qrIdealGame setup (fun k Ny => D ((k, advice k), Ny)) n)) := by
  obtain ⟨W, hW, hWD⟩ := hD.exists_bool_factor (words := encAdvisedInput)
    (toWords := fun ⟨na, Ny⟩ => (na, encProd encNat encNat Ny)) fun _ => rfl
  refine (h advice hadvice W hW).congr fun n => ?_
  have h1 : distinguishingGame (qrRealEnsemble setup n) (fun w => W ((n, advice n), w)) =
      qrRealGame setup (fun k Ny => D ((k, advice k), Ny)) n := by
    simpa only [hWD] using
      distinguishingGame_qrRealEnsemble setup (fun k w => W ((k, advice k), w)) n
  have h2 : distinguishingGame (qrIdealEnsemble setup n) (fun w => W ((n, advice n), w)) =
      qrIdealGame setup (fun k Ny => D ((k, advice k), Ny)) n := by
    simpa only [hWD] using
      distinguishingGame_qrIdealEnsemble setup (fun k w => W ((k, advice k), w)) n
  dsimp only
  rw [h1, h2]

end Cslib.Crypto
