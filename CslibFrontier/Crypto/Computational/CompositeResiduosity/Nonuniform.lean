/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.CompositeResiduosity
public import CslibFrontier.Crypto.Computational.Nonuniform.Basic
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Decisional composite residuosity against adversaries with advice

`DCR` is equivalent to `ComputationallyIndistinguishable` between the encoded real and random
challenge ensembles `dcrRealEnsemble` and `dcrRandomEnsemble` (`dcr_iff_encoded`). `NonuniformDCR`
asks the same pair to be `NonuniformlyIndistinguishable`: distinguishers may read a polynomially
bounded advice word. It implies `DCR` (`NonuniformDCR.toDCR`).

This is a definition, not an assertion that the assumption holds.

## Main definitions

* `Cslib.Crypto.dcrRealEnsemble`, `Cslib.Crypto.dcrRandomEnsemble`: encoded `(N, y)` challenge
  ensembles for uniform `N`-th residues and uniform units modulo `N ^ 2`.
* `Cslib.Crypto.NonuniformDCR`: decisional composite residuosity hardness against distinguishers
  with polynomial advice.

## Main results

* `Cslib.Crypto.dcr_iff_encoded`: uniform `DCR` is equivalent to `ComputationallyIndistinguishable`
  of the encoded ensembles.
* `Cslib.Crypto.NonuniformDCR.toDCR`: nonuniform DCR implies `DCR`.
* `Cslib.Crypto.NonuniformDCR.negligible_advised`: typed `(N, y)` interface for advised strict-PPT
  distinguishers.

## References

* [P. Paillier, *Public-Key Cryptosystems Based on Composite Degree Residuosity
  Classes*][Paillier1999], Section 2, Definition 1 and Conjecture 1, p. 3 (author postprint).
* [I. B. Damgård, M. J. Jurik, *A Generalisation, a Simplification and some Applications of
  Paillier's Probabilistic Public-Key System*][DamgardJurik2001], Section 3, Conjecture 1,
  p. 6 (PDF p. 8, BRICS RS-00-45).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 11.8, Exercise 11.13(b), p. 462.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM BalancedModulus

/-- Encoded real DCR ensemble: sample `d ← setup n` and a uniform unit `s ∈ (ZMod (N ^ 2))ˣ`, and
emit `encProd encNat encNat (d.modulus, (s ^ d.modulus : ZMod (N ^ 2)).val)`. -/
noncomputable def dcrRealEnsemble (setup : ℕ → PMF Desc) (n : ℕ) : PMF (List Bool) :=
  (setup n).bind fun d =>
    (PMF.uniformOfFintype (ZMod (d.modulus ^ 2))ˣ).map fun s =>
      encProd encNat encNat
        (d.modulus, ((s ^ d.modulus : (ZMod (d.modulus ^ 2))ˣ) : ZMod (d.modulus ^ 2)).val)

/-- Encoded random DCR ensemble: sample `d ← setup n` and a uniform unit `y ∈ (ZMod (N ^ 2))ˣ`,
and emit `encProd encNat encNat (d.modulus, (y : ZMod (N ^ 2)).val)`. -/
noncomputable def dcrRandomEnsemble (setup : ℕ → PMF Desc) (n : ℕ) : PMF (List Bool) :=
  (setup n).bind fun d =>
    (PMF.uniformOfFintype (ZMod (d.modulus ^ 2))ˣ).map fun y : (ZMod (d.modulus ^ 2))ˣ =>
      encProd encNat encNat (d.modulus, (y : ZMod (d.modulus ^ 2)).val)

private theorem distinguishingGame_dcrRealEnsemble (setup : ℕ → PMF Desc)
    (W : ℕ → List Bool → ProbComp Bool) (n : ℕ) :
    distinguishingGame (dcrRealEnsemble setup n) (W n) =
      dcrRealGame setup (fun k Ny => W k (encProd encNat encNat Ny)) n := by
  simp only [distinguishingGame_eq_bind, dcrRealEnsemble, dcrRealGame, Game.withSetup,
    dcrRealExperiment, ProbComp.eval_uniform, pmf_norm]

private theorem distinguishingGame_dcrRandomEnsemble (setup : ℕ → PMF Desc)
    (W : ℕ → List Bool → ProbComp Bool) (n : ℕ) :
    distinguishingGame (dcrRandomEnsemble setup n) (W n) =
      dcrRandomGame setup (fun k Ny => W k (encProd encNat encNat Ny)) n := by
  simp only [distinguishingGame_eq_bind, dcrRandomEnsemble, dcrRandomGame, Game.withSetup,
    dcrRandomExperiment, ProbComp.eval_uniform, pmf_norm]

/-- Uniform `DCR` is equivalent to `ComputationallyIndistinguishable` of the encoded challenge
ensembles `dcrRealEnsemble` and `dcrRandomEnsemble`. -/
theorem dcr_iff_encoded (setup : ℕ → PMF Desc) :
    DCR setup ↔
      ComputationallyIndistinguishable (dcrRealEnsemble setup) (dcrRandomEnsemble setup) := by
  constructor
  · intro h W hW
    have hD : IsPPTOn encModulusChallengeInput encBool
        (fun input => W input.1 (encProd encNat encNat input.2)) :=
      hW.on.preprocess
        (prepare := fun input : ℕ × ℕ × ℕ => (input.1, encProd encNat encNat input.2))
        (ComputableInPolyTime.of_eq fun _ => rfl)
    simpa only [distinguishingGame_dcrRealEnsemble, distinguishingGame_dcrRandomEnsemble] using
      h (fun k Ny => W k (encProd encNat encNat Ny)) hD
  · intro h D hD
    obtain ⟨W, hW, hWD⟩ := hD.exists_bool_factor (words := encProd encUnary encBits)
      (toWords := fun input : ℕ × ℕ × ℕ => (input.1, encProd encNat encNat input.2)) fun _ => rfl
    let W' : Distinguisher := fun k word => W (k, word)
    have hDeq : D = fun k Ny => W' k (encProd encNat encNat Ny) :=
      funext₂ fun k Ny => hWD (k, Ny)
    rw [hDeq]
    simpa only [distinguishingGame_dcrRealEnsemble, distinguishingGame_dcrRandomEnsemble] using
      h W' hW

/-- **Nonuniform decisional composite residuosity hardness**, novel to this library: the encoded
challenge ensembles `dcrRealEnsemble setup` and `dcrRandomEnsemble setup` are
`NonuniformlyIndistinguishable` against uniform strict-PPT distinguishers that also read a
polynomially bounded advice word. [Paillier1999], Section 2, Definition 1 and Conjecture 1, p. 3
(author postprint), [DamgardJurik2001], Section 3, Conjecture 1, p. 6 (PDF p. 8, BRICS RS-00-45),
and [BonehShoup2023], Section 11.8, Exercise 11.13(b), p. 462, are the closest sources: this is
`DCR` (through `dcr_iff_encoded`, with all of its deviations from the sources) strengthened to
polynomial-advice distinguishers. Admitting these distinguishers strengthens `DCR`, which it
implies (`NonuniformDCR.toDCR`); the converse is not claimed. Plausible: standard nonuniform DCR
hardness on growing balanced RSA moduli, and like `DCR` it fails for any fixed modulus. -/
def NonuniformDCR (setup : ℕ → PMF Desc) : Prop :=
  NonuniformlyIndistinguishable (dcrRealEnsemble setup) (dcrRandomEnsemble setup)

/-- Nonuniform DCR implies `DCR`: a uniform distinguisher ignores empty advice. -/
theorem NonuniformDCR.toDCR {setup : ℕ → PMF Desc} (h : NonuniformDCR setup) :
    DCR setup :=
  (dcr_iff_encoded setup).mpr h.computationallyIndistinguishable

/-- Typed `(N, y)` interface for `NonuniformDCR`: every advised uniform strict-PPT distinguisher
on `((1ⁿ, advice), (N, y))` has negligible advantage between `dcrRealGame` and `dcrRandomGame`. -/
theorem NonuniformDCR.negligible_advised
    {setup : ℕ → PMF Desc} (h : NonuniformDCR setup)
    {advice : ℕ → List Bool} (hadvice : PolynomiallyBounded (fun n => (advice n).length))
    {D : (ℕ × List Bool) × (ℕ × ℕ) → ProbComp Bool}
    (hD : IsPPTOn (encProd (encProd encUnary encBits) (encProd encNat encNat)) encBool D) :
    Negligible (fun n => Game.advantage
      (dcrRealGame setup (fun k Ny => D ((k, advice k), Ny)) n)
      (dcrRandomGame setup (fun k Ny => D ((k, advice k), Ny)) n)) := by
  obtain ⟨W, hW, hWD⟩ := hD.exists_bool_factor (words := encAdvisedInput)
    (toWords := fun ⟨na, Ny⟩ => (na, encProd encNat encNat Ny)) fun _ => rfl
  refine (h advice hadvice W hW).congr fun n => ?_
  have h1 : distinguishingGame (dcrRealEnsemble setup n) (fun w => W ((n, advice n), w)) =
      dcrRealGame setup (fun k Ny => D ((k, advice k), Ny)) n := by
    simpa only [hWD] using
      distinguishingGame_dcrRealEnsemble setup (fun k w => W ((k, advice k), w)) n
  have h2 : distinguishingGame (dcrRandomEnsemble setup n) (fun w => W ((n, advice n), w)) =
      dcrRandomGame setup (fun k Ny => D ((k, advice k), Ny)) n := by
    simpa only [hWD] using
      distinguishingGame_dcrRandomEnsemble setup (fun k w => W ((k, advice k), w)) n
  dsimp only
  rw [h1, h2]

end Cslib.Crypto
