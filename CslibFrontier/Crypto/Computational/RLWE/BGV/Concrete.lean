/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV
public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.LWE.Module.Concrete
public import CslibFrontier.Crypto.Computational.LWE.Module.ControlUpTo
public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Probability.IID

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Positivity

/-!
# Concrete Finite-Control Security, Noise Margins, and Breaks for BGV

This module provides concrete finite-control (`ControlTime.ControlProfile` and scalar
`StageControlBudget`) confidentiality reductions, dimensionless `< 1` noise-margin regime
criteria, and concrete break witnesses for the symmetric and leveled BGV scheme in
`CslibFrontier.Crypto.Computational.RLWE.BGV`.

Shared generic finite-control distinguisher, `prepareControlBudget`, `ModuleLWE`, and negacyclic
sharpness infrastructure reside in `CslibFrontier.Crypto.Computational.Control`,
`CslibFrontier.Computability.Probabilistic.ControlTime.Composition`,
`CslibFrontier.Crypto.Computational.LWE.Module.Concrete` / `ControlUpTo`, and
`CslibFrontier.Foundations.Algebra.Negacyclic`.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.nonCoprimeModGDistinguisher`,
  `Cslib.Crypto.RLWE.BGV.maskAndBodyZeroDistinguisher`:
  uniform strict-PPT distinguishers witnessing non-coprime `gcd t q > 1` and uniform-secret
  zero-noise concrete breaks on BGV ciphertexts.

## Main results

* `Cslib.Crypto.RLWE.BGV.fixedMessageControlWithin_of_moduleLWE`,
  `Cslib.Crypto.RLWE.BGV.fixedMessageControlWithin_upTo_of_moduleLWE`:
  concrete RLWE-to-BGV single-ciphertext confidentiality transfers with uniform
  `(kGlue, sGlue, c, d)` overheads for `WithinModuleLWEControl` and `WithinModuleLWEControlUpTo`.
* `Cslib.Crypto.RLWE.BGV.evalKeyFixedMessageControlWithin_of_circularSecure`,
  `Cslib.Crypto.RLWE.BGV.evalKeyFixedMessageControlWithin_upTo_of_circularSecure`,
  `Cslib.Crypto.RLWE.BGV.moduleLWEControlWithin_of_circularControlWithin`,
  `Cslib.Crypto.RLWE.BGV.moduleLWEControlWithin_upTo_of_circularControlWithin`:
  concrete joint `(evk, ct)` confidentiality and sample-projection reductions from finite-control
  BGV circular security (the concrete form of the novel `RLWE.BGV.CircularSecure` assumption).
* `Cslib.Crypto.RLWE.BGV.decryptFailProb_le_of_tail`,
  `Cslib.Crypto.RLWE.BGV.decryptFailProb_le_sum_coords`,
  `Cslib.Crypto.RLWE.BGV.decryptFailProb_le_mul_of_coordTail`,
  `Cslib.Crypto.RLWE.BGV.modSwitch_shrinks_of_margin`,
  `Cslib.Crypto.RLWE.BGV.freshInputsValidProb_ge_of_coordTail`,
  `Cslib.Crypto.RLWE.BGV.leveledEvalSuccessProb_ge_of_margins`,
  `Cslib.Crypto.RLWE.BGV.bgvRegime_lt_one_of_margins`:
  sampled-noise decryption failure union bounds, dimensionless `< 1` modulus-switching criterion,
  and coupled leveled correctness and single-ciphertext privacy in `< 1` regimes.
* `Cslib.Crypto.RLWE.BGV.advantage_nonCoprimeModGDistinguisher_eq`,
  `Cslib.Crypto.RLWE.BGV.not_bgvControlWithin_of_nonCoprime`,
  `Cslib.Crypto.RLWE.BGV.not_fixedMessage_of_nonCoprime`,
  `Cslib.Crypto.RLWE.BGV.advantage_bgv_zeroTargetDistinguisher`,
  `Cslib.Crypto.RLWE.BGV.not_bgvControlWithin_zeroSecretError`,
  `Cslib.Crypto.RLWE.BGV.advantage_bgv_zeroNoise_maskAndBodyZero`,
  `Cslib.Crypto.RLWE.BGV.not_bgvControlWithin_zeroNoise`:
  concrete finite-control breaks (`ControlProfile`-quantified via `Game.IndistinguishableWithin`)
  for non-coprime `t, q`, zero secret/error, and uniform-secret zero noise.

## References

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 3.11.
-/

public section

namespace Cslib.Crypto.RLWE.BGV

open Probability Turing.MultiTapeTM ControlTime
open scoped ENNReal NNReal

/-! ### Section 1: Concrete Rank-1 RLWE-to-BGV Fixed-Message Confidentiality -/

private def scaleShiftDistinguisher (q t : ℕ → ℕ) (mCoeffs : ℕ → List ℕ)
    (W : Distinguisher) : Distinguisher :=
  fun κ w => W κ (scaleShiftWord (q κ) (t κ) (mCoeffs κ) w)

private theorem bgv_scaleShift_twoHop_advantage_le (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (κ : ℕ) (hcop : Nat.Coprime (t κ) (q κ)) (W : Distinguisher) :
    let W₀ := scaleShiftDistinguisher q t
      (fun k => coeffResidues (castPoly (q := q k) (centerLiftPoly (m₀ k)))) W
    let W₁ := scaleShiftDistinguisher q t
      (fun k => coeffResidues (castPoly (q := q k) (centerLiftPoly (m₁ k)))) W
    Game.advantage
        (distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
          (fun k => polyLaw (error k)) m₀ κ) (W κ))
        (distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
          (fun k => polyLaw (error k)) m₁ κ) (W κ)) ≤
      ModuleLWE.advantage (secret κ) (error κ)
        (ModuleLWE.Distinguisher.ofWords (m := fun _ => 1) (d := fun _ => 1) (n := d) (q := q)
          W₀ κ) +
      ModuleLWE.advantage (secret κ) (error κ)
        (ModuleLWE.Distinguisher.ofWords (m := fun _ => 1) (d := fun _ => 1) (n := d) (q := q)
          W₁ κ) := by
  dsimp only
  have hreal (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) :
      distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
        (fun k => polyLaw (error k)) m κ) (W κ) =
      ModuleLWE.realGame (secret κ) (error κ)
        (ModuleLWE.Distinguisher.ofWords (m := fun _ => 1) (d := fun _ => 1) (n := d) (q := q)
          (scaleShiftDistinguisher q t
            (fun k => coeffResidues (castPoly (q := q k) (centerLiftPoly (m k)))) W) κ) := by
    rw [← realEnsemble_map_scaleShiftWord d q t secret error m κ hcop,
      ← ModuleLWE.distinguishingGame_realEnsemble]
    simp only [distinguishingGame_eq_bind, pmf_norm, PMF.bind_map, Function.comp_def,
      scaleShiftDistinguisher]
  have hunif (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) :
      distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ) =
      ModuleLWE.randomGame
        (ModuleLWE.Distinguisher.ofWords (m := fun _ => 1) (d := fun _ => 1) (n := d) (q := q)
          (scaleShiftDistinguisher q t
            (fun k => coeffResidues (castPoly (q := q k) (centerLiftPoly (m k)))) W) κ) := by
    conv_lhs => rw [← uniformEnsemble_map_scaleShiftWord d q t m κ hcop]
    rw [← ModuleLWE.distinguishingGame_uniformEnsemble]
    simp only [distinguishingGame_eq_bind, pmf_norm, PMF.bind_map, Function.comp_def,
      scaleShiftDistinguisher]
  rw [hreal m₀, hreal m₁]
  refine (Game.advantage_triangle _
    (distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ)) _).trans
    (add_le_add ?_ ?_)
  · rw [hunif m₀]; rfl
  · rw [hunif m₁, Game.advantage_comm]; rfl

/-- **Concrete RLWE-to-BGV single-ciphertext confidentiality (`ControlProfile`)**: a finite-control
rank-1 `ModuleLWE` bound `ε` transfers to a concrete BGV fixed-message indistinguishability bound
`2 * ε κ (prepareControlProfile kGlue sGlue c dGlue B)` for preselected polynomial-time computable
messages `m₀, m₁`, with uniform `(kGlue, sGlue, c, dGlue)` independent of `κ` and `W`. -/
theorem fixedMessageControlWithin_of_moduleLWE (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hcop : ∀ κ, Nat.Coprime (t κ) (q κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₀ κ))))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₁ κ))))
      encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hlwe : Game.IndistinguishableWithin
      (fun (D : ModuleLWE.Distinguisher (fun _ => 1) (fun _ => 1) d q) κ =>
        ModuleLWE.realGame (secret κ) (error κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q) ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
          (fun k => polyLaw (error k)) m₀ κ) (W κ))
        (fun W κ => distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
          (fun k => polyLaw (error k)) m₁ κ) (W κ))
        WithinDistinguisherControl
        (fun κ B => 2 * ε κ (prepareControlProfile kGlue sGlue c dGlue B)) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hprof, _⟩ :=
    exists_withinDistinguisherControl_pairMap
      (computableInPolyTime_scaleShiftWord hq ht hm₀)
      (computableInPolyTime_scaleShiftWord hq ht hm₁)
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ B W hW => ?_⟩
  obtain ⟨hW₀, hW₁⟩ := hprof κ B W hW
  have h0 := hlwe κ (prepareControlProfile kGlue sGlue c dGlue B) _
    (withinModuleLWEControl_ofWords hW₀)
  have h1 := hlwe κ (prepareControlProfile kGlue sGlue c dGlue B) _
    (withinModuleLWEControl_ofWords hW₁)
  exact (bgv_scaleShift_twoHop_advantage_le d q t secret error m₀ m₁ κ (hcop κ) W).trans
    ((add_le_add h0 h1).trans_eq (two_mul _).symm)

/-- **Concrete RLWE-to-BGV single-ciphertext confidentiality (scalar `StageControlBudget` `UpTo`)**:
a bounded-length finite-control rank-1 `ModuleLWE` bound transfers to scalar `StageControlBudget`
BGV indistinguishability. Because `ModuleLWE.encInput` word length varies with `(d, q)`, `lweMaxLen`
is caller-supplied. -/
theorem fixedMessageControlWithin_upTo_of_moduleLWE (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hcop : ∀ κ, Nat.Coprime (t κ) (q κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₀ κ))))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₁ κ))))
      encUnary (encList encNat))
    (lweMaxLen : ℕ → ℕ) {ε : ℕ → StageControlBudget → ℝ≥0}
    (hlwe : Game.IndistinguishableWithin
      (fun (D : ModuleLWE.Distinguisher (fun _ => 1) (fun _ => 1) d q) κ =>
        ModuleLWE.realGame (secret κ) (error κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControlUpTo (fun _ => 1) (fun _ => 1) d q lweMaxLen) ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
          (fun k => polyLaw (error k)) m₀ κ) (W κ))
        (fun W κ => distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
          (fun k => polyLaw (error k)) m₁ κ) (W κ))
        (WithinDistinguisherControlUpTo (fun k => gluePoly c dGlue (lweMaxLen k)))
        (fun κ b => 2 * ε κ (prepareControlBudget kGlue sGlue c dGlue lweMaxLen b κ)) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, _, hup⟩ :=
    exists_withinDistinguisherControl_pairMap
      (computableInPolyTime_scaleShiftWord hq ht hm₀)
      (computableInPolyTime_scaleShiftWord hq ht hm₁)
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ b W hW => ?_⟩
  obtain ⟨hW₀, hW₁⟩ := hup lweMaxLen κ b W hW
  have h0 := hlwe κ (prepareControlBudget kGlue sGlue c dGlue lweMaxLen b κ) _
    (withinModuleLWEControlUpTo_ofWords hW₀)
  have h1 := hlwe κ (prepareControlBudget kGlue sGlue c dGlue lweMaxLen b κ) _
    (withinModuleLWEControlUpTo_ofWords hW₁)
  exact (bgv_scaleShift_twoHop_advantage_le d q t secret error m₀ m₁ κ (hcop κ) W).trans
    ((add_le_add h0 h1).trans_eq (two_mul _).symm)

/-! ### Section 2: Concrete Joint `(evk, ct)` Confidentiality and Sample Projection -/

private def evalKeyScaleShiftDistinguisher (q t : ℕ → ℕ) (mCoeffs : ℕ → List ℕ)
    (W : Distinguisher) : Distinguisher :=
  fun κ w => W κ (evalKeyScaleShiftWord (q κ) (t κ) (mCoeffs κ) w)

private theorem bgv_evalKey_twoHop_advantage_le (d q t b ℓ k : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hk : ∀ κ, Odd (k κ))
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (κ : ℕ) (hcop : Nat.Coprime (t κ) (q κ)) (W : Distinguisher) :
    let W₀ := evalKeyScaleShiftDistinguisher q t
      (fun j => coeffResidues (castPoly (q := q j) (centerLiftPoly (m₀ j)))) W
    let W₁ := evalKeyScaleShiftDistinguisher q t
      (fun j => coeffResidues (castPoly (q := q j) (centerLiftPoly (m₁ j)))) W
    Game.advantage
        (distinguishingGame (evalKeyEncodedEnsemble d q t b ℓ k hk secret error m₀ κ) (W κ))
        (distinguishingGame (evalKeyEncodedEnsemble d q t b ℓ k hk secret error m₁ κ) (W κ)) ≤
      Game.advantage
        (distinguishingGame (circularRealEnsemble d q t b ℓ k hk secret error κ) (W₀ κ))
        (distinguishingGame (circularIdealEnsemble d q ℓ κ) (W₀ κ)) +
      Game.advantage
        (distinguishingGame (circularRealEnsemble d q t b ℓ k hk secret error κ) (W₁ κ))
        (distinguishingGame (circularIdealEnsemble d q ℓ κ) (W₁ κ)) := by
  dsimp only
  have hreal (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) :
      distinguishingGame (evalKeyEncodedEnsemble d q t b ℓ k hk secret error m κ) (W κ) =
      distinguishingGame (circularRealEnsemble d q t b ℓ k hk secret error κ)
        (evalKeyScaleShiftDistinguisher q t
          (fun j => coeffResidues (castPoly (q := q j) (centerLiftPoly (m j)))) W κ) := by
    rw [← circularRealEnsemble_map_evalKeyScaleShiftWord d q t b ℓ k hk secret error m κ hcop]
    simp only [distinguishingGame_eq_bind, pmf_norm, PMF.bind_map, Function.comp_def,
      evalKeyScaleShiftDistinguisher]
  have hid (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) :
      distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ) =
      distinguishingGame (circularIdealEnsemble d q ℓ κ)
        (evalKeyScaleShiftDistinguisher q t
          (fun j => coeffResidues (castPoly (q := q j) (centerLiftPoly (m j)))) W κ) := by
    conv_lhs => rw [← circularIdealEnsemble_map_evalKeyScaleShiftWord d q t ℓ m κ hcop]
    simp only [distinguishingGame_eq_bind, pmf_norm, PMF.bind_map, Function.comp_def,
      evalKeyScaleShiftDistinguisher]
  rw [hreal m₀, hreal m₁]
  refine (Game.advantage_triangle _
    (distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ)) _).trans (add_le_add ?_ ?_)
  · rw [hid m₀]
  · rw [hid m₁, Game.advantage_comm]

/-- **Concrete joint `(evk, ct)` confidentiality (`ControlProfile`)**: under the concrete form
`hcirc` of the novel `RLWE.BGV.CircularSecure` assumption on `(circularRealEnsemble,
circularIdealEnsemble)`, preselected polynomial-time computable messages `m₀, m₁` satisfy joint
`(rlk, autk, ct(m))` finite-control indistinguishability with bound
`2 * ε κ (prepareControlProfile kGlue sGlue c dGlue B)`. -/
theorem evalKeyFixedMessageControlWithin_of_circularSecure (d q t b ℓ k : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (hk : ∀ κ, Odd (k κ))
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hcop : ∀ κ, Nat.Coprime (t κ) (q κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₀ κ))))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₁ κ))))
      encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hcirc : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (circularRealEnsemble d q t b ℓ k hk secret error κ) (W κ))
      (fun W κ => distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ))
      WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun W κ =>
          distinguishingGame (evalKeyEncodedEnsemble d q t b ℓ k hk secret error m₀ κ) (W κ))
        (fun W κ =>
          distinguishingGame (evalKeyEncodedEnsemble d q t b ℓ k hk secret error m₁ κ) (W κ))
        WithinDistinguisherControl
        (fun κ B => 2 * ε κ (prepareControlProfile kGlue sGlue c dGlue B)) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hprof, _⟩ :=
    exists_withinDistinguisherControl_pairMap
      (computableInPolyTime_evalKeyScaleShiftWord hq ht hm₀)
      (computableInPolyTime_evalKeyScaleShiftWord hq ht hm₁)
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ B W hW => ?_⟩
  obtain ⟨hW₀, hW₁⟩ := hprof κ B W hW
  let B' := prepareControlProfile kGlue sGlue c dGlue B
  exact (bgv_evalKey_twoHop_advantage_le d q t b ℓ k hk secret error m₀ m₁ κ (hcop κ) W).trans
    ((add_le_add (hcirc κ B' _ hW₀) (hcirc κ B' _ hW₁)).trans_eq (two_mul _).symm)

/-- **Concrete joint `(evk, ct)` confidentiality (scalar `StageControlBudget` `UpTo`)**: under
the bounded-length concrete form of the novel `RLWE.BGV.CircularSecure` assumption for
caller-supplied input-length threshold `circMaxLen`, preselected `m₀, m₁` satisfy joint
`(rlk, autk, ct(m))` indistinguishability under scalar `StageControlBudget`. -/
theorem evalKeyFixedMessageControlWithin_upTo_of_circularSecure (d q t b ℓ k : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (hk : ∀ κ, Odd (k κ))
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hcop : ∀ κ, Nat.Coprime (t κ) (q κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₀ κ))))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₁ κ))))
      encUnary (encList encNat))
    (circMaxLen : ℕ → ℕ) {ε : ℕ → StageControlBudget → ℝ≥0}
    (hcirc : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (circularRealEnsemble d q t b ℓ k hk secret error κ) (W κ))
      (fun W κ => distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ))
      (WithinDistinguisherControlUpTo circMaxLen) ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun W κ =>
          distinguishingGame (evalKeyEncodedEnsemble d q t b ℓ k hk secret error m₀ κ) (W κ))
        (fun W κ =>
          distinguishingGame (evalKeyEncodedEnsemble d q t b ℓ k hk secret error m₁ κ) (W κ))
        (WithinDistinguisherControlUpTo (fun k => gluePoly c dGlue (circMaxLen k)))
        (fun κ budget =>
          2 * ε κ (prepareControlBudget kGlue sGlue c dGlue circMaxLen budget κ)) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, _, hup⟩ :=
    exists_withinDistinguisherControl_pairMap
      (computableInPolyTime_evalKeyScaleShiftWord hq ht hm₀)
      (computableInPolyTime_evalKeyScaleShiftWord hq ht hm₁)
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ budget W hW => ?_⟩
  obtain ⟨hW₀, hW₁⟩ := hup circMaxLen κ budget W hW
  let b' := prepareControlBudget kGlue sGlue c dGlue circMaxLen budget κ
  exact (bgv_evalKey_twoHop_advantage_le d q t b ℓ k hk secret error m₀ m₁ κ (hcop κ) W).trans
    ((add_le_add (hcirc κ b' _ hW₀) (hcirc κ b' _ hW₁)).trans_eq (two_mul _).symm)

/-- Concrete sample projection (`ControlProfile`): a finite-control circular-security bound implies
a concrete word-level rank-1 `ModuleLWE` bound with `prepareControlProfile` overhead. -/
theorem moduleLWEControlWithin_of_circularControlWithin (d q t b ℓ k : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hk : ∀ κ, Odd (k κ)) (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hcirc : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (circularRealEnsemble d q t b ℓ k hk secret error κ) (W κ))
      (fun W κ => distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ))
      WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun W κ =>
          distinguishingGame (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ)
            (W κ))
        (fun W κ =>
          distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ))
        WithinDistinguisherControl
        (fun κ B => ε κ (prepareControlProfile kGlue sGlue c dGlue B)) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hprof, _⟩ :=
    exists_withinDistinguisherControl_map computableInPolyTime_evalKeySampleProj
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ B W hW => ?_⟩
  dsimp only
  rw [← circularRealEnsemble_map_evalKeySampleProj d q t b ℓ k hk secret error κ,
    ← circularIdealEnsemble_map_evalKeySampleProj d q ℓ κ]
  simpa only [distinguishingGame_eq_bind, pmf_norm, PMF.bind_map, Function.comp_def] using
    hcirc κ (prepareControlProfile kGlue sGlue c dGlue B) _ (hprof κ B W hW)

/-- Concrete sample projection (scalar `StageControlBudget` `UpTo`): bounded-length finite-control
circular security (for caller-supplied length threshold `circMaxLen`) implies a concrete
bounded-length word-level rank-1 `ModuleLWE` bound. -/
theorem moduleLWEControlWithin_upTo_of_circularControlWithin (d q t b ℓ k : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (hk : ∀ κ, Odd (k κ))
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (circMaxLen : ℕ → ℕ) {ε : ℕ → StageControlBudget → ℝ≥0}
    (hcirc : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (circularRealEnsemble d q t b ℓ k hk secret error κ) (W κ))
      (fun W κ => distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ))
      (WithinDistinguisherControlUpTo circMaxLen) ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun W κ =>
          distinguishingGame (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ)
            (W κ))
        (fun W κ =>
          distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ))
        (WithinDistinguisherControlUpTo (fun k => gluePoly c dGlue (circMaxLen k)))
        (fun κ budget =>
          ε κ (prepareControlBudget kGlue sGlue c dGlue circMaxLen budget κ)) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, _, hup⟩ :=
    exists_withinDistinguisherControl_map computableInPolyTime_evalKeySampleProj
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ budget W hW => ?_⟩
  dsimp only
  rw [← circularRealEnsemble_map_evalKeySampleProj d q t b ℓ k hk secret error κ,
    ← circularIdealEnsemble_map_evalKeySampleProj d q ℓ κ]
  simpa only [distinguishingGame_eq_bind, pmf_norm, PMF.bind_map, Function.comp_def] using
    hcirc κ (prepareControlBudget kGlue sGlue c dGlue circMaxLen budget κ) _
      (hup circMaxLen κ budget W hW)

/-! ### Section 3: Noise-Margin and `< 1` Regime Criteria -/

private theorem coordTail_prob_le {d B_e : ℕ} (law : PMF (Negacyclic ℤ d)) {p_coord : ℝ}
    (htail : ∀ i : Fin d, (law.toOuterMeasure {e | (B_e : ℤ) < |e.coeffs i|}).toReal ≤ p_coord) :
    (law.toOuterMeasure {e | ∃ i : Fin d, (B_e : ℤ) < |e.coeffs i|}).toReal ≤
      (d : ℝ) * p_coord := by
  have hcov : {e : Negacyclic ℤ d | ∃ i : Fin d, (B_e : ℤ) < |e.coeffs i|} =
      ⋃ i ∈ (Finset.univ : Finset (Fin d)), {e | (B_e : ℤ) < |e.coeffs i|} :=
    Set.ext fun _ => by
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left]
  rw [hcov]
  refine (Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le law Finset.univ _).trans ?_
  have hsum : ∑ i : Fin d, (law.toOuterMeasure {e | (B_e : ℤ) < |e.coeffs i|}).toReal ≤
      Finset.univ.card • p_coord := Finset.sum_le_card_nsmul _ _ _ fun i _ => htail i
  simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum

/-- Fresh BGV decryption fails over integer error `errorIntLaw` at most with the probability that
some noise coordinate exceeds `B_e`, provided `2 * (t / 2 + t * B_e) < q`. -/
theorem decryptFailProb_le_of_tail {d t q B_e : ℕ} [NeZero t]
    (errorIntLaw : PMF (Negacyclic ℤ d))
    (s a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d)
    (hq : 2 * (t / 2 + t * B_e) < q) :
    (errorIntLaw.toOuterMeasure {e | decrypt t s (encrypt t s a e m) ≠ m}).toReal ≤
      (errorIntLaw.toOuterMeasure {e | ∃ i : Fin d, (B_e : ℤ) < |e.coeffs i|}).toReal := by
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (errorIntLaw.toOuterMeasure.mono fun e he => ?_)
  by_contra hnot
  simp only [Set.mem_ofPred_eq, not_exists, not_lt] at hnot
  exact he (decrypt_encrypt s a e m hnot hq)

/-- Union bound over `Fin d` coordinates for fresh BGV decryption failure probability. -/
theorem decryptFailProb_le_sum_coords {d t q B_e : ℕ} [NeZero t]
    (errorIntLaw : PMF (Negacyclic ℤ d))
    (s a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d)
    (hq : 2 * (t / 2 + t * B_e) < q) :
    (errorIntLaw.toOuterMeasure {e | decrypt t s (encrypt t s a e m) ≠ m}).toReal ≤
      ∑ i : Fin d, (errorIntLaw.toOuterMeasure {e | (B_e : ℤ) < |e.coeffs i|}).toReal := by
  refine (decryptFailProb_le_of_tail errorIntLaw s a m hq).trans ?_
  have hcov : {e : Negacyclic ℤ d | ∃ i : Fin d, (B_e : ℤ) < |e.coeffs i|} =
      ⋃ i ∈ (Finset.univ : Finset (Fin d)), {e | (B_e : ℤ) < |e.coeffs i|} :=
    Set.ext fun e => by
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left]
  rw [hcov]
  exact Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le errorIntLaw Finset.univ _

/-- Per-coordinate tail bound `p_coord` guarantees fresh BGV decryption failure at most
`d * p_coord`. -/
theorem decryptFailProb_le_mul_of_coordTail {d t q B_e : ℕ} [NeZero t]
    (errorIntLaw : PMF (Negacyclic ℤ d))
    (s a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d)
    (hq : 2 * (t / 2 + t * B_e) < q) {p_coord : ℝ}
    (htail : ∀ i : Fin d,
      (errorIntLaw.toOuterMeasure {e | (B_e : ℤ) < |e.coeffs i|}).toReal ≤ p_coord) :
    (errorIntLaw.toOuterMeasure {e | decrypt t s (encrypt t s a e m) ≠ m}).toReal ≤
      (d : ℝ) * p_coord :=
  (decryptFailProb_le_of_tail errorIntLaw s a m hq).trans (coordTail_prob_le errorIntLaw htail)

/-- Dimensionless `< 1` modulus-switching shrinkage criterion: whenever the scaling ratio plus
normalized rounding floor `(t/2) * (1 + d * B_s) / B` is at most `1` and `2 * B / q' < 1`,
`modSwitch` preserves `‖v'‖_∞ ≤ B` and decrypts cleanly at modulus `q'`. -/
theorem modSwitch_shrinks_of_margin {d t q q' B_s : ℕ}
    (ht : 0 < t) (hq : 0 < q) (hq' : 0 < q') (hmod : q' ≡ q [MOD t])
    (s_int : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s_int.coeffs i| ≤ B_s)
    (ct : Ciphertext d q) (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (hphase : ct.phase (castPoly (q := q) s_int) = castPoly (q := q) v)
    (hm : castPoly (q := t) v = m) {B : ℝ} (hB_pos : 0 < B)
    (hv : ∀ i : Fin d, |(v.coeffs i : ℝ)| ≤ B)
    (hshrink : ((q' : ℝ) / (q : ℝ)) +
      (((t : ℝ) / 2) * (1 + (d : ℝ) * (B_s : ℝ))) / B ≤ 1)
    (hdec : (2 * B) / (q' : ℝ) < 1) :
    ∃ v' : Negacyclic ℤ d,
      (modSwitch t q q' ct).phase (castPoly (q := q') s_int) = castPoly (q := q') v' ∧
      castPoly (q := t) v' = m ∧
      (∀ i : Fin d, |(v'.coeffs i : ℝ)| ≤ B) ∧
      decrypt t (castPoly (q := q') s_int) (modSwitch t q q' ct) = m := by
  obtain ⟨v', hph', hcast', hbd⟩ :=
    modSwitch_phase_and_noise_le ht hq hmod s_int hs ct v hphase
  have hB_le : ((q' : ℝ) / (q : ℝ)) * B + ((t : ℝ) / 2) * (1 + (d : ℝ) * (B_s : ℝ)) ≤ B := by
    have hmul := mul_le_mul_of_nonneg_right hshrink hB_pos.le
    rwa [one_mul, add_mul, div_mul_cancel₀ _ hB_pos.ne'] at hmul
  have hv' : ∀ i : Fin d, |(v'.coeffs i : ℝ)| ≤ B := fun i => by
    have hmul := mul_le_mul_of_nonneg_left (hv i)
      (div_nonneg (Nat.cast_nonneg q') (Nat.cast_nonneg q))
    exact (hbd i).trans (by linarith)
  have h2B : 2 * B < (q' : ℝ) := by
    have hq'_pos : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr hq'
    simpa only [one_mul] using (div_lt_one hq'_pos).mp hdec
  have hdec' : decrypt t (castPoly (q := q') s_int) (modSwitch t q q' ct) = m := by
    refine decrypt_of_phase (castPoly (q := q') s_int) _ v' m hph' (hcast'.trans hm) fun i => ?_
    have hi := hv' i
    have hlt : (2 : ℝ) * |(v'.coeffs i : ℝ)| < (q' : ℝ) := by linarith
    exact_mod_cast hlt
  exact ⟨v', hph', hcast'.trans hm, hv', hdec'⟩

/-- Union bound for `N` i.i.d. fresh error samples producing fresh ciphertexts bounded by
`P.freshBd` simultaneously across all `N` inputs and `d` coordinates. -/
theorem freshInputsValidProb_ge_of_coordTail {d t L N B_e : ℕ} (P : LeveledParams d t L)
    (errorIntLaw : PMF (Negacyclic ℤ d))
    (inputs : Fin N → Negacyclic (ZMod t) d) (hbd : t / 2 + t * B_e ≤ P.freshBd) {p_coord : ℝ}
    (htail : ∀ i : Fin d,
      (errorIntLaw.toOuterMeasure {e | (B_e : ℤ) < |e.coeffs i|}).toReal ≤ p_coord) :
    1 - (N : ℝ) * (d : ℝ) * p_coord ≤
      ((Cslib.Probability.PMF.iid errorIntLaw N).toOuterMeasure
        {e_vec | ∀ (r : Fin N) (i : Fin d),
          |(centerLiftPoly (inputs r) + (t : ℤ) • e_vec r).coeffs i| ≤ P.freshBd}).toReal := by
  have : NeZero t := ⟨by have := P.ht; omega⟩
  let good : Set (Fin N → Negacyclic ℤ d) :=
    {e_vec | ∀ (r : Fin N) (i : Fin d),
      |(centerLiftPoly (inputs r) + (t : ℤ) • e_vec r).coeffs i| ≤ P.freshBd}
  let bad : Set (Fin N → Negacyclic ℤ d) :=
    {e_vec | ∃ r : Fin N, ∃ i : Fin d, (B_e : ℤ) < |(e_vec r).coeffs i|}
  have hsub : goodᶜ ⊆ bad := fun e_vec he => by
    by_contra hnot
    simp only [bad, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    refine he fun r i => ?_
    have hm := abs_centerLiftPoly_le (inputs r) i
    have he_r := hnot r i
    have htri := abs_add_le ((centerLiftPoly (inputs r)).coeffs i) (((t : ℤ) • e_vec r).coeffs i)
    have hsmul : |((t : ℤ) • e_vec r).coeffs i| = (t : ℤ) * |(e_vec r).coeffs i| := by
      rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Int.abs_natCast]
    have hmul : (t : ℤ) * |(e_vec r).coeffs i| ≤ (t : ℤ) * B_e :=
      mul_le_mul_of_nonneg_left he_r (Int.natCast_nonneg t)
    have hle1 : |(centerLiftPoly (inputs r) + (t : ℤ) • e_vec r).coeffs i| ≤
        |(centerLiftPoly (inputs r)).coeffs i| + (t : ℤ) * |(e_vec r).coeffs i| := by
      rw [Negacyclic.coeffs_add, Pi.add_apply, ← hsmul]
      exact htri
    omega
  have hbad_le : ((Cslib.Probability.PMF.iid errorIntLaw N).toOuterMeasure bad).toReal ≤
      (N : ℝ) * (d : ℝ) * p_coord := by
    rw [← Cslib.Probability.PMF.piFin_const]
    let E : Fin N → Set (Negacyclic ℤ d) := fun _ => {e | ∃ i : Fin d, (B_e : ℤ) < |e.coeffs i|}
    refine (Cslib.Probability.PMF.toOuterMeasure_toReal_piFin_exists_le
      (fun _ : Fin N => errorIntLaw) E).trans ?_
    have hsum : ∑ r : Fin N, (errorIntLaw.toOuterMeasure (E r)).toReal ≤
        Finset.univ.card • ((d : ℝ) * p_coord) :=
      Finset.sum_le_card_nsmul _ _ _ fun _ _ => coordTail_prob_le errorIntLaw htail
    simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc] using hsum
  have hcompl_le : ((Cslib.Probability.PMF.iid errorIntLaw N).toOuterMeasure goodᶜ).toReal ≤
      (N : ℝ) * (d : ℝ) * p_coord :=
    (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((Cslib.Probability.PMF.iid errorIntLaw N).toOuterMeasure.mono hsub)).trans hbad_le
  have hsum := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (Cslib.Probability.PMF.iid errorIntLaw N) good
  linarith

/-- Sampled-noise leveled BGV evaluation correctness lower bound: when `N` i.i.d. fresh error
samples satisfy the per-coordinate tail `p_coord`, `P.SatisfiesChain A B`, and `2 * (A * B) < q 0`,
every leveled circuit of fan-in `≤ A` evaluates and decrypts correctly with probability at least
`1 - N * d * p_coord`. -/
theorem leveledEvalSuccessProb_ge_of_margins {d t L N A B_e : ℕ} (P : LeveledParams d t L)
    (errorIntLaw : PMF (Negacyclic ℤ d))
    (s_int : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s_int.coeffs i| ≤ P.secretBd)
    (rlk : ∀ j, KeySwitchKey d (P.q j) (P.ksLen j))
    (e_rlk : ∀ j, Fin (P.ksLen j) → Negacyclic ℤ d)
    (hrlk : P.ValidRelinKeys s_int rlk e_rlk)
    (hN : 0 < N) (inputs : Fin N → Negacyclic (ZMod t) d)
    (a : Fin N → Negacyclic (ZMod (P.q L)) d) (hbd : t / 2 + t * B_e ≤ P.freshBd)
    {p_coord B : ℝ}
    (htail : ∀ i : Fin d,
      (errorIntLaw.toOuterMeasure {e | (B_e : ℤ) < |e.coeffs i|}).toReal ≤ p_coord)
    (hchain : P.SatisfiesChain A B) (hdec : 2 * ((A : ℝ) * B) < (P.q 0 : ℝ)) :
    let inputsNat (idx : ℕ) : Negacyclic (ZMod t) d := inputs ⟨idx % N, Nat.mod_lt idx hN⟩
    let ctsOf (e_vec : Fin N → Negacyclic ℤ d) (idx : ℕ) : Ciphertext d (P.q L) :=
      encrypt t (castPoly (q := P.q L) s_int) (a ⟨idx % N, Nat.mod_lt idx hN⟩)
        (e_vec ⟨idx % N, Nat.mod_lt idx hN⟩) (inputsNat idx)
    1 - (N : ℝ) * (d : ℝ) * p_coord ≤
      ((Cslib.Probability.PMF.iid errorIntLaw N).toOuterMeasure
        {e_vec | ∀ c : Circuit d t L 0, c.maxAddFactor ≤ A →
          decrypt t (castPoly (q := P.q 0) s_int) (c.evalCt P rlk (ctsOf e_vec)) =
            c.evalPlain inputsNat}).toReal := by
  have : NeZero t := ⟨by have := P.ht; omega⟩
  dsimp only
  refine (freshInputsValidProb_ge_of_coordTail P errorIntLaw inputs hbd htail).trans ?_
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    ((Cslib.Probability.PMF.iid errorIntLaw N).toOuterMeasure.mono fun e_vec he => fun c hA => ?_)
  refine leveledEval_correct_of_chain P s_int hs rlk e_rlk hrlk
    (fun idx => inputs ⟨idx % N, Nat.mod_lt idx hN⟩) _ (fun idx => ?_) hchain hdec c hA
  let r : Fin N := ⟨idx % N, Nat.mod_lt idx hN⟩
  refine ⟨centerLiftPoly (inputs r) + (t : ℤ) • e_vec r, ?_, ?_, fun i => ?_⟩
  · simpa only [encrypt] using phase_encrypt t (castPoly (q := P.q L) s_int) (a r) (e_vec r)
      (inputs r)
  · rw [map_add, castPoly_smul_self, add_zero, castPoly_centerLiftPoly]
  · exact he r i

private theorem polyLaw_map_cast_coeffs {d q : ℕ} (law : PMF (Negacyclic ℤ d)) :
    polyLaw (law.map fun e (_ : Fin 1) => (castPoly (q := q) e).coeffs) =
      law.map (castPoly (q := q)) := by
  simp only [polyLaw, PMF.map_comp]
  rfl

/-- **Coupled leveled correctness and single-ciphertext privacy `< 1` regime criterion**:
for a parameter family `P κ : LeveledParams (d κ) (t κ) (L κ)` with shared bounded-support integer
secret law `secretIntLaw κ` and shared integer error law `errorIntLaw κ` at top-level modulus
`(P κ).q (L κ)`, when `N κ * d κ * p_coord κ < 1`, `(P κ).SatisfiesChain`, `2 * (A κ * B κ) < q 0`,
`Nat.Coprime (t κ) ((P κ).q (L κ))`, and the rank-1 `ModuleLWE` concrete error `2 * ε` stays `< 1`
on all polynomial profiles:
1. Sampling `s_int ← secretIntLaw κ` and `e_vec ← iid (errorIntLaw κ) (N κ)` jointly gives
   positive probability at least `1 - N κ * d κ * p_coord κ` that all leveled circuits of fan-in
   `≤ A κ` evaluate and decrypt cleanly under `s_int` and compatible relinearization keys
   `rlk κ s_int`.
2. Every bounded-control distinguisher between single ciphertexts `ct(m₀)` and `ct(m₁)` (without
   published `rlk`) at top-level modulus `(P κ).q (L κ)` under the reduced `(secretIntLaw κ,
   errorIntLaw κ)` has concrete advantage bound `2 * ε < 1` along every polynomial profile
   (`evalKey` privacy with `(rlk, autk, ct)` is handled separately in
   `evalKeyFixedMessageControlWithin_of_circularSecure`). -/
theorem bgvRegime_lt_one_of_margins {d t L N A B_e : ℕ → ℕ}
    (P : ∀ κ, LeveledParams (d κ) (t κ) (L κ)) [∀ κ, NeZero ((P κ).q (L κ))]
    (secretIntLaw errorIntLaw : ∀ κ, PMF (Negacyclic ℤ (d κ)))
    (hs_supp : ∀ κ s, s ∈ (secretIntLaw κ).support → ∀ i : Fin (d κ), |s.coeffs i| ≤ (P κ).secretBd)
    (rlk : ∀ κ, Negacyclic ℤ (d κ) → ∀ j, KeySwitchKey (d κ) ((P κ).q j) ((P κ).ksLen j))
    (e_rlk : ∀ κ, Negacyclic ℤ (d κ) → ∀ j, Fin ((P κ).ksLen j) → Negacyclic ℤ (d κ))
    (hrlk : ∀ κ s, s ∈ (secretIntLaw κ).support →
      (P κ).ValidRelinKeys s (rlk κ s) (e_rlk κ s))
    (hN : ∀ κ, 0 < N κ) (inputs : ∀ κ, Fin (N κ) → Negacyclic (ZMod (t κ)) (d κ))
    (a : ∀ κ, Fin (N κ) → Negacyclic (ZMod ((P κ).q (L κ))) (d κ))
    (hbd : ∀ κ, t κ / 2 + t κ * B_e κ ≤ (P κ).freshBd)
    {p_coord B : ℕ → ℝ}
    (htail : ∀ κ, ∀ i : Fin (d κ),
      ((errorIntLaw κ).toOuterMeasure {e | (B_e κ : ℤ) < |e.coeffs i|}).toReal ≤ p_coord κ)
    (hfail_lt : ∀ κ, (N κ : ℝ) * (d κ : ℝ) * p_coord κ < 1)
    (hchain : ∀ κ, (P κ).SatisfiesChain (A κ) (B κ))
    (hdec : ∀ κ, 2 * ((A κ : ℝ) * B κ) < ((P κ).q 0 : ℝ))
    (m₀ m₁ : ∀ κ, Negacyclic (ZMod (t κ)) (d κ))
    (hcop : ∀ κ, Nat.Coprime (t κ) ((P κ).q (L κ)))
    (hqF : ComputableInPolyTime (fun κ => (P κ).q (L κ)) encUnary encNat)
    (htF : ComputableInPolyTime t encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := (P κ).q (L κ)) (centerLiftPoly (m₀ κ))))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := (P κ).q (L κ)) (centerLiftPoly (m₁ κ))))
      encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hlwe : Game.IndistinguishableWithin
      (fun (D : ModuleLWE.Distinguisher (fun _ => 1) (fun _ => 1) d (fun κ => (P κ).q (L κ))) κ =>
        ModuleLWE.realGame
          ((secretIntLaw κ).map fun s _ => (castPoly (q := (P κ).q (L κ)) s).coeffs)
          ((errorIntLaw κ).map fun e _ => (castPoly (q := (P κ).q (L κ)) e).coeffs) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d (fun κ => (P κ).q (L κ))) ε)
    (hpriv_lt : ∀ κ prof, PolynomiallyBounded prof.profile → 2 * ε κ prof < 1) :
    let inputsNat (κ idx : ℕ) : Negacyclic (ZMod (t κ)) (d κ) :=
      inputs κ ⟨idx % N κ, Nat.mod_lt idx (hN κ)⟩
    let ctsOf (κ : ℕ) (s_int : Negacyclic ℤ (d κ))
        (e_vec : Fin (N κ) → Negacyclic ℤ (d κ)) (idx : ℕ) :
        Ciphertext (d κ) ((P κ).q (L κ)) :=
      encrypt (t κ) (castPoly (q := (P κ).q (L κ)) s_int)
        (a κ ⟨idx % N κ, Nat.mod_lt idx (hN κ)⟩)
        (e_vec ⟨idx % N κ, Nat.mod_lt idx (hN κ)⟩) (inputsNat κ idx)
    (∀ κ, 0 < 1 - (N κ : ℝ) * (d κ : ℝ) * p_coord κ ∧
      1 - (N κ : ℝ) * (d κ : ℝ) * p_coord κ ≤
        (((secretIntLaw κ).bind fun s_int =>
            (Cslib.Probability.PMF.iid (errorIntLaw κ) (N κ)).map fun e_vec =>
              (s_int, e_vec)).toOuterMeasure
          {p | ∀ c : Circuit (d κ) (t κ) (L κ) 0, c.maxAddFactor ≤ A κ →
            decrypt (t κ) (castPoly (q := (P κ).q 0) p.1)
              (c.evalCt (P κ) (rlk κ p.1) (ctsOf κ p.1 p.2)) =
              c.evalPlain (inputsNat κ)}).toReal) ∧
    (∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (encodedEnsemble d (fun k => (P k).q (L k)) t
            (fun k => (secretIntLaw k).map (castPoly (q := (P k).q (L k))))
            (fun k => (errorIntLaw k).map (castPoly (q := (P k).q (L k)))) m₀ κ) (W κ))
        (fun W κ => distinguishingGame
          (encodedEnsemble d (fun k => (P k).q (L k)) t
            (fun k => (secretIntLaw k).map (castPoly (q := (P k).q (L k))))
            (fun k => (errorIntLaw k).map (castPoly (q := (P k).q (L k)))) m₁ κ) (W κ))
        WithinDistinguisherControl
        (fun κ prof => 2 * ε κ (prepareControlProfile kGlue sGlue c dGlue prof)) ∧
      (∀ κ prof, PolynomiallyBounded prof.profile →
        2 * ε κ (prepareControlProfile kGlue sGlue c dGlue prof) < 1)) := by
  dsimp only
  refine ⟨fun κ => ⟨sub_pos.mpr (hfail_lt κ), ?_⟩, ?_⟩
  · have hsup : ((secretIntLaw κ).toOuterMeasure (secretIntLaw κ).support).toReal = 1 := by
      have heq : (secretIntLaw κ).toOuterMeasure (secretIntLaw κ).support =
          (secretIntLaw κ).toOuterMeasure Set.univ :=
        Cslib.Probability.PMF.toOuterMeasure_congr_on_support (secretIntLaw κ)
          fun _ ha => by simp [ha]
      rw [heq, (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _), ENNReal.toReal_one]
    have hmul := Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul (secretIntLaw κ)
      (fun s_int => (Cslib.Probability.PMF.iid (errorIntLaw κ) (N κ)).map fun e_vec =>
        (s_int, e_vec))
      (secretIntLaw κ).support
      {p | ∀ c : Circuit (d κ) (t κ) (L κ) 0, c.maxAddFactor ≤ A κ →
        decrypt (t κ) (castPoly (q := (P κ).q 0) p.1)
          (c.evalCt (P κ) (rlk κ p.1)
            (fun idx => encrypt (t κ) (castPoly (q := (P κ).q (L κ)) p.1)
              (a κ ⟨idx % N κ, Nat.mod_lt idx (hN κ)⟩)
              (p.2 ⟨idx % N κ, Nat.mod_lt idx (hN κ)⟩)
              (inputs κ ⟨idx % N κ, Nat.mod_lt idx (hN κ)⟩))) =
          c.evalPlain (fun idx => inputs κ ⟨idx % N κ, Nat.mod_lt idx (hN κ)⟩)}
      (sub_pos.mpr (hfail_lt κ)).le hsup.ge fun s hs _ => by
        rw [PMF.toOuterMeasure_map_apply]
        simpa only [Set.preimage_ofPred_eq] using
          leveledEvalSuccessProb_ge_of_margins (P κ) (errorIntLaw κ) s (hs_supp κ s hs)
            (rlk κ s) (e_rlk κ s) (hrlk κ s hs) (hN κ) (inputs κ) (a κ) (hbd κ) (htail κ)
            (hchain κ) (hdec κ)
    simpa only [one_mul] using hmul
  · obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hconc⟩ :=
      fixedMessageControlWithin_of_moduleLWE d (fun κ => (P κ).q (L κ)) t
        (fun κ => (secretIntLaw κ).map fun s _ => (castPoly (q := (P κ).q (L κ)) s).coeffs)
        (fun κ => (errorIntLaw κ).map fun e _ => (castPoly (q := (P κ).q (L κ)) e).coeffs)
        m₀ m₁ hcop hqF htF hm₀ hm₁ hlwe
    refine ⟨kGlue, sGlue, c, dGlue, hc, hd, ?_, fun κ prof hprof =>
        hpriv_lt κ _ (polynomiallyBounded_prepareSteps hprof)⟩
    simpa only [polyLaw_map_cast_coeffs] using hconc

/-! ### Section 4: Concrete Finite-Control Breaks -/

private theorem encodeCiphertext_rows_eq {d q : ℕ} (hd : 0 < d) (ct : Ciphertext d q) :
    ((Decoder.list (Decoder.list Decoder.nat)).decode
        ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
          (encodeCiphertext ct)).1).map (fun row => row.headD 0) =
      List.ofFn fun i : Fin d => (ct.mask.coeffs i).val := by
  have hdec : (Decoder.list (Decoder.list Decoder.nat)).decode
      ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
        (encodeCiphertext ct)).1 =
      List.ofFn fun i : Fin (1 * d) => List.ofFn fun j : Fin (1 * d) =>
        (expandModuleMatrix ((pairToCtEquiv d q).symm ct).1 i j).val := by
    simp only [encodeCiphertext, ModuleLWE.encodeSample, Decoder.decode_enc,
      ModuleSIS.encodeMatrix, SIS.encodeMatrix]
  rw [hdec, List.map_ofFn]
  refine List.ext_getElem (by simp only [List.length_ofFn, one_mul]) fun i h1 _ => ?_
  have hi_d : i < d := by simpa only [List.length_ofFn, one_mul] using h1
  simp only [List.getElem_ofFn, Function.comp_apply, List.headD_eq_head?, List.head?_eq_getElem?]
  have h0 : 0 < 1 * d := by simpa only [one_mul] using hd
  simp only [List.getElem?_ofFn, h0, ↓reduceDIte, Option.getD_some]
  have hp : (⟨i, by simpa only [one_mul] using hi_d⟩ : Fin (1 * d)) =
      finProdFinEquiv ((0 : Fin 1), ⟨i, hi_d⟩) :=
    Fin.ext (by dsimp [finProdFinEquiv])
  have hq0 : (⟨0, h0⟩ : Fin (1 * d)) = finProdFinEquiv ((0 : Fin 1), ⟨0, hd⟩) :=
    Fin.ext (by dsimp [finProdFinEquiv])
  rw [hp, hq0, expandModuleMatrix_apply]
  simp only [rotMatrix, Matrix.of_apply, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]
  rfl

private theorem allRowsHeadPred_encodeCiphertext {d q : ℕ} (hd : 0 < d) (ct : Ciphertext d q)
    (p : ℕ → Bool) :
    (((Decoder.list (Decoder.list Decoder.nat)).decode
        ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
          (encodeCiphertext ct)).1).all fun row => p (row.headD 0)) =
      decide (∀ i : Fin d, p (ct.mask.coeffs i).val = true) := by
  have hmap : (((Decoder.list (Decoder.list Decoder.nat)).decode
      ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
        (encodeCiphertext ct)).1).all fun row => p (row.headD 0)) =
      (((Decoder.list (Decoder.list Decoder.nat)).decode
        ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
          (encodeCiphertext ct)).1).map fun row => row.headD 0).all p := by
    rw [List.all_map]; rfl
  rw [hmap, encodeCiphertext_rows_eq hd ct, Bool.eq_iff_iff, List.all_eq_true,
    decide_eq_true_iff]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]

private theorem encodeCiphertext_headD_eq {d q : ℕ} (hd : 0 < d) (ct : Ciphertext d q) :
    ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
        (encodeCiphertext ct)).2.headD 0 = (ct.body.coeffs ⟨0, hd⟩).val := by
  simp only [encodeCiphertext, ModuleLWE.encodeSample, Decoder.decode_enc]
  exact ModuleLWE.flattenPolyVec_headD_zero zero_lt_one hd ((pairToCtEquiv d q).symm ct).2

private theorem centerLiftPoly_zero_eq {d t : ℕ} :
    centerLiftPoly (0 : Negacyclic (ZMod t) d) = 0 := by
  ext i
  simp only [centerLiftPoly, Negacyclic.coeffs_zero, Pi.zero_apply, ZMod.valMinAbs_zero]

private theorem centerLiftPoly_one_coeff_zero {d t : ℕ} (hd : 0 < d) (ht : 2 ≤ t) :
    (centerLiftPoly (1 : Negacyclic (ZMod t) d)).coeffs ⟨0, hd⟩ = 1 := by
  have : NeZero t := ⟨by omega⟩
  simp only [centerLiftPoly, Negacyclic.coeffs_one, ↓reduceIte]
  refine (ZMod.valMinAbs_spec (1 : ZMod t) 1).mpr ⟨Int.cast_one.symm, Set.mem_Ioc.mpr ?_⟩
  have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  constructor <;> linarith

private theorem castPoly_centerLiftPoly_one_coeff_zero_val {d t q : ℕ}
    (hd : 0 < d) (ht : 2 ≤ t) (hq : 2 ≤ q) :
    ((castPoly (q := q) (centerLiftPoly (1 : Negacyclic (ZMod t) d))).coeffs ⟨0, hd⟩).val = 1 := by
  simp only [castPoly, Negacyclic.coeffs_mapPoly, Int.coe_castRingHom,
    centerLiftPoly_one_coeff_zero hd ht, Int.cast_one, ZMod.val_one_eq_one_mod,
    Nat.mod_eq_of_lt (by omega : 1 < q)]

/-- Efficient distinguisher for non-coprime `t, q` (`1 < g`, `g ∣ t`, `g ∣ q`): outputs `true` iff
column `0` of the matrix (every ciphertext mask coefficient) vanishes modulo `g` and the first
target entry (ciphertext body coefficient `0`) equals `1 % g`. -/
def nonCoprimeModGDistinguisher (g : ℕ) : Distinguisher := fun _ word =>
  let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word
  let rows := (Decoder.list (Decoder.list Decoder.nat)).decode p.1
  pure ((rows.all fun row => decide (row.headD 0 % g = 0)) &&
    decide (p.2.headD 0 % g = 1 % g))

private theorem isPPT_colHeadPred {rowPred headPred : ℕ → Bool}
    (hrow : ComputableInPolyTime rowPred encNat encBool)
    (hheadPred : ComputableInPolyTime headPred encNat encBool) :
    IsPPT encBool (fun _ word =>
      let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word
      let rows := (Decoder.list (Decoder.list Decoder.nat)).decode p.1
      pure ((rows.all fun row => rowPred (row.headD 0)) && headPred (p.2.headD 0))) := by
  have _ := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).computableInPolyTime
  have _ := (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime
  have hfn : ComputableInPolyTime (fun word : List Bool =>
      let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word
      let rows := (Decoder.list (Decoder.list Decoder.nat)).decode p.1
      (rows.all fun row => rowPred (row.headD 0)) && headPred (p.2.headD 0)) encBits encBool := by
    polytime
  exact hfn.isPPT

/-- `nonCoprimeModGDistinguisher g` runs in uniform strict polynomial time. -/
theorem isPPT_nonCoprimeModGDistinguisher (g : ℕ) :
    IsPPT encBool (nonCoprimeModGDistinguisher g) :=
  isPPT_colHeadPred
    (rowPred := fun n : ℕ => decide (n % g = 0))
    (headPred := fun n : ℕ => decide (n % g = 1 % g))
    (by polytime) (by polytime)

private theorem mod_dvd_eq_zero_iff {g q : ℕ} [NeZero q] (hgq : g ∣ q) (x : ZMod q) :
    x.val % g = 0 ↔ ZMod.castHom hgq (ZMod g) x = 0 := by
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hgq (NeZero.pos q)
  have : NeZero g := ⟨hg_pos.ne'⟩
  rw [← ZMod.val_eq_zero, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

private theorem body_zero_mod_eq {d t q g : ℕ} [NeZero q] (hg : 1 < g) (hgt : g ∣ t) (hgq : g ∣ q)
    (hd : 0 < d) (ht_pos : 0 < t) (s a e : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d)
    (ha : ∀ i : Fin d, (a.coeffs i).val % g = 0) :
    ((encryptMod t s a e m).body.coeffs ⟨0, hd⟩).val % g = (m.coeffs ⟨0, hd⟩).val % g := by
  have : NeZero g := ⟨(lt_trans zero_lt_one hg).ne'⟩
  have : NeZero t := ⟨ht_pos.ne'⟩
  have ha0 : Negacyclic.mapPoly (ZMod.castHom hgq (ZMod g)) a = 0 := by
    ext i
    simp only [Negacyclic.coeffs_mapPoly, Negacyclic.coeffs_zero, Pi.zero_apply]
    exact (mod_dvd_eq_zero_iff hgq _).mp (ha i)
  have ht0 : ZMod.castHom hgq (ZMod g) (t : ZMod q) = 0 := by
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
    exact hgt
  have hcast_m : ZMod.castHom hgq (ZMod g)
      ((castPoly (q := q) (centerLiftPoly m)).coeffs ⟨0, hd⟩) =
      ZMod.castHom hgt (ZMod g) (m.coeffs ⟨0, hd⟩) := by
    have h0 := congrArg (fun x => x.coeffs ⟨0, hd⟩) (castPoly_centerLiftPoly m)
    simp only [castPoly, Negacyclic.coeffs_mapPoly, Int.coe_castRingHom] at h0 ⊢
    rw [map_intCast, ← h0, map_intCast]
  have hpoly := congrArg (fun p : Negacyclic (ZMod g) d => p.coeffs ⟨0, hd⟩) (show
      Negacyclic.mapPoly (ZMod.castHom hgq (ZMod g)) (encryptMod t s a e m).body =
        Negacyclic.mapPoly (ZMod.castHom hgq (ZMod g)) (castPoly (centerLiftPoly m)) by
    simp only [encryptMod, map_add, map_mul, Negacyclic.mapPoly_smul, ha0, zero_mul, ht0,
      zero_smul, zero_add])
  have hz := congrArg ZMod.val (by
    simpa only [Negacyclic.coeffs_mapPoly, Function.comp_apply] using hpoly.trans hcast_m)
  simpa only [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast,
    Nat.mod_mod_of_dvd _ hgq, Nat.mod_mod_of_dvd _ hgt] using hz

private theorem eval_nonCoprimeModG_on_encryptMod {d t q g : ℕ} [NeZero q]
    (hg : 1 < g) (hgt : g ∣ t) (hgq : g ∣ q) (hd : 0 < d) (ht_pos : 0 < t) (κ : ℕ)
    (s a e : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d) :
    (ProbComp.eval (nonCoprimeModGDistinguisher g κ
        (encodeCiphertext (encryptMod t s a e m))) : PMF Bool) =
      if ∀ i : Fin d, (a.coeffs i).val % g = 0 then
        PMF.pure (decide ((m.coeffs ⟨0, hd⟩).val % g = 1 % g))
      else PMF.pure false := by
  have hmask : (encryptMod t s a e m).mask = a := rfl
  simp only [nonCoprimeModGDistinguisher, ProbComp.eval_pure, encodeCiphertext_headD_eq hd]
  rw [allRowsHeadPred_encodeCiphertext hd _ (fun v => decide (v % g = 0)), hmask]
  simp only [decide_eq_true_eq]
  split_ifs with ha
  · rw [decide_eq_true ha, Bool.true_and, body_zero_mod_eq hg hgt hgq hd ht_pos s a e m ha]
  · rw [decide_eq_false ha, Bool.false_and]

private theorem prob_uniform_mask_mod_dvd {d q g : ℕ} [NeZero q]
    (hg : 1 < g) (hgq : g ∣ q) :
    ((PMF.uniformOfFintype (Negacyclic (ZMod q) d)).toOuterMeasure
      {a | ∀ i : Fin d, (a.coeffs i).val % g = 0}) = ((g : ℝ≥0∞) ^ d)⁻¹ := by
  have : NeZero g := ⟨(lt_trans zero_lt_one hg).ne'⟩
  let φ : Negacyclic (ZMod q) d →+ Negacyclic (ZMod g) d :=
    (Negacyclic.mapPoly (ZMod.castHom hgq (ZMod g))).toAddMonoidHom
  have hsurj : Function.Surjective φ := fun p =>
    ⟨Negacyclic.ofCoeffs fun i => ((p.coeffs i).val : ZMod q), by
      ext i
      simp only [φ, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
        Negacyclic.coeffs_mapPoly, map_natCast, ZMod.natCast_zmod_val]⟩
  have hpre : {a : Negacyclic (ZMod q) d | ∀ i : Fin d, (a.coeffs i).val % g = 0} =
      φ ⁻¹' ({0} : Set (Negacyclic (ZMod g) d)) := by
    ext a
    simp only [φ, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, Negacyclic.ext_iff,
      funext_iff, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
      Negacyclic.coeffs_mapPoly, Negacyclic.coeffs_zero, Pi.zero_apply, mod_dvd_eq_zero_iff hgq]
  rw [hpre, ← PMF.toOuterMeasure_map_apply,
    Cslib.Probability.PMF.uniformOfFintype_map_addHom φ hsurj,
    PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply,
    Fintype.card_congr Negacyclic.coeffsEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    Nat.cast_pow]

private theorem prob_nonCoprimeModG_one (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (g κ : ℕ) (hg : 1 < g) (hgt : g ∣ t κ) (hgq : g ∣ q κ) (hd : 0 < d κ)
    (ht_pos : 0 < t κ) :
    (distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
        (fun k => polyLaw (error k)) (fun _ => 1) κ)
      (nonCoprimeModGDistinguisher g κ)) true = ((g : ℝ≥0∞) ^ (d κ))⁻¹ := by
  have : NeZero (t κ) := ⟨ht_pos.ne'⟩
  have hm1_val : ((1 : Negacyclic (ZMod (t κ)) (d κ)).coeffs ⟨0, hd⟩).val % g = 1 % g := by
    simp only [Negacyclic.coeffs_one, ↓reduceIte, ZMod.val_one_eq_one_mod,
      Nat.mod_mod_of_dvd _ hgt]
  have hconst (s e : Negacyclic (ZMod (q κ)) (d κ)) :
      ((PMF.uniformOfFintype (Negacyclic (ZMod (q κ)) (d κ))).bind fun a =>
        ProbComp.eval (nonCoprimeModGDistinguisher g κ
          (encodeCiphertext (encryptMod (t κ) s a e 1)))) true = ((g : ℝ≥0∞) ^ (d κ))⁻¹ := by
    have hpt : (fun a => ProbComp.eval (nonCoprimeModGDistinguisher g κ
        (encodeCiphertext (encryptMod (t κ) s a e 1)))) =
        fun a => PMF.pure (decide (∀ i : Fin (d κ), (a.coeffs i).val % g = 0)) := by
      funext a
      rw [eval_nonCoprimeModG_on_encryptMod hg hgt hgq hd ht_pos κ s a e 1, hm1_val,
        decide_eq_true rfl]
      split_ifs with ha
      · rw [decide_eq_true ha]
      · rw [decide_eq_false ha]
    simp only [hpt, Cslib.Probability.PMF.bind_pure_decide_apply_true,
      prob_uniform_mask_mod_dvd hg hgq]
  simp only [distinguishingGame_eq_bind, encodedEnsemble, ciphertextLaw, encryptLaw, pmf_norm]
  have hs_eq (s : Fin 1 → Fin (d κ) → ZMod (q κ)) :
      (((PMF.uniformOfFintype (Negacyclic (ZMod (q κ)) (d κ))).bind fun a =>
        (error κ).bind fun e =>
          ProbComp.eval (nonCoprimeModGDistinguisher g κ
            (encodeCiphertext (encryptMod (t κ) { coeffs := s 0 } a { coeffs := e 0 } 1)))) true)
        = ((g : ℝ≥0∞) ^ (d κ))⁻¹ := by
    rw [PMF.bind_comm]
    simp only [PMF.bind_apply, hconst, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  simp only [PMF.bind_apply, hs_eq, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem prob_nonCoprimeModG_zero (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (g κ : ℕ) (hg : 1 < g) (hgt : g ∣ t κ) (hgq : g ∣ q κ) (hd : 0 < d κ)
    (ht_pos : 0 < t κ) :
    (distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
        (fun k => polyLaw (error k)) (fun _ => 0) κ)
      (nonCoprimeModGDistinguisher g κ)) true = 0 := by
  have : NeZero (t κ) := ⟨ht_pos.ne'⟩
  have hm0_val : ((0 : Negacyclic (ZMod (t κ)) (d κ)).coeffs ⟨0, hd⟩).val % g ≠ 1 % g := by
    simp only [Negacyclic.coeffs_zero, Pi.zero_apply, ZMod.val_zero, Nat.zero_mod,
      Nat.mod_eq_of_lt hg]
    exact zero_ne_one
  have hzero (s a e : Negacyclic (ZMod (q κ)) (d κ)) :
      (ProbComp.eval (nonCoprimeModGDistinguisher g κ
        (encodeCiphertext (encryptMod (t κ) s a e 0)))) true = 0 := by
    rw [eval_nonCoprimeModG_on_encryptMod hg hgt hgq hd ht_pos κ s a e 0]
    split_ifs <;> simp only [hm0_val, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]
  simp only [distinguishingGame_eq_bind, encodedEnsemble, ciphertextLaw, encryptLaw, pmf_norm,
    PMF.bind_apply, hzero, mul_zero, tsum_zero]

/-- Exact fixed-message advantage of `nonCoprimeModGDistinguisher g` between `1` and `0` when
`1 < g`, `g ∣ t κ`, `g ∣ q κ`, `0 < d κ`, and `0 < t κ`: equals `((g : ℝ≥0) ^ (d κ))⁻¹` for
**every** `secret` and `error` distribution (including uniform secret and uniform error, where
`ModuleLWE` advantage is `0`). -/
theorem advantage_nonCoprimeModGDistinguisher_eq (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (g κ : ℕ) (hg : 1 < g) (hgt : g ∣ t κ) (hgq : g ∣ q κ) (hd : 0 < d κ)
    (ht_pos : 0 < t κ) :
    Game.advantage
        (distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
          (fun k => polyLaw (error k)) (fun _ => 1) κ) (nonCoprimeModGDistinguisher g κ))
        (distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
          (fun k => polyLaw (error k)) (fun _ => 0) κ) (nonCoprimeModGDistinguisher g κ)) =
      ((g : ℝ≥0) ^ (d κ))⁻¹ := by
  have hp1 := prob_nonCoprimeModG_one d q t secret error g κ hg hgt hgq hd ht_pos
  have hp0 := prob_nonCoprimeModG_zero d q t secret error g κ hg hgt hgq hd ht_pos
  rw [Game.advantage_eq_tsub_of_le (by simp only [Game.succProbability, hp1, hp0]; exact bot_le)]
  simp only [Game.succProbability, hp1, hp0, ENNReal.toNNReal_zero, tsub_zero]
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_pow, ← ENNReal.coe_inv
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (lt_trans zero_lt_one hg).ne')), ENNReal.toNNReal_coe]

/-- Single `κ`- and `ε`-independent polynomial `ControlProfile` refuting finite-control BGV
indistinguishability whenever `1 < g` divides both `t κ` and `q κ` (`0 < d κ`, `0 < t κ`, and
`ε κ B < ((g : ℝ≥0) ^ (d κ))⁻¹`), even when `secret` and `error` are uniform. -/
theorem not_bgvControlWithin_of_nonCoprime (g : ℕ) (hg : 1 < g) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
        (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
        (κ : ℕ), g ∣ t κ → g ∣ q κ → 0 < d κ → 0 < t κ →
        ∀ {ε : ℕ → ControlProfile → ℝ≥0}, ε κ B < ((g : ℝ≥0) ^ (d κ))⁻¹ →
          ¬ Game.IndistinguishableWithin
            (fun W k => distinguishingGame (encodedEnsemble d q t (fun j => polyLaw (secret j))
              (fun j => polyLaw (error j)) (fun _ => 1) k) (W k))
            (fun W k => distinguishingGame (encodedEnsemble d q t (fun j => polyLaw (secret j))
              (fun j => polyLaw (error j)) (fun _ => 0) k) (W k))
            WithinDistinguisherControl ε := by
  obtain ⟨B, hB, hw⟩ :=
    exists_withinControlProfile_of_isPPTOn (isPPT_nonCoprimeModGDistinguisher g).on
  exact ⟨B, hB, fun d q t _ secret error κ hgt hgq hd ht_pos ε hε =>
    Game.IndistinguishableWithin.not_of_lt κ B (nonCoprimeModGDistinguisher g) (hw κ)
      (hε.trans_eq
        (advantage_nonCoprimeModGDistinguisher_eq d q t secret error g κ hg hgt hgq hd
          ht_pos).symm)⟩

/-- Asymptotic BGV fixed-message indistinguishability fails for constant non-coprime `(d, t, q)`
with `1 < g`, `g ∣ t`, `g ∣ q`, `0 < t`, even under uniform secret and uniform error. -/
theorem not_fixedMessage_of_nonCoprime (d q t g : ℕ) [NeZero q]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin d → ZMod q))
    (hg : 1 < g) (hgt : g ∣ t) (hgq : g ∣ q) (hd : 0 < d) (ht_pos : 0 < t) :
    ¬ ComputationallyIndistinguishable
      (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t)
        (fun k => polyLaw (secret k)) (fun k => polyLaw (error k)) (fun _ => 1))
      (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t)
        (fun k => polyLaw (secret k)) (fun k => polyLaw (error k)) (fun _ => 0)) := by
  intro hci
  have hneg := hci (nonCoprimeModGDistinguisher g) (isPPT_nonCoprimeModGDistinguisher g)
  have hpos : (0 : ℝ≥0) < ((g : ℝ≥0) ^ d)⁻¹ := by positivity
  refine not_negligible_const hpos.ne' (hneg.congr fun κ => ?_)
  dsimp only
  exact advantage_nonCoprimeModGDistinguisher_eq (fun _ => d) (fun _ => q) (fun _ => t)
    secret error g κ hg hgt hgq hd ht_pos

private theorem polyLaw_pure_zero {d q : ℕ} :
    polyLaw (PMF.pure (0 : Fin 1 → Fin d → ZMod q)) = PMF.pure 0 := by
  simp only [polyLaw, PMF.pure_map]; rfl

/-- Exact fixed-message advantage of `zeroTargetDistinguisher` on BGV with zero secret and zero
noise between `0` and `1` when `0 < d κ`, `2 ≤ t κ`, `2 ≤ q κ`: equals `1` (even when
`Nat.Coprime (t κ) (q κ)`). -/
theorem advantage_bgv_zeroTargetDistinguisher (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (κ : ℕ) (hd : 0 < d κ) (ht : 2 ≤ t κ) (hq : 2 ≤ q κ) :
    Game.advantage
        (distinguishingGame (encodedEnsemble d q t (fun _ => polyLaw (PMF.pure 0))
          (fun _ => polyLaw (PMF.pure 0)) (fun _ => 0) κ) (zeroTargetDistinguisher κ))
        (distinguishingGame (encodedEnsemble d q t (fun _ => polyLaw (PMF.pure 0))
          (fun _ => polyLaw (PMF.pure 0)) (fun _ => 1) κ) (zeroTargetDistinguisher κ)) = 1 := by
  have : NeZero (t κ) := ⟨by omega⟩
  have hp0 :
      (distinguishingGame (encodedEnsemble d q t (fun _ => polyLaw (PMF.pure 0))
          (fun _ => polyLaw (PMF.pure 0)) (fun _ => 0) κ)
        (zeroTargetDistinguisher κ)) true = 1 := by
    simp only [distinguishingGame_eq_bind, encodedEnsemble, ciphertextLaw, encryptLaw,
      polyLaw_pure_zero, pmf_norm, ProbComp.eval_pure, zeroTargetDistinguisher,
      encodeCiphertext_headD_eq hd, encryptMod, mul_zero, smul_zero, add_zero,
      centerLiftPoly_zero_eq, map_zero, Negacyclic.coeffs_zero, Pi.zero_apply, ZMod.val_zero,
      decide_true, PMF.bind_const, PMF.pure_apply_self]
  have hp1 :
      (distinguishingGame (encodedEnsemble d q t (fun _ => polyLaw (PMF.pure 0))
          (fun _ => polyLaw (PMF.pure 0)) (fun _ => 1) κ)
        (zeroTargetDistinguisher κ)) true = 0 := by
    have hq_val := castPoly_centerLiftPoly_one_coeff_zero_val (d := d κ) hd ht hq
    simp only [distinguishingGame_eq_bind, encodedEnsemble, ciphertextLaw, encryptLaw,
      polyLaw_pure_zero, pmf_norm, ProbComp.eval_pure, zeroTargetDistinguisher,
      encodeCiphertext_headD_eq hd, encryptMod, mul_zero, smul_zero, add_zero, zero_add, hq_val,
      one_ne_zero, decide_false, PMF.bind_const, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]
  rw [Game.advantage_eq_tsub_of_le (by simp only [Game.succProbability, hp0, hp1]; exact bot_le)]
  simp only [Game.succProbability, hp0, hp1, ENNReal.toNNReal_one, ENNReal.toNNReal_zero, tsub_zero]

/-- Single `κ`- and `ε`-independent polynomial `ControlProfile` refuting finite-control BGV
indistinguishability under zero secret and zero error whenever `0 < d κ`, `2 ≤ t κ`, `2 ≤ q κ`,
and `ε κ B < 1`. -/
theorem not_bgvControlWithin_zeroSecretError :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)] (κ : ℕ), 0 < d κ → 2 ≤ t κ → 2 ≤ q κ →
        ∀ {ε : ℕ → ControlProfile → ℝ≥0}, ε κ B < 1 →
          ¬ Game.IndistinguishableWithin
            (fun W k => distinguishingGame (encodedEnsemble d q t (fun _ => polyLaw (PMF.pure 0))
              (fun _ => polyLaw (PMF.pure 0)) (fun _ => 0) k) (W k))
            (fun W k => distinguishingGame (encodedEnsemble d q t (fun _ => polyLaw (PMF.pure 0))
              (fun _ => polyLaw (PMF.pure 0)) (fun _ => 1) k) (W k))
            WithinDistinguisherControl ε := by
  obtain ⟨B, hB, hw⟩ :=
    exists_withinControlProfile_of_isPPTOn isPPT_zeroTargetDistinguisher.on
  exact ⟨B, hB, fun d q t _ κ hd ht hq ε hε =>
    Game.IndistinguishableWithin.not_of_lt κ B zeroTargetDistinguisher (hw κ)
      (hε.trans_eq (advantage_bgv_zeroTargetDistinguisher d q t κ hd ht hq).symm)⟩

/-- Distinguisher checking `A` column `0` equals `0` and `b[0][0] = 0`, achieving exact
single-ciphertext advantage `((q κ : ℝ≥0) ^ (d κ))⁻¹` against noiseless BGV even under a uniform
secret (a concrete lower bound that is negligible for growing `d, q` and constant-bounded for fixed
`d, q`). -/
def maskAndBodyZeroDistinguisher : Distinguisher := fun _ word =>
  let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word
  let rows := (Decoder.list (Decoder.list Decoder.nat)).decode p.1
  pure ((rows.all fun row => decide (row.headD 0 = 0)) && decide (p.2.headD 0 = 0))

/-- `maskAndBodyZeroDistinguisher` runs in uniform strict polynomial time. -/
theorem isPPT_maskAndBodyZeroDistinguisher : IsPPT encBool maskAndBodyZeroDistinguisher :=
  isPPT_colHeadPred
    (rowPred := fun n : ℕ => decide (n = 0))
    (headPred := fun n : ℕ => decide (n = 0))
    (by polytime) (by polytime)

private theorem eval_maskAllZero_eq {d q t : ℕ} (hd : 0 < d)
    (s a e : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d) :
    (((Decoder.list (Decoder.list Decoder.nat)).decode
        ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
          (encodeCiphertext (encryptMod t s a e m))).1).all fun row =>
            decide (row.headD 0 = 0)) =
      decide (a = 0) := by
  rw [allRowsHeadPred_encodeCiphertext hd (encryptMod t s a e m) (fun v => decide (v = 0)),
    Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  simp only [decide_eq_true_eq]
  exact ⟨fun h => Negacyclic.ext (funext fun i => by
      rw [Negacyclic.coeffs_zero, Pi.zero_apply, ← ZMod.val_eq_zero]; exact h i),
    fun h i => by
      subst h; simp only [encryptMod, Negacyclic.coeffs_zero, Pi.zero_apply, ZMod.val_zero]⟩

private theorem eval_maskAndBodyZero_on_zero {d q t : ℕ} (hd : 0 < d) (κ : ℕ)
    (s a : Negacyclic (ZMod q) d) :
    ProbComp.eval (maskAndBodyZeroDistinguisher κ
        (encodeCiphertext (encryptMod t s a 0 (0 : Negacyclic (ZMod t) d)))) =
      if a = 0 then PMF.pure true else PMF.pure false := by
  simp only [maskAndBodyZeroDistinguisher, ProbComp.eval_pure, encodeCiphertext_headD_eq hd]
  rw [eval_maskAllZero_eq hd s a 0 0]
  split_ifs with ha
  · subst ha
    simp only [decide_true, Bool.true_and, encryptMod, zero_mul, smul_zero, add_zero,
      centerLiftPoly_zero_eq, map_zero, Negacyclic.coeffs_zero, Pi.zero_apply, ZMod.val_zero]
  · simp only [decide_eq_false ha, Bool.false_and]

private theorem eval_maskAndBodyZero_on_one {d q t : ℕ} (hd : 0 < d)
    (ht : 2 ≤ t) (hq : 2 ≤ q) (κ : ℕ) (s a : Negacyclic (ZMod q) d) :
    (ProbComp.eval (maskAndBodyZeroDistinguisher κ
        (encodeCiphertext (encryptMod t s a 0 (1 : Negacyclic (ZMod t) d))))) true = 0 := by
  have hq_val := castPoly_centerLiftPoly_one_coeff_zero_val (d := d) hd ht hq
  simp only [maskAndBodyZeroDistinguisher, ProbComp.eval_pure, encodeCiphertext_headD_eq hd]
  rw [eval_maskAllZero_eq hd s a 0 1]
  by_cases ha : a = 0
  · subst ha
    simp only [decide_true, Bool.true_and, encryptMod, zero_mul, smul_zero, add_zero, zero_add,
      hq_val, one_ne_zero, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]
  · simp only [decide_eq_false ha, Bool.false_and, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]

private theorem prob_maskAndBodyZero_zero (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))) (κ : ℕ) (hd : 0 < d κ) :
    (distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
        (fun _ => polyLaw (PMF.pure 0)) (fun _ => 0) κ)
      (maskAndBodyZeroDistinguisher κ)) true = ((q κ : ℝ≥0∞) ^ (d κ))⁻¹ := by
  have hsingle (s : Negacyclic (ZMod (q κ)) (d κ)) :
      ((PMF.uniformOfFintype (Negacyclic (ZMod (q κ)) (d κ))).bind fun a =>
        ProbComp.eval (maskAndBodyZeroDistinguisher κ
          (encodeCiphertext (encryptMod (t κ) s a 0 0)))) true = ((q κ : ℝ≥0∞) ^ (d κ))⁻¹ := by
    rw [PMF.bind_apply, tsum_eq_single (0 : Negacyclic (ZMod (q κ)) (d κ))]
    · rw [eval_maskAndBodyZero_on_zero hd κ s 0]
      simp only [↓reduceIte, PMF.pure_apply_self, mul_one,
        PMF.uniformOfFintype_apply, Fintype.card_congr Negacyclic.coeffsEquiv, Fintype.card_fun,
        Fintype.card_fin, ZMod.card, Nat.cast_pow]
    · intro a ha
      rw [eval_maskAndBodyZero_on_zero hd κ s a]
      simp only [ha, ↓reduceIte, PMF.pure_apply, Bool.true_eq_false, mul_zero]
  simp only [distinguishingGame_eq_bind, encodedEnsemble, ciphertextLaw, encryptLaw,
    polyLaw_pure_zero, pmf_norm, PMF.bind_apply, hsingle, ENNReal.tsum_mul_right, PMF.tsum_coe,
    one_mul]

private theorem prob_maskAndBodyZero_one (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (κ : ℕ) (hd : 0 < d κ) (ht : 2 ≤ t κ) (hq : 2 ≤ q κ) :
    (distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
        (fun _ => polyLaw (PMF.pure 0)) (fun _ => 1) κ)
      (maskAndBodyZeroDistinguisher κ)) true = 0 := by
  simp only [distinguishingGame_eq_bind, encodedEnsemble, ciphertextLaw, encryptLaw,
    polyLaw_pure_zero, pmf_norm, PMF.bind_apply, eval_maskAndBodyZero_on_one hd ht hq, mul_zero,
    tsum_zero]

/-- Exact advantage of `maskAndBodyZeroDistinguisher` against noiseless BGV (`error = PMF.pure 0`)
for **arbitrary** secret distribution (including uniform secret): equals `((q κ : ℝ≥0) ^ (d κ))⁻¹`.
-/
theorem advantage_bgv_zeroNoise_maskAndBodyZero (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (κ : ℕ) (hd : 0 < d κ) (ht : 2 ≤ t κ) (hq : 2 ≤ q κ) :
    Game.advantage
        (distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
          (fun _ => polyLaw (PMF.pure 0)) (fun _ => 0) κ) (maskAndBodyZeroDistinguisher κ))
        (distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
          (fun _ => polyLaw (PMF.pure 0)) (fun _ => 1) κ) (maskAndBodyZeroDistinguisher κ)) =
      ((q κ : ℝ≥0) ^ (d κ))⁻¹ := by
  have hp0 := prob_maskAndBodyZero_zero d q t secret κ hd
  have hp1 := prob_maskAndBodyZero_one d q t secret κ hd ht hq
  rw [Game.advantage_eq_tsub_of_le (by simp only [Game.succProbability, hp0, hp1]; exact bot_le)]
  simp only [Game.succProbability, hp0, hp1, ENNReal.toNNReal_zero, tsub_zero]
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_pow,
    ← ENNReal.coe_inv (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne (q κ)))),
    ENNReal.toNNReal_coe]

/-- Single `κ`- and `ε`-independent polynomial `ControlProfile` refuting finite-control BGV
indistinguishability without error noise whenever `0 < d κ`, `2 ≤ t κ`, `2 ≤ q κ`, and
`ε κ B < ((q κ : ℝ≥0) ^ (d κ))⁻¹`, even for uniform secret `secret`. -/
theorem not_bgvControlWithin_zeroNoise :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
        (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
        (κ : ℕ), 0 < d κ → 2 ≤ t κ → 2 ≤ q κ →
        ∀ {ε : ℕ → ControlProfile → ℝ≥0}, ε κ B < ((q κ : ℝ≥0) ^ (d κ))⁻¹ →
          ¬ Game.IndistinguishableWithin
            (fun W k => distinguishingGame (encodedEnsemble d q t (fun j => polyLaw (secret j))
              (fun _ => polyLaw (PMF.pure 0)) (fun _ => 0) k) (W k))
            (fun W k => distinguishingGame (encodedEnsemble d q t (fun j => polyLaw (secret j))
              (fun _ => polyLaw (PMF.pure 0)) (fun _ => 1) k) (W k))
            WithinDistinguisherControl ε := by
  obtain ⟨B, hB, hw⟩ :=
    exists_withinControlProfile_of_isPPTOn isPPT_maskAndBodyZeroDistinguisher.on
  exact ⟨B, hB, fun d q t _ secret κ hd ht hq ε hε =>
    Game.IndistinguishableWithin.not_of_lt κ B maskAndBodyZeroDistinguisher (hw κ)
      (hε.trans_eq (advantage_bgv_zeroNoise_maskAndBodyZero d q t secret κ hd ht hq).symm)⟩

end Cslib.Crypto.RLWE.BGV
