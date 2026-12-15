/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.RLWE.InspiRING

import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.Subsingleton
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Finite-control concrete security for InspiRING ring packing

Lifts the asymptotic security reductions in
`CslibFrontier.Crypto.Computational.RLWE.InspiRING` to explicit finite-control
`(tapes, states, steps, ε)` concrete `Game.IndistinguishableWithin` bounds over
`WithinDistinguisherControl`, proves concrete-to-asymptotic recovery of
`ComputationallyIndistinguishable` for both `(kb, queries)` pseudorandomness and fixed-query
indistinguishability, and certifies trivial-modulus (`q = 1`) exact zero-advantage as well as
uniform finite-control zero-noise refutations.

The finite-control reduction from rank-1 Module-LWE reuses
`Cslib.Probability.ControlTime.exists_withinControlProfile_samplePrepare` with
`sampleApproxKeyBundleWord` and `closeTo_exact_approxKeyBundleWord` so it handles arbitrary nonzero
binary modulus families `q κ` (including odd moduli) without assuming caller-supplied reduction
witnesses (`#4088`, `#5285`).

## Scope

* Inherits the fixed-query, non-adaptive preselected-plaintext scope of
  `CslibFrontier.Crypto.Computational.RLWE.InspiRING`: no full PIR protocol, adaptive chosen-query
  security, or sampled-noise decryption failure bounds.
* Word-level finite-control Module-LWE hypotheses use `Cslib.Crypto.WithinDistinguisherControl` on
  `(ModuleLWE.realEnsemble, ModuleLWE.uniformEnsemble)` (matching
  `Cslib.Crypto.DecisionModuleLWEWith.encoded`).

## Main definitions

* `Cslib.Crypto.RLWE.InspiRING.inspiRINGKeyBundleSlack`: statistical sampling slack
  `8 * ℓ * 2 ^ m / 2 ^ κ` from approximate uniform key-bundle sampling.
* `Cslib.Crypto.RLWE.InspiRING.firstKsk5BodyZeroDist`: uniform strict-PPT distinguisher inspecting
  the first `ksk5` body coefficient.

## Main results

* `Cslib.Crypto.RLWE.InspiRING.clientView_controlWithin_hybrid`,
  `Cslib.Crypto.RLWE.InspiRING.hybridView_controlWithin_uniform`,
  `Cslib.Crypto.RLWE.InspiRING.keyBundle_and_queries_controlWithin`,
  `Cslib.Crypto.RLWE.InspiRING.fixedQueries_controlWithin`: finite-control concrete
  `Game.IndistinguishableWithin` bounds for key-decoupling, hybrid-to-uniform Module-LWE,
  `(kb, queries)` pseudorandomness, and fixed-query indistinguishability.
* `Cslib.Crypto.RLWE.InspiRING.clientView_indistinguishable_hybrid_of_controlWithin`,
  `Cslib.Crypto.RLWE.InspiRING.hybridView_indistinguishable_uniform_of_controlWithin`,
  `Cslib.Crypto.RLWE.InspiRING.keyBundle_and_queries_indistinguishable_of_controlWithin`,
  `Cslib.Crypto.RLWE.InspiRING.fixedQueries_indistinguishable_of_controlWithin`: asymptotic
  recovery of `ComputationallyIndistinguishable`.
* `Cslib.Crypto.RLWE.InspiRING.clientView_trivialModulus_indistinguishableWithin`: exact
  zero-advantage concrete indistinguishability at degenerate modulus `q κ = 1`.
* `Cslib.Crypto.RLWE.InspiRING.isPPT_firstKsk5BodyZeroDist`,
  `Cslib.Crypto.RLWE.InspiRING.advantage_circularZeroNoise_firstKsk5BodyZeroDist`,
  `Cslib.Crypto.RLWE.InspiRING.exists_withinDistinguisherControl_circularZeroNoise`,
  `Cslib.Crypto.RLWE.InspiRING.exists_withinDistinguisherControl_clientViewZeroNoise`,
  `Cslib.Crypto.RLWE.InspiRING.exists_withinDistinguisherControl_fixedQueries_zeroNoise`: uniform
  finite-control zero-noise sharpness and `Game.IndistinguishableWithin` refutation witnesses.

## References

* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*][AkhavanMahdaviPatelSeoYeo2026], IEEE S&P 2026.
* [H. Chen, W. Dai, M. Kim, and Y. Song, *Efficient Homomorphic Conversion Between (Ring) LWE
  Ciphertexts*][ChenDaiKimSong2021], ACNS 2021.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [D. Boneh, S. Halevi, M. Hamburg, and R. Ostrovsky, *Circular-Secure Encryption from Decision
  Diffie-Hellman*][BonehHaleviHamburgOstrovsky2008], CRYPTO 2008.
-/

public section

namespace Cslib.Crypto.RLWE.InspiRING

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Probability Probability.ControlTime Turing.MultiTapeTM
open scoped _root_.Matrix ENNReal NNReal

/-! ### Statistical Key-Bundle Sampling Slack and Finite-Control Concrete Bounds -/

/-- Two-hop statistical sampling slack `(8 * ℓ * 2 ^ m : ℕ) / 2 ^ κ` incurred by replacing the
exact uniform `KeyBundle` distribution in `hybridViewEnsemble` and `uniformViewEnsemble` with
`sampleApproxKeyBundleWord`. -/
@[expose] noncomputable def inspiRINGKeyBundleSlack (m ℓ κ : ℕ) : ℝ≥0 :=
  ((8 * ℓ * 2 ^ m : ℕ) : ℝ≥0) / 2 ^ κ

/-- **Finite-control key-decoupling concrete bound**: fixed reduction overheads
`(kC, sC, cC, dC)` lift any `WithinDistinguisherControl` bound `εCirc` on
`(circularRealEnsemble, circularHybridEnsemble)` to `(clientViewEnsemble, hybridViewEnsemble)` at
profile `prepareControlProfile kC sC cC dC B`. -/
theorem clientView_controlWithin_hybrid
    {m Q q b ℓ : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ))}
    {kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ))}
    {queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ))}
    {msg : (κ : ℕ) → Fin (Q κ) → ZMod (q κ)}
    {εCirc : ℕ → ControlProfile → ℝ≥0}
    (hCirc : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (circularRealEnsemble m Q q b ℓ secret kskError queryError κ)
        (W κ))
      (fun W κ => distinguishingGame (circularHybridEnsemble m Q q ℓ secret queryError κ) (W κ))
      WithinDistinguisherControl εCirc)
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hmsg : ComputableInPolyTime (fun κ => msgCoeffs (msg κ)) encUnary (encList encNat)) :
    ∃ kC sC cC dC : ℕ, 1 ≤ cC ∧ 1 ≤ dC ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (clientViewEnsemble m Q q b ℓ secret kskError queryError msg κ) (W κ))
        (fun W κ => distinguishingGame
          (hybridViewEnsemble m Q q ℓ secret queryError msg κ) (W κ))
        WithinDistinguisherControl
        fun κ B => εCirc κ (prepareControlProfile kC sC cC dC B) := by
  have hpostBase := @computableInPolyTime_extractClientViewWord Q (fun κ => 2 ^ m κ) q
    (fun κ => msgCoeffs (msg κ)) hQ hd hq hmsg
  obtain ⟨kC, sC, cC, dC, hcC, hdC, hwrap, -⟩ := exists_withinDistinguisherControl_map hpostBase
  refine ⟨kC, sC, cC, dC, hcC, hdC, fun κ B W hW => ?_⟩
  let W' : Distinguisher := fun j word =>
    W j (extractClientViewWord (Q j) (2 ^ m j) (q j) (msgCoeffs (msg j)) word)
  have hmap_game (μ : PMF (List Bool)) :
      distinguishingGame
        (μ.map (extractClientViewWord (Q κ) (2 ^ m κ) (q κ) (msgCoeffs (msg κ)))) (W κ) =
      distinguishingGame μ (W' κ) := by
    rw [distinguishingGame_eq_bind, distinguishingGame_eq_bind]
    simp only [Bind.bind, PMF.bind_map, Function.comp_def, W']
  dsimp only
  rw [← circularRealEnsemble_map_extractClientViewWord m Q q b ℓ secret kskError queryError msg κ,
    ← circularHybridEnsemble_map_extractClientViewWord m Q q ℓ secret queryError msg κ,
    hmap_game, hmap_game]
  exact hCirc κ (prepareControlProfile kC sC cC dC B) W' (hwrap κ B W hW)

/-- **Finite-control rank-1 Module-LWE concrete bound**: fixed reduction overheads
`(kS, sS, cS, dS)` lift any `WithinDistinguisherControl` bound `εMLWE` on rank-1
`(ModuleLWE.realEnsemble, ModuleLWE.uniformEnsemble)` to `(hybridViewEnsemble, uniformViewEnsemble)`
at profile `samplePrepareControlProfile kS sS cS dS B` with statistical sampling slack
`inspiRINGKeyBundleSlack (m κ) (ℓ κ) κ`. -/
theorem hybridView_controlWithin_uniform
    {m Q q ℓ : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ))}
    {queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ))}
    {msg : (κ : ℕ) → Fin (Q κ) → ZMod (q κ)}
    {εMLWE : ℕ → ControlProfile → ℝ≥0}
    (hMLWE : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (ModuleLWE.realEnsemble Q (fun _ => 1) (fun κ => 2 ^ m κ) q secret queryError κ) (W κ))
      (fun W κ => distinguishingGame
        (ModuleLWE.uniformEnsemble Q (fun _ => 1) (fun κ => 2 ^ m κ) q κ) (W κ))
      WithinDistinguisherControl εMLWE)
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hmsg : ComputableInPolyTime (fun κ => msgCoeffs (msg κ)) encUnary (encList encNat)) :
    ∃ kS sS cS dS : ℕ, 1 ≤ cS ∧ 1 ≤ dS ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (hybridViewEnsemble m Q q ℓ secret queryError msg κ) (W κ))
        (fun W κ => distinguishingGame (uniformViewEnsemble m Q q ℓ κ) (W κ))
        WithinDistinguisherControl
        fun κ B =>
          εMLWE κ (samplePrepareControlProfile kS sS cS dS B) +
            inspiRINGKeyBundleSlack (m κ) (ℓ κ) κ := by
  let extW : ℕ → List Bool → List Bool := fun κ word =>
    extractLWEQueriesWord (Q κ) (2 ^ m κ) (q κ) (msgCoeffs (msg κ)) word
  let samp : ℕ × List Bool → ProbComp (List Bool) := fun x =>
    sampleApproxKeyBundleWord (2 ^ m x.1) (ℓ x.1) (q x.1) x.1
  let prep : (ℕ × List Bool) × List Bool → ℕ × List Bool := fun z =>
    (z.1.1, encProd encBits encBits (z.2, extW z.1.1 z.1.2))
  have hsamp : IsPPTOn (encProd encUnary encBits) encBits samp :=
    (isPPTOn_sampleApproxKeyBundleWord hd hℓ hq).preprocess
      (ComputableInPolyTime.fst encUnary encBits)
  have hextW := @computableInPolyTime_extractLWEQueriesWord Q (fun κ => 2 ^ m κ) q
    (fun κ => msgCoeffs (msg κ)) hQ hd hq hmsg
  have hprep : ComputableInPolyTime prep
      (encProd (encProd encUnary encBits) encBits) (encProd encUnary encBits) := by
    refine ((ComputableInPolyTime.prod ?_ ((ComputableInPolyTime.prod ?_
      (hextW.comp ?_)).of_enc_eq fun _ => rfl))).of_enc_eq fun _ => rfl <;> polytime
  obtain ⟨kS, sS, cS, dS, hcS, hdS, hwrap⟩ := exists_withinControlProfile_samplePrepare hsamp hprep
  refine ⟨kS, sS, cS, dS, hcS, hdS, fun κ B W hW => ?_⟩
  let exactKB := (PMF.uniformOfFintype (KeyBundle (2 ^ m κ) (q κ) (ℓ κ))).map encodeKeyBundle
  let approxKB := ProbComp.eval (sampleApproxKeyBundleWord (2 ^ m κ) (ℓ κ) (q κ) κ)
  let realS := ModuleLWE.realEnsemble Q (fun _ => 1) (fun κ => 2 ^ m κ) q secret queryError κ
  let unifS := ModuleLWE.uniformEnsemble Q (fun _ => 1) (fun κ => 2 ^ m κ) q κ
  let testView (S : PMF (List Bool)) (kbW : List Bool) : Game :=
    S.bind fun sw => ProbComp.eval (W κ (encProd encBits encBits (kbW, extW κ sw)))
  let Wred : Distinguisher := fun j sw => do
    let kbW ← samp (j, sw)
    W (prep ((j, sw), kbW)).1 (prep ((j, sw), kbW)).2
  have hWred : WithinDistinguisherControl κ (samplePrepareControlProfile kS sS cS dS B) Wred :=
    hwrap κ B (fun x => W x.1 x.2) hW
  have hReal : distinguishingGame (hybridViewEnsemble m Q q ℓ secret queryError msg κ) (W κ) =
      exactKB.bind (testView realS) := by
    rw [distinguishingGame_eq_bind, hybridViewEnsemble, hybridBaseLaw, PMF.bind_map]
    simp only [realS, ModuleLWE.realEnsemble, testView, encodeClientView, extW,
      pmf_norm, extractLWEQueriesWord_encodeSample (Nat.two_pow_pos (m κ)).ne']
  have hUnif : distinguishingGame (uniformViewEnsemble m Q q ℓ κ) (W κ) =
      exactKB.bind (testView unifS) := by
    rw [distinguishingGame_eq_bind, uniformViewEnsemble, uniformViewLaw,
      ← PMF.uniformOfFintype_prod,
      ← extractLWEQueries_uniform_eq (Q := Q κ) (q := q κ) (Nat.two_pow_pos (m κ)).ne' (msg κ)]
    simp only [exactKB, unifS, ModuleLWE.uniformEnsemble, testView, encodeClientView, extW,
      pmf_norm, extractLWEQueriesWord_encodeSample (Nat.two_pow_pos (m κ)).ne']
  have hRed (S : PMF (List Bool)) : approxKB.bind (testView S) = distinguishingGame S (Wred κ) := by
    rw [distinguishingGame_eq_bind]
    simp only [approxKB, testView, Wred, samp, prep, ProbComp.eval_bind]
    pmf_swap
  have hclose := closeTo_exact_approxKeyBundleWord (2 ^ m κ) (ℓ κ) (q κ) κ
  have hHop2 : Game.advantage (approxKB.bind (testView realS)) (approxKB.bind (testView unifS)) ≤
      εMLWE κ (samplePrepareControlProfile kS sS cS dS B) := by
    rw [hRed realS, hRed unifS]
    exact hMLWE κ (samplePrepareControlProfile kS sS cS dS B) Wred hWred
  dsimp only
  rw [hReal, hUnif]
  game_trans using [Game.advantage_bind_le_of_closeTo hclose (testView realS), hHop2,
    Game.advantage_bind_le_of_closeTo hclose.symm (testView unifS)]
  simp only [inspiRINGKeyBundleSlack]
  exact le_of_eq (by push_cast; ring)

/-- **Finite-control concrete `(kb, queries)` pseudorandomness bound**: combines
`AutomorphCircularSecure` key-decoupling (`clientView_controlWithin_hybrid`) and rank-1 Module-LWE
(`hybridView_controlWithin_uniform`) into a single `Game.IndistinguishableWithin` bound against
`uniformViewEnsemble`. -/
theorem keyBundle_and_queries_controlWithin
    {m Q q b ℓ : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ))}
    {kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ))}
    {queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ))}
    {msg : (κ : ℕ) → Fin (Q κ) → ZMod (q κ)}
    {εCirc εMLWE : ℕ → ControlProfile → ℝ≥0}
    (hCirc : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (circularRealEnsemble m Q q b ℓ secret kskError queryError κ)
        (W κ))
      (fun W κ => distinguishingGame (circularHybridEnsemble m Q q ℓ secret queryError κ) (W κ))
      WithinDistinguisherControl εCirc)
    (hMLWE : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (ModuleLWE.realEnsemble Q (fun _ => 1) (fun κ => 2 ^ m κ) q secret queryError κ) (W κ))
      (fun W κ => distinguishingGame
        (ModuleLWE.uniformEnsemble Q (fun _ => 1) (fun κ => 2 ^ m κ) q κ) (W κ))
      WithinDistinguisherControl εMLWE)
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hmsg : ComputableInPolyTime (fun κ => msgCoeffs (msg κ)) encUnary (encList encNat)) :
    ∃ kC sC cC dC kS sS cS dS : ℕ, 1 ≤ cC ∧ 1 ≤ dC ∧ 1 ≤ cS ∧ 1 ≤ dS ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (clientViewEnsemble m Q q b ℓ secret kskError queryError msg κ) (W κ))
        (fun W κ => distinguishingGame (uniformViewEnsemble m Q q ℓ κ) (W κ))
        WithinDistinguisherControl
        fun κ B =>
          εCirc κ (prepareControlProfile kC sC cC dC B) +
            (εMLWE κ (samplePrepareControlProfile kS sS cS dS B) +
              inspiRINGKeyBundleSlack (m κ) (ℓ κ) κ) := by
  obtain ⟨kC, sC, cC, dC, hcC, hdC, h1⟩ :=
    clientView_controlWithin_hybrid hCirc hd hQ hq hmsg
  obtain ⟨kS, sS, cS, dS, hcS, hdS, h2⟩ :=
    hybridView_controlWithin_uniform hMLWE hd hQ hℓ hq hmsg
  exact ⟨kC, sC, cC, dC, kS, sS, cS, dS, hcC, hdC, hcS, hdS, h1.trans h2⟩

/-- **Finite-control concrete fixed-query indistinguishability bound**: any two preselected
polynomial-time query plaintext vectors `msg₀, msg₁` induce concretely indistinguishable
`(kb, queries)` views under finite-control `AutomorphCircularSecure` and rank-1 Module-LWE. -/
theorem fixedQueries_controlWithin
    {m Q q b ℓ : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ))}
    {kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ))}
    {queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ))}
    {msg₀ msg₁ : (κ : ℕ) → Fin (Q κ) → ZMod (q κ)}
    {εCirc εMLWE : ℕ → ControlProfile → ℝ≥0}
    (hCirc : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (circularRealEnsemble m Q q b ℓ secret kskError queryError κ)
        (W κ))
      (fun W κ => distinguishingGame (circularHybridEnsemble m Q q ℓ secret queryError κ) (W κ))
      WithinDistinguisherControl εCirc)
    (hMLWE : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (ModuleLWE.realEnsemble Q (fun _ => 1) (fun κ => 2 ^ m κ) q secret queryError κ) (W κ))
      (fun W κ => distinguishingGame
        (ModuleLWE.uniformEnsemble Q (fun _ => 1) (fun κ => 2 ^ m κ) q κ) (W κ))
      WithinDistinguisherControl εMLWE)
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hmsg₀ : ComputableInPolyTime (fun κ => msgCoeffs (msg₀ κ)) encUnary (encList encNat))
    (hmsg₁ : ComputableInPolyTime (fun κ => msgCoeffs (msg₁ κ)) encUnary (encList encNat)) :
    ∃ (kC₀ sC₀ cC₀ dC₀ kS₀ sS₀ cS₀ dS₀ kC₁ sC₁ cC₁ dC₁ kS₁ sS₁ cS₁ dS₁ : ℕ),
      1 ≤ cC₀ ∧ 1 ≤ dC₀ ∧ 1 ≤ cS₀ ∧ 1 ≤ dS₀ ∧ 1 ≤ cC₁ ∧ 1 ≤ dC₁ ∧ 1 ≤ cS₁ ∧ 1 ≤ dS₁ ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (clientViewEnsemble m Q q b ℓ secret kskError queryError msg₀ κ) (W κ))
        (fun W κ => distinguishingGame
          (clientViewEnsemble m Q q b ℓ secret kskError queryError msg₁ κ) (W κ))
        WithinDistinguisherControl
        fun κ B =>
          (εCirc κ (prepareControlProfile kC₀ sC₀ cC₀ dC₀ B) +
            (εMLWE κ (samplePrepareControlProfile kS₀ sS₀ cS₀ dS₀ B) +
              inspiRINGKeyBundleSlack (m κ) (ℓ κ) κ)) +
          (εCirc κ (prepareControlProfile kC₁ sC₁ cC₁ dC₁ B) +
            (εMLWE κ (samplePrepareControlProfile kS₁ sS₁ cS₁ dS₁ B) +
              inspiRINGKeyBundleSlack (m κ) (ℓ κ) κ)) := by
  obtain ⟨kC₀, sC₀, cC₀, dC₀, kS₀, sS₀, cS₀, dS₀, hcC₀, hdC₀, hcS₀, hdS₀, h₀⟩ :=
    keyBundle_and_queries_controlWithin hCirc hMLWE hd hQ hℓ hq hmsg₀
  obtain ⟨kC₁, sC₁, cC₁, dC₁, kS₁, sS₁, cS₁, dS₁, hcC₁, hdC₁, hcS₁, hdS₁, h₁⟩ :=
    keyBundle_and_queries_controlWithin hCirc hMLWE hd hQ hℓ hq hmsg₁
  exact ⟨kC₀, sC₀, cC₀, dC₀, kS₀, sS₀, cS₀, dS₀, kC₁, sC₁, cC₁, dC₁, kS₁, sS₁, cS₁, dS₁,
    hcC₀, hdC₀, hcS₀, hdS₀, hcC₁, hdC₁, hcS₁, hdS₁, h₀.trans h₁.symm⟩

/-! ### Asymptotic Recovery from Finite-Control Bounds -/

/-- Recover asymptotic `ComputationallyIndistinguishable` for the key-decoupling step from
negligible finite-control `WithinDistinguisherControl` bounds. -/
theorem clientView_indistinguishable_hybrid_of_controlWithin
    {m Q q b ℓ : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ))}
    {kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ))}
    {queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ))}
    {msg : (κ : ℕ) → Fin (Q κ) → ZMod (q κ)}
    {εCirc : ℕ → ControlProfile → ℝ≥0}
    (hCirc : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (circularRealEnsemble m Q q b ℓ secret kskError queryError κ)
        (W κ))
      (fun W κ => distinguishingGame (circularHybridEnsemble m Q q ℓ secret queryError κ) (W κ))
      WithinDistinguisherControl εCirc)
    (hnegCirc : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => εCirc κ B)
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hmsg : ComputableInPolyTime (fun κ => msgCoeffs (msg κ)) encUnary (encList encNat)) :
    ComputationallyIndistinguishable
      (clientViewEnsemble m Q q b ℓ secret kskError queryError msg)
      (hybridViewEnsemble m Q q ℓ secret queryError msg) := by
  obtain ⟨kC, sC, cC, dC, -, -, hconc⟩ :=
    clientView_controlWithin_hybrid hCirc hd hQ hq hmsg
  exact indistinguishable_of_controlWithin hconc fun B hB =>
    hnegCirc _ (polynomiallyBounded_prepareSteps hB)

/-- Recover asymptotic `ComputationallyIndistinguishable` for the Module-LWE hybrid-to-uniform
step from negligible finite-control rank-1 Module-LWE bounds. -/
theorem hybridView_indistinguishable_uniform_of_controlWithin
    {m Q q ℓ : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ))}
    {queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ))}
    {msg : (κ : ℕ) → Fin (Q κ) → ZMod (q κ)}
    {εMLWE : ℕ → ControlProfile → ℝ≥0}
    (hMLWE : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (ModuleLWE.realEnsemble Q (fun _ => 1) (fun κ => 2 ^ m κ) q secret queryError κ) (W κ))
      (fun W κ => distinguishingGame
        (ModuleLWE.uniformEnsemble Q (fun _ => 1) (fun κ => 2 ^ m κ) q κ) (W κ))
      WithinDistinguisherControl εMLWE)
    (hnegMLWE : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => εMLWE κ B)
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hmsg : ComputableInPolyTime (fun κ => msgCoeffs (msg κ)) encUnary (encList encNat)) :
    ComputationallyIndistinguishable
      (hybridViewEnsemble m Q q ℓ secret queryError msg)
      (uniformViewEnsemble m Q q ℓ) := by
  obtain ⟨kS, sS, cS, dS, -, -, hconc⟩ :=
    hybridView_controlWithin_uniform hMLWE hd hQ hℓ hq hmsg
  have hslack : Negligible fun κ => inspiRINGKeyBundleSlack (m κ) (ℓ κ) κ := by
    dsimp only [inspiRINGKeyBundleSlack]
    negligible
  exact indistinguishable_of_controlWithin hconc fun B hB =>
    (hnegMLWE _ (polynomiallyBounded_samplePrepareSteps hB)).add hslack

/-- Recover asymptotic `(kb, queries)` pseudorandomness (`ComputationallyIndistinguishable`) from
negligible finite-control `AutomorphCircularSecure` and rank-1 Module-LWE bounds. -/
theorem keyBundle_and_queries_indistinguishable_of_controlWithin
    {m Q q b ℓ : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ))}
    {kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ))}
    {queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ))}
    {msg : (κ : ℕ) → Fin (Q κ) → ZMod (q κ)}
    {εCirc εMLWE : ℕ → ControlProfile → ℝ≥0}
    (hCirc : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (circularRealEnsemble m Q q b ℓ secret kskError queryError κ)
        (W κ))
      (fun W κ => distinguishingGame (circularHybridEnsemble m Q q ℓ secret queryError κ) (W κ))
      WithinDistinguisherControl εCirc)
    (hnegCirc : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => εCirc κ B)
    (hMLWE : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (ModuleLWE.realEnsemble Q (fun _ => 1) (fun κ => 2 ^ m κ) q secret queryError κ) (W κ))
      (fun W κ => distinguishingGame
        (ModuleLWE.uniformEnsemble Q (fun _ => 1) (fun κ => 2 ^ m κ) q κ) (W κ))
      WithinDistinguisherControl εMLWE)
    (hnegMLWE : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => εMLWE κ B)
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hmsg : ComputableInPolyTime (fun κ => msgCoeffs (msg κ)) encUnary (encList encNat)) :
    ComputationallyIndistinguishable
      (clientViewEnsemble m Q q b ℓ secret kskError queryError msg)
      (uniformViewEnsemble m Q q ℓ) :=
  (clientView_indistinguishable_hybrid_of_controlWithin hCirc hnegCirc hd hQ hq hmsg).trans
    (hybridView_indistinguishable_uniform_of_controlWithin hMLWE hnegMLWE hd hQ hℓ hq hmsg)

/-- Recover asymptotic fixed-query indistinguishability (`ComputationallyIndistinguishable`) from
negligible finite-control `AutomorphCircularSecure` and rank-1 Module-LWE bounds. -/
theorem fixedQueries_indistinguishable_of_controlWithin
    {m Q q b ℓ : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ))}
    {kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ))}
    {queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ))}
    {msg₀ msg₁ : (κ : ℕ) → Fin (Q κ) → ZMod (q κ)}
    {εCirc εMLWE : ℕ → ControlProfile → ℝ≥0}
    (hCirc : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (circularRealEnsemble m Q q b ℓ secret kskError queryError κ)
        (W κ))
      (fun W κ => distinguishingGame (circularHybridEnsemble m Q q ℓ secret queryError κ) (W κ))
      WithinDistinguisherControl εCirc)
    (hnegCirc : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => εCirc κ B)
    (hMLWE : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (ModuleLWE.realEnsemble Q (fun _ => 1) (fun κ => 2 ^ m κ) q secret queryError κ) (W κ))
      (fun W κ => distinguishingGame
        (ModuleLWE.uniformEnsemble Q (fun _ => 1) (fun κ => 2 ^ m κ) q κ) (W κ))
      WithinDistinguisherControl εMLWE)
    (hnegMLWE : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => εMLWE κ B)
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hmsg₀ : ComputableInPolyTime (fun κ => msgCoeffs (msg₀ κ)) encUnary (encList encNat))
    (hmsg₁ : ComputableInPolyTime (fun κ => msgCoeffs (msg₁ κ)) encUnary (encList encNat)) :
    ComputationallyIndistinguishable
      (clientViewEnsemble m Q q b ℓ secret kskError queryError msg₀)
      (clientViewEnsemble m Q q b ℓ secret kskError queryError msg₁) :=
  (keyBundle_and_queries_indistinguishable_of_controlWithin hCirc hnegCirc hMLWE hnegMLWE hd hQ hℓ
      hq hmsg₀).trans
    (keyBundle_and_queries_indistinguishable_of_controlWithin hCirc hnegCirc hMLWE hnegMLWE hd hQ hℓ
      hq hmsg₁).symm

/-! ### Trivial-Modulus Exact Indistinguishability and Zero-Noise Refutations -/

/-- **Trivial modulus (`q κ = 1`) boundary**: when `q κ = 1`, `ZMod 1` is subsingleton, so
`clientViewEnsemble` and `uniformViewEnsemble` coincide identically and are concretely
indistinguishable with exact error `0` over arbitrary `{Resource}` and `Within`. -/
theorem clientView_trivialModulus_indistinguishableWithin
    {Resource : Type*} {Within : ℕ → Resource → Distinguisher → Prop}
    {m Q q b ℓ : ℕ → ℕ} [∀ κ, NeZero (q κ)] (hq1 : ∀ κ, q κ = 1)
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)))
    (kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ)))
    (queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ)))
    (msg : (κ : ℕ) → Fin (Q κ) → ZMod (q κ)) :
    Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (clientViewEnsemble m Q q b ℓ secret kskError queryError msg κ) (W κ))
      (fun W κ => distinguishingGame (uniformViewEnsemble m Q q ℓ κ) (W κ))
      Within (fun _ _ => 0) := by
  intro κ _ W _
  have hsub : Subsingleton
      (KeyBundle (2 ^ m κ) (q κ) (ℓ κ) × LWEQueries (Q κ) (2 ^ m κ) (q κ)) := by
    have hqsub : Subsingleton (ZMod (q κ)) := by
      rw [hq1 κ]
      infer_instance
    refine ⟨fun x y => Prod.ext ?_ ?_⟩
    · apply (keyBundleArrayEquiv (2 ^ m κ) (q κ) (ℓ κ)).injective
      funext k j c i
      exact Subsingleton.elim _ _
    · exact LWEQueries.ext (funext fun _ => funext fun _ => Subsingleton.elim _ _)
        (funext fun _ => Subsingleton.elim _ _)
  have heq : clientViewLaw (b κ) (ℓ κ) (secret κ) (kskError κ) (queryError κ) (msg κ) =
      uniformViewLaw (m κ) (Q κ) (q κ) (ℓ κ) :=
    Probability.PMF.eq_of_subsingleton _ _
  simp only [clientViewEnsemble, uniformViewEnsemble, heq, Game.advantage_self, le_rfl]

/-- Uniform strict-PPT distinguisher on `encodeBase` testing whether the first coefficient of the
first `ksk5` body polynomial vanishes. -/
@[expose] def firstKsk5BodyZeroDist : Distinguisher := fun _ word =>
  let pair := (Decoder.pair Decoder.bits Decoder.bits).decode word
  let arr := (Decoder.list (Decoder.list (Decoder.list (Decoder.list Decoder.nat)))).decode pair.1
  pure (decide ((((arr.headD []).headD []).getD 1 []).headD 0 = 0))

/-- `firstKsk5BodyZeroDist` is uniformly strict PPT (`IsPPT encBool`). -/
theorem isPPT_firstKsk5BodyZeroDist : IsPPT encBool firstKsk5BodyZeroDist := by
  have hdec1 := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
  have hdecArr :=
    (Decoder.list (Decoder.list (Decoder.list (Decoder.list Decoder.nat)))).computableInPolyTime
  have hread : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        let arr :=
          (Decoder.list (Decoder.list (Decoder.list (Decoder.list Decoder.nat)))).decode
            ((Decoder.pair Decoder.bits Decoder.bits).decode p.2).1
        decide ((((arr.headD []).headD []).getD 1 []).headD 0 = 0))
      (encProd encUnary encBits) encBool := by
    polytime
  exact hread.isPPTOn

private theorem firstKsk5BodyZeroDist_decode {m Q q ℓ : ℕ} (hℓ : 0 < ℓ)
    (kb : KeyBundle (2 ^ m) q ℓ)
    (p : Matrix (Fin Q) (Fin 1) (Fin (2 ^ m) → ZMod q) × (Fin Q → Fin (2 ^ m) → ZMod q)) :
    let arr := (Decoder.list (Decoder.list (Decoder.list (Decoder.list Decoder.nat)))).decode
      ((Decoder.pair Decoder.bits Decoder.bits).decode (encodeBase (kb, p))).1
    (((arr.headD []).headD []).getD 1 []).headD 0 =
      (keyBundleArray kb 0 ⟨0, hℓ⟩ 1 ⟨0, Nat.two_pow_pos m⟩).val := by
  dsimp only
  rw [encodeBase, Decoder.decode_enc]
  dsimp only
  rw [encodeKeyBundle, Decoder.decode_enc]
  simp only [List.headD_eq_head?, List.head?_eq_getElem?, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, dite_eq_left (Nat.two_pow_pos m), dite_eq_left hℓ,
    dite_eq_left (by decide : 0 < 2), dite_eq_left (by decide : 1 < 2), Option.getD_some]
  rfl

private theorem eval_coord_uniform_keyBundle {m q ℓ : ℕ} [NeZero q] (hℓ : 0 < ℓ) :
    (PMF.uniformOfFintype (KeyBundle (2 ^ m) q ℓ)).map
        (fun kb => keyBundleArray kb 0 ⟨0, hℓ⟩ 1 ⟨0, Nat.two_pow_pos m⟩) =
      PMF.uniformOfFintype (ZMod q) := by
  have hkb :
      (PMF.uniformOfFintype (KeyBundle (2 ^ m) q ℓ)).map
          (fun kb => keyBundleArray kb 0 ⟨0, hℓ⟩ 1 ⟨0, Nat.two_pow_pos m⟩) =
        (PMF.uniformOfFintype (Fin 2 → Fin ℓ → Fin 2 → Fin (2 ^ m) → ZMod q)).map
          (fun arr => arr 0 ⟨0, hℓ⟩ 1 ⟨0, Nat.two_pow_pos m⟩) := by
    relabel_uniform (keyBundleArrayEquiv (2 ^ m) q ℓ)
  calc (PMF.uniformOfFintype (KeyBundle (2 ^ m) q ℓ)).map
          (fun kb => keyBundleArray kb 0 ⟨0, hℓ⟩ 1 ⟨0, Nat.two_pow_pos m⟩)
      = ((((PMF.uniformOfFintype (Fin 2 → Fin ℓ → Fin 2 → Fin (2 ^ m) → ZMod q)).map
          (fun f => f 0)).map (fun f => f ⟨0, hℓ⟩)).map (fun f => f 1)).map
            (fun f => f ⟨0, Nat.two_pow_pos m⟩) := by
          rw [hkb]
          simp only [PMF.map_comp]
          rfl
    _ = PMF.uniformOfFintype (ZMod q) := by
          rw [PMF.uniformOfFintype_pi_map_eval (0 : Fin 2),
            PMF.uniformOfFintype_pi_map_eval (⟨0, hℓ⟩ : Fin ℓ),
            PMF.uniformOfFintype_pi_map_eval (1 : Fin 2),
            PMF.uniformOfFintype_pi_map_eval (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m))]

private theorem advantage_pure_true_uniform_zmod_zero (q : ℕ) [NeZero q] :
    Game.advantage (PMF.pure true)
      ((PMF.uniformOfFintype (ZMod q)).map fun x => decide (x.val = 0)) =
      1 - (q : ℝ≥0)⁻¹ := by
  have h0 : ((PMF.uniformOfFintype (ZMod q)).map fun x => decide (x.val = 0)) true =
      (q : ℝ≥0∞)⁻¹ := by
    have hfun : (fun x : ZMod q => decide (x.val = 0)) = fun x => decide ((0 : ZMod q) = x) := by
      funext x
      exact decide_eq_decide.mpr
        ⟨fun h => (ZMod.val_injective q (h.trans ZMod.val_zero.symm)).symm,
         fun h => by rw [← h, ZMod.val_zero]⟩
    rw [hfun, ← PMF.bind_pure_comp]
    simpa only [Function.comp_def, ZMod.card] using
      Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true (0 : ZMod q)
  rw [Game.advantage_pure_true_left, Game.failProbability_eq]
  have hs : Game.succProbability ((PMF.uniformOfFintype (ZMod q)).map fun x => decide (x.val = 0)) =
      (q : ℝ≥0)⁻¹ := by
    rw [Game.succProbability_eq_iff_apply_true_eq, h0, ENNReal.coe_inv (Nat.cast_ne_zero.mpr
      (NeZero.ne q)), ENNReal.coe_natCast]
  rw [hs]

/-- **Exact zero-noise key-decoupling distinguishing advantage (`1 - (q κ)⁻¹`)**: under zero
secret and KSK error, `firstKsk5BodyZeroDist` distinguishes `circularRealEnsemble` from
`circularHybridEnsemble` with exact advantage `1 - (q κ)⁻¹` whenever `1 ≤ ℓ κ`. -/
theorem advantage_circularZeroNoise_firstKsk5BodyZeroDist
    {m Q q b ℓ : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ)))
    {κ : ℕ} (hℓ : 1 ≤ ℓ κ) :
    Game.advantage
      (distinguishingGame
        (circularRealEnsemble m Q q b ℓ (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
          queryError κ) (firstKsk5BodyZeroDist κ))
      (distinguishingGame
        (circularHybridEnsemble m Q q ℓ (fun _ => PMF.pure 0) queryError κ)
        (firstKsk5BodyZeroDist κ)) = 1 - (q κ : ℝ≥0)⁻¹ := by
  have hreal :
      distinguishingGame
          (circularRealEnsemble m Q q b ℓ (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
            queryError κ) (firstKsk5BodyZeroDist κ) = PMF.pure true := by
    have h0 : Negacyclic.ofCoeffs ((0 : Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)) 0) = 0 := by
      ext i; rfl
    rw [distinguishingGame_eq_bind]
    unfold circularRealEnsemble realBaseLaw keyBundleLaw kskLaw firstKsk5BodyZeroDist
    simp only [pmf_norm, h0, mul_zero, map_zero, smul_zero, add_zero]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun f hf => ?_
    have hf0 : (f ⟨0, hℓ⟩).2 = 0 := by
      have h0f := (PMF.mem_support_pi_iff _ _).mp hf ⟨0, hℓ⟩
      supp_cases h0f with ⟨_, hfeq⟩
      simp [hfeq]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun kskNeg _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun A _ =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun e _ => ?_
    rw [firstKsk5BodyZeroDist_decode hℓ]
    simp [keyBundleArray, hf0]
  have hhyb :
      distinguishingGame
          (circularHybridEnsemble m Q q ℓ (fun _ => PMF.pure 0) queryError κ)
          (firstKsk5BodyZeroDist κ) =
        (PMF.uniformOfFintype (ZMod (q κ))).map fun x => decide (x.val = 0) := by
    rw [← eval_coord_uniform_keyBundle (m := m κ) (q := q κ) hℓ, PMF.map_comp,
      distinguishingGame_eq_bind]
    unfold circularHybridEnsemble hybridBaseLaw firstKsk5BodyZeroDist
    simp only [pmf_norm, firstKsk5BodyZeroDist_decode hℓ, PMF.bind_const]
    rfl
  rw [hreal, hhyb, advantage_pure_true_uniform_zmod_zero (q κ)]

/-- **Concrete zero-noise key-decoupling refutation**: there is a single polynomially bounded
`ControlProfile` `B` (independent of all scheme parameters and `κ`) witnessing advantage
`1 - (q κ)⁻¹` against `(circularRealEnsemble, circularHybridEnsemble)` under zero secret and KSK
error whenever `1 ≤ ℓ κ`, refuting `Game.IndistinguishableWithin` for any `ε κ B < 1 - (q κ)⁻¹`.
-/
theorem exists_withinDistinguisherControl_circularZeroNoise :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {m Q q b ℓ : ℕ → ℕ} [∀ κ, NeZero (q κ)]
        (queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ)))
        {ε : ℕ → ControlProfile → ℝ≥0} (κ : ℕ), 1 ≤ ℓ κ → ε κ B < 1 - (q κ : ℝ≥0)⁻¹ →
        ¬ Game.IndistinguishableWithin
          (fun W n => distinguishingGame
            (circularRealEnsemble m Q q b ℓ (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
              queryError n) (W n))
          (fun W n => distinguishingGame
            (circularHybridEnsemble m Q q ℓ (fun _ => PMF.pure 0) queryError n) (W n))
          WithinDistinguisherControl ε := by
  obtain ⟨B, hBpoly, hB⟩ := exists_withinControlProfile_of_isPPTOn isPPT_firstKsk5BodyZeroDist
  refine ⟨B, hBpoly, fun {m Q q b ℓ} _ queryError {ε} κ hℓ hε => ?_⟩
  refine Game.IndistinguishableWithin.not_of_lt κ B (fun κ => firstKsk5BodyZeroDist κ) (hB κ) ?_
  rwa [advantage_circularZeroNoise_firstKsk5BodyZeroDist queryError hℓ]

private def firstQueryBodyZeroDist : Distinguisher := fun _ word =>
  let pair := (Decoder.pair Decoder.bits Decoder.bits).decode word
  let qs := (Decoder.pair (Decoder.list (Decoder.list Decoder.nat))
    (Decoder.list Decoder.nat)).decode pair.2
  pure (decide (qs.2.headD 0 = 0))

private theorem isPPT_firstQueryBodyZeroDist : IsPPT encBool firstQueryBodyZeroDist := by
  have hdec1 := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
  have hdec2 := (Decoder.pair (Decoder.list (Decoder.list Decoder.nat))
    (Decoder.list Decoder.nat)).computableInPolyTime
  have hread : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        let qs :=
          (Decoder.pair (Decoder.list (Decoder.list Decoder.nat))
            (Decoder.list Decoder.nat)).decode
            ((Decoder.pair Decoder.bits Decoder.bits).decode p.2).2
        decide (qs.2.headD 0 = 0))
      (encProd encUnary encBits) encBool := by
    polytime
  exact hread.isPPTOn

private theorem firstQueryBodyZeroDist_decode {m Q q ℓ : ℕ} (hQ : 0 < Q)
    (kb : KeyBundle (2 ^ m) q ℓ) (qs : LWEQueries Q (2 ^ m) q) :
    ((Decoder.pair (Decoder.list (Decoder.list Decoder.nat)) (Decoder.list Decoder.nat)).decode
      ((Decoder.pair Decoder.bits Decoder.bits).decode
        (encodeClientView (kb, qs))).2).2.headD 0 =
      (qs.bodies ⟨0, hQ⟩).val := by
  rw [encodeClientView, Decoder.decode_enc]
  dsimp only
  rw [encodeLWEQueries, Decoder.decode_enc]
  simp only [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_ofFn, dite_eq_left hQ,
    Option.getD_some]

private theorem eval_coord_uniform_view {m Q q ℓ : ℕ} [NeZero q] (hQ : 0 < Q) :
    (uniformViewLaw m Q q ℓ).map (fun v => v.2.bodies ⟨0, hQ⟩) =
      PMF.uniformOfFintype (ZMod q) := by
  have hprod :
      (PMF.uniformOfFintype (KeyBundle (2 ^ m) q ℓ × LWEQueries Q (2 ^ m) q)).map
          (fun v => v.2.bodies ⟨0, hQ⟩) =
        (PMF.uniformOfFintype (LWEQueries Q (2 ^ m) q)).map (fun qs => qs.bodies ⟨0, hQ⟩) := by
    rw [← PMF.uniformOfFintype_prod]
    simp only [pmf_norm, PMF.bind_const]
  have hlwe :
      (PMF.uniformOfFintype (LWEQueries Q (2 ^ m) q)).map (fun qs => qs.bodies ⟨0, hQ⟩) =
        (PMF.uniformOfFintype ((Fin Q → Fin (2 ^ m) → ZMod q) × (Fin Q → ZMod q))).map
          (fun p => p.2 ⟨0, hQ⟩) := by
    relabel_uniform (lweQueriesEquiv Q (2 ^ m) q)
  have hsnd :
      (PMF.uniformOfFintype ((Fin Q → Fin (2 ^ m) → ZMod q) × (Fin Q → ZMod q))).map
          (fun p => p.2 ⟨0, hQ⟩) =
        (PMF.uniformOfFintype (Fin Q → ZMod q)).map (fun f => f ⟨0, hQ⟩) := by
    rw [← PMF.uniformOfFintype_prod]
    simp only [pmf_norm, PMF.bind_const]
  rw [uniformViewLaw, hprod, hlwe, hsnd, PMF.uniformOfFintype_pi_map_eval]

private theorem distinguishingGame_clientView_zeroQuery
    (m Q q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ)))
    (msg : (κ : ℕ) → Fin (Q κ) → ZMod (q κ))
    {κ : ℕ} (hQ : 0 < Q κ) :
    distinguishingGame
        (clientViewEnsemble m Q q b ℓ (fun _ => PMF.pure 0) kskError (fun _ => PMF.pure 0)
          msg κ) (firstQueryBodyZeroDist κ) =
      PMF.pure (decide ((msg κ ⟨0, hQ⟩).val = 0)) := by
  rw [distinguishingGame_eq_bind]
  unfold clientViewEnsemble clientViewLaw firstQueryBodyZeroDist
  simp only [pmf_norm, firstQueryBodyZeroDist_decode hQ, encryptLWEQueries, Pi.zero_apply,
    dotProduct_zero, zero_add, PMF.bind_const]

/-- **Concrete zero-noise client-view refutation**: there is a single polynomially bounded
`ControlProfile` `B` (independent of all scheme parameters, `kskError`, and `κ`) witnessing
advantage `1 - (q κ)⁻¹` against `(clientViewEnsemble, uniformViewEnsemble)` at `msg = 0` under
zero secret and query error whenever `1 ≤ Q κ`, refuting `Game.IndistinguishableWithin` for any
`ε κ B < 1 - (q κ)⁻¹`. -/
theorem exists_withinDistinguisherControl_clientViewZeroNoise :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {m Q q b ℓ : ℕ → ℕ} [∀ κ, NeZero (q κ)]
        (kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ)))
        {ε : ℕ → ControlProfile → ℝ≥0} (κ : ℕ), 1 ≤ Q κ → ε κ B < 1 - (q κ : ℝ≥0)⁻¹ →
        ¬ Game.IndistinguishableWithin
          (fun W n => distinguishingGame
            (clientViewEnsemble m Q q b ℓ (fun _ => PMF.pure 0) kskError (fun _ => PMF.pure 0)
              (fun _ _ => 0) n) (W n))
          (fun W n => distinguishingGame (uniformViewEnsemble m Q q ℓ n) (W n))
          WithinDistinguisherControl ε := by
  obtain ⟨B, hBpoly, hB⟩ := exists_withinControlProfile_of_isPPTOn isPPT_firstQueryBodyZeroDist
  refine ⟨B, hBpoly, fun {m Q q b ℓ} _ kskError {ε} κ hQ hε => ?_⟩
  have hreal := distinguishingGame_clientView_zeroQuery m Q q b ℓ kskError (fun _ _ => 0) hQ
  have hreal' :
      distinguishingGame
          (clientViewEnsemble m Q q b ℓ (fun _ => PMF.pure 0) kskError (fun _ => PMF.pure 0)
            (fun _ _ => 0) κ) (firstQueryBodyZeroDist κ) = PMF.pure true := by
    simpa using hreal
  have hunif :
      distinguishingGame (uniformViewEnsemble m Q q ℓ κ) (firstQueryBodyZeroDist κ) =
        (PMF.uniformOfFintype (ZMod (q κ))).map fun x => decide (x.val = 0) := by
    rw [← eval_coord_uniform_view (m := m κ) (Q := Q κ) (q := q κ) (ℓ := ℓ κ) hQ, PMF.map_comp,
      distinguishingGame_eq_bind]
    unfold uniformViewEnsemble firstQueryBodyZeroDist
    simp only [pmf_norm, firstQueryBodyZeroDist_decode hQ]
    rfl
  refine Game.IndistinguishableWithin.not_of_lt κ B (fun κ => firstQueryBodyZeroDist κ) (hB κ) ?_
  dsimp only
  rw [hreal', hunif, advantage_pure_true_uniform_zmod_zero (q κ)]
  exact hε

/-- **Concrete zero-noise fixed-query refutation**: there is a single polynomially bounded
`ControlProfile` `B` witnessing exact advantage `1` separating `msg₀ = 0` from `msg₁ = 1` under
zero secret and query error whenever `1 ≤ Q κ` and `2 ≤ q κ`, refuting
`Game.IndistinguishableWithin` for any `ε κ B < 1`. -/
theorem exists_withinDistinguisherControl_fixedQueries_zeroNoise :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {m Q q b ℓ : ℕ → ℕ} [∀ κ, NeZero (q κ)]
        (kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ)))
        {ε : ℕ → ControlProfile → ℝ≥0} (κ : ℕ), 1 ≤ Q κ → 2 ≤ q κ → ε κ B < 1 →
        ¬ Game.IndistinguishableWithin
          (fun W n => distinguishingGame
            (clientViewEnsemble m Q q b ℓ (fun _ => PMF.pure 0) kskError (fun _ => PMF.pure 0)
              (fun _ _ => 0) n) (W n))
          (fun W n => distinguishingGame
            (clientViewEnsemble m Q q b ℓ (fun _ => PMF.pure 0) kskError (fun _ => PMF.pure 0)
              (fun _ _ => 1) n) (W n))
          WithinDistinguisherControl ε := by
  obtain ⟨B, hBpoly, hB⟩ := exists_withinControlProfile_of_isPPTOn isPPT_firstQueryBodyZeroDist
  refine ⟨B, hBpoly, fun {m Q q b ℓ} _ kskError {ε} κ hQ hq2 hε => ?_⟩
  have h0 :
      distinguishingGame
          (clientViewEnsemble m Q q b ℓ (fun _ => PMF.pure 0) kskError (fun _ => PMF.pure 0)
            (fun _ _ => 0) κ) (firstQueryBodyZeroDist κ) = PMF.pure true := by
    simpa using distinguishingGame_clientView_zeroQuery m Q q b ℓ kskError (fun _ _ => 0) hQ
  have h1 :
      distinguishingGame
          (clientViewEnsemble m Q q b ℓ (fun _ => PMF.pure 0) kskError (fun _ => PMF.pure 0)
            (fun _ _ => 1) κ) (firstQueryBodyZeroDist κ) = PMF.pure false := by
    have h := distinguishingGame_clientView_zeroQuery m Q q b ℓ kskError (fun _ _ => 1) hQ
    have hval : (1 : ZMod (q κ)).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    simpa [hval] using h
  refine Game.IndistinguishableWithin.not_of_lt κ B (fun κ => firstQueryBodyZeroDist κ) (hB κ) ?_
  dsimp only
  rw [h0, h1, Game.advantage_pure_of_ne Bool.false_ne_true.symm]
  exact hε

end Cslib.Crypto.RLWE.InspiRING
