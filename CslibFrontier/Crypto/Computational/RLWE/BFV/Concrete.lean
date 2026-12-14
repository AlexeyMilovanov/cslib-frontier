/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.LWE.Module.Concrete
public import CslibFrontier.Crypto.Computational.RLWE.BFV

import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Finite-Control Concrete Security and Noise Regimes for BFV RLWE Encryption

Complements `CslibFrontier.Crypto.Computational.RLWE.BFV` (Brakerski–Fan–Vercauteren scale-invariant
Ring-LWE encryption over `Negacyclic (ZMod q) d`) with:

1. **Normalized decryption noise-margin ratio** (`bfvDecryptRatio`): single `ℚ`-parameterized ratio
   `bfvDecryptRatio q t B_v < 1` matching the sufficient worst-case decryption guard of
   `decrypt_encrypt`, `decrypt_add`, `decrypt_mul`, and `decrypt_automorphKeySwitch`, plus `t ∣ q`
   simplification (`bfvDecryptRatio_dvd`) and `delta`-margin sufficiency
   (`bfvDecryptRatio_lt_one_of_delta_lt`).
2. **Finite-control `(t, ε)` security transfers and asymptotic recovery**
   (`exists_withinDistinguisherControl_bfvOneTime`, `oneTime_controlWithin_of_moduleLWEWord`,
   `oneTime_controlWithin_of_moduleLWEWith`, `exists_withinDistinguisherControl_bfvRelin`,
   `relin_controlWithin_of_circularControlWithin`, `oneTime_indistinguishable_of_controlWithin`,
   `relin_oneTime_indistinguishable_of_circularControlWithin`): single-ciphertext and joint
   `(rlk, ct)` concrete security reductions against `WithinDistinguisherControl` and
   `WithinModuleLWEControl`, recovering uniform strict-PPT asymptotic security.
3. **Scaling-degeneracy and unconditional concrete break witnesses**:
   - `q < t` (`delta = 0`) trivial zero-advantage collapse (`ciphertextLaw_eq_of_lt`) vs
     noiseless decryption collision (`decrypt_encrypt_collides_of_lt`);
   - `bfvZeroBodyDistinguisher`: parameter-free strict-PPT `advantage = 1` attack on zero-secret
     noiseless BFV for arbitrary `d, q, t` (`1 ≤ d κ`, `2 ≤ t κ ≤ q κ`);
   - `bfvZeroMaskPlainDistinguisher`: strict-PPT `advantage = 1 / q ^ d` attack on
     arbitrary-secret noiseless BFV at fixed `(d, q, t)`;
   - `bfvRelinZeroBodyDistinguisher`: parameter-free strict-PPT `CircularSecure` break
     (`advantage = 1 - 1 / q ^ d`) and joint `(rlk, ct)` zero-secret noiseless break
     (`advantage = 1`).

## Scope

Matches `CslibFrontier.Crypto.Computational.RLWE.BFV`: homomorphic noise bounds are deterministic
worst-case `ℓ_∞` guarantees, and security statements cover single-ciphertext and joint `(rlk, ct)`
fixed-two-message symmetric eavesdropping against uniform distinguishers without public-key
IND-CPA or chosen-plaintext encryption oracles. Primary paper PDFs were not locally inspected for
internal theorem or section locators.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.bfvDecryptRatio`: `ℚ`-parameterized normalized BFV decryption noise ratio
  whose `< 1` condition captures the sufficient worst-case decryption guard.
* `Cslib.Crypto.RLWE.BFV.bfvOneTimeWordDistinguisher`,
  `Cslib.Crypto.RLWE.BFV.bfvRelinWordDistinguisher`: explicit BFV-to-Module-LWE and circular-key
  reduction distinguishers.
* `Cslib.Crypto.RLWE.BFV.bfvZeroBodyDistinguisher`,
  `Cslib.Crypto.RLWE.BFV.bfvZeroMaskPlainDistinguisher`,
  `Cslib.Crypto.RLWE.BFV.bfvRelinZeroBodyDistinguisher`: strict-PPT concrete break distinguishers.

## Main results

* `Cslib.Crypto.RLWE.BFV.bfvDecryptRatio_dvd`,
  `Cslib.Crypto.RLWE.BFV.bfvDecryptRatio_lt_one_of_delta_lt`: `t ∣ q` remainder elimination and
  `delta`-margin sufficiency for `bfvDecryptRatio < 1`.
* `Cslib.Crypto.RLWE.BFV.oneTime_controlWithin_of_moduleLWEWord`,
  `Cslib.Crypto.RLWE.BFV.oneTime_controlWithin_of_moduleLWEWith`: finite-control concrete BFV
  single-ciphertext transfers.
* `Cslib.Crypto.RLWE.BFV.relin_controlWithin_of_circularControlWithin`: finite-control circular-key
  transfer for joint `(rlk, ct)` ciphertexts.
* `Cslib.Crypto.RLWE.BFV.oneTime_indistinguishable_of_controlWithin`,
  `Cslib.Crypto.RLWE.BFV.relin_oneTime_indistinguishable_of_circularControlWithin`: asymptotic
  recovery from finite-control concrete bounds.
* `Cslib.Crypto.RLWE.BFV.ciphertextLaw_eq_of_lt`,
  `Cslib.Crypto.RLWE.BFV.decrypt_encrypt_collides_of_lt`,
  `Cslib.Crypto.RLWE.BFV.advantage_bfvZeroBody_zeroSecretZeroNoise_eq_one`,
  `Cslib.Crypto.RLWE.BFV.not_oneTimeControlWithin_zeroSecretZeroNoise_of_lt_one`,
  `Cslib.Crypto.RLWE.BFV.not_oneTime_indistinguishable_zeroSecretZeroNoise`,
  `Cslib.Crypto.RLWE.BFV.advantage_bfvZeroMaskPlain_zeroNoise_eq_inv`,
  `Cslib.Crypto.RLWE.BFV.not_oneTimeControlWithin_zeroNoise_of_lt_inv`,
  `Cslib.Crypto.RLWE.BFV.not_oneTime_indistinguishable_zeroNoise_fixedParams`,
  `Cslib.Crypto.RLWE.BFV.advantage_bfvRelinZeroBody_circular_eq_one_sub_inv`,
  `Cslib.Crypto.RLWE.BFV.not_circularControlWithin_zeroSecretZeroNoise_of_lt`,
  `Cslib.Crypto.RLWE.BFV.advantage_bfvRelinZeroBody_zeroSecretZeroNoise_eq_one`,
  `Cslib.Crypto.RLWE.BFV.not_relinOneTimeControlWithin_zeroSecretZeroNoise_of_lt_one`,
  `Cslib.Crypto.RLWE.BFV.not_relinOneTime_indistinguishable_zeroSecretZeroNoise`: parameter
  degeneracy and unconditional concrete/asymptotic break witnesses.

## References

* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], CRYPTO 2012.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 3.11 (concrete game-based framework).
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Probability Probability.ControlTime Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal _root_.Matrix

/-! ### Normalized Decryption Noise Ratio -/

/-- Normalized BFV decryption noise ratio `(2 * (t * B_v + (q % t) * (t - 1))) / q` over `ℚ`;
for `0 < q`, `bfvDecryptRatio q t B_v < 1` is equivalent to the sufficient worst-case decryption
guard of `decrypt_encrypt`, `decrypt_add`, `decrypt_mul`, and `decrypt_automorphKeySwitch`. -/
@[expose] def bfvDecryptRatio (q t : ℕ) (B_v : ℚ) : ℚ :=
  (2 * ((t : ℚ) * B_v + ((q % t : ℕ) : ℚ) * ((t - 1 : ℕ) : ℚ))) / (q : ℚ)

/-- When `t ∣ q`, the remainder wrap penalty vanishes and `bfvDecryptRatio` simplifies to
`(2 * t * B_v) / q`. -/
theorem bfvDecryptRatio_dvd {q t : ℕ} {B_v : ℚ} (hdvd : t ∣ q) :
    bfvDecryptRatio q t B_v = (2 * (t : ℚ) * B_v) / (q : ℚ) := by
  simp only [bfvDecryptRatio, Nat.dvd_iff_mod_eq_zero.mp hdvd, Nat.cast_zero, zero_mul, add_zero,
    mul_assoc]

/-- Simple scaling-margin criterion `2 * (B_v + (t - 1)) < Δ` guaranteeing
`bfvDecryptRatio q t B_v < 1` for `0 ≤ B_v` and `0 < t` (no divisibility `t ∣ q` required). -/
theorem bfvDecryptRatio_lt_one_of_delta_lt {q t : ℕ} {B_v : ℚ} (hB : 0 ≤ B_v) (ht : 0 < t)
    (hmarg : 2 * (B_v + ((t - 1 : ℕ) : ℚ)) < (delta q t : ℚ)) :
    bfvDecryptRatio q t B_v < 1 := by
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    subst hq0
    simp only [delta, Nat.zero_div, Nat.cast_zero] at hmarg
    have h0le : (0 : ℚ) ≤ B_v + ((t - 1 : ℕ) : ℚ) := by positivity
    linarith
  rw [bfvDecryptRatio, div_lt_one (Nat.cast_pos.mpr hq_pos)]
  have ht_q : (0 : ℚ) < (t : ℚ) := Nat.cast_pos.mpr ht
  have hrem_q : ((q % t : ℕ) : ℚ) < (t : ℚ) := Nat.cast_lt.mpr (Nat.mod_lt q ht)
  have hdiv_q : (t : ℚ) * (delta q t : ℚ) ≤ (q : ℚ) := by
    exact_mod_cast Nat.mul_div_le q t
  have hmul : (t : ℚ) * (2 * (B_v + ((t - 1 : ℕ) : ℚ))) < (t : ℚ) * (delta q t : ℚ) :=
    mul_lt_mul_of_pos_left hmarg ht_q
  have htm1 : (0 : ℚ) ≤ ((t - 1 : ℕ) : ℚ) := Nat.cast_nonneg _
  nlinarith

/-! ### Finite-Control Reductions and Asymptotic Recovery -/

private theorem withinModuleLWEControl_ofWords {m d n q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {κ : ℕ} {B : ControlProfile} {W : Crypto.Distinguisher}
    (hW : WithinDistinguisherControl κ B W) :
    WithinModuleLWEControl m d n q κ B (ModuleLWE.Distinguisher.ofWords W) := by
  rcases hW with ⟨k, State, hfin, machine, hk, hs, hrun⟩
  exact ⟨k, State, hfin, machine, hk, hs, fun x => hrun (ModuleLWE.Input.words x)⟩

/-- Word-level BFV-to-Module-LWE reduction distinguisher: shifts a rank-1 sample word by
`scalePlain (q := q κ) (m κ)` and runs `W κ`. -/
@[expose] def bfvOneTimeWordDistinguisher (d q t : ℕ → ℕ)
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (W : Crypto.Distinguisher) :
    Crypto.Distinguisher :=
  fun κ word => W κ (shiftWord (q κ) (coeffResidues (scalePlain (q := q κ) (m κ))) word)

private theorem exists_withinDistinguisherControl_prepareProd {f : ℕ × List Bool → List Bool}
    (hf : ComputableInPolyTime f (encProd encUnary encBits) encBits) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (κ : ℕ) (B : ControlProfile) (W : Crypto.Distinguisher),
        WithinDistinguisherControl κ B W →
        WithinDistinguisherControl κ (prepareControlProfile kGlue sGlue c dGlue B)
          (fun k word => W k (f (k, word))) := by
  have hp : ComputableInPolyTime (fun p : ℕ × List Bool => (p.1, f p))
      (encProd encUnary encBits) (encProd encUnary encBits) := by
    polytime
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hP⟩ := exists_withinControlProfile_prepare hp
  exact ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ B W hW => hP κ B (fun x => W x.1 x.2) hW⟩

private theorem exists_withinDistinguisherControl_prepareTwo
    {f₀ f₁ : ℕ × List Bool → List Bool}
    (hf₀ : ComputableInPolyTime f₀ (encProd encUnary encBits) encBits)
    (hf₁ : ComputableInPolyTime f₁ (encProd encUnary encBits) encBits) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (κ : ℕ) (B : ControlProfile) (W : Crypto.Distinguisher) (bit : Bool),
        WithinDistinguisherControl κ B W →
        WithinDistinguisherControl κ (prepareControlProfile kGlue sGlue c dGlue B)
          (fun k word => W k (bif bit then f₁ (k, word) else f₀ (k, word))) := by
  obtain ⟨k₀, s₀, c₀, d₀, hc₀, hd₀, h₀⟩ := exists_withinDistinguisherControl_prepareProd hf₀
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, h₁⟩ := exists_withinDistinguisherControl_prepareProd hf₁
  refine ⟨max k₀ k₁, max s₀ s₁, max c₀ c₁, max d₀ d₁,
    le_trans hc₀ (le_max_left _ _), le_trans hd₀ (le_max_left _ _),
    fun κ B W bit hW => ?_⟩
  have monoProf {k s c d : ℕ} (hk : k ≤ max k₀ k₁) (hs : s ≤ max s₀ s₁)
      (hc : c ≤ max c₀ c₁) (hd : d ≤ max d₀ d₁) (f : ℕ × List Bool → List Bool)
      (h : WithinDistinguisherControl κ (prepareControlProfile k s c d B)
        (fun k word => W k (f (k, word)))) :
      WithinDistinguisherControl κ
        (prepareControlProfile (max k₀ k₁) (max s₀ s₁) (max c₀ c₁) (max d₀ d₁) B)
        (fun k word => W k (f (k, word))) := by
    refine h.mono (by dsimp only [prepareControlProfile]; omega)
      (by dsimp only [prepareControlProfile]; omega) fun x => ?_
    dsimp only [prepareControlProfile, prepareSteps]
    have hg := gluePoly_mono hc hd (le_refl (encProd encUnary encBits x).length)
    have he := stepEnvelope_mono B.profile hg
    omega
  cases bit
  · exact monoProf (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
      f₀ (h₀ κ B W hW)
  · exact monoProf (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
      f₁ (h₁ κ B W hW)

/-- Finite-control preparation bound for `bfvOneTimeWordDistinguisher` across both challenge bits
`false`/`true` (`m₀`/`m₁`), with machine-dimension overheads `(kGlue, sGlue, c, dGlue)`
independent of `W`, `B`, and `κ`. -/
theorem exists_withinDistinguisherControl_bfvOneTime (d q t : ℕ → ℕ)
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₀ κ))) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₁ κ))) encUnary (encList encNat)) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (κ : ℕ) (B : ControlProfile) (W : Crypto.Distinguisher) (bit : Bool),
        WithinDistinguisherControl κ B W →
        WithinDistinguisherControl κ (prepareControlProfile kGlue sGlue c dGlue B)
          (bfvOneTimeWordDistinguisher d q t (bif bit then m₁ else m₀) W) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, h⟩ := exists_withinDistinguisherControl_prepareTwo
    (computableInPolyTime_shiftWord hq hm₀) (computableInPolyTime_shiftWord hq hm₁)
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ B W bit hW => ?_⟩
  cases bit
  · exact h κ B W false hW
  · exact h κ B W true hW

private theorem distinguishingGame_encodedEnsemble_eq_lweWord {d q t : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (W : Crypto.Distinguisher) (κ : ℕ) :
    distinguishingGame
        (encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m κ)
        (W κ) =
      distinguishingGame
        (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ)
        (bfvOneTimeWordDistinguisher d q t m W κ) := by
  simp only [distinguishingGame_eq_bind, encodedEnsemble, ciphertextLaw,
    shiftCtLaw_eq_moduleLWE_map, ModuleLWE.realEnsemble, bfvOneTimeWordDistinguisher, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun p => ?_)
  rw [shiftWord_encodeSample]
  rfl

private theorem distinguishingGame_uniformEnsemble_bfvOneTime {d q t : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (W : Crypto.Distinguisher) (κ : ℕ) :
    distinguishingGame
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ)
        (bfvOneTimeWordDistinguisher d q t m W κ) =
      distinguishingGame
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ) := by
  rw [distinguishingGame_eq_bind, distinguishingGame_eq_bind, ModuleLWE.uniformEnsemble]
  simp only [pmf_norm]
  conv_rhs => rw [← uniform_map_shiftSample (scalePlain (q := q κ) (m κ))]
  simp only [pmf_norm]
  refine congrArg (PMF.bind _) (funext fun p => ?_)
  simp only [bfvOneTimeWordDistinguisher, shiftWord_encodeSample]

/-- **Finite-control concrete BFV single-ciphertext transfer from word-level Module-LWE.**
Lifts concrete rank-1 `DecisionModuleLWEWith` bounds against `WithinDistinguisherControl` to
concrete BFV single-ciphertext indistinguishability without constructed-reduction premises. -/
theorem oneTime_controlWithin_of_moduleLWEWord (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    {secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₀ κ))) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₁ κ))) encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ) (W κ))
      (fun W κ => distinguishingGame
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ))
      WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₀ κ)
          (W κ))
        (fun W κ => distinguishingGame
          (encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₁ κ)
          (W κ))
        WithinDistinguisherControl
        fun κ B => 2 * ε κ (prepareControlProfile kGlue sGlue c dGlue B) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hctrl⟩ :=
    exists_withinDistinguisherControl_bfvOneTime d q t m₀ m₁ hq hm₀ hm₁
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ B W hW => ?_⟩
  have hhop (bit : Bool) :
      Game.advantage
        (distinguishingGame
          (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ)
          (bfvOneTimeWordDistinguisher d q t (bif bit then m₁ else m₀) W κ))
        (distinguishingGame
          (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ)) ≤
        ε κ (prepareControlProfile kGlue sGlue c dGlue B) := by
    rw [← distinguishingGame_uniformEnsemble_bfvOneTime (bif bit then m₁ else m₀) W κ]
    exact hLWE κ _ _ (hctrl κ B W bit hW)
  dsimp only
  rw [distinguishingGame_encodedEnsemble_eq_lweWord secret error m₀ W κ,
    distinguishingGame_encodedEnsemble_eq_lweWord secret error m₁ W κ, two_mul]
  game_trans [distinguishingGame
    (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ)]
    using [by simpa using hhop false, by simpa using hhop true]

/-- **Finite-control concrete BFV single-ciphertext transfer from typed rank-1 Module-LWE.** -/
theorem oneTime_controlWithin_of_moduleLWEWith (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    {secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₀ κ))) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₁ κ))) encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame (secret κ) (error κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q) ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₀ κ)
          (W κ))
        (fun W κ => distinguishingGame
          (encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₁ κ)
          (W κ))
        WithinDistinguisherControl
        fun κ B => 2 * ε κ (prepareControlProfile kGlue sGlue c dGlue B) := by
  refine oneTime_controlWithin_of_moduleLWEWord d q t m₀ m₁ hq hm₀ hm₁ fun κ B W hW => ?_
  dsimp only
  rw [ModuleLWE.distinguishingGame_realEnsemble, ModuleLWE.distinguishingGame_uniformEnsemble]
  exact hLWE κ B (ModuleLWE.Distinguisher.ofWords W) (withinModuleLWEControl_ofWords hW)

/-- Word-level reduction distinguisher from joint `(rlk, ct)` BFV ciphertexts to `CircularSecure`
samples `(rlk, sampleWord)`. -/
@[expose] def bfvRelinWordDistinguisher (d q t : ℕ → ℕ)
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (W : Crypto.Distinguisher) :
    Crypto.Distinguisher :=
  fun κ word => W κ (relinPost d q t m κ word)

private theorem distinguishingGame_circularReal_relin {d q t b ℓ : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (W : Crypto.Distinguisher) (κ : ℕ) :
    distinguishingGame (relinEncodedEnsemble d q t b ℓ secret error m κ) (W κ) =
      distinguishingGame (circularRealEnsemble d q b ℓ secret error κ)
        (bfvRelinWordDistinguisher d q t m W κ) := by
  rw [← circularRealEnsemble_map_relinPost d q t b ℓ secret error m κ]
  simp only [distinguishingGame_eq_bind, pmf_norm]
  rfl

private theorem distinguishingGame_circularIdeal_relin {d q t ℓ : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (W : Crypto.Distinguisher) (κ : ℕ) :
    distinguishingGame (circularIdealEnsemble d q ℓ κ)
        (bfvRelinWordDistinguisher d q t m W κ) =
      distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ) := by
  conv_rhs => rw [← circularIdealEnsemble_map_relinPost d q t ℓ m κ]
  simp only [distinguishingGame_eq_bind, pmf_norm]
  rfl

/-- Finite-control preparation bound for `bfvRelinWordDistinguisher` across both challenge bits
`false`/`true` (`m₀`/`m₁`), with machine-dimension overheads `(kGlue, sGlue, c, dGlue)`
independent of `W`, `B`, and `κ`. -/
theorem exists_withinDistinguisherControl_bfvRelin (d q t : ℕ → ℕ)
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₀ κ))) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₁ κ))) encUnary (encList encNat)) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (κ : ℕ) (B : ControlProfile) (W : Crypto.Distinguisher) (bit : Bool),
        WithinDistinguisherControl κ B W →
        WithinDistinguisherControl κ (prepareControlProfile kGlue sGlue c dGlue B)
          (bfvRelinWordDistinguisher d q t (bif bit then m₁ else m₀) W) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, h⟩ := exists_withinDistinguisherControl_prepareTwo
    (computableInPolyTime_relinPost hq hm₀) (computableInPolyTime_relinPost hq hm₁)
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ B W bit hW => ?_⟩
  cases bit
  · exact h κ B W false hW
  · exact h κ B W true hW

/-- **Finite-control concrete BFV relinearization transfer.** Lifts concrete finite-control
circular-security bounds (`circularRealEnsemble` vs `circularIdealEnsemble`) to concrete
single-ciphertext `(rlk, ct)` indistinguishability for `relinEncodedEnsemble`. -/
theorem relin_controlWithin_of_circularControlWithin (d q t b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    {secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₀ κ))) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₁ κ))) encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hcirc : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (circularRealEnsemble d q b ℓ secret error κ) (W κ))
      (fun W κ => distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ))
      WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame (relinEncodedEnsemble d q t b ℓ secret error m₀ κ) (W κ))
        (fun W κ => distinguishingGame (relinEncodedEnsemble d q t b ℓ secret error m₁ κ) (W κ))
        WithinDistinguisherControl
        fun κ B => 2 * ε κ (prepareControlProfile kGlue sGlue c dGlue B) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hctrl⟩ :=
    exists_withinDistinguisherControl_bfvRelin d q t m₀ m₁ hq hm₀ hm₁
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ B W hW => ?_⟩
  have hhop (bit : Bool) :
      Game.advantage
        (distinguishingGame (circularRealEnsemble d q b ℓ secret error κ)
          (bfvRelinWordDistinguisher d q t (bif bit then m₁ else m₀) W κ))
        (distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ)) ≤
        ε κ (prepareControlProfile kGlue sGlue c dGlue B) := by
    rw [← distinguishingGame_circularIdeal_relin (bif bit then m₁ else m₀) W κ]
    exact hcirc κ _ _ (hctrl κ B W bit hW)
  dsimp only
  rw [distinguishingGame_circularReal_relin secret error m₀ W κ,
    distinguishingGame_circularReal_relin secret error m₁ W κ, two_mul]
  game_trans [distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ)]
    using [by simpa using hhop false, by simpa using hhop true]

/-- Recover asymptotic BFV single-ciphertext symmetric indistinguishability directly from
finite-control rank-1 `WithinModuleLWEControl` concrete bounds. -/
theorem oneTime_indistinguishable_of_controlWithin (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    {secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₀ κ))) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₁ κ))) encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame (secret κ) (error κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    ComputationallyIndistinguishable
      (encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₀)
      (encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₁) := by
  obtain ⟨kGlue, sGlue, c, dGlue, -, -, hconc⟩ :=
    oneTime_controlWithin_of_moduleLWEWith d q t m₀ m₁ hq hm₀ hm₁ hLWE
  refine indistinguishable_of_controlWithin hconc fun B hB => ?_
  have hpol : PolynomiallyBounded (prepareControlProfile kGlue sGlue c dGlue B).profile :=
    polynomiallyBounded_prepareSteps hB
  exact (hneg _ hpol).const_mul 2

/-- Recover asymptotic joint `(rlk, ct)` BFV single-ciphertext symmetric indistinguishability
directly from finite-control `WithinDistinguisherControl` circular security. -/
theorem relin_oneTime_indistinguishable_of_circularControlWithin (d q t b ℓ : ℕ → ℕ)
    [∀ κ, NeZero (q κ)]
    {secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₀ κ))) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₁ κ))) encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hcirc : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (circularRealEnsemble d q b ℓ secret error κ) (W κ))
      (fun W κ => distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ))
      WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    ComputationallyIndistinguishable
      (relinEncodedEnsemble d q t b ℓ secret error m₀)
      (relinEncodedEnsemble d q t b ℓ secret error m₁) := by
  obtain ⟨kGlue, sGlue, c, dGlue, -, -, hconc⟩ :=
    relin_controlWithin_of_circularControlWithin d q t b ℓ m₀ m₁ hq hm₀ hm₁ hcirc
  refine indistinguishable_of_controlWithin hconc fun B hB => ?_
  have hpol : PolynomiallyBounded (prepareControlProfile kGlue sGlue c dGlue B).profile :=
    polynomiallyBounded_prepareSteps hB
  exact (hneg _ hpol).const_mul 2

/-! ### Parameter Degeneracy and Unconditional Concrete Breaks -/

/-- When `q < t`, `BFV.delta q t = 0`, so `scalePlain` vanishes identically on all plaintexts. -/
theorem scalePlain_eq_zero_of_lt {d q t : ℕ} (hqt : q < t) (m : Negacyclic (ZMod t) d) :
    scalePlain (q := q) m = 0 := by
  simp [scalePlain, delta, Nat.div_eq_of_lt hqt]

/-- Degenerate `q < t` scaling collapses `ciphertextLaw` to a plaintext-independent distribution
(`advantage = 0`), while `decrypt_encrypt_collides_of_lt` shows noiseless decryption collides on
`0 ≠ 1`. -/
theorem ciphertextLaw_eq_of_lt {d q t : ℕ} [NeZero q] (hqt : q < t)
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d)) (m₀ m₁ : Negacyclic (ZMod t) d) :
    ciphertextLaw secretLaw errorLaw m₀ = ciphertextLaw secretLaw errorLaw m₁ := by
  simp [ciphertextLaw, scalePlain_eq_zero_of_lt hqt]

/-- When `q < t` (`1 ≤ d`, `2 ≤ t`), encryptions of distinct plaintexts `0 ≠ 1` collide upon
decryption even with zero noise. -/
theorem decrypt_encrypt_collides_of_lt {d q t : ℕ} (hd : 1 ≤ d) (ht : 2 ≤ t) (hqt : q < t)
    (s a : Negacyclic (ZMod q) d) :
    (0 : Negacyclic (ZMod t) d) ≠ 1 ∧
      decrypt t s (encrypt t s a 0 (0 : Negacyclic (ZMod t) d)) =
        decrypt t s (encrypt t s a 0 1) := by
  have : NeZero t := ⟨by omega⟩
  refine ⟨fun h => ?_, ?_⟩
  · have h0 := congrArg (fun p : Negacyclic (ZMod t) d => (p.coeffs ⟨0, hd⟩).val) h
    have ht1 : 1 < t := by omega
    simp only [Negacyclic.coeffs_zero, Pi.zero_apply, ZMod.val_zero, Negacyclic.coeffs_one,
      ↓reduceIte, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt ht1] at h0
    omega
  · have hΔ : delta q t = 0 := Nat.div_eq_of_lt hqt
    simp only [decrypt, Ciphertext.phase, encrypt, hΔ, Nat.cast_zero, zero_smul, zero_add]

/-- Parameter-free strict-PPT word distinguisher testing whether every decoded sample body
residue equals `0` (`sample.2.all (· == 0)`). -/
@[expose] def bfvZeroBodyDistinguisher : Crypto.Distinguisher :=
  fun _ word =>
    pure (((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word).2.all (· == 0))

/-- `bfvZeroBodyDistinguisher` is uniform strict PPT without parameter-computability hypotheses. -/
theorem isPPT_bfvZeroBodyDistinguisher : IsPPT encBool bfvZeroBodyDistinguisher := by
  unfold bfvZeroBodyDistinguisher
  have htest : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 == p.1)
      (encProd encNat encNat) encBool := by polytime
  have hlist : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode p.2).2)
      (encProd encUnary encBits) (encList encNat) := by polytime
  have hall := ComputableInPolyTime.allWith htest (ComputableInPolyTime.const 0) hlist
  realize_ppt

private theorem coeffResidues_scalePlain_one_head_pos {d q t : ℕ} (hd : 1 ≤ d)
    (ht : 2 ≤ t) (htq : t ≤ q) :
    0 < (coeffResidues (scalePlain (q := q) (1 : Negacyclic (ZMod t) d))).getD 0 0 := by
  have : NeZero t := ⟨by omega⟩
  have h1d : 0 < 1 * d := by omega
  have h0eq : (finProdFinEquiv.symm ⟨0, h1d⟩) = (0, ⟨0, hd⟩) := by
    apply finProdFinEquiv.symm_apply_eq.mpr
    ext; rfl
  have hΔ_pos : 0 < delta q t := Nat.div_pos htq (by omega)
  have hΔ_lt : delta q t < q := Nat.div_lt_self (by omega) (by omega)
  have hget : (coeffResidues (scalePlain (q := q) (1 : Negacyclic (ZMod t) d))).getD 0 0 =
      delta q t := by
    simp only [coeffResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left h1d,
      Option.getD_some, flattenPolyVec, Function.comp_apply, Function.uncurry, h0eq]
    simp only [scalePlain, Negacyclic.coeffs_smul, coeffs_mapPoly, Int.coe_castRingHom,
      Pi.smul_apply, coeffs_plainLift, Negacyclic.coeffs_one, ↓reduceIte, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (by omega : 1 < t), Nat.cast_one, Int.cast_one, smul_eq_mul, mul_one,
      ZMod.val_natCast, Nat.mod_eq_of_lt hΔ_lt]
  omega

private theorem coeffResidues_scalePlain_zero_all_eq_zero {d q t : ℕ} :
    (coeffResidues (scalePlain (q := q) (0 : Negacyclic (ZMod t) d))).all (· == 0) = true := by
  rw [List.all_eq_true]
  intro x hx
  simp only [coeffResidues, List.mem_ofFn, flattenPolyVec, scalePlain, Negacyclic.coeffs_smul,
    coeffs_mapPoly, Int.coe_castRingHom, Pi.smul_apply, coeffs_plainLift, Negacyclic.coeffs_zero,
    Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, Int.cast_zero, smul_eq_mul, mul_zero,
    Function.comp_apply, Function.uncurry] at hx
  rcases hx with ⟨c, rfl⟩
  simp

private theorem coeffResidues_scalePlain_one_all_eq_zero_false {d q t : ℕ} (hd : 1 ≤ d)
    (ht : 2 ≤ t) (htq : t ≤ q) :
    (coeffResidues (scalePlain (q := q) (1 : Negacyclic (ZMod t) d))).all (· == 0) = false := by
  have hpos := coeffResidues_scalePlain_one_head_pos (q := q) hd ht htq
  rw [Bool.eq_false_iff]
  intro hall
  have h1d : 0 < (coeffResidues (scalePlain (q := q) (1 : Negacyclic (ZMod t) d))).length := by
    simp only [coeffResidues, List.length_ofFn]
    omega
  have hmem := List.getElem_mem h1d
  have hzero : (coeffResidues (scalePlain (q := q) (1 : Negacyclic (ZMod t) d)))[0] = 0 := by
    simpa using (List.all_eq_true.mp hall _ hmem)
  have hget : (coeffResidues (scalePlain (q := q) (1 : Negacyclic (ZMod t) d))).getD 0 0 =
      (coeffResidues (scalePlain (q := q) (1 : Negacyclic (ZMod t) d)))[0] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1d]
  omega

private theorem coeffResidues_scalePlain_one_ne_zero {d q t : ℕ} (hd : 1 ≤ d)
    (ht : 2 ≤ t) (htq : t ≤ q) :
    coeffResidues (scalePlain (q := q) (1 : Negacyclic (ZMod t) d)) ≠
      coeffResidues (scalePlain (q := q) (0 : Negacyclic (ZMod t) d)) := by
  intro h
  have h0 : (coeffResidues (scalePlain (q := q) (0 : Negacyclic (ZMod t) d))).all (· == 0) =
      true := coeffResidues_scalePlain_zero_all_eq_zero
  rw [← h, coeffResidues_scalePlain_one_all_eq_zero_false hd ht htq] at h0
  exact Bool.false_ne_true h0

/-- **Unconditional zero-secret noiseless ciphertext break (`advantage = 1`).** With `secret = 0`
and `error = 0`, `bfvZeroBodyDistinguisher` achieves exact advantage `1` at `κ` whenever
`1 ≤ d κ`, `2 ≤ t κ`, and `t κ ≤ q κ`. -/
theorem advantage_bfvZeroBody_zeroSecretZeroNoise_eq_one (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (κ : ℕ) (hd : 1 ≤ d κ) (ht : 2 ≤ t κ) (htq : t κ ≤ q κ) :
    Game.advantage
      (distinguishingGame (encodedEnsemble d q t (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
        (fun _ => 0) κ) (bfvZeroBodyDistinguisher κ))
      (distinguishingGame (encodedEnsemble d q t (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
        (fun _ => 1) κ) (bfvZeroBodyDistinguisher κ)) = 1 := by
  have heval (m : (k : ℕ) → Negacyclic (ZMod (t k)) (d k)) :
      distinguishingGame (encodedEnsemble d q t (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) m κ)
        (bfvZeroBodyDistinguisher κ) =
        PMF.pure ((coeffResidues (scalePlain (q := q κ) (m κ))).all (· == 0)) := by
    simp only [distinguishingGame_eq_bind, encodedEnsemble, ciphertextLaw, shiftCtLaw,
      bfvZeroBodyDistinguisher, encodeCiphertext, ModuleLWE.encodeSample, pmf_norm, mul_zero,
      zero_add, ProbComp.eval_pure, Decoder.decode_enc]
    change ((PMF.uniformOfFintype (Negacyclic (ZMod (q κ)) (d κ))).bind fun _ =>
        PMF.pure ((coeffResidues (scalePlain (q := q κ) (m κ))).all (· == 0))) =
      PMF.pure ((coeffResidues (scalePlain (q := q κ) (m κ))).all (· == 0))
    exact PMF.bind_const _ _
  rw [heval _, heval _, coeffResidues_scalePlain_zero_all_eq_zero,
    coeffResidues_scalePlain_one_all_eq_zero_false hd ht htq,
    Game.advantage_comm, Game.advantage_pure_false_left, Game.succProbability]
  simp

/-- No finite-control bound `ε` strictly below `1` on polynomially bounded profiles can hold for
zero-secret noiseless BFV whenever `1 ≤ d κ`, `2 ≤ t κ ≤ q κ`. -/
theorem not_oneTimeControlWithin_zeroSecretZeroNoise_of_lt_one (d q t : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (hd : ∀ κ, 1 ≤ d κ) (ht : ∀ κ, 2 ≤ t κ) (htq : ∀ κ, t κ ≤ q κ)
    {ε : ℕ → ControlProfile → ℝ≥0} (hε : ∀ B, PolynomiallyBounded B.profile → ∃ κ, ε κ B < 1) :
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (encodedEnsemble d q t (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 0) κ)
        (W κ))
      (fun W κ => distinguishingGame
        (encodedEnsemble d q t (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 1) κ)
        (W κ))
      WithinDistinguisherControl ε := by
  obtain ⟨B, hpol, hW⟩ :=
    ControlTime.exists_withinControlProfile_of_isPPTOn isPPT_bfvZeroBodyDistinguisher
  obtain ⟨κ, hlt⟩ := hε B hpol
  exact Game.IndistinguishableWithin.not_of_lt κ B bfvZeroBodyDistinguisher (hW κ)
    (by rwa [advantage_bfvZeroBody_zeroSecretZeroNoise_eq_one d q t κ (hd κ) (ht κ) (htq κ)])

/-- Zero-secret noiseless BFV is never `ComputationallyIndistinguishable` whenever `1 ≤ d κ` and
`2 ≤ t κ ≤ q κ`. -/
theorem not_oneTime_indistinguishable_zeroSecretZeroNoise (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hd : ∀ κ, 1 ≤ d κ) (ht : ∀ κ, 2 ≤ t κ) (htq : ∀ κ, t κ ≤ q κ) :
    ¬ ComputationallyIndistinguishable
      (encodedEnsemble d q t (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 0))
      (encodedEnsemble d q t (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 1)) :=
  fun h =>
    not_negligible_const one_ne_zero
      ((h bfvZeroBodyDistinguisher isPPT_bfvZeroBodyDistinguisher).congr
        fun κ => advantage_bfvZeroBody_zeroSecretZeroNoise_eq_one d q t κ (hd κ) (ht κ) (htq κ))

/-- Strict-PPT word distinguisher testing `mat = matTarget κ ∧ b = plainTarget κ` for an arbitrary
secret distribution when encryption noise vanishes (`A = 0` reveals `Δ • m` unconditionally). -/
@[expose] def bfvZeroMaskPlainDistinguisher (matTarget : ℕ → List Bool)
    (plainTarget : ℕ → List ℕ) : Crypto.Distinguisher :=
  fun κ word =>
    let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word
    pure (p.1 == matTarget κ && p.2 == plainTarget κ)

/-- `bfvZeroMaskPlainDistinguisher` is uniform strict PPT whenever both target functions are
computable in polynomial time. -/
theorem isPPT_bfvZeroMaskPlainDistinguisher {matTarget : ℕ → List Bool} {plainTarget : ℕ → List ℕ}
    (hm : ComputableInPolyTime matTarget encUnary encBits)
    (hp : ComputableInPolyTime plainTarget encUnary (encList encNat)) :
    IsPPT encBool (bfvZeroMaskPlainDistinguisher matTarget plainTarget) := by
  unfold bfvZeroMaskPlainDistinguisher
  realize_ppt

private theorem card_negacyclic_zmod {d q : ℕ} [NeZero q] :
    Fintype.card (Negacyclic (ZMod q) d) = q ^ d := by
  rw [Fintype.card_congr Negacyclic.coeffsEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- **Arbitrary-secret noiseless concrete break (`advantage = 1 / q ^ d`).** For ANY secret
distribution `secret`, zero encryption error `error = 0` at fixed `(d, q, t)` (`1 ≤ d`, `2 ≤ t`,
`t ≤ q`) yields exact concrete advantage `(q ^ d : ℝ≥0)⁻¹` via `bfvZeroMaskPlainDistinguisher`. -/
theorem advantage_bfvZeroMaskPlain_zeroNoise_eq_inv {d q t : ℕ} [NeZero q]
    (hd : 1 ≤ d) (ht : 2 ≤ t) (htq : t ≤ q)
    (secret : ℕ → PMF (Negacyclic (ZMod q) d)) (κ : ℕ) :
    let zeroMat : List Bool := ModuleSIS.encodeMatrix (0 : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q))
    let target : List ℕ := coeffResidues (scalePlain (q := q) (1 : Negacyclic (ZMod t) d))
    let W := bfvZeroMaskPlainDistinguisher (fun _ => zeroMat) (fun _ => target)
    Game.advantage
      (distinguishingGame (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t)
        secret (fun _ => PMF.pure 0) (fun _ => 0) κ) (W κ))
      (distinguishingGame (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t)
        secret (fun _ => PMF.pure 0) (fun _ => 1) κ) (W κ)) = (q ^ d : ℝ≥0)⁻¹ := by
  intro zeroMat target W
  have heval (s a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d) :
      (W κ (encodeCiphertext ⟨a, a * s + 0 + scalePlain (q := q) m⟩) : ProbComp Bool) =
        pure (decide (a = 0) && decide (coeffResidues (scalePlain (q := q) m) = target)) := by
    simp only [W, bfvZeroMaskPlainDistinguisher, encodeCiphertext, ModuleLWE.encodeSample,
      Decoder.decode_enc]
    have hmat : (((pairToCtEquiv d q).symm ⟨a, a * s + 0 + scalePlain (q := q) m⟩).1) =
        (Matrix.of fun _ _ => a.coeffs) := rfl
    have hmat_eq : (ModuleSIS.encodeMatrix
        ((pairToCtEquiv d q).symm ⟨a, a * s + 0 + scalePlain (q := q) m⟩).1 == zeroMat) =
        decide (a = 0) := by
      rw [hmat]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq, zeroMat, ModuleSIS.encodeMatrix_injective.eq_iff]
      constructor
      · intro hA
        ext i
        exact congrFun (congrFun (congrFun hA 0) 0) i
      · intro ha
        subst ha
        rfl
    rw [hmat_eq]
    by_cases ha : a = 0
    · subst ha
      simp only [decide_true, Bool.true_and, zero_mul, zero_add]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq]
      rfl
    · simp [ha]
  have h0 : distinguishingGame (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t)
      secret (fun _ => PMF.pure 0) (fun _ => 0) κ) (W κ) = PMF.pure false := by
    simp only [distinguishingGame_eq_bind, encodedEnsemble, ciphertextLaw, shiftCtLaw, pmf_norm,
      heval, ProbComp.eval_pure]
    have hne : decide (coeffResidues (scalePlain (q := q) (0 : Negacyclic (ZMod t) d)) = target) =
        false := by
      simpa [target] using (coeffResidues_scalePlain_one_ne_zero hd ht htq).symm
    simp [hne]
  have h1_succ : (distinguishingGame (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t)
      secret (fun _ => PMF.pure 0) (fun _ => 1) κ) (W κ)) true = (q ^ d : ENNReal)⁻¹ := by
    have h1_eq : distinguishingGame (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t)
        secret (fun _ => PMF.pure 0) (fun _ => 1) κ) (W κ) =
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
          PMF.pure (decide (a = 0)) := by
      simp only [distinguishingGame_eq_bind, encodedEnsemble, ciphertextLaw, shiftCtLaw, pmf_norm,
        heval, ProbComp.eval_pure]
      have htarg : decide (coeffResidues (scalePlain (q := q) (1 : Negacyclic (ZMod t) d)) =
          target) = true := by
        simp [target]
      simp [htarg]
    rw [h1_eq, PMF.bind_apply, tsum_eq_single (0 : Negacyclic (ZMod q) d)]
    · simp [PMF.uniformOfFintype_apply, card_negacyclic_zmod]
    · intro a ha
      simp [ha]
  rw [h0, Game.advantage_pure_false_left, Game.succProbability, h1_succ]
  simp

private noncomputable def bfvZeroMaskPlainConstW (d q t : ℕ) : Crypto.Distinguisher :=
  let zeroMat : List Bool := ModuleSIS.encodeMatrix (0 : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q))
  let target : List ℕ := coeffResidues (scalePlain (q := q) (1 : Negacyclic (ZMod t) d))
  bfvZeroMaskPlainDistinguisher (fun _ => zeroMat) (fun _ => target)

private theorem isPPT_bfvZeroMaskPlainConstW (d q t : ℕ) :
    IsPPT encBool (bfvZeroMaskPlainConstW d q t) :=
  isPPT_bfvZeroMaskPlainDistinguisher (ComputableInPolyTime.const _)
    (ComputableInPolyTime.const _)

/-- At fixed parameters `(d, q, t)` (`1 ≤ d`, `2 ≤ t ≤ q`) and ANY secret distribution `secret`,
no finite-control bound `ε` strictly below `(q ^ d)⁻¹` on polynomially bounded profiles can hold
with zero encryption noise. -/
theorem not_oneTimeControlWithin_zeroNoise_of_lt_inv {d q t : ℕ} [NeZero q]
    (hd : 1 ≤ d) (ht : 2 ≤ t) (htq : t ≤ q)
    (secret : ℕ → PMF (Negacyclic (ZMod q) d))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hε : ∀ B, PolynomiallyBounded B.profile → ∃ κ, ε κ B < (q ^ d : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t)
        secret (fun _ => PMF.pure 0) (fun _ => 0) κ) (W κ))
      (fun W κ => distinguishingGame (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t)
        secret (fun _ => PMF.pure 0) (fun _ => 1) κ) (W κ))
      WithinDistinguisherControl ε := by
  obtain ⟨B, hpol, hW⟩ :=
    ControlTime.exists_withinControlProfile_of_isPPTOn (isPPT_bfvZeroMaskPlainConstW d q t)
  obtain ⟨κ, hlt⟩ := hε B hpol
  refine Game.IndistinguishableWithin.not_of_lt κ B (bfvZeroMaskPlainConstW d q t) (hW κ) ?_
  dsimp only [bfvZeroMaskPlainConstW]
  rwa [advantage_bfvZeroMaskPlain_zeroNoise_eq_inv hd ht htq secret κ]

/-- Fixed-parameter noiseless BFV (`error = 0`) fails `ComputationallyIndistinguishable` for ANY
secret distribution `secret` whenever `1 ≤ d` and `2 ≤ t ≤ q`. -/
theorem not_oneTime_indistinguishable_zeroNoise_fixedParams {d q t : ℕ} [NeZero q]
    (hd : 1 ≤ d) (ht : 2 ≤ t) (htq : t ≤ q)
    (secret : ℕ → PMF (Negacyclic (ZMod q) d)) :
    ¬ ComputationallyIndistinguishable
      (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t) secret (fun _ => PMF.pure 0)
        (fun _ => 0))
      (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t) secret (fun _ => PMF.pure 0)
        (fun _ => 1)) := by
  intro h
  have hneg := h (bfvZeroMaskPlainConstW d q t) (isPPT_bfvZeroMaskPlainConstW d q t)
  dsimp only [bfvZeroMaskPlainConstW] at hneg
  have hc : (q ^ d : ℝ≥0)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero d (by exact_mod_cast NeZero.ne q))
  exact not_negligible_const hc
    (hneg.congr (advantage_bfvZeroMaskPlain_zeroNoise_eq_inv hd ht htq secret))

/-- Parameter-free strict-PPT word distinguisher for joint `(rlk, sampleWord)` or `(rlk, ct)`
inputs extracting the second component and applying `bfvZeroBodyDistinguisher`. -/
@[expose] def bfvRelinZeroBodyDistinguisher : Crypto.Distinguisher :=
  fun κ word => bfvZeroBodyDistinguisher κ ((Decoder.pair Decoder.bits Decoder.bits).decode word).2

/-- `bfvRelinZeroBodyDistinguisher` is uniform strict PPT without parameter-computability
hypotheses. -/
theorem isPPT_bfvRelinZeroBodyDistinguisher : IsPPT encBool bfvRelinZeroBodyDistinguisher := by
  unfold bfvRelinZeroBodyDistinguisher bfvZeroBodyDistinguisher
  have htest : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 == p.1)
      (encProd encNat encNat) encBool := by polytime
  have hlist : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
          ((Decoder.pair Decoder.bits Decoder.bits).decode p.2).2).2)
      (encProd encUnary encBits) (encList encNat) := by polytime
  have hall := ComputableInPolyTime.allWith htest (ComputableInPolyTime.const 0) hlist
  realize_ppt

/-- **Zero-secret noiseless `CircularSecure` concrete break (`advantage = 1 - 1 / q ^ d`).** For
any `d, q, b, ℓ`, zero secret and zero error yield exact advantage `1 - (q κ ^ d κ : ℝ≥0)⁻¹`
between `circularRealEnsemble` and `circularIdealEnsemble`. -/
theorem advantage_bfvRelinZeroBody_circular_eq_one_sub_inv (d q b ℓ : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (κ : ℕ) :
    Game.advantage
      (distinguishingGame (circularRealEnsemble d q b ℓ
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) κ) (bfvRelinZeroBodyDistinguisher κ))
      (distinguishingGame (circularIdealEnsemble d q ℓ κ) (bfvRelinZeroBodyDistinguisher κ)) =
      1 - (q κ ^ d κ : ℝ≥0)⁻¹ := by
  have henc (rlk : KeySwitchKey (d κ) (q κ) (ℓ κ))
      (p : Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)) × (Fin 1 → Fin (d κ) → ZMod (q κ))) :
      bfvRelinZeroBodyDistinguisher κ (encodeRelinAndSample rlk (ModuleLWE.encodeSample p)) =
        pure (decide (p.2 = 0)) := by
    simp only [bfvRelinZeroBodyDistinguisher, bfvZeroBodyDistinguisher, encodeRelinAndSample,
      ModuleLWE.encodeSample, Decoder.decode_enc]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, List.all_eq_true, beq_iff_eq]
    constructor
    · intro hl
      ext i j
      rw [Fin.eq_zero i]
      have hmem : (flattenPolyVec p.2 (finProdFinEquiv (0, j))).val ∈
          List.ofFn fun c : Fin (1 * d κ) => (flattenPolyVec p.2 c).val :=
        List.mem_ofFn.mpr ⟨finProdFinEquiv (0, j), rfl⟩
      have hv := hl _ hmem
      simp only [flattenPolyVec, Function.comp_apply, Function.uncurry,
        finProdFinEquiv.symm_apply_apply] at hv
      exact ZMod.val_injective (q κ) (hv.trans ZMod.val_zero.symm)
    · intro hp x hx
      rw [hp] at hx
      simp only [List.mem_ofFn, flattenPolyVec, Function.comp_apply, Function.uncurry,
        Pi.zero_apply, ZMod.val_zero] at hx
      rcases hx with ⟨c, rfl⟩
      rfl
  have hs0 (A : Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ))) :
      ModuleLWE.sample A 0 0 = 0 := by
    simp [ModuleLWE.sample]
  have hreal : distinguishingGame (circularRealEnsemble d q b ℓ
      (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) κ) (bfvRelinZeroBodyDistinguisher κ) =
      PMF.pure true := by
    simp only [distinguishingGame_eq_bind, circularRealEnsemble, pmf_norm, henc,
      ProbComp.eval_pure, hs0, decide_true, PMF.bind_const]
  have hideal_succ : (distinguishingGame (circularIdealEnsemble d q ℓ κ)
      (bfvRelinZeroBodyDistinguisher κ)) true = (q κ ^ d κ : ENNReal)⁻¹ := by
    have hinner (rlk : KeySwitchKey (d κ) (q κ) (ℓ κ)) :
        ((PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)) ×
            (Fin 1 → Fin (d κ) → ZMod (q κ)))).bind fun p =>
          ProbComp.eval (bfvRelinZeroBodyDistinguisher κ
            (encodeRelinAndSample rlk (ModuleLWE.encodeSample p)))) true =
          (q κ ^ d κ : ENNReal)⁻¹ := by
      simp only [henc, ProbComp.eval_pure, PMF.bind_apply, PMF.uniformOfFintype_apply,
        tsum_fintype, Fintype.sum_prod_type, PMF.pure_apply]
      have hcard_mat_ne : (Fintype.card (Matrix (Fin 1) (Fin 1)
          (Fin (d κ) → ZMod (q κ))) : ENNReal) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp [Fintype.card_prod, ZMod.card, Finset.sum_ite_eq',
        ENNReal.mul_inv (Or.inl hcard_mat_ne) (Or.inl (ENNReal.natCast_ne_top _)),
        ← mul_assoc, ENNReal.mul_inv_cancel hcard_mat_ne (ENNReal.natCast_ne_top _)]
    simp only [distinguishingGame_eq_bind, circularIdealEnsemble, pmf_norm, PMF.bind_apply, hinner,
      ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [hreal, Game.advantage_comm, Game.advantage_pure_true, Game.failProbability_eq,
    Game.succProbability, hideal_succ]
  simp

/-- Refute any finite-control circular-security bound `ε` strictly below `1 - (q κ ^ d κ)⁻¹`
under zero secret and zero noise without parameter-computability hypotheses. -/
theorem not_circularControlWithin_zeroSecretZeroNoise_of_lt (d q b ℓ : ℕ → ℕ)
    [∀ κ, NeZero (q κ)]
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hε : ∀ B, PolynomiallyBounded B.profile → ∃ κ, ε κ B < 1 - (q κ ^ d κ : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (circularRealEnsemble d q b ℓ
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) κ) (W κ))
      (fun W κ => distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ))
      WithinDistinguisherControl ε := by
  obtain ⟨B, hpol, hW⟩ :=
    ControlTime.exists_withinControlProfile_of_isPPTOn isPPT_bfvRelinZeroBodyDistinguisher
  obtain ⟨κ, hlt⟩ := hε B hpol
  exact Game.IndistinguishableWithin.not_of_lt κ B bfvRelinZeroBodyDistinguisher (hW κ)
    (by rwa [advantage_bfvRelinZeroBody_circular_eq_one_sub_inv d q b ℓ κ])

/-- **Unconditional joint `(rlk, ct)` zero-secret noiseless break (`advantage = 1`).** With an
unscaled relinearization key present, zero secret and zero error distinguish `0` from `1` with
advantage `1` at `κ` whenever `1 ≤ d κ` and `2 ≤ t κ ≤ q κ`. -/
theorem advantage_bfvRelinZeroBody_zeroSecretZeroNoise_eq_one (d q t b ℓ : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (κ : ℕ) (hd : 1 ≤ d κ) (ht : 2 ≤ t κ) (htq : t κ ≤ q κ) :
    Game.advantage
      (distinguishingGame (relinEncodedEnsemble d q t b ℓ
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 0) κ)
        (bfvRelinZeroBodyDistinguisher κ))
      (distinguishingGame (relinEncodedEnsemble d q t b ℓ
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 1) κ)
        (bfvRelinZeroBodyDistinguisher κ)) = 1 := by
  have hrelin (m : (k : ℕ) → Negacyclic (ZMod (t k)) (d k)) :
      distinguishingGame (relinEncodedEnsemble d q t b ℓ
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) m κ)
        (bfvRelinZeroBodyDistinguisher κ) =
        distinguishingGame (encodedEnsemble d q t (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) m κ)
          (bfvZeroBodyDistinguisher κ) := by
    have hof0 : Negacyclic.ofCoeffs (0 : Fin (d κ) → ZMod (q κ)) = 0 := by ext; rfl
    simp only [distinguishingGame_eq_bind, relinEncodedEnsemble, withRelinKeyLaw, encodedEnsemble,
      ciphertextLaw, shiftCtLaw, polyLaw, pmf_norm, bfvRelinZeroBodyDistinguisher,
      encodeRelinAndSample, Decoder.decode_enc, Pi.zero_apply, hof0,
      bfvZeroBodyDistinguisher, ProbComp.eval_pure, PMF.bind_const]
  rw [hrelin _, hrelin _]
  exact advantage_bfvZeroBody_zeroSecretZeroNoise_eq_one d q t κ hd ht htq

/-- No finite-control bound `ε` strictly below `1` on polynomially bounded profiles can hold for
joint `(rlk, ct)` zero-secret noiseless BFV whenever `1 ≤ d κ` and `2 ≤ t κ ≤ q κ`. -/
theorem not_relinOneTimeControlWithin_zeroSecretZeroNoise_of_lt_one (d q t b ℓ : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (hd : ∀ κ, 1 ≤ d κ) (ht : ∀ κ, 2 ≤ t κ) (htq : ∀ κ, t κ ≤ q κ)
    {ε : ℕ → ControlProfile → ℝ≥0} (hε : ∀ B, PolynomiallyBounded B.profile → ∃ κ, ε κ B < 1) :
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (relinEncodedEnsemble d q t b ℓ
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 0) κ) (W κ))
      (fun W κ => distinguishingGame (relinEncodedEnsemble d q t b ℓ
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 1) κ) (W κ))
      WithinDistinguisherControl ε := by
  obtain ⟨B, hpol, hW⟩ :=
    ControlTime.exists_withinControlProfile_of_isPPTOn isPPT_bfvRelinZeroBodyDistinguisher
  obtain ⟨κ, hlt⟩ := hε B hpol
  exact Game.IndistinguishableWithin.not_of_lt κ B bfvRelinZeroBodyDistinguisher (hW κ)
    (by rwa [advantage_bfvRelinZeroBody_zeroSecretZeroNoise_eq_one d q t b ℓ κ
      (hd κ) (ht κ) (htq κ)])

/-- Joint `(rlk, ct)` zero-secret noiseless BFV is never `ComputationallyIndistinguishable` when
`1 ≤ d κ` and `2 ≤ t κ ≤ q κ`. -/
theorem not_relinOneTime_indistinguishable_zeroSecretZeroNoise (d q t b ℓ : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (hd : ∀ κ, 1 ≤ d κ) (ht : ∀ κ, 2 ≤ t κ) (htq : ∀ κ, t κ ≤ q κ) :
    ¬ ComputationallyIndistinguishable
      (relinEncodedEnsemble d q t b ℓ (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
        (fun _ => 0))
      (relinEncodedEnsemble d q t b ℓ (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
        (fun _ => 1)) :=
  fun h =>
    not_negligible_const one_ne_zero
      ((h bfvRelinZeroBodyDistinguisher isPPT_bfvRelinZeroBodyDistinguisher).congr
        fun κ => advantage_bfvRelinZeroBody_zeroSecretZeroNoise_eq_one d q t b ℓ κ
          (hd κ) (ht κ) (htq κ))

end Cslib.Crypto.RLWE.BFV
