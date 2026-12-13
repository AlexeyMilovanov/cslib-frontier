/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Crypto.Computational.WatersIBE.Scheme
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Computational.WatersIBE.Coupling
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Adaptive-ID IND-ID-CPA Security of Waters-Style IBE under Decision BDH

This module formalizes an **unregistered development step** toward standard-model adaptive-ID
IND-ID-CPA security for the Waters-style IBE schemes in `WatersIBE.Scheme` under the Decision
Bilinear Diffie–Hellman assumption (`PairingGroupFamily.DecisionBDH`), following Waters
(EUROCRYPT 2005) with the non-aborting partition analysis of Bellare and Ristenpart
(EUROCRYPT 2009); primary-source verification of exact section/theorem locators and
`register_result` / `references.bib` registration remain open under `#5293`.

## Main results

* `Cslib.Crypto.PairingGroupFamily.DecisionBDH.ibeSemanticOn_watersEncodedIBE`: adaptive-ID
  IND-ID-CPA security (`Encryption.IBESemanticOn`) of `watersEncodedIBE` for canonical `G_T`
  messages accepted by a polynomial-time sound membership test `isElemT`.
* `Cslib.Crypto.PairingGroupFamily.DecisionBDH.ibeSemanticOn_watersBitIBE`: adaptive-ID IND-ID-CPA
  security of single-bit `watersBitIBE`.
* `Cslib.Crypto.PairingGroupFamily.DecisionBDH.ibeSemanticOn_watersWordIBE`: adaptive-ID IND-ID-CPA
  security of bitwise equal-length-word `watersWordIBE` via a coordinate hybrid reduction.

## Deviations from Waters (2005) and Bellare–Ristenpart (2009)

* **Deterministic group schedule:** `DecisionBDH` and the IBE schemes take a deterministic
  polynomial-time description schedule `d : ℕ → P.G₀.Desc` (`PMF.pure (d n)`) rather than a
  randomized PPT group generator.
* **Asymmetric pairing layout and unused `G₀`-side `mpk` vector:** the scheme and reduction work
  over an asymmetric `PairingGroupFamily` `G₀ × G₁ → G_T` with secret keys in `G₀ × G₀` and
  ciphertexts in `G_T × G₁ × G₁`; `packMPK` includes the `G₀`-side hash vector `(u'_0, u₀)` even
  though encryption only reads `(u'_1, u₁)`.
* **Approximate exponent sampling:** setup, key extraction, encryption, and the DBDH simulator draw
  exponents via `P.G₀.sampleExp n (d n)`, which has `1 / 2 ^ n` statistical-distance slack from
  exact uniform on `ZMod q` (including `0 mod q`), rather than exact uniform sampling.
* **Fixed-length bitstring identities and message encoding:** identities are length-`ℓ n`
  bitstrings, `watersEncodedIBE` checks message validity with an explicit `isElemT` predicate, and
  `watersWordIBE` encrypts arbitrary `List Bool` messages bitwise via `0` vs `P.GT.generator`.

## References

* Brent Waters, *Efficient Identity-Based Encryption Without Random Oracles*, EUROCRYPT 2005
  (unregistered step; primary source not locally inspected for section/theorem locators; tracked in
  `#5293`).
* Mihir Bellare and Thomas Ristenpart, *Simulation without the Artificial Abort: Simplified Proof
  and Improved Concrete Security for Waters' IBE Scheme*, EUROCRYPT 2009 (unregistered step;
  primary source not locally inspected for section/theorem locators; tracked in `#5293`).
-/

public section

namespace Cslib.Crypto

open Cslib Probability Turing.MultiTapeTM Encryption WatersIBE
open scoped ENNReal NNReal PairingGroupFamily

/-! ### Part 1: Decoupling Bounds and Adaptive Encoded-Message Security -/

private theorem waters_decouple_bit_bound (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ M_bound : ℕ → ℕ} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} (B : WatersAdvBounds P d ℓ adv) (n : ℕ) (b : Bool)
    (hq : (Cslib.Probability.dyadicSize (ℓ n) + ℓ n + 1) *
      Cslib.Probability.dyadicSize (M_bound n) < P.G₀.order (d n))
    (hqm : B.qChoose n + B.qGuess n ≤ Cslib.Probability.dyadicSize (M_bound n)) :
    let L := Cslib.Probability.dyadicSize (ℓ n)
    let m := Cslib.Probability.dyadicSize (M_bound n)
    let γ : ℝ≥0 := ((L * m : ℕ) : ℝ≥0)⁻¹
    let δ : ℝ≥0 := ((B.qChoose n + B.qGuess n : ℕ) : ℝ≥0) / ((L * m * m : ℕ) : ℝ≥0)
    ((γ : ℝ) - (δ : ℝ)) * ((watersIBEUnifGame P d ℓ isElemT adv b n) true).toReal ≤
      ((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv b n) true).toReal ∧
    ((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv b n) true).toReal ≤
      (γ : ℝ) * ((watersIBEUnifGame P d ℓ isElemT adv b n) true).toReal := by
  intro L m γ δ
  have hm : 0 < m := Cslib.Probability.dyadicSize_pos _
  have hL : ℓ n < L := Cslib.Probability.lt_dyadicSize _
  have hδγ : δ ≤ γ := waters_delta_le_gamma (lt_of_le_of_lt (Nat.zero_le _) hL) hm hqm
  have hbit :
      ((γ - δ : ℝ≥0) : ℝ≥0∞) * (watersIBEUnifGame P d ℓ isElemT adv b n) true ≤
        (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv b n) true ∧
      (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv b n) true ≤
        (γ : ℝ≥0∞) * (watersIBEUnifGame P d ℓ isElemT adv b n) true := by
    rw [watersIBEUnifGame_eq_watersOutcome, watersDBDHDistinguisherUnifGame_eq_watersOutcome]
    dsimp only [PMF.map]
    simp only [PMF.bind_apply, PMF.pure_apply, Function.comp_def, ← ENNReal.tsum_mul_left]
    refine (fun h : ∀ r, _ ∧ _ =>
      ⟨tsum_le_tsum fun r => (h r).1, tsum_le_tsum fun r => (h r).2⟩) fun r => ?_
    by_cases hsupp : r ∈ (watersOutcomePMF P d ℓ isElemT adv b n).support
    · by_cases hr1 : r.win = true
      · obtain ⟨hident, hnq, hqlen⟩ :=
          watersOutcomePMF_support_spec P hisElem_sound B b n hsupp hr1
        have : NeZero L := ⟨(lt_of_le_of_lt (Nat.zero_le _) hL).ne'⟩
        have : NeZero m := ⟨hm.ne'⟩
        have hw := goodWatersSeed_prob_window hq hL hqm hident hnq hqlen
        simp only [hr1, ↓reduceIte, mul_one]
        rw [mul_comm ((γ - δ : ℝ≥0) : ℝ≥0∞), mul_comm (γ : ℝ≥0∞)]
        exact ⟨by gcongr; exact hw.1, by gcongr; exact hw.2⟩
      · have hrf : r.win = false := Bool.eq_false_iff.mpr hr1
        simp only [hrf, Bool.false_eq_true, eq_comm (a := true), ↓reduceIte, PMF.pure_apply,
          mul_zero, le_refl, and_self]
    · have hz : watersOutcomePMF P d ℓ isElemT adv b n r = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr hsupp
      simp only [hz, zero_mul, mul_zero, le_refl, and_self]
  constructor
  · have ht1 := hbit.1
    ennreal_to_real at ht1
    rwa [NNReal.coe_sub hδγ] at ht1
  · have ht2 := hbit.2
    ennreal_to_real at ht2
    exact ht2

private theorem waters_decouple_window (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ M_bound : ℕ → ℕ} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} (B : WatersAdvBounds P d ℓ adv) (n : ℕ)
    (hq : (Cslib.Probability.dyadicSize (ℓ n) + ℓ n + 1) *
      Cslib.Probability.dyadicSize (M_bound n) < P.G₀.order (d n))
    (hqm : B.qChoose n + B.qGuess n ≤ Cslib.Probability.dyadicSize (M_bound n)) :
    let L := Cslib.Probability.dyadicSize (ℓ n)
    let m := Cslib.Probability.dyadicSize (M_bound n)
    let γ : ℝ≥0 := ((L * m : ℕ) : ℝ≥0)⁻¹
    let δ : ℝ≥0 := ((B.qChoose n + B.qGuess n : ℕ) : ℝ≥0) / ((L * m * m : ℕ) : ℝ≥0)
    (γ : ℝ) * (Game.advantage (watersIBEUnifGame P d ℓ isElemT adv false n)
        (watersIBEUnifGame P d ℓ isElemT adv true n) : ℝ) ≤
      (Game.advantage (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv false n)
        (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv true n) : ℝ) + (δ : ℝ) := by
  intro L m γ δ
  have hreal (b : Bool) :=
    waters_decouple_bit_bound P hisElem_sound (M_bound := M_bound) B n b hq hqm
  have hδS (b : Bool) : (δ : ℝ) * ((watersIBEUnifGame P d ℓ isElemT adv b n) true).toReal ≤ δ :=
    mul_le_of_le_one_right (NNReal.coe_nonneg δ) (by
      have h1 : (watersIBEUnifGame P d ℓ isElemT adv b n) true ≤ 1 := PMF.coe_le_one _ _
      ennreal_to_real at h1
      exact h1)
  dsimp only [L, m, γ, δ] at hreal hδS ⊢
  rw [Game.coe_advantage, Game.coe_advantage]
  change (γ : ℝ) * |((watersIBEUnifGame P d ℓ isElemT adv false n) true).toReal -
      ((watersIBEUnifGame P d ℓ isElemT adv true n) true).toReal| ≤
    |((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv false n) true).toReal -
      ((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv true n) true).toReal| + (δ : ℝ)
  have hb (b₁ b₂ : Bool) :
      (γ : ℝ) * (((watersIBEUnifGame P d ℓ isElemT adv b₁ n) true).toReal -
        ((watersIBEUnifGame P d ℓ isElemT adv b₂ n) true).toReal) ≤
      ((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv b₁ n) true).toReal -
        ((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv b₂ n) true).toReal +
          (δ : ℝ) := by
    have ha := (hreal b₂).2
    have hb' := (hreal b₁).1
    have hs := hδS b₁
    dsimp only [L, m, γ, δ] at ha hb' hs ⊢
    rw [sub_mul] at hb'
    rw [mul_sub]
    linarith
  rcases le_total ((watersIBEUnifGame P d ℓ isElemT adv false n) true).toReal
      ((watersIBEUnifGame P d ℓ isElemT adv true n) true).toReal with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    linarith [hb true false, neg_le_abs (((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT
      adv false n) true).toReal - ((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT
      adv true n) true).toReal)]
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith [hb false true, le_abs_self (((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT
      adv false n) true).toReal - ((watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT
      adv true n) true).toReal)]

private theorem poly_monomial_bound (f : ℕ → ℕ)
    (hf : ComputableInPolyTime f encUnary encUnary) :
    ∃ C D, ∀ n, f n ≤ C * (n + 1) ^ D := by
  obtain ⟨C, D, hle⟩ := hf.polyBounded_length.exists_le
  exact ⟨C, D, fun n => by simpa only [encUnary_apply, List.length_replicate] using hle n⟩

private theorem waters_poly_div_two_pow_eventually_le (C D C' D' : ℕ) :
    ∀ᶠ n in Filter.atTop,
      ((C * (n + 1) ^ D : ℕ) : ℝ≥0) / 2 ^ n ≤
        ((8 * (C' + 1) * (n + 1) ^ D' : ℕ) : ℝ≥0)⁻¹ := by
  have hneg := negligible_iff_eventually_lt_inv_pow.mp
    (negligible_geometric (by norm_num : (2⁻¹ : ℝ≥0) < 1)) (D + D' + 1)
  filter_upwards [hneg, Filter.eventually_ge_atTop (C * 2 ^ (D + D') * 8 * (C' + 1) + 1)]
    with n hlt hn
  have hn1 : 1 ≤ n := by omega
  have h2_lt : ((n : ℝ≥0) ^ (D + D' + 1)) < 2 ^ n := by
    have h2pow : (2⁻¹ : ℝ≥0) ^ n < 1 / (n : ℝ≥0) ^ (D + D' + 1) := by simpa only [pow_add] using hlt
    rw [inv_pow, one_div, inv_lt_inv₀ (pow_pos (by norm_num) _)
      (pow_pos (by exact_mod_cast hn1) _)] at h2pow
    exact h2pow
  have hpowLe : (n + 1) ^ D * (n + 1) ^ D' ≤ 2 ^ (D + D') * n ^ (D + D') := by
    rw [← pow_add, ← mul_pow]
    exact Nat.pow_le_pow_left (by omega : n + 1 ≤ 2 * n) _
  have hmul : (C * (n + 1) ^ D) * (8 * (C' + 1) * (n + 1) ^ D') ≤ n * n ^ (D + D') :=
    calc (C * (n + 1) ^ D) * (8 * (C' + 1) * (n + 1) ^ D')
        = (C * 8 * (C' + 1)) * ((n + 1) ^ D * (n + 1) ^ D') := by ring
      _ ≤ (C * 8 * (C' + 1)) * (2 ^ (D + D') * n ^ (D + D')) := Nat.mul_le_mul_left _ hpowLe
      _ = (C * 2 ^ (D + D') * 8 * (C' + 1)) * n ^ (D + D') := by ring
      _ ≤ n * n ^ (D + D') := Nat.mul_le_mul_right _ (by omega)
  have hpowN : (C * (n + 1) ^ D) * (8 * (C' + 1) * (n + 1) ^ D') ≤ 2 ^ n := by
    have h1 : ((C * (n + 1) ^ D : ℕ) : ℝ≥0) * ((8 * (C' + 1) * (n + 1) ^ D' : ℕ) : ℝ≥0) < 2 ^ n :=
      lt_of_le_of_lt (by exact_mod_cast hmul :
        ((C * (n + 1) ^ D : ℕ) : ℝ≥0) * ((8 * (C' + 1) * (n + 1) ^ D' : ℕ) : ℝ≥0) ≤
          ((n * n ^ (D + D') : ℕ) : ℝ≥0))
        (by simpa only [Nat.cast_mul, Nat.cast_pow, pow_succ'] using h2_lt)
    exact_mod_cast h1.le
  have hden : (0 : ℝ≥0) < ((8 * (C' + 1) * (n + 1) ^ D' : ℕ) : ℝ≥0) := by positivity
  rw [div_le_iff₀ (pow_pos (by norm_num) _), le_inv_mul_iff₀ hden]
  exact_mod_cast (by rw [mul_comm]; exact hpowN :
    (8 * (C' + 1) * (n + 1) ^ D') * (C * (n + 1) ^ D) ≤ 2 ^ n)

private theorem waters_group_order_eventually_gt (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    (hDBDH : P.DecisionBDH fun n => PMF.pure (d n)) (C D : ℕ) :
    ∀ᶠ n in Filter.atTop, C * (n + 1) ^ D < P.G₀.order (d n) := by
  have hneg := negligible_iff_eventually_lt_inv_pow.mp hDBDH.negligible_inv_order (D + 1)
  filter_upwards [hneg, Filter.eventually_ge_atTop (C * 2 ^ D + 1)] with n hlt hn
  have hq_pos : (0 : ℝ≥0) < P.G₀.order (d n) := by exact_mod_cast (P.G₀.prime_order (d n)).pos
  have hn_pos : (0 : ℝ≥0) < n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlt' : (n : ℝ≥0) ^ (D + 1) < P.G₀.order (d n) := by
    rwa [one_div, inv_lt_inv₀ hq_pos (pow_pos hn_pos _)] at hlt
  have hleN : C * (n + 1) ^ D ≤ n ^ (D + 1) :=
    calc C * (n + 1) ^ D ≤ C * (2 * n) ^ D := by gcongr; omega
      _ = (C * 2 ^ D) * n ^ D := by rw [mul_pow]; ring
      _ ≤ n * n ^ D := Nat.mul_le_mul_right _ (by omega)
      _ = n ^ (D + 1) := by rw [pow_succ']
  exact_mod_cast lt_of_le_of_lt (by exact_mod_cast hleN : ((C * (n + 1) ^ D : ℕ) : ℝ≥0) ≤ _) hlt'

private theorem waters_ibe_unif_adv_lo (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} (B : WatersAdvBounds P d ℓ adv) (k n : ℕ) (hn1 : 1 ≤ n)
    (hnadv : 1 / (n : ℝ≥0) ^ k ≤ Game.advantage
      (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
        (WatersIBE.watersEncodedIBE P d ℓ) adv.toPrivate false n).eval
      (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
        (WatersIBE.watersEncodedIBE P d ℓ) adv.toPrivate true n).eval)
    (herr1 : (2 * ((4 + ℓ n + B.qChoose n + B.qGuess n : ℕ) : ℝ≥0)) / 2 ^ n ≤
      ((8 * (n + 1) ^ k : ℕ) : ℝ≥0)⁻¹) :
    ((3 : ℝ≥0) / 4) * (((n + 1 : ℕ) ^ k : ℕ) : ℝ≥0)⁻¹ ≤
      Game.advantage (watersIBEUnifGame P d ℓ isElemT adv false n)
        (watersIBEUnifGame P d ℓ isElemT adv true n) := by
  have hadv_lo : (((n + 1 : ℕ) ^ k : ℕ) : ℝ≥0)⁻¹ ≤ Game.advantage
      (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
        (WatersIBE.watersEncodedIBE P d ℓ) adv.toPrivate false n).eval
      (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
        (WatersIBE.watersEncodedIBE P d ℓ) adv.toPrivate true n).eval :=
    (inv_anti₀ (pow_pos (by exact_mod_cast hn1 : (0 : ℝ≥0) < n) k)
      (by exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ n) k :
        (n : ℝ≥0) ^ k ≤ (((n + 1 : ℕ) ^ k : ℕ) : ℝ≥0))).trans
      (by simpa only [one_div] using hnadv)
  have htri : Game.advantage
      (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
        (WatersIBE.watersEncodedIBE P d ℓ) adv.toPrivate false n).eval
      (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
        (WatersIBE.watersEncodedIBE P d ℓ) adv.toPrivate true n).eval ≤
      ((4 + ℓ n + B.qChoose n + B.qGuess n : ℕ) : ℝ≥0) / 2 ^ n +
        Game.advantage (watersIBEUnifGame P d ℓ isElemT adv false n)
          (watersIBEUnifGame P d ℓ isElemT adv true n) +
        ((4 + ℓ n + B.qChoose n + B.qGuess n : ℕ) : ℝ≥0) / 2 ^ n := by
    game_trans [watersIBEUnifGame P d ℓ isElemT adv false n,
      watersIBEUnifGame P d ℓ isElemT adv true n]
    · exact advantage_privateIBEGameOn_watersIBEUnifGame_le P hisElem_sound B false n
    · exact le_rfl
    · exact (Game.advantage_comm _ _).trans_le
        (advantage_privateIBEGameOn_watersIBEUnifGame_le P hisElem_sound B true n)
    · exact le_rfl
  have hdr_le : 2 * (((4 + ℓ n + B.qChoose n + B.qGuess n : ℕ) : ℝ≥0) / 2 ^ n) ≤
      (4 : ℝ≥0)⁻¹ * (((n + 1 : ℕ) ^ k : ℕ) : ℝ≥0)⁻¹ := by
    rw [← mul_div_assoc]
    refine herr1.trans ?_
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    rw [mul_inv]; gcongr; norm_num
  rw [← NNReal.coe_le_coe]
  cast_linarith [hadv_lo, htri, hdr_le]

private theorem waters_dbdh_adv_sum_hi (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} (M_bound : ℕ → ℕ)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} (B : WatersAdvBounds P d ℓ adv) (n : ℕ) :
    (Game.advantage (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv false n)
        (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv true n) : ℝ) ≤
      ((Game.advantage (P.dbdhRealGame (fun j => PMF.pure (d j))
          (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n)
        (P.dbdhRandomGame (fun j => PMF.pure (d j))
          (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n) : ℝ) +
      (Game.advantage (P.dbdhRealGame (fun j => PMF.pure (d j))
          (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n)
        (P.dbdhRandomGame (fun j => PMF.pure (d j))
          (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n) : ℝ)) +
      2 * (((1 + ℓ n + B.qChoose n + B.qGuess n : ℕ) : ℝ) / 2 ^ n) := by
  have htri : Game.advantage (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv false n)
      (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv true n) ≤
      ((1 + ℓ n + B.qChoose n + B.qGuess n : ℕ) : ℝ≥0) / 2 ^ n +
        Game.advantage (P.dbdhRealGame (fun j => PMF.pure (d j))
            (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n)
          (P.dbdhRandomGame (fun j => PMF.pure (d j))
            (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n) +
        Game.advantage (P.dbdhRealGame (fun j => PMF.pure (d j))
            (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n)
          (P.dbdhRandomGame (fun j => PMF.pure (d j))
            (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n) +
        ((1 + ℓ n + B.qChoose n + B.qGuess n : ℕ) : ℝ≥0) / 2 ^ n := by
    game_trans [P.dbdhRealGame (fun j => PMF.pure (d j))
        (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n,
      P.dbdhRandomGame (fun j => PMF.pure (d j))
        (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n,
      P.dbdhRealGame (fun j => PMF.pure (d j))
        (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n]
    · exact (Game.advantage_comm _ _).trans_le
        (advantage_dbdhRealGame_watersDBDHDistinguisherUnifGame_le P M_bound hisElem_sound B
          false n)
    · exact le_rfl
    · exact le_of_eq (by
        rw [dbdhRandomGame_watersDBDHDistinguisher_eq P d ℓ M_bound isElemT hisElem_sound adv n,
          Game.advantage_comm])
    · exact advantage_dbdhRealGame_watersDBDHDistinguisherUnifGame_le P M_bound hisElem_sound B
        true n
    · exact le_rfl
  cast_linarith [htri]

private theorem waters_dbdh_step_at_n (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} (M_bound : ℕ → ℕ)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} (B : WatersAdvBounds P d ℓ adv) (k cLm dLm n : ℕ)
    (hq : (Cslib.Probability.dyadicSize (ℓ n) + ℓ n + 1) *
      Cslib.Probability.dyadicSize (M_bound n) < P.G₀.order (d n))
    (hm_gt : 8 * (B.qChoose n + B.qGuess n + 1) * (n + 1) ^ k <
      Cslib.Probability.dyadicSize (M_bound n))
    (hLm_le : Cslib.Probability.dyadicSize (ℓ n) * Cslib.Probability.dyadicSize (M_bound n) ≤
      cLm * (n + 1) ^ dLm)
    (hunif_lo : ((3 : ℝ≥0) / 4) * (((n + 1 : ℕ) ^ k : ℕ) : ℝ≥0)⁻¹ ≤
      Game.advantage (watersIBEUnifGame P d ℓ isElemT adv false n)
        (watersIBEUnifGame P d ℓ isElemT adv true n))
    (herr2 : 2 * (((1 + ℓ n + B.qChoose n + B.qGuess n : ℕ) : ℝ) / 2 ^ n) ≤
      (((8 * (cLm + 1) * (n + 1) ^ (dLm + k) : ℕ) : ℝ))⁻¹) :
    ((64 * (cLm + 1) * (n + 1) ^ (dLm + k) : ℕ) : ℝ≥0)⁻¹ ≤
      Game.advantage (P.dbdhRealGame (fun j => PMF.pure (d j))
        (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n)
        (P.dbdhRandomGame (fun j => PMF.pure (d j))
          (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n) +
      Game.advantage (P.dbdhRealGame (fun j => PMF.pure (d j))
        (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n)
        (P.dbdhRandomGame (fun j => PMF.pure (d j))
          (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n) := by
  let L := Cslib.Probability.dyadicSize (ℓ n)
  let m := Cslib.Probability.dyadicSize (M_bound n)
  let γ : ℝ≥0 := ((L * m : ℕ) : ℝ≥0)⁻¹
  have hLpos : 0 < L := Cslib.Probability.dyadicSize_pos _
  have hmpos : 0 < m := Cslib.Probability.dyadicSize_pos _
  have h1p : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (Nat.succ_pos n)
  have hqm : B.qChoose n + B.qGuess n ≤ m := (lt_trans (by nlinarith) hm_gt).le
  have hdec := waters_decouple_window P hisElem_sound (M_bound := M_bound) B n hq hqm
  have hδ_le : (((B.qChoose n + B.qGuess n : ℕ) : ℝ≥0) / ((L * m * m : ℕ) : ℝ≥0) : ℝ) ≤
      (8 : ℝ)⁻¹ * (γ : ℝ) * (((n + 1 : ℕ) ^ k : ℕ) : ℝ)⁻¹ := by
    have hmulN : (B.qChoose n + B.qGuess n) * 8 * (L * m) * (n + 1) ^ k ≤ L * m ^ 2 := by
      have h1 : 8 * (B.qChoose n + B.qGuess n) * (n + 1) ^ k ≤ m := by nlinarith
      calc _ = L * m * (8 * (B.qChoose n + B.qGuess n) * (n + 1) ^ k) := by ring
        _ ≤ L * m * m := Nat.mul_le_mul_left _ h1
        _ = L * m ^ 2 := by ring
    rw [div_le_iff₀ (by positivity)]
    simp only [γ, NNReal.coe_inv, NNReal.coe_natCast, Nat.cast_mul]
    field_simp [(by exact_mod_cast hLpos.ne' : (L : ℝ) ≠ 0),
      (by exact_mod_cast hmpos.ne' : (m : ℝ) ≠ 0),
      (by positivity : (((n + 1 : ℕ) ^ k : ℕ) : ℝ) ≠ 0)]
    exact_mod_cast hmulN
  have hgamma_floor : (((cLm + 1) * (n + 1) ^ dLm : ℕ) : ℝ)⁻¹ ≤ (γ : ℝ) := by
    simpa only [γ, NNReal.coe_inv, NNReal.coe_natCast] using inv_anti₀
      (by exact_mod_cast Nat.mul_pos hLpos hmpos)
      (by exact_mod_cast hLm_le.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  have hinvSplit (a : ℕ) : (((a * (cLm + 1) * (n + 1) ^ (dLm + k) : ℕ) : ℝ))⁻¹ =
      (a : ℝ)⁻¹ * (((cLm + 1) * (n + 1) ^ dLm : ℕ) : ℝ)⁻¹ * (((n + 1 : ℕ) ^ k : ℕ) : ℝ)⁻¹ := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, pow_add, mul_inv]
    ring
  have herr2' : 2 * (((1 + ℓ n + B.qChoose n + B.qGuess n : ℕ) : ℝ) / 2 ^ n) ≤
      (8 : ℝ)⁻¹ * (γ : ℝ) * (((n + 1 : ℕ) ^ k : ℕ) : ℝ)⁻¹ :=
    (herr2.trans_eq (by simpa only [Nat.cast_ofNat] using hinvSplit 8)).trans (by gcongr)
  have hgam_lo : ((5 : ℝ) / 8) * (γ : ℝ) * (((n + 1 : ℕ) ^ k : ℕ) : ℝ)⁻¹ ≤
      (Game.advantage (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv false n)
        (watersDBDHDistinguisherUnifGame P d ℓ M_bound isElemT adv true n) : ℝ) := by
    have h1 : (3 : ℝ) / 4 * ((γ : ℝ) * (((n + 1 : ℕ) ^ k : ℕ) : ℝ)⁻¹) ≤
        (γ : ℝ) * (Game.advantage (watersIBEUnifGame P d ℓ isElemT adv false n)
          (watersIBEUnifGame P d ℓ isElemT adv true n) : ℝ) := by
      have hunifR : (3 : ℝ) / 4 * (((n + 1 : ℕ) ^ k : ℕ) : ℝ)⁻¹ ≤
          (Game.advantage (watersIBEUnifGame P d ℓ isElemT adv false n)
            (watersIBEUnifGame P d ℓ isElemT adv true n) : ℝ) := by exact_mod_cast hunif_lo
      linarith [mul_le_mul_of_nonneg_left hunifR (NNReal.coe_nonneg γ)]
    dsimp only [L, m, γ] at h1 hdec hδ_le ⊢
    rw [NNReal.coe_div] at hdec
    linarith [h1, hdec, hδ_le]
  have h64 : (((64 * (cLm + 1) * (n + 1) ^ (dLm + k) : ℕ) : ℝ)⁻¹) ≤
      (2 : ℝ)⁻¹ * (γ : ℝ) * (((n + 1 : ℕ) ^ k : ℕ) : ℝ)⁻¹ := by
    have h2 : (((64 * (cLm + 1) * (n + 1) ^ (dLm + k) : ℕ) : ℝ)⁻¹) ≤
        (((2 * (cLm + 1) * (n + 1) ^ (dLm + k) : ℕ) : ℝ)⁻¹) :=
      inv_anti₀ (by positivity) (by norm_cast; gcongr; omega)
    exact (h2.trans_eq (by simpa only [Nat.cast_ofNat] using hinvSplit 2)).trans (by gcongr)
  have hsumHi := waters_dbdh_adv_sum_hi P M_bound hisElem_sound B n
  dsimp only [L, m, γ] at h64 hgam_lo herr2' ⊢
  cast_linarith [h64, hgam_lo, hsumHi, herr2']

private theorem waters_dbdh_pigeonhole {f0 f1 : ℕ → ℝ≥0} {A E : ℕ}
    (hsum : ∃ᶠ n in Filter.atTop, ((64 * A * (n + 1) ^ E : ℕ) : ℝ≥0)⁻¹ ≤ f0 n + f1 n) :
    (∃ᶠ n in Filter.atTop, ((128 * A * (n + 1) ^ E : ℕ) : ℝ≥0)⁻¹ ≤ f0 n) ∨
      (∃ᶠ n in Filter.atTop, ((128 * A * (n + 1) ^ E : ℕ) : ℝ≥0)⁻¹ ≤ f1 n) := by
  rw [← Filter.frequently_or_distrib]
  refine hsum.mono fun n hn => ?_
  have h64' : (((64 * A * (n + 1) ^ E : ℕ) : ℝ)⁻¹) =
      2 * (((128 * A * (n + 1) ^ E : ℕ) : ℝ)⁻¹) := by push_cast; ring
  by_contra hboth
  push Not at hboth
  cast_linarith [hn, h64', hboth.1, hboth.2]

private theorem waters_ibe_sumFreq_exists (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hDBDH : P.DecisionBDH fun n => PMF.pure (d n))
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    {adv : IBEAdversaryOf (List Bool)} (B : WatersAdvBounds P d ℓ adv) (k : ℕ)
    (hfreq : ∃ᶠ (n : ℕ) in Filter.atTop,
      1 / (n : ℝ≥0) ^ k ≤ Game.advantage
        (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
          (watersEncodedIBE P d ℓ) adv.toPrivate false n).eval
        (Encryption.privateIBEGameOn (watersValidEncoded P d ℓ isElemT)
          (watersEncodedIBE P d ℓ) adv.toPrivate true n).eval)
    (hM_cpt : ComputableInPolyTime (fun n => 8 * (B.qChoose n + B.qGuess n + 1) * (n + 1) ^ k)
      encUnary encUnary) :
    ∃ cLm dLm : ℕ, ∃ᶠ n in Filter.atTop,
      ((64 * (cLm + 1) * (n + 1) ^ (dLm + k) : ℕ) : ℝ≥0)⁻¹ ≤
        Game.advantage (P.dbdhRealGame (fun j => PMF.pure (d j))
          (watersDBDHDistinguisher P d ℓ
            (fun m => 8 * (B.qChoose m + B.qGuess m + 1) * (m + 1) ^ k) isElemT adv false) n)
          (P.dbdhRandomGame (fun j => PMF.pure (d j))
            (watersDBDHDistinguisher P d ℓ
              (fun m => 8 * (B.qChoose m + B.qGuess m + 1) * (m + 1) ^ k) isElemT adv false) n) +
        Game.advantage (P.dbdhRealGame (fun j => PMF.pure (d j))
          (watersDBDHDistinguisher P d ℓ
            (fun m => 8 * (B.qChoose m + B.qGuess m + 1) * (m + 1) ^ k) isElemT adv true) n)
          (P.dbdhRandomGame (fun j => PMF.pure (d j))
            (watersDBDHDistinguisher P d ℓ
              (fun m => 8 * (B.qChoose m + B.qGuess m + 1) * (m + 1) ^ k)
              isElemT adv true) n) := by
  let Q (n : ℕ) : ℕ := B.qChoose n + B.qGuess n
  let M_bound (n : ℕ) : ℕ := 8 * (Q n + 1) * (n + 1) ^ k
  obtain ⟨cL, dL, hℓb⟩ := poly_monomial_bound ℓ hℓ
  obtain ⟨cQ, dQ, hQb⟩ := poly_monomial_bound Q (by
    have _ := B.hQ_choose_cpt
    have _ := B.hQ_guess_cpt
    realize_ppt [Q])
  obtain ⟨cDyL, dDyL, hDyLb⟩ := poly_monomial_bound (fun n => Cslib.Probability.dyadicSize (ℓ n))
    (ComputableInPolyTime.unary_dyadicSize.comp hℓ)
  obtain ⟨cDyM, dDyM, hDyMb⟩ := poly_monomial_bound
    (fun n => Cslib.Probability.dyadicSize (M_bound n))
    (ComputableInPolyTime.unary_dyadicSize.comp hM_cpt)
  let cLm := cDyL * cDyM
  let dLm := dDyL + dDyM
  have hOrd := waters_group_order_eventually_gt P hDBDH ((cDyL + cL + 1) * cDyM)
    (max dDyL dL + dDyM)
  have hErr1 := waters_poly_div_two_pow_eventually_le (2 * (4 + cL + cQ)) (max dL dQ) 0 k
  have hErr2 := waters_poly_div_two_pow_eventually_le (2 * (1 + cL + cQ)) (max dL dQ)
    cLm (dLm + k)
  refine ⟨cLm, dLm, (hfreq.and_eventually ((Filter.eventually_ge_atTop 1).and
    (hOrd.and (hErr1.and hErr2)))).mono fun n ⟨hnadv, hn1, hord, herr1, herr2⟩ => ?_⟩
  have hmax_le {v c d₁ d₂ : ℕ} (hv : v ≤ c * (n + 1) ^ d₁) (hd : d₁ ≤ d₂) :
      v ≤ c * (n + 1) ^ d₂ :=
    hv.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) hd))
  have hcast (k₀ : ℕ) : (2 * ((k₀ + ℓ n + B.qChoose n + B.qGuess n : ℕ) : ℝ≥0)) ≤
      ((2 * (k₀ + cL + cQ) * (n + 1) ^ max dL dQ : ℕ) : ℝ≥0) := by
    have h1 := hmax_le (hℓb n) (le_max_left dL dQ)
    have h2 : B.qChoose n + B.qGuess n ≤ cQ * (n + 1) ^ max dL dQ :=
      hmax_le (hQb n) (le_max_right dL dQ)
    have hp1 : 1 ≤ (n + 1) ^ max dL dQ := Nat.one_le_pow _ _ (Nat.succ_pos n)
    rw [← Nat.cast_two, ← Nat.cast_mul]
    exact_mod_cast (by nlinarith :
      2 * (k₀ + ℓ n + B.qChoose n + B.qGuess n) ≤ 2 * (k₀ + cL + cQ) * (n + 1) ^ max dL dQ)
  have hLm_le : Cslib.Probability.dyadicSize (ℓ n) * Cslib.Probability.dyadicSize (M_bound n) ≤
      cLm * (n + 1) ^ dLm := by
    calc _ ≤ (cDyL * (n + 1) ^ dDyL) * (cDyM * (n + 1) ^ dDyM) :=
          Nat.mul_le_mul (hDyLb n) (hDyMb n)
      _ = cLm * (n + 1) ^ dLm := by rw [pow_add]; ring
  have hq_lt : (Cslib.Probability.dyadicSize (ℓ n) + ℓ n + 1) *
      Cslib.Probability.dyadicSize (M_bound n) < P.G₀.order (d n) := by
    have hp' : 1 ≤ (n + 1) ^ max dDyL dL := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have ha' := hmax_le (hDyLb n) (le_max_left dDyL dL)
    have hb' := hmax_le (hℓb n) (le_max_right dDyL dL)
    refine lt_of_le_of_lt ?_ hord
    calc _ ≤ ((cDyL + cL + 1) * (n + 1) ^ max dDyL dL) * (cDyM * (n + 1) ^ dDyM) :=
          Nat.mul_le_mul (by nlinarith) (hDyMb n)
      _ = (cDyL + cL + 1) * cDyM * (n + 1) ^ (max dDyL dL + dDyM) := by rw [pow_add]; ring
  exact waters_dbdh_step_at_n P M_bound hisElem_sound B k cLm dLm n hq_lt
    (Cslib.Probability.lt_dyadicSize _) hLm_le
    (waters_ibe_unif_adv_lo P hisElem_sound B k n hn1 hnadv
      ((div_le_div_of_nonneg_right (hcast 4) (by positivity)).trans
        (by simpa only [zero_add, mul_one] using herr1)))
    (by
      have hR := NNReal.coe_le_coe.mpr
        ((div_le_div_of_nonneg_right (hcast 1) (by positivity)).trans herr2)
      simpa only [← mul_div_assoc, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat,
        NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_inv] using hR)

namespace PairingGroupFamily

/-- **Adaptive-ID IND-ID-CPA security of `watersEncodedIBE`** under `P.DecisionBDH` (unregistered
development step toward Waters, EUROCRYPT 2005 and Bellare–Ristenpart, EUROCRYPT 2009; primary-
source locator verification and registration tracked in `#5293`). Applies over any deterministic
polynomial-time group schedule `d`, identity-length schedule `ℓ`, and polynomial-time sound `G_T`
membership test `isElemT`. -/
theorem DecisionBDH.ibeSemanticOn_watersEncodedIBE (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hDBDH : P.DecisionBDH fun n => PMF.pure (d n))
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hisElem_cpt : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    (hisElem_sound :
      ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m) :
    Encryption.IBESemanticOn (watersValidEncoded P d ℓ isElemT) encBits
      (watersEncodedIBE P d ℓ) := by
  intro adv hadv
  by_contra hnot
  obtain ⟨B⟩ := watersAdvBounds_exists P hd hℓ hadv
  have hnotLt : ∃ k : ℕ, ∃ᶠ (n : ℕ) in Filter.atTop,
      1 / (n : ℝ≥0) ^ k ≤ Game.advantage
        (privateIBEGameOn (watersValidEncoded P d ℓ isElemT) (watersEncodedIBE P d ℓ)
          adv.toPrivate false n).eval
        (privateIBEGameOn (watersValidEncoded P d ℓ isElemT) (watersEncodedIBE P d ℓ)
          adv.toPrivate true n).eval := by
    by_contra hno
    push Not at hno
    exact hnot (negligible_iff_eventually_lt_inv_pow.mpr hno)
  obtain ⟨k, hfreq⟩ := hnotLt
  let M_bound (n : ℕ) : ℕ := 8 * (B.qChoose n + B.qGuess n + 1) * (n + 1) ^ k
  have hM_cpt : ComputableInPolyTime M_bound encUnary encUnary := by
    have _ := B.hQ_choose_cpt; have _ := B.hQ_guess_cpt; realize_ppt [M_bound]
  obtain ⟨cLm, dLm, hsumFreq⟩ :=
    waters_ibe_sumFreq_exists P hDBDH hℓ hisElem_sound B k hfreq hM_cpt
  have hpoly : PolynomiallyBoundedNNReal fun n =>
      ((128 * (cLm + 1) * (n + 1) ^ (dLm + k) : ℕ) : ℝ≥0) :=
    PolynomiallyBoundedNNReal.natCast (by fun_prop)
  rcases waters_dbdh_pigeonhole hsumFreq with hF | hT
  · exact not_negligible_of_frequently_inv_le hpoly (hF.mono fun n hn => ⟨by positivity, hn⟩)
      (hDBDH (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false)
        (isPPT_watersDBDHDistinguisher P hd hℓ hM_cpt hisElem_cpt hadv false))
  · exact not_negligible_of_frequently_inv_le hpoly (hT.mono fun n hn => ⟨by positivity, hn⟩)
      (hDBDH (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true)
        (isPPT_watersDBDHDistinguisher P hd hℓ hM_cpt hisElem_cpt hadv true))

/-! ### Part 2: Single-Bit Waters IBE Security (`watersBitIBE`) -/

private def watersBitIsElem (P : PairingGroupFamily) : P.G₀.Desc × List Bool → Bool :=
  fun p => (p.2 == bitToGTWord P p.1 false) || (p.2 == bitToGTWord P p.1 true)

private theorem watersBitIsElem_sound (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (w : List Bool) (hw : watersBitIsElem P (dn, w) = true) :
    ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m := by
  rcases Bool.or_eq_true_iff.mp hw with h | h <;> rw [beq_iff_eq] at h
  · exact ⟨0, h⟩
  · exact ⟨P.GT.generator dn, h⟩

private theorem watersBitIsElem_bitToGTWord (P : PairingGroupFamily) (dn : P.G₀.Desc)
    (b : Bool) : watersBitIsElem P (dn, bitToGTWord P dn b) = true := by
  cases b <;> simp [watersBitIsElem, bitToGTWord]

private def watersBitToEncodedAdv (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (adv : Encryption.IBEAdversaryOf Bool) : Encryption.IBEAdversaryOf (List Bool) where
  choose n mpk :=
    (fun c => ((c.1.1, bitToGTWord P (d n) c.1.2.1, bitToGTWord P (d n) c.1.2.2), c.2)) <$>
      adv.choose n mpk
  guess := adv.guess

private theorem isPPT_watersBitToEncodedAdv (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {adv : Encryption.IBEAdversaryOf Bool}
    (hadv : Encryption.IBEAdversaryOf.IsPPT encBool adv) :
    Encryption.IBEAdversaryOf.IsPPT encBits (watersBitToEncodedAdv P d adv) where
  choose := by
    have _ := hadv.choose.on
    exact (by realize_ppt [watersBitToEncodedAdv, encIBEChoice] :
      IsOraclePPTOn (encProd encUnary encBits) (encIBEChoice encBits)
        (fun p => (watersBitToEncodedAdv P d adv).choose p.1 p.2)).isOraclePPT
  guess := hadv.guess

/-- **Adaptive-ID IND-ID-CPA security of `watersBitIBE`** under `P.DecisionBDH` (unregistered
development step toward Waters, EUROCRYPT 2005 and Bellare–Ristenpart, EUROCRYPT 2009; primary-
source locator verification and registration tracked in `#5293`). -/
theorem DecisionBDH.ibeSemanticOn_watersBitIBE (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    (hDBDH : P.DecisionBDH fun n => PMF.pure (d n))
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    Encryption.IBESemanticOn (watersValid ℓ) encBool (watersBitIBE P d ℓ) := by
  have hEnc := DecisionBDH.ibeSemanticOn_watersEncodedIBE P hDBDH hd hℓ
    (by realize_ppt [watersBitIsElem]) (watersBitIsElem_sound P)
  intro adv hadv
  have heval (bit : Bool) (n : ℕ) :
      ProbComp.eval (Encryption.privateIBEGameOn (watersValid ℓ) (watersBitIBE P d ℓ)
          adv.toPrivate bit n) =
        ProbComp.eval (Encryption.privateIBEGameOn
          (watersValidEncoded P d ℓ (watersBitIsElem P)) (watersEncodedIBE P d ℓ)
          (watersBitToEncodedAdv P d adv).toPrivate bit n) := by
    simp only [Encryption.privateIBEGameOn, Encryption.IBEAdversaryOf.toPrivate,
      watersBitToEncodedAdv, watersBitIBE, watersEncodedIBE, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun keys => ?_)
    simp only [Functor.map_map, OracleComp.interpret_map, StateT.run_map, ProbComp.eval_map,
      PMF.bind_map, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun out₁ => ?_)
    rcases out₁ with ⟨⟨⟨ident, b₀, b₁⟩, state⟩, log₁⟩
    dsimp only [Prod.map]
    simp only [watersValidEncoded, watersValid, watersBitIsElem_bitToGTWord, Bool.and_true]
    by_cases hv : (ident.length == ℓ n) && (ident.length == ℓ n)
    · simp only [hv, ↓reduceIte]; cases bit <;> rfl
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
  simpa only [heval] using
    hEnc (watersBitToEncodedAdv P d adv) (isPPT_watersBitToEncodedAdv P hd hadv)

/-! ### Part 3: Arbitrary Bitstring Waters IBE Security (`watersWordIBE`) -/

private structure WatersWordState where
  active : Bool
  front : List Bool
  back : List Bool
  stateA : List Bool

private dec_structure encWatersWordState watersWordStateDec : WatersWordState where
  active : Decoder.bool, front : Decoder.bits, back : Decoder.bits, stateA : Decoder.bits

private def watersValidBoundedWord (ℓ maxLen : ℕ → ℕ) :
    ℕ → List Bool → List Bool × List Bool → List Bool × List Bool → Bool :=
  fun n mpk p₀ p₁ => watersValidWord ℓ n mpk p₀ p₁ && decide (p₀.2.length ≤ maxLen n)

private noncomputable def watersWordSetupAndChoose (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool)) (n : ℕ) :
    ProbComp ((List Bool × List Bool) ×
      (((List Bool × List Bool × List Bool) × List Bool) × List (List Bool))) := do
  let keys ← watersSetup P d ℓ n
  let out₁ ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (Encryption.ibeKeyOracle (watersWordIBE P d ℓ) n keys.2))
    (adv.choose n keys.1)).run []
  return (keys, out₁)

private noncomputable def watersWordHybridTail (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool))
    (split n : ℕ) (keys : List Bool × List Bool)
    (out₁ : ((List Bool × List Bool × List Bool) × List Bool) × List (List Bool)) :
    ProbComp Bool :=
  if watersValidBoundedWord ℓ maxLen n keys.1
      (choiceId out₁, choiceMsg₀ out₁) (choiceId out₁, choiceMsg₁ out₁) then do
    let ct ← (watersWordIBE P d ℓ n).encrypt keys.1 (choiceId out₁)
      ((choiceMsg₁ out₁).take split ++ (choiceMsg₀ out₁).drop split)
    let out₂ ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (Encryption.ibeKeyOracle (watersWordIBE P d ℓ) n keys.2))
      (adv.guess n (choiceState out₁) ct)).run out₁.2
    return out₂.1 && !(out₂.2.contains (choiceId out₁))
  else
    return false

private noncomputable def watersWordHybridGameOn (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool))
    (split n : ℕ) : ProbComp Bool := do
  let p ← watersWordSetupAndChoose P d ℓ adv n
  watersWordHybridTail P d ℓ maxLen adv split n p.1 p.2

private theorem exists_watersWord_maxLen (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    {ℓ : ℕ → ℕ} (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {adv : Encryption.IBEAdversaryOf (List Bool)}
    (hadv : Encryption.IBEAdversaryOf.IsPPT encBits adv) :
    ∃ maxLen : ℕ → ℕ, ComputableInPolyTime maxLen encUnary encUnary ∧
      PolynomiallyBounded maxLen ∧
      ∀ n keys, keys ∈ (ProbComp.eval (watersSetup P d ℓ n)).support →
        ∀ out log₁, (out, log₁) ∈
          (ProbOracleComp.runWith
            (fun q s => ProbComp.eval (Encryption.ibeKeyOracle (watersWordIBE P d ℓ) n keys.2 q s))
            (adv.choose n keys.1) []).support →
          out.1.2.1.length ≤ maxLen n := by
  obtain ⟨cS, dS, hSetupLen⟩ := (isPPTOn_watersSetup P hd hℓ).length_le
  obtain ⟨cC, dC, hChooseLen⟩ := hadv.choose.on.length_le
  let maxLen (n : ℕ) : ℕ := cC * (2 * n + 2 + cS * (n + 1) ^ dS) ^ dC
  refine ⟨maxLen, by dsimp only [maxLen]; fun_prop, by dsimp only [maxLen]; fun_prop,
    fun n keys hkeys out log₁ hout => ?_⟩
  have hS := hSetupLen n keys hkeys
  have hkeys1 : keys.1.length ≤ cS * (n + 1) ^ dS := by enc_len at hS ⊢
  have hC := hChooseLen (n, keys.1) _ _ [] log₁ out hout
  have hin : (encProd encUnary encBits (n, keys.1)).length + 1 ≤
      2 * n + 2 + cS * (n + 1) ^ dS := by enc_len
  have houtLen : out.1.2.1.length ≤ (Encryption.encIBEChoice encBits out).length := by
    enc_len [Encryption.encIBEChoice]
  exact houtLen.trans (hC.trans (Nat.mul_le_mul_left cC (Nat.pow_le_pow_left hin dC)))

private theorem eval_privateIBEGameOn_watersWordIBE_eq_hybrid (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool))
    (bit : Bool) (n : ℕ)
    (hmax : ∀ keys ∈ (ProbComp.eval (watersSetup P d ℓ n)).support,
      ∀ out log₁, (out, log₁) ∈
        (ProbOracleComp.runWith
          (fun q s => ProbComp.eval (Encryption.ibeKeyOracle (watersWordIBE P d ℓ) n keys.2 q s))
          (adv.choose n keys.1) []).support →
        out.1.2.1.length ≤ maxLen n) :
    ProbComp.eval (Encryption.privateIBEGameOn (watersValidWord ℓ) (watersWordIBE P d ℓ)
        adv.toPrivate bit n) =
      ProbComp.eval (watersWordHybridGameOn P d ℓ maxLen adv (if bit then maxLen n else 0) n) := by
  simp only [Encryption.privateIBEGameOn, Encryption.IBEAdversaryOf.toPrivate,
    watersWordHybridGameOn, watersWordSetupAndChoose, watersWordHybridTail, watersWordIBE,
    ProbComp.eval_bind, PMF.bind_bind, ProbComp.eval_pure, PMF.pure_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  simp only [OracleComp.interpret_map, StateT.run_map, ProbComp.eval_map, PMF.bind_map]
  rw [ProbOracleComp.eval_run_interpret_eq_runWith]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun out₁ hout₁ => ?_
  rcases out₁ with ⟨⟨⟨ident, m₀, m₁⟩, state⟩, log₁⟩
  have hm₀ : m₀.length ≤ maxLen n := hmax keys hkeys _ log₁ hout₁
  dsimp only [Function.comp_def, Prod.map, watersValidBoundedWord, watersValidWord,
    choiceId, choiceMsg₀, choiceMsg₁, choiceState]
  simp only [Bool.and_self, hm₀, decide_true, Bool.and_true]
  by_cases hv : (ident.length == ℓ n) && (m₀.length == m₁.length)
  · simp only [hv, ↓reduceIte]
    have hmlen : m₀.length = m₁.length := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hv).2
    have hmEq : (if bit then m₁ else m₀) =
        m₁.take (if bit then maxLen n else 0) ++ m₀.drop (if bit then maxLen n else 0) := by
      cases bit
      · simp
      · simp [List.take_of_length_le (hmlen ▸ hm₀), List.drop_of_length_le hm₀]
    rw [← hmEq]
    simp only [ite_self, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ => ?_))
    simp only [ProbComp.eval_pure, Bool.and_assoc, Bool.and_self]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]

private noncomputable def watersWordToBit (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool)) :
    Encryption.IBEAdversaryOf Bool where
  choose n mpk := do
    let split ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex (maxLen n))
    let out ← adv.choose n mpk
    let active := (out.1.1.length == ℓ n) && (out.1.2.1.length == out.1.2.2.length) &&
      decide (out.1.2.1.length ≤ maxLen n) && decide (split < out.1.2.1.length)
    if active then
      let frontBits ← ProbOracleComp.sample ((Encoding.encList encBits) <$>
        (out.1.2.2.take split).mapM (fun b => (watersBitIBE P d ℓ n).encrypt mpk out.1.1 b))
      let backBits ← ProbOracleComp.sample ((Encoding.encList encBits) <$>
        (out.1.2.1.drop (split + 1)).mapM
          (fun b => (watersBitIBE P d ℓ n).encrypt mpk out.1.1 b))
      return ((out.1.1, out.1.2.1.getD split false, out.1.2.2.getD split false),
        encWatersWordState ⟨true, frontBits, backBits, out.2⟩)
    else
      return (([], false, false), encWatersWordState ⟨false, [], [], []⟩)
  guess n state ct :=
    let dec := watersWordStateDec.decode state
    if dec.active then
      adv.guess n dec.stateA
        (true :: (dec.front ++ Encoding.encList encBits [ct] ++ dec.back))
    else
      pure false

private theorem isPPT_watersWordToBit (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    {ℓ maxLen : ℕ → ℕ} (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hmax : ComputableInPolyTime maxLen encUnary encUnary)
    {adv : Encryption.IBEAdversaryOf (List Bool)}
    (hadv : Encryption.IBEAdversaryOf.IsPPT encBits adv) :
    Encryption.IBEAdversaryOf.IsPPT encBool (watersWordToBit P d ℓ maxLen adv) where
  choose := by
    let E2 :=
      encProd (encProd (encProd encUnary encBits) encUnary) (Encryption.encIBEChoice encBits)
    have hfront : IsPPTOn E2 (encList encBits)
        (fun q : ((ℕ × List Bool) × ℕ) × ((List Bool × List Bool × List Bool) × List Bool) =>
          (q.2.1.2.2.take q.1.2).mapM
            (fun b => (watersBitIBE P d ℓ q.1.1.1).encrypt q.1.1.2 q.2.1.1 b)) :=
      IsPPTOn.mapMWith (element := encBool) (by realize_ppt [watersBitIBE])
        (ComputableInPolyTime.bitsToList.comp (by realize_ppt))
    have hback : IsPPTOn (encProd E2 encBits) (encList encBits)
        (fun q : (((ℕ × List Bool) × ℕ) × ((List Bool × List Bool × List Bool) × List Bool)) ×
            List Bool =>
          (q.1.2.1.2.1.drop (q.1.1.2 + 1)).mapM
            (fun b => (watersBitIBE P d ℓ q.1.1.1.1).encrypt q.1.1.1.2 q.1.2.1.1 b)) :=
      IsPPTOn.mapMWith (element := encBool) (by realize_ppt [watersBitIBE])
        (ComputableInPolyTime.bitsToList.comp (by realize_ppt))
    have _ : IsPPTOn E2 encBits
        (fun q : ((ℕ × List Bool) × ℕ) × ((List Bool × List Bool × List Bool) × List Bool) =>
          (Encoding.encList encBits) <$> (q.2.1.2.2.take q.1.2).mapM
            (fun b => (watersBitIBE P d ℓ q.1.1.1).encrypt q.1.1.2 q.2.1.1 b)) :=
      isPPTOn_iff_encoded.mp hfront
    have _ : IsPPTOn (encProd E2 encBits) encBits
        (fun q : (((ℕ × List Bool) × ℕ) × ((List Bool × List Bool × List Bool) × List Bool)) ×
            List Bool =>
          (Encoding.encList encBits) <$> (q.1.2.1.2.1.drop (q.1.1.2 + 1)).mapM
            (fun b => (watersBitIBE P d ℓ q.1.1.1.1).encrypt q.1.1.1.2 q.1.2.1.1 b)) :=
      isPPTOn_iff_encoded.mp hback
    have _ := hadv.choose.on
    exact (by realize_ppt [watersWordToBit, encIBEChoice] :
      IsOraclePPTOn (encProd encUnary encBits) (encIBEChoice encBool)
        (fun p => (watersWordToBit P d ℓ maxLen adv).choose p.1 p.2)).isOraclePPT
  guess := by
    have _ := hadv.guess
    have _ : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
        Encoding.encList encBits [p.2.2]) encGuessInput encBits :=
      ComputableInPolyTime.encoding_comp (output := encList encBits) (by realize_ppt)
    realize_ppt [watersWordToBit, encGuessInput]

private noncomputable def watersWordToBitTail (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool))
    (bit : Bool) (split n : ℕ) (keys : List Bool × List Bool)
    (out₁ : ((List Bool × List Bool × List Bool) × List Bool) × List (List Bool)) :
    ProbComp Bool :=
  if ((choiceId out₁).length == ℓ n) && ((choiceMsg₀ out₁).length == (choiceMsg₁ out₁).length) &&
      decide ((choiceMsg₀ out₁).length ≤ maxLen n) && decide (split < (choiceMsg₀ out₁).length) then
    do
      let front ← ((choiceMsg₁ out₁).take split).mapM
        (fun b => (watersBitIBE P d ℓ n).encrypt keys.1 (choiceId out₁) b)
      let back ← ((choiceMsg₀ out₁).drop (split + 1)).mapM
        (fun b => (watersBitIBE P d ℓ n).encrypt keys.1 (choiceId out₁) b)
      let ct ← (watersBitIBE P d ℓ n).encrypt keys.1 (choiceId out₁)
        (if bit then (choiceMsg₁ out₁).getD split false else (choiceMsg₀ out₁).getD split false)
      let out₂ ← (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (Encryption.ibeKeyOracle (watersWordIBE P d ℓ) n keys.2))
        (adv.guess n (choiceState out₁)
          (true :: Encoding.encList encBits (front ++ ct :: back)))).run out₁.2
      return out₂.1 && !(out₂.2.contains (choiceId out₁))
  else
    return false

private noncomputable def watersWordToBitAt (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool))
    (bit : Bool) (split n : ℕ) : ProbComp Bool := do
  let p ← watersWordSetupAndChoose P d ℓ adv n
  watersWordToBitTail P d ℓ maxLen adv bit split n p.1 p.2

private theorem eval_watersWordToBit_branch (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool))
    (bit : Bool) (split n : ℕ) (keys : List Bool × List Bool)
    (out : ((List Bool × List Bool × List Bool) × List Bool)) (log₁ : List (List Bool)) :
    (ProbOracleComp.runWith
      (fun q s => ProbComp.eval
        (Encryption.ibeKeyOracle (watersBitIBE P d ℓ) n keys.2 q s))
      (let active := (out.1.1.length == ℓ n) && (out.1.2.1.length == out.1.2.2.length) &&
        decide (out.1.2.1.length ≤ maxLen n) && decide (split < out.1.2.1.length)
      if active then do
        let frontBits ← ProbOracleComp.sample ((Encoding.encList encBits) <$>
          (out.1.2.2.take split).mapM (fun b => (watersBitIBE P d ℓ n).encrypt keys.1 out.1.1 b))
        let backBits ← ProbOracleComp.sample ((Encoding.encList encBits) <$>
          (out.1.2.1.drop (split + 1)).mapM
            (fun b => (watersBitIBE P d ℓ n).encrypt keys.1 out.1.1 b))
        return ((out.1.1, out.1.2.1.getD split false, out.1.2.2.getD split false),
          encWatersWordState ⟨true, frontBits, backBits, out.2⟩)
      else
        return (([], false, false), encWatersWordState ⟨false, [], [], []⟩))
      log₁).bind
        (fun out₁ => match out₁.1 with
          | ((ident, b₀, b₁), state) =>
            if watersValid ℓ n keys.1 (ident, b₀) (ident, b₁) then
              (ProbComp.eval ((watersBitIBE P d ℓ n).encrypt keys.1 ident
                (if bit then b₁ else b₀))).bind fun ct =>
              (ProbComp.eval ((OracleComp.interpret
                (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
                  (Encryption.ibeKeyOracle (watersBitIBE P d ℓ) n keys.2))
                ((watersWordToBit P d ℓ maxLen adv).guess n state ct)).run out₁.2)).bind
                fun out₂ =>
                  PMF.pure (out₂.1 && !(out₂.2.contains ident) && !(out₂.2.contains ident))
            else
              PMF.pure false) =
      ProbComp.eval (watersWordToBitTail P d ℓ maxLen adv bit split n keys (out, log₁)) := by
  rcases out with ⟨⟨ident, m₀, m₁⟩, stateA⟩
  dsimp only [watersWordToBitTail, choiceId, choiceMsg₀, choiceMsg₁, choiceState]
  by_cases hact : (ident.length == ℓ n) && (m₀.length == m₁.length) &&
      decide (m₀.length ≤ maxLen n) && decide (split < m₀.length)
  · simp only [hact, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_pure]
    have hval : watersValid ℓ n keys.1 (ident, m₀.getD split false)
        (ident, m₁.getD split false) = true := by
      simp only [Bool.and_eq_true] at hact
      simp only [watersValid, hact.1.1.1, Bool.and_self]
    simp only [ProbComp.eval_map, hval, ↓reduceIte, watersWordToBit, watersWordStateDec.decode_enc,
      ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun front => congrArg (PMF.bind _) (funext fun back =>
      congrArg (PMF.bind _) (funext fun ct => ?_)))
    unfold Encryption.ibeKeyOracle
    simp only [encList_append, encList_cons, encList_nil, List.append_nil, List.append_assoc,
      watersBitIBE, watersWordIBE, Bool.and_assoc, Bool.and_self]
  · simp only [hact, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_bind,
      ProbComp.eval_pure]
    by_cases hval : watersValid ℓ n keys.1 ([], false) ([], false) = true
    · simp only [hval, ↓reduceIte, watersWordToBit, watersWordStateDec.decode_enc,
        Bool.false_eq_true, OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure,
        PMF.pure_bind, Bool.false_and, PMF.bind_const]
    · simp only [hval, Bool.false_eq_true, ↓reduceIte]

private theorem eval_privateIBEGameOn_watersWordToBit (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool))
    (bit : Bool) (n : ℕ) :
    ProbComp.eval (Encryption.privateIBEGameOn (watersValid ℓ) (watersBitIBE P d ℓ)
        (watersWordToBit P d ℓ maxLen adv).toPrivate bit n) =
      (PMF.uniformOfFintype (Fin (Probability.dyadicSize (maxLen n)))).bind fun split =>
        if split.val < maxLen n then
          ProbComp.eval (watersWordToBitAt P d ℓ maxLen adv bit split.val n)
        else
          PMF.pure false := by
  simp only [Encryption.privateIBEGameOn, Encryption.IBEAdversaryOf.toPrivate,
    watersWordToBit, watersWordToBitAt, watersWordSetupAndChoose, ProbComp.eval_bind]
  conv_lhs =>
    arg 2; ext keys
    rw [OracleComp.interpret_map, StateT.run_map, ProbComp.eval_map, PMF.bind_map,
      ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_sample_bind,
      ProbComp.eval_sampleDyadicIndex, PMF.bind_map, PMF.bind_bind]
  peel_binds split
  dsimp only [Function.comp_def]
  by_cases hs : split.val < maxLen n
  · simp only [hs, ↓reduceIte, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun keys => ?_)
    rw [ProbOracleComp.runWith_bind, PMF.bind_bind, ProbOracleComp.eval_run_interpret_eq_runWith]
    refine congrArg (PMF.bind _) (funext fun ⟨out, log₁⟩ => ?_)
    have hbr := eval_watersWordToBit_branch P d ℓ maxLen adv bit split.val n keys out log₁
    simp only [watersWordToBit] at hbr
    simp only [ite_self, apply_ite ProbComp.eval, ProbComp.eval_bind, ProbComp.eval_pure]
    exact hbr
  · simp only [hs, ↓reduceIte]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false)
      fun keys _ => ?_).trans (PMF.bind_const _ _)
    rw [ProbOracleComp.runWith_bind, PMF.bind_bind]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false)
      fun p _ => ?_).trans (PMF.bind_const _ _)
    have hact : ((p.1.1.1.length == ℓ n) && (p.1.1.2.1.length == p.1.1.2.2.length) &&
        decide (p.1.1.2.1.length ≤ maxLen n) && decide (split.val < p.1.1.2.1.length)) =
        false := by
      cases hle : decide (p.1.1.2.1.length ≤ maxLen n) <;> cases hlt : decide (split.val < _) <;>
        simp_all; omega
    have hbr := eval_watersWordToBit_branch P d ℓ maxLen adv bit split.val n keys p.1 p.2
    simp only [hact, watersWordToBitTail, choiceId, choiceMsg₀, choiceMsg₁, Bool.false_eq_true,
      ↓reduceIte, watersWordToBit, ProbComp.eval_pure] at hbr
    simp only [hact, Bool.false_eq_true, ↓reduceIte, ite_self, apply_ite ProbComp.eval,
      ProbComp.eval_bind, ProbComp.eval_pure]
    exact hbr

private theorem watersWordToBitTail_active_eq (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool))
    (bit : Bool) (split n : ℕ) (keys : List Bool × List Bool)
    (ident m₀ m₁ stateA : List Bool) (log₁ : List (List Bool))
    (hv : watersValidBoundedWord ℓ maxLen n keys.1 (ident, m₀) (ident, m₁) = true)
    (hs : split < m₀.length) :
    ProbComp.eval (watersWordToBitTail P d ℓ maxLen adv bit split n keys
        (((ident, m₀, m₁), stateA), log₁)) =
      ProbComp.eval (watersWordHybridTail P d ℓ maxLen adv (if bit then split + 1 else split) n
        keys (((ident, m₀, m₁), stateA), log₁)) := by
  have hv' := hv
  simp only [watersValidBoundedWord, watersValidWord, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hv'
  rcases hv' with ⟨⟨⟨hid, _⟩, hmlen⟩, hmle⟩
  have hs1 : split < m₁.length := hmlen ▸ hs
  have hact : ((ident.length == ℓ n) && (m₀.length == m₁.length) &&
      decide (m₀.length ≤ maxLen n) && decide (split < m₀.length)) = true := by
    simp only [hid, beq_iff_eq.mpr hmlen, hmle, hs, beq_self_eq_true, decide_true, Bool.and_self]
  simp only [watersWordToBitTail, choiceId, choiceMsg₀, choiceMsg₁, choiceState, hact, ↓reduceIte]
  simp only [watersWordHybridTail, choiceId, choiceMsg₀, choiceMsg₁, choiceState, hv,
    watersWordIBE, watersEncryptWord, hid, beq_self_eq_true, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  let tail (cts : List (List Bool)) : PMF Bool :=
    (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (Encryption.ibeKeyOracle (watersWordIBE P d ℓ) n keys.2))
      (adv.guess n stateA (true :: Encoding.encList encBits cts))).run log₁)).bind
        fun out₂ => PMF.pure (out₂.1 && !(out₂.2.contains ident))
  let bMid := if bit then m₁.getD split false else m₀.getD split false
  have hcomm :
      (ProbComp.eval ((m₁.take split).mapM
          (fun b => (watersBitIBE P d ℓ n).encrypt keys.1 ident b))).bind (fun front =>
        (ProbComp.eval ((m₀.drop (split + 1)).mapM
          (fun b => (watersBitIBE P d ℓ n).encrypt keys.1 ident b))).bind fun back =>
        (ProbComp.eval ((watersBitIBE P d ℓ n).encrypt keys.1 ident bMid)).bind fun ct =>
          tail (front ++ ct :: back)) =
      (ProbComp.eval ((watersBitIBE P d ℓ n).encrypt keys.1 ident bMid)).bind fun ct =>
        (ProbComp.eval ((m₁.take split).mapM
          (fun b => (watersBitIBE P d ℓ n).encrypt keys.1 ident b))).bind fun front =>
        (ProbComp.eval ((m₀.drop (split + 1)).mapM
          (fun b => (watersBitIBE P d ℓ n).encrypt keys.1 ident b))).bind fun back =>
          tail (front ++ ct :: back) := by pmf_swap
  have hsplice := congrArg (fun p : PMF (List (List Bool)) => p.bind tail)
    (ProbComp.eval_mapM_splice (fun b => (watersBitIBE P d ℓ n).encrypt keys.1 ident b)
      (m₁.take split) bMid (m₀.drop (split + 1)))
  simp only [ProbComp.eval_bind, PMF.bind_bind, ProbComp.eval_pure, PMF.pure_bind] at hsplice
  rw [hcomm, hsplice]
  cases bit
  · simp only [bMid, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hs, Option.getD_some, List.getElem_cons_drop, watersBitIBE, tail]
  · simp only [bMid, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs1,
      Option.getD_some, List.take_add_one, Option.toList_some, List.append_assoc,
      List.singleton_append, watersBitIBE, tail]

private theorem watersWordToBitTail_sub_eq_hybridTail_sub (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ maxLen : ℕ → ℕ) (adv : Encryption.IBEAdversaryOf (List Bool))
    (split n : ℕ) (keys : List Bool × List Bool)
    (out₁ : ((List Bool × List Bool × List Bool) × List Bool) × List (List Bool)) :
    (Game.succProbability (ProbComp.eval
        (watersWordHybridTail P d ℓ maxLen adv split n keys out₁)) : ℝ) -
      Game.succProbability (ProbComp.eval
        (watersWordHybridTail P d ℓ maxLen adv (split + 1) n keys out₁)) =
      Game.succProbability (ProbComp.eval
        (watersWordToBitTail P d ℓ maxLen adv false split n keys out₁)) -
      Game.succProbability (ProbComp.eval
        (watersWordToBitTail P d ℓ maxLen adv true split n keys out₁)) := by
  rcases out₁ with ⟨⟨⟨ident, m₀, m₁⟩, stateA⟩, log₁⟩
  by_cases hv : watersValidBoundedWord ℓ maxLen n keys.1 (ident, m₀) (ident, m₁) = true
  · by_cases hs : split < m₀.length
    · rw [watersWordToBitTail_active_eq P d ℓ maxLen adv false split n keys ident m₀ m₁
        stateA log₁ hv hs,
        watersWordToBitTail_active_eq P d ℓ maxLen adv true split n keys ident m₀ m₁
          stateA log₁ hv hs]
      rfl
    · have hv' := hv
      simp only [watersValidBoundedWord, watersValidWord, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hv'
      have hm₀ : m₀.length ≤ split := Nat.le_of_not_lt hs
      have hm₁ : m₁.length ≤ split := hv'.1.2 ▸ hm₀
      have hact : ((ident.length == ℓ n) && (m₀.length == m₁.length) &&
          decide (m₀.length ≤ maxLen n) && decide (split < m₀.length)) = false := by simp [hs]
      simp only [watersWordToBitTail, watersWordHybridTail, choiceId, choiceMsg₀, choiceMsg₁,
        hact, Bool.false_eq_true, ↓reduceIte, hv, List.take_of_length_le hm₁,
        List.drop_of_length_le hm₀, List.take_of_length_le (Nat.le_succ_of_le hm₁),
        List.drop_of_length_le (Nat.le_succ_of_le hm₀), sub_self]
  · simp only [Bool.not_eq_true, watersValidBoundedWord, watersValidWord, Bool.and_self] at hv
    simp only [watersWordHybridTail, watersWordToBitTail, choiceId, choiceMsg₀, choiceMsg₁,
      watersValidBoundedWord, watersValidWord, Bool.and_self, hv, Bool.false_eq_true, ↓reduceIte,
      Bool.false_and, sub_self]

/-- **Adaptive-ID IND-ID-CPA security of `watersWordIBE`** under `P.DecisionBDH` (unregistered
development step toward Waters, EUROCRYPT 2005 and Bellare–Ristenpart, EUROCRYPT 2009; primary-
source locator verification and registration tracked in `#5293`). Reduces bitwise arbitrary-word
IND-ID-CPA to `ibeSemanticOn_watersBitIBE` by a coordinate hybrid over `maxLen n`. -/
theorem DecisionBDH.ibeSemanticOn_watersWordIBE (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    (hDBDH : P.DecisionBDH fun n => PMF.pure (d n))
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    Encryption.IBESemanticOn (watersValidWord ℓ) encBits (watersWordIBE P d ℓ) := by
  have hBit := DecisionBDH.ibeSemanticOn_watersBitIBE P hDBDH hd hℓ
  intro adv hadv
  obtain ⟨maxLen, hmax_cpt, hmax_pb, hmax⟩ := exists_watersWord_maxLen P hd hℓ hadv
  have hBitAdv := hBit (watersWordToBit P d ℓ maxLen adv)
    (isPPT_watersWordToBit P hd hℓ hmax_cpt hadv)
  have hbound (n : ℕ) :
      Game.advantage
          (ProbComp.eval (Encryption.privateIBEGameOn (watersValidWord ℓ) (watersWordIBE P d ℓ)
            adv.toPrivate false n))
          (ProbComp.eval (Encryption.privateIBEGameOn (watersValidWord ℓ) (watersWordIBE P d ℓ)
            adv.toPrivate true n)) ≤
        (Probability.dyadicSize (maxLen n) : ℝ≥0) *
          Game.advantage (ProbComp.eval (Encryption.privateIBEGameOn (watersValid ℓ)
              (watersBitIBE P d ℓ) (watersWordToBit P d ℓ maxLen adv).toPrivate false n))
            (ProbComp.eval (Encryption.privateIBEGameOn (watersValid ℓ)
              (watersBitIBE P d ℓ) (watersWordToBit P d ℓ maxLen adv).toPrivate true n)) := by
    let : NeZero (Probability.dyadicSize (maxLen n)) := ⟨(Probability.dyadicSize_pos _).ne'⟩
    have hstep : ∀ i < maxLen n,
        (Game.succProbability (ProbComp.eval (watersWordHybridGameOn P d ℓ maxLen adv i n)) : ℝ) -
          Game.succProbability (ProbComp.eval
            (watersWordHybridGameOn P d ℓ maxLen adv (i + 1) n)) =
        1 * (Game.succProbability (ProbComp.eval (watersWordToBitAt P d ℓ maxLen adv false i n)) -
          Game.succProbability (ProbComp.eval (watersWordToBitAt P d ℓ maxLen adv true i n))) := by
      intro i _
      simp only [watersWordHybridGameOn, watersWordToBitAt, ProbComp.eval_bind]
      exact Game.succProbability_bind_gap _ _ _ _ _ 1 fun p _ => by
        rw [one_mul]; exact watersWordToBitTail_sub_eq_hybridTail_sub P d ℓ maxLen adv i n p.1 p.2
    have hred := Game.succProbability_hybrid_reduction
      (games := fun i => ProbComp.eval (watersWordHybridGameOn P d ℓ maxLen adv i n))
      (game1 := fun i => ProbComp.eval (watersWordToBitAt P d ℓ maxLen adv false i n))
      (game2 := fun i => ProbComp.eval (watersWordToBitAt P d ℓ maxLen adv true i n))
      (maxLen n) (Probability.dyadicSize (maxLen n)) (Probability.lt_dyadicSize _).le 1 hstep
    have h0 := eval_privateIBEGameOn_watersWordIBE_eq_hybrid P d ℓ maxLen adv false n (hmax n)
    have h1 := eval_privateIBEGameOn_watersWordIBE_eq_hybrid P d ℓ maxLen adv true n (hmax n)
    simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
    rw [← h0, ← h1, ← eval_privateIBEGameOn_watersWordToBit P d ℓ maxLen adv false n,
      ← eval_privateIBEGameOn_watersWordToBit P d ℓ maxLen adv true n, mul_one] at hred
    rw [← NNReal.coe_le_coe, Game.coe_advantage, hred, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
      ← Game.coe_advantage]
    exact_mod_cast le_rfl
  negligible using hbound

end PairingGroupFamily

end Cslib.Crypto
