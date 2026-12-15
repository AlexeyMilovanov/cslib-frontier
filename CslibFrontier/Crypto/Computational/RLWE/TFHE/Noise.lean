/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Encoding
public import CslibFrontier.Crypto.Game

import CslibFrontier.Foundations.Data.ZMod.ModulusSwitch
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PMFSwap

/-!
# Bootstrapping Noise-Margin Regimes, Refresh Invariants, and Error Bounds for TFHE

Establishes concrete decoding-margin regimes, depth-independent refresh invariance, and `< 1` /
`= 1` probabilistic decoding-error bounds over `CslibFrontier.Crypto.Computational.RLWE.TFHE`:

1. **Scaled decoding and iterated refresh**: `pbsNoiseMarginOK`, `pbs_decode_correct_of_scaled`,
   and the depth-independent iterated bootstrapping invariant `pbsIter` / `pbs_iter_correct`.
2. **Probabilistic decoding-error game**: `pbsDecodeErrorGame` (wired with `tfheEvalKeyLaw`),
   the union-bound upper bound `succProbability_pbsDecodeErrorGame_le` (`< 1` regime whenever tail
   probabilities sum below `1`), and exact `= 1` half-modulus overflow sharpness
   `succProbability_pbsDecodeErrorGame_halfModulus_eq_one` (paired with
   `ZMod.modulusSwitch_halfStep_eq_one` / `ZMod.modulusSwitch_halfStep_ne_zero` in
   `CslibFrontier.Foundations.Data.ZMod.ModulusSwitch`).

## Scope

Purely correctness and noise-overflow probability bounds for the TFHE primitives in `RLWE.TFHE`.
No computational hardness assumptions or primary-source locators are claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.pbsNoiseMarginOK`: decidable `2 * p * B + 2 * (p - 1) * (q % p) < q`
  modulus-switching noise margin predicate.
* `Cslib.Crypto.RLWE.TFHE.pbsIter`: iterated programmable bootstrapping state transition.
* `Cslib.Crypto.RLWE.TFHE.pbsDecodeErrorGame`: probabilistic decoding-failure experiment under
  arbitrary input, bootstrapping-key, and key-switching-key error distributions.

## Main results

* `Cslib.Crypto.RLWE.TFHE.pbs_decode_correct_of_scaled`: post-PBS `ZMod.modulusSwitch` recovery
  under `pbsNoiseMarginOK`.
* `Cslib.Crypto.RLWE.TFHE.pbs_iter_correct`: depth-independent `pbsNoiseBound` refresh invariant.
* `Cslib.Crypto.RLWE.TFHE.succProbability_pbsDecodeErrorGame_le`: `δ_in + δ_bk + δ_ksk` tail
  union bound.
* `Cslib.Crypto.RLWE.TFHE.succProbability_pbsDecodeErrorGame_halfModulus_eq_one`: exact `= 1`
  half-modulus input-overflow failure.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability
open scoped NNReal ENNReal

/-- Decidability margin predicate guaranteeing deterministic `ZMod.modulusSwitch p` decoding after
TFHE bootstrapping under bounded `RGSW` and `LWEKeySwitchKey` error
(`2 * p * B + 2 * (p - 1) * (q % p) < q`). -/
@[expose] def pbsNoiseMarginOK (n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks p q : ℕ) : Prop :=
  2 * p * pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks + 2 * (p - 1) * (q % p) < q

/-- Scaled-phase bootstrapping decoding correctness: combines `pbs_correct_of_scaled` with
`ZMod.modulusSwitch_scale_add_eq` whenever `pbsNoiseMarginOK` holds. -/
theorem pbs_decode_correct_of_scaled {d q ℓ ℓ_ks n p : ℕ} [NeZero d] [NeZero p]
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool) (bk : Fin n → RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (heksk : ∀ j r, |e_ksk j r| ≤ B_lweks)
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f)
    (ct_in : LWECiphertext n q) (m : ZMod (2 * d)) (e_in : ℤ)
    (hph : ct_in.phase (binarySecret q s_in) = ↑(↑m.val * ↑(q / (2 * d)) + e_in))
    (htol : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * ↑d / ↑q * |(e_in : ℚ)| + ↑m.val * ↑(q % (2 * d)) / ↑q +
        (1 + ↑(BitString.weight s_in)) / 2 →
      f (m + ↑δ) = f m)
    (outMsg : ZMod p) (hfout : f m = (↑(↑outMsg.val * ↑(q / p) : ℤ) : ZMod q))
    (hmargin : pbsNoiseMarginOK n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks p q) :
    ZMod.modulusSwitch p ((pbs b_g b_ks bk ksk f ct_in).phase (binarySecret q s_in)) = outMsg ∧
      ∃ e_out : ℤ,
        (pbs b_g b_ks bk ksk f ct_in).phase (binarySecret q s_in) = f m + ↑e_out ∧
        |e_out| ≤ ↑(pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) := by
  have : NeZero q := ⟨by dsimp [pbsNoiseMarginOK] at hmargin; omega⟩
  obtain ⟨e_out, hpbs_ph, hpbs_bd⟩ := pbs_correct_of_scaled b_g b_ks B_rgsw B_lweks hq_bg hq_ks
    S s_in bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk heksk f hf ct_in m e_in hph htol
  have hM : |((outMsg.val : ℕ) : ℤ)| ≤ ((p - 1 : ℕ) : ℤ) := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast Nat.le_sub_one_of_lt (ZMod.val_lt outMsg)
  have hb : 2 * (p * pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks + q % p * (p - 1)) < q := by
    unfold pbsNoiseMarginOK at hmargin
    linarith
  refine ⟨?_, e_out, hpbs_ph, hpbs_bd⟩
  rw [hpbs_ph, hfout, ← Int.cast_add, mul_comm ((outMsg.val : ℕ) : ℤ),
    ZMod.modulusSwitch_scale_add_eq hM hpbs_bd hb, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Apply `t` sequential TFHE programmable bootstrapping steps driven by lookup tables `funs`. -/
@[expose] def pbsIter {d q ℓ ℓ_ks n : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (funs : ℕ → ZMod (2 * d) → ZMod q) : ℕ → LWECiphertext n q → LWECiphertext n q
  | 0, ct => ct
  | t + 1, ct => pbs b_g b_ks bk ksk (funs t) (pbsIter b_g b_ks bk ksk funs t ct)

/-- Depth-independent refresh invariant for iterated TFHE bootstrapping: if every intermediate
lookup table outputs a scaled `ZMod (2 * d)` plaintext within the `max B_init pbsNoiseBound` drift
window, then after `t ≥ 1` steps the phase noise remains bounded by `pbsNoiseBound` (independent
of `t`). -/
theorem pbs_iter_correct {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_rgsw B_lweks B_init : ℕ)
    (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool) (bk : Fin n → RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (heksk : ∀ j r, |e_ksk j r| ≤ B_lweks)
    (funs : ℕ → ZMod (2 * d) → ZMod q) (msgs : ℕ → ZMod (2 * d))
    (hf_lut : ∀ r, IsNegacyclicLUT d q (funs r))
    (hf_next : ∀ r, funs r (msgs r) = (↑(↑(msgs (r + 1)).val * ↑(q / (2 * d)) : ℤ) : ZMod q))
    (htol : ∀ r (e_cur : ℤ),
      |e_cur| ≤ max (B_init : ℤ) ↑(pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) →
      ∀ δ : ℤ,
        |(δ : ℚ)| ≤ 2 * ↑d / ↑q * |(e_cur : ℚ)| + ↑(msgs r).val * ↑(q % (2 * d)) / ↑q +
          (1 + ↑(BitString.weight s_in)) / 2 →
        funs r (msgs r + ↑δ) = funs r (msgs r))
    (ct₀ : LWECiphertext n q) (e₀_in : ℤ)
    (hph₀ : ct₀.phase (binarySecret q s_in) = ↑(↑(msgs 0).val * ↑(q / (2 * d)) + e₀_in))
    (he₀_bd : |e₀_in| ≤ B_init) (t : ℕ) :
    ∃ e_t : ℤ,
      (pbsIter b_g b_ks bk ksk funs t ct₀).phase (binarySecret q s_in) =
        ↑(↑(msgs t).val * ↑(q / (2 * d)) + e_t) ∧
      |e_t| ≤ max (B_init : ℤ) ↑(pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) ∧
      (0 < t → |e_t| ≤ ↑(pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks)) := by
  induction t with
  | zero =>
    exact ⟨e₀_in, hph₀, le_trans he₀_bd (le_max_left _ _), fun h => (Nat.lt_irrefl 0 h).elim⟩
  | succ r ih =>
    obtain ⟨e_r, hph_r, hbd_r, _⟩ := ih
    obtain ⟨e_next, hph_next, hbd_next⟩ := pbs_correct_of_scaled b_g b_ks B_rgsw B_lweks
      hq_bg hq_ks S s_in bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk heksk (funs r) (hf_lut r)
      (pbsIter b_g b_ks bk ksk funs r ct₀) (msgs r) e_r hph_r (htol r e_r hbd_r)
    refine ⟨e_next, ?_, hbd_next.trans (le_max_right _ _), fun _ => hbd_next⟩
    simpa only [pbsIter, hf_next r, Int.cast_add] using hph_next

/-- Probabilistic TFHE bootstrapping decoding-error game: samples secret keys `(s_in, S)`,
input mask and error, and joint `(bk, ksk)` via `tfheEvalKeyLaw`, runs `pbs`, and checks whether
`ZMod.modulusSwitch p` fails to decode `outMsg`. -/
@[expose] noncomputable def pbsDecodeErrorGame {d q ℓ ℓ_ks n p : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (f : ZMod (2 * d) → ZMod q) (m : ZMod (2 * d)) (outMsg : ZMod p) : Game := do
  let s_in ← sInLaw
  let S ← sRLWELaw
  let a_in ← PMF.uniformOfFintype (Fin n → ZMod q)
  let e_in ← inErrLaw
  let ek ← tfheEvalKeyLaw b_g b_ks S s_in bkErrLaw kskErrLaw
  let ct_in := lweEncrypt (binarySecret q s_in) a_in ↑(↑m.val * ↑(q / (2 * d)) + e_in)
  let ct_out := pbs b_g b_ks ek.bk ek.ksk f ct_in
  pure (decide (ZMod.modulusSwitch p (ct_out.phase (binarySecret q s_in)) ≠ outMsg))

private theorem pbsDecodeError_bad_eq_false {d q ℓ ℓ_ks n p : ℕ} [NeZero d] [NeZero p]
    (b_g b_ks B_in B_rgsw B_lweks : ℕ)
    (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfout : f m = (↑(↑outMsg.val * ↑(q / p) : ℤ) : ZMod q))
    (hmargin : pbsNoiseMarginOK n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks p q)
    (htol : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * ↑d / ↑q * ↑B_in + ↑m.val * ↑(q % (2 * d)) / ↑q + (1 + ↑n) / 2 →
      f (m + ↑δ) = f m)
    (s_in : Fin n → Bool) (S : Negacyclic (ZMod q) d) (a_in : Fin n → ZMod q)
    (e_in : ℤ) (he_in : |e_in| ≤ B_in)
    (a_bk₀ a_bk₁ : Fin n → Fin ℓ → Negacyclic (ZMod q) d)
    (bkErr : (Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d))
    (hbkErr : ∀ k j i, |(bkErr.1 k j).coeffs i| ≤ B_rgsw ∧ |(bkErr.2 k j).coeffs i| ≤ B_rgsw)
    (a_ksk : Fin d → Fin ℓ_ks → Fin n → ZMod q)
    (e_ksk : Fin d → Fin ℓ_ks → ℤ) (heksk : ∀ j r, |e_ksk j r| ≤ B_lweks) :
    ZMod.modulusSwitch p
      ((pbs b_g b_ks
          (fun i => rgswEncrypt b_g S (if s_in i then 1 else 0) (a_bk₀ i) (a_bk₁ i)
            (bkErr.1 i) (bkErr.2 i))
          { entries := fun j r =>
              lweEncrypt (binarySecret q s_in) (a_ksk j r)
                (2 ^ (r.val * b_ks) * S.coeffs j + ↑(e_ksk j r)) }
          f (lweEncrypt (binarySecret q s_in) a_in ↑(↑m.val * ↑(q / (2 * d)) + e_in))).phase
        (binarySecret q s_in)) = outMsg := by
  have hwt : BitString.weight s_in ≤ n := by
    simpa only [BitString.weight, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_le Finset.univ (fun i => s_in i = true)
  refine (pbs_decode_correct_of_scaled b_g b_ks B_rgsw B_lweks hq_bg hq_ks S s_in _ _ _
    (fun i => isRGSW_rgswEncrypt b_g S _ (a_bk₀ i) (a_bk₁ i) (bkErr.1 i) (bkErr.2 i))
    (fun k j i => (hbkErr k j i).1) (fun k j i => (hbkErr k j i).2) _ e_ksk
    (fun j r => phase_lweEncrypt _ _ _) heksk f hf _ m e_in
    (phase_lweEncrypt _ _ _) (fun δ hδ => htol δ ?_) outMsg hfout hmargin).1
  have h1 : |(e_in : ℚ)| ≤ B_in := by exact_mod_cast he_in
  have h2 : (BitString.weight s_in : ℚ) ≤ n := by exact_mod_cast hwt
  exact hδ.trans (by gcongr)

/-- Union-bound upper bound on `pbsDecodeErrorGame`: decoding failure probability is at most
`δ_in + δ_bk + δ_ksk` whenever `inErrLaw`, `bkErrLaw`, and `kskErrLaw` tail events have
probabilities at most `δ_in`, `δ_bk`, and `δ_ksk`. -/
theorem succProbability_pbsDecodeErrorGame_le {d q ℓ ℓ_ks n p : ℕ} [NeZero d] [NeZero q]
    [NeZero p] (b_g b_ks B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfout : f m = (↑(↑outMsg.val * ↑(q / p) : ℤ) : ZMod q))
    (hmargin : pbsNoiseMarginOK n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks p q)
    (htol : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * ↑d / ↑q * ↑B_in + ↑m.val * ↑(q % (2 * d)) / ↑q + (1 + ↑n) / 2 →
      f (m + ↑δ) = f m)
    (δ_in δ_bk δ_ksk : ℝ≥0)
    (hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i,
        |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤ δ_bk)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk) :
    (pbsDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw f m
      outMsg).succProbability ≤ δ_in + δ_bk + δ_ksk := by
  have houter :
      (pbsDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw f m
        outMsg).toOuterMeasure {true} ≤ (δ_in : ENNReal) + δ_bk + δ_ksk := by
    unfold pbsDecodeErrorGame tfheEvalKeyLaw bkLaw lweKskLaw
    simp only [pmf_norm]
    refine (PMF.toOuterMeasure_bind_le_add sInLaw _ ∅ {true} ((δ_in : ENNReal) + δ_bk + δ_ksk)
      fun s_in _ _ => ?_).trans (by simp)
    refine (PMF.toOuterMeasure_bind_le_add sRLWELaw _ ∅ {true} ((δ_in : ENNReal) + δ_bk + δ_ksk)
      fun S _ _ => ?_).trans (by simp)
    refine (PMF.toOuterMeasure_bind_le_add _ _ ∅ {true} ((δ_in : ENNReal) + δ_bk + δ_ksk)
      fun a_in _ _ => ?_).trans (by simp)
    refine (PMF.toOuterMeasure_bind_le_add inErrLaw _ {e | ¬ |e| ≤ (B_in : ℤ)} {true}
      ((δ_bk : ENNReal) + δ_ksk) fun e_in _ he_in => ?_).trans ?_
    · refine (PMF.toOuterMeasure_bind_le_add _ _ ∅ {true} ((δ_bk : ENNReal) + δ_ksk)
        fun a_bk₀ _ _ => ?_).trans (by simp)
      refine (PMF.toOuterMeasure_bind_le_add _ _ ∅ {true} ((δ_bk : ENNReal) + δ_ksk)
        fun a_bk₁ _ _ => ?_).trans (by simp)
      refine (PMF.toOuterMeasure_bind_le_add bkErrLaw _ _ {true} (δ_ksk : ENNReal)
        fun bkErr _ hbkErr => ?_).trans (add_le_add hbk le_rfl)
      refine (PMF.toOuterMeasure_bind_le_add _ _ ∅ {true} (δ_ksk : ENNReal)
        fun a_ksk _ _ => ?_).trans (by simp)
      refine (PMF.toOuterMeasure_bind_le_add kskErrLaw _ _ {true} 0 fun e_ksk _ he_ksk =>
        ?_).trans (by simpa only [add_zero] using hksk)
      have hdec := pbsDecodeError_bad_eq_false b_g b_ks B_in B_rgsw B_lweks hq_bg hq_ks f hf m
        outMsg hfout hmargin htol s_in S a_in e_in (not_not.mp he_in) a_bk₀ a_bk₁ bkErr
        (not_not.mp hbkErr) a_ksk e_ksk (not_not.mp he_ksk)
      rw [hdec]
      simp
    · exact (add_le_add hin le_rfl).trans_eq (add_assoc _ _ _).symm
  have hmem :
      (pbsDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw f m
        outMsg) true ≤ ((δ_in + δ_bk + δ_ksk : ℝ≥0) : ENNReal) := by
    simpa only [PMF.toOuterMeasure_apply_singleton, ENNReal.coe_add] using houter
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hmem).trans_eq (ENNReal.toNNReal_coe _)

private theorem halfModulus_lwe_phase {d q n : ℕ} [NeZero d] (hdq : 2 * d ∣ q)
    (m : ZMod (2 * d)) (a : Fin n → ZMod q) (s_in : Fin n → Bool) :
    (lweEncrypt (binarySecret q s_in) a ↑(↑m.val * ↑(q / (2 * d)) + ((q / 2 : ℕ) : ℤ))).phase
      (binarySecret q s_in) = ↑(↑(m + d).val * ↑(q / (2 * d)) + (0 : ℤ)) := by
  rw [phase_lweEncrypt]
  obtain ⟨k, hk⟩ := hdq
  have hq2 : q / 2 = d * k := by rw [hk, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  have hqd : q / (2 * d) = k := by
    rw [hk, Nat.mul_div_cancel_left _ (by have := NeZero.pos d; omega)]
  have hmod : (↑((m + (d : ZMod (2 * d))).val * k) : ZMod q) = ↑((m.val + d) * k) := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
    conv_rhs => rw [← Nat.div_add_mod (m.val + d) (2 * d), Nat.add_mul, mul_right_comm _ _ k, ← hk]
    simp
  rw [hqd, hq2, add_zero]
  push_cast
  rw [show (m.val : ZMod q) * k + d * k = ↑((m.val + d) * k) from by push_cast; ring, ← hmod]
  push_cast; rfl

private theorem neg_mul_div_zmod {d q p : ℕ} [NeZero p] (hpq : p ∣ q)
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfout : f m = (↑(↑outMsg.val * ↑(q / p) : ℤ) : ZMod q)) :
    f (m + d) = (↑(↑(-outMsg).val * ↑(q / p) : ℤ) : ZMod q) := by
  rw [hf m, hfout]
  obtain ⟨t, ht⟩ := hpq
  have hqt : q / p = t := by rw [ht, Nat.mul_div_cancel_left _ (NeZero.pos p)]
  obtain ⟨u, hu⟩ := (ZMod.natCast_eq_zero_iff ((-outMsg).val + outMsg.val) p).mp (by simp)
  have hadd : (↑((-outMsg).val * t : ℤ) : ZMod q) + ↑((outMsg.val * t : ℤ)) = 0 := by
    rw [← Int.cast_add, show ((-outMsg).val * t : ℤ) + (outMsg.val * t : ℤ) = ↑(q * u) by
      exact_mod_cast (by calc (-outMsg).val * t + outMsg.val * t
          = ((-outMsg).val + outMsg.val) * t := by ring
        _ = (p * u) * t := by rw [hu]
        _ = (p * t) * u := by ring
        _ = q * u := by rw [← ht])]
    simp
  rw [hqt]
  exact (eq_neg_of_add_eq_zero_left hadd).symm

private theorem halfModulus_pbs_eq_true {d q ℓ ℓ_ks n p : ℕ} [NeZero d] [NeZero p]
    (b_g b_ks B_rgsw B_lweks : ℕ) (hdq : 2 * d ∣ q) (hpq : p ∣ q)
    (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfout : f m = (↑(↑outMsg.val * ↑(q / p) : ℤ) : ZMod q))
    (hne : outMsg ≠ -outMsg)
    (hmargin : pbsNoiseMarginOK n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks p q)
    (htol : ∀ δ : ℤ, |(δ : ℚ)| ≤ (1 + ↑n) / 2 → f (m + ↑δ) = f m)
    (s_in : Fin n → Bool) (S : Negacyclic (ZMod q) d) (a_in : Fin n → ZMod q)
    (a_bk₀ a_bk₁ : Fin n → Fin ℓ → Negacyclic (ZMod q) d)
    (bkErr : (Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d))
    (hbkErr : ∀ k j i, |(bkErr.1 k j).coeffs i| ≤ B_rgsw ∧ |(bkErr.2 k j).coeffs i| ≤ B_rgsw)
    (a_ksk : Fin d → Fin ℓ_ks → Fin n → ZMod q)
    (e_ksk : Fin d → Fin ℓ_ks → ℤ) (heksk : ∀ j r, |e_ksk j r| ≤ B_lweks) :
    decide (ZMod.modulusSwitch p
      ((pbs b_g b_ks
        (fun i => rgswEncrypt b_g S (if s_in i then 1 else 0) (a_bk₀ i) (a_bk₁ i)
          (bkErr.1 i) (bkErr.2 i))
        { entries := fun j r =>
            lweEncrypt (binarySecret q s_in) (a_ksk j r)
              (2 ^ (r.val * b_ks) * S.coeffs j + ↑(e_ksk j r)) }
        f (lweEncrypt (binarySecret q s_in) a_in
          ↑(↑m.val * ↑(q / (2 * d)) + ((q / 2 : ℕ) : ℤ)))).phase
        (binarySecret q s_in)) ≠ outMsg) = true := by
  have hwt : BitString.weight s_in ≤ n := by
    simpa only [BitString.weight, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_le Finset.univ (fun i => s_in i = true)
  have htol' : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * ↑d / ↑q * |(0 : ℚ)| + ↑(m + (d : ZMod (2 * d))).val * ↑(q % (2 * d)) / ↑q +
        (1 + ↑(BitString.weight s_in)) / 2 →
      f ((m + d) + ↑δ) = f (m + d) := by
    intro δ hδ
    rw [Nat.mod_eq_zero_of_dvd hdq] at hδ
    simp only [abs_zero, mul_zero, zero_div, add_zero, zero_add, Nat.cast_zero] at hδ
    rw [show (m + (d : ZMod (2 * d))) + (δ : ZMod (2 * d)) = (m + δ) + d by ring, hf, hf]
    exact congrArg Neg.neg (htol δ (hδ.trans (by gcongr)))
  have hdec := (pbs_decode_correct_of_scaled b_g b_ks B_rgsw B_lweks hq_bg hq_ks S s_in _ _ _
    (fun i => isRGSW_rgswEncrypt b_g S _ (a_bk₀ i) (a_bk₁ i) (bkErr.1 i) (bkErr.2 i))
    (fun k j i => (hbkErr k j i).1) (fun k j i => (hbkErr k j i).2)
    { entries := fun j r =>
        lweEncrypt (binarySecret q s_in) (a_ksk j r)
          (2 ^ (r.val * b_ks) * S.coeffs j + ↑(e_ksk j r)) }
    e_ksk (fun j r => phase_lweEncrypt _ _ _) heksk f hf _ (m + d) 0
    (halfModulus_lwe_phase hdq m a_in s_in) htol' (-outMsg)
    (neg_mul_div_zmod hpq f hf m outMsg hfout) hmargin).1
  rw [hdec]
  exact decide_eq_true hne.symm

/-- Exact `= 1` bootstrapping input-overflow break: when `2 * d ∣ q`, `p ∣ q`, `outMsg ≠ -outMsg`,
and `inErrLaw` injects the half-modulus shift `q / 2`, `pbsDecodeErrorGame` outputs failure
with probability `1` for every mask and key in support. -/
theorem succProbability_pbsDecodeErrorGame_halfModulus_eq_one {d q ℓ ℓ_ks n p : ℕ} [NeZero d]
    [NeZero q] (b_g b_ks B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hdq : 2 * d ∣ q) (hpq : p ∣ q)
    (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hbk_supp : ∀ bkErr ∈ bkErrLaw.support,
      ∀ k j i, |(bkErr.1 k j).coeffs i| ≤ B_rgsw ∧ |(bkErr.2 k j).coeffs i| ≤ B_rgsw)
    (hksk_supp : ∀ e_ksk ∈ kskErrLaw.support, ∀ j r, |e_ksk j r| ≤ B_lweks)
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfout : f m = (↑(↑outMsg.val * ↑(q / p) : ℤ) : ZMod q))
    (hne : outMsg ≠ -outMsg)
    (hmargin : pbsNoiseMarginOK n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks p q)
    (htol : ∀ δ : ℤ, |(δ : ℚ)| ≤ (1 + ↑n) / 2 → f (m + ↑δ) = f m) :
    (pbsDecodeErrorGame b_g b_ks sInLaw sRLWELaw (PMF.pure ((q / 2 : ℕ) : ℤ)) bkErrLaw
      kskErrLaw f m outMsg).succProbability = 1 := by
  have : NeZero p := ⟨fun hp => by
    subst hp
    rw [zero_dvd_iff] at hpq
    exact NeZero.ne q hpq⟩
  have hfail :
      pbsDecodeErrorGame b_g b_ks sInLaw sRLWELaw (PMF.pure ((q / 2 : ℕ) : ℤ)) bkErrLaw
        kskErrLaw f m outMsg = PMF.pure true := by
    unfold pbsDecodeErrorGame tfheEvalKeyLaw bkLaw lweKskLaw
    simp only [pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s_in _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun S _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun a_in _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun a_bk₀ _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun a_bk₁ _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun bkErr hbkM =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun a_ksk _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun e_ksk hkskM => ?_
    exact congrArg PMF.pure (halfModulus_pbs_eq_true b_g b_ks B_rgsw B_lweks hdq hpq hq_bg hq_ks
      f hf m outMsg hfout hne hmargin htol s_in S a_in a_bk₀ a_bk₁ bkErr (hbk_supp bkErr hbkM)
      a_ksk e_ksk (hksk_supp e_ksk hkskM))
  rw [hfail]
  simp [Game.succProbability]

end Cslib.Crypto.RLWE.TFHE
