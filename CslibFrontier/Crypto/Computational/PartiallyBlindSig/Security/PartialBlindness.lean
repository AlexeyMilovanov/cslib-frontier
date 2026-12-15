/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PartiallyBlindSig.Scheme
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Tactic.Negligible

/-!
# Adaptive interactive two-session partial blindness for Abe–Okamoto signatures

This module establishes adaptive interactive two-session partial blindness for the Abe–Okamoto
CRYPTO 2000 partially blind Schnorr-OR signature construction over a `PrimeOrderGroupFamily`,
together with a sharp boundary refutation showing that the shared-tag condition `z₀ = z₁` is
necessary:

1. **Exact ideal partial blindness (`pbsTwoSessionWordIdealView_false_eq_true`)**: for any shared
   canonical tag `z`, any messages `(m₀, m₁)`, any hash function `H`, and **any** stateful adaptive
   malicious word signer `PbsWordBlindSigner` (without requiring `ViewValid` from the signer or
   any efficiency bound on the signer or distinguisher), swapping `(m₀, m₁)` induces identical
   `PbsWordBlindnessView` distributions in the ideal blinding model (`0` advantage).
2. **Concrete and asymptotic word-level partial blindness (`closeTo_pbsTwoSessionWordView`,
   `advantage_pbsTwoSessionWordGame_le`, `negligible_pbsTwoSessionWordGame`)**: with
   `F.pbsSampleBlindingCoins n d`, the real view stays within statistical distance `8 / 2 ^ n` of
   the ideal view, giving distinguishing advantage at most `16 / 2 ^ n` and negligible advantage
   asymptotically.
3. **Shared-tag necessity (`not_partialBlindness_diffTag`)**: whenever `z₀ ≠ z₁`, there exist
   `(pk, m₀, m₁, H, signer, D)` achieving exact distinguishing advantage `1` at every security
   parameter `n`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.PbsWordBlindSigner`: stateful adaptive malicious signer in
  the two-session word-level partial blindness experiment.
* `Cslib.Crypto.PrimeOrderGroupFamily.PbsWordBlindnessView`: full distinguisher view (both blinded
  challenges, final signer state, and canonical-order output signatures on valid transcripts).
* `Cslib.Crypto.PrimeOrderGroupFamily.pbsTwoSessionWordIdealView`,
  `Cslib.Crypto.PrimeOrderGroupFamily.pbsTwoSessionDiffTagWordView`,
  `Cslib.Crypto.PrimeOrderGroupFamily.pbsTwoSessionWordView`,
  `Cslib.Crypto.PrimeOrderGroupFamily.pbsTwoSessionWordGame`: ideal, general-tag, shared-tag, and
  distinguisher partial blindness experiments.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.pbsTwoSessionWordIdealView_false_eq_true`: exact (`0`
  advantage) ideal two-session partial blindness.
* `Cslib.Crypto.PrimeOrderGroupFamily.closeTo_pbsTwoSessionWordView`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_pbsTwoSessionWordGame_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.negligible_pbsTwoSessionWordGame`: statistical-distance,
  concrete advantage (`≤ 16 / 2 ^ n`), and asymptotic negligibility bounds.
* `Cslib.Crypto.PrimeOrderGroupFamily.not_partialBlindness_diffTag`: exact advantage-`1` boundary
  refutation when the two sessions use distinct tags `z₀ ≠ z₁`.

## Implementation notes

The proof of `pbsTwoSessionWordIdealView_false_eq_true` never relies on the signer following the
protocol. Given any fixed session commitments and responses, we exchange the `tsum` over the
signer's adaptive responses with the finite sum over blinding coins `(bc₀, bc₁)`
(`tsum_wordView_reorder`) and evaluate the inner blinding-coin mass directly
(`sessionPairMass_factor`):

* When both transcripts fail `wordViewValid`, the bijection `blindChallengeEquiv` shows each
  blinded challenge is individually uniform in `ZMod q` (`sum_wordBlindChallenge_eq`), so the
  output mass `(q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹` on `sigs = none` is independent of `(m₀, m₁)`.
* When both transcripts pass `wordViewValid`, `matchBlinding` uniquely determines the blinding
  coins matching any candidate canonical valid signature `SessionAcceptsSig`
  (`sum_wordBlindChallenge_unblind_eq`), so the joint mass factors symmetrically in `(m₀, m₁)`
  (`sessionPairMass_symm`).

## References

* Masayuki Abe and Tatsuaki Okamoto, *Provably Secure Partially Blind Signatures*, CRYPTO 2000.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 19.6.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.PartiallyBlindSig
open scoped ENNReal NNReal

/-- An arbitrary stateful randomized cheating signer engaging in two sequential blind-signing
sessions (`init` produces session-0 commitment, `resp0` responds to blinded challenge `e₀` and
picks session-1 commitment, `resp1` responds to blinded challenge `e₁` and final state). -/
structure PbsWordBlindSigner (G St₀ St₁ St₂ : Type) where
  /-- Initial commitment and state for session `0`. -/
  init : PMF (CommitPair G × St₀)
  /-- Response to session `0` challenge `e₀` together with session `1` commitment and state. -/
  resp0 : St₀ → List Bool → PMF (PbsSignerRespWord × CommitPair G × St₁)
  /-- Response to session `1` challenge `e₁` and final adversary state. -/
  resp1 : St₁ → List Bool → PMF (PbsSignerRespWord × St₂)

/-- Complete distinguisher view in the two-session partial blindness experiment: both blinded
challenges sent to the signer, the signer's final state, and canonical-order `(m₀, m₁)` output
signatures when both sessions satisfy `pbsViewValidWord` (or `none` on cheat/abort). -/
structure PbsWordBlindnessView (St₂ : Type) where
  /-- Blinded challenge sent in session `0`. -/
  chal₀ : List Bool
  /-- Blinded challenge sent in session `1`. -/
  chal₁ : List Bool
  /-- Final internal state of the malicious signer. -/
  st : St₂
  /-- Unblinded signatures `(sig_m₀, sig_m₁)` if both sessions pass `pbsViewValidWord`. -/
  sigs : Option (PbsSignatureWord × PbsSignatureWord)

variable (F : PrimeOrderGroupFamily)

/-! ### Ideal and word-level two-session blindness games -/

private def wordBlindChallenge (d : F.Desc) (pk z : F.Carrier d)
    (msg : List Bool) (H : List Bool → List Bool) (cm : CommitPair (F.Carrier d))
    (bc : BlindingCoins (F.order d)) : ZMod (F.order d) :=
  blindChallenge (fun a b z' m => ofBits (H (encPbsHashInput (F.toPbsCommitPairWord d ⟨a, b⟩,
    F.encode d z', m)))) (F.generator d) pk z msg cm bc

private def wordBlindChallengeWord (d : F.Desc) (pk z : F.Carrier d)
    (msg : List Bool) (H : List Bool → List Bool) (cm : CommitPair (F.Carrier d))
    (bc : BlindingCoins (F.order d)) : List Bool :=
  (wordBlindChallenge F d pk z msg H cm bc).val.bits

private def wordUnblind (d : F.Desc) (resp : PbsSignerRespWord)
    (bc : BlindingCoins (F.order d)) : PbsSignatureWord :=
  F.toPbsSignatureWord d (unblind (F.decodePbsSignerResp d resp) bc)

private def wordViewValid (d : F.Desc) (pk z : F.Carrier d)
    (cm : CommitPair (F.Carrier d)) (e : List Bool) (resp : PbsSignerRespWord) : Bool :=
  F.pbsViewValidWord d (F.encode d pk) (F.encode d z) (F.toPbsCommitPairWord d cm) e resp

private def wordViewSigs (d : F.Desc) (pk z : F.Carrier d)
    (cm₀ cm₁ : CommitPair (F.Carrier d)) (c₀ c₁ : List Bool)
    (r₀ r₁ : PbsSignerRespWord) (bc₀ bc₁ : BlindingCoins (F.order d))
    (swap : Bool) : Option (PbsSignatureWord × PbsSignatureWord) :=
  if wordViewValid F d pk z cm₀ c₀ r₀ && wordViewValid F d pk z cm₁ c₁ r₁ then
    some (cond swap (wordUnblind F d r₁ bc₁, wordUnblind F d r₀ bc₀)
      (wordUnblind F d r₀ bc₀, wordUnblind F d r₁ bc₁))
  else
    none

private theorem pbsBlindChallengeWord_eq_ideal (d : F.Desc) (eps : List Bool)
    (bcW : PbsBlindingCoinsWord) :
    F.pbsBlindChallengeWord d eps bcW =
      (((ofBits eps : ZMod (F.order d)) - (F.decodePbsBlindingCoins d bcW).t₂ -
        (F.decodePbsBlindingCoins d bcW).t₄).val).bits := by
  have hmod : (ofBits eps + (F.order d - ofBits bcW.t₂ % F.order d) +
      (F.order d - ofBits bcW.t₄ % F.order d)) % F.order d =
      ((ofBits eps : ZMod (F.order d)) - (F.decodePbsBlindingCoins d bcW).t₂ -
        (F.decodePbsBlindingCoins d bcW).t₄).val := by
    rw [← ZMod.val_natCast (n := F.order d)]
    congr 1
    simp [decodePbsBlindingCoins, Nat.cast_add, ZMod.natCast_sub_mod_eq_neg, ← sub_eq_add_neg]
  dsimp only [pbsBlindChallengeWord]
  rw [hmod]

/-- Ideal two-session adaptive partial blindness view using exact uniform blinding coins on
`ZMod (F.order d)`. -/
noncomputable def pbsTwoSessionWordIdealView (d : F.Desc) (pk z : F.Carrier d)
    (m₀ m₁ : List Bool) (H : List Bool → List Bool) {St₀ St₁ St₂ : Type}
    (signer : PbsWordBlindSigner (F.Carrier d) St₀ St₁ St₂) (b : Bool) :
    PMF (PbsWordBlindnessView St₂) := do
  let msg₀ := if b then m₁ else m₀
  let msg₁ := if b then m₀ else m₁
  let ⟨cm₀, st₀⟩ ← signer.init
  let bc₀ ← PMF.uniformOfFintype (BlindingCoins (F.order d))
  let e₀ := wordBlindChallengeWord F d pk z msg₀ H cm₀ bc₀
  let ⟨resp₀, cm₁, st₁⟩ ← signer.resp0 st₀ e₀
  let bc₁ ← PMF.uniformOfFintype (BlindingCoins (F.order d))
  let e₁ := wordBlindChallengeWord F d pk z msg₁ H cm₁ bc₁
  let ⟨resp₁, st₂⟩ ← signer.resp1 st₁ e₁
  let ok := wordViewValid F d pk z cm₀ e₀ resp₀ && wordViewValid F d pk z cm₁ e₁ resp₁
  let s₀ := wordUnblind F d resp₀ bc₀
  let s₁ := wordUnblind F d resp₁ bc₁
  return ⟨e₀, e₁, st₂, if ok then some (if b then (s₁, s₀) else (s₀, s₁)) else none⟩

/-- Real word-level two-session adaptive partial blindness view with explicit session tags
`(z₀, z₁)`, used to show both shared-tag blindness (`z₀ = z₁`) and the distinct-tag refutation. -/
noncomputable def pbsTwoSessionDiffTagWordView (n : ℕ) (d : F.Desc)
    (pk z₀ z₁ : F.Carrier d) (m₀ m₁ : List Bool) (H : List Bool → List Bool) {St₀ St₁ St₂ : Type}
    (signer : PbsWordBlindSigner (F.Carrier d) St₀ St₁ St₂) (b : Bool) :
    PMF (PbsWordBlindnessView St₂) := do
  let msg₀ := if b then m₁ else m₀
  let msg₁ := if b then m₀ else m₁
  let ⟨cm₀, st₀⟩ ← signer.init
  let bc₀ ← ProbComp.eval (F.pbsSampleBlindingCoins n d)
  let cm'₀ := F.pbsBlindCommitWord d (F.encode d pk) (F.encode d z₀)
    (F.toPbsCommitPairWord d cm₀) bc₀
  let e₀ := F.pbsBlindChallengeWord d (H (encPbsHashInput (cm'₀, F.encode d z₀, msg₀))) bc₀
  let ⟨resp₀, cm₁, st₁⟩ ← signer.resp0 st₀ e₀
  let bc₁ ← ProbComp.eval (F.pbsSampleBlindingCoins n d)
  let cm'₁ := F.pbsBlindCommitWord d (F.encode d pk) (F.encode d z₁)
    (F.toPbsCommitPairWord d cm₁) bc₁
  let e₁ := F.pbsBlindChallengeWord d (H (encPbsHashInput (cm'₁, F.encode d z₁, msg₁))) bc₁
  let ⟨resp₁, st₂⟩ ← signer.resp1 st₁ e₁
  let ok := F.pbsViewValidWord d (F.encode d pk) (F.encode d z₀)
      (F.toPbsCommitPairWord d cm₀) e₀ resp₀ &&
    F.pbsViewValidWord d (F.encode d pk) (F.encode d z₁)
      (F.toPbsCommitPairWord d cm₁) e₁ resp₁
  let s₀ := F.pbsUnblindWord d resp₀ bc₀
  let s₁ := F.pbsUnblindWord d resp₁ bc₁
  return ⟨e₀, e₁, st₂, if ok then some (if b then (s₁, s₀) else (s₀, s₁)) else none⟩

/-- Real word-level two-session adaptive partial blindness view on a shared tag `z`. -/
@[expose] noncomputable def pbsTwoSessionWordView (n : ℕ) (d : F.Desc) (pk z : F.Carrier d)
    (m₀ m₁ : List Bool) (H : List Bool → List Bool) {St₀ St₁ St₂ : Type}
    (signer : PbsWordBlindSigner (F.Carrier d) St₀ St₁ St₂) (b : Bool) :
    PMF (PbsWordBlindnessView St₂) :=
  F.pbsTwoSessionDiffTagWordView n d pk z z m₀ m₁ H signer b

/-- Boolean partial-blindness distinguishing experiment for a distinguisher `D`. -/
@[expose] noncomputable def pbsTwoSessionWordGame (n : ℕ) (d : F.Desc) (pk z : F.Carrier d)
    (m₀ m₁ : List Bool) (H : List Bool → List Bool) {St₀ St₁ St₂ : Type}
    (signer : PbsWordBlindSigner (F.Carrier d) St₀ St₁ St₂)
    (D : PbsWordBlindnessView St₂ → Game) (b : Bool) : Game :=
  (F.pbsTwoSessionWordView n d pk z m₀ m₁ H signer b).bind D

/-! ### Exact blinding-coin mass factorization -/

section MassAnalysis

variable (d : F.Desc) (pk z : F.Carrier d)

/-- Bijection showing that for fixed `(pk, z, msg, H, cm)`, the blinded challenge is uniformly
distributed over `ZMod (F.order d)` when blinding coins are uniform. -/
private noncomputable def blindChallengeEquiv (msg : List Bool) (H : List Bool → List Bool)
    (cm : CommitPair (F.Carrier d)) :
    BlindingCoins (F.order d) ≃
      (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)) :=
  let x := Classical.choose (F.smul_generator_surjective d pk)
  have hx : x • F.generator d = pk := Classical.choose_spec (F.smul_generator_surjective d pk)
  let h : CommitPair (F.Carrier d) → ZMod (F.order d) := fun cm' =>
    ofBits (H (encPbsHashInput (F.toPbsCommitPairWord d cm', F.encode d z, msg)))
  { toFun := fun bc =>
      (bc.t₁ + x * bc.t₂, bc.t₃, bc.t₄, wordBlindChallenge F d pk z msg H cm bc)
    invFun := fun ⟨u, t₃, t₄, e⟩ =>
      let cm' : CommitPair (F.Carrier d) :=
        ⟨cm.a + u • F.generator d, cm.b + t₃ • F.generator d + t₄ • z⟩
      let t₂ := h cm' - e - t₄
      ⟨u - x * t₂, t₂, t₃, t₄⟩
    left_inv := fun ⟨t₁, t₂, t₃, t₄⟩ => by
      have hcm : (⟨cm.a + (t₁ + x * t₂) • F.generator d,
          cm.b + t₃ • F.generator d + t₄ • z⟩ : CommitPair (F.Carrier d)) =
          blindCommit (F.generator d) pk z cm ⟨t₁, t₂, t₃, t₄⟩ := by
        ext
        · simp only [blindCommit, ← hx]
          module
        · simp [blindCommit, add_assoc]
      have ht₂ : h ⟨cm.a + (t₁ + x * t₂) • F.generator d,
          cm.b + t₃ • F.generator d + t₄ • z⟩ -
          wordBlindChallenge F d pk z msg H cm ⟨t₁, t₂, t₃, t₄⟩ - t₄ = t₂ := by
        have hh : wordBlindChallenge F d pk z msg H cm ⟨t₁, t₂, t₃, t₄⟩ =
            h (blindCommit (F.generator d) pk z cm ⟨t₁, t₂, t₃, t₄⟩) - t₂ - t₄ := rfl
        rw [hcm, hh]
        ring
      ext <;> simp [ht₂]
    right_inv := fun ⟨u, t₃, t₄, e⟩ => by
      let cm' : CommitPair (F.Carrier d) :=
        ⟨cm.a + u • F.generator d, cm.b + t₃ • F.generator d + t₄ • z⟩
      let t₂ := h cm' - e - t₄
      have hcm : blindCommit (F.generator d) pk z cm ⟨u - x * t₂, t₂, t₃, t₄⟩ = cm' := by
        ext
        · simp only [blindCommit, cm', ← hx]
          module
        · simp [blindCommit, cm', add_assoc]
      have he : wordBlindChallenge F d pk z msg H cm ⟨u - x * t₂, t₂, t₃, t₄⟩ = e := by
        change h (blindCommit (F.generator d) pk z cm ⟨u - x * t₂, t₂, t₃, t₄⟩) - t₂ - t₄ = e
        rw [hcm]
        dsimp only [t₂]
        ring
      refine Prod.ext (by simp) (Prod.ext rfl (Prod.ext rfl he)) }

private theorem sum_wordBlindChallenge_eq (msg : List Bool) (H : List Bool → List Bool)
    (cm : CommitPair (F.Carrier d)) (e : ZMod (F.order d)) :
    ∑ bc : BlindingCoins (F.order d),
      (if wordBlindChallenge F d pk z msg H cm bc = e then
        (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc else 0) =
      (F.order d : ℝ≥0∞)⁻¹ := by
  classical
  let eqv := blindChallengeEquiv F d pk z msg H cm
  let indicator :
      ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d) → ℝ≥0∞
    | (_, _, _, e') =>
      if e' = e then (Fintype.card (BlindingCoins (F.order d)) : ℝ≥0∞)⁻¹ else 0
  have hmem : ∀ bc : BlindingCoins (F.order d),
      (if wordBlindChallenge F d pk z msg H cm bc = e then
        (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc else 0) =
      indicator (eqv bc) := fun bc => by
    simp [PMF.uniformOfFintype_apply, indicator, eqv, blindChallengeEquiv]
  rw [Fintype.sum_equiv eqv _ indicator hmem]
  -- Collapse the three free coordinates (`ZMod q` each) and evaluate the indicator on `e`.
  simp only [indicator, Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, card_blindingCoins,
    Nat.cast_pow]
  have hq : (F.order d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
  have hqtop : (F.order d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc
    (F.order d : ℝ≥0∞) * ((F.order d : ℝ≥0∞) * ((F.order d : ℝ≥0∞) *
        ((F.order d : ℝ≥0∞) ^ 4)⁻¹))
      = (F.order d : ℝ≥0∞) ^ 3 * (((F.order d : ℝ≥0∞) ^ 3 * (F.order d : ℝ≥0∞))⁻¹) := by
        rw [pow_succ]
        ring
    _ = ((F.order d : ℝ≥0∞) ^ 3 * ((F.order d : ℝ≥0∞) ^ 3)⁻¹) * (F.order d : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.mul_inv (Or.inl (pow_ne_zero 3 hq)) (Or.inl (ENNReal.pow_ne_top hqtop))]
        ring
    _ = 1 * (F.order d : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.mul_inv_cancel (pow_ne_zero 3 hq) (ENNReal.pow_ne_top hqtop)]
    _ = (F.order d : ℝ≥0∞)⁻¹ := one_mul _

private theorem verify_unblind_of_viewValid (msg : List Bool) (H : List Bool → List Bool)
    (cm : CommitPair (F.Carrier d)) (resp : SignerResp (F.order d))
    (bc : BlindingCoins (F.order d))
    (hv : ViewValid (F.generator d) pk z cm
      (wordBlindChallenge F d pk z msg H cm bc) resp) :
    PartiallyBlindSig.verify (fun a b z' m => ofBits (H (encPbsHashInput
      (F.toPbsCommitPairWord d ⟨a, b⟩, F.encode d z', m)))) (F.generator d) pk z msg
      (unblind resp bc) := by
  have hrec : reconCommit (F.generator d) pk z (unblind resp bc) =
      blindCommit (F.generator d) pk z cm bc := by
    ext
    · simp only [reconCommit, unblind, blindCommit, hv.commitA_eq]
      module
    · simp only [reconCommit, unblind, blindCommit, hv.commitB_eq]
      module
  dsimp only [PartiallyBlindSig.verify]
  rw [hrec]
  simp only [unblind]
  calc
    (resp.c + bc.t₂) + (resp.d + bc.t₄)
      = (resp.c + resp.d) + bc.t₂ + bc.t₄ := by ring
    _ = wordBlindChallenge F d pk z msg H cm bc + bc.t₂ + bc.t₄ := by rw [hv.chal_eq]
    _ = _ := by
        simp only [wordBlindChallenge, blindChallenge]
        ring

/-- A word signature `sig` is accepted by a session on `(pk, z, msg, H)` when it is canonically
encoded and its decoded scalars satisfy `PartiallyBlindSig.verify`. -/
private structure SessionAcceptsSig (msg : List Bool) (H : List Bool → List Bool)
    (sig : PbsSignatureWord) : Prop where
  canonical : F.toPbsSignatureWord d (F.decodePbsSignature d sig) = sig
  valid : verify (fun a b z' m => ofBits (H (encPbsHashInput
    (F.toPbsCommitPairWord d ⟨a, b⟩, F.encode d z', m)))) (F.generator d) pk z msg
    (F.decodePbsSignature d sig)

private theorem sum_wordBlindChallenge_unblind_eq (msg : List Bool) (H : List Bool → List Bool)
    (cm : CommitPair (F.Carrier d)) (e : ZMod (F.order d)) (resp : PbsSignerRespWord)
    (hv : wordViewValid F d pk z cm e.val.bits resp = true) (sig : PbsSignatureWord) :
    ∑ bc : BlindingCoins (F.order d),
      (if wordBlindChallenge F d pk z msg H cm bc = e ∧ wordUnblind F d resp bc = sig then
        (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc else 0) =
      @ite ℝ≥0∞ (SessionAcceptsSig F d pk z msg H sig) (Classical.propDecidable _)
        ((F.order d : ℝ≥0∞) ^ 4)⁻¹ 0 := by
  classical
  have hvv : ViewValid (F.generator d) pk z cm e (F.decodePbsSignerResp d resp) := by
    have h0 := (F.pbsViewValidWord_eq_true_iff d pk z cm e.val.bits resp).mp hv
    simpa [ofBits_bits, ZMod.natCast_zmod_val] using h0
  by_cases hsig : SessionAcceptsSig F d pk z msg H sig
  · -- Accepted canonical signature: `matchBlinding` picks out the unique blinding tuple.
    simp only [hsig, ↓reduceIte]
    let sig' := F.decodePbsSignature d sig
    have hinj : ∀ bc : BlindingCoins (F.order d),
        (wordBlindChallenge F d pk z msg H cm bc = e ∧ wordUnblind F d resp bc = sig) ↔
          bc = matchBlinding (F.decodePbsSignerResp d resp) sig' := fun bc => by
      constructor
      · rintro ⟨_, h2⟩
        have h3 : unblind (F.decodePbsSignerResp d resp) bc = sig' := by
          have := congrArg (F.decodePbsSignature d) h2
          simpa only [wordUnblind, decodePbsSignature_toWord, sig'] using this
        exact eq_matchBlinding_of_unblind h3
      · rintro rfl
        exact ⟨blindChallenge_matchBlinding hvv hsig.valid,
          by simp [wordUnblind, unblind_matchBlinding, sig', hsig.canonical]⟩
    simp [hinj, PMF.uniformOfFintype_apply, card_blindingCoins]
  · -- Non-canonical or invalid signature: no blinding tuple can produce it.
    simp only [hsig, ↓reduceIte]
    refine Finset.sum_eq_zero fun bc _ => ite_eq_right_iff.mpr fun hc => absurd hc ?_
    rintro ⟨he, rfl⟩
    apply hsig
    refine ⟨by simp [wordUnblind, decodePbsSignature_toWord], ?_⟩
    simp only [wordUnblind, decodePbsSignature_toWord]
    exact verify_unblind_of_viewValid F d pk z msg H cm (F.decodePbsSignerResp d resp) bc
      (he ▸ hvv)

private theorem sum_wordBlindChallengeWord_eq_canonical (msg : List Bool)
    (H : List Bool → List Bool) (cm : CommitPair (F.Carrier d)) (c : List Bool)
    (P : BlindingCoins (F.order d) → ℝ≥0∞) :
    (∑ bc : BlindingCoins (F.order d),
      if wordBlindChallengeWord F d pk z msg H cm bc = c then P bc else 0) =
    if (ofBits c : ZMod (F.order d)).val.bits = c then
      ∑ bc : BlindingCoins (F.order d),
        if wordBlindChallenge F d pk z msg H cm bc = ofBits c then P bc else 0
    else 0 := by
  by_cases h : (ofBits c : ZMod (F.order d)).val.bits = c
  · simp only [h, ↓reduceIte]
    refine Finset.sum_congr rfl fun bc _ => ?_
    have heq : (wordBlindChallengeWord F d pk z msg H cm bc = c) ↔
        (wordBlindChallenge F d pk z msg H cm bc = ofBits c) := by
      constructor
      · intro hw
        simpa only [wordBlindChallengeWord, ofBits_bits, ZMod.natCast_zmod_val] using
          congrArg (fun l : List Bool => (ofBits l : ZMod (F.order d))) hw
      · intro he
        simp only [wordBlindChallengeWord, he, h]
    simp [heq]
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun bc _ => ite_eq_right_iff.mpr fun hw => absurd ?_ h
    have h2 : (wordBlindChallenge F d pk z msg H cm bc : ZMod (F.order d)) = ofBits c := by
      simpa only [wordBlindChallengeWord, ofBits_bits, ZMod.natCast_zmod_val] using
        congrArg (fun l : List Bool => (ofBits l : ZMod (F.order d))) hw
    rw [← h2, ← hw]
    rfl

private theorem sessionPairMass_eval (ma mb : List Bool) (H : List Bool → List Bool)
    (cm₀ cm₁ : CommitPair (F.Carrier d)) (c₀ c₁ : List Bool)
    (r₀ r₁ : PbsSignerRespWord) (sa sb : PbsSignatureWord)
    (hc₀ : (ofBits c₀ : ZMod (F.order d)).val.bits = c₀)
    (hc₁ : (ofBits c₁ : ZMod (F.order d)).val.bits = c₁)
    (hv₀ : wordViewValid F d pk z cm₀ c₀ r₀ = true)
    (hv₁ : wordViewValid F d pk z cm₁ c₁ r₁ = true) :
    (∑ bc₀ : BlindingCoins (F.order d),
      if wordBlindChallenge F d pk z ma H cm₀ bc₀ = ofBits c₀ then
        (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ *
          (∑ bc₁ : BlindingCoins (F.order d),
            if wordBlindChallenge F d pk z mb H cm₁ bc₁ = ofBits c₁ then
              (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ *
                (if wordUnblind F d r₀ bc₀ = sa ∧ wordUnblind F d r₁ bc₁ = sb
                 then (1 : ℝ≥0∞) else 0)
            else 0)
      else 0) =
      @ite ℝ≥0∞ (SessionAcceptsSig F d pk z ma H sa) (Classical.propDecidable _)
        ((F.order d : ℝ≥0∞) ^ 4)⁻¹ 0 *
      @ite ℝ≥0∞ (SessionAcceptsSig F d pk z mb H sb) (Classical.propDecidable _)
        ((F.order d : ℝ≥0∞) ^ 4)⁻¹ 0 := by
  have hS0 := sum_wordBlindChallenge_unblind_eq F d pk z ma H cm₀ (ofBits c₀) r₀
    (hc₀.symm ▸ hv₀) sa
  have hS1 := sum_wordBlindChallenge_unblind_eq F d pk z mb H cm₁ (ofBits c₁) r₁
    (hc₁.symm ▸ hv₁) sb
  -- Factor the inner session-1 sum out of `bc₀`.
  have hrw : ∀ bc₀,
      (∑ bc₁ : BlindingCoins (F.order d),
        if wordBlindChallenge F d pk z mb H cm₁ bc₁ = ofBits c₁ then
          (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ *
            (if wordUnblind F d r₀ bc₀ = sa ∧ wordUnblind F d r₁ bc₁ = sb
             then (1 : ℝ≥0∞) else 0)
        else 0) =
      if wordUnblind F d r₀ bc₀ = sa then
        ∑ bc₁ : BlindingCoins (F.order d),
          if wordBlindChallenge F d pk z mb H cm₁ bc₁ = ofBits c₁ ∧
              wordUnblind F d r₁ bc₁ = sb then
            (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ else 0
      else 0 := fun bc₀ => by
    by_cases hu : wordUnblind F d r₀ bc₀ = sa
    · simp only [hu, true_and, ite_true]
      refine Finset.sum_congr rfl fun bc₁ _ => ?_
      by_cases h1 : wordBlindChallenge F d pk z mb H cm₁ bc₁ = ofBits c₁ <;>
        by_cases h2 : wordUnblind F d r₁ bc₁ = sb <;> simp [h1, h2]
    · simp [hu]
  simp_rw [hrw, hS1]
  -- Evaluate the outer session-0 sum using `hS0`.
  have hrw0 :
      (∑ bc₀ : BlindingCoins (F.order d),
        if wordBlindChallenge F d pk z ma H cm₀ bc₀ = ofBits c₀ then
          (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ *
            (if wordUnblind F d r₀ bc₀ = sa then
              @ite ℝ≥0∞ (SessionAcceptsSig F d pk z mb H sb) (Classical.propDecidable _)
                ((F.order d : ℝ≥0∞) ^ 4)⁻¹ 0 else 0)
        else 0) =
      (∑ bc₀ : BlindingCoins (F.order d),
        if wordBlindChallenge F d pk z ma H cm₀ bc₀ = ofBits c₀ ∧
            wordUnblind F d r₀ bc₀ = sa then
          (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ else 0) *
        @ite ℝ≥0∞ (SessionAcceptsSig F d pk z mb H sb) (Classical.propDecidable _)
          ((F.order d : ℝ≥0∞) ^ 4)⁻¹ 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun bc₀ _ => ?_
    by_cases h1 : wordBlindChallenge F d pk z ma H cm₀ bc₀ = ofBits c₀ <;>
      by_cases h2 : wordUnblind F d r₀ bc₀ = sa <;> simp [h1, h2]
  rw [hrw0, hS0]

private theorem sessionPairMass_neg (ma mb : List Bool) (H : List Bool → List Bool)
    (cm₀ cm₁ : CommitPair (F.Carrier d)) (c₀ c₁ : List Bool)
    (r₀ r₁ : PbsSignerRespWord) (sigs : Option (PbsSignatureWord × PbsSignatureWord))
    (swap : Bool)
    (hok : ¬(wordViewValid F d pk z cm₀ c₀ r₀ = true ∧
      wordViewValid F d pk z cm₁ c₁ r₁ = true)) :
    (∑ bc₀ : BlindingCoins (F.order d),
      if wordBlindChallenge F d pk z ma H cm₀ bc₀ = ofBits c₀ then
        (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ *
          (∑ bc₁ : BlindingCoins (F.order d),
            if wordBlindChallenge F d pk z mb H cm₁ bc₁ = ofBits c₁ then
              (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ *
                (if wordViewSigs F d pk z cm₀ cm₁ c₀ c₁ r₀ r₁ bc₀ bc₁ swap = sigs
                 then (1 : ℝ≥0∞) else 0)
            else 0)
      else 0) =
    match sigs with | none => (F.order d : ℝ≥0∞)⁻¹ * (F.order d : ℝ≥0∞)⁻¹ | some _ => 0 := by
  have hnot : (wordViewValid F d pk z cm₀ c₀ r₀ && wordViewValid F d pk z cm₁ c₁ r₁) = false :=
    Bool.eq_false_iff.mpr fun h => hok (Bool.and_eq_true_iff.mp h)
  simp only [wordViewSigs, hnot, Bool.false_eq_true, ↓reduceIte]
  cases sigs with
  | none =>
    simp only [ite_true, mul_one]
    simp_rw [sum_wordBlindChallenge_eq]
    have hmul : (∑ bc₀ : BlindingCoins (F.order d),
        if wordBlindChallenge F d pk z ma H cm₀ bc₀ = ofBits c₀ then
          (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ * (F.order d : ℝ≥0∞)⁻¹
        else 0) =
        (∑ bc₀ : BlindingCoins (F.order d),
          if wordBlindChallenge F d pk z ma H cm₀ bc₀ = ofBits c₀ then
            (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ else 0) *
          (F.order d : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ => ?_
      split_ifs <;> simp
    rw [hmul, sum_wordBlindChallenge_eq]
  | some _ => simp only [reduceCtorEq, ↓reduceIte, mul_zero, ite_self, Finset.sum_const_zero]

private theorem sessionPairMass_factor (ma mb : List Bool) (H : List Bool → List Bool)
    (cm₀ cm₁ : CommitPair (F.Carrier d)) (c₀ c₁ : List Bool)
    (r₀ r₁ : PbsSignerRespWord) (sigs : Option (PbsSignatureWord × PbsSignatureWord))
    (swap : Bool) :
    (∑' bc₀ : BlindingCoins (F.order d), ∑' bc₁ : BlindingCoins (F.order d),
      (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ *
        ((PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ *
          (if wordBlindChallengeWord F d pk z ma H cm₀ bc₀ = c₀ ∧
              wordBlindChallengeWord F d pk z mb H cm₁ bc₁ = c₁ ∧
              wordViewSigs F d pk z cm₀ cm₁ c₀ c₁ r₀ r₁ bc₀ bc₁ swap = sigs
           then (1 : ℝ≥0∞) else 0))) =
    if (ofBits c₀ : ZMod (F.order d)).val.bits = c₀ then
      if (ofBits c₁ : ZMod (F.order d)).val.bits = c₁ then
        if wordViewValid F d pk z cm₀ c₀ r₀ = true ∧
            wordViewValid F d pk z cm₁ c₁ r₁ = true then
          match sigs with
          | none => 0
          | some (s₀, s₁) =>
            @ite ℝ≥0∞ (SessionAcceptsSig F d pk z ma H (if swap then s₁ else s₀))
              (Classical.propDecidable _) ((F.order d : ℝ≥0∞) ^ 4)⁻¹ 0 *
            @ite ℝ≥0∞ (SessionAcceptsSig F d pk z mb H (if swap then s₀ else s₁))
              (Classical.propDecidable _) ((F.order d : ℝ≥0∞) ^ 4)⁻¹ 0
        else match sigs with | none => (F.order d : ℝ≥0∞)⁻¹ * (F.order d : ℝ≥0∞)⁻¹ | some _ => 0
      else 0
    else 0 := by
  simp only [tsum_fintype]
  -- Pull the session-0 challenge filter outside the inner `bc₁` sum.
  have hinner : ∀ bc₀,
      (∑ bc₁ : BlindingCoins (F.order d),
        (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ *
          ((PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ *
            (if wordBlindChallengeWord F d pk z ma H cm₀ bc₀ = c₀ ∧
                wordBlindChallengeWord F d pk z mb H cm₁ bc₁ = c₁ ∧
                wordViewSigs F d pk z cm₀ cm₁ c₀ c₁ r₀ r₁ bc₀ bc₁ swap = sigs
             then (1 : ℝ≥0∞) else 0))) =
      if wordBlindChallengeWord F d pk z ma H cm₀ bc₀ = c₀ then
        (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ *
          (∑ bc₁ : BlindingCoins (F.order d),
            if wordBlindChallengeWord F d pk z mb H cm₁ bc₁ = c₁ then
              (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ *
                (if wordViewSigs F d pk z cm₀ cm₁ c₀ c₁ r₀ r₁ bc₀ bc₁ swap = sigs
                 then 1 else 0)
            else 0)
      else 0 := fun bc₀ => by
    by_cases h1 : wordBlindChallengeWord F d pk z ma H cm₀ bc₀ = c₀
    · simp only [h1, true_and, ite_true, Finset.mul_sum]
      refine Finset.sum_congr rfl fun bc₁ _ => ?_
      by_cases h2 : wordBlindChallengeWord F d pk z mb H cm₁ bc₁ = c₁ <;> simp [h2]
    · simp [h1]
  simp_rw [hinner, sum_wordBlindChallengeWord_eq_canonical]
  -- Case split on canonical challenge words and whether both views are valid.
  by_cases hc₀ : (ofBits c₀ : ZMod (F.order d)).val.bits = c₀
  · by_cases hc₁ : (ofBits c₁ : ZMod (F.order d)).val.bits = c₁
    · simp only [hc₀, hc₁, ↓reduceIte]
      by_cases hok : wordViewValid F d pk z cm₀ c₀ r₀ = true ∧
          wordViewValid F d pk z cm₁ c₁ r₁ = true
      · simp only [wordViewSigs, hok.1, hok.2, Bool.and_self, and_self, ↓reduceIte]
        cases sigs with
        | none =>
          simp only [reduceCtorEq, ↓reduceIte, mul_zero, ite_self, Finset.sum_const_zero]
        | some ss =>
          obtain ⟨s₀, s₁⟩ := ss
          simp only [Option.some.injEq]
          cases swap
          · simp only [Bool.false_eq_true, ite_false, Bool.cond_false, Prod.mk.injEq]
            exact sessionPairMass_eval F d pk z ma mb H cm₀ cm₁ c₀ c₁ r₀ r₁ s₀ s₁
              hc₀ hc₁ hok.1 hok.2
          · simp only [ite_true, Bool.cond_true, Prod.mk.injEq]
            simp_rw [and_comm (a := wordUnblind F d r₁ _ = s₀)]
            exact sessionPairMass_eval F d pk z ma mb H cm₀ cm₁ c₀ c₁ r₀ r₁ s₁ s₀
              hc₀ hc₁ hok.1 hok.2
      · simp only [hok, ↓reduceIte]
        exact sessionPairMass_neg F d pk z ma mb H cm₀ cm₁ c₀ c₁ r₀ r₁ sigs swap hok
    · simp only [hc₁, ↓reduceIte, mul_zero, ite_self, Finset.sum_const_zero]
  · simp only [hc₀, ↓reduceIte]

private theorem sessionPairMass_symm (m₀ m₁ : List Bool) (H : List Bool → List Bool)
    (cm₀ cm₁ : CommitPair (F.Carrier d)) (c₀ c₁ : List Bool)
    (r₀ r₁ : PbsSignerRespWord) (sigs : Option (PbsSignatureWord × PbsSignatureWord)) :
    (∑' bc₀ : BlindingCoins (F.order d), ∑' bc₁ : BlindingCoins (F.order d),
      (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ *
        ((PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ *
          (if wordBlindChallengeWord F d pk z m₀ H cm₀ bc₀ = c₀ ∧
              wordBlindChallengeWord F d pk z m₁ H cm₁ bc₁ = c₁ ∧
              wordViewSigs F d pk z cm₀ cm₁ c₀ c₁ r₀ r₁ bc₀ bc₁ false = sigs
           then (1 : ℝ≥0∞) else 0))) =
    (∑' bc₀ : BlindingCoins (F.order d), ∑' bc₁ : BlindingCoins (F.order d),
      (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ *
        ((PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ *
          (if wordBlindChallengeWord F d pk z m₁ H cm₀ bc₀ = c₀ ∧
              wordBlindChallengeWord F d pk z m₀ H cm₁ bc₁ = c₁ ∧
              wordViewSigs F d pk z cm₀ cm₁ c₀ c₁ r₀ r₁ bc₀ bc₁ true = sigs
           then (1 : ℝ≥0∞) else 0))) := by
  have hL := sessionPairMass_factor F d pk z m₀ m₁ H cm₀ cm₁ c₀ c₁ r₀ r₁ sigs false
  have hR := sessionPairMass_factor F d pk z m₁ m₀ H cm₀ cm₁ c₀ c₁ r₀ r₁ sigs true
  rw [hL, hR]
  cases sigs with
  | none => rfl
  | some ss => simp [mul_comm]

/-- Single-step mass of `pbsTwoSessionWordIdealView` after the signer's initial move `(cm₀, st₀)`.
-/
private noncomputable def twoSessionIdealMass (ma mb : List Bool) (H : List Bool → List Bool)
    {St₀ St₁ St₂ : Type} (signer : PbsWordBlindSigner (F.Carrier d) St₀ St₁ St₂)
    (cm₀ : CommitPair (F.Carrier d)) (st₀ : St₀) (c₀ c₁ : List Bool) (st₂ : St₂)
    (sigs : Option (PbsSignatureWord × PbsSignatureWord)) (swap : Bool) : ℝ≥0∞ :=
  ∑' bc₀ : BlindingCoins (F.order d), (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ *
    ∑' x : PbsSignerRespWord × CommitPair (F.Carrier d) × St₁,
      match x with
      | (r₀, cm₁, st₁) =>
        signer.resp0 st₀ (wordBlindChallengeWord F d pk z ma H cm₀ bc₀) (r₀, cm₁, st₁) *
          ∑' bc₁ : BlindingCoins (F.order d),
            (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ *
              ∑' y : PbsSignerRespWord × St₂,
                match y with
                | (r₁, st₂') =>
                  signer.resp1 st₁ (wordBlindChallengeWord F d pk z mb H cm₁ bc₁) (r₁, st₂') *
                    @ite ℝ≥0∞ (⟨c₀, c₁, st₂, sigs⟩ =
                      PbsWordBlindnessView.mk (wordBlindChallengeWord F d pk z ma H cm₀ bc₀)
                        (wordBlindChallengeWord F d pk z mb H cm₁ bc₁) st₂'
                        (wordViewSigs F d pk z cm₀ cm₁
                          (wordBlindChallengeWord F d pk z ma H cm₀ bc₀)
                          (wordBlindChallengeWord F d pk z mb H cm₁ bc₁) r₀ r₁ bc₀ bc₁ swap))
                      (Classical.propDecidable _) 1 0

/-- Pointwise summand equality allowing the signer's response probabilities to be pulled outside
the blinding-coin sums once challenges `(c₀, c₁)` and final state `st₂` are fixed. -/
private theorem wordViewTerm_reorder (ma mb : List Bool) (H : List Bool → List Bool)
    {St₀ St₁ St₂ : Type} (signer : PbsWordBlindSigner (F.Carrier d) St₀ St₁ St₂)
    (cm₀ : CommitPair (F.Carrier d)) (st₀ : St₀) (c₀ c₁ : List Bool) (st₂ : St₂)
    (sigs : Option (PbsSignatureWord × PbsSignatureWord)) (swap : Bool)
    (bc₀ bc₁ : BlindingCoins (F.order d))
    (r₀ : PbsSignerRespWord) (cm₁ : CommitPair (F.Carrier d)) (st₁ : St₁)
    (r₁ : PbsSignerRespWord) (st₂' : St₂) :
    (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ *
      (signer.resp0 st₀ (wordBlindChallengeWord F d pk z ma H cm₀ bc₀) (r₀, cm₁, st₁) *
        ((PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ *
          (signer.resp1 st₁ (wordBlindChallengeWord F d pk z mb H cm₁ bc₁) (r₁, st₂') *
            @ite ℝ≥0∞ (⟨c₀, c₁, st₂, sigs⟩ =
              PbsWordBlindnessView.mk (wordBlindChallengeWord F d pk z ma H cm₀ bc₀)
                (wordBlindChallengeWord F d pk z mb H cm₁ bc₁) st₂'
                (wordViewSigs F d pk z cm₀ cm₁
                  (wordBlindChallengeWord F d pk z ma H cm₀ bc₀)
                  (wordBlindChallengeWord F d pk z mb H cm₁ bc₁) r₀ r₁ bc₀ bc₁ swap))
              (Classical.propDecidable _) 1 0))) =
    signer.resp0 st₀ c₀ (r₀, cm₁, st₁) *
      (signer.resp1 st₁ c₁ (r₁, st₂') *
        (@ite ℝ≥0∞ (st₂' = st₂) (Classical.propDecidable _) 1 0) *
        ((PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ *
          ((PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ *
            (if wordBlindChallengeWord F d pk z ma H cm₀ bc₀ = c₀ ∧
                wordBlindChallengeWord F d pk z mb H cm₁ bc₁ = c₁ ∧
                wordViewSigs F d pk z cm₀ cm₁ c₀ c₁ r₀ r₁ bc₀ bc₁ swap = sigs
             then (1 : ℝ≥0∞) else 0)))) := by
  classical
  by_cases h0 : wordBlindChallengeWord F d pk z ma H cm₀ bc₀ = c₀
  · by_cases h1 : wordBlindChallengeWord F d pk z mb H cm₁ bc₁ = c₁
    · by_cases hs : st₂' = st₂
      · simp only [h0, h1, hs, PbsWordBlindnessView.mk.injEq, true_and, ↓reduceIte, mul_one]
        by_cases hsig : sigs = wordViewSigs F d pk z cm₀ cm₁ c₀ c₁ r₀ r₁ bc₀ bc₁ swap
        · simp only [hsig, ↓reduceIte]
          ac_rfl
        · simp only [hsig, Ne.symm hsig, ↓reduceIte, mul_zero]
      · simp [PbsWordBlindnessView.mk.injEq, hs, Ne.symm hs]
    · simp [PbsWordBlindnessView.mk.injEq, h1, Ne.symm h1]
  · simp [PbsWordBlindnessView.mk.injEq, h0, Ne.symm h0]

private theorem tsum_wordView_reorder (ma mb : List Bool) (H : List Bool → List Bool)
    {St₀ St₁ St₂ : Type} (signer : PbsWordBlindSigner (F.Carrier d) St₀ St₁ St₂)
    (cm₀ : CommitPair (F.Carrier d)) (st₀ : St₀) (c₀ c₁ : List Bool) (st₂ : St₂)
    (sigs : Option (PbsSignatureWord × PbsSignatureWord)) (swap : Bool) :
    twoSessionIdealMass F d pk z ma mb H signer cm₀ st₀ c₀ c₁ st₂ sigs swap =
      ∑' x : PbsSignerRespWord × CommitPair (F.Carrier d) × St₁,
        match x with
        | (r₀, cm₁, st₁) =>
          signer.resp0 st₀ c₀ (r₀, cm₁, st₁) *
            ∑' y : PbsSignerRespWord × St₂,
              match y with
              | (r₁, st₂') =>
                signer.resp1 st₁ c₁ (r₁, st₂') *
                  (@ite ℝ≥0∞ (st₂' = st₂) (Classical.propDecidable _) 1 0) *
                  ∑' bc₀ : BlindingCoins (F.order d), ∑' bc₁ : BlindingCoins (F.order d),
                    (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ *
                      ((PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ *
                        (if wordBlindChallengeWord F d pk z ma H cm₀ bc₀ = c₀ ∧
                            wordBlindChallengeWord F d pk z mb H cm₁ bc₁ = c₁ ∧
                            wordViewSigs F d pk z cm₀ cm₁ c₀ c₁ r₀ r₁ bc₀ bc₁ swap = sigs
                         then (1 : ℝ≥0∞) else 0)) := by
  classical
  let term : BlindingCoins (F.order d) →
      (PbsSignerRespWord × CommitPair (F.Carrier d) × St₁) →
      BlindingCoins (F.order d) → (PbsSignerRespWord × St₂) → ℝ≥0∞
    | bc₀, (r₀, cm₁, st₁), bc₁, (r₁, st₂') =>
      signer.resp0 st₀ c₀ (r₀, cm₁, st₁) *
        (signer.resp1 st₁ c₁ (r₁, st₂') *
          (@ite ℝ≥0∞ (st₂' = st₂) (Classical.propDecidable _) 1 0) *
          ((PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ *
            ((PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ *
              (if wordBlindChallengeWord F d pk z ma H cm₀ bc₀ = c₀ ∧
                  wordBlindChallengeWord F d pk z mb H cm₁ bc₁ = c₁ ∧
                  wordViewSigs F d pk z cm₀ cm₁ c₀ c₁ r₀ r₁ bc₀ bc₁ swap = sigs
               then (1 : ℝ≥0∞) else 0))))
  -- Push all scalar factors inside the nested `tsum`s and apply `wordViewTerm_reorder`.
  have hlhs : twoSessionIdealMass F d pk z ma mb H signer cm₀ st₀ c₀ c₁ st₂ sigs swap =
      ∑' bc₀, ∑' x, ∑' bc₁, ∑' y, term bc₀ x bc₁ y := by
    unfold twoSessionIdealMass
    refine tsum_congr fun bc₀ => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun ⟨r₀, cm₁, st₁⟩ => ?_
    simp only [← ENNReal.tsum_mul_left]
    refine tsum_congr fun bc₁ => tsum_congr fun ⟨r₁, st₂'⟩ => ?_
    exact wordViewTerm_reorder F d pk z ma mb H signer cm₀ st₀ c₀ c₁ st₂ sigs swap
      bc₀ bc₁ r₀ cm₁ st₁ r₁ st₂'
  -- Commute `(x, y)` outside `(bc₀, bc₁)` and pull the `bc`-independent factors back out.
  rw [hlhs, tsum_comm]
  refine tsum_congr fun ⟨r₀, cm₁, st₁⟩ => ?_
  calc
    (∑' bc₀, ∑' bc₁, ∑' y, term bc₀ (r₀, cm₁, st₁) bc₁ y)
      = ∑' y, ∑' bc₀, ∑' bc₁, term bc₀ (r₀, cm₁, st₁) bc₁ y := by
          refine (tsum_congr fun bc₀ => tsum_comm).trans ?_
          rw [tsum_comm]
    _ = _ := by
          simp only [← ENNReal.tsum_mul_left]
          refine tsum_congr fun ⟨r₁, st₂'⟩ => ?_
          simp only [term]

private theorem pbsTwoSessionWordIdealView_apply (m₀ m₁ : List Bool) (H : List Bool → List Bool)
    {St₀ St₁ St₂ : Type} (signer : PbsWordBlindSigner (F.Carrier d) St₀ St₁ St₂)
    (b : Bool) (v : PbsWordBlindnessView St₂) :
    F.pbsTwoSessionWordIdealView d pk z m₀ m₁ H signer b v =
      ∑' p : CommitPair (F.Carrier d) × St₀,
        signer.init p *
          twoSessionIdealMass F d pk z (if b then m₁ else m₀) (if b then m₀ else m₁) H signer
            p.1 p.2 v.chal₀ v.chal₁ v.st v.sigs b := by
  obtain ⟨c₀, c₁, st₂, sigs⟩ := v
  unfold pbsTwoSessionWordIdealView twoSessionIdealMass
  simp only [pmf_norm, PMF.bind_apply, PMF.pure_apply]
  refine tsum_congr fun ⟨cm₀, st₀⟩ => congrArg _ ?_
  refine tsum_congr fun bc₀ => congrArg _ ?_
  refine tsum_congr fun ⟨r₀, cm₁, st₁⟩ => congrArg _ ?_
  refine tsum_congr fun bc₁ => congrArg _ ?_
  refine tsum_congr fun ⟨r₁, st₂'⟩ => congrArg _ ?_
  cases b
  · simp only [Bool.false_eq_true, ite_false, wordViewSigs, Bool.cond_false]
    rfl
  · simp only [ite_true, wordViewSigs, Bool.cond_true]
    rfl

end MassAnalysis

/-- **Exact ideal two-session adaptive partial blindness**: against any arbitrary stateful
malicious word signer (no `ViewValid` hypothesis), `pbsTwoSessionWordIdealView` has identical
distribution whether `b = false` or `b = true`. -/
theorem pbsTwoSessionWordIdealView_false_eq_true (d : F.Desc) (pk z : F.Carrier d)
    (m₀ m₁ : List Bool) (H : List Bool → List Bool)
    {St₀ St₁ St₂ : Type} (signer : PbsWordBlindSigner (F.Carrier d) St₀ St₁ St₂) :
    F.pbsTwoSessionWordIdealView d pk z m₀ m₁ H signer false =
      F.pbsTwoSessionWordIdealView d pk z m₀ m₁ H signer true := by
  ext v
  rw [pbsTwoSessionWordIdealView_apply, pbsTwoSessionWordIdealView_apply]
  refine tsum_congr fun ⟨cm₀, st₀⟩ => congrArg _ ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [tsum_wordView_reorder, tsum_wordView_reorder]
  refine tsum_congr fun ⟨r₀, cm₁, st₁⟩ => ?_
  dsimp only
  refine congrArg _ (tsum_congr fun ⟨r₁, st₂'⟩ => ?_)
  dsimp only
  exact congrArg _ (sessionPairMass_symm F d pk z m₀ m₁ H cm₀ cm₁ v.chal₀ v.chal₁ r₀ r₁ v.sigs)

/-! ### Word-level and asymptotic partial blindness -/

/-- `pbsTwoSessionWordView` stays within statistical distance `8 / 2 ^ n` of
`pbsTwoSessionWordIdealView`. -/
theorem closeTo_pbsTwoSessionWordView (n : ℕ) (d : F.Desc) (pk z : F.Carrier d)
    (m₀ m₁ : List Bool) (H : List Bool → List Bool) {St₀ St₁ St₂ : Type}
    (signer : PbsWordBlindSigner (F.Carrier d) St₀ St₁ St₂) (b : Bool) :
    CloseTo (F.pbsTwoSessionWordView n d pk z m₀ m₁ H signer b)
      (F.pbsTwoSessionWordIdealView d pk z m₀ m₁ H signer b) (8 / 2 ^ n : ℝ≥0) := by
  have hrew : ∀ (bcW : PbsBlindingCoinsWord) (msg : List Bool) (cm : CommitPair (F.Carrier d)),
      F.pbsBlindChallengeWord d (H (encPbsHashInput (F.pbsBlindCommitWord d (F.encode d pk)
        (F.encode d z) (F.toPbsCommitPairWord d cm) bcW, F.encode d z, msg))) bcW =
        wordBlindChallengeWord F d pk z msg H cm (F.decodePbsBlindingCoins d bcW) := by
    intro bcW msg cm
    rw [F.pbsBlindCommitWord_encode, pbsBlindChallengeWord_eq_ideal]
    rfl
  have heq : ∀ {α : Type} (f : BlindingCoins (F.order d) → PMF α),
      (PMF.uniformOfFintype (BlindingCoins (F.order d))).bind f =
        (F.pbsIdealBlindingCoins d).bind fun bcW => f (F.decodePbsBlindingCoins d bcW) :=
    fun f => by simp [pbsIdealBlindingCoins, PMF.bind_map, Function.comp_def]
  unfold pbsTwoSessionWordView pbsTwoSessionDiffTagWordView pbsTwoSessionWordIdealView
  simp only [pmf_norm, hrew, F.pbsUnblindWord_eq, wordBlindChallengeWord, wordViewValid,
    wordUnblind]
  refine CloseTo.bind_right _ fun ⟨cm₀, st₀⟩ _ => ?_
  have hc₀ := (F.closeTo_pbsSampleBlindingCoins n d).symm
  have hc₁ := (F.closeTo_pbsSampleBlindingCoins n d).symm
  have hsum : ((4 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + ((4 / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
      ((8 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add]
    congr 1
    ring
  rw [heq, ← hsum]
  refine hc₀.bind fun bc₀ _ => CloseTo.bind_right _ fun r₀ _ => ?_
  rw [heq]
  exact hc₁.bind_left _

/-- **Interactive two-session partial blindness**: against any arbitrary stateful adaptive
cheating signer on shared canonical `z`, swapping `(m₀, m₁)` induces advantage at most `16 / 2 ^ n`
for every distinguisher `D`. -/
theorem advantage_pbsTwoSessionWordGame_le (n : ℕ) (d : F.Desc) (pk z : F.Carrier d)
    (m₀ m₁ : List Bool) (H : List Bool → List Bool) {St₀ St₁ St₂ : Type}
    (signer : PbsWordBlindSigner (F.Carrier d) St₀ St₁ St₂)
    (D : PbsWordBlindnessView St₂ → Game) :
    Game.advantage (F.pbsTwoSessionWordGame n d pk z m₀ m₁ H signer D false)
        (F.pbsTwoSessionWordGame n d pk z m₀ m₁ H signer D true) ≤
      (16 / 2 ^ n : ℝ≥0) := by
  have hf := F.closeTo_pbsTwoSessionWordView n d pk z m₀ m₁ H signer false
  have ht := F.closeTo_pbsTwoSessionWordView n d pk z m₀ m₁ H signer true
  rw [F.pbsTwoSessionWordIdealView_false_eq_true d pk z m₀ m₁ H signer] at hf
  have hsum : ((8 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + ((8 / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
      ((16 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add]
    congr 1
    ring
  exact Game.advantage_bind_le_of_closeTo (hsum ▸ hf.trans ht.symm) D

/-- **Asymptotic interactive two-session partial blindness**: for every sequence of canonical keys,
shared tags, messages, hash functions, adaptive signers, and distinguishers, the two-session
partial blindness advantage is negligible. -/
theorem negligible_pbsTwoSessionWordGame (d : ℕ → F.Desc)
    (pk z : (n : ℕ) → F.Carrier (d n)) (m₀ m₁ : ℕ → List Bool)
    (H : ℕ → List Bool → List Bool) {St₀ St₁ St₂ : ℕ → Type}
    (signer : (n : ℕ) → PbsWordBlindSigner (F.Carrier (d n)) (St₀ n) (St₁ n) (St₂ n))
    (D : (n : ℕ) → PbsWordBlindnessView (St₂ n) → Game) :
    Negligible fun n =>
      Game.advantage
        (F.pbsTwoSessionWordGame n (d n) (pk n) (z n) (m₀ n) (m₁ n) (H n) (signer n) (D n) false)
        (F.pbsTwoSessionWordGame n (d n) (pk n) (z n) (m₀ n) (m₁ n) (H n) (signer n) (D n)
          true) := by
  have hbound : ∀ n,
      (Game.advantage
        (F.pbsTwoSessionWordGame n (d n) (pk n) (z n) (m₀ n) (m₁ n) (H n) (signer n) (D n) false)
        (F.pbsTwoSessionWordGame n (d n) (pk n) (z n) (m₀ n) (m₁ n) (H n) (signer n) (D n) true) :
          ℝ) ≤ 16 / 2 ^ n := fun n =>
    mod_cast F.advantage_pbsTwoSessionWordGame_le n (d n) (pk n) (z n) (m₀ n) (m₁ n) (H n)
      (signer n) (D n)
  negligible using hbound

/-! ### Shared-tag boundary refutation -/

/-- Hash separating info tag `z₀` from all distinct tags via `[true]` vs. `[]`. -/
@[expose] def pbsDiffTagHash (d : F.Desc) (z₀ : F.Carrier d) (w : List Bool) : List Bool :=
  let p := (Decoder.bits.pair Decoder.bits).decode w
  if p.2 == delimit (F.encode d z₀) then [true] else []

/-- Trivial zero-key signer echoing challenges in both blind-signing sessions. -/
@[expose] noncomputable def pbsDiffTagSigner (d : F.Desc) :
    PbsWordBlindSigner (F.Carrier d) Unit Unit Unit where
  init := PMF.pure (⟨0, 0⟩, ())
  resp0 _ e := PMF.pure (⟨[], e, [], []⟩, ⟨0, 0⟩, ())
  resp1 _ e := PMF.pure (⟨[], e, [], []⟩, ())

/-- Distinguisher checking whether the first unblinded signature verifies under `[true]`. -/
@[expose] noncomputable def pbsDiffTagDistinguisher (d : F.Desc)
    (view : PbsWordBlindnessView Unit) : Game :=
  PMF.pure (match view.sigs with | some (s₀, _) => F.pbsVerifyWord d s₀ [true] | none => false)

/-- Explicit advantage-`1` distinct-tag linking witness for `pbsTwoSessionDiffTagWordView`
whenever `z₀ ≠ z₁`. -/
theorem advantage_pbsDiffTag_eq_one (n : ℕ) (d : F.Desc) {z₀ z₁ : F.Carrier d} (hz : z₀ ≠ z₁) :
    Game.advantage
      ((F.pbsTwoSessionDiffTagWordView n d 0 z₀ z₁ [] [] (F.pbsDiffTagHash d z₀)
        (F.pbsDiffTagSigner d) false).bind (F.pbsDiffTagDistinguisher d))
      ((F.pbsTwoSessionDiffTagWordView n d 0 z₀ z₁ [] [] (F.pbsDiffTagHash d z₀)
        (F.pbsDiffTagSigner d) true).bind (F.pbsDiffTagDistinguisher d)) = 1 := by
  -- Every zero-commitment echo response passes `pbsViewValidWord`.
  have hvalid : ∀ (zv : F.Carrier d) (e : List Bool),
      F.pbsViewValidWord d (F.encode d 0) (F.encode d zv)
        (F.toPbsCommitPairWord d ⟨0, 0⟩) e ⟨[], e, [], []⟩ = true := fun zv e => by
    rw [F.pbsViewValidWord_eq_true_iff]
    refine ⟨?_, ?_, ?_⟩ <;> simp [decodePbsSignerResp, ofBits]
  -- `pbsDiffTagHash` recovers the delimited tag from `encPbsHashInput` and separates `z₀` from
  -- `z₁`.
  have hdec : ∀ (cmW : PbsCommitPairWord) (zv : F.Carrier d),
      ((Decoder.bits.pair Decoder.bits).decode (encPbsHashInput (cmW, F.encode d zv, []))).2 =
        delimit (F.encode d zv) := fun cmW zv => by
    simpa [encPbsHashInput, encProd_apply] using congrArg Prod.snd
      (Decoder.decode_enc (Decoder.bits.pair Decoder.bits)
        (encPbsCommitPairWord cmW, delimit (F.encode d zv)))
  have hH0 : ∀ cmW, F.pbsDiffTagHash d z₀ (encPbsHashInput (cmW, F.encode d z₀, [])) = [true] :=
    fun cmW => by simp only [pbsDiffTagHash, hdec, beq_self_eq_true, ↓reduceIte]
  have hH1 : ∀ cmW, F.pbsDiffTagHash d z₀ (encPbsHashInput (cmW, F.encode d z₁, [])) = [] :=
    fun cmW => by
      have hne : delimit (F.encode d z₁) ≠ delimit (F.encode d z₀) := fun h => by
        have h' : encProd encBits encBits (F.encode d z₁, []) =
            encProd encBits encBits (F.encode d z₀, []) := by simpa [encProd_apply] using h
        have hd1 := congrArg (fun l => ((Decoder.bits.pair Decoder.bits).decode l).1) h'
        exact hz (F.encode_injective d (by simpa only [Decoder.decode_enc] using hd1)).symm
      simp only [pbsDiffTagHash, hdec, beq_iff_eq, hne, ↓reduceIte]
  -- Unblinding the echoed challenge recovers `eps`, so `D` outputs `true` iff `b = false`.
  have hsum : ∀ (eps : List Bool) (bcW : PbsBlindingCoinsWord),
      F.pbsVerifyWord d (F.pbsUnblindWord d ⟨[], F.pbsBlindChallengeWord d eps bcW, [], []⟩ bcW)
        [true] = decide ((ofBits eps : ZMod (F.order d)) = ofBits [true]) := fun eps bcW => by
    have hlhs : ((ofBits (F.pbsBlindChallengeWord d eps bcW) : ZMod (F.order d)) +
        ofBits bcW.t₂) + ((ofBits ([] : List Bool) : ZMod (F.order d)) + ofBits bcW.t₄) =
        ofBits eps := by
      have hnil : (ofBits ([] : List Bool) : ZMod (F.order d)) = 0 := by simp [ofBits]
      rw [pbsBlindChallengeWord_cast, hnil]
      ring
    rw [Bool.eq_iff_iff, decide_eq_true_eq, F.pbsVerifyWord_eq_true_iff, F.pbsUnblindWord_eq,
      decodePbsSignature_toWord]
    simpa only [unblind, decodePbsSignerResp, decodePbsBlindingCoins] using
      iff_of_eq (congrArg (· = (ofBits [true] : ZMod (F.order d))) hlhs)
  have h01 : decide ((ofBits ([] : List Bool) : ZMod (F.order d)) = ofBits [true]) = false :=
    decide_eq_false (by simp [ofBits])
  have hgame : ∀ b : Bool,
      (F.pbsTwoSessionDiffTagWordView n d 0 z₀ z₁ [] [] (F.pbsDiffTagHash d z₀)
        (F.pbsDiffTagSigner d) b).bind (F.pbsDiffTagDistinguisher d) = PMF.pure (!b) := by
    intro b
    simp only [pbsTwoSessionDiffTagWordView, pbsDiffTagSigner, pbsDiffTagDistinguisher, pmf_norm]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, hH0, hH1, hvalid, Bool.and_self]
      simp only [hsum, decide_true, PMF.bind_const]
      rfl
    · simp only [↓reduceIte, hH0, hH1, hvalid, Bool.and_self]
      simp only [hsum, h01, PMF.bind_const]
      rfl
  rw [hgame false, hgame true, Game.advantage]
  simp [Game.succProbability]

/-- **Necessity of the shared tag `z₀ = z₁` for partial blindness**: if session `0` uses tag
`z₀` and session `1` uses a distinct tag `z₁ ≠ z₀`, there exist `(H, signer, D)` achieving exact
distinguishing advantage `1` at every security parameter `n`. -/
theorem not_partialBlindness_diffTag (d : F.Desc) {z₀ z₁ : F.Carrier d} (hz : z₀ ≠ z₁) :
    ∃ (pk : F.Carrier d) (m₀ m₁ : List Bool) (H : List Bool → List Bool)
      (signer : PbsWordBlindSigner (F.Carrier d) Unit Unit Unit)
      (D : PbsWordBlindnessView Unit → Game), ∀ n : ℕ,
      Game.advantage
        ((F.pbsTwoSessionDiffTagWordView n d pk z₀ z₁ m₀ m₁ H signer false).bind D)
        ((F.pbsTwoSessionDiffTagWordView n d pk z₀ z₁ m₀ m₁ H signer true).bind D) = 1 :=
  ⟨0, [], [], F.pbsDiffTagHash d z₀, F.pbsDiffTagSigner d, F.pbsDiffTagDistinguisher d,
    fun n => F.advantage_pbsDiffTag_eq_one n d hz⟩

end Cslib.Crypto.PrimeOrderGroupFamily
