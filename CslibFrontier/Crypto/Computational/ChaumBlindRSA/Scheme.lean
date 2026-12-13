/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Crypto.Computational.RSASignatureAttacks
public import CslibFrontier.Crypto.Computational.RSAUnitInversion
public import CslibFrontier.Crypto.Protocols.ChaumBlindRSA

/-!
# Word-level Chaum blind RSA scheme over `(ZMod N)ˣ`

This module instantiates the algebraic Chaum blind RSA protocol
(`Cslib.Crypto.Protocols.ChaumBlindRSA`) on computational word and residue encodings over
`(ZMod N)ˣ`, reusing `Cslib.Crypto.RSAPublicKey`, `Cslib.Crypto.RSADesc`, `Cslib.Crypto.rsaBlind`,
and `Cslib.Crypto.rsaUnblind`.

## Scope

* Chaum (CRYPTO 1982 / 1983) introduced the RSA blinding equations and single-message blindness,
  while Juels–Luby–Ostrovsky (1997), `[PointchevalStern2000]`, and
  Bellare–Namprempre–Pointcheval–Semanko (FC 2001 / J. Cryptology 2003; not in `references.bib`)
  formalized the two-message malicious-signer blindness game with the both-must-verify `Option`
  guard (matching `CslibFrontier/Crypto/Protocols/ChaumBlindRSA.lean`; primary source section and
  page locators were not consulted).
* `wordBlindnessView`, `wordBlindnessView_eq`, and `wordBlindnessAdvantage_eq_zero` assume a valid
  key descriptor `desc : RSADesc`, operate on pre-hashed unit digests
  `m₀, m₁ : (ZMod desc.modulus)ˣ`, and use exact ideal uniform unit sampling
  (`PMF.uniformOfFintype (ZMod desc.modulus)ˣ`) for the blinding masks rather than a
  rejection-sampled finite-coin PPT sampler.

## Main definitions

* `Cslib.Crypto.ChaumBlindRSA.SigningKey`, `Cslib.Crypto.ChaumBlindRSA.encSigningKey`: RSA signing
  key `(N, d)` and its canonical word encoding.
* `Cslib.Crypto.ChaumBlindRSA.Claim`, `Cslib.Crypto.ChaumBlindRSA.encClaim`: bit-string message
  paired with a candidate signature residue, and its canonical word encoding.
* `Cslib.Crypto.ChaumBlindRSA.blind`, `Cslib.Crypto.ChaumBlindRSA.blindSign`,
  `Cslib.Crypto.ChaumBlindRSA.unblind`, `Cslib.Crypto.ChaumBlindRSA.verify`: deterministic
  blinding, blind signing, unblinding, and unit-checked RSA verification on residues in `[0, N)`.
* `Cslib.Crypto.ChaumBlindRSA.isCanonicalUnitWord`, `Cslib.Crypto.ChaumBlindRSA.decodeUnit?`:
  canonical unit-residue word predicate and decoder into `(ZMod N)ˣ`.
* `Cslib.Crypto.ChaumBlindRSA.WordBlindnessView`, `Cslib.Crypto.ChaumBlindRSA.wordBlindnessView`:
  word-level two-message malicious-signer blindness view against an arbitrary stateful signer
  outputting bit words.

## Main results

* `Cslib.Crypto.ChaumBlindRSA.computableInPolyTime_blind`,
  `Cslib.Crypto.ChaumBlindRSA.computableInPolyTime_blindSign`,
  `Cslib.Crypto.ChaumBlindRSA.computableInPolyTime_unblind`,
  `Cslib.Crypto.ChaumBlindRSA.computableInPolyTime_verify`: uniform polynomial-time certificates
  for all scheme operations.
* `Cslib.Crypto.ChaumBlindRSA.verify_eq_verifyBool`,
  `Cslib.Crypto.ChaumBlindRSA.verify_unblind_blindSign_blind`: exact algebraic bridge to
  `Cslib.Crypto.Protocols.ChaumBlindRSA` over `(ZMod desc.modulus)ˣ` and correctness for every
  `desc : RSADesc`.
* `Cslib.Crypto.ChaumBlindRSA.wordBlindnessView_eq`,
  `Cslib.Crypto.ChaumBlindRSA.wordBlindnessAdvantage_eq_zero`: perfect statistical blindness
  (unlinkability) against arbitrary malicious word signers, lifted from
  `Cslib.Crypto.Protocols.ChaumBlindRSA.blindnessView_eq`.

## References

* D. Chaum, *Blind Signatures for Untraceable Payments* (CRYPTO 1982 / 1983).
* A. Juels, M. Luby, R. Ostrovsky, *Security of Blind Digital Signatures* (CRYPTO 1997).
* `[PointchevalStern2000]`, D. Pointcheval, J. Stern, *Security Arguments for Digital Signatures
  and Blind Signatures*, J. Cryptology 13(3), 2000.
* M. Bellare, C. Namprempre, D. Pointcheval, M. Semanko, *The One-More-RSA-Inversion Problems and
  the Security of Chaum's Blind Signature Scheme*, J. Cryptology 16(3), 2003 (FC 2001).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  §10.6.1–10.6.2 (RSA inversion) and §13.1 (RSA signatures).
-/

@[expose] public section

namespace Cslib.Crypto.ChaumBlindRSA

open Probability Turing.MultiTapeTM
open scoped NNReal

/-- Secret signing key `(N, d)` for modulo-`N` Chaum blind RSA signing. -/
structure SigningKey where
  /-- RSA modulus `N`. -/
  N : ℕ
  /-- Secret decryption/signing exponent `d`. -/
  d : ℕ
  deriving DecidableEq, Repr

/-- Canonical binary encoding of a `SigningKey`. -/
enc_structure encSigningKey : SigningKey where
  N : encNat, d : encNat

/-- A message-signature claim `(message, signature)` for FDH-ROM Chaum blind RSA. -/
structure Claim where
  /-- Arbitrary bit-string message. -/
  message : List Bool
  /-- Signature residue encoded as a natural number in `[0, N)`. -/
  signature : ℕ
  deriving DecidableEq, Repr

/-- Canonical binary encoding of a `Claim`. -/
enc_structure encClaim : Claim where
  message : encBits, signature : encNat

/-- Word-level observable outcome of the two-message Chaum blindness experiment: the signer's
final state together with `some (s₀, s₁)` if both unblinded signatures verified, or `none` if
either failed unit decoding or verification. -/
structure WordBlindnessView (St : Type*) where
  /-- Malicious signer's final internal state. -/
  state : St
  /-- Recovered unblinded signatures `(s₀, s₁)` if both verified, else `none`. -/
  signatures : Option (ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Extract the secret signing key `(N, d)` from an `RSADesc`. -/
def signingKeyOfDesc (desc : RSADesc) : SigningKey :=
  ⟨desc.modulus, desc.d⟩

/-- Every natural number strictly below `pk.N` has a binary encoding no longer than
`encRSAPublicKey pk`. -/
theorem length_encNat_le_encRSAPublicKey (pk : RSAPublicKey) {x : ℕ} (hx : x < pk.N) :
    (encNat x).length ≤ (encRSAPublicKey pk).length := by
  have hbits : (encNat x).length ≤ (encNat pk.N).length := by
    rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
    exact Nat.size_le_size hx.le
  have hpair : (encNat pk.N).length ≤ (encRSAPublicKey pk).length := by
    change (encNat pk.N).length ≤ (encProd encNat encNat (pk.N, pk.e)).length
    rw [length_encProd]
    dsimp only
    omega
  exact hbits.trans hpair

/-- Deterministic blinding map on residues: `digest * r ^ e mod N`. -/
def blind (pk : RSAPublicKey) (digest r : ℕ) : ℕ :=
  rsaBlind pk.N pk.e digest r

/-- Deterministic blind signing map on residues: `blinded ^ d mod N`. -/
def blindSign (sk : SigningKey) (blinded : ℕ) : ℕ :=
  rsaInvert sk.N sk.d blinded

/-- Deterministic unblinding map on residues: `blindSig * r⁻¹ mod N`. -/
def unblind (pk : RSAPublicKey) (r blindSig : ℕ) : ℕ :=
  rsaUnblind pk.N r blindSig

/-- Unit-checked deterministic RSA verification of a candidate signature `sig` against unit
digest `digest` under public key `pk`: requires `sig < N`, `Nat.Coprime sig N`, and
`sig ^ e mod N = digest`. -/
def verify (pk : RSAPublicKey) (digest sig : ℕ) : Bool :=
  decide (sig < pk.N ∧ Nat.Coprime sig pk.N ∧ powMod pk.N sig pk.e = digest)

/-- Unit predicate on a raw word encoding: `true` iff `w` is the canonical `encNat` word of a
unit residue strictly below `N`. -/
def isCanonicalUnitWord (N : ℕ) (w : List Bool) : Bool :=
  let x := Decoder.nat.decode w
  decide (w = encNat x ∧ x < N ∧ Nat.Coprime x N)

/-- Decode a word `w` into `(ZMod N)ˣ` when `w` canonically encodes a unit residue `< N`, or
`none` otherwise. -/
noncomputable def decodeUnit? (N : ℕ) (w : List Bool) : Option (ZMod N)ˣ :=
  let x := Decoder.nat.decode w
  if h : w = encNat x ∧ x < N ∧ Nat.Coprime x N then
    let ⟨_, _, hcop⟩ := h
    some (ZMod.unitOfCoprime x hcop)
  else none

private theorem zmod_unitOfCoprime_congr {N a b : ℕ} (hab : a = b) (ha : Nat.Coprime a N)
    (hb : Nat.Coprime b N) : ZMod.unitOfCoprime a ha = ZMod.unitOfCoprime b hb := by
  subst hab
  rfl

theorem decodeUnit?_encNat {N x : ℕ} (hx : x < N) (hcop : Nat.Coprime x N) :
    decodeUnit? N (encNat x) = some (ZMod.unitOfCoprime x hcop) := by
  dsimp only [decodeUnit?]
  have hd : Decoder.nat.decode (encNat x) = x := Decoder.nat.decode_enc x
  split_ifs with h
  · exact congrArg some (zmod_unitOfCoprime_congr hd _ hcop)
  · exfalso
    apply h
    exact ⟨congrArg encNat hd.symm, hd.symm ▸ hx, hd.symm ▸ hcop⟩

theorem isSome_decodeUnit?_iff (N : ℕ) (w : List Bool) :
    (decodeUnit? N w).isSome = isCanonicalUnitWord N w := by
  dsimp only [decodeUnit?, isCanonicalUnitWord]
  split_ifs with h
  · exact (decide_eq_true h).symm
  · exact (decide_eq_false h).symm

/-! ### Uniform polynomial-time certificates -/

/-- Blinding is computable in polynomial time whenever the public key, digest, and blinding factor
are, and the modulus is positive. -/
theorem computableInPolyTime_blind {α : Type} {enc : α ↪ List Bool}
    {pk : α → RSAPublicKey} {digest r : α → ℕ}
    (hpk : ComputableInPolyTime pk enc encRSAPublicKey)
    (hdigest : ComputableInPolyTime digest enc encNat)
    (hr : ComputableInPolyTime r enc encNat)
    (hpos : ∀ a, 0 < (pk a).N) :
    ComputableInPolyTime (fun a => blind (pk a) (digest a) (r a)) enc encNat :=
  computableInPolyTime_rsaBlind (by fun_prop) (by fun_prop) hdigest hr hpos

/-- Blind signing is computable in polynomial time whenever the signing key and blinded message
are, and the modulus is positive. -/
theorem computableInPolyTime_blindSign {α : Type} {enc : α ↪ List Bool}
    {sk : α → SigningKey} {blinded : α → ℕ}
    (hsk : ComputableInPolyTime sk enc encSigningKey)
    (hblinded : ComputableInPolyTime blinded enc encNat)
    (hpos : ∀ a, 0 < (sk a).N) :
    ComputableInPolyTime (fun a => blindSign (sk a) (blinded a)) enc encNat :=
  computableInPolyTime_rsaInvert (by fun_prop) (by fun_prop) hblinded hpos

/-- Unblinding is computable in polynomial time whenever the public key, blinding factor, and
blind signature are. -/
theorem computableInPolyTime_unblind {α : Type} {enc : α ↪ List Bool}
    {pk : α → RSAPublicKey} {r blindSig : α → ℕ}
    (hpk : ComputableInPolyTime pk enc encRSAPublicKey)
    (hr : ComputableInPolyTime r enc encNat)
    (hsig : ComputableInPolyTime blindSig enc encNat) :
    ComputableInPolyTime (fun a => unblind (pk a) (r a) (blindSig a)) enc encNat :=
  computableInPolyTime_rsaUnblind (by fun_prop) hr hsig

/-- Unit-checked RSA verification is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_verify {α : Type} {enc : α ↪ List Bool}
    {pk : α → RSAPublicKey} {digest sig : α → ℕ}
    (hpk : ComputableInPolyTime pk enc encRSAPublicKey)
    (hdigest : ComputableInPolyTime digest enc encNat)
    (hsig : ComputableInPolyTime sig enc encNat) :
    ComputableInPolyTime (fun a => verify (pk a) (digest a) (sig a)) enc encBool := by
  have heq : (fun a => verify (pk a) (digest a) (sig a)) =
      fun a => decide (sig a < (pk a).N) && (Nat.gcd (sig a) (pk a).N == 1) &&
        (powMod (pk a).N (sig a) (pk a).e == digest a) := by
    funext a
    rw [Bool.eq_iff_iff]
    simp [verify, Nat.Coprime, and_assoc]
  rw [heq]
  have hgcd : ComputableInPolyTime (fun a => Nat.gcd (sig a) (pk a).N) enc encNat :=
    ComputableInPolyTime.binary_gcd' hsig (by fun_prop)
  have hpow : ComputableInPolyTime (fun a => powMod (pk a).N (sig a) (pk a).e) enc encNat :=
    computableInPolyTime_powMod (by fun_prop) hsig (by fun_prop)
  fun_prop

/-! ### Exact algebraic bridge to `Cslib.Crypto.Protocols.ChaumBlindRSA` -/

private theorem zmod_unit_val_mul {N : ℕ} (hN : 0 < N) (u v : (ZMod N)ˣ) :
    ((u * v : (ZMod N)ˣ) : ZMod N).val =
      ((u : ZMod N).val * (v : ZMod N).val) % N := by
  have : NeZero N := ⟨hN.ne'⟩
  simp [ZMod.val_mul]

private theorem zmod_unit_val_pow {N : ℕ} (hN : 0 < N) (u : (ZMod N)ˣ) (k : ℕ) :
    ((u ^ k : (ZMod N)ˣ) : ZMod N).val = ((u : ZMod N).val ^ k) % N := by
  have : NeZero N := ⟨hN.ne'⟩
  simp [Units.val_pow_eq_pow_val, ← ZMod.val_natCast, Nat.cast_pow]

/-- Blinding unit residues agrees with `Protocols.ChaumBlindRSA.blind` over `(ZMod N)ˣ`. -/
theorem blind_eq_zmodUnits (desc : RSADesc) (m r : (ZMod desc.modulus)ˣ) :
    blind desc.publicKey (desc.unitResidue m : ℕ) (desc.unitResidue r : ℕ) =
      (desc.unitResidue (Protocols.ChaumBlindRSA.blind desc.e m r) : ℕ) := by
  have hN := desc.modulus_pos
  simp only [blind, rsaBlind, rsaEval, Protocols.ChaumBlindRSA.blind, RSADesc.unitResidue,
    Fin.val_mk, zmod_unit_val_mul hN, zmod_unit_val_pow hN, Nat.mul_mod_mod]

/-- Blind signing a unit residue agrees with `Protocols.ChaumBlindRSA.blindSign` over
`(ZMod N)ˣ`. -/
theorem blindSign_eq_zmodUnits (desc : RSADesc) (m' : (ZMod desc.modulus)ˣ) :
    blindSign (signingKeyOfDesc desc) (desc.unitResidue m' : ℕ) =
      (desc.unitResidue (Protocols.ChaumBlindRSA.blindSign desc.d m') : ℕ) := by
  simp only [blindSign, signingKeyOfDesc, rsaInvert, Protocols.ChaumBlindRSA.blindSign,
    RSADesc.unitResidue, Fin.val_mk, zmod_unit_val_pow desc.modulus_pos]

/-- Unblinding unit residues agrees with `Protocols.ChaumBlindRSA.unblind` over `(ZMod N)ˣ`. -/
theorem unblind_eq_zmodUnits (desc : RSADesc) (r s' : (ZMod desc.modulus)ˣ) :
    unblind desc.publicKey (desc.unitResidue r : ℕ) (desc.unitResidue s' : ℕ) =
      (desc.unitResidue (Protocols.ChaumBlindRSA.unblind s' r) : ℕ) := by
  have hN := desc.modulus_pos
  have : NeZero desc.modulus := ⟨hN.ne'⟩
  simp only [unblind, rsaUnblind, Protocols.ChaumBlindRSA.unblind, RSADesc.unitResidue, Fin.val_mk]
  rw [zmod_unit_val_mul hN]
  have hr : ((r : ZMod desc.modulus).val * BinaryGcd.modInv (r : ZMod desc.modulus).val
      desc.modulus) ≡ 1 [MOD desc.modulus] :=
    BinaryGcd.mul_modInv_modEq_one hN (ZMod.val_coe_unit_coprime r)
  have hinv : (BinaryGcd.modInv (r : ZMod desc.modulus).val desc.modulus : ZMod desc.modulus) =
      (r⁻¹ : (ZMod desc.modulus)ˣ) := by
    have hmul : (r : ZMod desc.modulus) *
        (BinaryGcd.modInv (r : ZMod desc.modulus).val desc.modulus : ZMod desc.modulus) = 1 := by
      have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hr
      simpa using hcast
    exact Units.eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hmul)
  have hmodInv : ((r⁻¹ : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val =
      BinaryGcd.modInv (r : ZMod desc.modulus).val desc.modulus % desc.modulus := by
    rw [← hinv, ZMod.val_natCast]
  rw [hmodInv, Nat.mul_mod_mod]

/-- Word verification on unit residues agrees with `Protocols.ChaumBlindRSA.verifyBool` over
`(ZMod N)ˣ`. -/
theorem verify_eq_verifyBool (desc : RSADesc) (m s : (ZMod desc.modulus)ˣ) :
    verify desc.publicKey (desc.unitResidue m : ℕ) (desc.unitResidue s : ℕ) =
      Protocols.ChaumBlindRSA.verifyBool desc.e m s := by
  have hN := desc.modulus_pos
  have : NeZero desc.modulus := ⟨hN.ne'⟩
  have hpow : powMod desc.modulus (desc.unitResidue s : ℕ) desc.e =
      ((s ^ desc.e : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val := by
    rw [powMod_of_ne_zero hN.ne', RSADesc.unitResidue, Fin.val_mk, zmod_unit_val_pow hN]
  have hs1 : (desc.unitResidue s : ℕ) < desc.modulus := (desc.unitResidue s).isLt
  have hs2 : Nat.Coprime (desc.unitResidue s : ℕ) desc.modulus := ZMod.val_coe_unit_coprime s
  dsimp only [verify, Protocols.ChaumBlindRSA.verifyBool, RSADesc.publicKey]
  rw [decide_eq_decide]
  constructor
  · intro h
    have hpow' : powMod desc.modulus (desc.unitResidue s : ℕ) desc.e =
        (desc.unitResidue m : ℕ) := h.2.2
    rw [hpow] at hpow'
    exact Units.ext (ZMod.val_injective _ hpow')
  · intro h
    refine ⟨hs1, hs2, ?_⟩
    rw [hpow]
    exact congrArg (fun x : (ZMod desc.modulus)ˣ => (x : ZMod desc.modulus).val) h

private theorem validKey_desc (desc : RSADesc) :
    Protocols.ChaumBlindRSA.ValidKey (G := (ZMod desc.modulus)ˣ) desc.e desc.d :=
  Protocols.ChaumBlindRSA.validKey_zmodUnits_of_mul_primes desc.hp desc.hq desc.hpq desc.hed

/-- Perfect correctness of word-level Chaum blind RSA on `(ZMod desc.modulus)ˣ`. -/
theorem verify_unblind_blindSign_blind (desc : RSADesc) (m r : (ZMod desc.modulus)ˣ) :
    verify desc.publicKey (desc.unitResidue m : ℕ)
      (unblind desc.publicKey (desc.unitResidue r : ℕ)
        (blindSign (signingKeyOfDesc desc)
          (blind desc.publicKey (desc.unitResidue m : ℕ) (desc.unitResidue r : ℕ)))) = true := by
  rw [blind_eq_zmodUnits, blindSign_eq_zmodUnits, unblind_eq_zmodUnits, verify_eq_verifyBool,
    Protocols.ChaumBlindRSA.verifyBool_eq_true_iff]
  exact Protocols.ChaumBlindRSA.verify_unblind_blindSign_blind (validKey_desc desc) m r

/-! ### Malicious-signer statistical blindness on word encodings -/

private noncomputable def liftWordSigner {St : Type} (N : ℕ)
    (signer : List Bool × List Bool → PMF (St × List Bool × List Bool)) :
    (ZMod N)ˣ × (ZMod N)ˣ → PMF ((St × Bool) × (ZMod N)ˣ × (ZMod N)ˣ) := fun pair => do
  let res ← signer (encNat (pair.1 : ZMod N).val, encNat (pair.2 : ZMod N).val)
  match decodeUnit? N res.2.1, decodeUnit? N res.2.2 with
  | some u₀, some u₁ => PMF.pure ((res.1, true), u₀, u₁)
  | _, _ => PMF.pure ((res.1, false), 1, 1)

/-- Observable distribution of the two-message malicious-signer blindness game on word encodings:
for a valid `RSADesc` and pre-hashed unit digests `m₀, m₁ : (ZMod desc.modulus)ˣ`, the user draws
exact ideal uniform unit blinding masks `r₀, r₁ ←$ PMF.uniformOfFintype (ZMod desc.modulus)ˣ`,
sends `(encNat m'₀, encNat m'₁)` in challenge order determined by `b` to `signer`, decodes and
unblinds the returned words, and returns the signer's state paired with `some (s₀, s₁)` when both
unblinded signatures verify (and `none` otherwise). -/
noncomputable def wordBlindnessView {St : Type} (desc : RSADesc)
    (signer : List Bool × List Bool → PMF (St × List Bool × List Bool))
    (m₀ m₁ : (ZMod desc.modulus)ˣ) (b : Bool) : PMF (WordBlindnessView St) := do
  let r₀ ← PMF.uniformOfFintype (ZMod desc.modulus)ˣ
  let r₁ ← PMF.uniformOfFintype (ZMod desc.modulus)ˣ
  let ur₀ := (desc.unitResidue r₀ : ℕ)
  let ur₁ := (desc.unitResidue r₁ : ℕ)
  let vm₀ := (desc.unitResidue m₀ : ℕ)
  let vm₁ := (desc.unitResidue m₁ : ℕ)
  let b₀ := blind desc.publicKey (if b then vm₁ else vm₀) ur₀
  let b₁ := blind desc.publicKey (if b then vm₀ else vm₁) ur₁
  let (st, w₀, w₁) ← signer (encNat b₀, encNat b₁)
  let sigs : Option (ℕ × ℕ) :=
    match decodeUnit? desc.modulus w₀, decodeUnit? desc.modulus w₁ with
    | some u₀, some u₁ =>
      let vu₀ := (desc.unitResidue u₀ : ℕ)
      let vu₁ := (desc.unitResidue u₁ : ℕ)
      let s₀ := if b then unblind desc.publicKey ur₁ vu₁ else unblind desc.publicKey ur₀ vu₀
      let s₁ := if b then unblind desc.publicKey ur₀ vu₀ else unblind desc.publicKey ur₁ vu₁
      if verify desc.publicKey vm₀ s₀ && verify desc.publicKey vm₁ s₁ then
        some (s₀, s₁)
      else none
    | _, _ => none
  return ⟨st, sigs⟩

private noncomputable def viewFromBlindness {St : Type} (desc : RSADesc)
    (v : Protocols.ChaumBlindRSA.BlindnessView (St × Bool) (ZMod desc.modulus)ˣ) :
    WordBlindnessView St :=
  ⟨v.st.1,
    if v.st.2 then v.out.map fun p =>
      ((desc.unitResidue p.1 : ℕ), (desc.unitResidue p.2 : ℕ))
    else none⟩

private theorem wordBlindnessView_eq_map {St : Type} (desc : RSADesc)
    (signer : List Bool × List Bool → PMF (St × List Bool × List Bool))
    (m₀ m₁ : (ZMod desc.modulus)ˣ) (b : Bool) :
    wordBlindnessView desc signer m₀ m₁ b =
      (Protocols.ChaumBlindRSA.blindnessView desc.e (liftWordSigner desc.modulus signer)
        m₀ m₁ b).map (viewFromBlindness desc) := by
  have hb (m₁' m₂' r : (ZMod desc.modulus)ˣ) :
      blind desc.publicKey
        (if b then (desc.unitResidue m₁' : ℕ) else (desc.unitResidue m₂' : ℕ))
        (desc.unitResidue r : ℕ) =
        ((Protocols.ChaumBlindRSA.blind desc.e (if b then m₁' else m₂') r :
          (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val := by
    cases b <;> simpa [RSADesc.unitResidue] using blind_eq_zmodUnits desc _ r
  simp only [wordBlindnessView, Protocols.ChaumBlindRSA.blindnessView, liftWordSigner,
    PMF.monad_bind_eq_bind, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun r₀ => congrArg (PMF.bind _) (funext fun r₁ => ?_))
  rw [hb m₁ m₀ r₀, hb m₀ m₁ r₁]
  refine congrArg (PMF.bind _) (funext fun res => ?_)
  rcases res with ⟨st, w₀, w₁⟩
  cases decodeUnit? desc.modulus w₀ with
  | none => cases decodeUnit? desc.modulus w₁ <;> simp [viewFromBlindness]
  | some u₀ =>
    cases decodeUnit? desc.modulus w₁ with
    | none => simp [viewFromBlindness]
    | some u₁ =>
      cases b <;>
        simp only [Bool.false_eq_true, ↓reduceIte, unblind_eq_zmodUnits, verify_eq_verifyBool] <;>
        simp [viewFromBlindness]

/-- **Perfect malicious-signer blindness on word encodings** (two-message unlinkability game with
the both-must-verify guard of Juels–Luby–Ostrovsky 1997, `[PointchevalStern2000]`, and
Bellare–Namprempre–Pointcheval–Semanko 2003, lifted from
`Protocols.ChaumBlindRSA.blindnessView_eq`): for every valid `RSADesc`, arbitrary stateful word
signer `signer`, and pre-hashed unit digests `m₀, m₁` with exact ideal uniform unit blinding
(`PMF.uniformOfFintype (ZMod desc.modulus)ˣ`), the observable distributions for `b = false` and
`b = true` are identical. -/
theorem wordBlindnessView_eq {St : Type} (desc : RSADesc)
    (signer : List Bool × List Bool → PMF (St × List Bool × List Bool))
    (m₀ m₁ : (ZMod desc.modulus)ˣ) :
    wordBlindnessView desc signer m₀ m₁ false = wordBlindnessView desc signer m₀ m₁ true := by
  rw [wordBlindnessView_eq_map, wordBlindnessView_eq_map,
    Protocols.ChaumBlindRSA.blindnessView_eq (validKey_desc desc)]

/-- Any distinguisher has exact advantage `0` between `wordBlindnessView desc signer m₀ m₁ false`
and `wordBlindnessView desc signer m₀ m₁ true`. -/
theorem wordBlindnessAdvantage_eq_zero {St : Type}
    (desc : RSADesc) (signer : List Bool × List Bool → PMF (St × List Bool × List Bool))
    (m₀ m₁ : (ZMod desc.modulus)ˣ) (D : WordBlindnessView St → PMF Bool) :
    Game.advantage ((wordBlindnessView desc signer m₀ m₁ false).bind D)
      ((wordBlindnessView desc signer m₀ m₁ true).bind D) = 0 := by
  rw [wordBlindnessView_eq]
  simp [Game.advantage]

end Cslib.Crypto.ChaumBlindRSA
