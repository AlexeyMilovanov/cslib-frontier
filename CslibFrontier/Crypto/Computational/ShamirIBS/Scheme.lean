/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Crypto.Computational.RSACommonRoot
public import CslibFrontier.Crypto.Computational.RSATrapdoor
public import CslibFrontier.Crypto.Computational.UnitSampling
public import CslibFrontier.Crypto.Protocols.ShamirIBS
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Word-level RSA Shamir Identity-Based Signatures

Word-level algorithms, polynomial-time and strict-PPT runtime certificates, algebraic bridges to
`Cslib.Crypto.Protocols.ShamirIBS`, zero-knowledge signing simulation, and two-fork RSA root
extraction for Shamir's RSA-based identity-based signature scheme (`ShamirIBS`, CRYPTO 1984) over
`(ZMod N)ˣ`.

## Design

* **Word encoding (`encodeSig`, `decodeSig`, `hashPoint`, `hashPointDecoder`, `challengeVal`):**
  Signatures `(t, s)` are pairs of natural-number residues encoded via `encProd encNat encNat`
  and decoded totally via `Decoder.nat.pair Decoder.nat`. Random-oracle hash points
  `(id, t, msg)` are encoded injectively via `encProd encBits (encProd encNat encBits)` so equal
  hash queries in two forked passes guarantee identical `(id, t, msg)` triples. Challenges
  `c : List Bool` map via `challengeVal c = ofBits c + 1` into `{1, ..., 2 ^ w}` so that every
  challenge and nonzero difference of challenges is coprime to `e` whenever `2 ^ w < e.minFac`.
* **Unit enforcement and `Protocols.ShamirIBS` bridge (`verifyWord`, `signCoreWord`,
  `extractKeyWord`):** `verifyWord` enforces `0 < pk.N`, canonical bounds `t, s < pk.N`, unit
  conditions `Nat.Coprime t pk.N` and `Nat.Coprime s pk.N`, and `s ^ e ≡ idVal * t ^ c [MOD N]`,
  blocking degenerate zero/non-unit forgeries while bridging directly to
  `Cslib.Crypto.Protocols.ShamirIBS.Verify` over `(ZMod N)ˣ`.
* **Zero-knowledge signing simulation (`simCommitWord`, `simRespondWord`, `simSignCoreWord`):**
  For `2 ≤ e` and `Nat.Coprime c e` (`k := BinaryGcd.modInv c e`, `m := (c * k - 1) / e`, so
  `c * k = e * m + 1`), `(r ^ e * idVal⁻¹ ^ k, r ^ c * idVal⁻¹ ^ m)` verifies identically without
  knowing `sk = idVal ^ d` and matches real uniform signing identically in `PMF` via the bijection
  `r ↦ r * u ^ (-(k : ℤ))` on `(ZMod N)ˣ`.
* **Two-fork key extraction (`forkExtractKeyWord`):** Applies Shamir's trick (`commonRoot` from
  `RSACommonRoot.lean`) in polynomial time on two valid `(t, s₁)`, `(t, s₂)` signatures with
  `Nat.Coprime e ((c₁ : ℤ) - c₂).natAbs`, bridging to `Cslib.Crypto.Protocols.ShamirIBS.extractKey`.

## References

* Adi Shamir, *Identity-Based Cryptosystems and Signature Schemes*, CRYPTO 1984.
* M. Bellare, C. Namprempre, G. Neven, *Security Proofs for Identity-Based Identification and
  Signature Schemes*, Journal of Cryptology, 2009.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.6.2 (Theorems 10.5–10.6, p. 416).
-/

public section

namespace Cslib.Crypto.ShamirIBS

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Codecs, hash points, challenges, and unit conversions -/

/-- Total decoder for a signature pair `(t, s) : ℕ × ℕ`. -/
@[expose] def sigDecoder : Decoder (encProd encNat encNat) :=
  Decoder.nat.pair Decoder.nat

/-- Encode a signature residue pair `(t, s)` as a bit word. -/
@[expose] def encodeSig (sig : ℕ × ℕ) : List Bool :=
  encProd encNat encNat sig

/-- Total word decoder returning `(t, s)`. -/
@[expose] def decodeSig (word : List Bool) : ℕ × ℕ :=
  sigDecoder.decode word

@[simp] theorem decodeSig_encodeSig (sig : ℕ × ℕ) :
    decodeSig (encodeSig sig) = sig :=
  sigDecoder.decode_enc sig

/-- Injective hash point encoding `(id, t, msg)` for `H₂`. -/
@[expose] def hashPoint (id : List Bool) (t : ℕ) (msg : List Bool) : List Bool :=
  encProd encBits (encProd encNat encBits) (id, t, msg)

/-- Total decoder for `H₂` hash points `(id, t, msg)`. -/
@[expose] def hashPointDecoder : Decoder (encProd encBits (encProd encNat encBits)) :=
  Decoder.bits.pair (Decoder.nat.pair Decoder.bits)

@[simp] theorem decode_hashPoint (id : List Bool) (t : ℕ) (msg : List Bool) :
    hashPointDecoder.decode (hashPoint id t msg) = (id, t, msg) :=
  hashPointDecoder.decode_enc (id, t, msg)

theorem hashPoint_injective :
    Function.Injective
      (fun x : List Bool × ℕ × List Bool => let (id, t, msg) := x; hashPoint id t msg) := by
  intro ⟨id₁, t₁, msg₁⟩ ⟨id₂, t₂, msg₂⟩ h
  have := congrArg hashPointDecoder.decode h
  simpa using this

/-- Recover the identity component from any `H₂` query word. -/
@[expose] def idOfHashPoint (pt : List Bool) : List Bool :=
  (hashPointDecoder.decode pt).1

@[simp] theorem idOfHashPoint_hashPoint (id : List Bool) (t : ℕ) (msg : List Bool) :
    idOfHashPoint (hashPoint id t msg) = id := by
  simp [idOfHashPoint]

/-- Map a challenge bit word `c` to the positive natural challenge `ofBits c + 1`. -/
@[expose] def challengeVal (c : List Bool) : ℕ :=
  ofBits c + 1

theorem challengeVal_pos (c : List Bool) : 0 < challengeVal c :=
  Nat.succ_pos _

theorem challengeVal_le_of_length_le {c : List Bool} {w : ℕ} (hc : c.length ≤ w) :
    challengeVal c ≤ 2 ^ w := by
  unfold challengeVal
  have hlt : ofBits c < 2 ^ c.length := ofBits_lt_two_pow c
  have hpow : 2 ^ c.length ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hc
  omega

theorem coprime_challengeVal {c : List Bool} {w e : ℕ}
    (hc : c.length ≤ w) (he : 2 ^ w < e.minFac) :
    Nat.Coprime (challengeVal c) e :=
  Nat.Coprime.symm (Nat.gcd_eq_one_of_lt_minFac (challengeVal_pos c).ne'
    ((challengeVal_le_of_length_le hc).trans_lt he))

theorem coprime_sub_challengeVal {c₁ c₂ : List Bool} {w e : ℕ}
    (h₁ : c₁.length ≤ w) (h₂ : c₂.length ≤ w) (hne : ofBits c₁ ≠ ofBits c₂)
    (he : 2 ^ w < e.minFac) :
    Nat.Coprime e ((challengeVal c₁ : ℤ) - challengeVal c₂).natAbs := by
  have hc₁ : challengeVal c₁ ≤ 2 ^ w := challengeVal_le_of_length_le h₁
  have hc₂ : challengeVal c₂ ≤ 2 ^ w := challengeVal_le_of_length_le h₂
  have hnz : ((challengeVal c₁ : ℤ) - challengeVal c₂).natAbs ≠ 0 := by
    intro h0
    apply hne
    unfold challengeVal at h0
    omega
  have hlt : ((challengeVal c₁ : ℤ) - challengeVal c₂).natAbs < e.minFac := by
    have hp₁ := challengeVal_pos c₁
    have hp₂ := challengeVal_pos c₂
    omega
  exact Nat.gcd_eq_one_of_lt_minFac hnz hlt

/-- Canonical natural representative `< N` of a unit `u : (ZMod N)ˣ`. -/
@[expose] def zmodUnitToNat {N : ℕ} (u : (ZMod N)ˣ) : ℕ :=
  (u : ZMod N).val

theorem zmodUnitToNat_lt {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) :
    zmodUnitToNat u < N :=
  ZMod.val_lt _

theorem coprime_zmodUnitToNat {N : ℕ} (u : (ZMod N)ˣ) :
    Nat.Coprime (zmodUnitToNat u) N :=
  ZMod.val_coe_unit_coprime u

theorem zmodUnitToNat_injective {N : ℕ} [NeZero N] :
    Function.Injective (zmodUnitToNat (N := N)) :=
  fun _ _ h => Units.ext (ZMod.val_injective N h)

@[simp] theorem unitOfCoprime_zmodUnitToNat {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) :
    ZMod.unitOfCoprime (zmodUnitToNat u) (coprime_zmodUnitToNat u) = u := by
  ext
  simp [zmodUnitToNat, ZMod.coe_unitOfCoprime]

/-! ### Word-level Shamir IBS algorithms -/

/-- Word-level secret user key extraction `idVal ^ d % N`. -/
@[expose] def extractKeyWord (desc : RSADesc) (idVal : ℕ) : ℕ :=
  rsaInvert desc.modulus desc.d idVal

/-- Word-level commitment `r ^ e % N` using total `powMod`. -/
@[expose] def commitWord (N e r : ℕ) : ℕ :=
  powMod N r e

/-- Word-level response `sk * r ^ c % N` using total `powMod`. -/
@[expose] def respondWord (N sk r c : ℕ) : ℕ :=
  sk * powMod N r c % N

/-- Word-level Shamir IBS signature `(r ^ e % N, sk * r ^ c % N)`. -/
@[expose] def signCoreWord (N e sk r c : ℕ) : List Bool :=
  encodeSig (commitWord N e r, respondWord N sk r c)

/-- Word-level Shamir IBS verification enforcing unit membership modulo `pk.N`. -/
@[expose] def verifyWord (pk : RSAPublicKey) (idVal c : ℕ) (sig : List Bool) : Bool :=
  let ts := decodeSig sig
  decide (0 < pk.N) && decide (ts.1 < pk.N) && decide (ts.2 < pk.N) &&
    decide (Nat.Coprime ts.1 pk.N) && decide (Nat.Coprime ts.2 pk.N) &&
    (powMod pk.N ts.2 pk.e == (idVal % pk.N) * powMod pk.N ts.1 c % pk.N)

/-- Word-level simulated commitment `r ^ e * idVal⁻¹ ^ (c⁻¹ mod e) % N` (without knowing `sk`). -/
@[expose] def simCommitWord (N e idVal r c : ℕ) : ℕ :=
  powMod N r e * powMod N (BinaryGcd.modInv idVal N) (BinaryGcd.modInv c e) % N

/-- Word-level simulated response `r ^ c * idVal⁻¹ ^ ((c * (c⁻¹ mod e) - 1) / e) % N`. -/
@[expose] def simRespondWord (N e idVal r c : ℕ) : ℕ :=
  powMod N r c * powMod N (BinaryGcd.modInv idVal N) ((c * BinaryGcd.modInv c e - 1) / e) % N

/-- Word-level simulated Shamir IBS signature using `(simCommitWord, simRespondWord)`. -/
@[expose] def simSignCoreWord (N e idVal r c : ℕ) : List Bool :=
  encodeSig (simCommitWord N e idVal r c, simRespondWord N e idVal r c)

/-- Sample a unit nonce modulo `N` in strict PPT via `sampleModNat` followed by `unitOrOne`. -/
@[expose] noncomputable def sampleNonceWord (n N : ℕ) : ProbComp ℕ :=
  unitOrOne N <$> ProbComp.sampleModNat (n + (encNat N).length) N

/-- Ordered Shamir's trick key extraction for `c₂ < c₁`. -/
private def forkExtractStep (N e c₁ c₂ t s₁ s₂ : ℕ) : ℕ :=
  let r := commonRoot N e (c₁ - c₂) (s₁ * BinaryGcd.modInv s₂ N % N) t
  s₁ * BinaryGcd.modInv (powMod N r c₁) N % N

/-- Word-level two-fork secret-key extractor from two signatures sharing commitment `t` under
distinct challenges `c₁ ≠ c₂`. -/
def forkExtractKeyWord (N e c₁ c₂ t s₁ s₂ : ℕ) : ℕ :=
  if c₂ < c₁ then forkExtractStep N e c₁ c₂ t s₁ s₂
  else forkExtractStep N e c₂ c₁ t s₂ s₁

/-! ### Bridges to `Cslib.Crypto.Protocols.ShamirIBS` -/

theorem extractKeyWord_eq_zpow (desc : RSADesc) (u : (ZMod desc.modulus)ˣ) :
    extractKeyWord desc (zmodUnitToNat u) = zmodUnitToNat (u ^ desc.d) := by
  unfold extractKeyWord rsaInvert zmodUnitToNat
  have hval : ((u ^ desc.d : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val =
      (u : ZMod desc.modulus).val ^ desc.d % desc.modulus := by
    rw [Units.val_pow_eq_pow_val]
    conv_lhs =>
      rw [← ZMod.natCast_zmod_val (u : ZMod desc.modulus), ← Nat.cast_pow, ZMod.val_natCast]
  exact hval.symm

theorem commitWord_lt {N : ℕ} (hN : 0 < N) (e r : ℕ) : commitWord N e r < N := by
  simp [commitWord, powMod_of_ne_zero hN.ne', Nat.mod_lt _ hN]

theorem respondWord_lt {N : ℕ} (hN : 0 < N) (sk r c : ℕ) : respondWord N sk r c < N :=
  Nat.mod_lt _ hN

theorem simCommitWord_lt {N : ℕ} (hN : 0 < N) (e idVal r c : ℕ) :
    simCommitWord N e idVal r c < N :=
  Nat.mod_lt _ hN

theorem simRespondWord_lt {N : ℕ} (hN : 0 < N) (e idVal r c : ℕ) :
    simRespondWord N e idVal r c < N :=
  Nat.mod_lt _ hN

private theorem forkExtractStep_lt {N : ℕ} (hN : 0 < N) (e c₁ c₂ t s₁ s₂ : ℕ) :
    forkExtractStep N e c₁ c₂ t s₁ s₂ < N :=
  Nat.mod_lt _ hN

theorem forkExtractKeyWord_lt {N : ℕ} (hN : 0 < N) (e c₁ c₂ t s₁ s₂ : ℕ) :
    forkExtractKeyWord N e c₁ c₂ t s₁ s₂ < N := by
  unfold forkExtractKeyWord
  split_ifs <;> exact forkExtractStep_lt hN _ _ _ _ _ _

theorem signCoreWord_eq_sign (desc : RSADesc) (sk r : (ZMod desc.modulus)ˣ) (c : ℕ) :
    signCoreWord desc.modulus desc.e (zmodUnitToNat sk) (zmodUnitToNat r) c =
      encodeSig (zmodUnitToNat (Protocols.ShamirIBS.sign (fun _ _ _ => c) desc.e () sk () r).t,
        zmodUnitToNat (Protocols.ShamirIBS.sign (fun _ _ _ => c) desc.e () sk () r).s) := by
  have hN : desc.modulus ≠ 0 := desc.modulus_pos.ne'
  unfold signCoreWord commitWord respondWord Protocols.ShamirIBS.sign zmodUnitToNat
  rw [powMod_of_ne_zero hN, powMod_of_ne_zero hN]
  have ht : (r : ZMod desc.modulus).val ^ desc.e % desc.modulus =
      ((r ^ desc.e : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val := by
    rw [Units.val_pow_eq_pow_val]
    conv_rhs =>
      rw [← ZMod.natCast_zmod_val (r : ZMod desc.modulus), ← Nat.cast_pow, ZMod.val_natCast]
  have hs : (sk : ZMod desc.modulus).val * ((r : ZMod desc.modulus).val ^ c % desc.modulus) %
      desc.modulus = ((sk * r ^ c : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Nat.mul_mod_mod]
    conv_rhs =>
      rw [← ZMod.natCast_zmod_val (sk : ZMod desc.modulus),
        ← ZMod.natCast_zmod_val (r : ZMod desc.modulus), ← Nat.cast_pow, ← Nat.cast_mul,
        ZMod.val_natCast]
  rw [ht, hs]

/-- Word verification holds if and only if the decoded pair consists of canonical units satisfying
`Cslib.Crypto.Protocols.ShamirIBS.Verify` over `(ZMod pk.N)ˣ`. -/
theorem verifyWord_eq_true_iff_verify (pk : RSAPublicKey) (hN : 0 < pk.N)
    {idVal c : ℕ} (hid : Nat.Coprime idVal pk.N) (sig : List Bool) :
    verifyWord pk idVal c sig = true ↔
      (decodeSig sig).1 < pk.N ∧ (decodeSig sig).2 < pk.N ∧
      ∃ (htc : Nat.Coprime (decodeSig sig).1 pk.N) (hsc : Nat.Coprime (decodeSig sig).2 pk.N),
        @Protocols.ShamirIBS.Verify Unit (ZMod pk.N)ˣ Unit _
          (fun _ _ _ => c) pk.e () (ZMod.unitOfCoprime idVal hid) ()
          ⟨ZMod.unitOfCoprime (decodeSig sig).1 htc, ZMod.unitOfCoprime (decodeSig sig).2 hsc⟩ := by
  have : NeZero pk.N := ⟨hN.ne'⟩
  unfold verifyWord
  set ts := decodeSig sig
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, powMod_of_ne_zero hN.ne', hN,
    true_and]
  constructor
  · rintro ⟨⟨⟨⟨ht, hs⟩, htc⟩, hsc⟩, heq⟩
    refine ⟨ht, hs, htc, hsc, ?_⟩
    rw [Protocols.ShamirIBS.Verify]
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mul, ZMod.coe_unitOfCoprime,
      ← Nat.cast_pow, ← Nat.cast_mul]
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq]
    simpa [Nat.mod_mul_mod] using heq
  · rintro ⟨ht, hs, htc, hsc, hver⟩
    refine ⟨⟨⟨⟨ht, hs⟩, htc⟩, hsc⟩, ?_⟩
    rw [Protocols.ShamirIBS.Verify] at hver
    have hval := congrArg Units.val hver
    simp only [Units.val_pow_eq_pow_val, Units.val_mul, ZMod.coe_unitOfCoprime,
      ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff, Nat.ModEq] at hval
    simpa [Nat.mod_mul_mod] using hval

/-- Completeness of word-level signing and verification over `RSADesc`. -/
theorem verifyWord_signCoreWord (desc : RSADesc) (u r : (ZMod desc.modulus)ˣ) (c : ℕ) :
    verifyWord desc.publicKey (zmodUnitToNat (u ^ desc.e)) c
      (signCoreWord desc.modulus desc.e (zmodUnitToNat u) (zmodUnitToNat r) c) = true := by
  have hN := desc.modulus_pos
  have : NeZero desc.modulus := ⟨hN.ne'⟩
  rw [signCoreWord_eq_sign desc u r c,
    verifyWord_eq_true_iff_verify desc.publicKey hN (coprime_zmodUnitToNat (u ^ desc.e))]
  simp only [decodeSig_encodeSig]
  refine ⟨zmodUnitToNat_lt _, zmodUnitToNat_lt _, coprime_zmodUnitToNat _,
    coprime_zmodUnitToNat _, ?_⟩
  simp only [unitOfCoprime_zmodUnitToNat]
  exact Protocols.ShamirIBS.verify_sign (fun _ _ _ => c) desc.e () (rfl) () r

/-- Completeness of word-level signing using `extractKeyWord desc idVal` and arbitrary unit
randomness `r`. -/
theorem verifyWord_signCoreWord_extractKey (desc : RSADesc)
    {idVal r : ℕ} (hid : Nat.Coprime idVal desc.modulus) (hr : Nat.Coprime r desc.modulus)
    (c : ℕ) :
    verifyWord desc.publicKey idVal c
      (signCoreWord desc.modulus desc.e (extractKeyWord desc idVal) r c) = true := by
  have hN := desc.modulus_pos
  have : NeZero desc.modulus := ⟨hN.ne'⟩
  have hidMod : zmodUnitToNat ((ZMod.unitOfCoprime idVal hid ^ desc.d) ^ desc.e) =
      idVal % desc.modulus := by
    rw [← pow_mul, mul_comm desc.d desc.e]
    have hpow : (ZMod.unitOfCoprime idVal hid) ^ (desc.e * desc.d) =
        ZMod.unitOfCoprime idVal hid := by
      ext
      have hmod := rsa_pow_mul_modEq desc idVal
      simpa [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, ← Nat.cast_pow,
        ZMod.natCast_eq_natCast_iff] using hmod
    simp [hpow, zmodUnitToNat, ZMod.coe_unitOfCoprime, ZMod.val_natCast]
  have hsk : extractKeyWord desc idVal = zmodUnitToNat (ZMod.unitOfCoprime idVal hid ^ desc.d) := by
    unfold extractKeyWord rsaInvert zmodUnitToNat
    simp [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, ← Nat.cast_pow, ZMod.val_natCast]
  have hr' : zmodUnitToNat (ZMod.unitOfCoprime r hr) = r % desc.modulus := by
    simp [zmodUnitToNat, ZMod.coe_unitOfCoprime, ZMod.val_natCast]
  have hsign : signCoreWord desc.modulus desc.e (extractKeyWord desc idVal) r c =
      signCoreWord desc.modulus desc.e (zmodUnitToNat (ZMod.unitOfCoprime idVal hid ^ desc.d))
        (zmodUnitToNat (ZMod.unitOfCoprime r hr)) c := by
    have hrpow (k : ℕ) : (r % desc.modulus) ^ k % desc.modulus = r ^ k % desc.modulus :=
      (Nat.mod_modEq r desc.modulus).pow k
    unfold signCoreWord commitWord respondWord
    rw [hsk, hr', powMod_of_ne_zero hN.ne', powMod_of_ne_zero hN.ne', powMod_of_ne_zero hN.ne',
      powMod_of_ne_zero hN.ne', hrpow desc.e, hrpow c]
  have hv := verifyWord_signCoreWord desc (ZMod.unitOfCoprime idVal hid ^ desc.d)
    (ZMod.unitOfCoprime r hr) c
  rw [hidMod] at hv
  rw [hsign]
  unfold verifyWord at hv ⊢
  simpa [Nat.mod_mod] using hv

/-! ### Zero-knowledge simulation identity and PMF equality -/

private theorem modInv_zmod_eq_inv {N : ℕ} (hN : 0 < N) {x : ℕ} (hx : Nat.Coprime x N) :
    (BinaryGcd.modInv x N : ZMod N) = ((ZMod.unitOfCoprime x hx)⁻¹ : (ZMod N)ˣ) := by
  have : NeZero N := ⟨hN.ne'⟩
  symm
  exact Units.inv_eq_of_mul_eq_one_right (by
    rw [ZMod.coe_unitOfCoprime, ← Nat.cast_mul, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact BinaryGcd.mul_modInv_modEq_one hN hx)

/-- Exact identity coupling real signing at shifted randomness `r * u ^ (-(k : ℤ))` with the
keyless simulator `simSignCoreWord` at `r`. -/
theorem signCoreWord_eq_simSignCoreWord (desc : RSADesc) (he : 2 ≤ desc.e)
    {c : ℕ} (hc : Nat.Coprime c desc.e) (u r : (ZMod desc.modulus)ˣ) :
    signCoreWord desc.modulus desc.e (zmodUnitToNat u)
        (zmodUnitToNat (r * u ^ (-(BinaryGcd.modInv c desc.e : ℤ)))) c =
      simSignCoreWord desc.modulus desc.e (zmodUnitToNat (u ^ desc.e)) (zmodUnitToNat r) c := by
  have hN := desc.modulus_pos
  have : NeZero desc.modulus := ⟨hN.ne'⟩
  set k := BinaryGcd.modInv c desc.e
  set m := (c * k - 1) / desc.e
  have hbez : c * k = desc.e * m + 1 := mul_modInv_eq_mul_div_add_one he hc
  set idVal := zmodUnitToNat (u ^ desc.e)
  have hidCop : Nat.Coprime idVal desc.modulus := coprime_zmodUnitToNat _
  have hInv : (BinaryGcd.modInv idVal desc.modulus : ZMod desc.modulus) =
      ((u ^ desc.e)⁻¹ : (ZMod desc.modulus)ˣ) := by
    simpa [idVal, unitOfCoprime_zmodUnitToNat] using modInv_zmod_eq_inv hN hidCop
  set r' := r * u ^ (-(k : ℤ))
  have ht_units : r' ^ desc.e = r ^ desc.e * ((u ^ desc.e)⁻¹ : (ZMod desc.modulus)ˣ) ^ k := by
    rw [mul_pow, ← zpow_natCast (u ^ (-(k : ℤ))) desc.e, ← zpow_mul,
      mul_comm (-(k : ℤ)) desc.e, zpow_mul, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow]
  have hs_units : u * r' ^ c =
      r ^ c * ((u ^ desc.e)⁻¹ : (ZMod desc.modulus)ˣ) ^ m := by
    have hpow : u * (u ^ (-(k : ℤ))) ^ c = ((u ^ desc.e)⁻¹ : (ZMod desc.modulus)ˣ) ^ m := by
      calc u * (u ^ (-(k : ℤ))) ^ c
          = u ^ (1 : ℤ) * u ^ (-(k : ℤ) * c) := by rw [zpow_one, ← zpow_natCast, ← zpow_mul]
        _ = u ^ ((1 : ℤ) + -(k : ℤ) * c) := (zpow_add u _ _).symm
        _ = u ^ (-(m : ℤ) * desc.e) := by
            congr 1
            have hz : (c : ℤ) * k = desc.e * m + 1 := by exact_mod_cast hbez
            linarith
        _ = (u ^ (desc.e : ℤ)) ^ (-(m : ℤ)) := by rw [← zpow_mul, mul_comm]
        _ = ((u ^ desc.e)⁻¹ : (ZMod desc.modulus)ˣ) ^ m := by
            rw [zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow]
    calc u * (r * u ^ (-(k : ℤ))) ^ c
        = u * (r ^ c * (u ^ (-(k : ℤ))) ^ c) := by rw [mul_pow]
      _ = r ^ c * (u * (u ^ (-(k : ℤ))) ^ c) := by rw [mul_left_comm]
      _ = r ^ c * ((u ^ desc.e)⁻¹ : (ZMod desc.modulus)ˣ) ^ m := by rw [hpow]
  have ht_nat : commitWord desc.modulus desc.e (zmodUnitToNat r') =
      simCommitWord desc.modulus desc.e idVal (zmodUnitToNat r) c := by
    unfold commitWord simCommitWord
    rw [powMod_of_ne_zero hN.ne', powMod_of_ne_zero hN.ne', powMod_of_ne_zero hN.ne',
      Nat.mod_mul_mod, Nat.mul_mod_mod]
    rw [← ZMod.val_natCast (n := desc.modulus) (zmodUnitToNat r' ^ desc.e),
      ← ZMod.val_natCast (n := desc.modulus)
        (zmodUnitToNat r ^ desc.e * BinaryGcd.modInv idVal desc.modulus ^ k)]
    congr 1
    simp only [Nat.cast_mul, Nat.cast_pow, hInv, zmodUnitToNat, ZMod.natCast_zmod_val,
      ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    exact congrArg Units.val ht_units
  have hs_nat : respondWord desc.modulus (zmodUnitToNat u) (zmodUnitToNat r') c =
      simRespondWord desc.modulus desc.e idVal (zmodUnitToNat r) c := by
    unfold respondWord simRespondWord
    rw [powMod_of_ne_zero hN.ne', powMod_of_ne_zero hN.ne', powMod_of_ne_zero hN.ne',
      Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mul_mod_mod]
    rw [← ZMod.val_natCast (n := desc.modulus) (zmodUnitToNat u * zmodUnitToNat r' ^ c),
      ← ZMod.val_natCast (n := desc.modulus)
        (zmodUnitToNat r ^ c * BinaryGcd.modInv idVal desc.modulus ^ m)]
    congr 1
    simp only [Nat.cast_mul, Nat.cast_pow, hInv, zmodUnitToNat, ZMod.natCast_zmod_val,
      ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    exact congrArg Units.val hs_units
  rw [signCoreWord, simSignCoreWord, ht_nat, hs_nat]

/-- Under uniform `r ← (ZMod N)ˣ`, keyless `simSignCoreWord` has the exact same output law as real
signing with secret key `u`. -/
theorem pmf_simSignCoreWord_eq_signCoreWord (desc : RSADesc) (he : 2 ≤ desc.e)
    {c : ℕ} (hc : Nat.Coprime c desc.e) (u : (ZMod desc.modulus)ˣ) :
    (PMF.uniformOfFintype (ZMod desc.modulus)ˣ).map
        (fun r => simSignCoreWord desc.modulus desc.e (zmodUnitToNat (u ^ desc.e))
          (zmodUnitToNat r) c) =
      (PMF.uniformOfFintype (ZMod desc.modulus)ˣ).map
        (fun r => signCoreWord desc.modulus desc.e (zmodUnitToNat u) (zmodUnitToNat r) c) := by
  relabel_uniform Equiv.mulRight (u ^ (-(BinaryGcd.modInv c desc.e : ℤ))) with r
  exact (signCoreWord_eq_simSignCoreWord desc he hc u r).symm

/-- Keyless simulated signatures always pass `verifyWord` whenever `c` is coprime to `pk.e` and
`idVal`, `r` are units modulo `pk.N`. -/
theorem verifyWord_simSignCoreWord (desc : RSADesc) (he : 2 ≤ desc.e)
    {c : ℕ} (hc : Nat.Coprime c desc.e) (u r : (ZMod desc.modulus)ˣ) :
    verifyWord desc.publicKey (zmodUnitToNat (u ^ desc.e)) c
      (simSignCoreWord desc.modulus desc.e (zmodUnitToNat (u ^ desc.e)) (zmodUnitToNat r) c) =
      true := by
  rw [← signCoreWord_eq_simSignCoreWord desc he hc u r]
  exact verifyWord_signCoreWord desc u _ c

/-! ### Two-fork secret key extraction -/

private theorem forkExtractStep_pow_modEq {N e c₁ c₂ t s₁ s₂ idVal : ℕ} (hN : 0 < N)
    (hlt : c₂ < c₁) (hcop : Nat.Coprime e (c₁ - c₂)) (ht : Nat.Coprime t N)
    (hs₁ : Nat.Coprime s₁ N) (hs₂ : Nat.Coprime s₂ N) (hid : Nat.Coprime idVal N)
    (h₁ : s₁ ^ e ≡ idVal * t ^ c₁ [MOD N]) (h₂ : s₂ ^ e ≡ idVal * t ^ c₂ [MOD N]) :
    Nat.Coprime (forkExtractStep N e c₁ c₂ t s₁ s₂) N ∧
      forkExtractStep N e c₁ c₂ t s₁ s₂ ^ e ≡ idVal [MOD N] := by
  have : NeZero N := ⟨hN.ne'⟩
  set S₁ := ZMod.unitOfCoprime s₁ hs₁
  set S₂ := ZMod.unitOfCoprime s₂ hs₂
  set T := ZMod.unitOfCoprime t ht
  set I := ZMod.unitOfCoprime idVal hid
  set w := s₁ * BinaryGcd.modInv s₂ N % N
  have hS₂inv : (BinaryGcd.modInv s₂ N : ZMod N) = (S₂⁻¹ : (ZMod N)ˣ) :=
    modInv_zmod_eq_inv hN hs₂
  have hw_zmod : (w : ZMod N) = ((S₁ * S₂⁻¹ : (ZMod N)ˣ) : ZMod N) := by
    simp [w, hS₂inv, S₁, ZMod.coe_unitOfCoprime]
  have hw_cop : Nat.Coprime w N := by
    have hltW : w < N := Nat.mod_lt _ hN
    have hval : ((S₁ * S₂⁻¹ : (ZMod N)ˣ) : ZMod N).val = w := by
      rw [← hw_zmod, ZMod.val_natCast, Nat.mod_eq_of_lt hltW]
    rw [← hval]
    exact ZMod.val_coe_unit_coprime _
  have hEq₁ : S₁ ^ e = I * T ^ c₁ := Units.ext (by
    simpa [S₁, I, T, Units.val_pow_eq_pow_val, Units.val_mul, ZMod.coe_unitOfCoprime,
      ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff] using h₁)
  have hEq₂ : S₂ ^ e = I * T ^ c₂ := Units.ext (by
    simpa [S₂, I, T, Units.val_pow_eq_pow_val, Units.val_mul, ZMod.coe_unitOfCoprime,
      ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff] using h₂)
  have hw_units : (S₁ * S₂⁻¹) ^ e = T ^ (c₁ - c₂) := by
    rw [mul_pow, inv_pow, hEq₁, hEq₂, mul_inv, mul_mul_mul_comm, mul_inv_cancel, one_mul]
    conv_lhs => rw [show c₁ = (c₁ - c₂) + c₂ from (Nat.sub_add_cancel hlt.le).symm]
    rw [pow_add, mul_inv_cancel_right]
  have hw_mod : w ^ e ≡ t ^ (c₁ - c₂) [MOD N] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, hw_zmod,
      ← Units.val_pow_eq_pow_val, hw_units, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
  set r := commonRoot N e (c₁ - c₂) w t
  have hr_cop : Nat.Coprime r N := commonRoot_coprime hN hcop hw_cop ht hw_mod
  have hr_mod : r ^ e ≡ t [MOD N] := commonRoot_pow_modEq_right hN hcop hw_cop hw_mod
  set R := ZMod.unitOfCoprime r hr_cop
  have hRe : R ^ e = T := Units.ext (by
    simpa [R, T, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, ← Nat.cast_pow,
      ZMod.natCast_eq_natCast_iff] using hr_mod)
  have hrc₁_cop : Nat.Coprime (powMod N r c₁) N := by
    rw [powMod_of_ne_zero hN.ne']
    exact (Nat.mod_modEq (r ^ c₁) N).gcd_eq.trans (hr_cop.pow_left c₁)
  have hrc₁_eq : ZMod.unitOfCoprime (powMod N r c₁) hrc₁_cop = R ^ c₁ := Units.ext (by
    simp [powMod_of_ne_zero hN.ne', R, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime])
  have hsk_zmod : (forkExtractStep N e c₁ c₂ t s₁ s₂ : ZMod N) =
      ((S₁ * (R ^ c₁)⁻¹ : (ZMod N)ˣ) : ZMod N) := by
    have hinv := modInv_zmod_eq_inv hN hrc₁_cop
    rw [hrc₁_eq] at hinv
    simp [forkExtractStep, w, r, hinv, S₁, ZMod.coe_unitOfCoprime]
  have hsk_cop : Nat.Coprime (forkExtractStep N e c₁ c₂ t s₁ s₂) N := by
    have hltSk := forkExtractStep_lt hN e c₁ c₂ t s₁ s₂
    have hval := congrArg ZMod.val hsk_zmod
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hltSk] at hval
    rw [hval]
    exact ZMod.val_coe_unit_coprime _
  refine ⟨hsk_cop, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, hsk_zmod, ← Units.val_pow_eq_pow_val]
  rw [mul_pow, inv_pow, hEq₁, pow_right_comm, hRe, mul_inv_cancel_right, ZMod.coe_unitOfCoprime]

/-- Two-fork key extraction recovers a unit `e`-th root of `idVal` modulo `N`. -/
theorem forkExtractKeyWord_pow_modEq {N e c₁ c₂ t s₁ s₂ idVal : ℕ} (hN : 0 < N)
    (hne : c₁ ≠ c₂) (hcop : Nat.Coprime e ((c₁ : ℤ) - c₂).natAbs)
    (ht : Nat.Coprime t N) (hs₁ : Nat.Coprime s₁ N) (hs₂ : Nat.Coprime s₂ N)
    (hid : Nat.Coprime idVal N)
    (h₁ : s₁ ^ e ≡ idVal * t ^ c₁ [MOD N]) (h₂ : s₂ ^ e ≡ idVal * t ^ c₂ [MOD N]) :
    Nat.Coprime (forkExtractKeyWord N e c₁ c₂ t s₁ s₂) N ∧
      forkExtractKeyWord N e c₁ c₂ t s₁ s₂ ^ e ≡ idVal [MOD N] := by
  unfold forkExtractKeyWord
  split_ifs with hlt
  · have habs : ((c₁ : ℤ) - c₂).natAbs = c₁ - c₂ := by omega
    rw [habs] at hcop
    exact forkExtractStep_pow_modEq hN hlt hcop ht hs₁ hs₂ hid h₁ h₂
  · have hgt : c₁ < c₂ := by omega
    have habs : ((c₁ : ℤ) - c₂).natAbs = c₂ - c₁ := by omega
    rw [habs] at hcop
    exact forkExtractStep_pow_modEq hN hgt hcop ht hs₂ hs₁ hid h₂ h₁

/-- Unwrapping the blinding unit `u` from an extracted root `sk` with `sk ^ e ≡ y * u ^ e [MOD N]`
recovers the exact RSA preimage `x` when `y ≡ x ^ e [MOD N]`. -/
theorem unblind_eq_of_pow_modEq (desc : RSADesc) {sk u x y : ℕ}
    (hx : x < desc.modulus) (hsk : Nat.Coprime sk desc.modulus) (hu : Nat.Coprime u desc.modulus)
    (hy : (y : ZMod desc.modulus) = (x : ZMod desc.modulus) ^ desc.e)
    (heq : sk ^ desc.e ≡ y * u ^ desc.e [MOD desc.modulus]) :
    sk * BinaryGcd.modInv u desc.modulus % desc.modulus = x := by
  have hN := desc.modulus_pos
  have : NeZero desc.modulus := ⟨hN.ne'⟩
  have hx_cop : Nat.Coprime x desc.modulus := by
    have hprod : Nat.Coprime (y * u ^ desc.e) desc.modulus :=
      heq.gcd_eq.symm.trans (hsk.pow_left _)
    have hy_cop : Nat.Coprime y desc.modulus :=
      Nat.Coprime.coprime_dvd_left (dvd_mul_right _ _) hprod
    have hxpow : (x ^ desc.e : ℕ) ≡ y [MOD desc.modulus] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, hy]
    exact (Nat.coprime_pow_left_iff desc.e_pos x desc.modulus).mp
      (hxpow.gcd_eq.trans hy_cop)
  set U := ZMod.unitOfCoprime u hu
  set X := ZMod.unitOfCoprime x hx_cop
  set SK := ZMod.unitOfCoprime sk hsk
  set R := SK * U⁻¹
  have hRe : R ^ desc.e = X ^ desc.e := Units.ext (by
    have hpow : (sk : ZMod desc.modulus) ^ desc.e =
        (x : ZMod desc.modulus) ^ desc.e * (u : ZMod desc.modulus) ^ desc.e := by
      have hheq : (sk ^ desc.e : ZMod desc.modulus) = (y : ZMod desc.modulus) * u ^ desc.e := by
        simpa [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff] using heq
      simpa [Nat.cast_pow, hy, mul_assoc] using hheq
    have hU : (u : ZMod desc.modulus) ^ desc.e *
        ((U⁻¹ : (ZMod desc.modulus)ˣ) : ZMod desc.modulus) ^ desc.e = 1 := by
      rw [← mul_pow, ← show (U : ZMod desc.modulus) = u from ZMod.coe_unitOfCoprime u hu,
        ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow]
    calc ((R ^ desc.e : (ZMod desc.modulus)ˣ) : ZMod desc.modulus)
        = (sk : ZMod desc.modulus) ^ desc.e *
            ((U⁻¹ : (ZMod desc.modulus)ˣ) : ZMod desc.modulus) ^ desc.e := by
            simp [R, SK, mul_pow, Units.val_pow_eq_pow_val, Units.val_mul, ZMod.coe_unitOfCoprime]
      _ = (x : ZMod desc.modulus) ^ desc.e *
            ((u : ZMod desc.modulus) ^ desc.e *
              ((U⁻¹ : (ZMod desc.modulus)ˣ) : ZMod desc.modulus) ^ desc.e) := by
            rw [hpow, mul_assoc]
      _ = ((X ^ desc.e : (ZMod desc.modulus)ˣ) : ZMod desc.modulus) := by
            simp [hU, X, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime])
  have hRX : R = X := rsaEval_bijective_units desc |>.injective hRe
  have hmodInv := modInv_zmod_eq_inv hN hu
  have hz : ((sk * BinaryGcd.modInv u desc.modulus % desc.modulus : ℕ) : ZMod desc.modulus) =
      (x : ZMod desc.modulus) := by
    have hval := congrArg Units.val hRX
    simp only [R, SK, U, X, Units.val_mul, ZMod.coe_unitOfCoprime] at hval
    simpa [ZMod.natCast_mod, Nat.cast_mul, hmodInv] using hval
  have hlt : sk * BinaryGcd.modInv u desc.modulus % desc.modulus < desc.modulus :=
    Nat.mod_lt _ hN
  have hval := congrArg ZMod.val hz
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hx] at hval

/-! ### Polynomial-time and strict-PPT certificates -/

@[fun_prop]
theorem computableInPolyTime_encodeSig :
    ComputableInPolyTime encodeSig (encProd encNat encNat) encBits :=
  (ComputableInPolyTime.id' (encIn := encProd encNat encNat)).encoding_comp

@[fun_prop]
theorem computableInPolyTime_decodeSig :
    ComputableInPolyTime decodeSig encBits (encProd encNat encNat) :=
  sigDecoder.computableInPolyTime

@[fun_prop]
theorem computableInPolyTime_hashPoint {α : Type} {enc : α ↪ List Bool}
    {id : α → List Bool} {t : α → ℕ} {msg : α → List Bool}
    (hid : ComputableInPolyTime id enc encBits)
    (ht : ComputableInPolyTime t enc encNat)
    (hmsg : ComputableInPolyTime msg enc encBits) :
    ComputableInPolyTime (fun a => hashPoint (id a) (t a) (msg a)) enc encBits :=
  (hid.prod (ht.prod hmsg)).encoding_comp

@[fun_prop]
theorem computableInPolyTime_idOfHashPoint :
    ComputableInPolyTime idOfHashPoint encBits encBits :=
  hashPointDecoder.computableInPolyTime.fst'

@[fun_prop]
theorem computableInPolyTime_challengeVal {α : Type} {enc : α ↪ List Bool}
    {c : α → List Bool} (hc : ComputableInPolyTime c enc encBits) :
    ComputableInPolyTime (fun a => challengeVal (c a)) enc encNat :=
  ComputableInPolyTime.binary_add' (ComputableInPolyTime.bitsToNat.comp hc)
    (ComputableInPolyTime.const 1)

@[fun_prop]
theorem computableInPolyTime_commitWord {α : Type} {enc : α ↪ List Bool}
    {N e r : α → ℕ} (hN : ComputableInPolyTime N enc encNat)
    (he : ComputableInPolyTime e enc encNat) (hr : ComputableInPolyTime r enc encNat) :
    ComputableInPolyTime (fun a => commitWord (N a) (e a) (r a)) enc encNat :=
  computableInPolyTime_powMod hN hr he

@[fun_prop]
theorem computableInPolyTime_respondWord {α : Type} {enc : α ↪ List Bool}
    {N sk r c : α → ℕ} (hN : ComputableInPolyTime N enc encNat)
    (hsk : ComputableInPolyTime sk enc encNat) (hr : ComputableInPolyTime r enc encNat)
    (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun a => respondWord (N a) (sk a) (r a) (c a)) enc encNat :=
  ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_mul' hsk (computableInPolyTime_powMod hN hr hc)) hN

@[fun_prop]
theorem computableInPolyTime_signCoreWord {α : Type} {enc : α ↪ List Bool}
    {N e sk r c : α → ℕ} (hN : ComputableInPolyTime N enc encNat)
    (he : ComputableInPolyTime e enc encNat) (hsk : ComputableInPolyTime sk enc encNat)
    (hr : ComputableInPolyTime r enc encNat) (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun a => signCoreWord (N a) (e a) (sk a) (r a) (c a)) enc encBits :=
  computableInPolyTime_encodeSig.comp
    ((computableInPolyTime_commitWord hN he hr).prod
      (computableInPolyTime_respondWord hN hsk hr hc))

@[fun_prop]
theorem computableInPolyTime_verifyWord {α : Type} {enc : α ↪ List Bool}
    {pk : α → RSAPublicKey} {idVal c : α → ℕ} {sig : α → List Bool}
    (hpk : ComputableInPolyTime pk enc encRSAPublicKey)
    (hid : ComputableInPolyTime idVal enc encNat)
    (hc : ComputableInPolyTime c enc encNat)
    (hsig : ComputableInPolyTime sig enc encBits) :
    ComputableInPolyTime (fun a => verifyWord (pk a) (idVal a) (c a) (sig a)) enc encBool := by
  have _ := @ComputableInPolyTime.binary_gcd'
  have _ := @computableInPolyTime_powMod
  realize_ppt [verifyWord]

@[fun_prop]
theorem computableInPolyTime_simCommitWord {α : Type} {enc : α ↪ List Bool}
    {N e idVal r c : α → ℕ} (hN : ComputableInPolyTime N enc encNat)
    (he : ComputableInPolyTime e enc encNat) (hid : ComputableInPolyTime idVal enc encNat)
    (hr : ComputableInPolyTime r enc encNat) (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime
      (fun a => simCommitWord (N a) (e a) (idVal a) (r a) (c a)) enc encNat := by
  have _ := @ComputableInPolyTime.binary_modInv'
  have _ := @computableInPolyTime_powMod
  realize_ppt [simCommitWord]

@[fun_prop]
theorem computableInPolyTime_simRespondWord {α : Type} {enc : α ↪ List Bool}
    {N e idVal r c : α → ℕ} (hN : ComputableInPolyTime N enc encNat)
    (he : ComputableInPolyTime e enc encNat) (hid : ComputableInPolyTime idVal enc encNat)
    (hr : ComputableInPolyTime r enc encNat) (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime
      (fun a => simRespondWord (N a) (e a) (idVal a) (r a) (c a)) enc encNat := by
  have _ := ComputableInPolyTime.binary_modInv' hc he
  have hm : ComputableInPolyTime (fun a => (c a * BinaryGcd.modInv (c a) (e a) - 1) / e a)
      enc encNat := by polytime
  have _ := computableInPolyTime_powMod hN hr hc
  have _ := computableInPolyTime_powMod hN (ComputableInPolyTime.binary_modInv' hid hN) hm
  polytime [simRespondWord]

@[fun_prop]
theorem computableInPolyTime_simSignCoreWord {α : Type} {enc : α ↪ List Bool}
    {N e idVal r c : α → ℕ} (hN : ComputableInPolyTime N enc encNat)
    (he : ComputableInPolyTime e enc encNat) (hid : ComputableInPolyTime idVal enc encNat)
    (hr : ComputableInPolyTime r enc encNat) (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime
      (fun a => simSignCoreWord (N a) (e a) (idVal a) (r a) (c a)) enc encBits :=
  computableInPolyTime_encodeSig.comp
    ((computableInPolyTime_simCommitWord hN he hid hr hc).prod
      (computableInPolyTime_simRespondWord hN he hid hr hc))

@[fun_prop]
private theorem computableInPolyTime_forkExtractStep {α : Type} {enc : α ↪ List Bool}
    {N e c₁ c₂ t s₁ s₂ : α → ℕ} (hN : ComputableInPolyTime N enc encNat)
    (he : ComputableInPolyTime e enc encNat) (hc₁ : ComputableInPolyTime c₁ enc encNat)
    (hc₂ : ComputableInPolyTime c₂ enc encNat) (ht : ComputableInPolyTime t enc encNat)
    (hs₁ : ComputableInPolyTime s₁ enc encNat) (hs₂ : ComputableInPolyTime s₂ enc encNat) :
    ComputableInPolyTime
      (fun a => forkExtractStep (N a) (e a) (c₁ a) (c₂ a) (t a) (s₁ a) (s₂ a)) enc encNat := by
  have hw : ComputableInPolyTime (fun a => s₁ a * BinaryGcd.modInv (s₂ a) (N a) % N a)
      enc encNat := by
    have _ := ComputableInPolyTime.binary_modInv' hs₂ hN
    realize_ppt
  have hr := computableInPolyTime_commonRoot hN he
    (by polytime : ComputableInPolyTime (fun a => c₁ a - c₂ a) enc encNat) hw ht
  have _ := ComputableInPolyTime.binary_modInv' (computableInPolyTime_powMod hN hr hc₁) hN
  realize_ppt [forkExtractStep]

@[fun_prop]
theorem computableInPolyTime_forkExtractKeyWord {α : Type} {enc : α ↪ List Bool}
    {N e c₁ c₂ t s₁ s₂ : α → ℕ} (hN : ComputableInPolyTime N enc encNat)
    (he : ComputableInPolyTime e enc encNat) (hc₁ : ComputableInPolyTime c₁ enc encNat)
    (hc₂ : ComputableInPolyTime c₂ enc encNat) (ht : ComputableInPolyTime t enc encNat)
    (hs₁ : ComputableInPolyTime s₁ enc encNat) (hs₂ : ComputableInPolyTime s₂ enc encNat) :
    ComputableInPolyTime
      (fun a => forkExtractKeyWord (N a) (e a) (c₁ a) (c₂ a) (t a) (s₁ a) (s₂ a))
      enc encNat := by
  realize_ppt [forkExtractKeyWord]

@[fun_prop]
theorem isPPTOn_sampleNonceWord {α : Type} {enc : α ↪ List Bool}
    {n N : α → ℕ} (hn : ComputableInPolyTime n enc encUnary)
    (hN : ComputableInPolyTime N enc encNat) :
    IsPPTOn enc encNat (fun a => sampleNonceWord (n a) (N a)) := by
  have _ := @computableInPolyTime_unitOrOne
  have _ := @isPPTOn_sampleModNat
  realize_ppt [sampleNonceWord]

/-! ### Statistical closeness for unit-nonce sampling -/

/-- Replacing uniform units in `(ZMod N)ˣ` (encoded as `zmodUnitToNat`) with `sampleNonceWord`
costs at most `5 / 2 ^ n` in statistical distance when `p, q` have at least `n` bits. -/
theorem closeTo_sampleNonceWord_uniform (desc : RSADesc) (n : ℕ)
    (hpn : n ≤ desc.p.size) (hqn : n ≤ desc.q.size) :
    CloseTo (ProbComp.eval (sampleNonceWord n desc.modulus))
      ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).map zmodUnitToNat)
      (5 / 2 ^ n : ℝ≥0) := by
  have : NeZero (desc.p * desc.q) := ⟨desc.modulus_pos.ne'⟩
  rw [sampleNonceWord, ProbComp.eval_map]
  exact closeTo_sampleModNat_unitOrOne desc.hp desc.hq desc.hpq hpn hqn

end Cslib.Crypto.ShamirIBS
