/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
public import CslibFrontier.Crypto.Computational.Paillier
public import CslibFrontier.Crypto.Game.StatisticalIndistinguishability

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Computational.Paillier.Statistical
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Protocols.Threshold.LindellECDSA
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Lindell '17 Two-Party ECDSA: Word-Level Signing and Semi-Honest Corrupt-Party-1 Simulation

Word-level two-party signing execution, exact pointwise correctness, and semi-honest
Corrupt-Party-1 statistical simulation bridging `Paillier.encrypt`'s dyadic unit sampler,
extending `CslibFrontier.Crypto.Protocols.Threshold.LindellECDSA` toward Yehuda Lindell's
two-party ECDSA protocol ([Lindell2017ECDSA]; [Lindell2021ECDSA]; tracked in #13744).

## Main components

1. **Word-level signing and exact correctness**:
   `lindellWordParty2Msg` (using `Paillier.encrypt`, `Paillier.addCiphertexts`, `powMod`, and
   `ProbComp.sampleModNat`) and `lindellWordParty1Finish` (using `Paillier.decrypt` and
   `PrimeOrderGroupFamily.invModNat`) satisfy exact pointwise ECDSA `s`-coordinate recovery on the
   full encryption support under `B_ρ * q + q ^ 2 ≤ N`
   (`lindellWordParty1Finish_mem_support_lindellWordParty2Msg`), alongside the polynomial-time
   single-party signing baseline `ecdsaWordSign` (`computableInPolyTime_ecdsaWordSign`). Separate
   `IsPPTOn` / `ComputableInPolyTime` certificates for `lindellWordParty2Msg`,
   `lindellWordParty1Finish`, and `lindellWordParty1RealView` are not proved in this file.
2. **Word-level semi-honest Corrupt-Party-1 statistical simulation**:
   Over a polynomial-time parameter schedule `LindellWordSchedule F`, sampling nonzero exponents
   via `PrimeOrderGroupFamily.sampleNonzeroExp` and bridging `Paillier.encrypt` via
   `Paillier.closeTo_encrypt_paillierEncrypt` transfers `lindell_party1_c3_stat_sim_le` to
   `CloseTo` bounds `q / B_ρ + 12 / 2 ^ n` on `c₃` (`closeTo_lindellWordParty2Msg_simC3`) and
   `q / B_ρ + 16 / 2 ^ n` on the full Corrupt-Party-1 word view
   (`closeTo_lindellWordParty1RealView_simView`), with an explicit uniform strict PPT simulator
   view (`isPPTOn_lindellWordParty1SimView`) and `StatisticallyIndistinguishable` ensembles
   (`lindell_party1_word_stat_indistinguishable`) whenever `q / B_ρ` is negligible.

## Scope and remaining gaps (tracked in #13744)

This module is a **single-session word-level signing and semi-honest Corrupt-Party-1 step**, not
full malicious Lindell '17 security (no `CslibFrontierResults/` registration is claimed here):

* **Semi-honest Corrupt Party 1**: `lindellWordParty1RealEnsemble`, `lindellWordParty1SimEnsemble`,
  and `closeTo_lindellWordParty1RealView_simView` assume Party 1's Paillier key pair
  `(pk, sk) ← Paillier.keyGen gen n` and key ciphertext `cKey ← Paillier.encrypt n pk (x₁ % q)`
  are honestly generated (supported in `Paillier.encrypt`), matching
  `CslibFrontier.Crypto.Protocols.Threshold.LindellECDSA`.
* **Direct `nonceWord` output in simulation**: `lindellWordParty1SimView` emits
  `nonceWord = F.smul (d, k, gWord)` directly from the sampled ECDSA session `(x, k)` rather than
  recovering `R` from `(sigR, sigS)` (matching `ecdsaRecoverNoncePoint` on `sigS ≠ 0`, while
  carrying strictly more information on the degenerate `sigS = 0` event, mirroring
  `LindellECDSA.lean`).
* Group parameters, `rxWord`, blinding bound `B_ρ`, message scalar `m'`, and fixed corrupt shares
  are specified by a deterministic polynomial-time schedule `LindellWordSchedule F`.
* Semi-honest Corrupt-Party-2 `c_key` ciphertext hybridization and Paillier IND-CPA / `DCR`
  reductions, interactive multi-round commitments/coin-tossing, Schnorr PoK rewinding extraction,
  and Paillier range/well-formedness ZK proofs blocking `lindellMaliciousC3` are tracked in
  #13744. Bibliographic metadata for [Lindell2017ECDSA] and [Lindell2021ECDSA] is Crossref-checked
  only, so internal theorem/section locators are omitted.

## Main definitions

* `Cslib.Crypto.Protocols.Threshold.lindellWordMtilde`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordVtilde`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordScaleAddC3`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordParty2Msg`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordParty1Finish`,
  `Cslib.Crypto.Protocols.Threshold.ecdsaWordSign`: word-level 2P ECDSA signing primitives.
* `Cslib.Crypto.Protocols.Threshold.LindellWordSchedule`: polynomial-time parameter schedule over a
  `PrimeOrderGroupFamily`.
* `Cslib.Crypto.Protocols.Threshold.LindellParty1WordView`,
  `Cslib.Crypto.Protocols.Threshold.encLindellParty1WordView`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordParty1SimC3`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordParty1RealView`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordParty1SimView`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordParty1RealEnsemble`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordParty1SimEnsemble`: word-level semi-honest
  Corrupt-Party-1 real and simulated views and ensembles.

## Main results

* `Cslib.Crypto.Protocols.Threshold.computableInPolyTime_ecdsaWordSign`,
  `Cslib.Crypto.Protocols.Threshold.ecdsaWordSign_eq`: polynomial-time certificate and field-level
  equivalence for single-party `ecdsaWordSign`.
* `Cslib.Crypto.Protocols.Threshold.lindellWordParty1Finish_mem_support_lindellWordParty2Msg`:
  exact pointwise word-level signing correctness on the full `Paillier.encrypt` support.
* `Cslib.Crypto.Protocols.Threshold.isPPTOn_lindellWordParty1SimView`: uniform strict PPT
  certificate for the Corrupt-Party-1 simulator view `lindellWordParty1SimView`.
* `Cslib.Crypto.Protocols.Threshold.closeTo_lindellWordParty2Msg_simC3`,
  `Cslib.Crypto.Protocols.Threshold.closeTo_lindellWordParty1RealView_simView`,
  `Cslib.Crypto.Protocols.Threshold.lindell_party1_word_stat_indistinguishable`: word-level
  semi-honest Corrupt-Party-1 statistical closeness bridges and `StatisticallyIndistinguishable`
  ensembles (yielding computational indistinguishability via
  `StatisticallyIndistinguishable.computationallyIndistinguishable`).

## References

* [Y. Lindell, *Fast Secure Two-Party ECDSA Signing* (CRYPTO 2017)][Lindell2017ECDSA];
  journal version [*Journal of Cryptology* 34(4) (2021)][Lindell2021ECDSA].
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Chapter 15.
-/

public section

namespace Cslib.Crypto.Protocols.Threshold

open Cslib Cslib.Crypto Cslib.Crypto.Paillier Cslib.Probability Cslib.Probability.PMF
open Turing.MultiTapeTM BalancedModulus
open scoped Cslib.Probability.PMF ENNReal NNReal

/-! ### 1. Word-Level Lindell '17 Signing Primitives and Exact Correctness -/

section WordSigning

/-- Word-level lifted message term `m̃ = k₂⁻¹ * m' mod q`. -/
@[expose] def lindellWordMtilde (q k₂ m' : ℕ) : ℕ :=
  PrimeOrderGroupFamily.invModNat q k₂ * (m' % q) % q

/-- Word-level lifted key-share multiplier `ṽ = k₂⁻¹ * r * x₂ mod q`. -/
@[expose] def lindellWordVtilde (q k₂ x₂ r : ℕ) : ℕ :=
  PrimeOrderGroupFamily.invModNat q k₂ * (r % q) % q * (x₂ % q) % q

/-- Word-level homomorphic scaling and addition `ctShift * cKey ^ ṽ mod N ^ 2`. -/
@[expose] def lindellWordScaleAddC3 (pk cKey ctShift : List Bool) (vTilde : ℕ) : List Bool :=
  let N := ofBits pk
  Paillier.addCiphertexts pk ctShift (encNat (powMod (N ^ 2) (ofBits cKey) vTilde))

/-- Word-level computation of Party 2's Paillier-encrypted signing message `c₃`: samples blinding
`ρ ← sampleModNat (n + |B_ρ|) B_ρ`, encrypts `ρ * q + m̃` with `Paillier.encrypt`, and combines
homomorphically with `cKey ^ ṽ mod N ^ 2` via `Paillier.addCiphertexts`. -/
@[expose] noncomputable def lindellWordParty2Msg (n : ℕ) (pk : List Bool) (q B_ρ : ℕ)
    (cKey : List Bool) (x₂ k₂ r m' : ℕ) : ProbComp (List Bool) := do
  let ρ ← ProbComp.sampleModNat (n + (encNat B_ρ).length) B_ρ
  let ctShift ← Paillier.encrypt n pk (ρ * q + lindellWordMtilde q k₂ m')
  return lindellWordScaleAddC3 pk cKey ctShift (lindellWordVtilde q k₂ x₂ r)

/-- Word-level Party 1 signing finalization: decrypt `c₃` with `Paillier.decrypt`, reduce modulo
`q`, and multiply by `k₁⁻¹ mod q`. -/
@[expose] def lindellWordParty1Finish (sk : List Bool) (q k₁ : ℕ) (c₃ : List Bool) : ℕ :=
  PrimeOrderGroupFamily.invModNat q k₁ * (ofBits (Paillier.decrypt sk c₃) % q) % q

/-- Word-level ECDSA signature `(r mod q, k⁻¹ * (m' + r * x) mod q)`. -/
@[expose] def ecdsaWordSign (q x k r m' : ℕ) : ℕ × ℕ :=
  (r % q, PrimeOrderGroupFamily.invModNat q k * ((m' + r * x) % q) % q)

/-- `ecdsaWordSign` is computable in polynomial time over any `PrimeOrderGroupFamily`. -/
@[fun_prop]
theorem computableInPolyTime_ecdsaWordSign {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {x k r m' : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hx : ComputableInPolyTime x enc encNat)
    (hk : ComputableInPolyTime k enc encNat) (hr : ComputableInPolyTime r enc encNat)
    (hm : ComputableInPolyTime m' enc encNat) :
    ComputableInPolyTime (fun a => ecdsaWordSign (F.order (d a)) (x a) (k a) (r a) (m' a))
      enc (encProd encNat encNat) := by
  have _ := F.computableInPolyTime_order_comp hd
  have _ := PrimeOrderGroupFamily.computableInPolyTime_invModNat F hd hk
  realize_ppt [ecdsaWordSign]

/-- Casting `invModNat q u.val` into `ZMod q` equals `u⁻¹` for any unit `u : (ZMod q)ˣ`. -/
private theorem invModNat_unit_cast {q : ℕ} [Fact q.Prime] (u : (ZMod q)ˣ) :
    ((PrimeOrderGroupFamily.invModNat q (u : ZMod q).val : ℕ) : ZMod q) = (u : ZMod q)⁻¹ := by
  rw [PrimeOrderGroupFamily.invModNat_unit_val Fact.out, ZMod.natCast_zmod_val,
    Units.val_inv_eq_inv_val]

private theorem lindellWordMtilde_eq {q : ℕ} [Fact q.Prime] (k₂ : (ZMod q)ˣ) (m' : ZMod q) :
    lindellWordMtilde q (k₂ : ZMod q).val m'.val = lindellMtilde k₂ m' := by
  have hlt : lindellWordMtilde q (k₂ : ZMod q).val m'.val < q :=
    Nat.mod_lt _ (Fact.out : q.Prime).pos
  have hcast : (lindellWordMtilde q (k₂ : ZMod q).val m'.val : ZMod q) =
      (k₂ : ZMod q)⁻¹ * m' := by
    simp only [lindellWordMtilde, ZMod.natCast_mod, Nat.cast_mul,
      invModNat_unit_cast, ZMod.natCast_zmod_val]
  have hv := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt hlt] at hv

private theorem lindellWordVtilde_eq {q : ℕ} [Fact q.Prime] (k₂ x₂ : (ZMod q)ˣ) (r : ZMod q) :
    lindellWordVtilde q (k₂ : ZMod q).val (x₂ : ZMod q).val r.val = lindellVtilde k₂ x₂ r := by
  have hlt : lindellWordVtilde q (k₂ : ZMod q).val (x₂ : ZMod q).val r.val < q :=
    Nat.mod_lt _ (Fact.out : q.Prime).pos
  have hcast : (lindellWordVtilde q (k₂ : ZMod q).val (x₂ : ZMod q).val r.val : ZMod q) =
      (k₂ : ZMod q)⁻¹ * r * (x₂ : ZMod q) := by
    simp only [lindellWordVtilde, ZMod.natCast_mod, Nat.cast_mul,
      invModNat_unit_cast, ZMod.natCast_zmod_val]
  have hv := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt hlt] at hv

/-- `ecdsaWordSign` on canonical `ZMod q` representatives matches field-level ECDSA signing. -/
theorem ecdsaWordSign_eq {q : ℕ} [Fact q.Prime] (x k : (ZMod q)ˣ) (r m' : ZMod q) :
    ecdsaWordSign q (x : ZMod q).val (k : ZMod q).val r.val m'.val =
      (r.val, ((k : ZMod q)⁻¹ * (m' + r * (x : ZMod q))).val) := by
  refine Prod.ext (Nat.mod_eq_of_lt r.val_lt) ?_
  have hlt : PrimeOrderGroupFamily.invModNat q (k : ZMod q).val *
      ((m'.val + r.val * (x : ZMod q).val) % q) % q < q :=
    Nat.mod_lt _ (Fact.out : q.Prime).pos
  have hcast : ((PrimeOrderGroupFamily.invModNat q (k : ZMod q).val *
      ((m'.val + r.val * (x : ZMod q).val) % q) % q : ℕ) : ZMod q) =
      (k : ZMod q)⁻¹ * (m' + r * (x : ZMod q)) := by
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add,
      invModNat_unit_cast, ZMod.natCast_zmod_val]
  have hv := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt hlt] at hv

/-- Pointwise decryption of `lindellWordScaleAddC3` on supported `Paillier.encrypt` ciphertexts. -/
private theorem ofBits_decrypt_lindellWordScaleAddC3 (d_p : Desc) (x₁ mTilde vTilde ρ q : ℕ)
    {r_key r₃ : ℕ} (hr_key : r_key.Coprime d_p.modulus) (hr₃ : r₃.Coprime d_p.modulus) :
    ofBits (Paillier.decrypt (encProd encNat encNat (d_p.modulus, d_p.totient))
        (lindellWordScaleAddC3 (encNat d_p.modulus)
          (encNat (Paillier.ciphertext d_p.modulus x₁ r_key))
          (encNat (Paillier.ciphertext d_p.modulus (ρ * q + mTilde) r₃)) vTilde)) =
      (ρ * q + mTilde + vTilde * x₁) % d_p.modulus := by
  have hN : d_p.modulus ≠ 0 := NeZero.ne _
  have hN2 : d_p.modulus ^ 2 ≠ 0 := pow_ne_zero 2 hN
  have hcop_r : (r₃ * r_key ^ vTilde).Coprime d_p.modulus :=
    Nat.Coprime.mul_left hr₃ (hr_key.pow_left vTilde)
  have halg {R : Type} [CommRing R] (B a b : R) (N : ℕ) :
      B ^ (ρ * q + mTilde) * a ^ N * (B ^ x₁ * b ^ N) ^ vTilde =
        B ^ (ρ * q + mTilde + vTilde * x₁) * (a * b ^ vTilde) ^ N := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm x₁ vTilde, mul_comm N vTilde,
      pow_add, mul_pow, ← pow_mul]
    ring
  have hcast : ((ofBits (lindellWordScaleAddC3 (encNat d_p.modulus)
        (encNat (Paillier.ciphertext d_p.modulus x₁ r_key))
        (encNat (Paillier.ciphertext d_p.modulus (ρ * q + mTilde) r₃)) vTilde) : ℕ) :
      ZMod (d_p.modulus ^ 2)) =
      (1 + d_p.modulus) ^ (ρ * q + mTilde + vTilde * x₁) *
        ((r₃ * r_key ^ vTilde : ℕ) : ZMod (d_p.modulus ^ 2)) ^ d_p.modulus := by
    simp only [lindellWordScaleAddC3, Paillier.addCiphertexts, ofBits_encNat,
      ZMod.natCast_mod, Nat.cast_mul, powMod_of_ne_zero hN2, Nat.cast_pow,
      Paillier.natCast_ciphertext hN]
    exact halg _ _ _ d_p.modulus
  have hdec := Paillier.decryptNat_eq d_p.one_lt_modulus d_p.coprime_totient hcop_r hcast
  simp only [Paillier.decrypt, undelimit_encProd, dropDelimited_encProd, ofBits_encNat,
    d_p.totient_eq, hdec]

/-- Exact word-level signing correctness: under `B_ρ * q + q ^ 2 ≤ d_p.modulus`, for every
`cKey` in the support of `Paillier.encrypt` of `x₁` and every `c₃` in the support of
`lindellWordParty2Msg`, `lindellWordParty1Finish` recovers the exact ECDSA `s`-coordinate
`((k₁ * k₂)⁻¹ * (m' + r * (x₁ * x₂))).val`. -/
theorem lindellWordParty1Finish_mem_support_lindellWordParty2Msg {q : ℕ} [Fact q.Prime]
    (d_p : Desc) (n B_ρ : ℕ) [NeZero B_ρ] (hguard : B_ρ * q + q ^ 2 ≤ d_p.modulus)
    (x₁ k₁ x₂ k₂ : (ZMod q)ˣ) (r m' : ZMod q) {cKey c₃ : List Bool}
    (hcKey : cKey ∈ (ProbComp.eval (Paillier.encrypt n (encNat d_p.modulus)
      (x₁ : ZMod q).val)).support)
    (hc₃ : c₃ ∈ (ProbComp.eval (lindellWordParty2Msg n (encNat d_p.modulus) q B_ρ cKey
      (x₂ : ZMod q).val (k₂ : ZMod q).val r.val m'.val)).support) :
    lindellWordParty1Finish (encProd encNat encNat (d_p.modulus, d_p.totient)) q
        (k₁ : ZMod q).val c₃ =
      (((k₁ * k₂ : (ZMod q)ˣ) : ZMod q)⁻¹ *
        (m' + r * ((x₁ * x₂ : (ZMod q)ˣ) : ZMod q))).val := by
  obtain ⟨r_key, hr_key, rfl⟩ := Paillier.exists_of_mem_support_encrypt hcKey
  unfold lindellWordParty2Msg at hc₃
  rw [ProbComp.eval_bind, ProbComp.eval_sampleModNat] at hc₃
  supp_cases hc₃ with ⟨_, ⟨xρ, rfl⟩, ctShift, hctShift, rfl⟩
  obtain ⟨r₃, hr₃, rfl⟩ := Paillier.exists_of_mem_support_encrypt hctShift
  have hdec := ofBits_decrypt_lindellWordScaleAddC3 d_p (x₁ : ZMod q).val
    (lindellWordMtilde q (k₂ : ZMod q).val m'.val)
    (lindellWordVtilde q (k₂ : ZMod q).val (x₂ : ZMod q).val r.val)
    (xρ.val % B_ρ) q hr_key hr₃
  rw [lindellWordMtilde_eq, lindellWordVtilde_eq] at hdec ⊢
  have hno_wrap : xρ.val % B_ρ * q + lindellMtilde k₂ m' +
      lindellVtilde k₂ x₂ r * (x₁ : ZMod q).val < d_p.modulus :=
    lindell_mta_no_wraparound ⟨xρ.val % B_ρ, Nat.mod_lt _ (NeZero.pos B_ρ)⟩
      (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _) hguard
  rw [Nat.mod_eq_of_lt hno_wrap] at hdec
  set c₃' := lindellWordScaleAddC3 (encNat d_p.modulus)
    (encNat (Paillier.ciphertext d_p.modulus (x₁ : ZMod q).val r_key))
    (encNat (Paillier.ciphertext d_p.modulus (xρ.val % B_ρ * q + lindellMtilde k₂ m') r₃))
    (lindellVtilde k₂ x₂ r)
  have hlt_q : lindellWordParty1Finish (encProd encNat encNat (d_p.modulus, d_p.totient)) q
      (k₁ : ZMod q).val c₃' < q := Nat.mod_lt _ (Fact.out : q.Prime).pos
  have hcast : ((lindellWordParty1Finish (encProd encNat encNat (d_p.modulus, d_p.totient)) q
      (k₁ : ZMod q).val c₃' : ℕ) : ZMod q) =
      ((k₁ * k₂ : (ZMod q)ˣ) : ZMod q)⁻¹ * (m' + r * ((x₁ * x₂ : (ZMod q)ˣ) : ZMod q)) := by
    rw [lindellWordParty1Finish, hdec]
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, invModNat_unit_cast,
      ZMod.natCast_self, mul_zero, zero_add, lindellMtilde, lindellVtilde,
      ZMod.natCast_zmod_val, Units.val_mul, mul_inv]
    ring
  have hv := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt hlt_q] at hv

end WordSigning

/-! ### 2. Parameter Schedule and Word-Level Corrupt-Party-1 Statistical Simulation -/

section WordScheduleAndParty1

/-- Deterministic polynomial-time parameter schedule for word-level Lindell '17 sessions over a
`PrimeOrderGroupFamily`. The blinding bound `blindingBound n` is encoded in binary (`encNat`) so
exponentially large blinding ranges (such as `q * 2 ^ n`) remain polynomial-time computable. -/
structure LindellWordSchedule (F : PrimeOrderGroupFamily) where
  /-- Prime-order group description at security parameter `n`. -/
  groupDesc : ℕ → F.Desc
  /-- Polynomial-time word projection representing the ECDSA `x`-coordinate map `rx` on encoded
  group elements (read modulo `F.order d`). -/
  rxWord : F.Desc → List Bool → ℕ
  /-- Blinding bound `B_ρ` at security parameter `n` (positive, binary-encoded). -/
  blindingBound : ℕ → ℕ
  /-- Hashed message scalar `m'` at security parameter `n`. -/
  msg : ℕ → ℕ
  /-- Corrupt party's fixed secret key share (nonzero modulo `F.order (groupDesc n)`). -/
  corruptKeyShare : ℕ → ℕ
  /-- Corrupt party's fixed ephemeral nonce share (nonzero modulo `F.order (groupDesc n)`). -/
  corruptNonceShare : ℕ → ℕ
  /-- Blinding bound is positive at every security parameter. -/
  blindingBound_pos : ∀ n, 0 < blindingBound n
  /-- Corrupt key share is nonzero modulo the prime group order. -/
  corruptKeyShare_ne_zero : ∀ n, ((corruptKeyShare n : ℕ) : ZMod (F.order (groupDesc n))) ≠ 0
  /-- Corrupt nonce share is nonzero modulo the prime group order. -/
  corruptNonceShare_ne_zero : ∀ n, ((corruptNonceShare n : ℕ) : ZMod (F.order (groupDesc n))) ≠ 0
  /-- Group description schedule is computable in polynomial time from unary `n`. -/
  computableInPolyTime_groupDesc : ComputableInPolyTime groupDesc encUnary F.encDesc
  /-- `rxWord` is computable in polynomial time. -/
  computableInPolyTime_rxWord :
    ComputableInPolyTime (fun p : F.Desc × List Bool => rxWord p.1 p.2)
      (encProd F.encDesc encBits) encNat
  /-- Blinding bound is computable in polynomial time from unary `n` (binary output). -/
  computableInPolyTime_blindingBound : ComputableInPolyTime blindingBound encUnary encNat
  /-- Message hash is computable in polynomial time from unary `n`. -/
  computableInPolyTime_msg : ComputableInPolyTime msg encUnary encNat
  /-- Corrupt key share is computable in polynomial time from unary `n`. -/
  computableInPolyTime_corruptKeyShare : ComputableInPolyTime corruptKeyShare encUnary encNat
  /-- Corrupt nonce share is computable in polynomial time from unary `n`. -/
  computableInPolyTime_corruptNonceShare : ComputableInPolyTime corruptNonceShare encUnary encNat

instance {F : PrimeOrderGroupFamily} (cfg : LindellWordSchedule F) (n : ℕ) :
    NeZero (cfg.blindingBound n) := ⟨(cfg.blindingBound_pos n).ne'⟩

/-- The `rx` projection induced by `cfg.rxWord` on group elements of `F.Carrier d`. -/
@[expose] def LindellWordSchedule.rx {F : PrimeOrderGroupFamily} (cfg : LindellWordSchedule F)
    (d : F.Desc) (P : F.Carrier d) : ZMod (F.order d) :=
  (cfg.rxWord d (F.encode d P) : ZMod (F.order d))

/-- Corrupt key share of `cfg` at parameter `n` as a unit in `(ZMod (F.order (cfg.groupDesc n)))ˣ`.
-/
@[expose] def LindellWordSchedule.corruptKeyUnit {F : PrimeOrderGroupFamily}
    (cfg : LindellWordSchedule F) (n : ℕ) : (ZMod (F.order (cfg.groupDesc n)))ˣ :=
  Units.mk0 (cfg.corruptKeyShare n : ZMod (F.order (cfg.groupDesc n)))
    (cfg.corruptKeyShare_ne_zero n)

/-- Corrupt nonce share of `cfg` at parameter `n` as a unit in
`(ZMod (F.order (cfg.groupDesc n)))ˣ`. -/
@[expose] def LindellWordSchedule.corruptNonceUnit {F : PrimeOrderGroupFamily}
    (cfg : LindellWordSchedule F) (n : ℕ) : (ZMod (F.order (cfg.groupDesc n)))ˣ :=
  Units.mk0 (cfg.corruptNonceShare n : ZMod (F.order (cfg.groupDesc n)))
    (cfg.corruptNonceShare_ne_zero n)

/-- Canonical `ZMod q` representative of `cfg.corruptKeyShare n % q`. -/
private theorem LindellWordSchedule.corruptKeyShare_mod_eq {F : PrimeOrderGroupFamily}
    (cfg : LindellWordSchedule F) (n : ℕ) :
    cfg.corruptKeyShare n % F.order (cfg.groupDesc n) =
      (cfg.corruptKeyUnit n : ZMod (F.order (cfg.groupDesc n))).val := by
  simp only [LindellWordSchedule.corruptKeyUnit, Units.val_mk0, ZMod.val_natCast]

/-- Canonical `ZMod q` representative of `cfg.corruptNonceShare n % q`. -/
private theorem LindellWordSchedule.corruptNonceShare_mod_eq {F : PrimeOrderGroupFamily}
    (cfg : LindellWordSchedule F) (n : ℕ) :
    cfg.corruptNonceShare n % F.order (cfg.groupDesc n) =
      (cfg.corruptNonceUnit n : ZMod (F.order (cfg.groupDesc n))).val := by
  simp only [LindellWordSchedule.corruptNonceUnit, Units.val_mk0, ZMod.val_natCast]

/-- Canonical `ZMod q` representative of `cfg.rxWord d (F.encode d P) % F.order d`. -/
private theorem LindellWordSchedule.rxWord_mod_eq {F : PrimeOrderGroupFamily}
    (cfg : LindellWordSchedule F) (d : F.Desc) (P : F.Carrier d) :
    cfg.rxWord d (F.encode d P) % F.order d = (cfg.rx d P).val := by
  simp only [LindellWordSchedule.rx, ZMod.val_natCast]

/-- Word-level Corrupt-Party-1 view including Party 1's Paillier key pair `(paillierPk, paillierSk)`
and `cKey`, public ECDSA points, resulting signature `(sigR, sigS)`, and Party 2's ciphertext `c3`.
-/
@[ext] structure LindellParty1WordView where
  /-- Encoded Paillier public key `encNat N`. -/
  paillierPk : List Bool
  /-- Encoded Paillier secret key `encProd encNat encNat (N, φ(N))`. -/
  paillierSk : List Bool
  /-- Party 1's key ciphertext `c_key`. -/
  cKey : List Bool
  /-- Encoded joint public key `Q`. -/
  pk : List Bool
  /-- Encoded Party 2 key share `Q₂`. -/
  pk2 : List Bool
  /-- Encoded joint nonce point `R`. -/
  noncePoint : List Bool
  /-- Encoded Party 2 nonce share `R₂`. -/
  noncePoint2 : List Bool
  /-- Signature `r`-coordinate modulo `q`. -/
  sigR : ℕ
  /-- Signature `s`-coordinate modulo `q`. -/
  sigS : ℕ
  /-- Party 2's Paillier ciphertext `c₃`. -/
  c3 : List Bool

/-- Canonical framed bit-string encoding of `LindellParty1WordView`. -/
enc_structure encLindellParty1WordView : LindellParty1WordView where
  paillierPk : encBits,
  paillierSk : encBits,
  cKey : encBits,
  pk : encBits,
  pk2 : encBits,
  noncePoint : encBits,
  noncePoint2 : encBits,
  sigR : encNat,
  sigS : encNat,
  c3 : encBits

/-- Word-level PPT simulated ciphertext `c₃` for Corrupt Party 1: draws `ρ` via `sampleModNat` and
encrypts `ρ * q + (k₁ * s) mod q` with `Paillier.encrypt`, requiring no knowledge of `(x₂, k₂)`. -/
@[expose] noncomputable def lindellWordParty1SimC3 (n : ℕ) (pk : List Bool) (q B_ρ k₁ s : ℕ) :
    ProbComp (List Bool) := do
  let ρ ← ProbComp.sampleModNat (n + (encNat B_ρ).length) B_ρ
  Paillier.encrypt n pk (ρ * q + k₁ * s % q)

@[local fun_prop]
private theorem isPPTOn_lindellWordParty1SimC3 {α : Type} {enc : α ↪ List Bool}
    {n q B_ρ k₁ s : α → ℕ} {pk : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hpk : ComputableInPolyTime pk enc encBits)
    (hq : ComputableInPolyTime q enc encNat) (hB : ComputableInPolyTime B_ρ enc encNat)
    (hk₁ : ComputableInPolyTime k₁ enc encNat) (hs : ComputableInPolyTime s enc encNat) :
    IsPPTOn enc encBits (fun a => lindellWordParty1SimC3 (n a) (pk a) (q a) (B_ρ a) (k₁ a) (s a)) :=
  by
  have _ := @isPPTOn_sampleModNat
  have _ := Paillier.isPPTOn_encrypt
  realize_ppt [lindellWordParty1SimC3]

/-- Word-level Corrupt-Party-1 real session view given Party 1's key pair `(pk, sk)` and `cKey`:
honest Party 2 samples `(x₂, k₂)` via `F.sampleNonzeroExp`, computes `c₃` via
`lindellWordParty2Msg`, and Party 1 decrypts and finishes `s` via `lindellWordParty1Finish`. -/
@[expose] noncomputable def lindellWordParty1RealView (F : PrimeOrderGroupFamily)
    (cfg : LindellWordSchedule F) (n : ℕ) (pk sk cKey : List Bool) :
    ProbComp LindellParty1WordView := do
  let d := cfg.groupDesc n
  let q := F.order d
  let gWord := F.encode d (F.generator d)
  let x₁ := cfg.corruptKeyShare n % q
  let k₁ := cfg.corruptNonceShare n % q
  let m' := cfg.msg n % q
  let x₂ ← F.sampleNonzeroExp n d
  let k₂ ← F.sampleNonzeroExp n d
  let pkWord := F.smul (d, x₁ * x₂ % q, gWord)
  let pk2Word := F.smul (d, x₂, gWord)
  let nonceWord := F.smul (d, k₁ * k₂ % q, gWord)
  let nonce2Word := F.smul (d, k₂, gWord)
  let r := cfg.rxWord d nonceWord % q
  let c₃ ← lindellWordParty2Msg n pk q (cfg.blindingBound n) cKey x₂ k₂ r m'
  let s := lindellWordParty1Finish sk q k₁ c₃
  return ⟨pk, sk, cKey, pkWord, pk2Word, nonceWord, nonce2Word, r, s, c₃⟩

/-- Word-level PPT semi-honest Corrupt-Party-1 simulator view given Party 1's `(pk, sk, cKey)`:
samples an ECDSA signing session `(x, k)` via `F.sampleNonzeroExp`, sets `Q₂ = x₁⁻¹ • Q` and
`R₂ = k₁⁻¹ • R`, and samples `c₃` via `lindellWordParty1SimC3` without using `(x₂, k₂)` or
decrypting. Emits `nonceWord = F.smul (d, k, gWord)` directly from `k` (no `s ≠ 0` ECDSA nonce
recovery, mirroring `LindellECDSA.lean`). -/
@[expose] noncomputable def lindellWordParty1SimView (F : PrimeOrderGroupFamily)
    (cfg : LindellWordSchedule F) (n : ℕ) (pk sk cKey : List Bool) :
    ProbComp LindellParty1WordView := do
  let d := cfg.groupDesc n
  let q := F.order d
  let gWord := F.encode d (F.generator d)
  let x₁ := cfg.corruptKeyShare n % q
  let k₁ := cfg.corruptNonceShare n % q
  let m' := cfg.msg n % q
  let x ← F.sampleNonzeroExp n d
  let k ← F.sampleNonzeroExp n d
  let pkWord := F.smul (d, x, gWord)
  let pk2Word := F.smul (d, PrimeOrderGroupFamily.invModNat q x₁, pkWord)
  let nonceWord := F.smul (d, k, gWord)
  let nonce2Word := F.smul (d, PrimeOrderGroupFamily.invModNat q k₁, nonceWord)
  let r := cfg.rxWord d nonceWord % q
  let sig := ecdsaWordSign q x k r m'
  let c₃ ← lindellWordParty1SimC3 n pk q (cfg.blindingBound n) k₁ sig.2
  return ⟨pk, sk, cKey, pkWord, pk2Word, nonceWord, nonce2Word, sig.1, sig.2, c₃⟩

/-- Word-level semi-honest Corrupt-Party-1 real view ensemble encoded as bit words, drawing an
honest Paillier key pair `(pk, sk) ← Paillier.keyGen gen n` and honest ciphertext
`cKey ← Paillier.encrypt n pk (x₁ % q)`. -/
@[expose] noncomputable def lindellWordParty1RealEnsemble (F : PrimeOrderGroupFamily)
    (gen : ℕ → ProbComp Desc) (cfg : LindellWordSchedule F) (n : ℕ) : PMF (List Bool) :=
  ProbComp.eval do
    let (pk, sk) ← Paillier.keyGen gen n
    let cKey ← Paillier.encrypt n pk (cfg.corruptKeyShare n % F.order (cfg.groupDesc n))
    let v ← lindellWordParty1RealView F cfg n pk sk cKey
    return encLindellParty1WordView v

/-- Word-level semi-honest Corrupt-Party-1 simulated view ensemble encoded as bit words, drawing an
honest Paillier key pair `(pk, sk) ← Paillier.keyGen gen n` and honest ciphertext
`cKey ← Paillier.encrypt n pk (x₁ % q)` and running `lindellWordParty1SimView` (direct `nonceWord`,
no `s ≠ 0` recovery). -/
@[expose] noncomputable def lindellWordParty1SimEnsemble (F : PrimeOrderGroupFamily)
    (gen : ℕ → ProbComp Desc) (cfg : LindellWordSchedule F) (n : ℕ) : PMF (List Bool) :=
  ProbComp.eval do
    let (pk, sk) ← Paillier.keyGen gen n
    let cKey ← Paillier.encrypt n pk (cfg.corruptKeyShare n % F.order (cfg.groupDesc n))
    let v ← lindellWordParty1SimView F cfg n pk sk cKey
    return encLindellParty1WordView v

/-- Pure polynomial-time assembly of a simulated Corrupt-Party-1 word view. -/
private def assembleParty1SimView (F : PrimeOrderGroupFamily) (cfg : LindellWordSchedule F)
    (n : ℕ) (pk sk cKey : List Bool) (x k : ℕ) (c₃ : List Bool) : LindellParty1WordView :=
  let d := cfg.groupDesc n
  let q := F.order d
  let gWord := F.encode d (F.generator d)
  let pkWord := F.smul (d, x, gWord)
  let nonceWord := F.smul (d, k, gWord)
  let sig := ecdsaWordSign q x k (cfg.rxWord d nonceWord % q) (cfg.msg n % q)
  ⟨pk, sk, cKey, pkWord,
    F.smul (d, PrimeOrderGroupFamily.invModNat q (cfg.corruptKeyShare n % q), pkWord),
    nonceWord,
    F.smul (d, PrimeOrderGroupFamily.invModNat q (cfg.corruptNonceShare n % q), nonceWord),
    sig.1, sig.2, c₃⟩

attribute [local fun_prop] PrimeOrderGroupFamily.isPPTOn_sampleNonzeroExp

/-- `lindellWordParty1SimView` is uniform strict PPT in `(n, pk, sk, cKey)`. -/
theorem isPPTOn_lindellWordParty1SimView (F : PrimeOrderGroupFamily) (cfg : LindellWordSchedule F) :
    IsPPTOn (encProd encUnary (encProd encBits (encProd encBits encBits)))
      encLindellParty1WordView
      (fun ⟨n, pk, sk, cKey⟩ => lindellWordParty1SimView F cfg n pk sk cKey) := by
  have _ := cfg.computableInPolyTime_groupDesc
  have _ := cfg.computableInPolyTime_rxWord
  have _ := cfg.computableInPolyTime_blindingBound
  have _ := cfg.computableInPolyTime_msg
  have _ := cfg.computableInPolyTime_corruptKeyShare
  have _ := cfg.computableInPolyTime_corruptNonceShare
  let encIn := encProd encUnary (encProd encBits (encProd encBits encBits))
  let encStep1 := encProd encIn encNat
  let encStep2 := encProd encStep1 encNat
  let encStep3 := encProd encStep2 encBits
  have h1 : IsPPTOn encIn encStep1
      (fun | (n, pk, sk, cKey) => do
        let x ← F.sampleNonzeroExp n (cfg.groupDesc n)
        return ((n, pk, sk, cKey), x)) := by realize_ppt
  have h2 : IsPPTOn encStep1 encStep2
      (fun | ((n, pk, sk, cKey), x) => do
        let k ← F.sampleNonzeroExp n (cfg.groupDesc n)
        return (((n, pk, sk, cKey), x), k)) := by realize_ppt
  have h3 : IsPPTOn encStep2 encStep3
      (fun | (((n, pk, sk, cKey), x), k) => do
        let sig := ecdsaWordSign (F.order (cfg.groupDesc n)) x k
          (cfg.rxWord (cfg.groupDesc n)
            (F.smul (cfg.groupDesc n, k,
              F.encode (cfg.groupDesc n) (F.generator (cfg.groupDesc n)))) %
            F.order (cfg.groupDesc n))
          (cfg.msg n % F.order (cfg.groupDesc n))
        let c₃ ← lindellWordParty1SimC3 n pk (F.order (cfg.groupDesc n)) (cfg.blindingBound n)
          (cfg.corruptNonceShare n % F.order (cfg.groupDesc n)) sig.2
        return ((((n, pk, sk, cKey), x), k), c₃)) := by
    realize_ppt [ecdsaWordSign]
  have h4 : ComputableInPolyTime
      (fun
        | ((((n, pk, sk, cKey), x), k), c₃) =>
          assembleParty1SimView F cfg n pk sk cKey x k c₃)
      encStep3 encLindellParty1WordView := by
    refine encLindellParty1WordView_mk_polyTime
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt [ecdsaWordSign])
      (by realize_ppt [ecdsaWordSign]) (by realize_ppt)
  exact ((h1.bind h2).bind h3 |>.map h4).congr fun ⟨n, pk, sk, cKey⟩ => by
    simp only [lindellWordParty1SimView, assembleParty1SimView, pmf_norm]

/-- Word-level homomorphic scaling/addition matches `lindellEvalC3` on encoded ciphertexts. -/
private theorem lindellWordScaleAddC3_eq_encNat (N q : ℕ) [NeZero N] {x₁ mTilde vTilde ρ : ℕ}
    {r_key : ℕ} (hr_key : r_key.Coprime N) (r₃ : (ZMod N)ˣ) :
    let cKey_unit : (ZMod (N ^ 2))ˣ :=
      oneAddPowHom N (.ofAdd (x₁ : ZMod N)) * powSelfHom N (ZMod.unitOfCoprime r_key hr_key)
    let cShift : (ZMod (N ^ 2))ˣ :=
      oneAddPowHom N (.ofAdd ((ρ * q + mTilde : ℕ) : ZMod N)) * powSelfHom N r₃
    lindellWordScaleAddC3 (encNat N) (encNat (Paillier.ciphertext N x₁ r_key))
        (encNat (cShift : ZMod (N ^ 2)).val) vTilde =
      encNat ((lindellEvalC3 N q cKey_unit mTilde vTilde ρ r₃ : (ZMod (N ^ 2))ˣ) :
        ZMod (N ^ 2)).val := by
  intro cKey_unit cShift
  have hct_key : (Paillier.ciphertext N x₁ r_key : ZMod (N ^ 2)) = (cKey_unit : ZMod (N ^ 2)) := by
    rw [Paillier.natCast_ciphertext (NeZero.ne N)]
    simp only [cKey_unit, oneAddPowHom_apply, toAdd_ofAdd, ZMod.val_natCast, ← oneAddUnit_pow_mod,
      powSelfHom_apply, Units.val_mul, Units.val_pow_eq_pow_val, coe_oneAddUnit, coe_liftUnit,
      ZMod.coe_unitOfCoprime, ← ZMod.natCast_pow_self_mod]
  simp only [lindellWordScaleAddC3, Paillier.addCiphertexts, ofBits_encNat]
  congr 1
  rw [← ZMod.val_natCast]
  congr 1
  simp only [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val,
    powMod_of_ne_zero (pow_ne_zero 2 (NeZero.ne N)), Nat.cast_pow, hct_key, lindellEvalC3, cShift,
    Units.val_mul, Units.val_pow_eq_pow_val]
  ring

/-- Blinding with `sampleModNat (n + |B_ρ|) B_ρ` followed by `Paillier.encrypt` is within
`6 / 2 ^ n` (`1 / 2 ^ n` from `sampleModNat` plus `5 / 2 ^ n` from `Paillier.encrypt`) of
uniform `Fin B_ρ` blinding followed by encoded `paillierEncrypt`. -/
private theorem closeTo_sampleModNat_paillierEncrypt (d_p : Desc) (n q B_ρ m : ℕ) [NeZero B_ρ]
    (hsize : n ≤ d_p.p.size ∧ n ≤ d_p.q.size) :
    CloseTo
      ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat B_ρ).length) B_ρ)).bind fun ρ =>
        ProbComp.eval (Paillier.encrypt n (encNat d_p.modulus) (ρ * q + m)))
      (((PMF.uniformOfFintype (Fin B_ρ)).map Fin.val).bind fun ρ =>
        (ProbComp.eval (paillierEncrypt d_p.modulus ((ρ * q + m : ℕ) : ZMod d_p.modulus))).map
          fun c : (ZMod (d_p.modulus ^ 2))ˣ => encNat (c : ZMod (d_p.modulus ^ 2)).val)
      (6 / 2 ^ n) := by
  have hρ : CloseTo (ProbComp.eval (ProbComp.sampleModNat (n + (encNat B_ρ).length) B_ρ))
      ((PMF.uniformOfFintype (Fin B_ρ)).map Fin.val) (1 / 2 ^ n) := by
    suffices h : CloseTo (ProbComp.eval (ProbComp.sampleModNat (n + (encNat B_ρ).length) B_ρ))
        ((PMF.uniformOfFintype (Fin B_ρ)).map Fin.val) (↑((1 : ℝ≥0) / 2 ^ n)) by
      simpa only [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
        ENNReal.coe_ofNat] using h
    refine Game.closeTo_iff_forall_advantage_bind_le.2 fun test => ?_
    simp only [PMF.bind_map, Function.comp_def, PMF.uniformOfFintype_fin_bind]
    exact Game.advantage_sampleModNat_zmod_le B_ρ n test
  have h := hρ.bind fun ρ _ => Paillier.closeTo_encrypt_paillierEncrypt d_p n (ρ * q + m) hsize
  refine h.mono (le_of_eq ?_)
  rw [← ENNReal.add_div]
  norm_num

/-- Statistical closeness bridge for Party 2's word-level ciphertext `lindellWordParty2Msg` vs
`lindellWordParty1SimC3` (tracked in #13744): bridging both sides to the algebraic Paillier
ciphertext laws via `Paillier.closeTo_encrypt_paillierEncrypt` and applying
`lindell_party1_c3_stat_sim_le` yields error at most `q / B_ρ + 12 / 2 ^ n`. -/
theorem closeTo_lindellWordParty2Msg_simC3 {q : ℕ} [Fact q.Prime] (d_p : Desc) (n B_ρ : ℕ)
    [NeZero B_ρ] (hsize : n ≤ d_p.p.size ∧ n ≤ d_p.q.size)
    (x₁ k₁ x₂ k₂ : (ZMod q)ˣ) (r m' : ZMod q) {cKey : List Bool}
    (hcKey : cKey ∈ (ProbComp.eval (Paillier.encrypt n (encNat d_p.modulus)
      (x₁ : ZMod q).val)).support) :
    let s : ZMod q :=
      ((k₁ * k₂ : (ZMod q)ˣ) : ZMod q)⁻¹ * (m' + r * ((x₁ * x₂ : (ZMod q)ˣ) : ZMod q))
    CloseTo
      (ProbComp.eval (lindellWordParty2Msg n (encNat d_p.modulus) q B_ρ cKey
        (x₂ : ZMod q).val (k₂ : ZMod q).val r.val m'.val))
      (ProbComp.eval (lindellWordParty1SimC3 n (encNat d_p.modulus) q B_ρ
        (k₁ : ZMod q).val s.val))
      ((q : ℝ≥0∞) / B_ρ + 12 / 2 ^ n) := by
  intro s
  obtain ⟨r_key, hr_key, rfl⟩ := Paillier.exists_of_mem_support_encrypt hcKey
  let encUnit : (ZMod (d_p.modulus ^ 2))ˣ → List Bool :=
    fun c => encNat (c : ZMod (d_p.modulus ^ 2)).val
  let cKey_unit : (ZMod (d_p.modulus ^ 2))ˣ :=
    oneAddPowHom d_p.modulus (.ofAdd ((x₁ : ZMod q).val : ZMod d_p.modulus)) *
      powSelfHom d_p.modulus (ZMod.unitOfCoprime r_key hr_key)
  let scaleMap : List Bool → List Bool := fun ctShift =>
    lindellWordScaleAddC3 (encNat d_p.modulus)
      (encNat (Paillier.ciphertext d_p.modulus (x₁ : ZMod q).val r_key))
      ctShift (lindellVtilde k₂ x₂ r)
  have hreal : CloseTo
      (ProbComp.eval (lindellWordParty2Msg n (encNat d_p.modulus) q B_ρ
        (encNat (Paillier.ciphertext d_p.modulus (x₁ : ZMod q).val r_key))
        (x₂ : ZMod q).val (k₂ : ZMod q).val r.val m'.val))
      ((lindellParty1RealC3 d_p.modulus q B_ρ cKey_unit x₂ k₂ r m').map encUnit) (6 / 2 ^ n) := by
    have h := (closeTo_sampleModNat_paillierEncrypt d_p n q B_ρ (lindellMtilde k₂ m') hsize).map
      scaleMap
    have hrhs : (((PMF.uniformOfFintype (Fin B_ρ)).map Fin.val).bind fun ρ =>
        (ProbComp.eval (paillierEncrypt d_p.modulus
          ((ρ * q + lindellMtilde k₂ m' : ℕ) : ZMod d_p.modulus))).map encUnit).map scaleMap =
        (lindellParty1RealC3 d_p.modulus q B_ρ cKey_unit x₂ k₂ r m').map encUnit := by
      simp only [lindellParty1RealC3, paillierEncrypt, ProbComp.eval_uniform, lindellParty2Msg,
        scaleMap, pmf_norm]
      refine congrArg _ (funext fun ρ => congrArg _ (funext fun r₃ => congrArg PMF.pure ?_))
      exact lindellWordScaleAddC3_eq_encNat d_p.modulus q hr_key r₃
    rw [hrhs] at h
    simpa only [lindellWordParty2Msg, lindellWordMtilde_eq, lindellWordVtilde_eq,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, ← PMF.bind_pure_comp,
      Function.comp_def, PMF.bind_bind, scaleMap] using h
  have hmid : CloseTo ((lindellParty1RealC3 d_p.modulus q B_ρ cKey_unit x₂ k₂ r m').map encUnit)
      ((lindellParty1SimC3 d_p.modulus q B_ρ k₁ s).map encUnit) ((q : ℝ≥0∞) / B_ρ) := by
    have hcKey_u : cKey_unit ∈
        (ProbComp.eval (paillierEncrypt d_p.modulus
          ((x₁ : ZMod q).val : ZMod d_p.modulus))).support :=
      mem_support_paillierEncrypt.2 ⟨ZMod.unitOfCoprime r_key hr_key, rfl⟩
    have hnn : dist (lindellParty1RealC3 d_p.modulus q B_ρ cKey_unit x₂ k₂ r m')
        (lindellParty1SimC3 d_p.modulus q B_ρ k₁ s) ≤ (((q : ℝ≥0) / B_ρ : ℝ≥0) : ℝ) := by
      simpa only [NNReal.coe_div, NNReal.coe_natCast] using
        lindell_party1_c3_stat_sim_le d_p.modulus B_ρ hcKey_u x₂ k₁ k₂ r m'
    simpa only [ENNReal.coe_div (Nat.cast_ne_zero.mpr (NeZero.ne B_ρ)), ENNReal.coe_natCast]
      using (closeTo_of_dist_le hnn).map encUnit
  have hsim : CloseTo ((lindellParty1SimC3 d_p.modulus q B_ρ k₁ s).map encUnit)
      (ProbComp.eval (lindellWordParty1SimC3 n (encNat d_p.modulus) q B_ρ
        (k₁ : ZMod q).val s.val)) (6 / 2 ^ n) := by
    have hks : (k₁ : ZMod q).val * s.val % q = ((k₁ : ZMod q) * s).val := by
      rw [← ZMod.val_natCast (n := q), Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have h := (closeTo_sampleModNat_paillierEncrypt d_p n q B_ρ ((k₁ : ZMod q) * s).val hsize).symm
    simpa only [lindellWordParty1SimC3, lindellParty1SimC3, lindellParty1SimSPrime,
      ProbComp.eval_bind, hks, pmf_norm] using h
  game_trans using [hreal, hmid, hsim]
  refine le_of_eq ?_
  rw [add_comm ((6 : ℝ≥0∞) / 2 ^ n), add_assoc, ← ENNReal.add_div]
  norm_num

/-- Word-level Corrupt-Party-1 real view continuation parameterized by natural scalars `(x₂, k₂)`.
-/
private noncomputable def party1RealRaw (F : PrimeOrderGroupFamily) (cfg : LindellWordSchedule F)
    (n : ℕ) (pk sk cKey : List Bool) (x₂v k₂v : ℕ) : PMF LindellParty1WordView :=
  let d := cfg.groupDesc n
  let q := F.order d
  let gWord := F.encode d (F.generator d)
  let nonceWord := F.smul (d, cfg.corruptNonceShare n % q * k₂v % q, gWord)
  let r := cfg.rxWord d nonceWord % q
  ProbComp.eval do
    let c₃ ← lindellWordParty2Msg n pk q (cfg.blindingBound n) cKey x₂v k₂v r (cfg.msg n % q)
    return ⟨pk, sk, cKey, F.smul (d, cfg.corruptKeyShare n % q * x₂v % q, gWord),
      F.smul (d, x₂v, gWord), nonceWord, F.smul (d, k₂v, gWord), r,
      lindellWordParty1Finish sk q (cfg.corruptNonceShare n % q) c₃, c₃⟩

/-- Word-level Corrupt-Party-1 simulated view continuation parameterized by natural scalars
`(x, k)`. -/
private noncomputable def party1SimRaw (F : PrimeOrderGroupFamily) (cfg : LindellWordSchedule F)
    (n : ℕ) (pk sk cKey : List Bool) (xv kv : ℕ) : PMF LindellParty1WordView :=
  let d := cfg.groupDesc n
  let q := F.order d
  let gWord := F.encode d (F.generator d)
  let pkWord := F.smul (d, xv, gWord)
  let nonceWord := F.smul (d, kv, gWord)
  let sig := ecdsaWordSign q xv kv (cfg.rxWord d nonceWord % q) (cfg.msg n % q)
  ProbComp.eval do
    let c₃ ← lindellWordParty1SimC3 n pk q (cfg.blindingBound n)
      (cfg.corruptNonceShare n % q) sig.2
    return ⟨pk, sk, cKey, pkWord,
      F.smul (d, PrimeOrderGroupFamily.invModNat q (cfg.corruptKeyShare n % q), pkWord),
      nonceWord,
      F.smul (d, PrimeOrderGroupFamily.invModNat q (cfg.corruptNonceShare n % q), nonceWord),
      sig.1, sig.2, c₃⟩

/-- Word-level Corrupt-Party-1 real view body at exact uniform `(x₂, k₂)`. -/
private noncomputable def party1RealBody (F : PrimeOrderGroupFamily) (cfg : LindellWordSchedule F)
    (n : ℕ) (pk sk cKey : List Bool)
    (x₂ k₂ : (ZMod (F.order (cfg.groupDesc n)))ˣ) : PMF LindellParty1WordView :=
  let d := cfg.groupDesc n
  let x₁ := cfg.corruptKeyUnit n
  let k₁ := cfg.corruptNonceUnit n
  let m' : ZMod (F.order d) := (cfg.msg n : ZMod (F.order d))
  let Q := lindellJointPublicKey (F.generator d) x₁ x₂
  let Q₂ := ecdsaPublicKey (F.generator d) x₂
  let R := ((k₁ * k₂ : (ZMod (F.order d))ˣ) : ZMod (F.order d)) • F.generator d
  let R₂ := (k₂ : ZMod (F.order d)) • F.generator d
  let r := cfg.rx d R
  let s := (ecdsaSign (F.generator d) (cfg.rx d) (x₁ * x₂) (k₁ * k₂) m').2
  (ProbComp.eval (lindellWordParty2Msg n pk (F.order d) (cfg.blindingBound n) cKey
    (x₂ : ZMod (F.order d)).val (k₂ : ZMod (F.order d)).val r.val m'.val)).map fun c₃ =>
    ⟨pk, sk, cKey, F.encode d Q, F.encode d Q₂, F.encode d R, F.encode d R₂, r.val, s.val, c₃⟩

/-- Word-level Corrupt-Party-1 simulated view body at exact uniform `(x, k)`. -/
private noncomputable def party1SimBody (F : PrimeOrderGroupFamily) (cfg : LindellWordSchedule F)
    (n : ℕ) (pk sk cKey : List Bool)
    (x k : (ZMod (F.order (cfg.groupDesc n)))ˣ) : PMF LindellParty1WordView :=
  let d := cfg.groupDesc n
  let x₁ := cfg.corruptKeyUnit n
  let k₁ := cfg.corruptNonceUnit n
  let m' : ZMod (F.order d) := (cfg.msg n : ZMod (F.order d))
  let Q := ecdsaPublicKey (F.generator d) x
  let Q₂ := (x₁ : ZMod (F.order d))⁻¹ • Q
  let R := (k : ZMod (F.order d)) • F.generator d
  let R₂ := (k₁ : ZMod (F.order d))⁻¹ • R
  let sig := ecdsaSign (F.generator d) (cfg.rx d) x k m'
  (ProbComp.eval (lindellWordParty1SimC3 n pk (F.order d) (cfg.blindingBound n)
    (k₁ : ZMod (F.order d)).val sig.2.val)).map fun c₃ =>
    ⟨pk, sk, cKey, F.encode d Q, F.encode d Q₂, F.encode d R, F.encode d R₂,
      sig.1.val, sig.2.val, c₃⟩

/-- Replacing two sequential `F.sampleNonzeroExp` draws by exact uniform `(ZMod q)ˣ` draws incurs
`CloseTo` error at most `2 / 2 ^ n`. -/
private theorem closeTo_two_unit_draws {α : Type} (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (k : ℕ → ℕ → PMF α) :
    CloseTo
      ((ProbComp.eval (F.sampleNonzeroExp n d)).bind fun a =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun b => k a b)
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun b =>
          k (a : ZMod (F.order d)).val (b : ZMod (F.order d)).val)
      (2 / 2 ^ n) := by
  have hu : CloseTo (ProbComp.eval (F.sampleNonzeroExp n d))
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).map
        fun u : (ZMod (F.order d))ˣ => (u : ZMod (F.order d)).val) (1 / 2 ^ n) := by
    have hm := (F.closeTo_sampleNonzeroExp_units n d).map ZMod.val
    have hl : ((ProbComp.eval (F.sampleNonzeroExp n d)).map
        (Nat.cast : ℕ → ZMod (F.order d))).map ZMod.val =
        ProbComp.eval (F.sampleNonzeroExp n d) := by
      rw [PMF.map_comp, ← PMF.bind_pure_comp]
      refine (PMF.bind_congr_on_support _ _ PMF.pure fun r hr => ?_).trans (PMF.bind_pure _)
      simp only [Function.comp_apply,
        ZMod.val_natCast_of_lt (F.mem_support_sampleNonzeroExp n d hr).2]
    rw [hl, PMF.map_comp] at hm
    simpa only [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
      ENNReal.coe_ofNat, Function.comp_def] using hm
  have h := hu.bind fun a _ => hu.bind_left (k a)
  simp only [PMF.bind_map, Function.comp_def] at h
  refine h.mono (le_of_eq ?_)
  rw [← ENNReal.add_div]
  norm_num

/-- Uniform unit relabeling on the left by `u : (ZMod q)ˣ`. -/
private theorem bind_uniform_units_mulLeft {q : ℕ} [Fact q.Prime] {α : Type}
    (u : (ZMod q)ˣ) (f : (ZMod q)ˣ → PMF α) :
    (PMF.uniformOfFintype (ZMod q)ˣ).bind f =
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun v => f (u * v) := by
  relabel_uniform ← (Equiv.mulLeft u) with v

/-- Word-level semi-honest Corrupt-Party-1 session statistical simulation step (tracked in #13744):
for any balanced modulus `d_p` with `n`-bit primes satisfying `B_ρ * q + q ^ 2 ≤ d_p.modulus` and
any honest `cKey` in the support of `Paillier.encrypt`, the real Corrupt-Party-1 word view is
within `q / B_ρ + 16 / 2 ^ n` of `lindellWordParty1SimView` (which emits `nonceWord` directly from
the sampled session nonce `k`, without `s ≠ 0` nonce recovery). -/
theorem closeTo_lindellWordParty1RealView_simView (F : PrimeOrderGroupFamily)
    (cfg : LindellWordSchedule F) (n : ℕ) (d_p : Desc)
    (hsize : n ≤ d_p.p.size ∧ n ≤ d_p.q.size)
    (hguard : cfg.blindingBound n * F.order (cfg.groupDesc n) +
      (F.order (cfg.groupDesc n)) ^ 2 ≤ d_p.modulus)
    {cKey : List Bool}
    (hcKey : cKey ∈ (ProbComp.eval (Paillier.encrypt n (encNat d_p.modulus)
      (cfg.corruptKeyShare n % F.order (cfg.groupDesc n)))).support) :
    CloseTo
      (ProbComp.eval (lindellWordParty1RealView F cfg n (encNat d_p.modulus)
        (encProd encNat encNat (d_p.modulus, d_p.totient)) cKey))
      (ProbComp.eval (lindellWordParty1SimView F cfg n (encNat d_p.modulus)
        (encProd encNat encNat (d_p.modulus, d_p.totient)) cKey))
      ((F.order (cfg.groupDesc n) : ℝ≥0∞) / cfg.blindingBound n + 16 / 2 ^ n) := by
  let pk := encNat d_p.modulus
  let sk := encProd encNat encNat (d_p.modulus, d_p.totient)
  let μ := PMF.uniformOfFintype (ZMod (F.order (cfg.groupDesc n)))ˣ
  have hm' := (ZMod.val_natCast (n := F.order (cfg.groupDesc n)) (cfg.msg n)).symm
  rw [cfg.corruptKeyShare_mod_eq n] at hcKey
  have hreal_raw := closeTo_two_unit_draws F n (cfg.groupDesc n) (party1RealRaw F cfg n pk sk cKey)
  have hreal_eq (x₂ k₂ : (ZMod (F.order (cfg.groupDesc n)))ˣ) :
      party1RealRaw F cfg n pk sk cKey (Units.val x₂).val (Units.val k₂).val =
        party1RealBody F cfg n pk sk cKey x₂ k₂ := by
    simp only [party1RealRaw, party1RealBody, ProbComp.eval_bind, ProbComp.eval_pure,
      cfg.corruptKeyShare_mod_eq, cfg.corruptNonceShare_mod_eq, hm', F.smul_encode,
      ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, ← Units.val_mul, cfg.rxWord_mod_eq,
      ← PMF.bind_pure_comp, Function.comp_def, lindellJointPublicKey, ecdsaPublicKey, ecdsaSign]
    refine PMF.bind_congr_on_support _ _ _ fun c₃ hc₃ => ?_
    rw [lindellWordParty1Finish_mem_support_lindellWordParty2Msg d_p n (cfg.blindingBound n)
      hguard (cfg.corruptKeyUnit n) (cfg.corruptNonceUnit n) x₂ k₂ _ _ hcKey hc₃]
  simp only [hreal_eq] at hreal_raw
  have hcancel (u v : (ZMod (F.order (cfg.groupDesc n)))ˣ) :
      (Units.val u)⁻¹ • (Units.val (u * v)) • F.generator (cfg.groupDesc n) =
        (Units.val v) • F.generator (cfg.groupDesc n) := by
    rw [Units.val_mul, smul_smul, inv_mul_cancel_left₀ (Units.ne_zero u)]
  have hmid : CloseTo
      (μ.bind fun x₂ => μ.bind fun k₂ => party1RealBody F cfg n pk sk cKey x₂ k₂)
      (μ.bind fun x => μ.bind fun k => party1SimBody F cfg n pk sk cKey x k)
      ((F.order (cfg.groupDesc n) : ℝ≥0∞) / cfg.blindingBound n + 12 / 2 ^ n) := by
    rw [show (μ.bind fun x => μ.bind fun k => party1SimBody F cfg n pk sk cKey x k) =
        (μ.bind fun x₂ => μ.bind fun k₂ => party1SimBody F cfg n pk sk cKey
          (cfg.corruptKeyUnit n * x₂) (cfg.corruptNonceUnit n * k₂)) by
      rw [bind_uniform_units_mulLeft (cfg.corruptKeyUnit n)]
      exact congrArg _ (funext fun _ => bind_uniform_units_mulLeft (cfg.corruptNonceUnit n) _)]
    peel_binds x₂ k₂
    simpa only [party1RealBody, party1SimBody, lindellJointPublicKey, ecdsaPublicKey, hcancel,
      ecdsaSign, pk, sk] using
      (closeTo_lindellWordParty2Msg_simC3 d_p n (cfg.blindingBound n) hsize
        (cfg.corruptKeyUnit n) (cfg.corruptNonceUnit n) x₂ k₂
        (cfg.rx (cfg.groupDesc n)
          (Units.val (cfg.corruptNonceUnit n * k₂) • F.generator (cfg.groupDesc n)))
        (cfg.msg n : ZMod (F.order _)) hcKey).map _
  have hsim_raw :=
    (closeTo_two_unit_draws F n (cfg.groupDesc n) (party1SimRaw F cfg n pk sk cKey)).symm
  have hsim_eq (x k : (ZMod (F.order (cfg.groupDesc n)))ˣ) :
      party1SimRaw F cfg n pk sk cKey (Units.val x).val (Units.val k).val =
        party1SimBody F cfg n pk sk cKey x k := by
    simp only [party1SimRaw, party1SimBody, ProbComp.eval_bind, ProbComp.eval_pure,
      cfg.corruptKeyShare_mod_eq, cfg.corruptNonceShare_mod_eq, hm', F.smul_encode,
      ZMod.natCast_zmod_val, invModNat_unit_cast, cfg.rxWord_mod_eq, ecdsaWordSign_eq,
      ecdsaSign, ecdsaPublicKey, ← PMF.bind_pure_comp, Function.comp_def]
  simp only [hsim_eq] at hsim_raw
  have hreal_hop : CloseTo (ProbComp.eval (lindellWordParty1RealView F cfg n pk sk cKey))
      (μ.bind fun x₂ => μ.bind fun k₂ => party1RealBody F cfg n pk sk cKey x₂ k₂) (2 / 2 ^ n) := by
    simpa only [lindellWordParty1RealView, party1RealRaw, pmf_norm] using hreal_raw
  have hsim_hop : CloseTo (μ.bind fun x => μ.bind fun k => party1SimBody F cfg n pk sk cKey x k)
      (ProbComp.eval (lindellWordParty1SimView F cfg n pk sk cKey)) (2 / 2 ^ n) := by
    simpa only [lindellWordParty1SimView, party1SimRaw, pmf_norm] using hsim_raw
  game_trans using [hreal_hop, hmid, hsim_hop]
  refine le_of_eq ?_
  rw [add_comm ((2 : ℝ≥0∞) / 2 ^ n), add_assoc, add_assoc, ← ENNReal.add_div, ← ENNReal.add_div]
  norm_num

/-- Word-level semi-honest Corrupt-Party-1 asymptotic simulation step (tracked in #13744): under
`n`-bit balanced moduli satisfying `B_ρ * q + q ^ 2 ≤ N` and negligible `q / B_ρ`, with honest
Party 1 Paillier key generation (`Paillier.keyGen`) and honest key encryption (`Paillier.encrypt`)
and direct `nonceWord` output in `lindellWordParty1SimView` (no `s ≠ 0` recovery), the word-level
Corrupt-Party-1 real and simulated ensembles are `StatisticallyIndistinguishable` (hence
computationally indistinguishable via
`StatisticallyIndistinguishable.computationallyIndistinguishable`). -/
theorem lindell_party1_word_stat_indistinguishable (F : PrimeOrderGroupFamily)
    (gen : ℕ → ProbComp Desc) (cfg : LindellWordSchedule F)
    (hsize : ∀ n, ∀ d_p ∈ (ProbComp.eval (gen n)).support,
      n ≤ d_p.p.size ∧ n ≤ d_p.q.size)
    (hguard : ∀ n, ∀ d_p ∈ (ProbComp.eval (gen n)).support,
      cfg.blindingBound n * F.order (cfg.groupDesc n) +
        (F.order (cfg.groupDesc n)) ^ 2 ≤ d_p.modulus)
    (hstat : Negligible fun n => (F.order (cfg.groupDesc n) : ℝ≥0) / cfg.blindingBound n) :
    StatisticallyIndistinguishable
      (lindellWordParty1RealEnsemble F gen cfg)
      (lindellWordParty1SimEnsemble F gen cfg) := by
  refine ⟨fun n => (F.order (cfg.groupDesc n) : ℝ≥0) / cfg.blindingBound n + 16 / 2 ^ n,
    ?_, fun n => ?_⟩
  · have hle (n : ℕ) : (F.order (cfg.groupDesc n) : ℝ≥0) / cfg.blindingBound n + 16 / 2 ^ n ≤
        (F.order (cfg.groupDesc n) : ℝ≥0) / cfg.blindingBound n + 16 / 2 ^ n := le_rfl
    negligible using hle
  · have hcoe : (↑((F.order (cfg.groupDesc n) : ℝ≥0) / cfg.blindingBound n + 16 / 2 ^ n) :
        ℝ≥0∞) = (F.order (cfg.groupDesc n) : ℝ≥0∞) / cfg.blindingBound n + 16 / 2 ^ n := by
      simp only [ENNReal.coe_add, ENNReal.coe_div (Nat.cast_ne_zero.mpr (NeZero.ne _)),
        ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_natCast, ENNReal.coe_pow,
        ENNReal.coe_ofNat]
    rw [hcoe]
    simp only [lindellWordParty1RealEnsemble, lindellWordParty1SimEnsemble, Paillier.keyGen,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    peel_binds d_p cKey
    simpa only [← PMF.bind_pure_comp, Function.comp_def] using
      (closeTo_lindellWordParty1RealView_simView F cfg n d_p (hsize n d_p d_p_mem)
        (hguard n d_p d_p_mem) cKey_mem).map encLindellParty1WordView

end WordScheduleAndParty1

end Cslib.Crypto.Protocols.Threshold
