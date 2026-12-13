/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

import CslibFrontier.Computability.Probabilistic.UniformNat
public import CslibFrontier.Crypto.Computational.BGN.SubgroupDecision
public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Boneh–Goh–Nissim encryption on binary words and IND-CPA privacy step

This module defines the word-level Boneh–Goh–Nissim (BGN) public-key encryption scheme over a
composite-order pairing group family `F : Cslib.Crypto.BGN.GroupFamily`, proves strict-PPT and
polynomial-time certificates, establishes support-level correctness and homomorphic evaluation on
words, and proves an IND-CPA privacy step (`Encryption.INDCPAOf`) by a direct uniform strict-PPT
reduction to `Cslib.Crypto.BGN.SubgroupDecisionHard` (Part of #5293; completing BGN requires an
efficient composite-order group generator with at least `n`-bit prime factors `q₁, q₂`,
plaintext-bounded decryption parameterized by a polynomially bounded message bound `T < q₂`
rather than exhaustive search over all of `Fin q₂`, and full 2-DNF circuit evaluation).

## Main definitions

* `Cslib.Crypto.BGN.encPK`, `Cslib.Crypto.BGN.pkDesc`, `Cslib.Crypto.BGN.pkH`: public-key word
  layout `(pub, encode pub h)` and projections.
* `Cslib.Crypto.BGN.encAddCiphertextsInput`, `Cslib.Crypto.BGN.encMulCiphertextsInput`: framed input
  encodings for homomorphic addition and multiplication.
* `Cslib.Crypto.BGN.keyGen`, `Cslib.Crypto.BGN.encrypt`, `Cslib.Crypto.BGN.decrypt`: word-level
  BGN key generation, encryption, and exhaustive-search decryption.
* `Cslib.Crypto.BGN.addCiphertexts`, `Cslib.Crypto.BGN.mulCiphertexts`,
  `Cslib.Crypto.BGN.decryptT`: homomorphic addition in the source group, re-randomized pairing
  multiplication, and target decryption.
* `Cslib.Crypto.BGN.sdDistinguisher`: explicit uniform strict-PPT reduction from IND-CPA
  distinguishing to Subgroup Decision.

## Main results

* `Cslib.Crypto.BGN.isPPTOn_keyGen`, `Cslib.Crypto.BGN.isPPTOn_encrypt`,
  `Cslib.Crypto.BGN.isPPTOn_mulCiphertexts`, `Cslib.Crypto.BGN.isPPT_sdDistinguisher`: strict-PPT
  certificates for key generation, encryption, homomorphic multiplication, and the reduction.
* `Cslib.Crypto.BGN.computableInPolyTime_addCiphertexts`: polynomial-time certificate for
  homomorphic addition.
* `Cslib.Crypto.BGN.decrypt_encrypt`, `Cslib.Crypto.BGN.decrypt_addCiphertexts`,
  `Cslib.Crypto.BGN.decryptT_mulCiphertexts`: word-level decryption correctness and additive and
  single-multiplication homomorphisms.
* `Cslib.Crypto.BGN.advantage_game_le`, `Cslib.Crypto.BGN.SubgroupDecisionHard.indcpaOf`:
  quantitative advantage bound and IND-CPA privacy step under `SubgroupDecisionHard` when both
  prime factors eventually have at least `n` bits.
-/

public section

namespace Cslib.Crypto.BGN

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Crypto.Encryption

/-! ### Word-level encodings and public-key projections -/

/-- Encoding of a BGN public key `(pub, hWord)`: framed public group parameters followed by the
encoded blinding element `hWord`. -/
abbrev encPK (F : GroupFamily) : (F.G.Desc × List Bool) ↪ List Bool :=
  encProd F.G.encDesc encBits

/-- Input `(pk, ct₁, ct₂)` for `addCiphertexts`: three binary bit words, with `pk` and `ct₁` framed
inside the nested product. -/
abbrev encAddCiphertextsInput : (List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-- Input `(1ⁿ, pk, ct₁, ct₂)` for `mulCiphertexts`: unary security parameter `n`, followed by
public key `pk` and ciphertexts `ct₁`, `ct₂` as binary bit words, with `1ⁿ`, `pk`, and `ct₁` framed.
-/
abbrev encMulCiphertextsInput : (ℕ × List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encBits encBits))

/-- Public group parameters `d` extracted from a BGN public-key word `pk`. -/
@[expose] def pkDesc (F : GroupFamily) (pk : List Bool) : F.G.Desc :=
  F.decodeDesc (undelimit pk)

/-- Encoded blinding element `h` extracted from a BGN public-key word `pk`. -/
@[expose] def pkH (pk : List Bool) : List Bool :=
  dropDelimited pk

/-- Extracting the public group parameters from an encoded public key recovers `d`. -/
theorem pkDesc_encPK (F : GroupFamily) (d : F.G.Desc) (hWord : List Bool) :
    pkDesc F (encPK F (d, hWord)) = d := by
  simp only [pkDesc, encPK, encProd_apply, undelimit_delimit_append, F.decodeDesc_enc]

/-- Extracting the blinding element from an encoded public key recovers `hWord`. -/
theorem pkH_encPK (F : GroupFamily) (d : F.G.Desc) (hWord : List Bool) :
    pkH (encPK F (d, hWord)) = hWord := by
  simp only [pkH, encPK, encProd_apply, dropDelimited_delimit_append, encBits_apply]

/-- Extracting `pkDesc` from a public-key word is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_pkDesc (F : GroupFamily) {α : Type}
    {enc : α ↪ List Bool} {pk : α → List Bool} (hpk : ComputableInPolyTime pk enc encBits) :
    ComputableInPolyTime (fun a => pkDesc F (pk a)) enc F.G.encDesc :=
  F.computableInPolyTime_decodeDesc.comp (ComputableInPolyTime.undelimit.comp hpk)

/-- Extracting `pkH` from a public-key word is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_pkH {α : Type}
    {enc : α ↪ List Bool} {pk : α → List Bool} (hpk : ComputableInPolyTime pk enc encBits) :
    ComputableInPolyTime (fun a => pkH (pk a)) enc encBits :=
  ComputableInPolyTime.dropDelimited.comp hpk

private theorem encode_generator_pkDesc_encPK (F : GroupFamily) (d : F.G.Desc)
    (hWord : List Bool) :
    F.G.encode (pkDesc F (encPK F (d, hWord)))
        (F.G.generator (pkDesc F (encPK F (d, hWord)))) =
      F.G.encode d (F.G.generator d) := by
  rw [pkDesc_encPK]

/-! ### Word-level BGN scheme -/

/-- Word-level BGN key generation over a descriptor generator `gen`: draw `kd ← gen n`, sample
`a ← sampleModNat (n + |order|) order`, compute `h = (a * q₂) • g`, and output
`(encPK (pub, h), encKeyDesc kd)`. -/
@[expose] noncomputable def keyGen (F : GroupFamily) (gen : ℕ → ProbComp (KeyDesc F))
    (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let kd ← gen n
  let order := F.G.order kd.pub
  let a ← ProbComp.sampleModNat (n + (encNat order).length) order
  let hWord := F.G.smul (kd.pub, a * kd.q₂, F.G.encode kd.pub (F.G.generator kd.pub))
  return (encPK F (kd.pub, hWord), encKeyDesc F kd)

/-- Word-level BGN encryption of `m` under public key `pk`: draw `r ← sampleModNat (n + |order|)
order` and output `m • g + r • h`. -/
@[expose] noncomputable def encrypt (F : GroupFamily) (n : ℕ) (pk : List Bool) (m : ℕ) :
    ProbComp (List Bool) := do
  let d := pkDesc F pk
  let hWord := pkH pk
  let order := F.G.order d
  let r ← ProbComp.sampleModNat (n + (encNat order).length) order
  return F.G.add (d, F.G.smul (d, m, F.G.encode d (F.G.generator d)), F.G.smul (d, r, hWord))

/-- Word-level exhaustive discrete logarithm in the `q₂`-order base `q₁ • base` over `F.G`. -/
private def dlogWord (F : GroupFamily) (d : F.G.Desc) (q₁ q₂ : ℕ) (base ct : List Bool) :
    Option (Fin q₂) :=
  let lhs := F.G.smul (d, q₁, ct)
  let q₁Base := F.G.smul (d, q₁, base)
  (List.finRange q₂).find? fun m => decide (lhs = F.G.smul (d, m.val, q₁Base))

/-- Word-level exhaustive discrete logarithm in the `q₂`-order base `q₁ • base` over
`F.CarrierT`. -/
private def dlogTWord (F : GroupFamily) (d : F.G.Desc) (q₁ q₂ : ℕ) (base ct : List Bool) :
    Option (Fin q₂) :=
  let lhs := F.smulT (d, q₁, ct)
  let q₁Base := F.smulT (d, q₁, base)
  (List.finRange q₂).find? fun m => decide (lhs = F.smulT (d, m.val, q₁Base))

/-- Word-level BGN decryption given a key descriptor `kd`. -/
private def decryptDesc (F : GroupFamily) (kd : KeyDesc F) (ct : List Bool) :
    Option (Fin kd.q₂) :=
  dlogWord F kd.pub kd.q₁ kd.q₂ (F.G.encode kd.pub (F.G.generator kd.pub)) ct

/-- Word-level BGN decryption of source ciphertext `ct` under encoded secret key `sk`. -/
def decrypt (F : GroupFamily) (sk ct : List Bool) : Option ℕ :=
  let (d, q₁, q₂) := decodeKeyTriple F sk
  (dlogWord F d q₁ q₂ (F.G.encode d (F.G.generator d)) ct).map Fin.val

/-- Word-level BGN target decryption given a key descriptor `kd`. -/
private def decryptTDesc (F : GroupFamily) (kd : KeyDesc F) (ctT : List Bool) :
    Option (Fin kd.q₂) :=
  dlogTWord F kd.pub kd.q₁ kd.q₂ (F.encodeT kd.pub (F.generatorT kd.pub)) ctT

/-- Word-level BGN decryption of target ciphertext `ctT` under encoded secret key `sk`. -/
def decryptT (F : GroupFamily) (sk ctT : List Bool) : Option ℕ :=
  let (d, q₁, q₂) := decodeKeyTriple F sk
  (dlogTWord F d q₁ q₂ (F.encodeT d (F.generatorT d)) ctT).map Fin.val

/-- Word-level homomorphic addition of two source ciphertexts under `pk`. -/
@[expose] def addCiphertexts (F : GroupFamily) (pk ct₁ ct₂ : List Bool) : List Bool :=
  F.G.add (pkDesc F pk, ct₁, ct₂)

/-- Word-level homomorphic multiplication of two source ciphertexts under `pk`, re-randomized by a
fresh `r • hT` in the target group. -/
@[expose] noncomputable def mulCiphertexts (F : GroupFamily) (n : ℕ) (pk ct₁ ct₂ : List Bool) :
    ProbComp (List Bool) := do
  let d := pkDesc F pk
  let hWord := pkH pk
  let order := F.G.order d
  let r ← ProbComp.sampleModNat (n + (encNat order).length) order
  let hT := F.pairEncoded (d, F.G.encode d (F.G.generator d), hWord)
  return F.addT (d, F.pairEncoded (d, ct₁, ct₂), F.smulT (d, r, hT))

/-! ### Efficiency certificates -/

attribute [local fun_prop] isPPTOn_sampleModNat

/-- `keyGen F gen` is uniformly strict PPT whenever `gen` is uniformly strict PPT. -/
theorem isPPTOn_keyGen {F : GroupFamily} {gen : ℕ → ProbComp (KeyDesc F)}
    (hgen : IsPPTOn encUnary (encKeyDesc F) gen) :
    IsPPTOn encUnary (encProd encBits encBits) (keyGen F gen) := by
  realize_ppt [keyGen, encPK]

/-- `encrypt F` is uniformly strict PPT. -/
theorem isPPTOn_encrypt (F : GroupFamily) :
    IsPPTOn (encKeyedInput encNat) encBits (fun ⟨n, pk, m⟩ => encrypt F n pk m) := by
  realize_ppt [encrypt]

/-- `addCiphertexts F` is computable in polynomial time. -/
theorem computableInPolyTime_addCiphertexts (F : GroupFamily) :
    ComputableInPolyTime (fun ⟨pk, ct₁, ct₂⟩ => addCiphertexts F pk ct₁ ct₂)
      encAddCiphertextsInput encBits := by
  realize_ppt [addCiphertexts]

/-- `mulCiphertexts F` is uniformly strict PPT. -/
theorem isPPTOn_mulCiphertexts (F : GroupFamily) :
    IsPPTOn encMulCiphertextsInput encBits
      (fun ⟨n, pk, ct₁, ct₂⟩ => mulCiphertexts F n pk ct₁ ct₂) := by
  realize_ppt [mulCiphertexts]

/-! ### Correctness and homomorphisms -/

/-- Key pairs in the support of `keyGen F gen n` come from a key descriptor `kd` and an exponent
`a` via `kd.toParams a`. -/
private theorem exists_of_mem_support_keyGen {F : GroupFamily} {gen : ℕ → ProbComp (KeyDesc F)}
    {n : ℕ} {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen F gen n)).support) :
    ∃ (kd : KeyDesc F) (a : ZMod (F.G.order kd.pub)),
      keys = (encPK F (kd.pub, F.G.encode kd.pub (kd.toParams a).h), encKeyDesc F kd) := by
  simp only [keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff] at hkeys
  obtain ⟨kd, _, a, _, rfl⟩ := hkeys
  refine ⟨kd, (a : ZMod (F.G.order kd.pub)), ?_⟩
  simp only [F.G.smul_encode, Params.h, KeyDesc.toParams, Nat.cast_mul]

/-- Ciphertexts in the support of `encrypt F n (encPK F (d, F.G.encode d h)) m` are encodings of
`m • g + r • h`. -/
private theorem exists_of_mem_support_encrypt {F : GroupFamily} {n : ℕ} {d : F.G.Desc}
    {h : F.G.Carrier d} {m : ℕ} {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt F n (encPK F (d, F.G.encode d h)) m)).support) :
    ∃ r : ZMod (F.G.order d),
      ct = F.G.encode d ((m : ZMod (F.G.order d)) • F.G.generator d + r • h) := by
  simp only [encrypt, pkDesc_encPK, pkH_encPK, encode_generator_pkDesc_encPK, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hct
  obtain ⟨r, _, rfl⟩ := hct
  exact ⟨(r : ZMod (F.G.order d)), by simp only [F.G.smul_encode, F.G.add_encode]⟩

/-- `dlogWord` on encoded elements equals `BGN.dlog`. -/
private theorem dlogWord_encode (F : GroupFamily) (d : F.G.Desc) (q₁ q₂ : ℕ)
    (base c : F.G.Carrier d) :
    dlogWord F d q₁ q₂ (F.G.encode d base) (F.G.encode d c) =
      dlog (n := F.G.order d) q₁ q₂ base c := by
  simp only [dlogWord, dlog, F.G.smul_encode, (F.G.encode_injective d).eq_iff]

/-- `dlogTWord` on encoded target elements equals `BGN.dlog`. -/
private theorem dlogTWord_encodeT (F : GroupFamily) (d : F.G.Desc) (q₁ q₂ : ℕ)
    (base c : F.CarrierT d) :
    dlogTWord F d q₁ q₂ (F.encodeT d base) (F.encodeT d c) =
      dlog (n := F.G.order d) q₁ q₂ base c := by
  simp only [dlogTWord, dlog, F.smulT_encode, (F.encodeT_injective d).eq_iff]

private theorem decrypt_encKeyDesc (F : GroupFamily) (kd : KeyDesc F) (ct : List Bool) :
    decrypt F (encKeyDesc F kd) ct = (decryptDesc F kd ct).map Fin.val := by
  dsimp only [decrypt, decryptDesc]
  rw [decodeKeyTriple_encKeyDesc]

private theorem decryptT_encKeyDesc (F : GroupFamily) (kd : KeyDesc F) (ctT : List Bool) :
    decryptT F (encKeyDesc F kd) ctT = (decryptTDesc F kd ctT).map Fin.val := by
  dsimp only [decryptT, decryptTDesc]
  rw [decodeKeyTriple_encKeyDesc]

/-- **Correctness of word-level BGN encryption**: for every key pair in the support of `keyGen`,
every message `m`, and every ciphertext `ct` in the support of `encrypt F n keys.1 m`, decryption
returns `some (m % q₂)` (and `some m` when `m < q₂`). -/
theorem decrypt_encrypt {F : GroupFamily} {gen : ℕ → ProbComp (KeyDesc F)} {n : ℕ}
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen F gen n)).support)
    {m : ℕ} {ct : List Bool} (hct : ct ∈ (ProbComp.eval (encrypt F n keys.1 m)).support) :
    ∃ kd : KeyDesc F, keys.2 = encKeyDesc F kd ∧ decrypt F keys.2 ct = some (m % kd.q₂) := by
  obtain ⟨kd, a, hk⟩ := exists_of_mem_support_keyGen hkeys
  rw [hk] at hct ⊢
  obtain ⟨r, rfl⟩ := exists_of_mem_support_encrypt hct
  refine ⟨kd, rfl, ?_⟩
  rw [decrypt_encKeyDesc, decryptDesc, dlogWord_encode]
  exact (kd.toParams a).decrypt_enc (F.G.smul_generator_injective kd.pub) m r

/-- **Additive homomorphism of word-level BGN encryption**: adding two ciphertexts of `m₁` and
`m₂` via `addCiphertexts` yields a ciphertext that decrypts to `(m₁ + m₂) % q₂`. -/
theorem decrypt_addCiphertexts {F : GroupFamily} {gen : ℕ → ProbComp (KeyDesc F)} {n : ℕ}
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen F gen n)).support)
    {m₁ m₂ : ℕ} {ct₁ ct₂ : List Bool}
    (hct₁ : ct₁ ∈ (ProbComp.eval (encrypt F n keys.1 m₁)).support)
    (hct₂ : ct₂ ∈ (ProbComp.eval (encrypt F n keys.1 m₂)).support) :
    ∃ kd : KeyDesc F, keys.2 = encKeyDesc F kd ∧
      decrypt F keys.2 (addCiphertexts F keys.1 ct₁ ct₂) = some ((m₁ + m₂) % kd.q₂) := by
  obtain ⟨kd, a, hk⟩ := exists_of_mem_support_keyGen hkeys
  rw [hk] at hct₁ hct₂ ⊢
  obtain ⟨r₁, rfl⟩ := exists_of_mem_support_encrypt hct₁
  obtain ⟨r₂, rfl⟩ := exists_of_mem_support_encrypt hct₂
  refine ⟨kd, rfl, ?_⟩
  simp only [addCiphertexts, pkDesc_encPK, F.G.add_encode, decrypt_encKeyDesc, decryptDesc,
    dlogWord_encode]
  have hsum : ((m₁ : ZMod (F.G.order kd.pub)) • F.G.generator kd.pub + r₁ • (kd.toParams a).h) +
      ((m₂ : ZMod (F.G.order kd.pub)) • F.G.generator kd.pub + r₂ • (kd.toParams a).h) =
      (kd.toParams a).enc ((m₁ + m₂ : ℕ) : ZMod (F.G.order kd.pub)) (r₁ + r₂) := by
    rw [Nat.cast_add]
    exact (kd.toParams a).enc_add m₁ r₁ m₂ r₂
  rw [hsum]
  exact (kd.toParams a).decrypt_enc (F.G.smul_generator_injective kd.pub) (m₁ + m₂) (r₁ + r₂)

/-- **Multiplicative homomorphism of word-level BGN encryption**: any target ciphertext in the
support of `mulCiphertexts F n keys.1 ct₁ ct₂` decrypts to `(m₁ * m₂) % q₂`. -/
theorem decryptT_mulCiphertexts {F : GroupFamily} {gen : ℕ → ProbComp (KeyDesc F)} {n : ℕ}
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen F gen n)).support)
    {m₁ m₂ : ℕ} {ct₁ ct₂ ctProd : List Bool}
    (hct₁ : ct₁ ∈ (ProbComp.eval (encrypt F n keys.1 m₁)).support)
    (hct₂ : ct₂ ∈ (ProbComp.eval (encrypt F n keys.1 m₂)).support)
    (hprod : ctProd ∈ (ProbComp.eval (mulCiphertexts F n keys.1 ct₁ ct₂)).support) :
    ∃ kd : KeyDesc F, keys.2 = encKeyDesc F kd ∧
      decryptT F keys.2 ctProd = some ((m₁ * m₂) % kd.q₂) := by
  obtain ⟨kd, a, hk⟩ := exists_of_mem_support_keyGen hkeys
  rw [hk] at hct₁ hct₂ hprod ⊢
  obtain ⟨r₁, rfl⟩ := exists_of_mem_support_encrypt hct₁
  obtain ⟨r₂, rfl⟩ := exists_of_mem_support_encrypt hct₂
  simp only [mulCiphertexts, pkDesc_encPK, pkH_encPK, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hprod
  obtain ⟨r, _, rfl⟩ := hprod
  refine ⟨kd, rfl, ?_⟩
  simp only [encode_generator_pkDesc_encPK, F.pairEncoded_encode, F.smulT_encode,
    F.addT_encode, decryptT_encKeyDesc, decryptTDesc, dlogTWord_encodeT]
  have hmul : F.pair kd.pub
      ((m₁ : ZMod (F.G.order kd.pub)) • F.G.generator kd.pub + r₁ • (kd.toParams a).h)
      ((m₂ : ZMod (F.G.order kd.pub)) • F.G.generator kd.pub + r₂ • (kd.toParams a).h) +
      (r : ZMod (F.G.order kd.pub)) • F.pair kd.pub (F.G.generator kd.pub) (kd.toParams a).h =
      (kd.toParams a).mul ((kd.toParams a).enc m₁ r₁) ((kd.toParams a).enc m₂ r₂) r := rfl
  rw [hmul]
  have hgT : Function.Injective fun x : ZMod (F.G.order kd.pub) => x • (kd.toParams a).gT := by
    simpa only [Params.gT, KeyDesc.toParams, F.pair_generator] using
      F.smul_generatorT_injective kd.pub
  simpa only [Params.decryptT, Params.gT, KeyDesc.toParams, F.pair_generator] using
    (kd.toParams a).decryptT_mul_enc_enc hgT m₁ m₂ r₁ r₂ r

/-! ### Subgroup Decision reduction and IND-CPA security -/

/-- Direct uniform strict-PPT Subgroup Decision distinguisher constructed from an IND-CPA
adversary `adversary` and challenge bit `bit`. -/
@[expose] noncomputable def sdDistinguisher (F : GroupFamily)
    (adversary : Encryption.AdversaryOf ℕ) (bit : Bool) : SubgroupDecisionDistinguisher F :=
  fun n d x => do
    let pk := encPK F (d, F.G.encode d x)
    let choice ← adversary.choose n pk
    let m := if bit then choice.msg₁ else choice.msg₀
    let ct ← encrypt F n pk m
    adversary.guess n choice.state ct

/-- `sdDistinguisher` is uniform strict PPT whenever `adversary` is uniform strict PPT over
`encNat`. -/
theorem isPPT_sdDistinguisher {F : GroupFamily}
    {adversary : Encryption.AdversaryOf ℕ} (hA : adversary.IsPPT encNat) (bit : Bool) :
    (sdDistinguisher F adversary bit).IsPPT := by
  have _ := hA.choose
  have _ := hA.guess
  have _ := isPPTOn_encrypt F
  cases bit <;>
    realize_ppt [SubgroupDecisionDistinguisher.IsPPT, sdDistinguisher, encPK]

private theorem advantage_game_sdSubgroupExperiment_le (F : GroupFamily)
    (kd : KeyDesc F) (adversary : Encryption.AdversaryOf ℕ) (bit : Bool) (n : ℕ) :
    Game.advantage
      ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat (F.G.order kd.pub)).length)
          (F.G.order kd.pub))).bind fun a =>
        let hWord := F.G.smul (kd.pub, a * kd.q₂, F.G.encode kd.pub (F.G.generator kd.pub))
        let pk := encPK F (kd.pub, hWord)
        ProbComp.eval (do
          let choice ← adversary.choose n pk
          let m :=
            if bit then choice.msg₁ else choice.msg₀
          let ct ← encrypt F n pk m
          adversary.guess n choice.state ct))
      (ProbComp.eval (sdSubgroupExperiment F kd
        (sdDistinguisher F adversary bit n kd.pub))) ≤ 1 / 2 ^ n := by
  rw [eval_sdSubgroupExperiment_eq_zmod_order]
  let K : ZMod (F.G.order kd.pub) → Game := fun a =>
    let pk := encPK F (kd.pub,
      F.G.encode kd.pub ((a * (kd.q₂ : ZMod (F.G.order kd.pub))) • F.G.generator kd.pub))
    ProbComp.eval (do
      let choice ← adversary.choose n pk
      let m := if bit then choice.msg₁ else choice.msg₀
      let ct ← encrypt F n pk m
      adversary.guess n choice.state ct)
  have h1 : (fun a : ℕ =>
      let hWord := F.G.smul (kd.pub, a * kd.q₂, F.G.encode kd.pub (F.G.generator kd.pub))
      let pk := encPK F (kd.pub, hWord)
      ProbComp.eval (do
        let choice ← adversary.choose n pk
        let m := if bit then choice.msg₁ else choice.msg₀
        let ct ← encrypt F n pk m
        adversary.guess n choice.state ct)) =
      fun a : ℕ => K (a : ZMod (F.G.order kd.pub)) := by
    funext a
    simp only [K, F.G.smul_encode, Nat.cast_mul]
  have h2 : (fun a : ZMod (F.G.order kd.pub) =>
      ProbComp.eval (sdDistinguisher F adversary bit n kd.pub
        ((a * (kd.q₂ : ZMod (F.G.order kd.pub))) • F.G.generator kd.pub))) = K := by
    funext a; rfl
  rw [h1, h2]
  simpa only [ZMod.natCast_zmod_val] using
    Game.advantage_sampleModNat_zmod_le (F.G.order kd.pub) n (fun r => K (r : ZMod _))

/-- **Hop 1**: replacing `keyGen`'s `sampleModNat` draw for `a` by the exact uniform subgroup
challenge of `sdSubgroupGame` changes the advantage by at most `1 / 2 ^ n`. -/
private theorem advantage_game_sdSubgroupGame_le (F : GroupFamily)
    (gen : ℕ → ProbComp (KeyDesc F)) (adversary : Encryption.AdversaryOf ℕ) (bit : Bool) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (Encryption.game (keyGen F gen) (encrypt F) adversary bit n))
      (sdSubgroupGame F (fun k => ProbComp.eval (gen k))
        (sdDistinguisher F adversary bit) n) ≤ 1 / 2 ^ n := by
  simp only [Encryption.game, Encryption.gameOn, ↓reduceIte, keyGen, sdSubgroupGame,
    Game.withSetup, ProbComp.eval_bind, PMF.bind_bind]
  refine Game.advantage_bind_le_of_support _ _ _ fun kd _ => ?_
  have h := advantage_game_sdSubgroupExperiment_le F kd adversary bit n
  simp only [ProbComp.eval_bind] at h
  simpa only [ProbComp.eval_pure, PMF.pure_bind] using h

/-- Ideal full-group game in which `u` is a uniform unit modulo `F.G.order kd.pub` and the
challenge ciphertext is an independent uniform group element `s • g`. -/
private noncomputable def idealFullGame (F : GroupFamily)
    (gen : ℕ → ProbComp (KeyDesc F)) (adversary : Encryption.AdversaryOf ℕ) (n : ℕ) : Game :=
  (ProbComp.eval (gen n)).bind fun kd =>
    (PMF.uniformOfFintype (ZMod (F.G.order kd.pub))ˣ).bind fun u =>
      let pk := encPK F (kd.pub, F.G.encode kd.pub
        ((u : ZMod (F.G.order kd.pub)) • F.G.generator kd.pub))
      (ProbComp.eval (adversary.choose n pk)).bind fun choice =>
        (PMF.uniformOfFintype (ZMod (F.G.order kd.pub))).bind fun s =>
          ProbComp.eval (adversary.guess n choice.state
            (F.G.encode kd.pub (s • F.G.generator kd.pub)))

private noncomputable def unitFullGame (F : GroupFamily)
    (gen : ℕ → ProbComp (KeyDesc F)) (adversary : Encryption.AdversaryOf ℕ) (bit : Bool)
    (n : ℕ) : Game :=
  (ProbComp.eval (gen n)).bind fun kd =>
    (PMF.uniformOfFintype (ZMod (F.G.order kd.pub))ˣ).bind fun u =>
      ProbComp.eval (sdDistinguisher F adversary bit n kd.pub
        ((u : ZMod (F.G.order kd.pub)) • F.G.generator kd.pub))

private theorem advantage_sdFullGame_unitFullGame_le (F : GroupFamily)
    (gen : ℕ → ProbComp (KeyDesc F)) (adversary : Encryption.AdversaryOf ℕ) (bit : Bool) (n : ℕ)
    (hsize : ∀ kd ∈ (ProbComp.eval (gen n)).support, n ≤ kd.q₁.size ∧ n ≤ kd.q₂.size) :
    Game.advantage
      (sdFullGame F (fun k => ProbComp.eval (gen k)) (sdDistinguisher F adversary bit) n)
      (unitFullGame F gen adversary bit n) ≤ 4 / 2 ^ n := by
  simp only [sdFullGame, unitFullGame, Game.withSetup, sdFullExperiment, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  refine Game.advantage_bind_le_of_support _ _ _ fun kd hkd => ?_
  have ⟨hq₁, hq₂⟩ := hsize kd hkd
  have hlt := sub_totient_div_lt kd.prime_q₁ kd.prime_q₂ kd.q₁_ne_q₂ hq₁ hq₂
  rw [kd.mul_eq] at hlt
  exact (Game.advantage_bind_units_le (F.G.order kd.pub) _).trans hlt.le

private theorem advantage_unitFullGame_idealFullGame_le (F : GroupFamily)
    (gen : ℕ → ProbComp (KeyDesc F)) (adversary : Encryption.AdversaryOf ℕ) (bit : Bool) (n : ℕ) :
    Game.advantage
      (unitFullGame F gen adversary bit n)
      (idealFullGame F gen adversary n) ≤ 1 / 2 ^ n := by
  simp only [unitFullGame, idealFullGame, sdDistinguisher]
  peel_binds kd u choice
  simp only [encrypt, pkDesc_encPK, pkH_encPK, encode_generator_pkDesc_encPK, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  let m : ZMod (F.G.order kd.pub) :=
    ((if bit then choice.msg₁ else choice.msg₀ : ℕ) : ZMod (F.G.order kd.pub))
  let K : ZMod (F.G.order kd.pub) → Game := fun s =>
    ProbComp.eval (adversary.guess n choice.state
      (F.G.encode kd.pub (s • F.G.generator kd.pub)))
  have hrelabel :
      (PMF.uniformOfFintype (ZMod (F.G.order kd.pub))).bind (fun r => K (m + r * u)) =
        (PMF.uniformOfFintype (ZMod (F.G.order kd.pub))).bind K := by
    rw [← PMF.uniformOfFintype_bind_equiv ((MulAction.toPerm u).trans (Equiv.addLeft m)) K]
    simp only [Equiv.trans_apply, MulAction.toPerm_apply, Equiv.coe_addLeft, Units.smul_def,
      smul_eq_mul, mul_comm (u : ZMod (F.G.order kd.pub))]
  rw [← hrelabel]
  have hcongr : (fun r : ℕ =>
      ProbComp.eval (adversary.guess n choice.state
        (F.G.add (kd.pub, F.G.smul (kd.pub, if bit then choice.msg₁
          else choice.msg₀, F.G.encode kd.pub (F.G.generator kd.pub)),
          F.G.smul (kd.pub, r, F.G.encode kd.pub
            ((u : ZMod (F.G.order kd.pub)) • F.G.generator kd.pub)))))) =
      fun r : ℕ => K (m + (r : ZMod (F.G.order kd.pub)) * u) := by
    funext r
    simp only [K, m, F.G.smul_encode, F.G.add_encode, smul_smul, ← add_smul]
  rw [hcongr]
  simpa only [ZMod.natCast_zmod_val] using
    Game.advantage_sampleModNat_zmod_le (F.G.order kd.pub) n
      (fun r => K (m + (r : ZMod (F.G.order kd.pub)) * u))

/-- **Hop 3**: in the full-group world, the distinguishing advantage between `bit = false` and
`bit = true` is at most `10 / 2 ^ n` when both prime factors have at least `n` bits. -/
private theorem advantage_sdFullGame_false_true_le (F : GroupFamily)
    (gen : ℕ → ProbComp (KeyDesc F)) (adversary : Encryption.AdversaryOf ℕ) (n : ℕ)
    (hsize : ∀ kd ∈ (ProbComp.eval (gen n)).support, n ≤ kd.q₁.size ∧ n ≤ kd.q₂.size) :
    Game.advantage
      (sdFullGame F (fun k => ProbComp.eval (gen k)) (sdDistinguisher F adversary false) n)
      (sdFullGame F (fun k => ProbComp.eval (gen k)) (sdDistinguisher F adversary true) n) ≤
      10 / 2 ^ n := by
  have h1 := advantage_sdFullGame_unitFullGame_le F gen adversary false n hsize
  have h2 := advantage_unitFullGame_idealFullGame_le F gen adversary false n
  have h3 := advantage_unitFullGame_idealFullGame_le F gen adversary true n
  have h4 := advantage_sdFullGame_unitFullGame_le F gen adversary true n hsize
  game_trans
    [unitFullGame F gen adversary false n,
     idealFullGame F gen adversary n,
     unitFullGame F gen adversary true n]
    using [h1, h2, h3, h4]

/-- **Quantitative IND-CPA bound for BGN encryption**: when every descriptor in `(gen n).support`
has primes of at least `n` bits, the IND-CPA advantage of `adversary` in `Encryption.game` is at
most the sum of the two Subgroup Decision advantages of `sdDistinguisher` plus `12 / 2 ^ n`. -/
theorem advantage_game_le (F : GroupFamily) (gen : ℕ → ProbComp (KeyDesc F))
    (adversary : Encryption.AdversaryOf ℕ) (n : ℕ)
    (hsize : ∀ kd ∈ (ProbComp.eval (gen n)).support, n ≤ kd.q₁.size ∧ n ≤ kd.q₂.size) :
    Encryption.advantage (Encryption.game (keyGen F gen) (encrypt F) adversary) n ≤
      Game.advantage
        (sdSubgroupGame F (fun k => ProbComp.eval (gen k))
          (sdDistinguisher F adversary false) n)
        (sdFullGame F (fun k => ProbComp.eval (gen k))
          (sdDistinguisher F adversary false) n) +
      Game.advantage
        (sdSubgroupGame F (fun k => ProbComp.eval (gen k))
          (sdDistinguisher F adversary true) n)
        (sdFullGame F (fun k => ProbComp.eval (gen k))
          (sdDistinguisher F adversary true) n) + 12 / 2 ^ n := by
  have h1 := advantage_game_sdSubgroupGame_le F gen adversary false n
  have h2 := advantage_sdFullGame_false_true_le F gen adversary n hsize
  have h3 := advantage_game_sdSubgroupGame_le F gen adversary true n
  game_trans
    [sdSubgroupGame F (fun k => ProbComp.eval (gen k)) (sdDistinguisher F adversary false) n,
     sdFullGame F (fun k => ProbComp.eval (gen k)) (sdDistinguisher F adversary false) n,
     sdFullGame F (fun k => ProbComp.eval (gen k)) (sdDistinguisher F adversary true) n,
     sdSubgroupGame F (fun k => ProbComp.eval (gen k)) (sdDistinguisher F adversary true) n]
    using [h1, le_rfl, h2, le_rfl, h3]

/-- Step toward Boneh–Goh–Nissim semantic security under subgroup decision (#5293): under
`SubgroupDecisionHard`, the word-level BGN encryption scheme `(keyGen F gen, encrypt F)` satisfies
`Encryption.INDCPAOf encNat` whenever both prime factors eventually have at least `n` bits.

Remaining gaps relative to Boneh–Goh–Nissim (TCC 2005): `gen` is an uncertified descriptor
generator paired with an explicit bit-length hypothesis `hsize` (an efficient composite-order
bilinear group generator is not fixed), `decrypt` and `decryptT` currently use exhaustive
discrete logarithm over all of `Fin kd.q₂` (exponential in `n` when `n ≤ kd.q₂.size`), whereas
polynomial-time BGN decryption keeps both primes `q₁, q₂` at least `n` bits and parameterizes
decryption by a polynomially bounded message bound `T < kd.q₂` (searching discrete logarithms only
up to `T`), and full 2-DNF homomorphic evaluation is left open. -/
theorem SubgroupDecisionHard.indcpaOf {F : GroupFamily} {gen : ℕ → ProbComp (KeyDesc F)}
    (hsd : SubgroupDecisionHard F (fun n => ProbComp.eval (gen n)))
    (hsize : ∀ᶠ n in Filter.atTop,
      ∀ kd ∈ (ProbComp.eval (gen n)).support, n ≤ kd.q₁.size ∧ n ≤ kd.q₂.size) :
    Encryption.INDCPAOf encNat (keyGen F gen) (encrypt F) := by
  intro adversary hA
  have h0 := hsd (sdDistinguisher F adversary false) (isPPT_sdDistinguisher hA false)
  have h1 := hsd (sdDistinguisher F adversary true) (isPPT_sdDistinguisher hA true)
  negligible eventually by
    filter_upwards [hsize] with n hn
    exact advantage_game_le F gen adversary n hn

end Cslib.Crypto.BGN
