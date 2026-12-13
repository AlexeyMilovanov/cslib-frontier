/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Polynomial.Modular
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.DiscreteLog.Interpolation
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
public import CslibFrontier.Crypto.Protocols.SecretSharing.ThresholdElGamal
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-Level Threshold ElGamal Scheme, Efficiency Certificates, and Algebraic Bridges

This module defines word-level encodings, uniform polynomial-time / strict-PPT algorithms, and
exact algebraic bridges for `(t, n)` threshold ElGamal public-key encryption and decryption,
connecting `CslibFrontier/Crypto/Protocols/SecretSharing/ThresholdElGamal.lean`,
`CslibFrontier/Crypto/Computational/ElGamal.lean`, and
`CslibFrontier/Crypto/Computational/DiscreteLog/Interpolation.lean` (key dealing works over any
`PrimeOrderGroupFamily`, while share combination and decryption require
`DecodablePrimeOrderGroupFamily`):

1. **Structures and `enc_structure` word layouts:**
   `ThresholdParams` (`encThresholdParams`, unary threshold and party count), `PartyShare`
   (`encPartyShare`), `PublicKey` (`encPublicKey`), `KeyBundle` (`encKeyBundle`), `Ciphertext`
   (`encCiphertext`), and `DecryptionShare` (`encDecryptionShare`).
2. **Word-level threshold algorithms and uniform strict-PPT / polytime certificates:**
   - Shamir key-share and verification-key dealing `dealKeySharesWord` and probabilistic key
     generation `thresholdKeyGenWord` (`computableInPolyTime_dealKeySharesWord`,
     `isPPTOn_thresholdKeyGenWord`),
   - Partial decryption `partialDecryptWord` (`computableInPolyTime_partialDecryptWord`),
   - Sanitized Lagrange-at-zero combination `combineDecryptionsWord` and threshold decryption
     `thresholdDecryptWord` (`computableInPolyTime_combineDecryptionsWord`,
     `computableInPolyTime_thresholdDecryptWord`).
3. **Exact correctness bridges:**
   `thresholdDecryptWord_eq_thresholdDecrypt` and `thresholdDecryptWord_smul`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 11.5 (p. 445, Exercise 11.5, p. 459), 22.1.1 (Lemma 22.1
  and Corollary 22.2, pp. 928–929), and 22.5.2 (pp. 977–978).
* [A. Shamir, *How to Share a Secret*][Shamir1979].
-/

public section

namespace Cslib.Crypto.ThresholdElGamal

open Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal

/-! ## Parameters, structures, and word encodings -/

/-- `(t, n)` threshold parameters: `threshold` is the reconstruction quorum `t` (polynomial
degree `t - 1`) and `numParties` is the number of parties `n`, evaluated at points `1, ..., n`. -/
@[ext]
structure ThresholdParams where
  /-- Reconstruction quorum `t` (`1 ≤ t ≤ numParties`). -/
  threshold : ℕ
  /-- Total number of parties `n` (`1..n`). -/
  numParties : ℕ
  deriving DecidableEq

/-- Unary framing of `ThresholdParams`, ensuring party counts and thresholds bound polynomial-time
loops cleanly. -/
enc_structure encThresholdParams : ThresholdParams where
  threshold : encUnary, numParties : encUnary

/-- Validity condition for `params` in group `d`: `1 ≤ t ≤ n < F.order d`, ensuring every point
`1, ..., n` is nonzero and distinct modulo `F.order d`. -/
@[expose] def ThresholdParams.Valid (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) : Prop :=
  1 ≤ params.threshold ∧ params.threshold ≤ params.numParties ∧ params.numParties < F.order d

/-- Construct the algebraic `Shamir.Params` on `Fin params.numParties` over `ZMod (F.order d)`
with evaluation points `1, ..., params.numParties`. -/
@[expose] def ThresholdParams.shamirParams (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (h : params.Valid F d) :
    Shamir.Params (ZMod (F.order d)) (Fin params.numParties) :=
  Shamir.zmodShamirParams (Nat.lt_of_lt_of_le (Nat.sub_lt h.1 Nat.one_pos) h.2.1) h.2.2

/-- A single party's secret share `(party, secretShare)` where `party` is its `1`-based evaluation
point `i + 1`. -/
@[ext]
structure PartyShare where
  /-- `1`-based evaluation point `i + 1`. -/
  party : ℕ
  /-- Secret share scalar residue modulo `F.order d`. -/
  secretShare : ℕ
  deriving DecidableEq

/-- Bit-string framing for `PartyShare`. -/
enc_structure encPartyShare : PartyShare where
  party : encNat, secretShare : encNat

/-- Public threshold key bundle containing group parameters, `(t, n)` configuration, joint public
key `u = sk • g`, and per-party verification keys `sk_i • g`. -/
@[ext]
structure PublicKey (Desc : Type) where
  /-- Public group parameters. -/
  desc : Desc
  /-- `(t, n)` threshold configuration. -/
  params : ThresholdParams
  /-- Joint public key encoding `F.encode desc (sk • g)`. -/
  jointKey : List Bool
  /-- Per-party verification key encodings `[F.encode desc (sk_1 • g), ...]`. -/
  verifyKeys : List (List Bool)
  deriving DecidableEq

/-- Bit-string framing for `PublicKey`. -/
enc_structure encPublicKey (Desc : Type) (encDesc : Desc ↪ List Bool) : PublicKey Desc where
  desc : encDesc, params : encThresholdParams, jointKey : encBits, verifyKeys : (encList encBits)

/-- Full output of threshold key generation: public key bundle and per-party secret shares. -/
@[ext]
structure KeyBundle (Desc : Type) where
  /-- Public key and per-party verification keys. -/
  publicKey : PublicKey Desc
  /-- Party secret shares for points `1, ..., n`. -/
  shares : List PartyShare
  deriving DecidableEq

/-- Bit-string framing for `KeyBundle`. -/
enc_structure encKeyBundle (Desc : Type) (encDesc : Desc ↪ List Bool) : KeyBundle Desc where
  publicKey : (encPublicKey Desc encDesc), shares : (encList encPartyShare)

/-- Word-level multiplicative ElGamal ciphertext `(ephemeral, body)`. -/
@[ext]
structure Ciphertext where
  /-- Encoded ephemeral element `β • g`. -/
  ephemeral : List Bool
  /-- Encoded masked element `β • u + m`. -/
  body : List Bool
  deriving DecidableEq

/-- Bit-string framing for `Ciphertext`. -/
enc_structure encCiphertext : Ciphertext where
  ephemeral : encBits, body : encBits

/-- A single party's partial decryption share `(party, shareElem)`. -/
@[ext]
structure DecryptionShare where
  /-- `1`-based evaluation point `i + 1`. -/
  party : ℕ
  /-- Encoded partial decryption `sk_i • ct.ephemeral`. -/
  shareElem : List Bool
  deriving DecidableEq

/-- Bit-string framing for `DecryptionShare`. -/
enc_structure encDecryptionShare : DecryptionShare where
  party : encNat, shareElem : encBits

/-! ## Shamir key-share dealing -/

/-- `Polynomial.evalCoeffListMod (F.order d) (i.val + 1) (sk :: rList)` modulo `F.order d` equals
`Shamir.share` for secret `sk` and tail coefficients `rList`. -/
theorem evalCoeffListMod_cast_eq_share (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (h : params.Valid F d) (sk : ℕ) (rList : List ℕ)
    (hr : rList.length = params.threshold - 1) (i : Fin params.numParties) :
    (Polynomial.evalCoeffListMod (F.order d) (i.val + 1) (sk :: rList) : ZMod (F.order d)) =
      Shamir.share (params.shamirParams F d h)
        (fun j => (rList[j.val]'(by
          dsimp only [ThresholdParams.shamirParams, Shamir.zmodShamirParams] at j
          exact lt_of_lt_of_eq j.isLt hr.symm) : ZMod (F.order d))) (sk : ZMod (F.order d)) i := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  rw [Polynomial.natCast_evalCoeffListMod, List.map_cons, _root_.Polynomial.ofCoeffList_cons,
    _root_.Polynomial.eval_add, _root_.Polynomial.eval_C, _root_.Polynomial.eval_mul,
    _root_.Polynomial.eval_X, Polynomial.eval_ofCoeffList,
    Polynomial.evalCoeffList_map_eq_sum_range (Nat.cast : ℕ → ZMod (F.order d)) 0 Nat.cast_zero
      _ rList (le_of_eq hr),
    ← Fin.sum_univ_eq_sum_range, Shamir.share, Shamir.Polynomial.sharingPolynomial_eval]
  dsimp only [ThresholdParams.shamirParams, Shamir.zmodShamirParams]
  congr 2
  rw [Shamir.Polynomial.eval_tailPolynomial]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (lt_of_lt_of_eq j.isLt hr.symm)]
  rfl

/-- Deal a full `(t, n)` threshold key bundle from coefficient list `coeffs = [sk, a_1, ...]`. -/
@[expose] def dealKeySharesWord (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (coeffs : List ℕ) : KeyBundle F.Desc :=
  let parties := (List.range params.numParties).map (· + 1)
  let shares := parties.map fun p => ⟨p, Polynomial.evalCoeffListMod (F.order d) p coeffs⟩
  let jointKey := F.encodeElGamalPublicKey (d, coeffs.headD 0)
  let verifyKeys := shares.map fun sh => F.encodeElGamalPublicKey (d, sh.secretShare)
  ⟨⟨d, params, jointKey, verifyKeys⟩, shares⟩

/-- `dealKeySharesWord` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_dealKeySharesWord (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {params : α → ThresholdParams}
    {coeffs : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hp : ComputableInPolyTime params enc encThresholdParams)
    (hc : ComputableInPolyTime coeffs enc (encList encNat)) :
    ComputableInPolyTime (fun a => dealKeySharesWord F (d a) (params a) (coeffs a)) enc
      (encKeyBundle F.Desc F.encDesc) := by
  have _ := F.computableInPolyTime_encodeElGamalPublicKey
  realize_ppt [dealKeySharesWord]

/-- Probabilistic `(t, n)` threshold key generation using `F.sampleExp`. -/
@[expose] noncomputable def thresholdKeyGenWord (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (params : ℕ → ThresholdParams) (n : ℕ) : ProbComp (KeyBundle F.Desc) := do
  let coeffs ← OracleComp.replicate (params n).threshold (F.sampleExp n (d n))
  pure (dealKeySharesWord F (d n) (params n) coeffs)

/-- `thresholdKeyGenWord` is uniform strict PPT whenever `d` and `params` are polynomial-time. -/
@[fun_prop]
theorem isPPTOn_thresholdKeyGenWord (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    {params : ℕ → ThresholdParams} (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hp : ComputableInPolyTime params encUnary encThresholdParams) :
    IsPPTOn encUnary (encKeyBundle F.Desc F.encDesc) (thresholdKeyGenWord F d params) := by
  realize_ppt [thresholdKeyGenWord]

/-! ## Partial decryption and threshold decryption -/

/-- Party `sh.party`'s word-level partial decryption `sh.secretShare • ct.ephemeral`. -/
@[expose] def partialDecryptWord (F : PrimeOrderGroupFamily) (d : F.Desc) (sh : PartyShare)
    (ct : Ciphertext) : DecryptionShare :=
  ⟨sh.party, F.smul (d, sh.secretShare, ct.ephemeral)⟩

/-- On encoded group elements, `partialDecryptWord` equals encoded `partialDecrypt`. -/
theorem partialDecryptWord_encode (F : PrimeOrderGroupFamily) (d : F.Desc) (sh : PartyShare)
    (v e : F.Carrier d) :
    partialDecryptWord F d sh ⟨F.encode d v, F.encode d e⟩ =
      ⟨sh.party, F.encode d (partialDecrypt (sh.secretShare : ZMod (F.order d)) (v, e))⟩ := by
  simp only [partialDecryptWord, partialDecrypt, F.smul_encode]

/-- `partialDecryptWord` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_partialDecryptWord (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {sh : α → PartyShare} {ct : α → Ciphertext}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hsh : ComputableInPolyTime sh enc encPartyShare)
    (hct : ComputableInPolyTime ct enc encCiphertext) :
    ComputableInPolyTime (fun a => partialDecryptWord F (d a) (sh a) (ct a)) enc
      encDecryptionShare := by
  realize_ppt [partialDecryptWord]

/-- Combine partial decryption shares at `0` using Lagrange-at-zero weights modulo `F.order d`,
sanitizing any malformed words to `0` so intermediate accumulator lengths stay polynomially bounded
on arbitrary adversarial inputs. -/
@[expose] def combineDecryptionsWord (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (shares : List DecryptionShare) : List Bool :=
  F.encode d (F.toPrimeOrderGroupFamily.lagrangeCombine d 0
    (shares.map fun s => (s.party, (F.decode d s.shareElem).getD 0)))

/-- `combineDecryptionsWord` is computable in polynomial time on arbitrary share lists. -/
@[fun_prop]
theorem computableInPolyTime_combineDecryptionsWord (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc}
    {shares : α → List DecryptionShare}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hsh : ComputableInPolyTime shares enc (encList encDecryptionShare)) :
    ComputableInPolyTime (fun a => combineDecryptionsWord F (d a) (shares a)) enc encBits := by
  have hstep : ComputableInPolyTime
      (fun q : F.Desc × DecryptionShare =>
        (q.2.party, if F.isElem (q.1, q.2.shareElem) then q.2.shareElem else F.encode q.1 0))
      (encProd F.encDesc encDecryptionShare) (encProd encNat encBits) :=
    (by realize_ppt : ComputableInPolyTime (fun q : F.Desc × DecryptionShare => q.2.party)
      (encProd F.encDesc encDecryptionShare) encNat).prod
      ((F.computableInPolyTime_isElem_app (by fun_prop) (by realize_ppt)).ite
        (by realize_ppt) (F.toPrimeOrderGroupFamily.computableInPolyTime_encode_zero (by fun_prop)))
  have hsan : ComputableInPolyTime
      (fun a => ((shares a).map fun s => (s.party, (F.decode (d a) s.shareElem).getD 0)).map
        fun s => (s.1, F.encode (d a) s.2))
      enc (encList (encProd encNat encBits)) := by
    refine (ComputableInPolyTime.mapWith
        (encP := F.encDesc) (encA := encDecryptionShare) (encB := encProd encNat encBits)
        hstep hd hsh).of_enc_eq fun a => ?_
    simp [List.map_map, Function.comp_def, F.encode_decode_getD]
  exact F.toPrimeOrderGroupFamily.computableInPolyTime_encode_lagrangeCombine hd (.const 0) hsan

/-- On encoded group-element shares, `combineDecryptionsWord` equals `F.encode d (lagrangeCombine
...)`. -/
theorem combineDecryptionsWord_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (elems : List (ℕ × F.Carrier d)) :
    combineDecryptionsWord F d
        (elems.map fun e => (⟨e.1, F.encode d e.2⟩ : DecryptionShare)) =
      F.encode d (F.toPrimeOrderGroupFamily.lagrangeCombine d 0 elems) := by
  simp [combineDecryptionsWord, List.map_map, Function.comp_def, F.decode_encode]

/-- Threshold ElGamal decryption on ciphertext `ct` from coalition partial decryptions `shares`. -/
@[expose] def thresholdDecryptWord (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (shares : List DecryptionShare) (ct : Ciphertext) : List Bool :=
  F.wordSub d ct.body (combineDecryptionsWord F d shares)

/-- `thresholdDecryptWord` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_thresholdDecryptWord (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc}
    {shares : α → List DecryptionShare} {ct : α → Ciphertext}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hsh : ComputableInPolyTime shares enc (encList encDecryptionShare))
    (hct : ComputableInPolyTime ct enc encCiphertext) :
    ComputableInPolyTime (fun a => thresholdDecryptWord F (d a) (shares a) (ct a)) enc encBits := by
  realize_ppt [thresholdDecryptWord]

/-- `combineDecryptionsWord` on any `Nodup` coalition list `sList` equals encoded algebraic
`combineDecryptions`. -/
theorem combineDecryptionsWord_eq_combineDecryptions (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (params : ThresholdParams) (h : params.Valid F.toPrimeOrderGroupFamily d)
    {sList : List (Fin params.numParties)} (hs : sList.Nodup)
    (dMap : Fin params.numParties → F.Carrier d) :
    combineDecryptionsWord F d
        (sList.map fun i => (⟨i.val + 1, F.encode d (dMap i)⟩ : DecryptionShare)) =
      F.encode d (combineDecryptions (params.shamirParams F.toPrimeOrderGroupFamily d h)
        sList.toFinset dMap) := by
  have h1 :
      (sList.map fun i => (⟨i.val + 1, F.encode d (dMap i)⟩ : DecryptionShare)) =
        (sList.map fun i => (i.val + 1, dMap i)).map fun e => ⟨e.1, F.encode d e.2⟩ := by
    simp [List.map_map, Function.comp_def]
  rw [h1, combineDecryptionsWord_encode]
  congr 1
  have hnodes :
      (((sList.map fun i : Fin params.numParties => i.val + 1)).map
        (Nat.cast : ℕ → ZMod (F.order d))).Nodup := by
    rw [List.map_map]
    refine hs.map ?_
    intro i j hij
    exact (params.shamirParams F.toPrimeOrderGroupFamily d h).point_injective hij
  have hmap : ((sList.map fun i => (i.val + 1, dMap i)).map Prod.fst) =
      sList.map fun i : Fin params.numParties => i.val + 1 := by
    simp [List.map_map, Function.comp_def]
  unfold PrimeOrderGroupFamily.lagrangeCombine combineDecryptions
  rw [hmap, List.map_map, ← List.sum_toFinset _ hs, ← Finset.sum_coe_sort sList.toFinset]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [Function.comp_def]
  have hiMem : i.val.val + 1 ∈ sList.map fun j : Fin params.numParties => j.val + 1 :=
    List.mem_map.mpr ⟨i.val, List.mem_toFinset.mp i.property, rfl⟩
  have himg : (sList.map fun j : Fin params.numParties => j.val + 1).toFinset =
      sList.toFinset.image fun j : Fin params.numParties => j.val + 1 := by
    ext x
    simp [List.mem_map]
  refine congrArg (fun c : ZMod (F.order d) => c • dMap i.val) ?_
  rw [PrimeOrderGroupFamily.lagrangeWeightNat_cast_eq_eval_basis hnodes hiMem 0,
    Shamir.Polynomial.lagrangeWeightAtZero_eq_eval_basis, Nat.cast_zero,
    Lagrange.eval_basis, Lagrange.eval_basis, himg]
  symm
  refine Finset.prod_bij (fun (j : sList.toFinset) _ => j.val.val + 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_erase] at hj ⊢
    exact ⟨fun heq => hj.1 (Subtype.ext (Fin.ext (by omega))),
      Finset.mem_image_of_mem _ j.property⟩
  · intro a _ b _ hab
    exact Subtype.ext (Fin.ext (by omega))
  · intro y hy
    rw [Finset.mem_erase, Finset.mem_image] at hy
    obtain ⟨hne, j, hj, rfl⟩ := hy
    exact ⟨⟨j, hj⟩,
      Finset.mem_erase.mpr ⟨fun heq => hne (congrArg (fun k : sList.toFinset => k.val.val + 1) heq),
        Finset.mem_univ _⟩, rfl⟩
  · intro j _
    rfl

/-- **Word-level threshold decryption bridges directly to `thresholdDecrypt`**. -/
theorem thresholdDecryptWord_eq_thresholdDecrypt (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (params : ThresholdParams) (h : params.Valid F.toPrimeOrderGroupFamily d)
    {sList : List (Fin params.numParties)} (hs : sList.Nodup)
    (dMap : Fin params.numParties → F.Carrier d) (v e : F.Carrier d) :
    thresholdDecryptWord F d
        (sList.map fun i => (⟨i.val + 1, F.encode d (dMap i)⟩ : DecryptionShare))
        ⟨F.encode d v, F.encode d e⟩ =
      F.encode d (thresholdDecrypt (params.shamirParams F.toPrimeOrderGroupFamily d h)
        sList.toFinset dMap (v, e)) := by
  rw [thresholdDecryptWord, combineDecryptionsWord_eq_combineDecryptions F d params h hs dMap,
    F.wordSub_encode, thresholdDecrypt]

/-- **Authorized word-level threshold decryption correctness**: any `Nodup` coalition list `sList`
of length at least `params.threshold` recovers `F.encode d m` from partial decryptions of
`(β • g, β • (sk • g) + m)`. -/
theorem thresholdDecryptWord_smul (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (h : params.Valid F.toPrimeOrderGroupFamily d)
    (r : Randomness (params.shamirParams F.toPrimeOrderGroupFamily d h)) (sk : ZMod (F.order d))
    (m : F.Carrier d) (β : ZMod (F.order d))
    {sList : List (Fin params.numParties)} (hs : sList.Nodup)
    (hlen : params.threshold ≤ sList.length) :
    let ct := Ciphertext.mk (F.encode d (β • F.generator d))
      (F.encode d (β • (sk • F.generator d) + m))
    let dMap : Fin params.numParties → F.Carrier d :=
      fun i => partialDecrypt (Shamir.share (params.shamirParams F.toPrimeOrderGroupFamily d h) r
        sk i) (β • F.generator d, β • (sk • F.generator d) + m)
    thresholdDecryptWord F d
        (sList.map fun i => (⟨i.val + 1, F.encode d (dMap i)⟩ : DecryptionShare)) ct =
      F.encode d m := by
  have hauth :
      Shamir.authorized (params.shamirParams F.toPrimeOrderGroupFamily d h) sList.toFinset := by
    rw [Shamir.authorized, List.toFinset_card_of_nodup hs]
    change (params.threshold - 1) + 1 ≤ sList.length
    have := h.1
    omega
  dsimp only
  rw [thresholdDecryptWord_eq_thresholdDecrypt F d params h hs _
    (β • F.generator d) (β • (sk • F.generator d) + m)]
  exact congrArg (F.encode d)
    (Protocols.SecretSharing.ThresholdElGamal.thresholdDecrypt_smul
      (params.shamirParams F.toPrimeOrderGroupFamily d h) r sk (F.generator d) m β hauth)

end Cslib.Crypto.ThresholdElGamal
