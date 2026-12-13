/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.SchnorrProtocol
public import CslibFrontier.Crypto.Computational.SchnorrSignature.EncodedROM
public import CslibFrontier.Crypto.Protocols.NybergRueppelSig
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.SchnorrIdentification
public import CslibFrontier.Crypto.Protocols.Signature.RandomOracle
public import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Computational Nyberg–Rueppel signatures with message recovery in the ROM

This module bridges the algebraic Nyberg–Rueppel discrete-log signature core in
`Cslib.Crypto.Protocols.NybergRueppelSig` to a bit-level computational signature scheme with
message recovery in the random-oracle model over a `PrimeOrderGroupFamily`:

* Public/secret keys reuse `SchnorrProtocol.schnorrSigKeyGen` / `schnorrIdealKeyGen`
  (`(encode (x • g), encScalar x)`).
* For messages `msg : List Bool` of length `msgWidth`, signing samples an ephemeral exponent `k`,
  queries the random oracle on the encoded commitment `encode (k • g)` alone (mirroring the
  functional signature `f : G → ZMod q` of `NybergRueppelSig.sign`), and computes
  `r = (ofBits msg + ofBits roOut) mod q` and `s = (k - r * sk) mod q`.
* `nrROMRecover` recovers the message from `(pk, sig)` using only `sig` and one random-oracle query
  to `K = s • g + r • pk`, returning `some msg` when `mVal := (r - c) mod q < 2 ^ msgWidth`.
  `nrROMVerify` accepts iff `nrROMRecover` yields `some msg`.

## Main definitions

* `nrRecoverCommitBits`, `nrSignCoins`, `nrRecoverMsg`, `nrSigVerifyBits`: deterministic bit-level
  Nyberg–Rueppel arithmetic.
* `nrROMSign`, `nrROMRecover`, `nrROMVerify`: native `FunctionOracleComp` algorithms.
* `nrEncodedROMScheme`, `nrNativeROMScheme`, `nrWordROMScheme`: ROM signature schemes (reusing
  `schnorrDecodedForger` as the representation adapter).

## Main results

* `computableInPolyTime_nrRecoverCommitBits`, `computableInPolyTime_nrSignCoins`,
  `computableInPolyTime_nrRecoverMsg`, `computableInPolyTime_nrSigVerifyBits`: polynomial-time
  certificates for the deterministic kernels.
* `isOraclePPTOn_nrROMSign`, `isOraclePPTOn_nrROMRecover`, `isOraclePPTOn_nrROMVerify`: uniform
  strict oracle-PPT certificates.
* `runWith_nrROMSign_encoded`, `runWith_nrROMRecover_encoded`, `runWith_nrROMVerify_encoded`:
  exact joint realization laws connecting the native algorithms to `nrEncodedROMScheme` and
  `nrNativeROMScheme`.
* `nrWordROMScheme_correctOn`, `nrWordROMScheme_recover_of_sign`: completeness on `msgWidth`-bit
  messages when `2 ^ msgWidth ≤ F.order d`.
* `closeTo_eufCmaGame_nrNativeROMScheme`, `exists_closeTo_wordEufCmaGame_nrNativeROMScheme`:
  statistical transport and polynomial query budget for native EUF-CMA word forgers.
-/

@[expose] public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Interactive Protocols Protocols.SigmaProtocol
  Protocols.ROMSignature OracleComp
open scoped ENNReal NNReal

/-- Prefix-free encoding of three bit words `(a, b, c)`: `a` and `b` are framed, `c` trails. -/
abbrev encNRBitsTriple : List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-- Prefix-free encoding of `(m, a, b)` with `m` in unary and bit words `a, b`: `m` (unary) and
`a` are framed, `b` trails. -/
abbrev encNRUnaryBitsPair : ℕ × List Bool × List Bool ↪ List Bool :=
  encProd encUnary (encProd encBits encBits)

variable (F : PrimeOrderGroupFamily)

/-! ### Bit-level arithmetic kernels and polynomial-time certificates -/

/-- Bit-level commitment recovery for Nyberg–Rueppel signatures: given `(d, pk, rWord, sWord)`,
compute the encoded group element `s • g + r • pk`. -/
def nrRecoverCommitBits (input : F.Desc × List Bool × List Bool × List Bool) : List Bool :=
  let (d, pk, rWord, sWord) := input
  F.add (d, F.smul (d, ofBits sWord, F.encode d (F.generator d)),
    F.smul (d, ofBits rWord, pk))

/-- **Bit-level Nyberg–Rueppel commitment recovery is computable in polynomial time**. -/
@[fun_prop]
theorem computableInPolyTime_nrRecoverCommitBits :
    ComputableInPolyTime F.nrRecoverCommitBits F.encSchnorrBitsInput encBits := by
  fun_prop [nrRecoverCommitBits]

/-- On an encoded public key `pk = F.encode d u`, `nrRecoverCommitBits` computes the encoding of
`s • g + r • u`. -/
@[simp] theorem nrRecoverCommitBits_encode (d : F.Desc) (u : F.Carrier d)
    (rWord sWord : List Bool) :
    F.nrRecoverCommitBits (d, F.encode d u, rWord, sWord) =
      F.encode d ((ofBits sWord : ZMod (F.order d)) • F.generator d +
        (ofBits rWord : ZMod (F.order d)) • u) := by
  simp only [nrRecoverCommitBits, F.smul_encode, F.add_encode]

/-- Bit-level Nyberg–Rueppel signing arithmetic: given `(d, sk, msg, nonce, roOut)`, compute
`(r.bits, s.bits)` with `r = (ofBits msg + ofBits roOut) mod q` and
`s = (nonce - r * sk) mod q`. -/
def nrSignCoins (input : F.Desc × List Bool × List Bool × List Bool × List Bool) :
    List Bool × List Bool :=
  let (d, sk, msg, nonce, roOut) := input
  let q := F.order d
  let r := (ofBits msg + ofBits roOut) % q
  let s := (q + ofBits nonce % q - (r * (ofBits sk % q)) % q) % q
  (r.bits, s.bits)

/-- On encoded scalars `x, k : ZMod (F.order d)`, `nrSignCoins` produces the encoded
Nyberg–Rueppel signature scalars matching `NybergRueppelSig.sign`. -/
@[simp] theorem nrSignCoins_encScalar (d : F.Desc) (x k : ZMod (F.order d))
    (msg roOut : List Bool) :
    F.nrSignCoins (d, F.encScalar d x, msg, F.encScalar d k, roOut) =
      (F.encScalar d ((ofBits msg : ZMod (F.order d)) + (ofBits roOut : ZMod (F.order d))),
        F.encScalar d (k - ((ofBits msg : ZMod (F.order d)) +
          (ofBits roOut : ZMod (F.order d))) * x)) := by
  simp only [nrSignCoins, encScalar, Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits]
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hr : ((ofBits msg + ofBits roOut) % F.order d) =
      ((ofBits msg : ZMod (F.order d)) + (ofBits roOut : ZMod (F.order d))).val := by
    rw [← ZMod.val_natCast, Nat.cast_add]
  have hs : ((F.order d + k.val % F.order d -
      ((ofBits msg + ofBits roOut) % F.order d * (x.val % F.order d)) % F.order d) %
      F.order d) =
      (k - ((ofBits msg : ZMod (F.order d)) + (ofBits roOut : ZMod (F.order d))) * x).val := by
    have hcast : ((F.order d + k.val % F.order d -
        ((ofBits msg + ofBits roOut) % F.order d * (x.val % F.order d)) % F.order d : ℕ) :
        ZMod (F.order d)) =
        k - ((ofBits msg : ZMod (F.order d)) + (ofBits roOut : ZMod (F.order d))) * x := by
      rw [← ZMod.natCast_mod, Nat.add_comm (F.order d), ZMod.natCast_add_sub_mod_eq_sub,
        ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_mod,
        ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]
    simpa [ZMod.val_natCast] using congrArg ZMod.val hcast
  rw [← hr, hs]

/-- Direct link to `Protocols.NybergRueppelSig.sign` when the oracle map is `ofBits ∘ f`. -/
theorem nrSignCoins_eq_nybergRueppelSig_sign (d : F.Desc) (f : F.Carrier d → List Bool)
    (x k : ZMod (F.order d)) (msg : List Bool) :
    let sig := Protocols.NybergRueppelSig.sign (F.generator d) (fun pt => ofBits (f pt))
      x (ofBits msg) k
    F.nrSignCoins (d, F.encScalar d x, msg, F.encScalar d k, f (k • F.generator d)) =
      (F.encScalar d sig.r, F.encScalar d sig.s) := by
  simp [nrSignCoins_encScalar, Protocols.NybergRueppelSig.sign]

/-- **Bit-level Nyberg–Rueppel signing arithmetic is computable in polynomial time**. -/
@[fun_prop]
theorem computableInPolyTime_nrSignCoins :
    ComputableInPolyTime F.nrSignCoins
      (encProd F.encDesc (encProd encBits encNRBitsTriple))
      (encProd encBits encBits) := by
  unfold nrSignCoins
  realize_ppt

/-- Bit-level message recovery from `(d, msgWidth, rWord, roOut)`: compute
`mVal = (r - roOut) mod q` and, if `mVal < 2 ^ msgWidth`, emit its `msgWidth`-bit word. -/
def nrRecoverMsg (input : F.Desc × ℕ × List Bool × List Bool) : Option (List Bool) :=
  let (d, msgWidth, rWord, roOut) := input
  let q := F.order d
  let mVal := (q + ofBits rWord % q - ofBits roOut % q) % q
  if mVal < 2 ^ msgWidth then some (Cslib.BitString.lowBits msgWidth mVal) else none

/-- **Bit-level Nyberg–Rueppel message recovery is computable in polynomial time** when `msgWidth`
is given in unary. -/
@[fun_prop]
theorem computableInPolyTime_nrRecoverMsg :
    ComputableInPolyTime F.nrRecoverMsg
      (encProd F.encDesc encNRUnaryBitsPair)
      (encSilentOption encBits) := by
  unfold nrRecoverMsg
  realize_ppt

/-- Check whether `nrRecoverMsg` recovers `msg`. -/
def nrSigVerifyBits (input : F.Desc × ℕ × List Bool × List Bool × List Bool) : Bool :=
  let (d, msgWidth, msg, rWord, roOut) := input
  F.nrRecoverMsg (d, msgWidth, rWord, roOut) == some msg

/-- **Bit-level Nyberg–Rueppel signature verification check is computable in polynomial time**. -/
@[fun_prop]
theorem computableInPolyTime_nrSigVerifyBits :
    ComputableInPolyTime F.nrSigVerifyBits
      (encProd F.encDesc (encProd encUnary encNRBitsTriple))
      encBool := by
  unfold nrSigVerifyBits
  fun_prop

/-- Characterization of `nrRecoverMsg (d, msgWidth, rWord, roOut) = some msg` in terms of
`ZMod (F.order d)`. -/
theorem nrRecoverMsg_eq_some_iff (d : F.Desc) {msgWidth : ℕ} (hmw : 2 ^ msgWidth ≤ F.order d)
    (msg rWord roOut : List Bool) :
    F.nrRecoverMsg (d, msgWidth, rWord, roOut) = some msg ↔
      msg.length = msgWidth ∧
        (ofBits rWord : ZMod (F.order d)) - (ofBits roOut : ZMod (F.order d)) =
          (ofBits msg : ZMod (F.order d)) := by
  set q := F.order d
  have hq : 0 < q := (F.prime_order d).pos
  have : NeZero q := ⟨(F.prime_order d).ne_zero⟩
  set mVal := (q + ofBits rWord % q - ofBits roOut % q) % q
  have hmZ : (mVal : ZMod q) = (ofBits rWord : ZMod q) - (ofBits roOut : ZMod q) := by
    simpa only [mVal, Nat.add_comm q, ZMod.natCast_mod] using
      ZMod.natCast_add_sub_mod_eq_sub q (ofBits rWord % q) (ofBits roOut)
  have hmLt : mVal < q := Nat.mod_lt _ hq
  constructor
  · intro h
    simp only [nrRecoverMsg] at h
    split_ifs at h with hlt
    · simp only [Option.some.injEq] at h
      subst h
      refine ⟨Cslib.BitString.length_lowBits msgWidth mVal, ?_⟩
      rw [← hmZ, ofBits_lowBits hlt]
  · rintro ⟨hlen, heq⟩
    have hmsgLt : ofBits msg < 2 ^ msgWidth := hlen ▸ ofBits_lt_two_pow msg
    have hmsgQ : ofBits msg < q := hmsgLt.trans_le hmw
    have hvalEq : mVal = ofBits msg := by
      have hcast := congrArg ZMod.val (hmZ.trans heq)
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hmLt,
        Nat.mod_eq_of_lt hmsgQ] at hcast
    have hlt : mVal < 2 ^ msgWidth := hvalEq ▸ hmsgLt
    simp only [nrRecoverMsg, show (F.order d + ofBits rWord % F.order d -
        ofBits roOut % F.order d) % F.order d = mVal from rfl, hlt, ↓reduceIte,
      Option.some.injEq]
    rw [hvalEq, ofBits_eq_lsbValue, ← hlen]
    exact Cslib.BitString.lowBits_lsbValue msg

/-- Forward implication of `nrRecoverMsg_eq_some_iff` without any upper bound on `2 ^ msgWidth`. -/
theorem eq_of_nrRecoverMsg_eq_some (d : F.Desc) (msgWidth : ℕ)
    {msg rWord roOut : List Bool}
    (h : F.nrRecoverMsg (d, msgWidth, rWord, roOut) = some msg) :
    msg.length = msgWidth ∧
      (ofBits rWord : ZMod (F.order d)) - (ofBits roOut : ZMod (F.order d)) =
        (ofBits msg : ZMod (F.order d)) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  simp only [nrRecoverMsg] at h
  split_ifs at h with hlt
  · simp only [Option.some.injEq] at h
    subst h
    refine ⟨Cslib.BitString.length_lowBits msgWidth _, ?_⟩
    rw [ofBits_lowBits hlt, Nat.add_comm (F.order d), ZMod.natCast_add_sub_mod_eq_sub,
      ZMod.natCast_mod]

/-- Forward implication of `nrSigVerifyBits = true`. -/
theorem eq_of_nrSigVerifyBits_eq_true (d : F.Desc) (msgWidth : ℕ)
    {msg rWord roOut : List Bool}
    (h : F.nrSigVerifyBits (d, msgWidth, msg, rWord, roOut) = true) :
    msg.length = msgWidth ∧
      (ofBits rWord : ZMod (F.order d)) - (ofBits roOut : ZMod (F.order d)) =
        (ofBits msg : ZMod (F.order d)) :=
  F.eq_of_nrRecoverMsg_eq_some d msgWidth (by simpa [nrSigVerifyBits] using h)

/-! ### Native `FunctionOracleComp` signing, recovery, and verification -/

/-- Native sampled Nyberg–Rueppel signing: if `msg` has length `msgWidth`, sample an exponent `k`,
query the random oracle at `encode (k • g)`, read `width` bits, and emit the framed signature pair
`(r.bits, s.bits)`; otherwise return the dummy framed pair without touching the oracle. -/
noncomputable def nrROMSign (n : ℕ) (d : F.Desc) (width msgWidth : ℕ) (sk msg : List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  if msg.length == msgWidth then do
    let k ← ProbOracleComp.sample (F.sampleExp n d)
    let nonce := (k % F.order d).bits
    let K := F.schnorrCommitBits (d, nonce)
    let c ← List.take width <$> ProbOracleComp.query ((), K)
    return encProd encBits encBits (F.nrSignCoins (d, sk, msg, nonce, c))
  else
    return encProd encBits encBits ([], [])

/-- Native Nyberg–Rueppel message recovery from `(pk, sig)`: decode `(rWord, sWord)`, recover the
commitment `K = s • g + r • pk`, query the random oracle at `K`, and decode `r - c` if below
`2 ^ msgWidth`. -/
def nrROMRecover (d : F.Desc) (width msgWidth : ℕ) (pk sig : List Bool) :
    FunctionOracleComp Unit (Option (List Bool)) := do
  let rs := (Decoder.bits.pair Decoder.bits).decode sig
  let K := F.nrRecoverCommitBits (d, pk, rs.1, rs.2)
  let c ← List.take width <$> ProbOracleComp.query ((), K)
  return F.nrRecoverMsg (d, msgWidth, rs.1, c)

/-- Native Nyberg–Rueppel verification: check whether `nrROMRecover` returns `some msg`. -/
def nrROMVerify (d : F.Desc) (width msgWidth : ℕ) (pk msg sig : List Bool) :
    FunctionOracleComp Unit Bool :=
  (· == some msg) <$> F.nrROMRecover d width msgWidth pk sig

/-- The actual Nyberg–Rueppel signer is uniformly strict oracle-PPT. -/
theorem isOraclePPTOn_nrROMSign :
    IsOraclePPTOn
      (encProd encUnary (encProd F.encDesc (encProd encUnary encNRUnaryBitsPair))) encBits
      (fun p : ℕ × F.Desc × ℕ × ℕ × List Bool × List Bool =>
        F.nrROMSign p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  ppt [PrimeOrderGroupFamily.nrROMSign]

/-- The native Nyberg–Rueppel message-recovery algorithm is uniformly strict oracle-PPT. -/
theorem isOraclePPTOn_nrROMRecover :
    IsOraclePPTOn
      (encProd F.encDesc (encProd encUnary encNRUnaryBitsPair))
      (encSilentOption encBits)
      (fun p : F.Desc × ℕ × ℕ × List Bool × List Bool =>
        F.nrROMRecover p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  have := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  ppt [PrimeOrderGroupFamily.nrROMRecover]

/-- The native Nyberg–Rueppel verifier is uniformly strict oracle-PPT. -/
theorem isOraclePPTOn_nrROMVerify :
    IsOraclePPTOn
      (encProd F.encDesc (encProd encUnary (encProd encUnary encNRBitsTriple))) encBool
      (fun p : F.Desc × ℕ × ℕ × List Bool × List Bool × List Bool =>
        F.nrROMVerify p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  have := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  ppt [PrimeOrderGroupFamily.nrROMVerify, PrimeOrderGroupFamily.nrROMRecover]

/-! ### ROM signature scheme models and completeness -/

/-- The concrete word interface for Nyberg–Rueppel signatures with explicit key and scalar-nonce
laws. Verification runs `nrSigVerifyBits` on total pair decoding `(Decoder.bits.pair Decoder.bits)`
and queries `nrRecoverCommitBits (d, pk, r, s)`. -/
noncomputable def nrEncodedROMScheme (d : F.Desc) (width msgWidth : ℕ)
    (keyLaw : PMF (List Bool × List Bool)) (nonceLaw : PMF (ZMod (F.order d))) :
    Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (BitString width) where
  keyGen := keyLaw
  SignCoins := ZMod (F.order d)
  signCoins _ _ := nonceLaw
  sign sk msg k :=
    if msg.length == msgWidth then
      (fun c => encProd encBits encBits
        (F.nrSignCoins (d, sk, msg, F.encScalar d k, List.ofFn c))) <$>
        query (F.schnorrCommitBits (d, F.encScalar d k))
    else pure (encProd encBits encBits ([], []))
  verify pk msg sig :=
    let rs := (Decoder.bits.pair Decoder.bits).decode sig
    (fun c => F.nrSigVerifyBits (d, msgWidth, msg, rs.1, List.ofFn c)) <$>
      query (F.nrRecoverCommitBits (d, pk, rs.1, rs.2))

/-- **The native Nyberg–Rueppel signature scheme in the random-oracle model**: keys come from
`schnorrSigKeyGen` and nonces from `sampleExp`. -/
noncomputable def nrNativeROMScheme (n : ℕ) (d : F.Desc) (width msgWidth : ℕ) :
    Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (BitString width) :=
  F.nrEncodedROMScheme d width msgWidth (ProbComp.eval (F.schnorrSigKeyGen n d))
    ((ProbComp.eval (F.sampleExp n d)).map Nat.cast)

/-- The native signer realizes `nrEncodedROMScheme` (and in particular `nrNativeROMScheme`) with
the actual scalar-nonce law, retaining arbitrary external state under any typed-width hash
handler. -/
theorem runWith_nrROMSign_encoded (d : F.Desc) {width : ℕ} (msgWidth : ℕ)
    (keyLaw : PMF (List Bool × List Bool)) (n : ℕ) (sk msg : List Bool)
    {Store : Type} (reply : List Bool → StateT Store PMF (BitString width)) (state : Store) :
    ProbOracleComp.runWith
      (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
      (F.nrROMSign n d width msgWidth sk msg) state =
      ((F.nrEncodedROMScheme d width msgWidth keyLaw
        ((ProbComp.eval (F.sampleExp n d)).map Nat.cast)).signCoins sk msg).bind
          fun k => OracleComp.runWith reply
            ((F.nrEncodedROMScheme d width msgWidth keyLaw
              ((ProbComp.eval (F.sampleExp n d)).map Nat.cast)).sign sk msg k)
            state := by
  unfold nrROMSign nrEncodedROMScheme
  dsimp only
  by_cases hm : (msg.length == msgWidth) = true
  · simp only [hm, ite_true, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      PMF.bind_map]
    congr 1 with k : 1
    have hnonce : (k % F.order d).bits = F.encScalar d (k : ZMod (F.order d)) := by
      simp only [encScalar, Function.Embedding.coeFn_mk, encNat_apply, ZMod.val_natCast]
    simp only [Function.comp_def, hnonce, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.bind_map, PMF.map_comp,
      OracleComp.runWith_map, OracleComp.runWith_query]
    congr 1 with answer : 1
    rcases answer with ⟨c, st⟩
    have hc : (List.ofFn c).take width = List.ofFn c := List.take_of_length_le (by simp)
    simp [hc, Prod.map_apply]
  · simp only [hm, Bool.false_eq_true, ite_false, ProbOracleComp.runWith_pure,
      OracleComp.runWith_pure, PMF.bind_const]

/-- The native message-recovery algorithm realizes the encoded recovery query for every outer
signature word and every starting state under any typed-width hash handler. -/
theorem runWith_nrROMRecover_encoded (d : F.Desc) {width : ℕ} (msgWidth : ℕ)
    (pk sig : List Bool) {Store : Type}
    (reply : List Bool → StateT Store PMF (BitString width)) (state : Store) :
    ProbOracleComp.runWith
      (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
      (F.nrROMRecover d width msgWidth pk sig) state =
      let rs := (Decoder.bits.pair Decoder.bits).decode sig
      OracleComp.runWith reply
        ((fun c => F.nrRecoverMsg (d, msgWidth, rs.1, List.ofFn c)) <$>
          query (F.nrRecoverCommitBits (d, pk, rs.1, rs.2))) state := by
  simp only [nrROMRecover, Function.comp_def, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    PMF.bind_map, PMF.map_comp, OracleComp.runWith_map, OracleComp.runWith_query]
  congr 1 with answer : 1
  rcases answer with ⟨c, st⟩
  have hc : (List.ofFn c).take width = List.ofFn c := List.take_of_length_le (by simp)
  simp [hc, Prod.map_apply]

/-- The native verifier realizes `nrEncodedROMScheme` (and in particular `nrNativeROMScheme`) for
every outer signature word and every starting state under any typed-width hash handler. -/
theorem runWith_nrROMVerify_encoded (d : F.Desc) {width : ℕ} (msgWidth : ℕ)
    (keyLaw : PMF (List Bool × List Bool)) (nonceLaw : PMF (ZMod (F.order d)))
    (pk msg sig : List Bool) {Store : Type}
    (reply : List Bool → StateT Store PMF (BitString width)) (state : Store) :
    ProbOracleComp.runWith
      (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
      (F.nrROMVerify d width msgWidth pk msg sig) state =
      OracleComp.runWith reply
        ((F.nrEncodedROMScheme d width msgWidth keyLaw nonceLaw).verify pk msg sig) state := by
  rw [nrROMVerify, ProbOracleComp.runWith_map, F.runWith_nrROMRecover_encoded d msgWidth pk sig
    reply state]
  simp only [nrEncodedROMScheme, nrSigVerifyBits, OracleComp.runWith_map, PMF.map_comp]
  rfl

/-- Ideal word Nyberg–Rueppel scheme with group-carrier public keys and uniform keys and nonces. -/
noncomputable def nrWordROMScheme (d : F.Desc) (width msgWidth : ℕ) :
    Scheme (F.Carrier d) (ZMod (F.order d) × F.Carrier d) (List Bool)
      (List Bool × List Bool) (List Bool) (BitString width) where
  keyGen := (schnorrKeyGen (F.generator d)).map fun p => (p.2, p)
  SignCoins := ZMod (F.order d)
  signCoins _ _ := PMF.uniformOfFintype (ZMod (F.order d))
  sign sk msg k :=
    if msg.length == msgWidth then
      (fun c => F.nrSignCoins (d, F.encScalar d sk.1, msg, F.encScalar d k, List.ofFn c)) <$>
        query (F.encode d (k • F.generator d))
    else pure ([], [])
  verify u msg sig :=
    (fun c => F.nrSigVerifyBits (d, msgWidth, msg, sig.1, List.ofFn c)) <$>
      query (F.nrRecoverCommitBits (d, F.encode d u, sig.1, sig.2))

/-- Under a shared lazy random oracle, signing an admissible `msgWidth`-bit message and recovering
from the resulting signature yields `some msg` from any starting cache. -/
theorem nrWordROMScheme_recover_of_sign (d : F.Desc) {width msgWidth : ℕ}
    (hmw : 2 ^ msgWidth ≤ F.order d)
    (x k : ZMod (F.order d)) (msg : List Bool) (hmsg : msg.length = msgWidth)
    (cache : List (List Bool × BitString width))
    {rWord sWord : List Bool} {sigCache : List (List Bool × BitString width)}
    (hsigned : ((rWord, sWord), sigCache) ∈ ((interpret (oracle (BitString width))
      ((F.nrWordROMScheme d width msgWidth).sign (x, x • F.generator d) msg k)).run
        cache).support)
    {recOut : Option (List Bool) × List (List Bool × BitString width)}
    (hrec : recOut ∈ ((interpret (oracle (BitString width))
      ((fun c => F.nrRecoverMsg (d, msgWidth, rWord, List.ofFn c)) <$>
        query (F.nrRecoverCommitBits (d, F.encode d (x • F.generator d),
          rWord, sWord)))).run sigCache).support) :
    recOut.1 = some msg := by
  have hm : msg.length == msgWidth := beq_iff_eq.mpr hmsg
  simp only [nrWordROMScheme, hm, ite_true, interp_norm, StateT.run_map, pmf_norm,
    nrSignCoins_encScalar] at hsigned
  rw [PMF.mem_support_map_iff] at hsigned
  obtain ⟨⟨c, cache'⟩, hc, hsigned⟩ := hsigned
  dsimp only [oracle, StateT.run] at hc
  have hlu :=
    (@RandomOracle.mem_support_memoize_lookup _ _ instBEqOfDecidableEq _ _ _ _ _ _ hc).1
  rcases Prod.mk.inj hsigned with ⟨hrs, rfl⟩
  rcases Prod.mk.inj hrs with ⟨rfl, rfl⟩
  have hpt : F.nrRecoverCommitBits (d, F.encode d (x • F.generator d),
      F.encScalar d ((ofBits msg : ZMod (F.order d)) + (ofBits (List.ofFn c) : ZMod (F.order d))),
      F.encScalar d (k - ((ofBits msg : ZMod (F.order d)) +
        (ofBits (List.ofFn c) : ZMod (F.order d))) * x)) =
      F.encode d (k • F.generator d) := by
    simp [nrRecoverCommitBits_encode, encScalar, ofBits_bits, smul_smul, ← add_smul]
  rw [hpt] at hrec
  simp only [interp_norm, StateT.run_map, PMF.monad_map_eq_map] at hrec
  rw [run_oracle_of_lookup_eq_some hlu, PMF.pure_map, PMF.mem_support_pure_iff] at hrec
  rw [hrec]
  exact (F.nrRecoverMsg_eq_some_iff d hmw msg _ (List.ofFn c)).mpr
    ⟨hmsg, by simp [encScalar, ofBits_bits]⟩

/-- Honest Nyberg–Rueppel signatures on `msgWidth`-bit messages verify with probability `1` under
the shared lazy random oracle whenever `2 ^ msgWidth ≤ F.order d`. -/
theorem nrWordROMScheme_correctOn (d : F.Desc) {width msgWidth : ℕ}
    (hmw : 2 ^ msgWidth ≤ F.order d) :
    (F.nrWordROMScheme d width msgWidth).CorrectOn (fun msg => msg.length = msgWidth) := by
  rintro ⟨u, ⟨x, u'⟩⟩ hkey msg hmsg k _ cache ⟨⟨rWord, sWord⟩, sigCache⟩ hsigned verified hverified
  simp only [nrWordROMScheme, schnorrKeyGen, PMF.map_comp, PMF.mem_support_map_iff] at hkey
  obtain ⟨α, -, hkey⟩ := hkey
  rcases Prod.mk.inj hkey with ⟨rfl, hx⟩
  rcases Prod.mk.inj hx with ⟨rfl, rfl⟩
  simp only [nrWordROMScheme, nrSigVerifyBits, interp_norm, StateT.run_map, pmf_norm,
    PMF.mem_support_map_iff] at hverified
  obtain ⟨⟨c, cache'⟩, hc, rfl⟩ := hverified
  have hrm := F.nrWordROMScheme_recover_of_sign d hmw α k msg hmsg cache hsigned
    (recOut := (F.nrRecoverMsg (d, msgWidth, rWord, List.ofFn c), cache'))
    (by
      simpa only [interp_norm, StateT.run_map, pmf_norm, PMF.mem_support_map_iff] using
        ⟨⟨c, cache'⟩, hc, rfl⟩)
  dsimp only at hrm
  simp [hrm]

/-! ### Representation adapter and statistical transport -/

private theorem nrEncodedROMScheme_keyGen_ideal (d : F.Desc) (width msgWidth : ℕ)
    (nonceLaw : PMF (ZMod (F.order d))) :
    (F.nrEncodedROMScheme d width msgWidth (F.schnorrIdealKeyGen d) nonceLaw).keyGen =
      ((F.nrWordROMScheme d width msgWidth).keyGen).map
        (fun (pk, sk, _) => (F.encode d pk, F.encScalar d sk)) := by
  simp only [nrEncodedROMScheme, schnorrIdealKeyGen, nrWordROMScheme, schnorrKeyGen, PMF.map_comp]
  rfl

private theorem runWith_nrEncodedROMScheme_sign_ideal (d : F.Desc) (width msgWidth : ℕ)
    (keyLaw : PMF (List Bool × List Bool)) (x : ZMod (F.order d)) (u : F.Carrier d)
    {Store : Type} (reply : List Bool → StateT Store PMF (BitString width))
    (msg : List Bool) (state : Store) :
    ((F.nrEncodedROMScheme d width msgWidth keyLaw
        (PMF.uniformOfFintype (ZMod (F.order d)))).signCoins
      (F.encScalar d x) msg).bind (fun k => runWith reply
        ((F.nrEncodedROMScheme d width msgWidth keyLaw
          (PMF.uniformOfFintype (ZMod (F.order d)))).sign
          (F.encScalar d x) msg k) state) =
      (((F.nrWordROMScheme d width msgWidth).signCoins (x, u) msg).bind fun coins =>
        runWith reply ((F.nrWordROMScheme d width msgWidth).sign (x, u) msg coins) state).map
          (Prod.map (encProd encBits encBits) id) := by
  change (PMF.uniformOfFintype (ZMod (F.order d))).bind _ = _
  simp only [nrEncodedROMScheme, nrWordROMScheme, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun k _ => ?_
  by_cases hm : msg.length = msgWidth
  · have hq : (msg.length == msgWidth) = true := beq_iff_eq.mpr hm
    simp only [hq, ↓reduceIte, schnorrCommitBits_encScalar, runWith_map, PMF.map_comp,
      Function.comp_def]
    rfl
  · have hq : (msg.length == msgWidth) = false := beq_false_of_ne hm
    simp [hq, runWith_pure]

private theorem runWith_nrDecodedForger (d : F.Desc) (width msgWidth : ℕ)
    (keyLaw : PMF (List Bool × List Bool))
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString width))
    (x : ZMod (F.order d)) (u pk : F.Carrier d) (coins : A.Coins)
    (state : List (List Bool × BitString width) × List (List Bool)) :
    runWith (handler (F.nrWordROMScheme d width msgWidth) (x, u))
      ((F.schnorrDecodedForger d A).forge pk coins) state =
      (runWith (handler (F.nrEncodedROMScheme d width msgWidth keyLaw
        (PMF.uniformOfFintype (ZMod (F.order d)))) (F.encScalar d x))
        (A.forge (F.encode d pk) coins) state).map
          (Prod.map (Prod.map id (Decoder.bits.pair Decoder.bits).decode) id) := by
  unfold schnorrDecodedForger
  rw [runWith_map]
  congr 1
  rw [← OracleComp.substitute_eq_interpret, OracleComp.runWith_substitute]
  congr 2 with q : 1
  cases q with
  | inl msg =>
    funext st
    change ((encProd encBits encBits <$>
      handler (F.nrWordROMScheme d width msgWidth) (x, u) (Sum.inl msg)).run st) = _
    rw [StateT.run_map]
    simpa only [pmf_norm, StateT.run, handler, PMF.map, Prod.map, id_eq,
      OracleComp.runWith_eq_run_interpret] using
      congrArg (PMF.map fun out => (out.1, (out.2, msg :: st.2)))
        (F.runWith_nrEncodedROMScheme_sign_ideal d width msgWidth keyLaw x u
          (oracle (BitString width)) msg st.1).symm
  | inr word => simp [sumHandler, handler]

/-- Exact equality of the ideal EUF-CMA games after changing key and signature representations. -/
theorem eufCmaGame_nrEncodedROMScheme_eq (d : F.Desc) (width msgWidth : ℕ)
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString width)) :
    eufCmaGame (F.nrEncodedROMScheme d width msgWidth (F.schnorrIdealKeyGen d)
      (PMF.uniformOfFintype (ZMod (F.order d)))) A =
      eufCmaGame (F.nrWordROMScheme d width msgWidth) (F.schnorrDecodedForger d A) := by
  unfold eufCmaGame
  rw [F.nrEncodedROMScheme_keyGen_ideal d width msgWidth]
  simp only [PMF.monad_bind_eq_bind, PMF.bind_map]
  apply PMF.bind_congr_on_support
  intro keys _
  apply PMF.bind_congr_on_support
  intro coins _
  rw [← OracleComp.runWith_eq_run_interpret
    (handler (F.nrEncodedROMScheme d width msgWidth (F.schnorrIdealKeyGen d)
      (PMF.uniformOfFintype (ZMod (F.order d)))) (F.encScalar d keys.2.1))
    (A.forge (F.encode d keys.1) coins) ([], [])]
  rw [← OracleComp.runWith_eq_run_interpret
    (handler (F.nrWordROMScheme d width msgWidth) keys.2)
    ((F.schnorrDecodedForger d A).forge keys.1 coins) ([], [])]
  rw [F.runWith_nrDecodedForger d width msgWidth (F.schnorrIdealKeyGen d) A
    keys.2.1 keys.2.2 keys.1 coins ([], []), PMF.bind_map]
  apply PMF.bind_congr_on_support
  intro out _
  rfl

/-- Adaptive signing pays one sampler error per signing request, retaining all output and state. -/
theorem closeTo_runWith_nrEncodedROMScheme (d : F.Desc) (n width msgWidth : ℕ)
    (keyLaw : PMF (List Bool × List Bool)) (sk : List Bool) {α : Type}
    (program : OracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) (BitString width)) α)
    {Qs : ℕ} (h : IsCostBounded signingCost program Qs)
    (state : List (List Bool × BitString width) × List (List Bool)) :
    CloseTo
      (runWith (handler (F.nrEncodedROMScheme d width msgWidth keyLaw
        ((ProbComp.eval (F.sampleExp n d)).map Nat.cast)) sk) program state)
      (runWith (handler (F.nrEncodedROMScheme d width msgWidth keyLaw
        (PMF.uniformOfFintype (ZMod (F.order d)))) sk) program state)
      (Qs * (1 / 2 ^ n : ℝ≥0)) := by
  apply h.closeTo_runWith
  intro q state
  cases q with
  | inl msg =>
    simpa only [signingCost, Nat.cast_one, one_mul, handler, nrEncodedROMScheme,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      OracleComp.runWith_eq_run_interpret] using
      (F.closeTo_uniform_sampleExp n d).symm.bind_left (fun r => do
        let signed ← runWith (oracle (BitString width))
          ((F.nrEncodedROMScheme d width msgWidth keyLaw
            (PMF.uniformOfFintype (ZMod (F.order d)))).sign sk msg r) state.1
        return (signed.1, (signed.2, msg :: state.2)))
  | inr word =>
    simpa only [signingCost, Nat.cast_zero, zero_mul, handler] using
      CloseTo.refl (handler (F.nrEncodedROMScheme d width msgWidth keyLaw
        (PMF.uniformOfFintype (ZMod (F.order d)))) sk (Sum.inr word) state)

/-- The actual key and nonce distributions of `nrNativeROMScheme` cost at most `(Qs + 1) / 2^n`
compared to the ideal `nrWordROMScheme` EUF-CMA game. -/
theorem closeTo_eufCmaGame_nrNativeROMScheme (d : F.Desc) (n width msgWidth : ℕ)
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString width))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    CloseTo (eufCmaGame (F.nrNativeROMScheme n d width msgWidth) A)
      (eufCmaGame (F.nrWordROMScheme d width msgWidth) (F.schnorrDecodedForger d A))
      ((Qs + 1 : ℕ) * (1 / 2 ^ n : ℝ≥0)) := by
  unfold nrNativeROMScheme
  rw [← F.eufCmaGame_nrEncodedROMScheme_eq d width msgWidth A]
  have hhandler (sk : List Bool) :
      handler (F.nrEncodedROMScheme d width msgWidth (ProbComp.eval (F.schnorrSigKeyGen n d))
        ((ProbComp.eval (F.sampleExp n d)).map Nat.cast)) sk =
      handler (F.nrEncodedROMScheme d width msgWidth (F.schnorrIdealKeyGen d)
        ((ProbComp.eval (F.sampleExp n d)).map Nat.cast)) sk :=
    funext fun q => funext fun _ => by cases q <;> rfl
  unfold eufCmaGame
  simp only [PMF.monad_bind_eq_bind, hhandler,
    List.contains_beq_congr instBEqOfDecidableEq List.instBEq]
  simpa only [nrEncodedROMScheme, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm,
    OracleComp.runWith_eq_run_interpret] using
    (F.closeTo_schnorrSigKeyGen n d).symm.bind (δ := Qs * (1 / 2 ^ n : ℝ≥0)) fun keys _ =>
      CloseTo.bind_right A.coins fun coins _ =>
        (F.closeTo_runWith_nrEncodedROMScheme d n width msgWidth (F.schnorrIdealKeyGen d) keys.2
          (A.forge keys.1 coins) (hA keys.1 coins).1 ([], [])).bind_left fun forged => do
            let verified ← runWith (oracle (BitString width))
              ((F.nrEncodedROMScheme d width msgWidth (F.schnorrIdealKeyGen d)
                (PMF.uniformOfFintype (ZMod (F.order d)))).verify
                  keys.1 forged.1.1 forged.1.2) forged.2.1
            return verified.1 && !(forged.2.2.contains forged.1.1)

/-- Native EUF-CMA forger transport: extract one saved-coin replay machine, polynomial budget
`savedCoinBudget c e keyC keyD n`, and statistical bound `(budget + 1) / 2 ^ n` to
`nrWordROMScheme`. -/
theorem exists_closeTo_wordEufCmaGame_nrNativeROMScheme
    (description : ℕ → F.Desc)
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    (width msgWidth : ℕ → ℕ)
    {program : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hprogram : IsOraclePPT (encProd encBits encBits) program) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ),
      IsOraclePPTOn encReplayInput (encProd encBits encBits)
        (savedWordReplay machine (fun op word => ProbOracleComp.query (op, word))
          c e keyC keyD) ∧
      ∀ n,
        let A := savedCoinForger machine (encBitString (width n)) c e keyC keyD n
        let budget := savedCoinBudget c e keyC keyD n
        A.CallBounded budget budget ∧
        CloseTo
          (wordEufCmaGame (encBitString (width n))
            (F.nrNativeROMScheme n (description n) (width n) (msgWidth n)) (program n))
          (eufCmaGame (F.nrWordROMScheme (description n) (width n) (msgWidth n))
            (F.schnorrDecodedForger (description n) A))
          ((budget + 1 : ℕ) * (1 / 2 ^ n : ℝ≥0)) := by
  obtain ⟨genC, genD, hgenLength⟩ := F.isPPTOn_schnorrSigKeyGen.length_le
  obtain ⟨keyC, keyD, hinputBound⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded fun n =>
        genC * ((encProd encUnary F.encDesc (n, description n)).length + 1) ^ genD by
      simp only [length_encProd, encUnary_apply, List.length_replicate]; fun_prop)
  obtain ⟨k, Control, hfinite, machine, c, e, hefficient, hgame⟩ :=
    exists_eufCmaGame_savedCoinForger (gen := fun n => F.schnorrSigKeyGen n (description n))
      (program := program)
      (fun n keys hkeys => (length_le_encProd_left encBits encBits keys).trans
        ((hgenLength (n, description n) keys hkeys).trans (hinputBound n))) hprogram
  refine ⟨k, Control, hfinite, machine, c, e, keyC, keyD, hefficient, fun n => ?_⟩
  obtain ⟨hbudget, heq⟩ := hgame n (BitString (width n)) (encBitString (width n))
    (F.nrNativeROMScheme n (description n) (width n) (msgWidth n)) rfl
  exact ⟨hbudget, heq ▸ F.closeTo_eufCmaGame_nrNativeROMScheme (description n) n (width n)
    (msgWidth n) _ hbudget⟩

end Cslib.Crypto.PrimeOrderGroupFamily
