/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Crypto.Protocols.BellareMicaliOT
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
public import CslibFrontier.Probability.BitString
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.CloseTo -- shake: keep
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-level Chou–Orlandi oblivious transfer in the random-oracle model

This module defines the word-level algorithms, polynomial-time efficiency certificates,
completeness, and unconditional/statistical receiver privacy for the 1-out-of-2 Chou–Orlandi
oblivious transfer protocol [ChouOrlandi2015] over a `DecodablePrimeOrderGroupFamily` `F` in the
random-oracle model, reusing `PrimeOrderGroupFamily.wordSub` for group subtraction.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.COKeyPair`,
  `Cslib.Crypto.PrimeOrderGroupFamily.COReceiverState`,
  `Cslib.Crypto.PrimeOrderGroupFamily.COCiphertextPair`: word-level wire records and
  `enc_structure` encodings for Chou–Orlandi keys, receiver states, and ciphertext pairs.
* `Cslib.Crypto.PrimeOrderGroupFamily.COReceiverIn`,
  `Cslib.Crypto.PrimeOrderGroupFamily.COSenderEncIn`,
  `Cslib.Crypto.PrimeOrderGroupFamily.COReceiverDecIn`: structured algorithm inputs with
  `enc_structure` encodings.
* `Cslib.Crypto.PrimeOrderGroupFamily.coSetupProb`: uniform strict-PPT sender setup sampling
  `a ← F.sampleExp n d` and outputting `(encode (a • g), encNat a)`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coReceiverProb`: uniform strict-PPT receiver first
  message, returning `none` when `F.isElem (d, pkWord) = false` and `some ⟨c • pk + k • g, k • pk⟩`
  when `pkWord` encodes a group element.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coSenderEncOracle`: uniform strict oracle-PPT sender
  encryption against a random oracle `H : List Bool → List Bool`, returning `none` when
  `F.isElem (d, msgWord) = false`.
* `Cslib.Crypto.PrimeOrderGroupFamily.coReceiverDecOracle`: uniform strict oracle-PPT receiver
  decryption querying the random oracle at `recvKey`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coLazyROHandler`: lazy random-oracle handler over
  `Unit` queries sampling `msgLen` fresh bits on cache misses.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_coSetupProb`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPTOn_coReceiverProb`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isOraclePPTOn_coSenderEncOracle`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isOraclePPTOn_coReceiverDecOracle`: uniform strict
  (oracle-)PPT certificates.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coOT_complete_stateless`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coOT_complete_lazyRO`: exact shared-ROM completeness
  on messages of length `msgLen`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.closeTo_coReceiverProb_message`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.advantage_coReceiverProb_le`:
  unconditional/statistical receiver privacy against every sender message `pkWord` (valid or
  malformed), with statistical distance / advantage at most `2 / 2 ^ n` between `c = false` and
  `c = true` (and exact `0` whenever `pkWord` is invalid).

## Scope

The construction is inspired by [ChouOrlandi2015]; the primary paper PDF was not consulted at
source (bibliographic metadata only), so the definitions and theorems here and in `Security.lean`
are standalone word-level random-oracle results rather than cited-paper locator claims.
`coSenderEncOracle` hashes the Diffie–Hellman key `k_i` alone rather than domain-separated
`(A, B, k_i)`. The companion sender-privacy definition (`COSenderPrivacy` in `Security.lean`)
models single-instance static non-UC sender privacy where the malicious receiver outputs a single
`Bool` without auxiliary input `z` or a post-execution distinguisher seeing `(m₀, m₁)` jointly
with the receiver's output.

## References

* [ChouOrlandi2015] T. Chou and C. Orlandi, *The Simplest Protocol for Oblivious Transfer*,
  LATINCRYPT 2015.
* `CslibFrontier/Crypto/Protocols/BellareMicaliOT.lean`: algebraic identities
  (`coReceiverMsg`, `coSenderKey`, `coEnc`, `coDec`) and exact-uniform receiver privacy
  (`map_coReceiverMsg`).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM Protocols.BellareMicaliOT
open scoped NNReal ENNReal

namespace PrimeOrderGroupFamily

/-- A Chou–Orlandi sender key pair `(A = encode (a • g), encNat a)`. -/
structure COKeyPair where
  /-- Encoded public group element `A`. -/
  publicKey : List Bool
  /-- Binary-encoded secret scalar `a`. -/
  secretKey : List Bool

/-- Encoding of `COKeyPair`: `publicKey` as `encBits` followed by `secretKey`. -/
enc_structure encCOKeyPair : COKeyPair where
  publicKey : encBits, secretKey : encBits

/-- A Chou–Orlandi receiver state `(B, k • A)` produced in the first round. -/
structure COReceiverState where
  /-- Encoded receiver message `B = c • A + k • g`. -/
  message : List Bool
  /-- Encoded shared Diffie–Hellman element `k • A`. -/
  key : List Bool

/-- Encoding of `COReceiverState`: `message` as `encBits` followed by `key`. -/
enc_structure encCOReceiverState : COReceiverState where
  message : encBits, key : encBits

/-- A pair of Chou–Orlandi ciphertexts `(ct₀, ct₁)`. -/
structure COCiphertextPair where
  /-- Ciphertext encrypting `m₀`. -/
  ct0 : List Bool
  /-- Ciphertext encrypting `m₁`. -/
  ct1 : List Bool

/-- Encoding of `COCiphertextPair`: `ct0` as `encBits` followed by `ct1`. -/
enc_structure encCOCiphertextPair : COCiphertextPair where
  ct0 : encBits, ct1 : encBits

/-- Input record `(1ⁿ, d, c, pkWord)` for `coReceiverProb`. -/
structure COReceiverIn (F : PrimeOrderGroupFamily) where
  /-- Unary security parameter `n`. -/
  secParam : ℕ
  /-- Group description `d`. -/
  desc : F.Desc
  /-- Receiver choice bit `c`. -/
  choice : Bool
  /-- Candidate sender public-key word `pkWord`. -/
  publicKey : List Bool

/-- Canonical encoding for `COReceiverIn`. -/
enc_structure encCOReceiverIn (F : PrimeOrderGroupFamily) : COReceiverIn F where
  secParam : encUnary,
  desc : (F.encDesc),
  choice : encBool,
  publicKey : encBits

/-- Input record `(1ⁿ, d, keys, m₀, m₁, msgWord)` for `coSenderEncOracle`. -/
structure COSenderEncIn (F : PrimeOrderGroupFamily) where
  /-- Unary security parameter `n`. -/
  secParam : ℕ
  /-- Group description `d`. -/
  desc : F.Desc
  /-- Sender key pair `(A, a)`. -/
  keys : COKeyPair
  /-- First sender message `m₀`. -/
  msg0 : List Bool
  /-- Second sender message `m₁`. -/
  msg1 : List Bool
  /-- Candidate receiver message word `msgWord`. -/
  receiverMsg : List Bool

/-- Canonical encoding for `COSenderEncIn`. -/
enc_structure encCOSenderEncIn (F : PrimeOrderGroupFamily) : COSenderEncIn F where
  secParam : encUnary,
  desc : (F.encDesc),
  keys : encCOKeyPair,
  msg0 : encBits,
  msg1 : encBits,
  receiverMsg : encBits

/-- Input record `(1ⁿ, c, recvKey, ct)` for `coReceiverDecOracle`. -/
structure COReceiverDecIn where
  /-- Unary security parameter `n`. -/
  secParam : ℕ
  /-- Receiver choice bit `c`. -/
  choice : Bool
  /-- Shared receiver key word `k • A`. -/
  recvKey : List Bool
  /-- Sender ciphertext pair `(ct₀, ct₁)`. -/
  ciphertext : COCiphertextPair

/-- Canonical encoding for `COReceiverDecIn`. -/
enc_structure encCOReceiverDecIn : COReceiverDecIn where
  secParam : encUnary,
  choice : encBool,
  recvKey : encBits,
  ciphertext : encCOCiphertextPair

variable (F : PrimeOrderGroupFamily)

attribute [local program_certificate] PrimeOrderGroupFamily.isPPTOn_sampleExp

/-- Fair-coin Chou–Orlandi sender setup at security parameter `n` and group parameters `d`. -/
@[expose] noncomputable def coSetupProb (n : ℕ) (d : F.Desc) : ProbComp COKeyPair := do
  let a ← F.sampleExp n d
  return ⟨F.smul (d, a, F.encode d (F.generator d)), encNat a⟩

/-- `coSetupProb` is uniformly strict PPT. -/
theorem isPPTOn_coSetupProb :
    IsPPTOn (encProd encUnary F.encDesc) encCOKeyPair (fun p => F.coSetupProb p.1 p.2) := by
  unfold coSetupProb
  realize_ppt

/-- Word-level Chou–Orlandi receiver decryption querying a `Unit`-indexed random oracle. -/
@[expose] noncomputable def coReceiverDecOracle (msgLen : ℕ) (c : Bool) (recvKey : List Bool)
    (ct : COCiphertextPair) : FunctionOracleComp Unit (List Bool) := do
  let pad ← List.take msgLen <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), recvKey)
  return Cslib.BitString.listXor msgLen [pad, if c then ct.ct1 else ct.ct0]

/-- `coReceiverDecOracle` is uniformly strict oracle PPT whenever `msgLen` is computable in unary
polynomial time. -/
theorem isOraclePPTOn_coReceiverDecOracle {msgLen : ℕ → ℕ}
    (hlen : ComputableInPolyTime msgLen encUnary encUnary) :
    IsOraclePPTOn encCOReceiverDecIn encBits
      (fun inp => coReceiverDecOracle (msgLen inp.secParam) inp.choice inp.recvKey
        inp.ciphertext) := by
  unfold coReceiverDecOracle
  realize_ppt

end PrimeOrderGroupFamily

namespace DecodablePrimeOrderGroupFamily

open PrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

attribute [local program_certificate] PrimeOrderGroupFamily.isPPTOn_sampleExp

/-- Fair-coin Chou–Orlandi receiver first message at security parameter `n`, group parameters `d`,
choice bit `c`, and candidate sender public key `pkWord`. Rejects malformed `pkWord` (`none`) so
receiver privacy holds unconditionally against arbitrary bit strings. -/
@[expose] noncomputable def coReceiverProb (n : ℕ) (d : F.Desc) (c : Bool) (pkWord : List Bool) :
    ProbComp (Option COReceiverState) :=
  if F.isElem (d, pkWord) then do
    let k ← F.sampleExp n d
    let kG := F.smul (d, k, F.encode d (F.generator d))
    let msg := if c then F.add (d, pkWord, kG) else kG
    return some ⟨msg, F.smul (d, k, pkWord)⟩
  else return none

/-- `coReceiverProb` is uniformly strict PPT. -/
theorem isPPTOn_coReceiverProb :
    IsPPTOn (encCOReceiverIn F.toPrimeOrderGroupFamily)
      (encSilentOption encCOReceiverState)
      (fun inp => F.coReceiverProb inp.secParam inp.desc inp.choice inp.publicKey) := by
  unfold coReceiverProb
  realize_ppt

/-- Word-level Chou–Orlandi sender encryption querying a `Unit`-indexed random oracle. Rejects
malformed receiver messages `msgWord` (`none`) without querying the random oracle. -/
@[expose] noncomputable def coSenderEncOracle (msgLen : ℕ) (d : F.Desc) (keys : COKeyPair)
    (m0 m1 msgWord : List Bool) : FunctionOracleComp Unit (Option COCiphertextPair) :=
  if F.isElem (d, msgWord) then do
    let a := ofBits keys.secretKey
    let k0 := F.smul (d, a, msgWord)
    let k1 := F.smul (d, a, F.wordSub d msgWord keys.publicKey)
    let pad0 ← List.take msgLen <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), k0)
    let pad1 ← List.take msgLen <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), k1)
    return some
      ⟨Cslib.BitString.listXor msgLen [pad0, m0], Cslib.BitString.listXor msgLen [pad1, m1]⟩
  else return none

/-- `coSenderEncOracle` is uniformly strict oracle PPT whenever `msgLen` is computable in unary
polynomial time. -/
theorem isOraclePPTOn_coSenderEncOracle {msgLen : ℕ → ℕ}
    (hlen : ComputableInPolyTime msgLen encUnary encUnary) :
    IsOraclePPTOn (encCOSenderEncIn F.toPrimeOrderGroupFamily)
      (encSilentOption encCOCiphertextPair)
      (fun inp => F.coSenderEncOracle (msgLen inp.secParam) inp.desc inp.keys inp.msg0 inp.msg1
        inp.receiverMsg) := by
  unfold coSenderEncOracle
  realize_ppt

/-! ### Correspondence with `Protocols.BellareMicaliOT` -/

/-- For an honest public key `pk = encode (a • g)`, `coReceiverProb` computes
`coReceiverMsg (generator d) (a • generator d) (if c then 1 else 0) k` and `(k : ZMod q) • pk`. -/
theorem coReceiverProb_eq_map_sampleExp (n : ℕ) (d : F.Desc) (c : Bool) (a : ZMod (F.order d)) :
    ProbComp.eval (F.coReceiverProb n d c (F.encode d (a • F.generator d))) =
      (ProbComp.eval (F.sampleExp n d)).map fun k : ℕ =>
        let A := a • F.generator d
        let msg := coReceiverMsg (F.generator d) A (if c then 1 else 0) (k : ZMod (F.order d))
        some ⟨F.encode d msg, F.encode d ((k : ZMod (F.order d)) • A)⟩ := by
  have his : F.isElem (d, F.encode d (a • F.generator d)) = true := F.isElem_encode d _
  simp only [coReceiverProb, his, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
  rw [PMF.map]
  refine congrArg ((ProbComp.eval (F.sampleExp n d)).bind ·) (funext fun k => ?_)
  cases c <;> simp [coReceiverMsg, F.smul_encode, F.add_encode]

/-- For an arbitrary encoded group element `B` and sender key pair `(encode (a • g), encNat a)`,
the two keys queried by `coSenderEncOracle` are `F.encode d (coSenderKey a A B 0)` and
`F.encode d (coSenderKey a A B 1)`. -/
theorem coSenderEncOracle_keys (d : F.Desc) (a : ℕ) (B : F.Carrier d) :
    let A := (a : ZMod (F.order d)) • F.generator d
    F.smul (d, ofBits (encNat a), F.encode d B) =
        F.encode d (coSenderKey (a : ZMod (F.order d)) A B 0) ∧
      F.smul (d, ofBits (encNat a),
          F.wordSub d (F.encode d B) (F.encode d A)) =
        F.encode d (coSenderKey (a : ZMod (F.order d)) A B 1) := by
  simp [coSenderKey, F.wordSub_encode, F.smul_encode, ofBits_bits]

/-! ### Completeness and statistical receiver privacy -/

/-- Lazy random-oracle handler over `Unit` queries, caching answers in
`List (List Bool × List Bool)` and sampling `msgLen` fresh fair bits on every cache miss. -/
@[expose] noncomputable def coLazyROHandler (msgLen : ℕ) (req : Unit × List Bool)
    (cache : List (List Bool × List Bool)) :
    ProbComp (List Bool × List (List Bool × List Bool)) :=
  match cache.find? (fun entry => entry.1 == req.2) with
  | some entry => pure (entry.2, cache)
  | none => do
    let ans ← Cslib.BitString.sampleList msgLen
    pure (ans, (req.2, ans) :: cache)

private theorem eval_freeM_pure {α : Type} (a : α) :
    ProbComp.eval (PFunctor.FreeM.pure a) = PMF.pure a :=
  ProbComp.eval_pure a

private theorem coOT_complete_with {σ : Type} (msgLen n : ℕ) (d : F.Desc) (c : Bool)
    (m0 m1 : List Bool) (H : Unit × List Bool → σ → ProbComp (List Bool × σ)) (init : σ)
    (hH : ∀ k0 k1 : List Bool,
      ((ProbComp.eval (H ((), k0) init)).bind fun r0 =>
        (ProbComp.eval (H ((), k1) r0.2)).bind fun r1 =>
          (ProbComp.eval (H ((), if c then k1 else k0) r1.2)).bind fun pad =>
            PMF.pure (some (Cslib.BitString.listXor msgLen [List.take msgLen pad.1,
              if c then Cslib.BitString.listXor msgLen [List.take msgLen r1.1, m1]
              else Cslib.BitString.listXor msgLen [List.take msgLen r0.1, m0]]))) =
        PMF.pure (some (if c then m1 else m0))) :
    ProbComp.eval (do
      let keys ← F.coSetupProb n d
      let recvOpt ← F.coReceiverProb n d c keys.publicKey
      match recvOpt with
      | none => return none
      | some recv =>
        let (ctOpt, s₁) ← (ProbOracleComp.runState
          (F.coSenderEncOracle msgLen d keys m0 m1 recv.message) H).run init
        match ctOpt with
        | none => return none
        | some ct =>
          let (out, _) ← (ProbOracleComp.runState
            (coReceiverDecOracle msgLen c recv.key ct) H).run s₁
          return some out) =
      PMF.pure (some (if c then m1 else m0)) := by
  simp only [coSetupProb, coReceiverProb, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  rw [← PMF.bind_const (ProbComp.eval (F.sampleExp n d)) (PMF.pure (some (if c then m1 else m0)))]
  refine congrArg ((ProbComp.eval (F.sampleExp n d)).bind ·) (funext fun a => ?_)
  have hpk : F.encode d ((a : ZMod (F.order d)) • F.generator d) =
      F.smul (d, a, F.encode d (F.generator d)) := by
    simp [F.smul_encode]
  rw [← hpk, F.isElem_encode]
  simp only [ite_true, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  rw [← PMF.bind_const (ProbComp.eval (F.sampleExp n d)) (PMF.pure (some (if c then m1 else m0)))]
  refine congrArg ((ProbComp.eval (F.sampleExp n d)).bind ·) (funext fun k => ?_)
  set A := (a : ZMod (F.order d)) • F.generator d
  set msg := coReceiverMsg (F.generator d) A (if c then 1 else 0) (k : ZMod (F.order d))
  have hmsg : (if c then F.add (d, F.encode d A, F.smul (d, k, F.encode d (F.generator d)))
      else F.smul (d, k, F.encode d (F.generator d))) = F.encode d msg := by
    cases c <;> simp [msg, coReceiverMsg, F.smul_encode, F.add_encode]
  have hkey : F.smul (d, k, F.encode d A) = F.encode d ((k : ZMod (F.order d)) • A) := by
    simp [F.smul_encode]
  simp only [coSenderEncOracle, hmsg, F.isElem_encode, ite_true, coReceiverDecOracle,
    ProbOracleComp.runState, ProbOracleComp.query, OracleComp.sumHandler, OracleComp.interpret_bind,
    OracleComp.interpret_map, OracleComp.interpret_query, OracleComp.interpret_pure,
    hkey, encNat_apply, ofBits_bits, F.wordSub_encode]
  dsimp only [StateT.run, Bind.bind, StateT.bind, Functor.map, StateT.map, Pure.pure, StateT.pure]
  set k0 := F.smul (d, a, F.encode d msg)
  set k1 := F.smul (d, a, F.encode d (msg - A))
  have h0 : k0 = F.encode d (coSenderKey (a : ZMod (F.order d)) A msg 0) := by
    simp [k0, coSenderKey, F.smul_encode]
  have h1 : k1 = F.encode d (coSenderKey (a : ZMod (F.order d)) A msg 1) := by
    simp [k1, coSenderKey, F.smul_encode]
  have hagree : F.encode d ((k : ZMod (F.order d)) • A) = if c then k1 else k0 := by
    have heq := coSenderKey_coReceiverMsg (F.generator d) (a : ZMod (F.order d))
      (if c then (1 : ZMod (F.order d)) else 0) (k : ZMod (F.order d))
      (if c then (1 : ZMod (F.order d)) else 0)
    rw [sub_self, zero_smul, add_zero] at heq
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte] at heq ⊢
      rw [h0]
      exact congrArg (F.encode d) heq.symm
    · simp only [↓reduceIte] at heq ⊢
      rw [h1]
      exact congrArg (F.encode d) heq.symm
  rw [hagree]
  simp only [ProbComp.eval_freeMBind, eval_freeM_pure, PMF.bind_bind, PMF.pure_bind]
  cases c <;> exact hH k0 k1

/-- Running `coReceiverDecOracle` on the ciphertext returned by `coSenderEncOracle` against any
stateless random oracle `H` recovers `if c then m₁ else m₀` with probability `1`. -/
theorem coOT_complete_stateless (msgLen n : ℕ) (d : F.Desc) (c : Bool)
    (H : List Bool → List Bool) {m0 m1 : List Bool}
    (hm0 : m0.length = msgLen) (hm1 : m1.length = msgLen) :
    ProbComp.eval (do
      let keys ← F.coSetupProb n d
      let recvOpt ← F.coReceiverProb n d c keys.publicKey
      match recvOpt with
      | none => return none
      | some recv =>
        let (ctOpt, _) ← (ProbOracleComp.runState
          (F.coSenderEncOracle msgLen d keys m0 m1 recv.message)
          (fun req s => pure (H req.2, s))).run ()
        match ctOpt with
        | none => return none
        | some ct =>
          let (out, _) ← (ProbOracleComp.runState
            (coReceiverDecOracle msgLen c recv.key ct)
            (fun req s => pure (H req.2, s))).run ()
          return some out) =
      PMF.pure (some (if c then m1 else m0)) := by
  refine F.coOT_complete_with msgLen n d c m0 m1 (fun req s => pure (H req.2, s)) ()
    fun k0 k1 => ?_
  simp only [ProbComp.eval_pure, PMF.pure_bind]
  cases c
  · simp [Cslib.BitString.listXor_pair_self_left_of_length _ hm0]
  · simp [Cslib.BitString.listXor_pair_self_left_of_length _ hm1]

/-- Exact shared lazy-RO completeness: running setup, receiver, sender encryption, and receiver
decryption sequentially against one shared lazy random oracle (`coLazyROHandler msgLen`) from an
empty cache recovers `if c then m₁ else m₀` with probability `1`. -/
theorem coOT_complete_lazyRO (msgLen n : ℕ) (d : F.Desc) (c : Bool) {m0 m1 : List Bool}
    (hm0 : m0.length = msgLen) (hm1 : m1.length = msgLen) :
    ProbComp.eval (do
      let keys ← F.coSetupProb n d
      let recvOpt ← F.coReceiverProb n d c keys.publicKey
      match recvOpt with
      | none => return none
      | some recv =>
        let (ctOpt, cache) ← (ProbOracleComp.runState
          (F.coSenderEncOracle msgLen d keys m0 m1 recv.message)
          (coLazyROHandler msgLen)).run []
        match ctOpt with
        | none => return none
        | some ct =>
          let (out, _) ← (ProbOracleComp.runState
            (coReceiverDecOracle msgLen c recv.key ct)
            (coLazyROHandler msgLen)).run cache
          return some out) =
      PMF.pure (some (if c then m1 else m0)) := by
  refine F.coOT_complete_with msgLen n d c m0 m1 (coLazyROHandler msgLen) [] fun k0 k1 => ?_
  simp only [coLazyROHandler, List.find?_nil]
  dsimp only [Bind.bind, Pure.pure]
  simp only [ProbComp.eval_freeMBind, eval_freeM_pure, PMF.bind_bind, PMF.pure_bind]
  rw [← PMF.bind_const (ProbComp.eval (Cslib.BitString.sampleList msgLen))
    (PMF.pure (some (if c then m1 else m0)))]
  refine congrArg ((ProbComp.eval (Cslib.BitString.sampleList msgLen)).bind ·) (funext fun p0 => ?_)
  by_cases h01 : k0 = k1
  · cases c <;> simp [h01, Cslib.BitString.ofFn_ofList, hm0, hm1]
  · have hne : (k0 == k1) = false := beq_false_of_ne h01
    have hne' : (k1 == k0) = false := beq_false_of_ne (Ne.symm h01)
    simp only [List.find?_cons, List.find?_nil, hne]
    simp only [ProbComp.eval_freeMBind, eval_freeM_pure, PMF.bind_bind, PMF.pure_bind]
    rw [← PMF.bind_const (ProbComp.eval (Cslib.BitString.sampleList msgLen))
      (PMF.pure (some (if c then m1 else m0)))]
    refine congrArg ((ProbComp.eval (Cslib.BitString.sampleList msgLen)).bind ·)
      (funext fun p1 => ?_)
    cases c <;> simp [hne', Cslib.BitString.ofFn_ofList, hm0, hm1]

/-- **Statistical receiver privacy** against arbitrary (possibly malformed) sender messages
`pkWord`: for every `n`, `d`, and `pkWord`, the distributions of
`Option.map COReceiverState.message` under `c = false` and `c = true` are within statistical
distance `2 / 2 ^ n` (and identical when `pkWord` does not encode a group element). -/
theorem closeTo_coReceiverProb_message (n : ℕ) (d : F.Desc) (pkWord : List Bool) :
    CloseTo
      ((ProbComp.eval (F.coReceiverProb n d false pkWord)).map
        (Option.map COReceiverState.message))
      ((ProbComp.eval (F.coReceiverProb n d true pkWord)).map
        (Option.map COReceiverState.message))
      (2 / 2 ^ n : ℝ≥0∞) := by
  by_cases his : F.isElem (d, pkWord) = true
  · obtain ⟨A, _, rfl⟩ := F.exists_decode_eq_some_of_isElem his
    obtain ⟨a, rfl⟩ := F.smul_generator_surjective d A
    let target : PMF (Option (List Bool)) :=
      (PMF.uniformOfFintype (ZMod (F.order d))).map fun k => some (F.encode d (k • F.generator d))
    have hbranch (c : Bool) :
        CloseTo
          ((ProbComp.eval (F.coReceiverProb n d c (F.encode d (a • F.generator d)))).map
            (Option.map COReceiverState.message))
          target (1 / 2 ^ n : ℝ≥0∞) := by
      have hmap :
          (ProbComp.eval (F.coReceiverProb n d c (F.encode d (a • F.generator d)))).map
              (Option.map COReceiverState.message) =
            ProbComp.eval
              ((fun k : ZMod (F.order d) => some (F.encode d
                (coReceiverMsg (F.generator d) (a • F.generator d) (if c then 1 else 0) k))) <$>
                ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d)) := by
        rw [F.coReceiverProb_eq_map_sampleExp]
        simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def]
        rfl
      have hideal : target =
          (PMF.uniformOfFintype (ZMod (F.order d))).map fun k =>
            some (F.encode d
              (coReceiverMsg (F.generator d) (a • F.generator d) (if c then 1 else 0) k)) := by
        dsimp only [target]
        have hcomp :
            (PMF.uniformOfFintype (ZMod (F.order d))).map
                (fun k => some (F.encode d (k • F.generator d))) =
              ((PMF.uniformOfFintype (ZMod (F.order d))).map
                (fun k => k • F.generator d)).map (fun x => some (F.encode d x)) := by
          rw [PMF.map_comp]
          rfl
        rw [hcomp, ← map_coReceiverMsg (F.generator d) a (if c then 1 else 0), PMF.map_comp]
        rfl
      rw [hmap, hideal]
      exact (F.closeTo_map_uniform_sampleExp n d _).symm
    have htrans := (hbranch false).trans (hbranch true).symm
    simpa only [← ENNReal.add_div, one_add_one_eq_two] using htrans
  · have hisf : F.isElem (d, pkWord) = false := Bool.eq_false_of_not_eq_true his
    simp only [coReceiverProb, hisf, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]
    exact (CloseTo.refl _).mono zero_le

/-- Any distinguisher `D : Option (List Bool) → ProbComp Bool` has distinguishing advantage at most
`2 / 2 ^ n` between the receiver's first messages for `c = false` and `c = true`, for any `n`, `d`,
and arbitrary (valid or malformed) `pkWord`. -/
theorem advantage_coReceiverProb_le (n : ℕ) (d : F.Desc) (pkWord : List Bool)
    (D : Option (List Bool) → ProbComp Bool) :
    (Game.advantage
      (ProbComp.eval (do
        let r ← F.coReceiverProb n d false pkWord
        D (r.map COReceiverState.message)))
      (ProbComp.eval (do
        let r ← F.coReceiverProb n d true pkWord
        D (r.map COReceiverState.message))) : ℝ) ≤ 2 / 2 ^ n := by
  have hbind (c : Bool) :
      ProbComp.eval (do
        let r ← F.coReceiverProb n d c pkWord
        D (r.map COReceiverState.message)) =
        ((ProbComp.eval (F.coReceiverProb n d c pkWord)).map
          (Option.map COReceiverState.message)).bind (fun x => ProbComp.eval (D x)) := by
    simp [PMF.bind_map, Function.comp_def]
  rw [hbind false, hbind true]
  have hc := Game.coe_advantage_bind_le_of_closeTo (F.closeTo_coReceiverProb_message n d pkWord)
    (fun x => ProbComp.eval (D x))
  have hnn : Game.advantage
      ((ProbComp.eval (F.coReceiverProb n d false pkWord)).map
        (Option.map COReceiverState.message) |>.bind fun x => ProbComp.eval (D x))
      ((ProbComp.eval (F.coReceiverProb n d true pkWord)).map
        (Option.map COReceiverState.message) |>.bind fun x => ProbComp.eval (D x)) ≤
      (2 / 2 ^ n : ℝ≥0) := by
    rw [← ENNReal.coe_le_coe]
    simpa [ENNReal.coe_div] using hc
  exact_mod_cast hnn

end DecodablePrimeOrderGroupFamily

end Cslib.Crypto
