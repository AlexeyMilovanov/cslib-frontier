/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Computability.Probabilistic.Oracle.RunState
public import CslibFrontier.Crypto.Computational.LinearHomomorphicSig.Security.Game
public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-level co-CDH simulator, extraction postprocessor, and strict-PPT certificate

Constructs the uniform strict-PPT co-CDH reduction `lhsToCoCDHAdversary` for the word-level
BFKW09 `NCS_1` linearly homomorphic signature scheme (`Scheme.lean`), together with its
stateful random-oracle/signing simulator (`lhsSimOracle`), its Type-1 and Type-2 extraction
postprocessors (`lhsExtractType1`, `lhsExtractType2`, `lhsExtractFromSim`), and the word-level
strict-PPT certificate `isPPTOn_lhsToCoCDHWord`.

## Main definitions

* `Cslib.Crypto.LinearHomomorphicSig.LHSHashWordEntry`,
  `Cslib.Crypto.LinearHomomorphicSig.LHSSignedWordEntry`,
  `Cslib.Crypto.LinearHomomorphicSig.LHSSimState`,
  `Cslib.Crypto.LinearHomomorphicSig.LHSSimCaller`,
  `Cslib.Crypto.LinearHomomorphicSig.LHSSimSample`,
  `Cslib.Crypto.LinearHomomorphicSig.LHSResolvedTag`: simulator state, caller, and extraction
  records.
* `Cslib.Crypto.LinearHomomorphicSig.lhsSimGenStep`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsSimStep`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsSimSample`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsSimOracle`: word-level simulator oracle handler.
* `Cslib.Crypto.LinearHomomorphicSig.lhsResolveTag`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsVerifySim`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsExtractType1`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsExtractType2`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsExtractFromSim`: deterministic co-CDH extraction
  postprocessor.
* `Cslib.Crypto.LinearHomomorphicSig.lhsToCoCDHAdversary`: uniform strict-PPT `CoCDHAdversary`
  reducing `LHSSecure` to `PrimeOrderGroupFamily.CoCDH`.

## Main results

* `Cslib.Crypto.LinearHomomorphicSig.isPPTOn_lhsToCoCDHWord`: word-level uniform strict-PPT
  certificate for the simulator and extraction pipeline underlying `lhsToCoCDHAdversary`.

## Implementation notes

The binary encodings (`enc_structure`) and polynomial-time / state-growth certificates for the
simulator records remain `private` to this module because downstream simulation, extraction, and
closeness proofs depend only on the semantic simulator transition (`lhsSimGenStep`,
`lhsSimOracle`), the postprocessor (`lhsExtractFromSim`), and `lhsToCoCDHAdversary`.
State-growth preservation invariants are packaged in `LHSSimSignEntriesSpec` and
`LHSSimStepBound` to keep step statements free of nested conjunctions and projection chains.

## References

* D. Boneh, D. Freeman, J. Katz, and B. Waters, *Signing a Linear Subspace: Signature Schemes for
  Network Coding*, PKC 2009, Section 4.1 (`NCS_1`, Theorem 1).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.5.1 (co-CDH problem).
-/

public section

namespace Cslib.Crypto.LinearHomomorphicSig

open Probability OracleComp Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Co-CDH simulator data structures and word encodings -/

/-- Simulator hash-table entry storing `(fid, idx, cv, cg, elemWord)`. -/
structure LHSHashWordEntry where
  /-- File identifier. -/
  fid : List Bool
  /-- Tag index `< m`. -/
  idx : ℕ
  /-- Exponent on challenge element `v₀`. -/
  coeffV : ℕ
  /-- Exponent on generator `g₀`. -/
  coeffG : ℕ
  /-- Encoded `P.G₀` element `cv • v₀ + cg • g₀` (or `μ • g₀ - S` for signed IDs). -/
  elemWord : List Bool
  deriving DecidableEq

/-- Framed binary encoding of `LHSHashWordEntry`. -/
private enc_structure encLHSHashWordEntry : LHSHashWordEntry where
  fid : encBits,
  idx : encUnary,
  coeffV : encNat,
  coeffG : encNat,
  elemWord : encBits

/-- Simulator signed-basis record storing `(fid, basis, sigs)`. -/
structure LHSSignedWordEntry where
  /-- File identifier. -/
  fid : List Bool
  /-- Signed basis matrix. -/
  basis : List (List ℕ)
  /-- Encoded `P.G₀` signatures `(μ_j • u₀)` for `j < m`. -/
  sigs : List (List Bool)
  deriving DecidableEq

/-- Framed binary encoding of `LHSSignedWordEntry`. -/
private enc_structure encLHSSignedWordEntry : LHSSignedWordEntry where
  fid : encBits,
  basis : (encList (encList encNat)),
  sigs : (encList encBits)

/-- Oracle state maintained by the word-level co-CDH simulator. -/
structure LHSSimState where
  /-- Programmed hash entries. -/
  hashTable : List LHSHashWordEntry
  /-- Signed basis records. -/
  signedTable : List LHSSignedWordEntry
  /-- Seen file identifiers. -/
  seenIds : List (List Bool)
  /-- Collision abort flag. -/
  collided : Bool
  deriving DecidableEq

/-- Framed binary encoding of `LHSSimState`. -/
private enc_structure encLHSSimState : LHSSimState where
  hashTable : (encList encLHSHashWordEntry),
  signedTable : (encList encLHSSignedWordEntry),
  seenIds : (encList encBits),
  collided : encBool

/-- Constant caller context passed into `runState` by the co-CDH reduction. -/
structure LHSSimCaller (P : DecodablePairingGroupFamily) where
  /-- Security parameter `n`. -/
  secParam : ℕ
  /-- Pairing group description. -/
  desc : P.G₀.Desc
  /-- Encoded challenge `u₀ = α • g₀`. -/
  u₀Word : List Bool
  /-- Encoded challenge `u₁ = α • g₁`. -/
  u₁Word : List Bool
  /-- Encoded challenge `v₀ = β • g₀`. -/
  v₀Word : List Bool
  /-- Simulator exponents `a_0, ..., a_{d-1}` on `v₀`. -/
  aList : List ℕ
  /-- Simulator exponents `b_0, ..., b_{d-1}` on `g₀`. -/
  bList : List ℕ
  /-- Precomputed encoded data generators `g_i = a_i • v₀ + b_i • g₀`. -/
  gensEnc : List (List Bool)

/-- Framed binary encoding of `LHSSimCaller P`. -/
private enc_structure encLHSSimCaller (P : DecodablePairingGroupFamily) : LHSSimCaller P where
  secParam : encUnary,
  desc : P.G₀.encDesc,
  u₀Word : encBits,
  u₁Word : encBits,
  v₀Word : encBits,
  aList : (encList encNat),
  bList : (encList encNat),
  gensEnc : (encList encBits)

/-! ### Encoding length lemmas for simulator structures -/

private theorem length_encLHSHashWordEntry (e : LHSHashWordEntry) :
    (encLHSHashWordEntry e).length = 2 * e.fid.length + 1 +
      (2 * e.idx + 1 + (2 * (encNat e.coeffV).length + 1 +
        (2 * (encNat e.coeffG).length + 1 + e.elemWord.length))) := by
  enc_len [encLHSHashWordEntry_apply]

private theorem length_encLHSSignedWordEntry (e : LHSSignedWordEntry) :
    (encLHSSignedWordEntry e).length = 2 * e.fid.length + 1 +
      (2 * (encList (encList encNat) e.basis).length + 1 + (encList encBits e.sigs).length) := by
  enc_len [encLHSSignedWordEntry_apply]

private theorem length_encLHSSimState (st : LHSSimState) :
    (encLHSSimState st).length = 2 * (encList encLHSHashWordEntry st.hashTable).length + 1 +
      (2 * (encList encLHSSignedWordEntry st.signedTable).length + 1 +
        (2 * (encList encBits st.seenIds).length + 1 + 1)) := by
  enc_len [encLHSSimState_apply]

/-! ### Word-level co-CDH simulator and oracle handler -/

/-- Pure word-level group linear combination `cv • v₀ + cg • g₀` guarding malformed words. -/
@[expose] def lhsHashWordOfExps (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (v₀Word : List Bool) (cv cg : ℕ) : List Bool :=
  let g₀Word := P.G₀.encode desc (P.G₀.generator desc)
  P.G₀.add (desc, P.G₀.smul (desc, cv, P.elem₀OrZero desc v₀Word),
    P.G₀.smul (desc, cg, g₀Word))

@[fun_prop] private theorem computableInPolyTime_lhsHashWordOfExps
    (P : DecodablePairingGroupFamily) {α : Type} {enc : α ↪ List Bool}
    {desc : α → P.G₀.Desc} {v₀ : α → List Bool} {cv cg : α → ℕ}
    (hd : ComputableInPolyTime desc enc P.G₀.encDesc)
    (hv₀ : ComputableInPolyTime v₀ enc encBits)
    (hc : ComputableInPolyTime cv enc encNat)
    (hg : ComputableInPolyTime cg enc encNat) :
    ComputableInPolyTime (fun x => lhsHashWordOfExps P (desc x) (v₀ x) (cv x) (cg x)) enc
      encBits := by
  have := P.G₀.computableInPolyTime_encode_generator
    (ComputableInPolyTime.id' (encIn := P.G₀.encDesc))
  realize_ppt [lhsHashWordOfExps]

private theorem lhsHashWordOfExps_eq_encode (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (v₀Word : List Bool) (cv cg : ℕ) :
    ∃ x : P.G₀.Carrier desc, lhsHashWordOfExps P desc v₀Word cv cg = P.G₀.encode desc x := by
  dsimp only [lhsHashWordOfExps]
  rw [DecodablePairingGroupFamily.elem₀OrZero_eq_encode, P.G₀.smul_encode, P.G₀.smul_encode,
    P.G₀.add_encode]
  exact ⟨_, rfl⟩

/-- Look up `(fid, j)` in a simulator hash table by filtering matching entries. -/
@[expose] def lhsLookupSimHash (table : List LHSHashWordEntry) (fid : List Bool) (j : ℕ) :
    List LHSHashWordEntry :=
  table.filter fun e => decide (e.fid = fid) && decide (e.idx = j)

/-- Modulo `q` reduction helper (`0` if `q = 0`) preserving polynomial computability. -/
@[expose] def modOrder (q x : ℕ) : ℕ :=
  if q = 0 then 0 else x % q

@[fun_prop] private theorem computableInPolyTime_modOrder {α : Type} {enc : α ↪ List Bool}
    {q x : α → ℕ} (hq : ComputableInPolyTime q enc encNat)
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun a => modOrder (q a) (x a)) enc encNat := by
  realize_ppt [modOrder]

/-- Negate a group element encoded in `P.G₀`: `P.G₀.smul (desc, q - 1, elemWord)`. -/
@[expose] def lhsNegWord₀ (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (w : List Bool) : List Bool :=
  let q := P.G₀.order desc
  P.G₀.smul (desc, q - 1, P.elem₀OrZero desc w)

@[fun_prop] private theorem computableInPolyTime_lhsNegWord₀ (P : DecodablePairingGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {desc : α → P.G₀.Desc} {w : α → List Bool}
    (hd : ComputableInPolyTime desc enc P.G₀.encDesc)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => lhsNegWord₀ P (desc x) (w x)) enc encBits := by
  realize_ppt [lhsNegWord₀]

/-- `lhsNegWord₀` computes exact group negation on canonically encoded `P.G₀` elements. -/
theorem lhsNegWord₀_encode (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (x : P.G₀.Carrier desc) :
    lhsNegWord₀ P desc (P.G₀.encode desc x) = P.G₀.encode desc (-x) := by
  have : NeZero (P.G₀.order desc) := ⟨(P.G₀.prime_order desc).ne_zero⟩
  dsimp only [lhsNegWord₀]
  rw [DecodablePairingGroupFamily.elem₀OrZero_encode, P.G₀.smul_encode,
    ZMod.natCast_self_sub_one, neg_one_smul]

/-- Compute programmed hash entries and basis signatures from `(μs, basis)` for a non-colliding
`Sign` query. -/
@[expose] def lhsSimSignEntries (P : DecodablePairingGroupFamily) (c : LHSSimCaller P)
    (fid : List Bool) (basis : List (List ℕ)) (μs : List ℕ) :
    List LHSHashWordEntry × List (List Bool) :=
  let g₀Word := P.G₀.encode c.desc (P.G₀.generator c.desc)
  let u₀G := P.elem₀OrZero c.desc c.u₀Word
  let rows := (basis.zip μs).zipIdx
  let hEntries := rows.map fun ⟨⟨row, μ⟩, j⟩ =>
    let rowSum := wordLinearComb₀ P c.desc row c.gensEnc
    let hWord := P.G₀.add (c.desc, P.G₀.smul (c.desc, μ, g₀Word), lhsNegWord₀ P c.desc rowSum)
    ⟨fid, j, 0, 0, hWord⟩
  let sigs := μs.map fun μ => P.G₀.smul (c.desc, μ, u₀G)
  (hEntries, sigs)

@[fun_prop] private theorem computableInPolyTime_lhsSimSignEntries
    (P : DecodablePairingGroupFamily) {α : Type} {enc : α ↪ List Bool}
    {c : α → LHSSimCaller P} {fid : α → List Bool} {basis : α → List (List ℕ)} {μs : α → List ℕ}
    (hc : ComputableInPolyTime c enc (encLHSSimCaller P))
    (hfid : ComputableInPolyTime fid enc encBits)
    (hbasis : ComputableInPolyTime basis enc (encList (encList encNat)))
    (hμs : ComputableInPolyTime μs enc (encList encNat)) :
    ComputableInPolyTime (fun x => lhsSimSignEntries P (c x) (fid x) (basis x) (μs x)) enc
      (encProd (encList encLHSHashWordEntry) (encList encBits)) := by
  have := P.G₀.computableInPolyTime_encode_generator
    (ComputableInPolyTime.id' (encIn := P.G₀.encDesc))
  realize_ppt [lhsSimSignEntries]

/-- Pure deterministic state transition of `lhsSimOracle`, optionally reversing `Sign`-query hash
insertions (`rev = true`) for permutation equivalence in the simulation proof. -/
@[expose] def lhsSimGenStep (tagDim : ℕ → ℕ) (P : DecodablePairingGroupFamily)
    (c : LHSSimCaller P) (rev : Bool) (req : Bool × List Bool) (st : LHSSimState)
    (r1 r2 : ℕ) (fid : List Bool) (μs : List ℕ) : List Bool × LHSSimState :=
  let m := tagDim c.secParam
  let q := P.G₀.order c.desc
  if st.collided then ([], st)
  else if req.1 then
    (lhsHashReqDecoder.decode req.2).elim ([], st) fun p =>
      if p.2 < m then
        let hits := lhsLookupSimHash st.hashTable p.1 p.2
        if hits.isEmpty then
          let cv := modOrder q r1
          let cg := modOrder q r2
          let hWord := lhsHashWordOfExps P c.desc c.v₀Word cv cg
          let seen' := lhsInsertSeen p.1 st.seenIds
          let st' := { st with
            hashTable := ⟨p.1, p.2, cv, cg, hWord⟩ :: st.hashTable
            seenIds := seen' }
          (hWord, st')
        else
          let w := (hits.headD ⟨[], 0, 0, 0, []⟩).elemWord
          (w, st)
      else ([], st)
  else
    (lhsSignReqDecoder.decode req.2).elim ([], st) fun basis =>
      if isValidBasis c.gensEnc.length m basis then
        if st.seenIds.any (· == fid) then
          ([], { st with collided := true })
        else
          let (hEntries, sigs) := lhsSimSignEntries P c fid basis μs
          let st' := { st with
            hashTable := (if rev then hEntries.reverse else hEntries) ++ st.hashTable
            signedTable := ⟨fid, basis, sigs⟩ :: st.signedTable
            seenIds := lhsInsertSeen fid st.seenIds }
          (encLHSWordBasisSig ⟨fid, sigs⟩, st')
      else ([], st)

/-- Forward deterministic state transition of `lhsSimOracle`. -/
@[expose] def lhsSimStep (tagDim : ℕ → ℕ) (P : DecodablePairingGroupFamily)
    (c : LHSSimCaller P) :=
  lhsSimGenStep tagDim P c false

/-- Pre-sampled randomness `(r1, r2, fid, μs)` for one call to `lhsSimOracle`. -/
structure LHSSimSample where
  /-- First exponent share on `v₀`. -/
  r1 : ℕ
  /-- Second exponent share on `g₀`. -/
  r2 : ℕ
  /-- Sampled file identifier bitstring. -/
  fid : List Bool
  /-- Basis signature masking exponents. -/
  mus : List ℕ
  deriving DecidableEq

/-- Framed binary encoding of `LHSSimSample`. -/
private enc_structure encLHSSimSample : LHSSimSample where
  r1 : encNat,
  r2 : encNat,
  fid : encBits,
  mus : (encList encNat)

/-- Randomness sampler for one call to `lhsSimOracle`. -/
@[expose] noncomputable def lhsSimSample (tagDim idLen : ℕ → ℕ) (P : DecodablePairingGroupFamily)
    (c : LHSSimCaller P) : ProbComp LHSSimSample := do
  let r1 ← P.G₀.sampleExp c.secParam c.desc
  let r2 ← P.G₀.sampleExp c.secParam c.desc
  let fid ← encBitString (idLen c.secParam) <$> ProbComp.uniform (BitString (idLen c.secParam))
  let μs ← OracleComp.replicate (tagDim c.secParam) (P.G₀.sampleExp c.secParam c.desc)
  return ⟨r1, r2, fid, μs⟩

/-- Word-level stateful oracle handler for the co-CDH reduction. -/
@[expose] noncomputable def lhsSimOracle (tagDim idLen : ℕ → ℕ) (P : DecodablePairingGroupFamily)
    (c : LHSSimCaller P) (req : Bool × List Bool) : StateT LHSSimState ProbComp (List Bool) :=
  fun st => (fun r => lhsSimStep tagDim P c req st r.r1 r.r2 r.fid r.mus) <$>
    lhsSimSample tagDim idLen P c

@[fun_prop] private theorem computableInPolyTime_isValidBasis {α : Type} {enc : α ↪ List Bool}
    {d m : α → ℕ} {basis : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hb : ComputableInPolyTime basis enc (encList (encList encNat))) :
    ComputableInPolyTime (fun x => isValidBasis (d x) (m x) (basis x)) enc encBool := by
  realize_ppt [isValidBasis]

@[fun_prop] private theorem computableInPolyTime_lhsLookupSimHash {α : Type}
    {enc : α ↪ List Bool} {table : α → List LHSHashWordEntry}
    {fid : α → List Bool} {j : α → ℕ}
    (ht : ComputableInPolyTime table enc (encList encLHSHashWordEntry))
    (hf : ComputableInPolyTime fid enc encBits)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => lhsLookupSimHash (table x) (fid x) (j x)) enc
      (encList encLHSHashWordEntry) := by
  realize_ppt [lhsLookupSimHash]

@[fun_prop] private theorem computableInPolyTime_lhsInsertSeen {α : Type}
    {enc : α ↪ List Bool} {fid : α → List Bool} {seen : α → List (List Bool)}
    (hf : ComputableInPolyTime fid enc encBits)
    (hs : ComputableInPolyTime seen enc (encList encBits)) :
    ComputableInPolyTime (fun x => lhsInsertSeen (fid x) (seen x)) enc (encList encBits) := by
  realize_ppt [lhsInsertSeen]

private theorem computableInPolyTime_lhsSimStep (P : DecodablePairingGroupFamily) (tagDim : ℕ → ℕ)
    (hm : ComputableInPolyTime tagDim encUnary encUnary) :
    ComputableInPolyTime
      (fun x : (LHSSimCaller P × (Bool × List Bool) × LHSSimState) × LHSSimSample =>
        let (call, r) := x
        let (c, req, st) := call
        lhsSimStep tagDim P c req st r.r1 r.r2 r.fid r.mus)
      (encProd (encHandlerCall (encLHSSimCaller P) encBool encLHSSimState) encLHSSimSample)
      (encProd encBits encLHSSimState) := by
  have := lhsHashReqDecoder.computable
  have := lhsSignReqDecoder.computable
  realize_ppt [lhsSimStep, lhsSimGenStep]

private theorem isPPTOn_lhsSimSample (P : DecodablePairingGroupFamily) (tagDim idLen : ℕ → ℕ)
    (hm : ComputableInPolyTime tagDim encUnary encUnary)
    (hidLen : ComputableInPolyTime idLen encUnary encUnary) :
    IsPPTOn (encHandlerCall (encLHSSimCaller P) encBool encLHSSimState) encLHSSimSample
      (fun x : LHSSimCaller P × (Bool × List Bool) × LHSSimState =>
        lhsSimSample tagDim idLen P x.1) := by
  have hExp : IsPPTOn (encProd encUnary P.G₀.encDesc) encNat
      (fun p => P.G₀.sampleExp p.1 p.2) :=
    P.G₀.isPPTOn_sampleExp (by realize_ppt) (by realize_ppt)
  have hFid : IsPPTOn (encLHSSimCaller P) encBits
      (fun c => encBitString (idLen c.secParam) <$>
        ProbComp.uniform (BitString (idLen c.secParam))) :=
    ComputableInPolyTime.uniformBitString (by realize_ppt)
  realize_ppt [lhsSimSample]

private theorem isPPTOn_lhsSimOracle (P : DecodablePairingGroupFamily) (tagDim idLen : ℕ → ℕ)
    (hm : ComputableInPolyTime tagDim encUnary encUnary)
    (hidLen : ComputableInPolyTime idLen encUnary encUnary) :
    IsPPTOn (encHandlerCall (encLHSSimCaller P) encBool encLHSSimState)
      (encProd encBits encLHSSimState)
      (fun x : LHSSimCaller P × (Bool × List Bool) × LHSSimState =>
        let (c, req, st) := x
        lhsSimOracle tagDim idLen P c req st) :=
  (isPPTOn_lhsSimSample P tagDim idLen hm hidLen).map_with
    (computableInPolyTime_lhsSimStep P tagDim hm)

/-- Polynomial length upper bound `c₀ * ((encDesc desc).length + 1) ^ k₀` for encoded `P.G₀`
elements. -/
private def encBound₀Fn (P : DecodablePairingGroupFamily) (c₀ k₀ : ℕ) (desc : P.G₀.Desc) : ℕ :=
  c₀ * ((P.G₀.encDesc desc).length + 1) ^ k₀

/-- Resource allowance for one call to `lhsSimOracle`. -/
private def lhsSimRes (P : DecodablePairingGroupFamily) (tagDim idLen : ℕ → ℕ) (c₀ k₀ : ℕ)
    (caller : LHSSimCaller P) (req : List Bool) : ℕ :=
  32 * req.length + 32 * (tagDim caller.secParam + 1) *
    (idLen caller.secParam + tagDim caller.secParam +
      (encNat (P.G₀.order caller.desc)).length + encBound₀Fn P c₀ k₀ caller.desc + 8) + 64

private theorem computableInPolyTime_lhsSimRes (P : DecodablePairingGroupFamily)
    (tagDim idLen : ℕ → ℕ) (hm : ComputableInPolyTime tagDim encUnary encUnary)
    (hidLen : ComputableInPolyTime idLen encUnary encUnary) (c₀ k₀ : ℕ) :
    ComputableInPolyTime (fun p : LHSSimCaller P × List Bool =>
      lhsSimRes P tagDim idLen c₀ k₀ p.1 p.2)
      (encProd (encLHSSimCaller P) encBits) encUnary := by
  realize_ppt [lhsSimRes, encBound₀Fn]

/-- Length and field guarantees for `lhsSimSignEntries`. -/
private structure LHSSimSignEntriesSpec (P : DecodablePairingGroupFamily) (c : LHSSimCaller P)
    (fid : List Bool) (μs : List ℕ) (c₀ k₀ : ℕ)
    (res : List LHSHashWordEntry × List (List Bool)) : Prop where
  entries_length_le : res.1.length ≤ μs.length
  entry_fid : ∀ e ∈ res.1, e.fid = fid
  entry_idx_lt : ∀ e ∈ res.1, e.idx < μs.length
  entry_coeffV : ∀ e ∈ res.1, e.coeffV = 0
  entry_coeffG : ∀ e ∈ res.1, e.coeffG = 0
  entry_elemWord_le : ∀ e ∈ res.1, e.elemWord.length ≤ encBound₀Fn P c₀ k₀ c.desc
  sigs_length : res.2.length = μs.length
  sig_length_le : ∀ s ∈ res.2, s.length ≤ encBound₀Fn P c₀ k₀ c.desc

/-- State-growth and output-length invariant preserved by a single `lhsSimStep`. -/
private structure LHSSimStepBound (P : DecodablePairingGroupFamily) (tagDim idLen : ℕ → ℕ)
    (c₀ k₀ : ℕ) (c : LHSSimCaller P) (reqB : List Bool) (st : LHSSimState)
    (out : List Bool × LHSSimState) : Prop where
  inv : ∀ e ∈ out.2.hashTable, e.elemWord.length ≤ encBound₀Fn P c₀ k₀ c.desc
  out_le : out.1.length ≤ lhsSimRes P tagDim idLen c₀ k₀ c reqB
  state_le : (encLHSSimState out.2).length ≤
    (encLHSSimState st).length + lhsSimRes P tagDim idLen c₀ k₀ c reqB

private theorem LHSSimStepBound.refl {P : DecodablePairingGroupFamily} {tagDim idLen : ℕ → ℕ}
    {c₀ k₀ : ℕ} {c : LHSSimCaller P} {reqB : List Bool} {st : LHSSimState}
    (hinv : ∀ e ∈ st.hashTable, e.elemWord.length ≤ encBound₀Fn P c₀ k₀ c.desc) :
    LHSSimStepBound P tagDim idLen c₀ k₀ c reqB st ([], st) :=
  ⟨hinv, Nat.zero_le _, Nat.le_add_right _ _⟩

private theorem lhsSimSignEntries_spec (P : DecodablePairingGroupFamily) (c : LHSSimCaller P)
    (fid : List Bool) (basis : List (List ℕ)) (μs : List ℕ) (c₀ k₀ : ℕ)
    (hlen : ∀ x : P.G₀.Carrier c.desc, (P.G₀.encode c.desc x).length ≤ encBound₀Fn P c₀ k₀ c.desc)
    (hblen : basis.length = μs.length) :
    LHSSimSignEntriesSpec P c fid μs c₀ k₀ (lhsSimSignEntries P c fid basis μs) := by
  have hmem : ∀ e ∈ (lhsSimSignEntries P c fid basis μs).1,
      e.fid = fid ∧ e.idx < μs.length ∧ e.coeffV = 0 ∧ e.coeffG = 0 ∧
        e.elemWord.length ≤ encBound₀Fn P c₀ k₀ c.desc := by
    intro e he
    simp only [lhsSimSignEntries, List.mem_map] at he
    rcases he with ⟨⟨⟨row, μ⟩, j⟩, hmem, rfl⟩
    rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, heq⟩
    have hjμ : j < μs.length := by
      have hje := congrArg Prod.snd heq
      simp only [List.length_zipIdx, List.getElem_zipIdx, Nat.zero_add, List.length_zip, hblen,
        min_self] at hk hje
      omega
    refine ⟨rfl, hjμ, rfl, rfl, ?_⟩
    rw [wordLinearComb₀_eq_fold, lhsNegWord₀_encode, P.G₀.smul_encode, P.G₀.add_encode]
    exact hlen _
  refine ⟨by simp [lhsSimSignEntries, hblen], fun e he => (hmem e he).1,
    fun e he => (hmem e he).2.1, fun e he => (hmem e he).2.2.1,
    fun e he => (hmem e he).2.2.2.1, fun e he => (hmem e he).2.2.2.2,
    by simp [lhsSimSignEntries], fun s hs => ?_⟩
  simp only [lhsSimSignEntries, List.mem_map] at hs
  rcases hs with ⟨μ, _, rfl⟩
  rw [DecodablePairingGroupFamily.elem₀OrZero_eq_encode, P.G₀.smul_encode]
  exact hlen _

private theorem length_modOrder_le {q x : ℕ} (hq : 0 < q) :
    (encNat (modOrder q x)).length ≤ (encNat q).length :=
  length_encNat_mono (by simp [modOrder, hq.ne', (Nat.mod_lt x hq).le])

private theorem length_lhsInsertSeen_le (fid : List Bool) (seen : List (List Bool)) :
    (encList encBits (lhsInsertSeen fid seen)).length ≤
      (encList encBits seen).length + (2 * fid.length + 1) := by
  dsimp only [lhsInsertSeen]
  split_ifs
  · exact Nat.le_add_right _ _
  · enc_len

private theorem length_encLHSSimState_mono {ht₁ ht₂ : List LHSHashWordEntry}
    {st₁ st₂ : List LHSSignedWordEntry} {si₁ si₂ : List (List Bool)} {c₁ c₂ : Bool}
    (dh ds di : ℕ)
    (hh : (encList encLHSHashWordEntry ht₁).length ≤ (encList encLHSHashWordEntry ht₂).length + dh)
    (hs : (encList encLHSSignedWordEntry st₁).length ≤
      (encList encLHSSignedWordEntry st₂).length + ds)
    (hi : (encList encBits si₁).length ≤ (encList encBits si₂).length + di) :
    (encLHSSimState ⟨ht₁, st₁, si₁, c₁⟩).length ≤
      (encLHSSimState ⟨ht₂, st₂, si₂, c₂⟩).length + 2 * dh + 2 * ds + 2 * di := by
  rw [length_encLHSSimState, length_encLHSSimState]
  dsimp only
  omega

private theorem mem_support_lhsSimSample {tagDim idLen : ℕ → ℕ}
    {P : DecodablePairingGroupFamily} {c : LHSSimCaller P} {r : LHSSimSample}
    (hr : r ∈ (ProbComp.eval (lhsSimSample tagDim idLen P c)).support) :
    r.fid.length = idLen c.secParam ∧ r.mus.length = tagDim c.secParam := by
  supp_cases hr [lhsSimSample, ProbComp.eval_replicate_iid]
  simp [encBitString]

private theorem mem_headD_of_ne_nil {α : Type} {xs : List α} {d : α} (h : xs ≠ []) :
    xs.headD d ∈ xs := by
  cases xs with
  | nil => exact absurd rfl h
  | cons a _ => simp

private theorem lhsSimOracle_preserves_hash_miss (P : DecodablePairingGroupFamily)
    (tagDim idLen : ℕ → ℕ) (c₀ k₀ : ℕ)
    (hlen : ∀ (d : P.G₀.Desc) (x : P.G₀.Carrier d),
      (P.G₀.encode d x).length ≤ encBound₀Fn P c₀ k₀ d)
    (c : LHSSimCaller P) (reqB : List Bool) (st : LHSSimState) (p : List Bool × ℕ)
    (hinv : ∀ e ∈ st.hashTable, e.elemWord.length ≤ encBound₀Fn P c₀ k₀ c.desc)
    (r1 r2 : ℕ) (hdec : lhsHashReqDecoder.decode reqB = some p) :
    LHSSimStepBound P tagDim idLen c₀ k₀ c reqB st
      (lhsHashWordOfExps P c.desc c.v₀Word
          (modOrder (P.G₀.order c.desc) r1) (modOrder (P.G₀.order c.desc) r2),
        { st with
          hashTable := ⟨p.1, p.2, modOrder (P.G₀.order c.desc) r1,
            modOrder (P.G₀.order c.desc) r2,
            lhsHashWordOfExps P c.desc c.v₀Word
              (modOrder (P.G₀.order c.desc) r1) (modOrder (P.G₀.order c.desc) r2)⟩ ::
            st.hashTable
          seenIds := lhsInsertSeen p.1 st.seenIds }) := by
  have henc : encProd encBits encUnary p = reqB :=
    (lhsHashReqDecoder.decode_eq_some_iff reqB p).mp hdec
  have hfp : p.1.length ≤ reqB.length := by enc_len [← henc]
  have hsp : p.2 ≤ reqB.length := by enc_len [← henc]
  obtain ⟨hx, hxw⟩ := lhsHashWordOfExps_eq_encode P c.desc c.v₀Word
    (modOrder (P.G₀.order c.desc) r1) (modOrder (P.G₀.order c.desc) r2)
  have hwl : (lhsHashWordOfExps P c.desc c.v₀Word _ _).length ≤ encBound₀Fn P c₀ k₀ c.desc :=
    hxw.symm ▸ hlen c.desc hx
  have hq : 0 < P.G₀.order c.desc := (P.G₀.prime_order c.desc).pos
  have hcv := length_modOrder_le (x := r1) hq
  have hcg := length_modOrder_le (x := r2) hq
  let ent : LHSHashWordEntry :=
    ⟨p.1, p.2, modOrder (P.G₀.order c.desc) r1, modOrder (P.G₀.order c.desc) r2,
      lhsHashWordOfExps P c.desc c.v₀Word
        (modOrder (P.G₀.order c.desc) r1) (modOrder (P.G₀.order c.desc) r2)⟩
  have heLen : (encLHSHashWordEntry ent).length ≤ 2 * reqB.length + 2 * reqB.length +
      4 * (encNat (P.G₀.order c.desc)).length + encBound₀Fn P c₀ k₀ c.desc + 4 := by
    rw [length_encLHSHashWordEntry]
    dsimp only [ent]
    omega
  have hstLen := length_encLHSSimState_mono (ht₁ := ent :: st.hashTable) (ht₂ := st.hashTable)
    (st₁ := st.signedTable) (st₂ := st.signedTable)
    (si₁ := lhsInsertSeen p.1 st.seenIds) (si₂ := st.seenIds)
    (c₁ := st.collided) (c₂ := st.collided)
    (2 * (encLHSHashWordEntry ent).length + 1) 0 (2 * p.1.length + 1)
    (by enc_len) le_rfl (length_lhsInsertSeen_le _ _)
  have hb1 : encBound₀Fn P c₀ k₀ c.desc ≤ lhsSimRes P tagDim idLen c₀ k₀ c reqB := by
    dsimp only [lhsSimRes]
    nlinarith only []
  have hb2 : 2 * (2 * (encLHSHashWordEntry ent).length + 1) + 2 * 0 + 2 * (2 * p.1.length + 1) ≤
      lhsSimRes P tagDim idLen c₀ k₀ c reqB := by
    dsimp only [lhsSimRes]
    nlinarith only [heLen, hfp]
  refine ⟨fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ hwl) (hinv e),
    hwl.trans hb1, hstLen.trans ?_⟩
  change (encLHSSimState st).length + _ + _ + _ ≤ _
  omega

private theorem lhsSimOracle_preserves_hash (P : DecodablePairingGroupFamily)
    (tagDim idLen : ℕ → ℕ) (c₀ k₀ : ℕ)
    (hlen : ∀ (d : P.G₀.Desc) (x : P.G₀.Carrier d),
      (P.G₀.encode d x).length ≤ encBound₀Fn P c₀ k₀ d)
    (c : LHSSimCaller P) (reqB : List Bool) (st : LHSSimState) (hc : st.collided = false)
    (hinv : ∀ e ∈ st.hashTable, e.elemWord.length ≤ encBound₀Fn P c₀ k₀ c.desc)
    (r1 r2 : ℕ) (fid : List Bool) (μs : List ℕ) :
    LHSSimStepBound P tagDim idLen c₀ k₀ c reqB st
      (lhsSimStep tagDim P c (true, reqB) st r1 r2 fid μs) := by
  dsimp only [lhsSimStep, lhsSimGenStep]
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  cases hdec : lhsHashReqDecoder.decode reqB with
  | none => exact LHSSimStepBound.refl hinv
  | some p =>
    simp only [Option.elim_some]
    by_cases hlt : p.2 < tagDim c.secParam
    · simp only [hlt, ↓reduceIte]
      by_cases hEmpty : (lhsLookupSimHash st.hashTable p.1 p.2).isEmpty = true
      · simp only [hEmpty, ↓reduceIte]
        simpa only [hc] using lhsSimOracle_preserves_hash_miss P tagDim idLen c₀ k₀ hlen c reqB st
          p hinv r1 r2 hdec
      · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte]
        have hmem : (lhsLookupSimHash st.hashTable p.1 p.2).headD ⟨[], 0, 0, 0, []⟩ ∈
            st.hashTable :=
          (List.mem_filter.mp (mem_headD_of_ne_nil
            (List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hEmpty)))).1
        exact ⟨hinv, (hinv _ hmem).trans (by
          dsimp only [lhsSimRes]
          nlinarith only []), Nat.le_add_right _ _⟩
    · simp only [hlt, ↓reduceIte]
      exact LHSSimStepBound.refl hinv

private theorem lhsSimSignEntries_enc_len_le (P : DecodablePairingGroupFamily)
    (tagDim : ℕ → ℕ) (c₀ k₀ : ℕ)
    (hlen : ∀ (d : P.G₀.Desc) (x : P.G₀.Carrier d),
      (P.G₀.encode d x).length ≤ encBound₀Fn P c₀ k₀ d)
    (c : LHSSimCaller P) (fid : List Bool) (basis : List (List ℕ)) (μs : List ℕ)
    (hblen : basis.length = μs.length) (hμs : μs.length = tagDim c.secParam) :
    (encList encLHSHashWordEntry (lhsSimSignEntries P c fid basis μs).1).length ≤
        tagDim c.secParam *
          (2 * (2 * fid.length + 2 * tagDim c.secParam + 2 * encBound₀Fn P c₀ k₀ c.desc + 16) + 1) ∧
      (encList encBits (lhsSimSignEntries P c fid basis μs).2).length ≤
        tagDim c.secParam * (2 * encBound₀Fn P c₀ k₀ c.desc + 1) := by
  have hspec := lhsSimSignEntries_spec P c fid basis μs c₀ k₀ (hlen c.desc) hblen
  have hE : ∀ e ∈ (lhsSimSignEntries P c fid basis μs).1, (encLHSHashWordEntry e).length ≤
      2 * fid.length + 2 * tagDim c.secParam + 2 * encBound₀Fn P c₀ k₀ c.desc + 16 := fun e he => by
    have h2 := hspec.entry_idx_lt e he
    have h5 := hspec.entry_elemWord_le e he
    have h0len : (encNat 0).length ≤ 2 := by decide
    rw [length_encLHSHashWordEntry, hspec.entry_fid e he, hspec.entry_coeffV e he,
      hspec.entry_coeffG e he]
    omega
  exact ⟨(Turing.MultiTapeTM.length_encList_le encLHSHashWordEntry _ hE).trans
      (Nat.mul_le_mul_right _ (hspec.entries_length_le.trans_eq hμs)),
    (Turing.MultiTapeTM.length_encList_le encBits _ hspec.sig_length_le).trans
      (Nat.mul_le_mul_right _ (hspec.sigs_length.trans hμs).le)⟩

private theorem lhsSimOracle_preserves_sign_ok (P : DecodablePairingGroupFamily)
    (tagDim idLen : ℕ → ℕ) (c₀ k₀ : ℕ)
    (hlen : ∀ (d : P.G₀.Desc) (x : P.G₀.Carrier d),
      (P.G₀.encode d x).length ≤ encBound₀Fn P c₀ k₀ d)
    (c : LHSSimCaller P) (reqB : List Bool) (st : LHSSimState)
    (hinv : ∀ e ∈ st.hashTable, e.elemWord.length ≤ encBound₀Fn P c₀ k₀ c.desc)
    (fid : List Bool) (μs : List ℕ) (basis : List (List ℕ))
    (hfid : fid.length = idLen c.secParam) (hμs : μs.length = tagDim c.secParam)
    (hdec : lhsSignReqDecoder.decode reqB = some basis)
    (hval : isValidBasis c.gensEnc.length (tagDim c.secParam) basis = true) :
    LHSSimStepBound P tagDim idLen c₀ k₀ c reqB st
      (encLHSWordBasisSig ⟨fid, (lhsSimSignEntries P c fid basis μs).2⟩,
        { st with
          hashTable := (lhsSimSignEntries P c fid basis μs).1 ++ st.hashTable
          signedTable := ⟨fid, basis, (lhsSimSignEntries P c fid basis μs).2⟩ :: st.signedTable
          seenIds := lhsInsertSeen fid st.seenIds }) := by
  have hblen : basis.length = μs.length := by
    simp only [isValidBasis, Bool.and_eq_true, beq_iff_eq] at hval
    exact hval.1.trans hμs.symm
  have hspec := lhsSimSignEntries_spec P c fid basis μs c₀ k₀ (hlen c.desc) hblen
  obtain ⟨hHlen, hSigsLen⟩ :=
    lhsSimSignEntries_enc_len_le P tagDim c₀ k₀ hlen c fid basis μs hblen hμs
  have hencReq : (encList (encList encNat) basis).length = reqB.length :=
    congrArg List.length ((lhsSignReqDecoder.decode_eq_some_iff reqB basis).mp hdec)
  let B := encBound₀Fn P c₀ k₀ c.desc
  let M := tagDim c.secParam
  let res := lhsSimSignEntries P c fid basis μs
  have hOut : (encLHSWordBasisSig ⟨fid, res.2⟩).length ≤
      2 * idLen c.secParam + 1 + M * (2 * B + 1) := by
    dsimp only [res, M, B] at hSigsLen ⊢
    enc_len [encLHSWordBasisSig_apply]
  have hSE : (encLHSSignedWordEntry ⟨fid, basis, res.2⟩).length ≤
      2 * idLen c.secParam + 2 * reqB.length + M * (2 * B + 1) + 2 := by
    dsimp only [res, M, B] at hSigsLen ⊢
    enc_len [length_encLHSSignedWordEntry, hfid, hencReq]
  have hstLen := length_encLHSSimState_mono (ht₁ := res.1 ++ st.hashTable) (ht₂ := st.hashTable)
    (st₁ := ⟨fid, basis, res.2⟩ :: st.signedTable) (st₂ := st.signedTable)
    (si₁ := lhsInsertSeen fid st.seenIds) (si₂ := st.seenIds)
    (c₁ := st.collided) (c₂ := st.collided)
    (encList encLHSHashWordEntry res.1).length
    (2 * (encLHSSignedWordEntry ⟨fid, basis, res.2⟩).length + 1) (2 * fid.length + 1)
    (by enc_len [encList_append]) (by enc_len) (length_lhsInsertSeen_le _ _)
  have hb1 : 2 * idLen c.secParam + 1 + M * (2 * B + 1) ≤
      lhsSimRes P tagDim idLen c₀ k₀ c reqB := by
    dsimp only [lhsSimRes, M, B]
    nlinarith only []
  have hb2 : 2 * (encList encLHSHashWordEntry res.1).length +
      2 * (2 * (encLHSSignedWordEntry ⟨fid, basis, res.2⟩).length + 1) +
      2 * (2 * fid.length + 1) ≤ lhsSimRes P tagDim idLen c₀ k₀ c reqB := by
    dsimp only [lhsSimRes, res, M, B]
    rw [hfid] at hHlen
    nlinarith only [hHlen, hSE, hfid]
  refine ⟨fun e he => (List.mem_append.mp he).elim (hspec.entry_elemWord_le e) (hinv e),
    hOut.trans hb1, hstLen.trans ?_⟩
  change (encLHSSimState st).length + _ + _ + _ ≤ _
  omega

private theorem lhsSimOracle_preserves_sign (P : DecodablePairingGroupFamily)
    (tagDim idLen : ℕ → ℕ) (c₀ k₀ : ℕ)
    (hlen : ∀ (d : P.G₀.Desc) (x : P.G₀.Carrier d),
      (P.G₀.encode d x).length ≤ encBound₀Fn P c₀ k₀ d)
    (c : LHSSimCaller P) (reqB : List Bool) (st : LHSSimState) (hc : st.collided = false)
    (hinv : ∀ e ∈ st.hashTable, e.elemWord.length ≤ encBound₀Fn P c₀ k₀ c.desc)
    (r1 r2 : ℕ) (fid : List Bool) (μs : List ℕ)
    (hfid : fid.length = idLen c.secParam) (hμs : μs.length = tagDim c.secParam) :
    LHSSimStepBound P tagDim idLen c₀ k₀ c reqB st
      (lhsSimStep tagDim P c (false, reqB) st r1 r2 fid μs) := by
  dsimp only [lhsSimStep, lhsSimGenStep]
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  cases hdec : lhsSignReqDecoder.decode reqB with
  | none => exact LHSSimStepBound.refl hinv
  | some basis =>
    simp only [Option.elim_some]
    by_cases hval : isValidBasis c.gensEnc.length (tagDim c.secParam) basis = true
    · simp only [hval, ↓reduceIte]
      by_cases hseen : st.seenIds.any (· == fid) = true
      · simp only [hseen, ↓reduceIte]
        have hstLen := length_encLHSSimState_mono (ht₁ := st.hashTable) (ht₂ := st.hashTable)
          (st₁ := st.signedTable) (st₂ := st.signedTable) (si₁ := st.seenIds) (si₂ := st.seenIds)
          (c₁ := true) (c₂ := st.collided) 0 0 0 le_rfl le_rfl le_rfl
        exact ⟨hinv, Nat.zero_le _, hstLen.trans (Nat.le_add_right _ _)⟩
      · simp only [hseen, Bool.false_eq_true, ↓reduceIte]
        simpa only [hc] using lhsSimOracle_preserves_sign_ok P tagDim idLen c₀ k₀ hlen c reqB st
          hinv fid μs basis hfid hμs hdec hval
    · simp only [hval, Bool.false_eq_true, ↓reduceIte]
      exact LHSSimStepBound.refl hinv

/-! ### Extraction postprocessor and uniform strict-PPT `CoCDHAdversary` reduction -/

/-- Resolved simulator hash entry `(coeffV, coeffG, elemWord)` for `(fid, j)`. -/
structure LHSResolvedTag where
  /-- Exponent on challenge element `v₀`. -/
  coeffV : ℕ
  /-- Exponent on generator `g₀`. -/
  coeffG : ℕ
  /-- Encoded `P.G₀` element `coeffV • v₀ + coeffG • g₀`. -/
  elemWord : List Bool
  deriving DecidableEq

/-- Framed binary encoding of `LHSResolvedTag`. -/
private enc_structure encLHSResolvedTag : LHSResolvedTag where
  coeffV : encNat,
  coeffG : encNat,
  elemWord : encBits

/-- Resolve `(coeffV, coeffG, elemWord)` for `(fid, j)` using cached entries from
`table` or the supplied candidate exponents `(cs[j], es[j])`. -/
@[expose] def lhsResolveTag (P : DecodablePairingGroupFamily) (c : LHSSimCaller P)
    (table : List LHSHashWordEntry) (fid : List Bool) (j : ℕ) (cs es : List ℕ) :
    LHSResolvedTag :=
  let hits := lhsLookupSimHash table fid j
  if hits.isEmpty then
    let cv := modOrder (P.G₀.order c.desc) (cs.getD j 0)
    let cg := modOrder (P.G₀.order c.desc) (es.getD j 0)
    ⟨cv, cg, lhsHashWordOfExps P c.desc c.v₀Word cv cg⟩
  else
    let e := hits.headD ⟨[], 0, 0, 0, []⟩
    ⟨e.coeffV, e.coeffG, e.elemWord⟩

/-- Dot product modulo `q` (`0` when `q = 0`) of two natural-number lists. -/
@[expose] def dotMod (q : ℕ) (xs ys : List ℕ) : ℕ :=
  (xs.zip ys).foldl (fun acc p => modOrder q (acc + p.1 * p.2)) 0

/-- Coordinatewise difference `(w_i + q - s_i % q) % q` (or `0` when `q = 0`). -/
@[expose] def vecSubMod (q : ℕ) (ws sub : List ℕ) : List ℕ :=
  (ws.zip sub).map fun p => if q = 0 then 0 else (p.1 + q - p.2 % q) % q

/-- Deterministic verification check inside the simulator extraction postprocessor. -/
@[expose] def lhsVerifySim (P : DecodablePairingGroupFamily) (c : LHSSimCaller P)
    (hWords : List (List Bool)) (forgery : LHSWordForgery) : Bool :=
  let hVec := P.G₀.add (c.desc, wordLinearComb₀ P c.desc forgery.vec.data c.gensEnc,
    wordLinearComb₀ P c.desc forgery.vec.coeff hWords)
  let g₁Word := P.G₁.encode c.desc (P.G₁.generator c.desc)
  c.gensEnc.all (fun w => P.isElem₀ (c.desc, w)) &&
    forgery.vec.isValid c.gensEnc.length hWords.length &&
    P.isElem₀ (c.desc, forgery.signature) &&
    decide (P.pairEncoded (c.desc, forgery.signature, g₁Word) =
      P.pairEncoded (c.desc, hVec, c.u₁Word))

/-- Type-1 (`id*` never signed) co-CDH extraction returning an encoded `P.G₀` word. -/
@[expose] def lhsExtractType1 (P : DecodablePairingGroupFamily) (c : LHSSimCaller P)
    (resolved : List LHSResolvedTag) (forgery : LHSWordForgery) : List Bool :=
  let q := P.G₀.order c.desc
  let u₀G := P.elem₀OrZero c.desc c.u₀Word
  let A := modOrder q (dotMod q forgery.vec.data c.aList +
    dotMod q forgery.vec.coeff (resolved.map LHSResolvedTag.coeffV))
  let B := modOrder q (dotMod q forgery.vec.data c.bList +
    dotMod q forgery.vec.coeff (resolved.map LHSResolvedTag.coeffG))
  if A = 0 then P.G₀.encode c.desc 0
  else
    let invA := BinaryGcd.modInv A q
    let diff := P.G₀.add (c.desc, P.elem₀OrZero c.desc forgery.signature,
      lhsNegWord₀ P c.desc (P.G₀.smul (c.desc, B, u₀G)))
    P.G₀.smul (c.desc, invA, diff)

/-- Type-2 (`id*` signed in `se`) co-CDH extraction returning an encoded `P.G₀` word. -/
@[expose] def lhsExtractType2 (P : DecodablePairingGroupFamily) (c : LHSSimCaller P)
    (se : LHSSignedWordEntry) (forgery : LHSWordForgery) : List Bool :=
  let q := P.G₀.order c.desc
  let u₀G := P.elem₀OrZero c.desc c.u₀Word
  let combRow := wordVecLinComb q c.gensEnc.length forgery.vec.coeff se.basis
  let Δs := vecSubMod q forgery.vec.data combRow
  let A := dotMod q Δs c.aList
  let B := dotMod q Δs c.bList
  if A = 0 then P.G₀.encode c.desc 0
  else
    let invA := BinaryGcd.modInv A q
    let σComb := wordLinearComb₀ P c.desc forgery.vec.coeff se.sigs
    let σDiff := P.G₀.add (c.desc, P.elem₀OrZero c.desc forgery.signature,
      lhsNegWord₀ P c.desc σComb)
    let finalDiff := P.G₀.add (c.desc, σDiff,
      lhsNegWord₀ P c.desc (P.G₀.smul (c.desc, B, u₀G)))
    P.G₀.smul (c.desc, invA, finalDiff)

/-- Combined co-CDH extraction postprocessor mapping `(caller, (forgery, st), cs, es)` to an
encoded `P.G₀.Carrier caller.desc` word. -/
@[expose] def lhsExtractFromSim (P : DecodablePairingGroupFamily) (tagDim : ℕ → ℕ)
    (c : LHSSimCaller P) (out : LHSWordForgery × LHSSimState) (cs es : List ℕ) : List Bool :=
  let m := tagDim c.secParam
  let resolved := (List.range m).map fun j =>
    lhsResolveTag P c out.2.hashTable out.1.id j cs es
  let hWords := resolved.map LHSResolvedTag.elemWord
  if !(lhsVerifySim P c hWords out.1) || out.2.collided then
    P.G₀.encode c.desc 0
  else
    let signedHits := out.2.signedTable.filter fun e => decide (e.fid = out.1.id)
    let raw :=
      if signedHits.isEmpty then lhsExtractType1 P c resolved out.1
      else lhsExtractType2 P c (signedHits.headD ⟨[], [], []⟩) out.1
    P.elem₀OrZero c.desc raw

/-- Uniform strict-PPT `CoCDHAdversary` reducing `LHSSecure` to `PrimeOrderGroupFamily.CoCDH`. -/
@[expose] noncomputable def lhsToCoCDHAdversary (P : DecodablePairingGroupFamily)
    (dataDim tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) :
    P.G₀.CoCDHAdversary P.G₁ :=
  fun n desc u₀ u₁ v₀ => do
    let aList ← OracleComp.replicate (dataDim n) (P.G₀.sampleExp n desc)
    let bList ← OracleComp.replicate (dataDim n) (P.G₀.sampleExp n desc)
    let u₀Word := P.G₀.encode desc u₀
    let u₁Word := P.G₁.encode desc u₁
    let v₀Word := P.G₀.encode desc v₀
    let g₀Word := P.G₀.encode desc (P.G₀.generator desc)
    let gensEnc := (aList.zip bList).map fun ⟨a, b⟩ =>
      P.G₀.add (desc, P.G₀.smul (desc, a, v₀Word), P.G₀.smul (desc, b, g₀Word))
    let caller : LHSSimCaller P :=
      ⟨n, desc, u₀Word, u₁Word, v₀Word, aList, bList, gensEnc⟩
    let pkWord := encLHSWordPublicKey P.G₀ ⟨desc, gensEnc, u₁Word⟩
    let out ← ProbOracleComp.runState (adversary n pkWord) (lhsSimOracle tagDim idLen P caller)
      |>.run ⟨[], [], [], false⟩
    let cs ← OracleComp.replicate (tagDim n) (P.G₀.sampleExp n desc)
    let es ← OracleComp.replicate (tagDim n) (P.G₀.sampleExp n desc)
    return (P.decode₀ desc (lhsExtractFromSim P tagDim caller out cs es)).getD 0

@[fun_prop] private theorem computableInPolyTime_lhsResolveTag
    (P : DecodablePairingGroupFamily) {α : Type} {enc : α ↪ List Bool}
    {c : α → LHSSimCaller P} {ht : α → List LHSHashWordEntry}
    {fid : α → List Bool} {j : α → ℕ} {cs es : α → List ℕ}
    (hc : ComputableInPolyTime c enc (encLHSSimCaller P))
    (hht : ComputableInPolyTime ht enc (encList encLHSHashWordEntry))
    (hfid : ComputableInPolyTime fid enc encBits)
    (hj : ComputableInPolyTime j enc encUnary)
    (hcs : ComputableInPolyTime cs enc (encList encNat))
    (hes : ComputableInPolyTime es enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => lhsResolveTag P (c x) (ht x) (fid x) (j x) (cs x) (es x)) enc
      encLHSResolvedTag := by
  realize_ppt [lhsResolveTag]

@[fun_prop] private theorem computableInPolyTime_dotMod {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {xs ys : α → List ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (hxs : ComputableInPolyTime xs enc (encList encNat))
    (hys : ComputableInPolyTime ys enc (encList encNat)) :
    ComputableInPolyTime (fun x => dotMod (q x) (xs x) (ys x)) enc encNat := by
  let inv (x : α) (acc : ℕ) : Prop := acc ≤ q x
  exact ComputableInPolyTime.foldlWith_inv (encA := encProd encNat encNat)
    (step := fun (q acc : ℕ) (p : ℕ × ℕ) => modOrder q (acc + p.1 * p.2))
    hq (by realize_ppt) (.const 0) (by realize_ppt) inv
    (fun _ => Nat.zero_le _)
    (fun x _ _ _ _ => by
      dsimp only [inv, modOrder]
      split_ifs with hq0
      · exact Nat.zero_le _
      · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hq0)).le)
    (by growth_poly) (fun _ _ h => length_encNat_mono h)

@[fun_prop] private theorem computableInPolyTime_vecSubMod {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {ws sub : α → List ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (hws : ComputableInPolyTime ws enc (encList encNat))
    (hsub : ComputableInPolyTime sub enc (encList encNat)) :
    ComputableInPolyTime (fun x => vecSubMod (q x) (ws x) (sub x)) enc (encList encNat) := by
  realize_ppt [vecSubMod]

@[fun_prop] private theorem computableInPolyTime_lhsVerifySim
    (P : DecodablePairingGroupFamily) {α : Type} {enc : α ↪ List Bool}
    {c : α → LHSSimCaller P} {hw : α → List (List Bool)} {fg : α → LHSWordForgery}
    (hc : ComputableInPolyTime c enc (encLHSSimCaller P))
    (hhw : ComputableInPolyTime hw enc (encList encBits))
    (hfg : ComputableInPolyTime fg enc encLHSWordForgery) :
    ComputableInPolyTime (fun x => lhsVerifySim P (c x) (hw x) (fg x)) enc encBool := by
  have := P.computableInPolyTime_isElem₀
  have := P.computableInPolyTime_pairEncoded
  have := P.G₁.computableInPolyTime_encode_generator
    (ComputableInPolyTime.id' (encIn := P.G₀.encDesc))
  realize_ppt [lhsVerifySim, LHSTaggedWord.isValid]

@[fun_prop] private theorem computableInPolyTime_lhsExtractType1
    (P : DecodablePairingGroupFamily) {α : Type} {enc : α ↪ List Bool}
    {c : α → LHSSimCaller P} {res : α → List LHSResolvedTag} {fg : α → LHSWordForgery}
    (hc : ComputableInPolyTime c enc (encLHSSimCaller P))
    (hres : ComputableInPolyTime res enc (encList encLHSResolvedTag))
    (hfg : ComputableInPolyTime fg enc encLHSWordForgery) :
    ComputableInPolyTime (fun x => lhsExtractType1 P (c x) (res x) (fg x)) enc encBits := by
  have := P.G₀.computableInPolyTime_encode_zero
    (ComputableInPolyTime.id' (encIn := P.G₀.encDesc))
  realize_ppt [lhsExtractType1]

@[fun_prop] private theorem computableInPolyTime_lhsExtractType2
    (P : DecodablePairingGroupFamily) {α : Type} {enc : α ↪ List Bool}
    {c : α → LHSSimCaller P} {se : α → LHSSignedWordEntry} {fg : α → LHSWordForgery}
    (hc : ComputableInPolyTime c enc (encLHSSimCaller P))
    (hse : ComputableInPolyTime se enc encLHSSignedWordEntry)
    (hfg : ComputableInPolyTime fg enc encLHSWordForgery) :
    ComputableInPolyTime (fun x => lhsExtractType2 P (c x) (se x) (fg x)) enc encBits := by
  have := P.G₀.computableInPolyTime_encode_zero
    (ComputableInPolyTime.id' (encIn := P.G₀.encDesc))
  realize_ppt [lhsExtractType2]

private theorem computableInPolyTime_lhsExtractFromSim (P : DecodablePairingGroupFamily)
    (tagDim : ℕ → ℕ)
    (hm : ComputableInPolyTime tagDim encUnary encUnary) :
    ComputableInPolyTime
      (fun p : LHSSimCaller P × ((LHSWordForgery × LHSSimState) × (List ℕ × List ℕ)) =>
        let (c, out, cs, es) := p
        P.elem₀OrZero c.desc (lhsExtractFromSim P tagDim c out cs es))
      (encProd (encLHSSimCaller P)
        (encProd (encProd encLHSWordForgery encLHSSimState)
          (encProd (encList encNat) (encList encNat))))
      encBits := by
  have := P.G₀.computableInPolyTime_encode_zero
    (ComputableInPolyTime.id' (encIn := P.G₀.encDesc))
  realize_ppt [lhsExtractFromSim]

/-- Stage 1 of `lhsToCoCDHAdversary`: sample simulator exponents and build `LHSSimCaller`. -/
private noncomputable def lhsSimCallerGen (P : DecodablePairingGroupFamily) (dataDim : ℕ → ℕ)
    (x : P.G₀.CoCDHInput P.G₁) : ProbComp (LHSSimCaller P) := do
  let aList ← OracleComp.replicate (dataDim x.secParam)
    (P.G₀.sampleExp x.secParam x.groupParameters)
  let bList ← OracleComp.replicate (dataDim x.secParam)
    (P.G₀.sampleExp x.secParam x.groupParameters)
  let u₀Word := P.G₀.encode x.groupParameters x.leftZero
  let u₁Word := P.G₁.encode x.groupParameters x.leftOne
  let v₀Word := P.G₀.encode x.groupParameters x.rightZero
  let g₀Word := P.G₀.encode x.groupParameters (P.G₀.generator x.groupParameters)
  let gensEnc := (aList.zip bList).map fun ⟨a, b⟩ =>
    P.G₀.add (x.groupParameters, P.G₀.smul (x.groupParameters, a, v₀Word),
      P.G₀.smul (x.groupParameters, b, g₀Word))
  return ⟨x.secParam, x.groupParameters, u₀Word, u₁Word, v₀Word, aList, bList, gensEnc⟩

/-- Stage 2 of `lhsToCoCDHAdversary`: execute the adversary against `lhsSimOracle` and draw
fallback tag exponents `(cs, es)`. -/
private noncomputable def lhsSimCallerRun (P : DecodablePairingGroupFamily)
    (tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (c : LHSSimCaller P) :
    ProbComp ((LHSWordForgery × LHSSimState) × (List ℕ × List ℕ)) := do
  let pkWord := encLHSWordPublicKey P.G₀ ⟨c.desc, c.gensEnc, c.u₁Word⟩
  let out ← ProbOracleComp.runState (adversary c.secParam pkWord)
    (lhsSimOracle tagDim idLen P c) |>.run ⟨[], [], [], false⟩
  let cs ← OracleComp.replicate (tagDim c.secParam) (P.G₀.sampleExp c.secParam c.desc)
  let es ← OracleComp.replicate (tagDim c.secParam) (P.G₀.sampleExp c.secParam c.desc)
  return (out, cs, es)

open PrimeOrderGroupFamily in
private theorem isPPTOn_lhsSimCaller (P : DecodablePairingGroupFamily) (dataDim : ℕ → ℕ)
    (hd : ComputableInPolyTime dataDim encUnary encUnary) :
    IsPPTOn (P.G₀.encCoCDHInput P.G₁) (encLHSSimCaller P) (lhsSimCallerGen P dataDim) := by
  have : IsPPTOn (encProd encUnary P.G₀.encDesc) encNat (fun p => P.G₀.sampleExp p.1 p.2) :=
    P.G₀.isPPTOn_sampleExp (by realize_ppt) (by realize_ppt)
  have := P.G₀.computableInPolyTime_encode_generator
    (ComputableInPolyTime.id' (encIn := P.G₀.encDesc))
  realize_ppt [lhsSimCallerGen]

private theorem isPPTOn_lhsSimCallerRun (P : DecodablePairingGroupFamily) {tagDim idLen : ℕ → ℕ}
    (hm : ComputableInPolyTime tagDim encUnary encUnary)
    (hidLen : ComputableInPolyTime idLen encUnary encUnary)
    {adversary : LHSAdversary} (hadv : IsOraclePPT encLHSWordForgery adversary) :
    IsPPTOn (encLHSSimCaller P)
      (encProd (encProd encLHSWordForgery encLHSSimState)
        (encProd (encList encNat) (encList encNat)))
      (lhsSimCallerRun P tagDim idLen adversary) := by
  obtain ⟨c₀, k₀, hlen₀⟩ := P.G₀.exists_length_encode_le
  let inv (c : LHSSimCaller P) (st : LHSSimState) : Prop :=
    ∀ e ∈ st.hashTable, e.elemWord.length ≤ encBound₀Fn P c₀ k₀ c.desc
  have hprep : ComputableInPolyTime
      (fun c : LHSSimCaller P =>
        (c.secParam, encLHSWordPublicKey P.G₀ ⟨c.desc, c.gensEnc, c.u₁Word⟩))
      (encLHSSimCaller P) (encProd encUnary encBits) := by
    realize_ppt
  -- Lift step-wise `LHSSimStepBound` into the `isPPTOn_runState` preservation obligation.
  have hpres : ∀ (c : LHSSimCaller P) (req : Bool × List Bool) (st : LHSSimState),
      inv c st → ∀ result ∈ (lhsSimOracle tagDim idLen P c req st).eval.support,
        inv c result.2 ∧ result.1.length ≤ lhsSimRes P tagDim idLen c₀ k₀ c req.2 ∧
        (encLHSSimState result.2).length ≤
          (encLHSSimState st).length + lhsSimRes P tagDim idLen c₀ k₀ c req.2 := by
    intro c req st hst result hmem
    supp_cases hmem [lhsSimOracle] with ⟨r, hr, rfl⟩
    obtain ⟨hfid, hμs⟩ := mem_support_lhsSimSample hr
    rcases hc : st.collided with _ | _
    · rcases req with ⟨_ | _, reqB⟩
      · have hb := lhsSimOracle_preserves_sign P tagDim idLen c₀ k₀ hlen₀ c reqB st hc hst
          r.r1 r.r2 r.fid r.mus hfid hμs
        exact ⟨hb.inv, hb.out_le, hb.state_le⟩
      · have hb := lhsSimOracle_preserves_hash P tagDim idLen c₀ k₀ hlen₀ c reqB st hc hst
          r.r1 r.r2 r.fid r.mus
        exact ⟨hb.inv, hb.out_le, hb.state_le⟩
    · simp only [lhsSimStep, lhsSimGenStep, hc, ↓reduceIte]
      exact ⟨hst, Nat.zero_le _, Nat.le_add_right _ _⟩
  have hrun := IsOraclePPT.isPPTOn_runState hadv hprep
    (isPPTOn_lhsSimOracle P tagDim idLen hm hidLen)
    (.const (⟨[], [], [], false⟩ : LHSSimState)) inv (fun _ _ h => by cases h)
    (computableInPolyTime_lhsSimRes P tagDim idLen hm hidLen c₀ k₀) hpres
  have : IsPPTOn (encProd encUnary P.G₀.encDesc) encNat (fun p => P.G₀.sampleExp p.1 p.2) :=
    P.G₀.isPPTOn_sampleExp (by realize_ppt) (by realize_ppt)
  realize_ppt [lhsSimCallerRun]

/-- **Word-level uniform strict-PPT certificate** for the simulator and extraction pipeline
underlying `lhsToCoCDHAdversary` before wrapping output words through `P.decode₀`. -/
theorem isPPTOn_lhsToCoCDHWord (P : DecodablePairingGroupFamily)
    {dataDim tagDim idLen : ℕ → ℕ}
    (hd : ComputableInPolyTime dataDim encUnary encUnary)
    (hm : ComputableInPolyTime tagDim encUnary encUnary)
    (hidLen : ComputableInPolyTime idLen encUnary encUnary)
    {adversary : LHSAdversary} (hadv : IsOraclePPT encLHSWordForgery adversary) :
    IsPPTOn (P.G₀.encCoCDHInput P.G₁) encBits fun x =>
      let n := x.secParam
      let desc := x.groupParameters
      do
        let aList ← OracleComp.replicate (dataDim n) (P.G₀.sampleExp n desc)
        let bList ← OracleComp.replicate (dataDim n) (P.G₀.sampleExp n desc)
        let u₀Word := P.G₀.encode desc x.leftZero
        let u₁Word := P.G₁.encode desc x.leftOne
        let v₀Word := P.G₀.encode desc x.rightZero
        let g₀Word := P.G₀.encode desc (P.G₀.generator desc)
        let gensEnc := (aList.zip bList).map fun ⟨a, b⟩ =>
          P.G₀.add (desc, P.G₀.smul (desc, a, v₀Word), P.G₀.smul (desc, b, g₀Word))
        let caller : LHSSimCaller P := ⟨n, desc, u₀Word, u₁Word, v₀Word, aList, bList, gensEnc⟩
        let pkWord := encLHSWordPublicKey P.G₀ ⟨desc, gensEnc, u₁Word⟩
        let out ← ProbOracleComp.runState (adversary n pkWord) (lhsSimOracle tagDim idLen P caller)
          |>.run ⟨[], [], [], false⟩
        let cs ← OracleComp.replicate (tagDim n) (P.G₀.sampleExp n desc)
        let es ← OracleComp.replicate (tagDim n) (P.G₀.sampleExp n desc)
        return P.elem₀OrZero desc (lhsExtractFromSim P tagDim caller out cs es) := by
  refine (((isPPTOn_lhsSimCaller P dataDim hd).bind
    (isPPTOn_lhsSimCallerRun P hm hidLen hadv).keep_input).map
    (computableInPolyTime_lhsExtractFromSim P tagDim hm)).congr fun x => ?_
  dsimp only [lhsSimCallerGen, lhsSimCallerRun]
  simp only [pmf_norm]

end Cslib.Crypto.LinearHomomorphicSig
