/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability
public import CslibFrontier.Crypto.Computational.DiffieHellman
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT

/-!
# Computational signer anonymity of word-level LSAG signatures under DDH

This file formalizes an **unregistered intermediate step** toward the signer-anonymity theorem of
Liu, Wei, and Wong (*Linkable Spontaneous Anonymous Group Signature for Ad Hoc Groups*, ACISP 2004,
tracked in `#5293`, `#640`) for the word-level LSAG scheme of
`CslibFrontier/Crypto/Computational/LinkableRingSig/Scheme.lean`, proved under the Decisional
Diffie–Hellman assumption `PrimeOrderGroupFamily.DDH` in the fixed-tag-base, no-`Corrupt` model.

## Security model and proof overview

1. **Challenge and two-stage game (`WordLSAGAnonAdversary`, `lsagAnonGame`)**: after generating a
   fixed setup tag base `hWord ← lsagTagBaseGen n d` (rather than per-ring `H₂(ring)`) and honest
   key pairs `keyPairs ← lsagKeysGen L n d`, the first stage receives `(n, ⟨d, hWord, pkList⟩)` and
   adaptive access to `Hash` and `Sign` (`lsagWordROHandler`, with no adaptive `Corrupt` oracle),
   returning a challenge `(ring, msg, idx0, idx1)` and saved state word. If both `idx0` and `idx1`
   pass `lsagSignPrecheck`, both keys belong to `pkList`, and neither was queried to `Sign` in
   Phase 1, the challenger signs using `keyPairs` at index `if bit then idx1 else idx0`, and Phase 2
   receives `(n, state, sig)` with `lsagRestrictedWordROHandler` forbidding future `Sign` queries on
   `{pk0, pk1}`.
2. **Idealized random oracle (`lsagAnonIdealGame`)**: replaces `lsagTagBaseGen`, `lsagKeysGen`,
   Phase 1/Phase 2 `lsagRestrictedWordROHandler`, and the challenge `lsagSignWord` by keyless
   ideal simulation `lsagSignIdeal` with error negligible in `n` (`closeTo_lsagAnonGame_ideal`).
3. **Single-secret Multi-DDH reduction (`lsagAnonToMultiDDH`)**: reduces directly to
   `PrimeOrderGroupFamily.SingleSecretMultiDDH` (`DDH.singleSecretMultiDDH`): given `(d, u, pairs)`
   with `pairs = [(v_i, w_i)]`, set `hWord := encode d u` and `pkKeyImgs := pairs.map (encode d)`.
   * In `singleSecretMultiDDHRealGame`, `u = β • g` and `pairs_i = (sk_i • g, (β * sk_i) • g)`
     with `keyImg_i = β • pk_i`, matching `lsagAnonIdealGame` up to negligible bad-event error.
   * In `singleSecretMultiDDHRandomGame`, `pairs_i = (x_i • g, y_i • g)` yield independent uniform
     key images, and swapping `y_i` at the two challenge indices equates `bit = false` and
     `bit = true` with zero distinguishing advantage.

## Main definitions

* `Cslib.Crypto.WordLSAGAnonChallenge`, `encWordLSAGAnonChallenge`:
  challenge data for word-level LSAG signer anonymity.
* `Cslib.Crypto.WordLSAGAnonAdversary`, `WordLSAGAnonAdversary.IsPPT`:
  two-stage adaptive word-ROM anonymity adversary and its uniform strict-PPT predicate.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagAnonChallengeValid`,
  `lsagAnonGame`, `LSAGFixedBaseNoCorruptAnonSecure`: word-level LSAG signer anonymity game and
  fixed-base, no-`Corrupt` asymptotic security.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.DDH.lsagFixedBaseNoCorruptAnonSecure`: word-level LSAG signer
  anonymity in the fixed-tag-base, no-`Corrupt` shared random-oracle model under
  `PrimeOrderGroupFamily.DDH` (toward Liu–Wei–Wong, ACISP 2004, `#5293`, `#640`).

## References

This formalization provides an intermediate word-level signer anonymity theorem toward Liu, Wei,
and Wong (ACISP 2004, tracked in `#5293`, `#640`) in the fixed setup tag-base (`h` vs. `H₂(ring)`),
no-`Corrupt` model under `PrimeOrderGroupFamily.DDH`, without registering additional assumptions or
bibliographic entries.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM OracleComp
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Word-level LSAG signer anonymity game -/

/-- Challenge `(ring, msg, idx0, idx1)` output by Phase 1 of an LSAG anonymity adversary. -/
@[ext]
structure WordLSAGAnonChallenge where
  /-- Encoded public-key ring for the challenge signature. -/
  ring : List (List Bool)
  /-- Message bit word to be signed in the challenge. -/
  msg : List Bool
  /-- First honest signer index in `ring`. -/
  idx0 : ℕ
  /-- Second honest signer index in `ring`. -/
  idx1 : ℕ
  deriving DecidableEq

/-- Framed word encoding of `WordLSAGAnonChallenge`. -/
enc_structure encWordLSAGAnonChallenge : WordLSAGAnonChallenge where
  ring : (encList encBits), msg : encBits, idx0 : encUnary, idx1 : encUnary

/-- Two-stage adaptive word-ROM adversary for LSAG signer anonymity. -/
structure WordLSAGAnonAdversary (F : DecodablePrimeOrderGroupFamily) where
  /-- Phase 1: choose challenge `(ring, msg, idx0, idx1)` and saved state word. -/
  choose : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool (WordLSAGAnonChallenge × List Bool)
  /-- Phase 2: given `(n, state, sig)`, output a distinguishing bit. -/
  guess : ℕ × List Bool × WordLSAGSig → FunctionOracleComp Bool Bool

/-- Uniform strict oracle-PPT certificate for both stages of a `WordLSAGAnonAdversary`. -/
structure WordLSAGAnonAdversary.IsPPT {F : DecodablePrimeOrderGroupFamily}
    (adv : WordLSAGAnonAdversary F) : Prop where
  /-- Phase 1 is uniform strict oracle PPT. -/
  choosePPT : IsOraclePPTOn (encProd encUnary (encWordLSAGPublicInput F))
    (encProd encWordLSAGAnonChallenge encBits) adv.choose
  /-- Phase 2 is uniform strict oracle PPT. -/
  guessPPT : IsOraclePPTOn (encProd encUnary (encProd encBits encWordLSAGSig))
    encBool adv.guess

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

/-- Challenge admissibility predicate for LSAG anonymity: both indices pass `lsagSignPrecheck`,
both corresponding public keys belong to `pkList`, and neither was signed for in Phase 1. -/
@[expose] def lsagAnonChallengeValid (d : F.Desc) (hWord : List Bool)
    (pkList : List (List Bool)) (st1 : LSAGOracleState) (chal : WordLSAGAnonChallenge) : Bool :=
  F.lsagSignPrecheck d hWord chal.ring chal.idx0 &&
  F.lsagSignPrecheck d hWord chal.ring chal.idx1 &&
  let pk0 := chal.ring.getD chal.idx0 []
  let pk1 := chal.ring.getD chal.idx1 []
  pkList.contains pk0 && pkList.contains pk1 &&
  !st1.signedHonestKeys.contains pk0 && !st1.signedHonestKeys.contains pk1

/-- Word-level LSAG signer anonymity game parameterized by `bit ∈ {false, true}`. -/
@[expose] noncomputable def lsagAnonGame (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    (adv : WordLSAGAnonAdversary F) (bit : Bool) (n : ℕ) : Game := do
  let d ← setup n
  let hWord ← ProbComp.eval (F.lsagTagBaseGen n d)
  let keyPairs ← ProbComp.eval (F.lsagKeysGen (ringSize n) n d)
  let pkList := keyPairs.map Prod.fst
  let res1 ← ProbOracleComp.runWith
    (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
    (adv.choose (n, ⟨d, hWord, pkList⟩)) {}
  let (chal, advState) := res1.1
  if F.lsagAnonChallengeValid d hWord pkList res1.2 chal then
    let pk0 := chal.ring.getD chal.idx0 []
    let pk1 := chal.ring.getD chal.idx1 []
    let idx := if bit then chal.idx1 else chal.idx0
    let pk := chal.ring.getD idx []
    match keyPairs.find? (fun p => p.1 == pk) with
    | some (_, skWord) =>
      let sigRes ← ProbOracleComp.runWith
        (fun (q : Bool × List Bool) s => lsagHashStep (chalBits n) q.2 s)
        (F.lsagSignWord n d (chalBits n) hWord chal.ring chal.msg idx skWord) res1.2.table
      let res2 ← ProbOracleComp.runWith
        (F.lsagRestrictedWordROHandler n d (chalBits n) hWord keyPairs
          (fun k => k == pk0 || k == pk1))
        (adv.guess (n, advState, sigRes.1)) { res1.2 with table := sigRes.2 }
      return res2.1
    | none => return false
  else
    return false

/-- Asymptotic word-level LSAG signer anonymity in the fixed-tag-base (`h` vs. `H₂(ring)`),
no-`Corrupt` shared random-oracle model (intermediate step toward Liu–Wei–Wong, ACISP 2004, `#5293`,
`#640`). -/
@[expose] def LSAGFixedBaseNoCorruptAnonSecure (setup : ℕ → PMF F.Desc)
    (ringSize chalBits : ℕ → ℕ) : Prop :=
  ∀ adv : WordLSAGAnonAdversary F, adv.IsPPT →
    Negligible fun n =>
      Game.advantage (F.lsagAnonGame setup ringSize chalBits adv false n)
        (F.lsagAnonGame setup ringSize chalBits adv true n)

/-! ### DDH distinguisher and uniform strict-PPT certificate -/

private noncomputable def lsagAnonHashSim (m : ℕ) (x : List Bool)
    (table : List (List Bool × List Bool)) :
    ProbComp (List Bool × List (List Bool × List Bool)) := do
  let c ← BitString.sampleList m
  let opt := table.find? fun p => p.1 == x
  return opt.elim (c, (x, c) :: table) (fun kv => (kv.2, table))

private noncomputable def lsagAnonSimHandler (n : ℕ) (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (pkKeyImgs : List (List Bool × List Bool)) (forbid : List Bool → Bool) :
    Bool × List Bool → StateT LSAGOracleState ProbComp (List Bool)
  | (true, x), st => do
    let res ← lsagAnonHashSim m x st.table
    return (res.1, { st with table := res.2 })
  | (false, reqWord), st =>
    let req := decoderWordLSAGSignReq.decode reqWord
    let pk := req.ring.getD req.signerIdx []
    let opt := pkKeyImgs.find? fun p => p.1 == pk
    if !forbid pk && F.lsagSignPrecheck d hWord req.ring req.signerIdx && opt.isSome then do
      let res ← F.lsagSampleIdealSign n d m hWord (opt.getD ([], [])).2
        req.ring req.msg st.table
      return (encWordLSAGSig res.1,
        { table := res.2
          signedPairs := (req.ring, req.msg) :: st.signedPairs
          signedHonestKeys := pk :: st.signedHonestKeys })
    else pure ([], st)

private noncomputable def lsagAnonToMultiDDH (chalBits : ℕ → ℕ)
    (adv : WordLSAGAnonAdversary F) (bit : Bool) :
    F.toPrimeOrderGroupFamily.SingleSecretMultiDDHDistinguisher := fun n d u pairs => do
  let hWord := F.encode d u
  let m := chalBits n
  let pkKeyImgs := pairs.map fun p => (F.encode d p.1, F.encode d p.2)
  let pkList := pkKeyImgs.map Prod.fst
  let res1 ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (F.lsagAnonSimHandler n d m hWord pkKeyImgs (fun _ => false)))
    (adv.choose (n, ⟨d, hWord, pkList⟩))).run {}
  let chal := res1.1.1
  let pk0 := chal.ring.getD chal.idx0 []
  let pk1 := chal.ring.getD chal.idx1 []
  let pk := chal.ring.getD (if bit then chal.idx1 else chal.idx0) []
  let opt := pkKeyImgs.find? fun p => p.1 == pk
  if F.lsagAnonChallengeValid d hWord pkList res1.2 chal && opt.isSome then
    let sigRes ← F.lsagSampleIdealSign n d m hWord (opt.getD ([], [])).2
      chal.ring chal.msg res1.2.table
    let res2 ← (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (F.lsagAnonSimHandler n d m hWord pkKeyImgs (fun k => k == pk0 || k == pk1)))
      (adv.guess (n, res1.1.2, sigRes.1))).run { res1.2 with table := sigRes.2 }
    return res2.1
  else
    return false

private structure LSAGAnonSimCtx (F : DecodablePrimeOrderGroupFamily) where
  secParam : ℕ
  desc : F.Desc
  chalBits : ℕ
  tagBase : List Bool
  pkKeyImgs : List (List Bool × List Bool)
  forbidKeys : List (List Bool)

private enc_structure encLSAGAnonSimCtx (F : DecodablePrimeOrderGroupFamily) :
    LSAGAnonSimCtx F where
  secParam : encUnary, desc : F.encDesc, chalBits : encUnary, tagBase : encBits,
  pkKeyImgs : (encList (encProd encBits encBits)), forbidKeys : (encList encBits)

private abbrev AnonDDHW (F : PrimeOrderGroupFamily) :=
  ℕ × F.Desc × List Bool × List (List Bool × List Bool)

private abbrev encAnonDDHW (F : PrimeOrderGroupFamily) : AnonDDHW F ↪ List Bool :=
  encProd encUnary (encProd F.encDesc (encProd encBits (encList (encProd encBits encBits))))

private theorem computableInPolyTime_multiDDHToWord :
    ComputableInPolyTime
      (fun x : F.toPrimeOrderGroupFamily.SingleSecretMultiDDHInput =>
        (x.secParam, x.groupParameters, F.encode x.groupParameters x.leftPublic,
          x.pairs.map fun p => (F.encode x.groupParameters p.1, F.encode x.groupParameters p.2)))
      F.toPrimeOrderGroupFamily.encSingleSecretMultiDDHInput
      (encAnonDDHW F.toPrimeOrderGroupFamily) :=
  (ComputableInPolyTime.id'
    (encIn := F.toPrimeOrderGroupFamily.encSingleSecretMultiDDHInput)).of_enc_eq fun x => by
    simp only [PrimeOrderGroupFamily.encSingleSecretMultiDDHInput_apply, encAnonDDHW,
      encProd_apply, PrimeOrderGroupFamily.encList_encCarrierPair]
    rfl

private theorem lsagAnonHashSim_isPPT :
    IsPPTOn (encProd encUnary (encProd encBits (encList (encProd encBits encBits))))
      (encProd encBits (encList (encProd encBits encBits)))
      (fun p => lsagAnonHashSim p.1 p.2.1 p.2.2) := by
  have hc : IsPPTOn (encProd encUnary (encProd encBits (encList (encProd encBits encBits))))
      encBits (fun p : ℕ × List Bool × List (List Bool × List Bool) =>
        BitString.sampleList p.1) :=
    ComputableInPolyTime.sampleList (by fun_prop)
  have hfind : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List (List Bool × List Bool)) × List Bool =>
        p.1.2.2.find? fun kv => kv.1 == p.1.2.1)
      (encProd (encProd encUnary (encProd encBits (encList (encProd encBits encBits)))) encBits)
      (encSilentOption (encProd encBits encBits)) :=
    ComputableInPolyTime.findWithInput (by fun_prop) (by fun_prop)
  have helim : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List (List Bool × List Bool)) × List Bool =>
        (p.1.2.2.find? fun kv => kv.1 == p.1.2.1).elim
          (p.2, (p.1.2.1, p.2) :: p.1.2.2) (fun kv => (kv.2, p.1.2.2)))
      (encProd (encProd encUnary (encProd encBits (encList (encProd encBits encBits)))) encBits)
      (encProd encBits (encList (encProd encBits encBits))) :=
    ComputableInPolyTime.optionElimWithInput hfind (by fun_prop) (by fun_prop)
  exact (hc.map_with (f := fun p c =>
    (p.2.2.find? fun kv => kv.1 == p.2.1).elim (c, (p.2.1, c) :: p.2.2) fun kv => (kv.2, p.2.2))
    helim).congr fun p => by
    simp only [lsagAnonHashSim, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]; rfl

private theorem lsagAnonHashSim_growth {m : ℕ} {x : List Bool}
    {table : List (List Bool × List Bool)} {ans : List Bool}
    {table' : List (List Bool × List Bool)}
    (hmem : (ans, table') ∈ (ProbComp.eval (lsagAnonHashSim m x table)).support) :
    (encList (encProd encBits encBits) table').length ≤
      (encList (encProd encBits encBits) table).length + 4 * x.length + 4 * m + 6 := by
  simp only [lsagAnonHashSim, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hmem
  rcases hmem with ⟨c, hc, heq⟩
  have hclen : c.length = m := by
    rw [BitString.eval_sampleList, BitString.uniformList, PMF.mem_support_map_iff] at hc
    rcases hc with ⟨_, _, rfl⟩; simp
  obtain ⟨_, rfl⟩ := Prod.mk.inj heq
  cases table.find? fun p => p.1 == x <;> simp [length_delimit, hclen] <;> omega

private theorem lsagAnonSimHandler_hash_isPPT :
    IsPPTOn (encHandlerCall (encLSAGAnonSimCtx F) encBool encLSAGOracleState)
      (encProd encBits encLSAGOracleState)
      (fun p : LSAGAnonSimCtx F × (Bool × List Bool) × LSAGOracleState => do
        let res ← lsagAnonHashSim p.1.chalBits p.2.1.2 p.2.2.table
        return (res.1, { p.2.2 with table := res.2 })) :=
  ((lsagAnonHashSim_isPPT.preprocess (show ComputableInPolyTime
    (fun p : LSAGAnonSimCtx F × (Bool × List Bool) × LSAGOracleState =>
      (p.1.chalBits, p.2.1.2, p.2.2.table))
    (encHandlerCall (encLSAGAnonSimCtx F) encBool encLSAGOracleState)
    (encProd encUnary (encProd encBits (encList (encProd encBits encBits)))) by
    unfold encHandlerCall; fun_prop)).map_with
    (f := fun p res => (res.1, { p.2.2 with table := res.2 }))
    (by unfold encHandlerCall; fun_prop)).congr fun _ => by
    simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]; rfl

private theorem lsagAnonSimHandler_signCall_isPPT :
    IsPPTOn (encHandlerCall (encLSAGAnonSimCtx F) encBool encLSAGOracleState)
      (encProd encWordLSAGSig (encList (encProd encBits encBits)))
      (fun p : LSAGAnonSimCtx F × (Bool × List Bool) × LSAGOracleState =>
        let req := decoderWordLSAGSignReq.decode p.2.1.2
        let opt := p.1.pkKeyImgs.find? fun kv => kv.1 == req.ring.getD req.signerIdx []
        F.lsagSampleIdealSign p.1.secParam p.1.desc p.1.chalBits p.1.tagBase
          (opt.getD ([], [])).2 req.ring req.msg p.2.2.table) := by
  have hFind : ComputableInPolyTime
      (fun p : LSAGAnonSimCtx F × (Bool × List Bool) × LSAGOracleState =>
        p.1.pkKeyImgs.find? fun kv =>
          kv.1 == (decoderWordLSAGSignReq.decode p.2.1.2).ring.getD
            (decoderWordLSAGSignReq.decode p.2.1.2).signerIdx [])
      (encHandlerCall (encLSAGAnonSimCtx F) encBool encLSAGOracleState)
      (encSilentOption (encProd encBits encBits)) := by
    unfold encHandlerCall
    exact ComputableInPolyTime.findWithInput (by fun_prop) (by fun_prop)
  have hopt : ComputableInPolyTime
      (fun p : LSAGAnonSimCtx F × (Bool × List Bool) × LSAGOracleState =>
        (p.1.pkKeyImgs.find? fun kv =>
          kv.1 == (decoderWordLSAGSignReq.decode p.2.1.2).ring.getD
            (decoderWordLSAGSignReq.decode p.2.1.2).signerIdx []).getD ([], []))
      (encHandlerCall (encLSAGAnonSimCtx F) encBool encLSAGOracleState)
      (encProd encBits encBits) :=
    ComputableInPolyTime.optionGetDWithInput hFind (ComputableInPolyTime.const ([], []))
  have hprep : ComputableInPolyTime
      (fun p : LSAGAnonSimCtx F × (Bool × List Bool) × LSAGOracleState =>
        let req := decoderWordLSAGSignReq.decode p.2.1.2
        let opt := p.1.pkKeyImgs.find? fun kv => kv.1 == req.ring.getD req.signerIdx []
        (⟨⟨p.1.secParam, p.1.desc, p.1.chalBits, p.1.tagBase, (opt.getD ([], [])).2,
          req.ring, req.msg⟩, p.2.2.table⟩ : F.LSAGSampleIdealSignIn))
      (encHandlerCall (encLSAGAnonSimCtx F) encBool encLSAGOracleState)
      F.encLSAGSampleIdealSignIn := by
    unfold encHandlerCall at hopt ⊢
    fun_prop
  exact F.isPPTOn_lsagSampleIdealSign.preprocess hprep

private theorem lsagAnonSimHandler_sign_isPPT :
    IsPPTOn (encHandlerCall (encLSAGAnonSimCtx F) encBool encLSAGOracleState)
      (encProd encBits encLSAGOracleState)
      (fun p : LSAGAnonSimCtx F × (Bool × List Bool) × LSAGOracleState =>
        let req := decoderWordLSAGSignReq.decode p.2.1.2
        let pk := req.ring.getD req.signerIdx []
        let opt := p.1.pkKeyImgs.find? fun kv => kv.1 == pk
        if !p.1.forbidKeys.contains pk &&
            F.lsagSignPrecheck p.1.desc p.1.tagBase req.ring req.signerIdx && opt.isSome then do
          let res ← F.lsagSampleIdealSign p.1.secParam p.1.desc p.1.chalBits p.1.tagBase
            (opt.getD ([], [])).2 req.ring req.msg p.2.2.table
          return (encWordLSAGSig res.1,
            { table := res.2
              signedPairs := (req.ring, req.msg) :: p.2.2.signedPairs
              signedHonestKeys := pk :: p.2.2.signedHonestKeys })
        else pure ([], p.2.2)) := by
  have hSignCall := F.lsagAnonSimHandler_signCall_isPPT
  unfold encHandlerCall at hSignCall ⊢
  exact IsPPTOn.cond (by fun_prop)
    ((hSignCall.map_with (f := fun p res =>
      let req := decoderWordLSAGSignReq.decode p.2.1.2
      (encWordLSAGSig res.1,
        { table := res.2
          signedPairs := (req.ring, req.msg) :: p.2.2.signedPairs
          signedHonestKeys := req.ring.getD req.signerIdx [] :: p.2.2.signedHonestKeys }))
      (by fun_prop)).congr fun _ => by
      simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]; rfl)
    (by fun_prop)

private theorem lsagAnonSimHandler_isPPT :
    IsPPTOn (encHandlerCall (encLSAGAnonSimCtx F) encBool encLSAGOracleState)
      (encProd encBits encLSAGOracleState)
      (fun ⟨ctx, req, st⟩ =>
        F.lsagAnonSimHandler ctx.secParam ctx.desc ctx.chalBits ctx.tagBase ctx.pkKeyImgs
          (fun k => ctx.forbidKeys.contains k) req st) := by
  have hHash := F.lsagAnonSimHandler_hash_isPPT
  have hSign := F.lsagAnonSimHandler_sign_isPPT
  have hCond : IsPPTOn (encHandlerCall (encLSAGAnonSimCtx F) encBool encLSAGOracleState)
      (encProd encBits encLSAGOracleState)
      (fun p : LSAGAnonSimCtx F × (Bool × List Bool) × LSAGOracleState =>
        if p.2.1.1 then
          do
            let res ← lsagAnonHashSim p.1.chalBits p.2.1.2 p.2.2.table
            return (res.1, { p.2.2 with table := res.2 })
        else
          let req := decoderWordLSAGSignReq.decode p.2.1.2
          let pk := req.ring.getD req.signerIdx []
          let opt := p.1.pkKeyImgs.find? fun kv => kv.1 == pk
          if !p.1.forbidKeys.contains pk &&
              F.lsagSignPrecheck p.1.desc p.1.tagBase req.ring req.signerIdx && opt.isSome then do
            let res ← F.lsagSampleIdealSign p.1.secParam p.1.desc p.1.chalBits p.1.tagBase
              (opt.getD ([], [])).2 req.ring req.msg p.2.2.table
            return (encWordLSAGSig res.1,
              { table := res.2
                signedPairs := (req.ring, req.msg) :: p.2.2.signedPairs
                signedHonestKeys := pk :: p.2.2.signedHonestKeys })
          else pure ([], p.2.2)) :=
    IsPPTOn.cond (by unfold encHandlerCall; fun_prop) hHash hSign
  exact hCond.congr fun ⟨ctx, ⟨b, word⟩, st⟩ => by cases b <;> simp [lsagAnonSimHandler]

private theorem lsagAnonSimHandler_growth {Cs Ds : ℕ}
    (hsTable : ∀ (n : ℕ) (d : F.Desc) (m : ℕ) (hWord keyImage : List Bool)
      (ring : List (List Bool)) (msg : List Bool) (table : List (List Bool × List Bool))
      (sig : WordLSAGSig) (tbl' : List (List Bool × List Bool)),
      (sig, tbl') ∈ (F.lsagSampleIdealSign n d m hWord keyImage ring msg table).eval.support →
      (encList (encProd encBits encBits) tbl').length ≤
        (encList (encProd encBits encBits) table).length + Cs *
          ((encLSAGSampleIdealSignParams F ⟨n, d, m, hWord, keyImage, ring, msg⟩).length + 1) ^
            Ds)
    (ctx : LSAGAnonSimCtx F) (req : Bool × List Bool) (st : LSAGOracleState)
    {outWord : List Bool} {st' : LSAGOracleState}
    (hmem : (outWord, st') ∈ (ProbComp.eval (F.lsagAnonSimHandler ctx.secParam ctx.desc
      ctx.chalBits ctx.tagBase ctx.pkKeyImgs
      (fun k => ctx.forbidKeys.contains k) req st)).support) :
    (encLSAGOracleState st').length ≤ (encLSAGOracleState st).length +
      (10 * (req.2.length + 1) + 8 * ctx.chalBits +
        2 * Cs * ((encLSAGSampleIdealSignParams F ⟨ctx.secParam, ctx.desc, ctx.chalBits,
          ctx.tagBase, ((ctx.pkKeyImgs.find? fun p =>
            p.1 == (decoderWordLSAGSignReq.decode req.2).ring.getD
              (decoderWordLSAGSignReq.decode req.2).signerIdx []).getD ([], [])).2,
          (decoderWordLSAGSignReq.decode req.2).ring,
          (decoderWordLSAGSignReq.decode req.2).msg⟩).length + 1) ^ Ds +
        8 * (encProd (encList encBits) encBits ((decoderWordLSAGSignReq.decode req.2).ring,
          (decoderWordLSAGSignReq.decode req.2).msg)).length +
        8 * ((decoderWordLSAGSignReq.decode req.2).ring.getD
          (decoderWordLSAGSignReq.decode req.2).signerIdx []).length + 40) := by
  rcases req with ⟨_ | _, word⟩
  · dsimp only [lsagAnonSimHandler] at hmem
    split_ifs at hmem
    · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.support_pure, Set.mem_singleton_iff] at hmem
      rcases hmem with ⟨⟨sig, tbl'⟩, hsign, heq⟩
      obtain ⟨_, hst⟩ := Prod.mk.inj heq
      dsimp only at hst
      rw [hst]
      have htbl := hsTable _ _ _ _ _ _ _ _ _ _ hsign
      rw [Nat.mul_assoc 2 Cs]
      generalize Cs * ((encLSAGSampleIdealSignParams F ⟨ctx.secParam, ctx.desc, ctx.chalBits,
        ctx.tagBase, ((ctx.pkKeyImgs.find? fun p =>
          p.1 == (decoderWordLSAGSignReq.decode word).ring.getD
            (decoderWordLSAGSignReq.decode word).signerIdx []).getD ([], [])).2,
        (decoderWordLSAGSignReq.decode word).ring,
        (decoderWordLSAGSignReq.decode word).msg⟩).length + 1) ^ Ds = Q at htbl ⊢
      enc_len [encLSAGOracleState_apply, encLSAGROTable]
    · rw [ProbComp.eval_pure, PMF.support_pure] at hmem
      obtain ⟨_, hst⟩ := Prod.mk.inj hmem
      rw [hst]
      exact Nat.le_add_right _ _
  · dsimp only [lsagAnonSimHandler] at hmem
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.support_pure, Set.mem_singleton_iff] at hmem
    rcases hmem with ⟨⟨_, tbl'⟩, hhash, heq⟩
    obtain ⟨_, hst⟩ := Prod.mk.inj heq
    dsimp only at hst
    rw [hst]
    have htbl := lsagAnonHashSim_growth hhash
    enc_len [encLSAGOracleState_apply, encLSAGROTable]

private theorem isPPTOn_runAnonSim {Caller α β : Type} {encC : Caller ↪ List Bool}
    {source : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → FunctionOracleComp Bool β}
    (hprogram : IsOraclePPTOn source output program)
    {mkCtx : Caller → LSAGAnonSimCtx F}
    (hmkCtx : ComputableInPolyTime mkCtx encC (encLSAGAnonSimCtx F))
    {prepare : Caller → α} (hprepare : ComputableInPolyTime prepare encC source)
    {initial : Caller → LSAGOracleState}
    (hinitial : ComputableInPolyTime initial encC encLSAGOracleState) :
    IsPPTOn encC (encProd output encLSAGOracleState) (fun c =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (F.lsagAnonSimHandler (mkCtx c).secParam (mkCtx c).desc (mkCtx c).chalBits
            (mkCtx c).tagBase (mkCtx c).pkKeyImgs (fun k => (mkCtx c).forbidKeys.contains k)))
        (program (prepare c))).run (initial c)) := by
  obtain ⟨Cs, Ds, hsTable⟩ := F.length_lsagSampleIdealSign_table_le
  let paramsOf : LSAGAnonSimCtx F × List Bool → LSAGSampleIdealSignParams F := fun (ctx, w) =>
    let req := decoderWordLSAGSignReq.decode w
    let opt := ctx.pkKeyImgs.find? fun p => p.1 == req.ring.getD req.signerIdx []
    ⟨ctx.secParam, ctx.desc, ctx.chalBits, ctx.tagBase, (opt.getD ([], [])).2, req.ring, req.msg⟩
  let growth : Caller → List Bool → ℕ := fun c w =>
    let ctx := mkCtx c
    let req := decoderWordLSAGSignReq.decode w
    10 * (w.length + 1) + 8 * ctx.chalBits +
      2 * Cs * ((encLSAGSampleIdealSignParams F (paramsOf (ctx, w))).length + 1) ^ Ds +
      8 * (encProd (encList encBits) encBits (req.ring, req.msg)).length +
      8 * (req.ring.getD req.signerIdx []).length + 40
  have hparams : ComputableInPolyTime paramsOf (encProd (encLSAGAnonSimCtx F) encBits)
      (encLSAGSampleIdealSignParams F) := by
    have hfind : ComputableInPolyTime (fun p : LSAGAnonSimCtx F × List Bool =>
        (p.1.pkKeyImgs.find? fun kv => kv.1 ==
          (decoderWordLSAGSignReq.decode p.2).ring.getD
            (decoderWordLSAGSignReq.decode p.2).signerIdx []).getD ([], []))
        (encProd (encLSAGAnonSimCtx F) encBits) (encProd encBits encBits) :=
      ComputableInPolyTime.optionGetDWithInput
        (ComputableInPolyTime.findWithInput (by fun_prop) (by fun_prop))
        (ComputableInPolyTime.const ([], []))
    fun_prop
  have hgrowth : PolyBounded (fun p : Caller × List Bool => (encProd encC encBits p).length)
      (fun ⟨c, w⟩ => growth c w) := by
    have hcomp : ComputableInPolyTime (fun p : Caller × List Bool => growth p.1 p.2)
        (encProd encC encBits) encUnary := by
      dsimp only [growth]; fun_prop
    simpa only [encUnary_apply, List.length_replicate] using hcomp.polyBounded_length
  have hHandler : IsPPTOn (encHandlerCall encC encBool encLSAGOracleState)
      (encProd encBits encLSAGOracleState)
      (fun ⟨c, req, st⟩ =>
        F.lsagAnonSimHandler (mkCtx c).secParam (mkCtx c).desc (mkCtx c).chalBits
          (mkCtx c).tagBase (mkCtx c).pkKeyImgs (fun k => (mkCtx c).forbidKeys.contains k)
          req st) :=
    F.lsagAnonSimHandler_isPPT.preprocess (show ComputableInPolyTime
      (fun p : Caller × (Bool × List Bool) × LSAGOracleState => (mkCtx p.1, p.2))
      (encHandlerCall encC encBool encLSAGOracleState)
      (encHandlerCall (encLSAGAnonSimCtx F) encBool encLSAGOracleState) by
      unfold encHandlerCall; fun_prop)
  exact hprogram.run_interpret_preprocess_of_bounded_growth (growth := growth)
    hprepare hHandler hinitial (fun _ _ => True) (fun _ => trivial) hgrowth
    fun c req st _ res hmem => ⟨trivial, F.lsagAnonSimHandler_growth hsTable _ req st hmem⟩

private abbrev AnonOut1 :=
  (WordLSAGAnonChallenge × List Bool) × LSAGOracleState

private abbrev AnonW3 (F : PrimeOrderGroupFamily) :=
  (AnonDDHW F × AnonOut1) × (WordLSAGSig × List (List Bool × List Bool))

private theorem isPPTOn_lsagAnonPhase2Run {chalBits : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    {adv : WordLSAGAnonAdversary F} (hPPT : adv.IsPPT) :
    IsPPTOn
      (encProd (encProd (encAnonDDHW F.toPrimeOrderGroupFamily)
          (encProd (encProd encWordLSAGAnonChallenge encBits) encLSAGOracleState))
        (encProd encWordLSAGSig (encList (encProd encBits encBits))))
      (encProd encBool encLSAGOracleState)
      (fun r : AnonW3 F.toPrimeOrderGroupFamily => (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (F.lsagAnonSimHandler r.1.1.1 r.1.1.2.1 (chalBits r.1.1.1)
            r.1.1.2.2.1 r.1.1.2.2.2 (fun k =>
              [r.1.2.1.1.ring.getD r.1.2.1.1.idx0 [],
               r.1.2.1.1.ring.getD r.1.2.1.1.idx1 []].contains k)))
        (adv.guess (r.1.1.1, r.1.2.1.2, r.2.1))).run
          { r.1.2.2 with table := r.2.2 }) := by
  have hddh : ComputableInPolyTime
      (fun r : AnonW3 F.toPrimeOrderGroupFamily => r.1.1)
      (encProd (encProd (encAnonDDHW F.toPrimeOrderGroupFamily)
          (encProd (encProd encWordLSAGAnonChallenge encBits) encLSAGOracleState))
        (encProd encWordLSAGSig (encList (encProd encBits encBits))))
      (encAnonDDHW F.toPrimeOrderGroupFamily) := by fun_prop
  have hout : ComputableInPolyTime
      (fun r : AnonW3 F.toPrimeOrderGroupFamily => r.1.2)
      (encProd (encProd (encAnonDDHW F.toPrimeOrderGroupFamily)
          (encProd (encProd encWordLSAGAnonChallenge encBits) encLSAGOracleState))
        (encProd encWordLSAGSig (encList (encProd encBits encBits))))
      (encProd (encProd encWordLSAGAnonChallenge encBits) encLSAGOracleState) := by fun_prop
  have hcb : ComputableInPolyTime
      (fun r : AnonW3 F.toPrimeOrderGroupFamily => chalBits r.1.1.1)
      (encProd (encProd (encAnonDDHW F.toPrimeOrderGroupFamily)
          (encProd (encProd encWordLSAGAnonChallenge encBits) encLSAGOracleState))
        (encProd encWordLSAGSig (encList (encProd encBits encBits)))) encUnary :=
    hchal.comp (by fun_prop)
  have hmk : ComputableInPolyTime
      (fun r : AnonW3 F.toPrimeOrderGroupFamily =>
        (⟨r.1.1.1, r.1.1.2.1, chalBits r.1.1.1, r.1.1.2.2.1, r.1.1.2.2.2,
          [r.1.2.1.1.ring.getD r.1.2.1.1.idx0 [],
           r.1.2.1.1.ring.getD r.1.2.1.1.idx1 []]⟩ : LSAGAnonSimCtx F))
      (encProd (encProd (encAnonDDHW F.toPrimeOrderGroupFamily)
          (encProd (encProd encWordLSAGAnonChallenge encBits) encLSAGOracleState))
        (encProd encWordLSAGSig (encList (encProd encBits encBits))))
      (encLSAGAnonSimCtx F) := by fun_prop
  have hpr : ComputableInPolyTime
      (fun r : AnonW3 F.toPrimeOrderGroupFamily => (r.1.1.1, r.1.2.1.2, r.2.1))
      (encProd (encProd (encAnonDDHW F.toPrimeOrderGroupFamily)
          (encProd (encProd encWordLSAGAnonChallenge encBits) encLSAGOracleState))
        (encProd encWordLSAGSig (encList (encProd encBits encBits))))
      (encProd encUnary (encProd encBits encWordLSAGSig)) := by fun_prop
  have hin : ComputableInPolyTime
      (fun r : AnonW3 F.toPrimeOrderGroupFamily => { r.1.2.2 with table := r.2.2 })
      (encProd (encProd (encAnonDDHW F.toPrimeOrderGroupFamily)
          (encProd (encProd encWordLSAGAnonChallenge encBits) encLSAGOracleState))
        (encProd encWordLSAGSig (encList (encProd encBits encBits))))
      encLSAGOracleState := by fun_prop
  exact F.isPPTOn_runAnonSim hPPT.guessPPT hmk hpr hin

private noncomputable def lsagAnonToDDHTail (chalBits : ℕ → ℕ)
    (adv : WordLSAGAnonAdversary F) (bit : Bool)
    (p : AnonDDHW F.toPrimeOrderGroupFamily) (out1 : AnonOut1) : ProbComp Bool :=
  let chalPk := out1.1.1.ring.getD (if bit then out1.1.1.idx1 else out1.1.1.idx0) []
  if F.lsagAnonChallengeValid p.2.1 p.2.2.1 (p.2.2.2.map Prod.fst) out1.2 out1.1.1 &&
      (p.2.2.2.find? fun kv => kv.1 == chalPk).isSome then do
    let sigRes ← F.lsagSampleIdealSign p.1 p.2.1 (chalBits p.1) p.2.2.1
      ((p.2.2.2.find? fun kv => kv.1 == chalPk).getD ([], [])).2
      out1.1.1.ring out1.1.1.msg out1.2.table
    let res2 ← (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (F.lsagAnonSimHandler p.1 p.2.1 (chalBits p.1) p.2.2.1 p.2.2.2
          (fun k => [out1.1.1.ring.getD out1.1.1.idx0 [],
            out1.1.1.ring.getD out1.1.1.idx1 []].contains k)))
      (adv.guess (p.1, out1.1.2, sigRes.1))).run { out1.2 with table := sigRes.2 }
    return res2.1
  else pure false

private theorem isPPTOn_lsagAnonTailSign {chalBits : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalBits encUnary encUnary) (bit : Bool) :
    IsPPTOn
      (encProd (encAnonDDHW F.toPrimeOrderGroupFamily)
        (encProd (encProd encWordLSAGAnonChallenge encBits) encLSAGOracleState))
      (encProd encWordLSAGSig (encList (encProd encBits encBits)))
      (fun q : AnonDDHW F.toPrimeOrderGroupFamily × AnonOut1 =>
        let chalPk := q.2.1.1.ring.getD (if bit then q.2.1.1.idx1 else q.2.1.1.idx0) []
        F.lsagSampleIdealSign q.1.1 q.1.2.1 (chalBits q.1.1)
          q.1.2.2.1 ((q.1.2.2.2.find? fun p => p.1 == chalPk).getD ([], [])).2
          q.2.1.1.ring q.2.1.1.msg q.2.2.table) := by
  have hddh : ComputableInPolyTime
      (fun q : AnonDDHW F.toPrimeOrderGroupFamily × AnonOut1 => q.1)
      (encProd (encAnonDDHW F.toPrimeOrderGroupFamily)
        (encProd (encProd encWordLSAGAnonChallenge encBits) encLSAGOracleState))
      (encAnonDDHW F.toPrimeOrderGroupFamily) := by fun_prop
  have hout : ComputableInPolyTime
      (fun q : AnonDDHW F.toPrimeOrderGroupFamily × AnonOut1 => q.2)
      (encProd (encAnonDDHW F.toPrimeOrderGroupFamily)
        (encProd (encProd encWordLSAGAnonChallenge encBits) encLSAGOracleState))
      (encProd (encProd encWordLSAGAnonChallenge encBits) encLSAGOracleState) := by fun_prop
  have hfind : ComputableInPolyTime
      (fun q : AnonDDHW F.toPrimeOrderGroupFamily × AnonOut1 =>
        q.1.2.2.2.find? fun p =>
          p.1 == q.2.1.1.ring.getD (if bit then q.2.1.1.idx1 else q.2.1.1.idx0) [])
      (encProd (encAnonDDHW F.toPrimeOrderGroupFamily)
        (encProd (encProd encWordLSAGAnonChallenge encBits) encLSAGOracleState))
      (encSilentOption (encProd encBits encBits)) :=
    ComputableInPolyTime.findWithInput (by fun_prop) (by fun_prop)
  have hopt : ComputableInPolyTime
      (fun q : AnonDDHW F.toPrimeOrderGroupFamily × AnonOut1 =>
        (q.1.2.2.2.find? fun p =>
          p.1 == q.2.1.1.ring.getD (if bit then q.2.1.1.idx1 else q.2.1.1.idx0) []).getD
          ([], []))
      (encProd (encAnonDDHW F.toPrimeOrderGroupFamily)
        (encProd (encProd encWordLSAGAnonChallenge encBits) encLSAGOracleState))
      (encProd encBits encBits) :=
    ComputableInPolyTime.optionGetDWithInput hfind (ComputableInPolyTime.const ([], []))
  have hcb : ComputableInPolyTime
      (fun q : AnonDDHW F.toPrimeOrderGroupFamily × AnonOut1 => chalBits q.1.1)
      (encProd (encAnonDDHW F.toPrimeOrderGroupFamily)
        (encProd (encProd encWordLSAGAnonChallenge encBits) encLSAGOracleState)) encUnary :=
    hchal.comp (by fun_prop)
  exact F.isPPTOn_lsagSampleIdealSign.preprocess (show ComputableInPolyTime
    (fun q : AnonDDHW F.toPrimeOrderGroupFamily × AnonOut1 =>
      (⟨⟨q.1.1, q.1.2.1, chalBits q.1.1, q.1.2.2.1,
        ((q.1.2.2.2.find? fun p =>
          p.1 == q.2.1.1.ring.getD (if bit then q.2.1.1.idx1 else q.2.1.1.idx0) []).getD
          ([], [])).2, q.2.1.1.ring, q.2.1.1.msg⟩, q.2.2.table⟩ : F.LSAGSampleIdealSignIn))
    (encProd (encAnonDDHW F.toPrimeOrderGroupFamily)
      (encProd (encProd encWordLSAGAnonChallenge encBits) encLSAGOracleState))
    F.encLSAGSampleIdealSignIn by fun_prop)

private theorem isPPTOn_lsagAnonTail {chalBits : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    {adv : WordLSAGAnonAdversary F} (hPPT : adv.IsPPT) (bit : Bool) :
    IsPPTOn
      (encProd (encAnonDDHW F.toPrimeOrderGroupFamily)
        (encProd (encProd encWordLSAGAnonChallenge encBits) encLSAGOracleState)) encBool
      (fun q : AnonDDHW F.toPrimeOrderGroupFamily × AnonOut1 =>
        F.lsagAnonToDDHTail chalBits adv bit q.1 q.2) := by
  have hsig := F.isPPTOn_lsagAnonTailSign hchal bit
  have hp2Map : IsPPTOn
      (encProd (encProd (encAnonDDHW F.toPrimeOrderGroupFamily)
          (encProd (encProd encWordLSAGAnonChallenge encBits) encLSAGOracleState))
        (encProd encWordLSAGSig (encList (encProd encBits encBits))))
      encBool
      (fun r : AnonW3 F.toPrimeOrderGroupFamily => do
        let res2 ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (F.lsagAnonSimHandler r.1.1.1 r.1.1.2.1 (chalBits r.1.1.1)
              r.1.1.2.2.1 r.1.1.2.2.2 (fun k =>
                [r.1.2.1.1.ring.getD r.1.2.1.1.idx0 [],
                 r.1.2.1.1.ring.getD r.1.2.1.1.idx1 []].contains k)))
          (adv.guess (r.1.1.1, r.1.2.1.2, r.2.1))).run
            { r.1.2.2 with table := r.2.2 }
        return res2.1) :=
    ((F.isPPTOn_lsagAnonPhase2Run hchal hPPT).map_with (f := fun _ res2 => res2.1)
      (by fun_prop)).congr fun r => by
      simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]; rfl
  have hCond : ComputableInPolyTime
      (fun q : AnonDDHW F.toPrimeOrderGroupFamily × AnonOut1 =>
        F.lsagAnonChallengeValid q.1.2.1 q.1.2.2.1
          (q.1.2.2.2.map Prod.fst) q.2.2 q.2.1.1 &&
          (q.1.2.2.2.find? fun p =>
            p.1 == q.2.1.1.ring.getD (if bit then q.2.1.1.idx1 else q.2.1.1.idx0) []).isSome)
      (encProd (encAnonDDHW F.toPrimeOrderGroupFamily)
        (encProd (encProd encWordLSAGAnonChallenge encBits) encLSAGOracleState))
      encBool := by
    dsimp only [lsagAnonChallengeValid]
    fun_prop
  exact (IsPPTOn.cond hCond (hsig.bind_with hp2Map)
    (ComputableInPolyTime.const false).isPPTOn).congr fun q => by
    dsimp only [lsagAnonToDDHTail]

private theorem isPPTOn_lsagAnonPhase1DDH {chalBits : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    {adv : WordLSAGAnonAdversary F} (hPPT : adv.IsPPT) :
    IsPPTOn (encAnonDDHW F.toPrimeOrderGroupFamily)
      (encProd (encProd encWordLSAGAnonChallenge encBits) encLSAGOracleState)
      (fun p : AnonDDHW F.toPrimeOrderGroupFamily => (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (F.lsagAnonSimHandler p.1 p.2.1 (chalBits p.1) p.2.2.1 p.2.2.2
              (fun _ => false)))
          (adv.choose (p.1, ⟨p.2.1, p.2.2.1, p.2.2.2.map Prod.fst⟩))).run {}) :=
  (F.isPPTOn_runAnonSim hPPT.choosePPT
    (mkCtx := fun p : AnonDDHW F.toPrimeOrderGroupFamily =>
      ⟨p.1, p.2.1, chalBits p.1, p.2.2.1, p.2.2.2, []⟩)
    (prepare := fun p : AnonDDHW F.toPrimeOrderGroupFamily =>
      (p.1, ⟨p.2.1, p.2.2.1, p.2.2.2.map Prod.fst⟩))
    (by fun_prop) (by fun_prop) (ComputableInPolyTime.const {})).congr fun p => by simp

private theorem isPPT_lsagAnonToMultiDDH {chalBits : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    {adv : WordLSAGAnonAdversary F} (hPPT : adv.IsPPT) (bit : Bool) :
    (F.lsagAnonToMultiDDH chalBits adv bit).IsPPT := by
  have hAll := ((F.isPPTOn_lsagAnonPhase1DDH hchal hPPT).bind_with
    (F.isPPTOn_lsagAnonTail hchal hPPT bit)).preprocess
    F.computableInPolyTime_multiDDHToWord
  rw [PrimeOrderGroupFamily.SingleSecretMultiDDHDistinguisher.isPPT_iff]
  refine hAll.congr fun x => congr_arg ProbComp.eval ?_
  have hforb : ∀ a b k : List Bool, ([a, b].contains k) = (k == a || k == b) := by
    intro a b k
    simp only [List.contains, List.elem_cons, List.elem_nil]
    cases k == a <;> cases k == b <;> rfl
  dsimp only [lsagAnonToMultiDDH, lsagAnonToDDHTail]
  simp only [hforb]

/-! ### Idealized anonymity game and real-to-ideal transition -/

private noncomputable def lsagAnonIdealInner (chalBits : ℕ → ℕ)
    (adv : WordLSAGAnonAdversary F) (bit : Bool) (n : ℕ) (d : F.Desc)
    (beta : ZMod (F.order d)) (pkList : List (List Bool)) : Game := do
  let hWord := F.encode d (beta • F.generator d)
  let res1 ← ProbOracleComp.runWith
    (F.lsagIdealROHandler d (chalBits n) hWord pkList beta)
    (adv.choose (n, ⟨d, hWord, pkList⟩)) {}
  let chal := res1.1.1
  if F.lsagAnonChallengeValid d hWord pkList res1.2 chal then
    let pk0 := chal.ring.getD chal.idx0 []
    let pk1 := chal.ring.getD chal.idx1 []
    let pk := chal.ring.getD (if bit then chal.idx1 else chal.idx0) []
    let keyImage := F.smul (d, beta.val, pk)
    let sigRes ← F.lsagSignIdeal d (chalBits n) hWord keyImage chal.ring chal.msg res1.2.table
    let res2 ← ProbOracleComp.runWith
      (F.lsagRestrictedIdealROHandler d (chalBits n) hWord pkList beta
        (fun k => k == pk0 || k == pk1))
      (adv.guess (n, res1.1.2, sigRes.1)) { res1.2 with table := sigRes.2 }
    return res2.1
  else
    return false

private noncomputable def lsagAnonIdealGame (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    (adv : WordLSAGAnonAdversary F) (bit : Bool) (n : ℕ) : Game := do
  let d ← setup n
  let beta ← PMF.uniformOfFintype (ZMod (F.order d))
  let sks ← PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (ringSize n)
  let pkList := List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)
  F.lsagAnonIdealInner chalBits adv bit n d beta pkList

private theorem lsagInsertFreshTable_lookup_congr (entries : List (List Bool × List Bool))
    {t₁ t₂ : List (List Bool × List Bool)}
    (h : (fun y => t₁.lookup y) = fun y => t₂.lookup y) :
    (fun y => (lsagInsertFreshTable entries t₁).lookup y) =
      fun y => (lsagInsertFreshTable entries t₂).lookup y := by
  induction entries generalizing t₁ t₂ with
  | nil => exact h
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    apply ih
    have hk : t₁.lookup k = t₂.lookup k := congrFun h k
    dsimp only [lsagInsertFreshTable]
    cases hlk₁ : t₁.lookup k with
    | none =>
      have hlk₂ : t₂.lookup k = none := hk.symm.trans hlk₁
      rw [hlk₂]
      dsimp only
      funext y
      simp only [List.lookup_cons]
      by_cases hy : y = k
      · subst hy; simp
      · simp [beq_false_of_ne hy, congrFun h y]
    | some _ =>
      have hlk₂ : t₂.lookup k = _ := hk.symm.trans hlk₁
      rw [hlk₂]
      exact h

private theorem lsagSignIdeal_congr_lookup {α : Type} (d : F.Desc) (m : ℕ)
    (hWord keyImage : List Bool) (ring : List (List Bool)) (msg : List Bool)
    {t₁ t₂ : List (List Bool × List Bool)}
    (htbl : (fun y => t₁.lookup y) = fun y => t₂.lookup y)
    (cont : WordLSAGSig × List (List Bool × List Bool) → PMF α)
    (hinv : ∀ sig a b, (fun y => a.lookup y) = (fun y => b.lookup y) →
      cont (sig, a) = cont (sig, b)) :
    (F.lsagSignIdeal d m hWord keyImage ring msg t₁).bind cont =
      (F.lsagSignIdeal d m hWord keyImage ring msg t₂).bind cont := by
  simp only [lsagSignIdeal, lsagSignIdealWithCoins, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun sVec =>
    congrArg (PMF.bind _) (funext fun cVec => ?_))
  exact hinv _ _ _ (lsagInsertFreshTable_lookup_congr _ htbl)

private theorem lsagAnon_keyPairs_findSome {L : ℕ} {d : F.Desc}
    (sks : Fin L → ZMod (F.order d)) (pk : List Bool) :
    let keyPairs := List.ofFn fun i : Fin L =>
      (F.encode d (sks i • F.generator d), (sks i).val.bits)
    (∀ {pk' skWord}, keyPairs.find? (fun p => p.1 == pk) = some (pk', skWord) →
      ∃ j : Fin L, pk = F.encode d (sks j • F.generator d) ∧ skWord = (sks j).val.bits) ∧
    ((keyPairs.map Prod.fst).contains pk = true →
      ∃ p, keyPairs.find? (fun p => p.1 == pk) = some p) := by
  intro keyPairs
  refine ⟨?_, ?_⟩
  · intro pk' skWord hfind
    have hmem := List.mem_of_find?_eq_some hfind
    have hbeq : (pk' == pk) = true :=
      List.find?_some (p := fun p : List Bool × List Bool => p.1 == pk) hfind
    obtain rfl : pk' = pk := beq_iff_eq.mp hbeq
    rw [List.mem_ofFn] at hmem
    rcases hmem with ⟨j, hj⟩
    obtain ⟨hj1, hj2⟩ := Prod.mk.inj hj
    exact ⟨j, hj1.symm, hj2.symm⟩
  · intro hcont
    cases hfind : keyPairs.find? (fun p => p.1 == pk) with
    | some p => exact ⟨p, rfl⟩
    | none =>
      have hmem : pk ∈ keyPairs.map Prod.fst := List.mem_of_elem_eq_true hcont
      rw [List.mem_map] at hmem
      rcases hmem with ⟨⟨pk', skWord⟩, hp, rfl⟩
      have hne := List.find?_eq_none.mp hfind _ hp
      simp at hne

private theorem exists_lsagAnonChooseBounds (setup : ℕ → PMF F.Desc)
    {ringSize : ℕ → ℕ}
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k)
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    {adv : WordLSAGAnonAdversary F} (hPPT : adv.IsPPT) :
    ∃ pubB Q1 ringMax1 outLen1 : ℕ → ℕ,
      PolynomiallyBounded pubB ∧ PolynomiallyBounded Q1 ∧
      PolynomiallyBounded ringMax1 ∧ PolynomiallyBounded outLen1 ∧
      (∀ n, ∀ d ∈ (setup n).support,
        ∀ hWord ∈ (ProbComp.eval (F.lsagTagBaseGen n d)).support,
        ∀ kp ∈ (ProbComp.eval (F.lsagKeysGen (ringSize n) n d)).support,
          (encProd encUnary (encWordLSAGPublicInput F)
            (n, ⟨d, hWord, kp.map Prod.fst⟩)).length ≤ pubB n) ∧
      (∀ n, ∀ d ∈ (setup n).support,
        ∀ (beta : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d)),
          (encProd encUnary (encWordLSAGPublicInput F)
            (n, ⟨d, F.encode d (beta • F.generator d),
              List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤ pubB n) ∧
      (∀ n (x : ℕ × WordLSAGPublicInput F),
        (encProd encUnary (encWordLSAGPublicInput F) x).length ≤ pubB n →
          (adv.choose x).IsQueryBounded (Q1 n) ∧
          (adv.choose x).QueriesSatisfy
            (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax1 n) ∧
          ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool))
            (s₀ : Store) res1,
            res1 ∈ (ProbOracleComp.runWith oracle (adv.choose x) s₀).support →
              (encProd encWordLSAGAnonChallenge encBits res1.1).length ≤ outLen1 n) := by
  obtain ⟨pubC, pubD, hReal, hIdeal⟩ :=
    F.exists_length_encWordLSAGPublicInput_both_le setup hdesc hring
  obtain ⟨cQ, dQ, hQB⟩ := hPPT.choosePPT.query_bounds
  obtain ⟨dc, dd, hReq⟩ := length_decoderWordLSAGSignReq_ring_le
  obtain ⟨cO, dO, hOut⟩ := hPPT.choosePPT.length_le
  let pubB : ℕ → ℕ := fun n => pubC * (n + 1) ^ pubD
  let Q1 : ℕ → ℕ := fun n => cQ * (pubB n + 1) ^ dQ
  let ringMax1 : ℕ → ℕ := fun n => dc * (Q1 n + 1) ^ dd
  let outLen1 : ℕ → ℕ := fun n => cO * (pubB n + 1) ^ dO
  refine ⟨pubB, Q1, ringMax1, outLen1, by dsimp [pubB]; fun_prop, by dsimp [Q1, pubB]; fun_prop,
    by dsimp [ringMax1, Q1, pubB]; fun_prop, by dsimp [outLen1, pubB]; fun_prop,
    hReal, hIdeal, fun n x hx => ?_⟩
  obtain ⟨hqb, hqs⟩ := hQB x
  have hQle : cQ * ((encProd encUnary (encWordLSAGPublicInput F) x).length + 1) ^ dQ ≤ Q1 n :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hx 1) _)
  refine ⟨hqb.mono hQle, hqs.mono fun q hq _ => ?_, fun Store oracle s₀ res1 hmem => ?_⟩
  · exact (hReq q.2).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hq.trans hQle) 1) _))
  · exact (hOut x Store oracle s₀ res1.2 res1.1 hmem).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hx 1) _))

private theorem lsagAnonChallenge_lens {chal : WordLSAGAnonChallenge} {st : List Bool} {B : ℕ}
    (h : (encProd encWordLSAGAnonChallenge encBits (chal, st)).length ≤ B) :
    chal.ring.length ≤ B ∧ (encList encBits chal.ring).length ≤ B ∧
      chal.msg.length ≤ B ∧ chal.idx0 ≤ B ∧ chal.idx1 ≤ B ∧ st.length ≤ B := by
  have hr : chal.ring.length ≤ (encList encBits chal.ring).length :=
    Turing.MultiTapeTM.length_le_length_encList encBits chal.ring
  have hlen : (encList encBits chal.ring).length + chal.msg.length +
      chal.idx0 + chal.idx1 + st.length ≤
      (encProd encWordLSAGAnonChallenge encBits (chal, st)).length := by
    enc_len [encWordLSAGAnonChallenge_apply]
  omega

private theorem exists_guessBounds_of_sigLen {outLen1 sigLenB : ℕ → ℕ}
    (hout1 : PolynomiallyBounded outLen1) (hsig : PolynomiallyBounded sigLenB)
    {adv : WordLSAGAnonAdversary F} (hPPT : adv.IsPPT) :
    ∃ Q2 ringMax2 : ℕ → ℕ, PolynomiallyBounded Q2 ∧ PolynomiallyBounded ringMax2 ∧
      ∀ n (stWord : List Bool) (sig : WordLSAGSig),
        stWord.length ≤ outLen1 n → (encWordLSAGSig sig).length ≤ sigLenB n →
        (adv.guess (n, stWord, sig)).IsQueryBounded (Q2 n) ∧
        (adv.guess (n, stWord, sig)).QueriesSatisfy
          (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax2 n) :=
  by
  obtain ⟨cQ, dQ, hQB⟩ := hPPT.guessPPT.query_bounds
  obtain ⟨dc, dd, hReq⟩ := length_decoderWordLSAGSignReq_ring_le
  let inB : ℕ → ℕ := fun n => 2 * n + 2 * (2 * outLen1 n + sigLenB n + 2) + 2
  let Q2 : ℕ → ℕ := fun n => cQ * (inB n + 1) ^ dQ
  let ringMax2 : ℕ → ℕ := fun n => dc * (Q2 n + 1) ^ dd
  refine ⟨Q2, ringMax2, by dsimp [Q2, inB]; fun_prop, by dsimp [ringMax2, Q2, inB]; fun_prop,
    fun n stWord sig hst hsg => ?_⟩
  have hsg' : (delimit sig.keyImage ++ (delimit sig.c0 ++ encList encBits sig.resp)).length ≤
      sigLenB n := hsg
  have hin : (encProd encUnary (encProd encBits encWordLSAGSig) (n, stWord, sig)).length ≤
      inB n := by
    dsimp [inB]
    enc_len at hsg' ⊢
  obtain ⟨hqb, hqs⟩ := hQB (n, stWord, sig)
  have hQle : cQ * ((encProd encUnary (encProd encBits encWordLSAGSig)
      (n, stWord, sig)).length + 1) ^ dQ ≤ Q2 n :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hin 1) _)
  exact ⟨hqb.mono hQle, hqs.mono fun q hq _ =>
    (hReq q.2).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hq.trans hQle) 1) _))⟩

private theorem exists_setupEncodeBounds (setup : ℕ → PMF F.Desc) {chalBits : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k) :
    ∃ elemB ordB : ℕ → ℕ, PolynomiallyBounded elemB ∧ PolynomiallyBounded ordB ∧
      (∀ n, ∀ d ∈ (setup n).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ elemB n) ∧
      (∀ n, ∀ d ∈ (setup n).support, ∀ s : ZMod (F.order d), s.val.bits.length ≤ ordB n) ∧
      PolynomiallyBounded chalBits := by
  have ⟨cd, kd, hd⟩ := hdesc
  obtain ⟨ce, ke, he⟩ := F.toPrimeOrderGroupFamily.exists_length_encode_le
  obtain ⟨co, ko, ho⟩ :=
    F.toPrimeOrderGroupFamily.computableInPolyTime_order.polyBounded_length.exists_le
  let elemB : ℕ → ℕ := fun n => ce * (cd * (n + 1) ^ kd + 1) ^ ke
  let ordB : ℕ → ℕ := fun n => co * (cd * (n + 1) ^ kd + 1) ^ ko
  have hcb : PolynomiallyBounded chalBits := hchal.polynomiallyBounded
  refine ⟨elemB, ordB, by dsimp [elemB]; fun_prop, by dsimp [ordB]; fun_prop, ?_, ?_, hcb⟩
  · intro n d hdn x
    exact (he d x).trans (by dsimp [elemB]; have := hd n d hdn; gcongr)
  · intro n d hdn s
    have hsz : (encNat s.val).length ≤ (encNat (F.order d)).length :=
      length_encNat_mono (Nat.le_of_lt (ZMod.val_lt s))
    have hord : s.val.bits.length ≤ co * ((F.encDesc d).length + 1) ^ ko := by
      simpa only [encNat_apply] using hsz.trans (ho d)
    exact hord.trans (by dsimp [ordB]; have := hd n d hdn; gcongr)

private theorem exists_lsagAnonGuessBounds (setup : ℕ → PMF F.Desc) {chalBits : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k)
    {outLen1 : ℕ → ℕ} (hout1 : PolynomiallyBounded outLen1)
    {adv : WordLSAGAnonAdversary F} (hPPT : adv.IsPPT) :
    ∃ Q2 ringMax2 : ℕ → ℕ, PolynomiallyBounded Q2 ∧ PolynomiallyBounded ringMax2 ∧
      ∀ n, ∀ d ∈ (setup n).support,
        ∀ (beta s : ZMod (F.order d)) (chal : WordLSAGAnonChallenge) (idx : ℕ)
          (stWord : List Bool) (tbl : List (List Bool × List Bool))
          (sigRes : WordLSAGSig × List (List Bool × List Bool)),
        (encProd encWordLSAGAnonChallenge encBits (chal, stWord)).length ≤ outLen1 n →
        (idx = chal.idx0 ∨ idx = chal.idx1) →
        sigRes ∈ (ProbOracleComp.runWith
          (fun (q : Bool × List Bool) t => lsagHashStep (chalBits n) q.2 t)
          (F.lsagSignWord n d (chalBits n) (F.encode d (beta • F.generator d))
            chal.ring chal.msg idx s.val.bits) tbl).support →
        (adv.guess (n, stWord, sigRes.1)).IsQueryBounded (Q2 n) ∧
        (adv.guess (n, stWord, sigRes.1)).QueriesSatisfy (fun q =>
          q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax2 n) := by
  have ⟨cd, kd, hd⟩ := hdesc
  obtain ⟨elemB, ordB, heB, hoB, helem, hord, hcb⟩ :=
    F.exists_setupEncodeBounds setup hchal hdesc
  obtain ⟨cS, dS, hsOut⟩ := F.isOraclePPTOn_lsagSignWord.length_le
  let signInB : ℕ → ℕ := fun n =>
    16 * (n + cd * (n + 1) ^ kd + chalBits n + elemB n + outLen1 n + ordB n + 4)
  let sigLenB : ℕ → ℕ := fun n => cS * (signInB n + 1) ^ dS
  have hsigP : PolynomiallyBounded sigLenB := by dsimp [sigLenB, signInB]; fun_prop
  obtain ⟨Q2, ringMax2, hQ2, hrm2, hGuess⟩ :=
    F.exists_guessBounds_of_sigLen hout1 hsigP hPPT
  refine ⟨Q2, ringMax2, hQ2, hrm2, fun n d hdn beta s chal idx stWord tbl sigRes hc hidx hmem => ?_⟩
  obtain ⟨_, hrl, hml, hi0, hi1, hstl⟩ := lsagAnonChallenge_lens hc
  have hidx_le : idx ≤ outLen1 n := by rcases hidx with rfl | rfl <;> assumption
  have hin : (encWordLSAGSignInput F ⟨n, d, chalBits n, F.encode d (beta • F.generator d),
      chal.ring, chal.msg, idx, s.val.bits⟩).length ≤ signInB n := by
    have hd_le := hd n d hdn
    have hw_le := helem n d hdn (beta • F.generator d)
    have hsk_le := hord n d hdn s
    dsimp [signInB]
    enc_len [encWordLSAGSignInput_apply]
  have hsig_le : (encWordLSAGSig sigRes.1).length ≤ sigLenB n := by
    have h1 := hsOut ⟨n, d, chalBits n, F.encode d (beta • F.generator d),
      chal.ring, chal.msg, idx, s.val.bits⟩ _ _ tbl sigRes.2 sigRes.1 hmem
    exact h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hin 1) _))
  exact hGuess n stWord sigRes.1 hstl hsig_le

private theorem lsagAnonPhase1_res_bounds {n Q1 rm1 out1 : ℕ} {d : F.Desc}
    {ringSize chalBits : ℕ → ℕ} (beta : ZMod (F.order d))
    (sks : Fin (ringSize n) → ZMod (F.order d)) (adv : WordLSAGAnonAdversary F)
    {pkList : List (List Bool)}
    (hpkEq : pkList = List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d))
    (hChoose : ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool))
      (s₀ : Store) res1,
      res1 ∈ (ProbOracleComp.runWith oracle
        (adv.choose (n, ⟨d, F.encode d (beta • F.generator d), pkList⟩)) s₀).support →
      (encProd encWordLSAGAnonChallenge encBits res1.1).length ≤ out1)
    (hQ1 : (adv.choose
      (n, ⟨d, F.encode d (beta • F.generator d), pkList⟩)).IsQueryBounded Q1)
    (hRm1 : (adv.choose (n, ⟨d, F.encode d (beta • F.generator d), pkList⟩)).QueriesSatisfy
      (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ rm1))
    {res1 : (WordLSAGAnonChallenge × List Bool) × LSAGOracleState}
    (hres1 : res1 ∈ (ProbOracleComp.runWith
      (F.lsagWordROHandler n d (chalBits n) (F.encode d (beta • F.generator d))
        (List.ofFn fun i : Fin (ringSize n) =>
          (F.encode d (sks i • F.generator d), (sks i).val.bits)))
      (adv.choose (n, ⟨d, F.encode d (beta • F.generator d), pkList⟩)) {}).support) :
    res1.2.table.length ≤ Q1 * max 1 rm1 ∧ res1.1.1.ring.length ≤ out1 := by
  rw [hpkEq] at hChoose hQ1 hRm1 hres1
  have hres1' : res1 ∈ (ProbOracleComp.runWith
      (F.lsagRestrictedWordROHandler n d (chalBits n) (F.encode d (beta • F.generator d))
        (List.ofFn fun i : Fin (ringSize n) =>
          (F.encode d (sks i • F.generator d), (sks i).val.bits)) (fun _ => false))
      (adv.choose (n, ⟨d, F.encode d (beta • F.generator d),
        List.ofFn fun i : Fin (ringSize n) =>
          F.encode d (sks i • F.generator d)⟩)) {}).support := by
    simpa only [F.lsagRestrictedWordROHandler_false] using hres1
  have htbl1 : res1.2.table.length ≤ Q1 * max 1 rm1 := by
    simpa using F.table_length_runWith_lsagRestrictedWordROHandler_le hQ1 hRm1 hres1'
  exact ⟨htbl1, (lsagAnonChallenge_lens (hChoose LSAGOracleState _ {} res1 hres1)).1⟩

private theorem lsagAnonPhase2_closeTo_ideal {n : ℕ} {d : F.Desc} {ringSize chalBits : ℕ → ℕ}
    (Q1 rm1 out1 Q2 rm2 : ℕ) (beta : ZMod (F.order d))
    (sks : Fin (ringSize n) → ZMod (F.order d)) (adv : WordLSAGAnonAdversary F) (bit : Bool)
    (hChoose : ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool))
      (s₀ : Store) res1,
      res1 ∈ (ProbOracleComp.runWith oracle (adv.choose
        (n, ⟨d, F.encode d (beta • F.generator d),
          List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)⟩))
        s₀).support →
      (encProd encWordLSAGAnonChallenge encBits res1.1).length ≤ out1)
    (hQ1 : (adv.choose (n, ⟨d, F.encode d (beta • F.generator d),
        List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)⟩)).IsQueryBounded
      Q1)
    (hRm1 : (adv.choose (n, ⟨d, F.encode d (beta • F.generator d),
        List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)⟩)).QueriesSatisfy
      (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ rm1))
    (hGuess : ∀ (s : ZMod (F.order d)) (chal : WordLSAGAnonChallenge) (idx : ℕ)
      (stWord : List Bool) (tbl : List (List Bool × List Bool))
      (sigRes : WordLSAGSig × List (List Bool × List Bool)),
      (encProd encWordLSAGAnonChallenge encBits (chal, stWord)).length ≤ out1 →
      (idx = chal.idx0 ∨ idx = chal.idx1) →
      sigRes ∈ (ProbOracleComp.runWith
        (fun (q : Bool × List Bool) t => lsagHashStep (chalBits n) q.2 t)
        (F.lsagSignWord n d (chalBits n) (F.encode d (beta • F.generator d))
          chal.ring chal.msg idx s.val.bits) tbl).support →
      (adv.guess (n, stWord, sigRes.1)).IsQueryBounded Q2 ∧
      (adv.guess (n, stWord, sigRes.1)).QueriesSatisfy
        (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ rm2)) :
    let hWord := F.encode d (beta • F.generator d)
    let keyPairs := List.ofFn fun i : Fin (ringSize n) =>
      (F.encode d (sks i • F.generator d), (sks i).val.bits)
    let pkList := keyPairs.map Prod.fst
    let err2 : ℝ≥0 := ((Q2 : ℕ) : ℝ≥0) * ((((rm2 + 1 : ℕ) : ℝ≥0) / 2 ^ n) +
      ((rm2 * (Q1 * max 1 rm1 + max 1 out1 + Q2 * max 1 rm2 + rm2) : ℕ) : ℝ≥0) / F.order d)
    CloseTo
      (do
        let res1 ← ProbOracleComp.runWith
          (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
          (adv.choose (n, ⟨d, hWord, pkList⟩)) {}
        let chal := res1.1.1
        if F.lsagAnonChallengeValid d hWord pkList res1.2 chal then
          let pk0 := chal.ring.getD chal.idx0 []
          let pk1 := chal.ring.getD chal.idx1 []
          let idx := if bit then chal.idx1 else chal.idx0
          let pk := chal.ring.getD idx []
          match keyPairs.find? (fun p => p.1 == pk) with
          | some (_, skWord) =>
            let sigRes ← ProbOracleComp.runWith
              (fun (q : Bool × List Bool) s => lsagHashStep (chalBits n) q.2 s)
              (F.lsagSignWord n d (chalBits n) hWord chal.ring chal.msg idx skWord) res1.2.table
            let res2 ← ProbOracleComp.runWith
              (F.lsagRestrictedWordROHandler n d (chalBits n) hWord keyPairs
                (fun k => k == pk0 || k == pk1))
              (adv.guess (n, res1.1.2, sigRes.1)) { res1.2 with table := sigRes.2 }
            return res2.1
          | none => return false
        else return false)
      (do
        let res1 ← ProbOracleComp.runWith
          (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
          (adv.choose (n, ⟨d, hWord, pkList⟩)) {}
        let chal := res1.1.1
        if F.lsagAnonChallengeValid d hWord pkList res1.2 chal then
          let pk0 := chal.ring.getD chal.idx0 []
          let pk1 := chal.ring.getD chal.idx1 []
          let idx := if bit then chal.idx1 else chal.idx0
          let pk := chal.ring.getD idx []
          match keyPairs.find? (fun p => p.1 == pk) with
          | some (_, skWord) =>
            let sigRes ← ProbOracleComp.runWith
              (fun (q : Bool × List Bool) s => lsagHashStep (chalBits n) q.2 s)
              (F.lsagSignWord n d (chalBits n) hWord chal.ring chal.msg idx skWord) res1.2.table
            let res2 ← ProbOracleComp.runWith
              (F.lsagRestrictedIdealROHandler d (chalBits n) hWord pkList beta
                (fun k => k == pk0 || k == pk1))
              (adv.guess (n, res1.1.2, sigRes.1)) { res1.2 with table := sigRes.2 }
            return res2.1
          | none => return false
        else return false)
      (err2 : ℝ≥0∞) := by
  intro hWord keyPairs pkList err2
  have hpkEq : pkList =
      List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d) := by
    simp only [pkList, keyPairs, List.map_ofFn]; rfl
  rw [← hpkEq] at hChoose hQ1 hRm1
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine CloseTo.bind_right _ fun res1 hres1 => ?_
  by_cases hval : F.lsagAnonChallengeValid d hWord pkList res1.2 res1.1.1
  · simp only [hval, ↓reduceIte]
    obtain ⟨htbl1, hring_le⟩ :=
      F.lsagAnonPhase1_res_bounds beta sks adv hpkEq hChoose hQ1 hRm1 hres1
    cases hfind : keyPairs.find? fun p =>
        p.1 == res1.1.1.ring.getD (if bit then res1.1.1.idx1 else res1.1.1.idx0) [] with
    | none => exact (CloseTo.refl _).mono zero_le
    | some p =>
      rcases p with ⟨pk', skWord⟩
      obtain ⟨j, _, rfl⟩ := (F.lsagAnon_keyPairs_findSome sks _).1 hfind
      refine CloseTo.bind_right _ fun sigRes hsig => ?_
      have htbl2 : sigRes.2.length ≤ Q1 * max 1 rm1 + max 1 out1 := by
        have h := F.table_length_runWith_lsagSignWord_le hsig
        have hmax : max 1 res1.1.1.ring.length ≤ max 1 out1 := max_le_max_left 1 hring_le
        omega
      have hidx : (if bit then res1.1.1.idx1 else res1.1.1.idx0) = res1.1.1.idx0 ∨
          (if bit then res1.1.1.idx1 else res1.1.1.idx0) = res1.1.1.idx1 := by
        cases bit <;> simp
      obtain ⟨hq2, hrm2⟩ := hGuess (sks j) res1.1.1 _ res1.1.2 res1.2.table sigRes
        (hChoose LSAGOracleState _ {} res1 hres1) hidx hsig
      have hc := F.closeTo_bind_lsagRestrictedWordROHandler_ideal (n := n) (m := chalBits n)
        d beta sks (fun k => k == res1.1.1.ring.getD res1.1.1.idx0 [] ||
          k == res1.1.1.ring.getD res1.1.1.idx1 [])
        (adv.guess (n, res1.1.2, sigRes.1)) hq2 hrm2 { res1.2 with table := sigRes.2 } htbl2
        (fun p => PMF.pure p.1) (fun _ _ _ _ _ _ => rfl)
      dsimp only at hc
      simpa only [PMF.bind_pure, Function.comp_def, ← PMF.bind_pure_comp] using
        hc.mono (by dsimp only [err2]; gcongr)
  · simp only [hval, Bool.false_eq_true, ↓reduceIte]
    exact (CloseTo.refl _).mono zero_le

private theorem lsagAnonChallenge_closeTo_ideal {n : ℕ} {d : F.Desc} {ringSize chalBits : ℕ → ℕ}
    (Q1 rm1 out1 : ℕ) (beta : ZMod (F.order d))
    (sks : Fin (ringSize n) → ZMod (F.order d)) (adv : WordLSAGAnonAdversary F) (bit : Bool)
    (hChoose : ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool))
      (s₀ : Store) res1,
      res1 ∈ (ProbOracleComp.runWith oracle (adv.choose
        (n, ⟨d, F.encode d (beta • F.generator d),
          List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)⟩))
        s₀).support →
      (encProd encWordLSAGAnonChallenge encBits res1.1).length ≤ out1)
    (hQ1 : (adv.choose (n, ⟨d, F.encode d (beta • F.generator d),
        List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)⟩)).IsQueryBounded
      Q1)
    (hRm1 : (adv.choose (n, ⟨d, F.encode d (beta • F.generator d),
        List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)⟩)).QueriesSatisfy
      (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ rm1)) :
    let hWord := F.encode d (beta • F.generator d)
    let keyPairs := List.ofFn fun i : Fin (ringSize n) =>
      (F.encode d (sks i • F.generator d), (sks i).val.bits)
    let pkList := keyPairs.map Prod.fst
    let errC : ℝ≥0 := ((out1 + 1 : ℕ) : ℝ≥0) / 2 ^ n +
      ((out1 * (Q1 * max 1 rm1 + out1) : ℕ) : ℝ≥0) / F.order d
    CloseTo
      (do
        let res1 ← ProbOracleComp.runWith
          (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
          (adv.choose (n, ⟨d, hWord, pkList⟩)) {}
        let chal := res1.1.1
        if F.lsagAnonChallengeValid d hWord pkList res1.2 chal then
          let pk0 := chal.ring.getD chal.idx0 []
          let pk1 := chal.ring.getD chal.idx1 []
          let idx := if bit then chal.idx1 else chal.idx0
          let pk := chal.ring.getD idx []
          match keyPairs.find? (fun p => p.1 == pk) with
          | some (_, skWord) =>
            let sigRes ← ProbOracleComp.runWith
              (fun (q : Bool × List Bool) s => lsagHashStep (chalBits n) q.2 s)
              (F.lsagSignWord n d (chalBits n) hWord chal.ring chal.msg idx skWord) res1.2.table
            let res2 ← ProbOracleComp.runWith
              (F.lsagRestrictedIdealROHandler d (chalBits n) hWord pkList beta
                (fun k => k == pk0 || k == pk1))
              (adv.guess (n, res1.1.2, sigRes.1)) { res1.2 with table := sigRes.2 }
            return res2.1
          | none => return false
        else return false)
      (do
        let res1 ← ProbOracleComp.runWith
          (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
          (adv.choose (n, ⟨d, hWord, pkList⟩)) {}
        let chal := res1.1.1
        if F.lsagAnonChallengeValid d hWord pkList res1.2 chal then
          let pk0 := chal.ring.getD chal.idx0 []
          let pk1 := chal.ring.getD chal.idx1 []
          let pk := chal.ring.getD (if bit then chal.idx1 else chal.idx0) []
          let sigRes ← F.lsagSignIdeal d (chalBits n) hWord
            (F.smul (d, beta.val, pk)) chal.ring chal.msg res1.2.table
          let res2 ← ProbOracleComp.runWith
            (F.lsagRestrictedIdealROHandler d (chalBits n) hWord pkList beta
              (fun k => k == pk0 || k == pk1))
            (adv.guess (n, res1.1.2, sigRes.1)) { res1.2 with table := sigRes.2 }
          return res2.1
        else return false)
      (errC : ℝ≥0∞) := by
  intro hWord keyPairs pkList errC
  have hpkEq : pkList =
      List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d) := by
    simp only [pkList, keyPairs, List.map_ofFn]; rfl
  rw [← hpkEq] at hChoose hQ1 hRm1
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine CloseTo.bind_right _ fun res1 hres1 => ?_
  by_cases hval : F.lsagAnonChallengeValid d hWord pkList res1.2 res1.1.1
  · simp only [hval, ↓reduceIte]
    obtain ⟨htbl1, hring_le⟩ :=
      F.lsagAnonPhase1_res_bounds beta sks adv hpkEq hChoose hQ1 hRm1 hres1
    have hval' := hval
    simp only [lsagAnonChallengeValid, Bool.and_eq_true, Bool.not_eq_true'] at hval'
    have hpreIdx : F.lsagSignPrecheck d hWord res1.1.1.ring
        (if bit then res1.1.1.idx1 else res1.1.1.idx0) = true := by
      cases bit <;> simp_all
    have hpkCont : pkList.contains
        (res1.1.1.ring.getD (if bit then res1.1.1.idx1 else res1.1.1.idx0) []) = true := by
      cases bit <;> simp_all
    obtain ⟨⟨pk', skWord⟩, hfind⟩ := (F.lsagAnon_keyPairs_findSome sks _).2 hpkCont
    obtain ⟨j, hpk_eq, rfl⟩ := (F.lsagAnon_keyPairs_findSome sks _).1 hfind
    rw [hfind]
    have hpre' := hpreIdx
    simp only [lsagSignPrecheck, Bool.and_eq_true, decide_eq_true_eq] at hpre'
    have hlt : (if bit then res1.1.1.idx1 else res1.1.1.idx0) < res1.1.1.ring.length := hpre'.1.2
    let π : Fin res1.1.1.ring.length := ⟨_, hlt⟩
    have hc := closeTo_bind_lsagSignWord_lsagSignIdeal F (n := n) (m := chalBits n)
      (beta • F.generator d) (sks j) res1.1.1.ring res1.1.1.msg π hpk_eq hpreIdx res1.2.table
      (fun sig table => (ProbOracleComp.runWith
        (F.lsagRestrictedIdealROHandler d (chalBits n) hWord pkList beta
          (fun k => k == res1.1.1.ring.getD res1.1.1.idx0 [] ||
            k == res1.1.1.ring.getD res1.1.1.idx1 []))
        (adv.guess (n, res1.1.2, sig)) { res1.2 with table := table }).bind
        fun p => PMF.pure p.1)
      (fun sig t₁ t₂ hlk => by
        have hmap := F.runWith_lsagRestrictedIdealROHandler_congr_state d (chalBits n) hWord
          pkList beta
          (fun k => k == res1.1.1.ring.getD res1.1.1.idx0 [] ||
            k == res1.1.1.ring.getD res1.1.1.idx1 [])
          (adv.guess (n, res1.1.2, sig))
          (s₁ := { res1.2 with table := t₁ }) (s₂ := { res1.2 with table := t₂ }) hlk rfl rfl
        simpa only [← PMF.bind_pure_comp, Function.comp_def] using hmap)
    have hki : F.encode d (sks j • (beta • F.generator d)) =
        F.smul (d, beta.val, res1.1.1.ring.getD
          (if bit then res1.1.1.idx1 else res1.1.1.idx0) []) := by
      rw [hpk_eq, F.smul_encode, ZMod.natCast_zmod_val, smul_smul, mul_comm, ← smul_smul]
    rw [hki] at hc
    simpa only [PMF.bind_bind] using hc.mono (by dsimp only [errC]; gcongr)
  · simp only [hval, Bool.false_eq_true, ↓reduceIte]
    exact (CloseTo.refl _).mono zero_le

private theorem lsagAnonPhase1_closeTo_ideal {n : ℕ} {d : F.Desc} {ringSize chalBits : ℕ → ℕ}
    (Q1 rm1 : ℕ) (beta : ZMod (F.order d))
    (sks : Fin (ringSize n) → ZMod (F.order d)) (adv : WordLSAGAnonAdversary F) (bit : Bool)
    (hQ1 : (adv.choose (n, ⟨d, F.encode d (beta • F.generator d),
        List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)⟩)).IsQueryBounded
      Q1)
    (hRm1 : (adv.choose (n, ⟨d, F.encode d (beta • F.generator d),
        List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)⟩)).QueriesSatisfy
      (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ rm1)) :
    let hWord := F.encode d (beta • F.generator d)
    let keyPairs := List.ofFn fun i : Fin (ringSize n) =>
      (F.encode d (sks i • F.generator d), (sks i).val.bits)
    let pkList := keyPairs.map Prod.fst
    let err1 : ℝ≥0 := ((Q1 : ℕ) : ℝ≥0) * ((((rm1 + 1 : ℕ) : ℝ≥0) / 2 ^ n) +
      ((rm1 * (Q1 * max 1 rm1 + rm1) : ℕ) : ℝ≥0) / F.order d)
    CloseTo
      (do
        let res1 ← ProbOracleComp.runWith
          (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
          (adv.choose (n, ⟨d, hWord, pkList⟩)) {}
        let chal := res1.1.1
        if F.lsagAnonChallengeValid d hWord pkList res1.2 chal then
          let pk0 := chal.ring.getD chal.idx0 []
          let pk1 := chal.ring.getD chal.idx1 []
          let pk := chal.ring.getD (if bit then chal.idx1 else chal.idx0) []
          let sigRes ← F.lsagSignIdeal d (chalBits n) hWord
            (F.smul (d, beta.val, pk)) chal.ring chal.msg res1.2.table
          let res2 ← ProbOracleComp.runWith
            (F.lsagRestrictedIdealROHandler d (chalBits n) hWord pkList beta
              (fun k => k == pk0 || k == pk1))
            (adv.guess (n, res1.1.2, sigRes.1)) { res1.2 with table := sigRes.2 }
          return res2.1
        else return false)
      (F.lsagAnonIdealInner chalBits adv bit n d beta pkList) (err1 : ℝ≥0∞) := by
  intro hWord keyPairs pkList err1
  have hpkEq : pkList =
      List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d) := by
    simp only [pkList, keyPairs, List.map_ofFn]; rfl
  rw [← hpkEq] at hQ1 hRm1
  have hL : F.lsagWordROHandler n d (chalBits n) hWord keyPairs =
      F.lsagRestrictedWordROHandler n d (chalBits n) hWord keyPairs (fun _ => false) :=
    (F.lsagRestrictedWordROHandler_false n d (chalBits n) hWord keyPairs).symm
  have hR : F.lsagIdealROHandler d (chalBits n) hWord pkList beta =
      F.lsagRestrictedIdealROHandler d (chalBits n) hWord pkList beta (fun _ => false) :=
    (F.lsagRestrictedIdealROHandler_false d (chalBits n) hWord pkList beta).symm
  let cont : (WordLSAGAnonChallenge × List Bool) × LSAGOracleState → Game := fun res1 =>
    let chal := res1.1.1
    if F.lsagAnonChallengeValid d hWord pkList res1.2 chal then
      let pk0 := chal.ring.getD chal.idx0 []
      let pk1 := chal.ring.getD chal.idx1 []
      let pk := chal.ring.getD (if bit then chal.idx1 else chal.idx0) []
      (F.lsagSignIdeal d (chalBits n) hWord (F.smul (d, beta.val, pk)) chal.ring chal.msg
        res1.2.table).bind fun sigRes =>
        (ProbOracleComp.runWith
          (F.lsagRestrictedIdealROHandler d (chalBits n) hWord pkList beta
            (fun k => k == pk0 || k == pk1))
          (adv.guess (n, res1.1.2, sigRes.1)) { res1.2 with table := sigRes.2 }).bind
          fun res2 => PMF.pure res2.1
    else PMF.pure false
  have hinv : ∀ a s₁ s₂, (fun y => s₁.table.lookup y) = (fun y => s₂.table.lookup y) →
      s₁.signedPairs = s₂.signedPairs → s₁.signedHonestKeys = s₂.signedHonestKeys →
      cont (a, s₁) = cont (a, s₂) := by
    intro a s₁ s₂ htbl hsp hkeys
    dsimp only [cont]
    have hcv : F.lsagAnonChallengeValid d hWord pkList s₁ a.1 =
        F.lsagAnonChallengeValid d hWord pkList s₂ a.1 := by
      simp only [lsagAnonChallengeValid, hkeys]
    rw [hcv]
    by_cases hcv' : F.lsagAnonChallengeValid d hWord pkList s₂ a.1
    · simp only [hcv', ↓reduceIte]
      rw [hsp, hkeys]
      refine F.lsagSignIdeal_congr_lookup d (chalBits n) hWord _ a.1.ring a.1.msg htbl _
        fun sig t₁ t₂ ht => ?_
      let st₁ : LSAGOracleState :=
        { table := t₁, signedPairs := s₂.signedPairs, signedHonestKeys := s₂.signedHonestKeys }
      let st₂ : LSAGOracleState :=
        { table := t₂, signedPairs := s₂.signedPairs, signedHonestKeys := s₂.signedHonestKeys }
      have hmap := F.runWith_lsagRestrictedIdealROHandler_congr_state d (chalBits n) hWord
        pkList beta
        (fun k => k == a.1.ring.getD a.1.idx0 [] || k == a.1.ring.getD a.1.idx1 [])
        (adv.guess (n, a.2, sig)) (s₁ := st₁) (s₂ := st₂) ht rfl rfl
      simpa only [st₁, st₂, ← PMF.bind_pure_comp, Function.comp_def] using hmap
    · simp only [hcv', Bool.false_eq_true, ↓reduceIte]
  have hc := F.closeTo_bind_lsagRestrictedWordROHandler_ideal (n := n) (m := chalBits n) (b := 0)
    d beta sks (fun _ => false) (adv.choose (n, ⟨d, hWord, pkList⟩)) hQ1 hRm1 {} (by simp)
    cont hinv
  dsimp only at hc
  simp only [← hL, ← hR, cont, lsagAnonIdealInner, hWord, keyPairs, pkList, err1,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, zero_add] at hc ⊢
  exact hc

private noncomputable def lsagAnonGenIdealMid (setup : ℕ → PMF F.Desc)
    (ringSize chalBits : ℕ → ℕ) (adv : WordLSAGAnonAdversary F) (bit : Bool) (n : ℕ) : Game := do
  let d ← setup n
  let beta ← PMF.uniformOfFintype (ZMod (F.order d))
  let sks ← PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (ringSize n)
  let hWord := F.encode d (beta • F.generator d)
  let keyPairs := List.ofFn fun i : Fin (ringSize n) =>
    (F.encode d (sks i • F.generator d), (sks i).val.bits)
  let pkList := keyPairs.map Prod.fst
  let res1 ← ProbOracleComp.runWith
    (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
    (adv.choose (n, ⟨d, hWord, pkList⟩)) {}
  let (chal, advState) := res1.1
  if F.lsagAnonChallengeValid d hWord pkList res1.2 chal then
    let pk0 := chal.ring.getD chal.idx0 []
    let pk1 := chal.ring.getD chal.idx1 []
    let idx := if bit then chal.idx1 else chal.idx0
    let pk := chal.ring.getD idx []
    match keyPairs.find? (fun p => p.1 == pk) with
    | some (_, skWord) =>
      let sigRes ← ProbOracleComp.runWith
        (fun (q : Bool × List Bool) s => lsagHashStep (chalBits n) q.2 s)
        (F.lsagSignWord n d (chalBits n) hWord chal.ring chal.msg idx skWord) res1.2.table
      let res2 ← ProbOracleComp.runWith
        (F.lsagRestrictedWordROHandler n d (chalBits n) hWord keyPairs
          (fun k => k == pk0 || k == pk1))
        (adv.guess (n, advState, sigRes.1)) { res1.2 with table := sigRes.2 }
      return res2.1
    | none => return false
  else return false

private theorem lsagAnonGame_genIdeal_closeTo (setup : ℕ → PMF F.Desc)
    (ringSize chalBits : ℕ → ℕ) (adv : WordLSAGAnonAdversary F) (bit : Bool) (n : ℕ) :
    CloseTo (F.lsagAnonGame setup ringSize chalBits adv bit n)
      (F.lsagAnonGenIdealMid setup ringSize chalBits adv bit n)
      ((((1 + ringSize n : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  simp only [lsagAnonGame, lsagAnonGenIdealMid, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine CloseTo.bind_right _ fun d _ => ?_
  let step : List Bool → List (List Bool × List Bool) → Game := fun hWord keyPairs =>
    let pkList := keyPairs.map Prod.fst
    (ProbOracleComp.runWith (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
      (adv.choose (n, ⟨d, hWord, pkList⟩)) {}).bind fun res1 =>
    let (chal, advState) := res1.1
    if F.lsagAnonChallengeValid d hWord pkList res1.2 chal then
      let pk0 := chal.ring.getD chal.idx0 []
      let pk1 := chal.ring.getD chal.idx1 []
      let idx := if bit then chal.idx1 else chal.idx0
      let pk := chal.ring.getD idx []
      match keyPairs.find? (fun p => p.1 == pk) with
      | some (_, skWord) =>
        (ProbOracleComp.runWith
          (fun (q : Bool × List Bool) s => lsagHashStep (chalBits n) q.2 s)
          (F.lsagSignWord n d (chalBits n) hWord chal.ring chal.msg idx skWord)
          res1.2.table).bind fun sigRes =>
        (ProbOracleComp.runWith
          (F.lsagRestrictedWordROHandler n d (chalBits n) hWord keyPairs
            (fun k => k == pk0 || k == pk1))
          (adv.guess (n, advState, sigRes.1)) { res1.2 with table := sigRes.2 }).bind
          fun res2 => PMF.pure res2.1
      | none => PMF.pure false
    else PMF.pure false
  have htag : CloseTo (ProbComp.eval (F.lsagTagBaseGen n d))
      ((PMF.uniformOfFintype (ZMod (F.order d))).map fun beta =>
        F.encode d (beta • F.generator d)) (1 / 2 ^ n : ℝ≥0) := by
    simpa using (F.closeTo_lsagTagBaseGen n d).symm
  have hk := (F.closeTo_lsagKeysGen_ideal (ringSize n) n d).symm
  have hcomb := htag.bind fun hWord _ => hk.bind_left (step hWord)
  simp only [step, PMF.bind_map] at hcomb
  exact hcomb.mono (by rw [← ENNReal.coe_add, ← add_div, Nat.cast_add, Nat.cast_one])

private theorem closeTo_lsagAnonGame_ideal (setup : ℕ → PMF F.Desc) {ringSize chalBits : ℕ → ℕ}
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k)
    (adv : WordLSAGAnonAdversary F) (hPPT : adv.IsPPT) (bit : Bool) :
    ∃ Q1 rm1 out1 Q2 rm2 : ℕ → ℕ,
      PolynomiallyBounded Q1 ∧ PolynomiallyBounded rm1 ∧ PolynomiallyBounded out1 ∧
      PolynomiallyBounded Q2 ∧ PolynomiallyBounded rm2 ∧
      ∀ n, CloseTo
        (F.lsagAnonGame setup ringSize chalBits adv bit n)
        (F.lsagAnonIdealGame setup ringSize chalBits adv bit n)
        (((((1 + ringSize n : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) +
          (∑' d, setup n d *
            ((((Q2 n : ℕ) : ℝ≥0) * ((((rm2 n + 1 : ℕ) : ℝ≥0) / 2 ^ n) +
                ((rm2 n * (Q1 n * max 1 (rm1 n) + max 1 (out1 n) + Q2 n * max 1 (rm2 n) +
                  rm2 n) : ℕ) : ℝ≥0) / F.order d) +
              (((out1 n + 1 : ℕ) : ℝ≥0) / 2 ^ n +
                ((out1 n * (Q1 n * max 1 (rm1 n) + out1 n) : ℕ) : ℝ≥0) / F.order d) +
              ((Q1 n : ℕ) : ℝ≥0) * ((((rm1 n + 1 : ℕ) : ℝ≥0) / 2 ^ n) +
                ((rm1 n * (Q1 n * max 1 (rm1 n) + rm1 n) : ℕ) : ℝ≥0) / F.order d) : ℝ≥0) :
              ℝ≥0∞))) := by
  obtain ⟨pubB, Q1, rm1, out1, _, hQ1P, hrm1P, hout1P, _, hIdeal, hChoose⟩ :=
    F.exists_lsagAnonChooseBounds setup hdesc hring hPPT
  obtain ⟨Q2, rm2, hQ2P, hrm2P, hGuess⟩ :=
    F.exists_lsagAnonGuessBounds setup hchal hdesc hout1P hPPT
  refine ⟨Q1, rm1, out1, Q2, rm2, hQ1P, hrm1P, hout1P, hQ2P, hrm2P, fun n => ?_⟩
  refine (F.lsagAnonGame_genIdeal_closeTo setup ringSize chalBits adv bit n).trans ?_
  simp only [lsagAnonGenIdealMid, lsagAnonIdealGame, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure]
  refine CloseTo.bind_right_tsum (setup n) fun d hdn =>
    CloseTo.bind_right _ fun beta _ => CloseTo.bind_right _ fun sks _ => ?_
  obtain ⟨hQ1, hRm1, hChoose'⟩ := hChoose n _ (hIdeal n d hdn beta sks)
  have hGuess' := fun s chal idx stWord tbl sigRes hc hidx hmem =>
    hGuess n d hdn beta s chal idx stWord tbl sigRes hc hidx hmem
  have hP2 := F.lsagAnonPhase2_closeTo_ideal (Q1 n) (rm1 n) (out1 n) (Q2 n) (rm2 n)
    (ringSize := ringSize) (chalBits := chalBits) beta sks adv bit hChoose' hQ1 hRm1 hGuess'
  have hCh := F.lsagAnonChallenge_closeTo_ideal (Q1 n) (rm1 n) (out1 n)
    (ringSize := ringSize) (chalBits := chalBits) beta sks adv bit hChoose' hQ1 hRm1
  have hP1 := F.lsagAnonPhase1_closeTo_ideal (Q1 n) (rm1 n)
    (ringSize := ringSize) (chalBits := chalBits) beta sks adv bit hQ1 hRm1
  simpa only [ENNReal.coe_add, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    List.map_ofFn, Function.comp_def] using (hP2.trans hCh).trans hP1

/-! ### Real DDH experiment equals idealized anonymity game -/

private theorem lsagAnonHashSim_eval (m : ℕ) (x : List Bool)
    (table : List (List Bool × List Bool)) :
    ProbComp.eval (lsagAnonHashSim m x table) = lsagHashStep m x table := by
  simp only [lsagAnonHashSim, lsagHashStep, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, BitString.uniformList, List.lookup_eq_map_find?,
    BEq.comm (b := x)]
  cases List.find? (fun p => x == p.1) table with
  | none => simp [Function.comp_def, ← PMF.bind_pure_comp]
  | some _ => simp [PMF.bind_const]

private theorem find?_fst_isSome_eq_contains (l : List (List Bool × List Bool)) (pk : List Bool) :
    (l.find? fun p => p.1 == pk).isSome = (l.map Prod.fst).contains pk := by
  cases hf : l.find? fun p => p.1 == pk with
  | none =>
    symm
    exact Bool.eq_false_iff.mpr fun hmem => by
      have h' : pk ∈ l.map Prod.fst := List.mem_of_elem_eq_true hmem
      rw [List.mem_map] at h'
      rcases h' with ⟨⟨_, _⟩, hm, rfl⟩
      exact (List.find?_eq_none.mp hf _ hm) (beq_self_eq_true _)
  | some kv =>
    have hbeq := List.find?_some (p := fun p : List Bool × List Bool => p.1 == pk) hf
    exact (List.elem_eq_true_of_mem (List.mem_map.mpr
      ⟨kv, List.mem_of_find?_eq_some hf, beq_iff_eq.mp hbeq⟩)).symm

private theorem lsagAnonSimHandler_closeTo_ideal {n m ringMax : ℕ} {d : F.Desc}
    {hWord : List Bool} {pkKeyImgs : List (List Bool × List Bool)}
    {beta : ZMod (F.order d)} (forbid : List Bool → Bool)
    (hInv : ∀ kv ∈ pkKeyImgs, kv.2 = F.smul (d, beta.val, kv.1))
    (q : Bool × List Bool)
    (hq : q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax)
    (st : LSAGOracleState) :
    CloseTo
      (ProbComp.eval (F.lsagAnonSimHandler n d m hWord pkKeyImgs forbid q st))
      (F.lsagRestrictedIdealROHandler d m hWord (pkKeyImgs.map Prod.fst) beta forbid q st)
      ((ringMax : ℝ≥0) / 2 ^ n : ℝ≥0) := by
  rcases q with ⟨_ | _, word⟩
  · dsimp only [lsagAnonSimHandler, lsagRestrictedIdealROHandler, lsagIdealROHandler]
    set req := decoderWordLSAGSignReq.decode word
    set pk := req.ring.getD req.signerIdx []
    have hcont := find?_fst_isSome_eq_contains pkKeyImgs pk
    by_cases hf : forbid pk
    · simp only [hf, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        ProbComp.eval_pure]
      exact (CloseTo.refl _).mono (by simp)
    · by_cases hp : F.lsagSignPrecheck d hWord req.ring req.signerIdx
      · by_cases hs : (pkKeyImgs.find? fun p => p.1 == pk).isSome
        · obtain ⟨kv, hkv⟩ := Option.isSome_iff_exists.mp hs
          have hkv' := List.mem_of_find?_eq_some hkv
          have hpk_eq : kv.1 = pk :=
            beq_iff_eq.mp (List.find?_some (p := fun p : List Bool × List Bool => p.1 == pk) hkv)
          have hki : kv.2 = F.smul (d, beta.val, pk) := by rw [← hpk_eq]; exact hInv kv hkv'
          have hc := (F.closeTo_lsagSampleIdealSign_ideal n d m hWord
            (F.smul (d, beta.val, pk)) req.ring req.msg st.table).map
            (fun res => (encWordLSAGSig res.1,
              ({ table := res.2
                 signedPairs := (req.ring, req.msg) :: st.signedPairs
                 signedHonestKeys := pk :: st.signedHonestKeys } : LSAGOracleState)))
          have hrm : ((req.ring.length : ℕ) : ℝ≥0) / 2 ^ n ≤ ((ringMax : ℕ) : ℝ≥0) / 2 ^ n := by
            gcongr; exact hq rfl
          rw [← hcont, hs]
          simpa [hf, hp, hs, hkv, hki, ProbComp.eval_bind, ProbComp.eval_pure,
            ← PMF.bind_pure_comp, Function.comp_def] using hc.mono (ENNReal.coe_le_coe.mpr hrm)
        · have hs' : (pkKeyImgs.find? fun p => p.1 == pk).isSome = false := Bool.eq_false_iff.mpr hs
          have hf' : forbid pk = false := Bool.eq_false_iff.mpr hf
          rw [← hcont, hs']
          simp only [hf', Bool.not_false, Bool.true_and, hp, Bool.false_eq_true, ↓reduceIte,
            ProbComp.eval_pure]
          exact (CloseTo.refl _).mono (by simp)
      · have hf' : forbid pk = false := Bool.eq_false_iff.mpr hf
        have hp' : F.lsagSignPrecheck d hWord req.ring req.signerIdx = false :=
          Bool.eq_false_iff.mpr hp
        simp only [hf', Bool.not_false, Bool.true_and, hp', Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, ProbComp.eval_pure]
        exact (CloseTo.refl _).mono (by simp)
  · simp only [lsagAnonSimHandler, lsagRestrictedIdealROHandler, lsagIdealROHandler,
      ProbComp.eval_bind, ProbComp.eval_pure, lsagAnonHashSim_eval]
    exact (CloseTo.refl _).mono (by simp)

private noncomputable def lsagAnonSimInner (chalBits : ℕ → ℕ)
    (adv : WordLSAGAnonAdversary F) (bit : Bool) (n : ℕ) (d : F.Desc)
    (hWord : List Bool) (pkKeyImgs : List (List Bool × List Bool)) : Game :=
  let pkList := pkKeyImgs.map Prod.fst
  (ProbOracleComp.runWith
    (fun q s => ProbComp.eval (F.lsagAnonSimHandler n d (chalBits n) hWord pkKeyImgs
      (fun _ => false) q s))
    (adv.choose (n, ⟨d, hWord, pkList⟩)) {}).bind fun res1 =>
    let chal := res1.1.1
    let pk0 := chal.ring.getD chal.idx0 []
    let pk1 := chal.ring.getD chal.idx1 []
    let pk := chal.ring.getD (if bit then chal.idx1 else chal.idx0) []
    let opt := pkKeyImgs.find? fun p => p.1 == pk
    if F.lsagAnonChallengeValid d hWord pkList res1.2 chal && opt.isSome then
      (ProbComp.eval (F.lsagSampleIdealSign n d (chalBits n) hWord (opt.getD ([], [])).2
        chal.ring chal.msg res1.2.table)).bind fun sigRes =>
        (ProbOracleComp.runWith
          (fun q s => ProbComp.eval (F.lsagAnonSimHandler n d (chalBits n) hWord pkKeyImgs
            (fun k => k == pk0 || k == pk1) q s))
          (adv.guess (n, res1.1.2, sigRes.1)) { res1.2 with table := sigRes.2 }).bind
          fun res2 => PMF.pure res2.1
    else
      PMF.pure false

private theorem eval_lsagAnonToMultiDDH (chalBits : ℕ → ℕ)
    (adv : WordLSAGAnonAdversary F) (bit : Bool) (n : ℕ) (d : F.Desc)
    (u : F.Carrier d) (pairs : List (F.Carrier d × F.Carrier d)) :
    ProbComp.eval (F.lsagAnonToMultiDDH chalBits adv bit n d u pairs) =
      F.lsagAnonSimInner chalBits adv bit n d (F.encode d u)
        (pairs.map fun p => (F.encode d p.1, F.encode d p.2)) := by
  dsimp only [lsagAnonToMultiDDH, lsagAnonSimInner]
  simp only [ProbComp.eval_bind, ProbOracleComp.eval_run_interpret_eq_runWith]
  refine congrArg (PMF.bind _) (funext fun res1 => ?_)
  by_cases hc : F.lsagAnonChallengeValid d (F.encode d u)
      ((pairs.map fun p => (F.encode d p.1, F.encode d p.2)).map Prod.fst)
      res1.2 res1.1.1 && ((pairs.map fun p => (F.encode d p.1, F.encode d p.2)).find? fun p =>
        p.1 == res1.1.1.ring.getD (if bit then res1.1.1.idx1 else res1.1.1.idx0) []).isSome
  · simp only [hc, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbOracleComp.eval_run_interpret_eq_runWith]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]

private theorem lsagAnon_pkKeyImgs_findSome {L : ℕ} {d : F.Desc}
    (f : Fin L → ZMod (F.order d) × ZMod (F.order d)) (pk : List Bool) :
    let pairs := List.ofFn fun i : Fin L =>
      (F.encode d ((f i).1 • F.generator d), F.encode d ((f i).2 • F.generator d))
    ((pairs.map Prod.fst).contains pk = true →
      ∃ kv, pairs.find? (fun p => p.1 == pk) = some kv ∧ kv.1 = pk) ∧
    (∀ kv, pairs.find? (fun p => p.1 == pk) = some kv →
      ∃ j : Fin L, kv.1 = F.encode d ((f j).1 • F.generator d) ∧
        kv.2 = F.encode d ((f j).2 • F.generator d)) := by
  intro pairs
  refine ⟨?_, ?_⟩
  · intro hcont
    cases hfind : pairs.find? (fun p => p.1 == pk) with
    | some kv =>
      have hbeq := List.find?_some (p := fun p : List Bool × List Bool => p.1 == pk) hfind
      exact ⟨kv, rfl, beq_iff_eq.mp hbeq⟩
    | none =>
      have hmem : pk ∈ pairs.map Prod.fst := List.mem_of_elem_eq_true hcont
      rw [List.mem_map] at hmem
      rcases hmem with ⟨kv, hkvm, rfl⟩
      have hne := List.find?_eq_none.mp hfind _ hkvm
      simp at hne
  · intro kv hfind
    have hmem := List.mem_of_find?_eq_some hfind
    rw [List.mem_ofFn] at hmem
    rcases hmem with ⟨j, hj⟩
    exact ⟨j, congrArg Prod.fst hj.symm, congrArg Prod.snd hj.symm⟩

private theorem exists_lsagAnonDDHGuessBounds (setup : ℕ → PMF F.Desc) {chalBits : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k)
    {outLen1 : ℕ → ℕ} (hout1 : PolynomiallyBounded outLen1)
    {adv : WordLSAGAnonAdversary F} (hPPT : adv.IsPPT) :
    ∃ Q2 ringMax2 : ℕ → ℕ, PolynomiallyBounded Q2 ∧ PolynomiallyBounded ringMax2 ∧
      ∀ n, ∀ d ∈ (setup n).support, ∀ (v ki : F.Carrier d)
        (chal : WordLSAGAnonChallenge) (stWord : List Bool)
        (tbl : List (List Bool × List Bool)) (sigRes : WordLSAGSig × List (List Bool × List Bool)),
        (encProd encWordLSAGAnonChallenge encBits (chal, stWord)).length ≤ outLen1 n →
        sigRes ∈ (ProbComp.eval (F.lsagSampleIdealSign n d (chalBits n)
          (F.encode d v) (F.encode d ki) chal.ring chal.msg tbl)).support →
        (adv.guess (n, stWord, sigRes.1)).IsQueryBounded (Q2 n) ∧
        (adv.guess (n, stWord, sigRes.1)).QueriesSatisfy (fun q =>
          q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax2 n) := by
  have ⟨cd, kd, hd⟩ := hdesc
  obtain ⟨elemB, _, heB, _, helem, _, hcb⟩ := F.exists_setupEncodeBounds setup hchal hdesc
  obtain ⟨cS, dS, hsOut⟩ := F.length_lsagSampleIdealSign_sig_le
  let signInB : ℕ → ℕ := fun n =>
    16 * (n + cd * (n + 1) ^ kd + chalBits n + 2 * elemB n + outLen1 n + 6)
  let sigLenB : ℕ → ℕ := fun n => cS * (signInB n + 1) ^ dS
  have hsigP : PolynomiallyBounded sigLenB := by dsimp [sigLenB, signInB]; fun_prop
  obtain ⟨Q2, ringMax2, hQ2, hrm2, hGuess⟩ :=
    F.exists_guessBounds_of_sigLen hout1 hsigP hPPT
  refine ⟨Q2, ringMax2, hQ2, hrm2, fun n d hdn v ki chal stWord tbl sigRes hc hmem => ?_⟩
  obtain ⟨_, hrl, hml, _, _, hstl⟩ := lsagAnonChallenge_lens hc
  have hlen0 := hsOut n d (chalBits n) (F.encode d v) (F.encode d ki) chal.ring chal.msg
    tbl sigRes.1 sigRes.2 hmem
  have hin : (encLSAGSampleIdealSignParams F ⟨n, d, chalBits n, F.encode d v, F.encode d ki,
      chal.ring, chal.msg⟩).length ≤ signInB n := by
    have hd_le := hd n d hdn
    have hv_le := helem n d hdn v
    have hki_le := helem n d hdn ki
    dsimp [signInB]
    enc_len [encLSAGSampleIdealSignParams_apply, encWordLSAGAnonChallenge_apply]
  have hsig_le : (encWordLSAGSig sigRes.1).length ≤ sigLenB n :=
    hlen0.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hin 1) _))
  exact hGuess n stWord sigRes.1 hstl hsig_le

private theorem lsagAnonDDHReal_opt_eq {L : ℕ} {d : F.Desc}
    (b : ZMod (F.order d)) (sks : Fin L → ZMod (F.order d))
    (pk : List Bool)
    (hcont : ((List.ofFn fun i : Fin L =>
      (F.encode d (sks i • F.generator d),
       F.smul (d, b.val, F.encode d (sks i • F.generator d)))).map Prod.fst).contains pk = true) :
    let pkKeyImgs := List.ofFn fun i : Fin L =>
      (F.encode d (sks i • F.generator d), F.smul (d, b.val, F.encode d (sks i • F.generator d)))
    let opt := pkKeyImgs.find? fun p => p.1 == pk
    opt.isSome = true ∧ (opt.getD ([], [])).2 = F.smul (d, b.val, pk) ∧
      ∃ j : Fin L, F.smul (d, b.val, pk) = F.encode d ((b * sks j) • F.generator d) := by
  intro pkKeyImgs opt
  have hpkKI : ∀ i : Fin L,
      F.smul (d, b.val, F.encode d (sks i • F.generator d)) =
        F.encode d ((b * sks i) • F.generator d) := fun i => by
    simp only [F.smul_encode, ZMod.natCast_zmod_val, smul_smul]
  have hpair_eq : pkKeyImgs = List.ofFn fun i : Fin L =>
      (F.encode d (sks i • F.generator d), F.encode d ((b * sks i) • F.generator d)) := by
    simp only [pkKeyImgs, hpkKI]
  have hcont' : ((List.ofFn fun i : Fin L =>
      (F.encode d (sks i • F.generator d), F.encode d ((b * sks i) • F.generator d))).map
      Prod.fst).contains pk = true := by simpa only [← hpair_eq] using hcont
  obtain ⟨kv, hkv, hpk_eq⟩ := (F.lsagAnon_pkKeyImgs_findSome
    (fun i : Fin L => (sks i, b * sks i)) pk).1 hcont'
  obtain ⟨j, hj1, _⟩ := (F.lsagAnon_pkKeyImgs_findSome
    (fun i : Fin L => (sks i, b * sks i)) pk).2 kv hkv
  have hkv' : opt = some kv := by simpa only [opt, hpair_eq] using hkv
  have hInv : ∀ p ∈ pkKeyImgs, p.2 = F.smul (d, b.val, p.1) := by
    simp only [pkKeyImgs, List.mem_ofFn]; rintro _ ⟨i, rfl⟩; rfl
  refine ⟨by simp [hkv'], ?_, j, ?_⟩
  · rw [hkv', Option.getD_some, ← hpk_eq]
    exact hInv kv (List.mem_of_find?_eq_some hkv')
  · rw [← hpk_eq, hj1, F.smul_encode, ZMod.natCast_zmod_val, smul_smul]

private theorem lsagAnonDDHReal_phase2_ro_closeTo {n Q2 rm2 : ℕ} {d : F.Desc}
    {ringSize chalBits : ℕ → ℕ} (b : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d))
    (adv : WordLSAGAnonAdversary F) (bit : Bool)
    {res1 : (WordLSAGAnonChallenge × List Bool) × LSAGOracleState}
    (hGuess : ∀ (v ki : F.Carrier d) (sigRes : WordLSAGSig × List (List Bool × List Bool)),
      sigRes ∈ (ProbComp.eval (F.lsagSampleIdealSign n d (chalBits n)
        (F.encode d v) (F.encode d ki) res1.1.1.ring res1.1.1.msg res1.2.table)).support →
      (adv.guess (n, res1.1.2, sigRes.1)).IsQueryBounded Q2 ∧
      (adv.guess (n, res1.1.2, sigRes.1)).QueriesSatisfy (fun q =>
        q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ rm2))
    (j : Fin (ringSize n))
    (hsmul_pk : F.smul (d, b.val,
        res1.1.1.ring.getD (if bit then res1.1.1.idx1 else res1.1.1.idx0) []) =
      F.encode d ((b * sks j) • F.generator d)) :
    let hWord := F.encode d (b • F.generator d)
    let pkKeyImgs := List.ofFn fun i : Fin (ringSize n) =>
      (F.encode d (sks i • F.generator d), F.smul (d, b.val, F.encode d (sks i • F.generator d)))
    let pkList := pkKeyImgs.map Prod.fst
    let chal := res1.1.1
    let pk0 := chal.ring.getD chal.idx0 []
    let pk1 := chal.ring.getD chal.idx1 []
    let pk := chal.ring.getD (if bit then chal.idx1 else chal.idx0) []
    CloseTo
      ((ProbComp.eval (F.lsagSampleIdealSign n d (chalBits n) hWord
        (F.smul (d, b.val, pk)) chal.ring chal.msg res1.2.table)).bind fun sigRes =>
        (ProbOracleComp.runWith
          (fun q s => ProbComp.eval (F.lsagAnonSimHandler n d (chalBits n) hWord pkKeyImgs
            (fun k => k == pk0 || k == pk1) q s))
          (adv.guess (n, res1.1.2, sigRes.1)) { res1.2 with table := sigRes.2 }).bind
          fun res2 => PMF.pure res2.1)
      ((ProbComp.eval (F.lsagSampleIdealSign n d (chalBits n) hWord
        (F.smul (d, b.val, pk)) chal.ring chal.msg res1.2.table)).bind fun sigRes =>
        (ProbOracleComp.runWith
          (F.lsagRestrictedIdealROHandler d (chalBits n) hWord pkList b
            (fun k => k == pk0 || k == pk1))
          (adv.guess (n, res1.1.2, sigRes.1)) { res1.2 with table := sigRes.2 }).bind
          fun res2 => PMF.pure res2.1)
      ((((Q2 : ℕ) : ℝ≥0) * ((rm2 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  intro hWord pkKeyImgs pkList chal pk0 pk1 pk
  have hInv : ∀ kv ∈ pkKeyImgs, kv.2 = F.smul (d, b.val, kv.1) := by
    simp only [pkKeyImgs, List.mem_ofFn]; rintro _ ⟨i, rfl⟩; rfl
  refine (CloseTo.bind_right _ (ε :=
      (((((Q2 : ℕ) : ℝ≥0) * (((rm2 : ℕ) : ℝ≥0) / 2 ^ n)) : ℝ≥0) : ℝ≥0∞))
    fun sigRes hmem => ?_).mono (ENNReal.coe_le_coe.mpr (le_of_eq (by ring)))
  have hmem' : sigRes ∈ (ProbComp.eval (F.lsagSampleIdealSign n d (chalBits n)
      (F.encode d (b • F.generator d)) (F.encode d ((b * sks j) • F.generator d))
      chal.ring chal.msg res1.2.table)).support := by
    dsimp only [hWord, chal, pk] at hmem
    simpa only [hsmul_pk] using hmem
  obtain ⟨hqb, hqs⟩ := hGuess (b • F.generator d) ((b * sks j) • F.generator d) sigRes hmem'
  exact ((ProbOracleComp.closeTo_runWith_of_queriesSatisfy
    (fun q hq st => F.lsagAnonSimHandler_closeTo_ideal _ hInv q hq st)
    hqb hqs { res1.2 with table := sigRes.2 }).map Prod.fst).mono (le_of_eq (by
      simp only [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_mul,
        ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_ofNat]))

private theorem lsagAnonDDHReal_phase2_closeTo {n Q2 rm2 out1 : ℕ} {d : F.Desc}
    {ringSize chalBits : ℕ → ℕ} (b : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d))
    (adv : WordLSAGAnonAdversary F) (bit : Bool)
    {res1 : (WordLSAGAnonChallenge × List Bool) × LSAGOracleState}
    (hOut1 : (encProd encWordLSAGAnonChallenge encBits res1.1).length ≤ out1)
    (hGuess : ∀ (v ki : F.Carrier d) (sigRes : WordLSAGSig × List (List Bool × List Bool)),
      sigRes ∈ (ProbComp.eval (F.lsagSampleIdealSign n d (chalBits n)
        (F.encode d v) (F.encode d ki) res1.1.1.ring res1.1.1.msg res1.2.table)).support →
      (adv.guess (n, res1.1.2, sigRes.1)).IsQueryBounded Q2 ∧
      (adv.guess (n, res1.1.2, sigRes.1)).QueriesSatisfy (fun q =>
        q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ rm2)) :
    let hWord := F.encode d (b • F.generator d)
    let pkKeyImgs := List.ofFn fun i : Fin (ringSize n) =>
      (F.encode d (sks i • F.generator d), F.smul (d, b.val, F.encode d (sks i • F.generator d)))
    let pkList := pkKeyImgs.map Prod.fst
    let chal := res1.1.1
    let pk0 := chal.ring.getD chal.idx0 []
    let pk1 := chal.ring.getD chal.idx1 []
    let pk := chal.ring.getD (if bit then chal.idx1 else chal.idx0) []
    let opt := pkKeyImgs.find? fun p => p.1 == pk
    CloseTo
      (if F.lsagAnonChallengeValid d hWord pkList res1.2 chal && opt.isSome then
        (ProbComp.eval (F.lsagSampleIdealSign n d (chalBits n) hWord (opt.getD ([], [])).2
          chal.ring chal.msg res1.2.table)).bind fun sigRes =>
          (ProbOracleComp.runWith
            (fun q s => ProbComp.eval (F.lsagAnonSimHandler n d (chalBits n) hWord pkKeyImgs
              (fun k => k == pk0 || k == pk1) q s))
            (adv.guess (n, res1.1.2, sigRes.1)) { res1.2 with table := sigRes.2 }).bind
            fun res2 => PMF.pure res2.1
      else PMF.pure false)
      (if F.lsagAnonChallengeValid d hWord pkList res1.2 chal then
        (F.lsagSignIdeal d (chalBits n) hWord (F.smul (d, b.val, pk))
          chal.ring chal.msg res1.2.table).bind fun sigRes =>
          (ProbOracleComp.runWith
            (F.lsagRestrictedIdealROHandler d (chalBits n) hWord pkList b
              (fun k => k == pk0 || k == pk1))
            (adv.guess (n, res1.1.2, sigRes.1)) { res1.2 with table := sigRes.2 }).bind
            fun res2 => PMF.pure res2.1
      else PMF.pure false)
      ((((Q2 * rm2 + out1 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  intro hWord pkKeyImgs pkList chal pk0 pk1 pk opt
  by_cases hval : F.lsagAnonChallengeValid d hWord pkList res1.2 chal
  · have hval' := hval
    simp only [lsagAnonChallengeValid, Bool.and_eq_true, and_assoc] at hval'
    rcases hval' with ⟨hpre0, _, hc0, hc1, _⟩
    have hcont : pkList.contains pk = true := by
      cases bit <;> simp only [↓reduceIte, Bool.false_eq_true, pk] <;> assumption
    obtain ⟨his, hki_eq, j, hsmul_pk⟩ := F.lsagAnonDDHReal_opt_eq b sks pk hcont
    dsimp only [opt, pkKeyImgs]
    simp only [hval, his, Bool.and_self, ↓reduceIte, hki_eq]
    have hP2 := F.lsagAnonDDHReal_phase2_ro_closeTo b sks adv bit hGuess j hsmul_pk
    obtain ⟨hrl, _, _, _, _, _⟩ := lsagAnonChallenge_lens hOut1
    have hCh := ((F.closeTo_lsagSampleIdealSign_ideal n d (chalBits n) hWord
      (F.smul (d, b.val, pk)) chal.ring chal.msg res1.2.table).bind_left
      (fun sigRes => (ProbOracleComp.runWith
        (F.lsagRestrictedIdealROHandler d (chalBits n) hWord pkList b
          (fun k => k == pk0 || k == pk1))
        (adv.guess (n, res1.1.2, sigRes.1)) { res1.2 with table := sigRes.2 }).bind
        fun res2 => PMF.pure res2.1)).mono
      (ENNReal.coe_le_coe.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hrl)
        (by positivity)))
    refine (hP2.trans hCh).mono ?_
    rw [← ENNReal.coe_add]
    exact ENNReal.coe_le_coe.mpr (le_of_eq (by simp only [Nat.cast_add, Nat.cast_mul]; ring))
  · simp only [hval, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact (CloseTo.refl _).mono (by simp)

private theorem closeTo_ddhReal_lsagAnonToDDH_phase1 {n Q1 rm1 : ℕ} {d : F.Desc}
    {ringSize chalBits : ℕ → ℕ} (b : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d))
    (adv : WordLSAGAnonAdversary F)
    (hQ1 : (adv.choose (n, ⟨d, F.encode d (b • F.generator d),
      List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)⟩)).IsQueryBounded Q1)
    (hRm1 : (adv.choose (n, ⟨d, F.encode d (b • F.generator d),
      List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)⟩)).QueriesSatisfy
      (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ rm1)) :
    let pkKeyImgs := List.ofFn fun i : Fin (ringSize n) =>
      (F.encode d (sks i • F.generator d), F.smul (d, b.val, F.encode d (sks i • F.generator d)))
    let pkList := List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)
    CloseTo
      (ProbOracleComp.runWith
        (fun q s => ProbComp.eval (F.lsagAnonSimHandler n d (chalBits n)
          (F.encode d (b • F.generator d)) pkKeyImgs (fun _ => false) q s))
        (adv.choose (n, ⟨d, F.encode d (b • F.generator d), pkList⟩)) {})
      (ProbOracleComp.runWith
        (F.lsagIdealROHandler d (chalBits n) (F.encode d (b • F.generator d)) pkList b)
        (adv.choose (n, ⟨d, F.encode d (b • F.generator d), pkList⟩)) {})
      ((((Q1 * rm1 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  intro pkKeyImgs pkList
  have hpkL : pkKeyImgs.map Prod.fst = pkList := by
    simp [pkKeyImgs, pkList, List.map_ofFn, Function.comp_def]
  have hInv : ∀ kv ∈ pkKeyImgs, kv.2 = F.smul (d, b.val, kv.1) := by
    simp only [pkKeyImgs, List.mem_ofFn]; rintro _ ⟨i, rfl⟩; rfl
  rw [← F.lsagRestrictedIdealROHandler_false]
  refine (ProbOracleComp.closeTo_runWith_of_queriesSatisfy
    (fun q hq st => by
      simpa only [hpkL] using F.lsagAnonSimHandler_closeTo_ideal
        (n := n) (m := chalBits n) (ringMax := rm1) (d := d)
        (hWord := F.encode d (b • F.generator d)) (pkKeyImgs := pkKeyImgs) (beta := b)
        (fun _ => false) hInv q hq st)
    hQ1 hRm1 ({} : LSAGOracleState)).mono (le_of_eq (by
      simp [ENNReal.coe_div (pow_ne_zero n two_ne_zero), mul_div_assoc]))

private theorem closeTo_ddhReal_lsagAnonToDDH_inner {n Q1 rm1 out1 Q2 rm2 : ℕ} {d : F.Desc}
    {ringSize chalBits : ℕ → ℕ} (b : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d))
    (adv : WordLSAGAnonAdversary F) (bit : Bool)
    (hQ1 : (adv.choose (n, ⟨d, F.encode d (b • F.generator d),
      List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)⟩)).IsQueryBounded Q1)
    (hRm1 : (adv.choose (n, ⟨d, F.encode d (b • F.generator d),
      List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)⟩)).QueriesSatisfy
      (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ rm1))
    (hOut1 : ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool))
      (s₀ : Store) res1,
      res1 ∈ (ProbOracleComp.runWith oracle (adv.choose (n, ⟨d, F.encode d (b • F.generator d),
        List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)⟩)) s₀).support →
      (encProd encWordLSAGAnonChallenge encBits res1.1).length ≤ out1)
    (hGuess : ∀ (v ki : F.Carrier d) (chal : WordLSAGAnonChallenge) (stWord : List Bool)
      (tbl : List (List Bool × List Bool)) (sigRes : WordLSAGSig × List (List Bool × List Bool)),
      (encProd encWordLSAGAnonChallenge encBits (chal, stWord)).length ≤ out1 →
      sigRes ∈ (ProbComp.eval (F.lsagSampleIdealSign n d (chalBits n)
        (F.encode d v) (F.encode d ki) chal.ring chal.msg tbl)).support →
      (adv.guess (n, stWord, sigRes.1)).IsQueryBounded Q2 ∧
      (adv.guess (n, stWord, sigRes.1)).QueriesSatisfy (fun q =>
        q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ rm2)) :
    let pkKeyImgs := List.ofFn fun i : Fin (ringSize n) =>
      (F.encode d (sks i • F.generator d), F.smul (d, b.val, F.encode d (sks i • F.generator d)))
    let pkList := List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)
    CloseTo
      (F.lsagAnonSimInner chalBits adv bit n d (F.encode d (b • F.generator d)) pkKeyImgs)
      (F.lsagAnonIdealInner chalBits adv bit n d b pkList)
      ((((Q1 * rm1 + Q2 * rm2 + out1 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  intro pkKeyImgs pkList
  have hpkL : pkKeyImgs.map Prod.fst = pkList := by
    simp [pkKeyImgs, pkList, List.map_ofFn, Function.comp_def]
  dsimp only [lsagAnonSimInner, lsagAnonIdealInner]
  rw [hpkL]
  have hP1 := F.closeTo_ddhReal_lsagAnonToDDH_phase1 (chalBits := chalBits) b sks adv hQ1 hRm1
  have hP2 : ∀ res1 ∈ (ProbOracleComp.runWith
      (F.lsagIdealROHandler d (chalBits n) (F.encode d (b • F.generator d)) pkList b)
      (adv.choose (n, ⟨d, F.encode d (b • F.generator d), pkList⟩)) {}).support,
      CloseTo
        (let chal := res1.1.1
        let pk0 := chal.ring.getD chal.idx0 []
        let pk1 := chal.ring.getD chal.idx1 []
        let pk := chal.ring.getD (if bit then chal.idx1 else chal.idx0) []
        let opt := pkKeyImgs.find? fun p => p.1 == pk
        if F.lsagAnonChallengeValid d (F.encode d (b • F.generator d)) pkList res1.2 chal &&
            opt.isSome then
          (ProbComp.eval (F.lsagSampleIdealSign n d (chalBits n)
            (F.encode d (b • F.generator d)) (opt.getD ([], [])).2
            chal.ring chal.msg res1.2.table)).bind fun sigRes =>
            (ProbOracleComp.runWith
              (fun q s => ProbComp.eval (F.lsagAnonSimHandler n d (chalBits n)
                (F.encode d (b • F.generator d)) pkKeyImgs (fun k => k == pk0 || k == pk1) q s))
              (adv.guess (n, res1.1.2, sigRes.1)) { res1.2 with table := sigRes.2 }).bind
              fun res2 => PMF.pure res2.1
        else PMF.pure false)
        (let chal := res1.1.1
        let pk0 := chal.ring.getD chal.idx0 []
        let pk1 := chal.ring.getD chal.idx1 []
        let pk := chal.ring.getD (if bit then chal.idx1 else chal.idx0) []
        if F.lsagAnonChallengeValid d (F.encode d (b • F.generator d)) pkList res1.2 chal then
          (F.lsagSignIdeal d (chalBits n) (F.encode d (b • F.generator d))
            (F.smul (d, b.val, pk)) chal.ring chal.msg res1.2.table).bind fun sigRes =>
            (ProbOracleComp.runWith
              (F.lsagRestrictedIdealROHandler d (chalBits n) (F.encode d (b • F.generator d))
                pkList b (fun k => k == pk0 || k == pk1))
              (adv.guess (n, res1.1.2, sigRes.1)) { res1.2 with table := sigRes.2 }).bind
              fun res2 => PMF.pure res2.1
        else PMF.pure false)
        ((((Q2 * rm2 + out1 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    intro res1 hmem
    have hmem' : (encProd encWordLSAGAnonChallenge encBits res1.1).length ≤ out1 := by
      rw [← F.lsagRestrictedIdealROHandler_false] at hmem
      exact hOut1 _ _ {} res1 hmem
    simpa only [← hpkL] using F.lsagAnonDDHReal_phase2_closeTo b sks adv bit hmem'
      fun v ki sigRes hs => hGuess v ki res1.1.1 res1.1.2 res1.2.table sigRes hmem' hs
  exact (hP1.bind hP2).mono (ENNReal.coe_le_coe.mpr (le_of_eq (by
    simp only [Nat.cast_add]; ring)))

private theorem closeTo_multiDDHReal_lsagAnonToMultiDDH_ideal (setup : ℕ → PMF F.Desc)
    {ringSize chalBits : ℕ → ℕ} (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k)
    (adv : WordLSAGAnonAdversary F) (hPPT : adv.IsPPT) (bit : Bool) :
    ∃ num : ℕ → ℕ, PolynomiallyBounded num ∧
      ∀ n, CloseTo
        (F.toPrimeOrderGroupFamily.singleSecretMultiDDHRealGame setup ringSize
          (F.lsagAnonToMultiDDH chalBits adv bit) n)
        (F.lsagAnonIdealGame setup ringSize chalBits adv bit n)
        (((num n : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨pubB, Q1, rm1, out1, _, hQ1P, hrm1P, hout1P, _, hIdeal, hChoose⟩ :=
    F.exists_lsagAnonChooseBounds setup hdesc hring hPPT
  obtain ⟨Q2, rm2, hQ2P, hrm2P, hGuess⟩ :=
    F.exists_lsagAnonDDHGuessBounds setup hchal hdesc hout1P hPPT
  let num : ℕ → ℕ := fun n => Q1 n * rm1 n + Q2 n * rm2 n + out1 n
  refine ⟨num, by dsimp [num]; fun_prop, fun n => ?_⟩
  simp only [PrimeOrderGroupFamily.singleSecretMultiDDHRealGame, lsagAnonIdealGame,
    PrimeOrderGroupFamily.multiDDHRealTupleLaw, PMF.monad_bind_eq_bind]
  refine (CloseTo.bind_right_tsum (setup n)
    (err := fun _ => (((num n : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞)) fun d hdn => ?_).mono ?_
  · refine CloseTo.bind_right _ fun b _ => ?_
    rw [PMF.bind_map, ← Probability.PMF.iid_uniformOfFintype]
    refine CloseTo.bind_right _ fun sks _ => ?_
    dsimp only [Function.comp_def]
    rw [eval_lsagAnonToMultiDDH, List.map_ofFn]
    have hmapEq : (List.ofFn fun i : Fin (ringSize n) =>
        (F.encode d (sks i • F.generator d), F.encode d ((b * sks i) • F.generator d))) =
        List.ofFn fun i : Fin (ringSize n) =>
          (F.encode d (sks i • F.generator d),
            F.smul (d, b.val, F.encode d (sks i • F.generator d))) := by
      refine congrArg List.ofFn (funext fun i => Prod.ext rfl ?_)
      rw [F.smul_encode, ZMod.natCast_zmod_val, smul_smul]
    rw [show (List.ofFn ((fun p : F.Carrier d × F.Carrier d =>
        (F.encode d p.1, F.encode d p.2)) ∘ fun i : Fin (ringSize n) =>
          (sks i • F.generator d, (b * sks i) • F.generator d))) =
        List.ofFn fun i : Fin (ringSize n) =>
          (F.encode d (sks i • F.generator d),
            F.smul (d, b.val, F.encode d (sks i • F.generator d))) from hmapEq]
    obtain ⟨hQ1, hRm1, hOut1⟩ := hChoose n _ (hIdeal n d hdn b sks)
    exact (F.closeTo_ddhReal_lsagAnonToDDH_inner b sks adv bit hQ1 hRm1 hOut1
      fun v ki chal stWord tbl sigRes hc hs =>
        hGuess n d hdn v ki chal stWord tbl sigRes hc hs).mono (by dsimp [num]; exact le_rfl)
  · rw [ENNReal.tsum_mul_right, (setup n).tsum_coe, one_mul]

/-! ### Random Multi-DDH experiment anonymity invariance -/

private theorem list_map_pair_find? {α : Type*} (l : List α) (f : α → List Bool)
    (pk : List Bool) (hmem : pk ∈ l.map f) :
    ∃ j ∈ l, f j = pk ∧ ∀ (g : α → List Bool),
      (l.map fun i => (f i, g i)).find? (fun p => p.1 == pk) = some (pk, g j) := by
  induction l with
  | nil => simp at hmem
  | cons a t ih =>
    by_cases ha : f a == pk
    · refine ⟨a, List.mem_cons_self, beq_iff_eq.mp ha, fun g => ?_⟩
      simp only [List.map_cons, List.find?, beq_iff_eq.mp ha, beq_self_eq_true]
    · simp only [List.map_cons, List.mem_cons, beq_iff_eq] at hmem ha
      rcases hmem with rfl | hmem'
      · exact absurd rfl ha
      · obtain ⟨j, hj, hfj, hfind⟩ := ih hmem'
        refine ⟨j, List.mem_cons_of_mem _ hj, hfj, fun g => ?_⟩
        simp only [List.map_cons, List.find?, beq_false_of_ne ha, hfind g]

private theorem list_ofFn_swap_find?_ne {L : ℕ} (f g : Fin L → List Bool) (j0 j1 : Fin L)
    {pk0 pk1 : List Bool} (h0 : f j0 = pk0) (h1 : f j1 = pk1)
    (k : List Bool) (hk0 : k ≠ pk0) (hk1 : k ≠ pk1) :
    (List.ofFn fun i => (f i, g (Equiv.swap j0 j1 i))).find? (fun p => p.1 == k) =
      (List.ofFn fun i => (f i, g i)).find? (fun p => p.1 == k) := by
  have hof (ϕ : Fin L → List Bool × List Bool) : List.ofFn ϕ = (List.finRange L).map ϕ :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  rw [hof, hof]
  by_cases hmem : k ∈ (List.finRange L).map f
  · obtain ⟨jk, _, hjk, hfind⟩ := list_map_pair_find? (List.finRange L) f k hmem
    rw [hfind (fun i => g (Equiv.swap j0 j1 i)), hfind g]
    have hne0 : jk ≠ j0 := fun e => hk0 (hjk.symm.trans (e ▸ h0))
    have hne1 : jk ≠ j1 := fun e => hk1 (hjk.symm.trans (e ▸ h1))
    rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
  · have hnone (ψ : Fin L → List Bool) :
        ((List.finRange L).map fun i => (f i, ψ i)).find? (fun p => p.1 == k) = none := by
      rw [List.find?_eq_none]
      intro p hp heq
      rw [List.mem_map] at hp
      rcases hp with ⟨i, hi, rfl⟩
      exact hmem (List.mem_map.mpr ⟨i, hi, beq_iff_eq.mp heq⟩)
    rw [hnone, hnone]

private theorem lsagAnonSimHandler_mono {n : ℕ} {d : F.Desc} {m : ℕ} {hWord : List Bool}
    {pkKeyImgs : List (List Bool × List Bool)} {forbid : List Bool → Bool}
    {q : Bool × List Bool} {st st' : LSAGOracleState} {out : List Bool}
    (hmem : (out, st') ∈ (ProbComp.eval
      (F.lsagAnonSimHandler n d m hWord pkKeyImgs forbid q st)).support) :
    ∀ k ∈ st.signedHonestKeys, k ∈ st'.signedHonestKeys := by
  rcases q with ⟨_ | _, word⟩
  · dsimp only [lsagAnonSimHandler] at hmem
    split_ifs at hmem
    · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.support_pure, Set.mem_singleton_iff] at hmem
      rcases hmem with ⟨_, _, heq⟩
      obtain ⟨_, rfl⟩ := Prod.mk.inj heq
      intro k hk
      exact List.mem_cons_of_mem _ hk
    · rw [ProbComp.eval_pure, PMF.support_pure] at hmem
      obtain ⟨_, rfl⟩ := Prod.mk.inj hmem
      exact fun _ hk => hk
  · dsimp only [lsagAnonSimHandler] at hmem
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.support_pure, Set.mem_singleton_iff] at hmem
    rcases hmem with ⟨_, _, heq⟩
    obtain ⟨_, rfl⟩ := Prod.mk.inj heq
    exact fun _ hk => hk

private theorem runWith_lsagAnonSim_mono {α : Type} {n : ℕ} {d : F.Desc} {m : ℕ}
    {hWord : List Bool} {pkKeyImgs : List (List Bool × List Bool)} {forbid : List Bool → Bool}
    (prog : FunctionOracleComp Bool α) (st : LSAGOracleState) (res : α × LSAGOracleState)
    (hmem : res ∈ (ProbOracleComp.runWith
      (fun q s => ProbComp.eval (F.lsagAnonSimHandler n d m hWord pkKeyImgs forbid q s))
      prog st).support) :
    ∀ k ∈ st.signedHonestKeys, k ∈ res.2.signedHonestKeys := by
  induction prog using ProbOracleComp.induction generalizing st with
  | pure a =>
    rw [ProbOracleComp.runWith_pure, PMF.support_pure] at hmem
    obtain rfl := Set.mem_singleton_iff.mp hmem
    exact fun _ hk => hk
  | sample_bind k cont ih =>
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample] at hmem
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨⟨a, _⟩, ⟨a', _, heq⟩, hc⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ih a' st hc
  | query_bind q cont ih =>
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨⟨out, st1⟩, hq, hcont⟩
    exact fun k hk => ih out st1 hcont k (F.lsagAnonSimHandler_mono hq k hk)

private theorem find?_fst_isSome_eq_of_map_eq
    {pkKeyImgs₁ pkKeyImgs₂ : List (List Bool × List Bool)}
    (hmap : pkKeyImgs₁.map Prod.fst = pkKeyImgs₂.map Prod.fst) (pk : List Bool) :
    (pkKeyImgs₁.find? fun p => p.1 == pk).isSome =
      (pkKeyImgs₂.find? fun p => p.1 == pk).isSome := by
  rw [find?_fst_isSome_eq_contains, find?_fst_isSome_eq_contains, hmap]

private theorem runWith_lsagAnonSim_signed_eq_zero {α : Type} {n : ℕ} {d : F.Desc} {m : ℕ}
    {hWord : List Bool} (pkKeyImgs : List (List Bool × List Bool))
    (word : List Bool) (st : LSAGOracleState) (cont : List Bool → FunctionOracleComp Bool α)
    (out : α) (finalSt : LSAGOracleState)
    (hnot : (decoderWordLSAGSignReq.decode word).ring.getD
      (decoderWordLSAGSignReq.decode word).signerIdx [] ∉ finalSt.signedHonestKeys)
    (hcond : (F.lsagSignPrecheck d hWord (decoderWordLSAGSignReq.decode word).ring
        (decoderWordLSAGSignReq.decode word).signerIdx &&
      (pkKeyImgs.find? fun p => p.1 == (decoderWordLSAGSignReq.decode word).ring.getD
        (decoderWordLSAGSignReq.decode word).signerIdx []).isSome) = true) :
    ((ProbComp.eval (F.lsagAnonSimHandler n d m hWord pkKeyImgs (fun _ => false)
      (false, word) st)).bind fun x =>
      ProbOracleComp.runWith (fun q s => ProbComp.eval
        (F.lsagAnonSimHandler n d m hWord pkKeyImgs (fun _ => false) q s))
        (cont x.1) x.2) (out, finalSt) = 0 := by
  set req := decoderWordLSAGSignReq.decode word
  set pk := req.ring.getD req.signerIdx []
  rw [PMF.bind_apply, tsum_eq_zero_iff]
  intro ⟨w, xst⟩
  by_cases h1 : (ProbComp.eval (F.lsagAnonSimHandler n d m hWord pkKeyImgs (fun _ => false)
      (false, word) st)) (w, xst) = 0
  · simp [h1]
  · have hmem1 : (w, xst) ∈ (ProbComp.eval (F.lsagAnonSimHandler n d m hWord pkKeyImgs
        (fun _ => false) (false, word) st)).support := h1
    dsimp only [lsagAnonSimHandler] at hmem1
    have hcond' : (!(fun _ : List Bool => false) pk &&
        F.lsagSignPrecheck d hWord req.ring req.signerIdx &&
        (pkKeyImgs.find? fun p => p.1 == pk).isSome) = true := by
      simpa only [Bool.not_false, Bool.true_and] using hcond
    rw [hcond'] at hmem1
    simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.support_pure, Set.mem_singleton_iff] at hmem1
    rcases hmem1 with ⟨⟨_, tbl'⟩, _, heq⟩
    obtain ⟨_, rfl⟩ := Prod.mk.inj heq
    have hrun0 : ProbOracleComp.runWith (fun q s => ProbComp.eval
          (F.lsagAnonSimHandler n d m hWord pkKeyImgs (fun _ => false) q s)) (cont w)
          { table := tbl'
            signedPairs := (req.ring, req.msg) :: st.signedPairs
            signedHonestKeys := pk :: st.signedHonestKeys }
          (out, finalSt) = 0 := by
      by_contra hne
      exact hnot (F.runWith_lsagAnonSim_mono (cont w) _ (out, finalSt) hne pk List.mem_cons_self)
    exact mul_eq_zero.mpr (Or.inr hrun0)

private theorem runWith_lsagAnonSim_congr_avoid {α : Type} {n : ℕ} {d : F.Desc} {m : ℕ}
    {hWord : List Bool} {pkKeyImgs₁ pkKeyImgs₂ : List (List Bool × List Bool)}
    {avoid : List Bool → Bool}
    (hmap : pkKeyImgs₁.map Prod.fst = pkKeyImgs₂.map Prod.fst)
    (hfind : ∀ k, avoid k = false →
      pkKeyImgs₁.find? (fun p => p.1 == k) = pkKeyImgs₂.find? (fun p => p.1 == k))
    (prog : FunctionOracleComp Bool α) (st : LSAGOracleState) (out : α) (finalSt : LSAGOracleState)
    (hfinal : ∀ k, avoid k = true → k ∉ finalSt.signedHonestKeys) :
    ProbOracleComp.runWith
      (fun q s => ProbComp.eval
        (F.lsagAnonSimHandler n d m hWord pkKeyImgs₁ (fun _ => false) q s))
      prog st (out, finalSt) =
    ProbOracleComp.runWith
      (fun q s => ProbComp.eval
        (F.lsagAnonSimHandler n d m hWord pkKeyImgs₂ (fun _ => false) q s))
      prog st (out, finalSt) := by
  induction prog using ProbOracleComp.induction generalizing st with
  | pure a => simp only [ProbOracleComp.runWith_pure]
  | sample_bind k cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.map,
      PMF.bind_bind, Function.comp_def, PMF.pure_bind, PMF.bind_apply]
    exact tsum_congr fun a => congrArg (_ * ·) (ih a st)
  | query_bind q cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    rcases q with ⟨_ | _, word⟩
    · set req := decoderWordLSAGSignReq.decode word
      set pk := req.ring.getD req.signerIdx []
      by_cases hav : avoid pk = false
      · have hqeq : F.lsagAnonSimHandler n d m hWord pkKeyImgs₁ (fun _ => false) (false, word) st =
            F.lsagAnonSimHandler n d m hWord pkKeyImgs₂ (fun _ => false) (false, word) st := by
          dsimp only [lsagAnonSimHandler]
          rw [hfind _ hav]
        rw [hqeq, PMF.bind_apply, PMF.bind_apply]
        exact tsum_congr fun x => congrArg (_ * ·) (ih x.1 x.2)
      · have havT : avoid pk = true := Bool.eq_true_of_not_eq_false hav
        have his := find?_fst_isSome_eq_of_map_eq hmap pk
        by_cases hcond : (F.lsagSignPrecheck d hWord req.ring req.signerIdx &&
            (pkKeyImgs₁.find? fun p => p.1 == pk).isSome) = true
        · have hcond2 : (F.lsagSignPrecheck d hWord req.ring req.signerIdx &&
              (pkKeyImgs₂.find? fun p => p.1 == pk).isSome) = true := by
            simpa only [← his] using hcond
          rw [F.runWith_lsagAnonSim_signed_eq_zero pkKeyImgs₁ word st cont out finalSt
              (hfinal pk havT) hcond,
            F.runWith_lsagAnonSim_signed_eq_zero pkKeyImgs₂ word st cont out finalSt
              (hfinal pk havT) hcond2]
        · have hcond1F : (F.lsagSignPrecheck d hWord req.ring req.signerIdx &&
              (pkKeyImgs₁.find? fun p => p.1 == pk).isSome) = false :=
            Bool.eq_false_iff.mpr hcond
          have hcond2F : (F.lsagSignPrecheck d hWord req.ring req.signerIdx &&
              (pkKeyImgs₂.find? fun p => p.1 == pk).isSome) = false := by
            simpa only [← his] using hcond1F
          dsimp only [lsagAnonSimHandler]
          have hc1 : (!(fun _ : List Bool => false) pk &&
              F.lsagSignPrecheck d hWord req.ring req.signerIdx &&
              (pkKeyImgs₁.find? fun p => p.1 == pk).isSome) = false := by
            simpa only [Bool.not_false, Bool.true_and] using hcond1F
          have hc2 : (!(fun _ : List Bool => false) pk &&
              F.lsagSignPrecheck d hWord req.ring req.signerIdx &&
              (pkKeyImgs₂.find? fun p => p.1 == pk).isSome) = false := by
            simpa only [Bool.not_false, Bool.true_and] using hcond2F
          rw [hc1, hc2]
          simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
          exact ih [] st
    · simp only [lsagAnonSimHandler, PMF.bind_apply]
      exact tsum_congr fun x => congrArg (_ * ·) (ih x.1 x.2)

private theorem lsagAnonSimHandler_congr_forbid {n : ℕ} {d : F.Desc} {m : ℕ}
    {hWord : List Bool} {pkKeyImgs₁ pkKeyImgs₂ : List (List Bool × List Bool)}
    {forbid : List Bool → Bool}
    (hfind : ∀ k, forbid k = false →
      pkKeyImgs₁.find? (fun p => p.1 == k) = pkKeyImgs₂.find? (fun p => p.1 == k))
    (q : Bool × List Bool) (st : LSAGOracleState) :
    F.lsagAnonSimHandler n d m hWord pkKeyImgs₁ forbid q st =
      F.lsagAnonSimHandler n d m hWord pkKeyImgs₂ forbid q st := by
  rcases q with ⟨_ | _, word⟩
  · dsimp only [lsagAnonSimHandler]
    set req := decoderWordLSAGSignReq.decode word
    set pk := req.ring.getD req.signerIdx []
    by_cases hf : forbid pk
    · simp [hf]
    · have hf' : forbid pk = false := Bool.eq_false_iff.mpr hf
      simp only [hf', hfind pk hf']
  · rfl

private theorem lsagAnonDDHRandBody_swap_term {L : ℕ} {d : F.Desc}
    (chalBits : ℕ → ℕ) (adv : WordLSAGAnonAdversary F) (n : ℕ)
    (b : ZMod (F.order d)) (xVec yVec : Fin L → ZMod (F.order d))
    (res1 : (WordLSAGAnonChallenge × List Bool) × LSAGOracleState)
    (j0 j1 : Fin L)
    (hj0 : F.encode d (xVec j0 • F.generator d) = res1.1.1.ring.getD res1.1.1.idx0 [])
    (hj1 : F.encode d (xVec j1 • F.generator d) = res1.1.1.ring.getD res1.1.1.idx1 [])
    (hfind0 : ∀ g : Fin L → List Bool, ((List.finRange L).map fun i =>
      (F.encode d (xVec i • F.generator d), g i)).find?
        (fun p => p.1 == res1.1.1.ring.getD res1.1.1.idx0 []) =
      some (res1.1.1.ring.getD res1.1.1.idx0 [], g j0))
    (hfind1 : ∀ g : Fin L → List Bool, ((List.finRange L).map fun i =>
      (F.encode d (xVec i • F.generator d), g i)).find?
        (fun p => p.1 == res1.1.1.ring.getD res1.1.1.idx1 []) =
      some (res1.1.1.ring.getD res1.1.1.idx1 [], g j1))
    (hval : F.lsagAnonChallengeValid d (F.encode d (b • F.generator d))
      (List.ofFn fun i : Fin L => F.encode d (xVec i • F.generator d)) res1.2 res1.1.1 = true)
    (hn0 : (!res1.2.signedHonestKeys.contains (res1.1.1.ring.getD res1.1.1.idx0 [])) = true)
    (hn1 : (!res1.2.signedHonestKeys.contains (res1.1.1.ring.getD res1.1.1.idx1 [])) = true) :
    let hWord := F.encode d (b • F.generator d)
    let pkKeyImgs := fun yV : Fin L → ZMod (F.order d) => List.ofFn fun i : Fin L =>
      (F.encode d (xVec i • F.generator d), F.encode d (yV i • F.generator d))
    let pkList := List.ofFn fun i : Fin L => F.encode d (xVec i • F.generator d)
    let μ := PMF.uniformOfFintype (ZMod (F.order d))
    let ySw : Fin L → ZMod (F.order d) := yVec ∘ Equiv.swap j0 j1
    PMF.iid μ L ySw *
      (ProbOracleComp.runWith (fun q s => ProbComp.eval
        (F.lsagAnonSimHandler n d (chalBits n) hWord (pkKeyImgs ySw) (fun _ => false) q s))
        (adv.choose (n, ⟨d, hWord, pkList⟩)) {} res1 *
        (let chal := res1.1.1
        let pk0 := chal.ring.getD chal.idx0 []
        let pk1 := chal.ring.getD chal.idx1 []
        let pk := chal.ring.getD chal.idx0 []
        let opt := (pkKeyImgs ySw).find? fun p => p.1 == pk
        if F.lsagAnonChallengeValid d hWord pkList res1.2 chal && opt.isSome then
          (ProbComp.eval (F.lsagSampleIdealSign n d (chalBits n) hWord (opt.getD ([], [])).2
            chal.ring chal.msg res1.2.table)).bind fun sigRes =>
            (ProbOracleComp.runWith (fun q s => ProbComp.eval
              (F.lsagAnonSimHandler n d (chalBits n) hWord (pkKeyImgs ySw)
                (fun k => k == pk0 || k == pk1) q s))
              (adv.guess (n, res1.1.2, sigRes.1)) { res1.2 with table := sigRes.2 }).bind
              fun res2 => PMF.pure res2.1
        else PMF.pure false) true) =
    PMF.iid μ L yVec *
      (ProbOracleComp.runWith (fun q s => ProbComp.eval
        (F.lsagAnonSimHandler n d (chalBits n) hWord (pkKeyImgs yVec) (fun _ => false) q s))
        (adv.choose (n, ⟨d, hWord, pkList⟩)) {} res1 *
        (let chal := res1.1.1
        let pk0 := chal.ring.getD chal.idx0 []
        let pk1 := chal.ring.getD chal.idx1 []
        let pk := chal.ring.getD chal.idx1 []
        let opt := (pkKeyImgs yVec).find? fun p => p.1 == pk
        if F.lsagAnonChallengeValid d hWord pkList res1.2 chal && opt.isSome then
          (ProbComp.eval (F.lsagSampleIdealSign n d (chalBits n) hWord (opt.getD ([], [])).2
            chal.ring chal.msg res1.2.table)).bind fun sigRes =>
            (ProbOracleComp.runWith (fun q s => ProbComp.eval
              (F.lsagAnonSimHandler n d (chalBits n) hWord (pkKeyImgs yVec)
                (fun k => k == pk0 || k == pk1) q s))
              (adv.guess (n, res1.1.2, sigRes.1)) { res1.2 with table := sigRes.2 }).bind
              fun res2 => PMF.pure res2.1
        else PMF.pure false) true) := by
  intro hWord pkKeyImgs pkList μ ySw
  set chal := res1.1.1
  set pk0 := chal.ring.getD chal.idx0 []
  set pk1 := chal.ring.getD chal.idx1 []
  have hofFn : ∀ ϕ : Fin L → List Bool × List Bool,
      List.ofFn ϕ = (List.finRange L).map ϕ := fun ϕ =>
    List.ext_getElem (by simp) fun i _ _ => by simp
  have hiid : PMF.iid μ L ySw = PMF.iid μ L yVec := by
    simp only [PMF.iid_apply, ySw, Function.comp_def]
    exact Equiv.prod_comp (Equiv.swap j0 j1) (fun x => μ (yVec x))
  have hmap : (pkKeyImgs ySw).map Prod.fst = (pkKeyImgs yVec).map Prod.fst := by
    simp [pkKeyImgs, List.map_ofFn, Function.comp_def]
  have hne_find : ∀ k, (k == pk0 || k == pk1) = false →
      (pkKeyImgs ySw).find? (fun p => p.1 == k) = (pkKeyImgs yVec).find? (fun p => p.1 == k) := by
    intro k hk
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hk
    exact list_ofFn_swap_find?_ne (fun i => F.encode d (xVec i • F.generator d))
      (fun i => F.encode d (yVec i • F.generator d)) j0 j1 hj0 hj1 k hk.1 hk.2
  have hfinal : ∀ k, (k == pk0 || k == pk1) = true → k ∉ res1.2.signedHonestKeys := by
    intro k hk hm
    simp only [Bool.or_eq_true, beq_iff_eq] at hk
    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem] at hn0 hn1
    rcases hk with rfl | rfl
    · exact hn0 hm
    · exact hn1 hm
  have hp1 : ProbOracleComp.runWith (fun q s => ProbComp.eval
        (F.lsagAnonSimHandler n d (chalBits n) hWord (pkKeyImgs ySw) (fun _ => false) q s))
        (adv.choose (n, ⟨d, hWord, pkList⟩)) {} res1 =
      ProbOracleComp.runWith (fun q s => ProbComp.eval
        (F.lsagAnonSimHandler n d (chalBits n) hWord (pkKeyImgs yVec) (fun _ => false) q s))
        (adv.choose (n, ⟨d, hWord, pkList⟩)) {} res1 :=
    F.runWith_lsagAnonSim_congr_avoid hmap hne_find _ {} res1.1 res1.2 hfinal
  have hp2 : F.lsagAnonSimHandler n d (chalBits n) hWord (pkKeyImgs ySw)
        (fun k => k == pk0 || k == pk1) =
      F.lsagAnonSimHandler n d (chalBits n) hWord (pkKeyImgs yVec)
        (fun k => k == pk0 || k == pk1) := by
    funext q s
    exact F.lsagAnonSimHandler_congr_forbid hne_find q s
  have hopt0 : (pkKeyImgs ySw).find? (fun p => p.1 == pk0) =
      some (pk0, F.encode d (yVec j1 • F.generator d)) := by
    have hf := hfind0 (fun i => F.encode d (ySw i • F.generator d))
    simp only [ySw, Function.comp_def, Equiv.swap_apply_left] at hf
    simpa only [pkKeyImgs, hofFn, ySw, Function.comp_def] using hf
  have hopt1 : (pkKeyImgs yVec).find? (fun p => p.1 == pk1) =
      some (pk1, F.encode d (yVec j1 • F.generator d)) := by
    simpa only [pkKeyImgs, hofFn] using hfind1 (fun i => F.encode d (yVec i • F.generator d))
  rw [hiid, hp1]
  dsimp only
  rw [hval, hopt0, hopt1, hp2]
  simp only [Option.isSome_some, Option.getD_some, Bool.and_self, ↓reduceIte]
  rfl

private theorem lsagAnonDDHRandBody_swap_inner {L : ℕ} {d : F.Desc}
    (chalBits : ℕ → ℕ) (adv : WordLSAGAnonAdversary F) (n : ℕ)
    (b : ZMod (F.order d)) (xVec : Fin L → ZMod (F.order d))
    (res1 : (WordLSAGAnonChallenge × List Bool) × LSAGOracleState) :
    let hWord := F.encode d (b • F.generator d)
    let pkKeyImgs := fun yVec : Fin L → ZMod (F.order d) => List.ofFn fun i : Fin L =>
      (F.encode d (xVec i • F.generator d), F.encode d (yVec i • F.generator d))
    let pkList := List.ofFn fun i : Fin L => F.encode d (xVec i • F.generator d)
    let μ := PMF.uniformOfFintype (ZMod (F.order d))
    (∑' yVec, PMF.iid μ L yVec *
      (ProbOracleComp.runWith (fun q s => ProbComp.eval
        (F.lsagAnonSimHandler n d (chalBits n) hWord (pkKeyImgs yVec) (fun _ => false) q s))
        (adv.choose (n, ⟨d, hWord, pkList⟩)) {} res1 *
        (let chal := res1.1.1
        let pk0 := chal.ring.getD chal.idx0 []
        let pk1 := chal.ring.getD chal.idx1 []
        let pk := chal.ring.getD chal.idx0 []
        let opt := (pkKeyImgs yVec).find? fun p => p.1 == pk
        if F.lsagAnonChallengeValid d hWord pkList res1.2 chal && opt.isSome then
          (ProbComp.eval (F.lsagSampleIdealSign n d (chalBits n) hWord (opt.getD ([], [])).2
            chal.ring chal.msg res1.2.table)).bind fun sigRes =>
            (ProbOracleComp.runWith (fun q s => ProbComp.eval
              (F.lsagAnonSimHandler n d (chalBits n) hWord (pkKeyImgs yVec)
                (fun k => k == pk0 || k == pk1) q s))
              (adv.guess (n, res1.1.2, sigRes.1)) { res1.2 with table := sigRes.2 }).bind
              fun res2 => PMF.pure res2.1
        else PMF.pure false) true)) =
    (∑' yVec, PMF.iid μ L yVec *
      (ProbOracleComp.runWith (fun q s => ProbComp.eval
        (F.lsagAnonSimHandler n d (chalBits n) hWord (pkKeyImgs yVec) (fun _ => false) q s))
        (adv.choose (n, ⟨d, hWord, pkList⟩)) {} res1 *
        (let chal := res1.1.1
        let pk0 := chal.ring.getD chal.idx0 []
        let pk1 := chal.ring.getD chal.idx1 []
        let pk := chal.ring.getD chal.idx1 []
        let opt := (pkKeyImgs yVec).find? fun p => p.1 == pk
        if F.lsagAnonChallengeValid d hWord pkList res1.2 chal && opt.isSome then
          (ProbComp.eval (F.lsagSampleIdealSign n d (chalBits n) hWord (opt.getD ([], [])).2
            chal.ring chal.msg res1.2.table)).bind fun sigRes =>
            (ProbOracleComp.runWith (fun q s => ProbComp.eval
              (F.lsagAnonSimHandler n d (chalBits n) hWord (pkKeyImgs yVec)
                (fun k => k == pk0 || k == pk1) q s))
              (adv.guess (n, res1.1.2, sigRes.1)) { res1.2 with table := sigRes.2 }).bind
              fun res2 => PMF.pure res2.1
        else PMF.pure false) true)) := by
  intro hWord pkKeyImgs pkList μ
  set chal := res1.1.1
  set pk0 := chal.ring.getD chal.idx0 []
  set pk1 := chal.ring.getD chal.idx1 []
  by_cases hval : F.lsagAnonChallengeValid d hWord pkList res1.2 chal
  · have hval' := hval
    simp only [lsagAnonChallengeValid, Bool.and_eq_true, and_assoc] at hval'
    rcases hval' with ⟨_, _, hc0, hc1, hn0, hn1⟩
    have hmem0 : pk0 ∈ (List.finRange L).map fun i => F.encode d (xVec i • F.generator d) := by
      simpa only [← List.ofFn_eq_map] using List.mem_of_elem_eq_true hc0
    have hmem1 : pk1 ∈ (List.finRange L).map fun i => F.encode d (xVec i • F.generator d) := by
      simpa only [← List.ofFn_eq_map] using List.mem_of_elem_eq_true hc1
    obtain ⟨j0, _, hj0, hfind0⟩ := list_map_pair_find? (List.finRange L)
      (fun i => F.encode d (xVec i • F.generator d)) pk0 hmem0
    obtain ⟨j1, _, hj1, hfind1⟩ := list_map_pair_find? (List.finRange L)
      (fun i => F.encode d (xVec i • F.generator d)) pk1 hmem1
    let sw : (Fin L → ZMod (F.order d)) ≃ (Fin L → ZMod (F.order d)) :=
      { toFun := fun y => y ∘ Equiv.swap j0 j1
        invFun := fun y => y ∘ Equiv.swap j0 j1
        left_inv := fun y => funext fun i => by simp
        right_inv := fun y => funext fun i => by simp }
    rw [← sw.tsum_eq]
    exact tsum_congr fun yVec => F.lsagAnonDDHRandBody_swap_term chalBits adv n b xVec yVec res1
      j0 j1 hj0 hj1 hfind0 hfind1 hval hn0 hn1
  · simp only [hval, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.pure_apply]

private theorem lsagAnonDDHRandBody_swap_eq (ringSize chalBits : ℕ → ℕ)
    (adv : WordLSAGAnonAdversary F) (n : ℕ) {d : F.Desc}
    (b : ZMod (F.order d)) (xVec : Fin (ringSize n) → ZMod (F.order d)) :
    let hWord := F.encode d (b • F.generator d)
    let μ := PMF.uniformOfFintype (ZMod (F.order d))
    ((PMF.iid μ (ringSize n)).bind fun yVec =>
      F.lsagAnonSimInner chalBits adv false n d hWord (List.ofFn fun i : Fin (ringSize n) =>
        (F.encode d (xVec i • F.generator d), F.encode d (yVec i • F.generator d)))) true =
    ((PMF.iid μ (ringSize n)).bind fun yVec =>
      F.lsagAnonSimInner chalBits adv true n d hWord (List.ofFn fun i : Fin (ringSize n) =>
        (F.encode d (xVec i • F.generator d), F.encode d (yVec i • F.generator d)))) true := by
  intro hWord μ
  dsimp only [lsagAnonSimInner]
  have hmap (yVec : Fin (ringSize n) → ZMod (F.order d)) :
      (List.ofFn fun i : Fin (ringSize n) =>
        (F.encode d (xVec i • F.generator d), F.encode d (yVec i • F.generator d))).map Prod.fst =
      List.ofFn fun i : Fin (ringSize n) => F.encode d (xVec i • F.generator d) := by
    simp [List.map_ofFn, Function.comp_def]
  simp_rw [hmap, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  symm
  rw [tsum_comm]
  refine tsum_congr fun res1 => ?_
  symm
  simpa only [↓reduceIte, Bool.false_eq_true] using
    F.lsagAnonDDHRandBody_swap_inner chalBits adv n b xVec res1

private theorem expected_inv_order_le_one (setup : ℕ → PMF F.Desc) (n : ℕ) :
    ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ ≤ 1 := by
  calc ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹
      ≤ ∑' d, setup n d * 1 := tsum_le_tsum fun d =>
        mul_le_mul' le_rfl (ENNReal.inv_le_one.mpr
          (Nat.one_le_cast.mpr (Nat.Prime.pos (F.prime_order d))))
    _ = 1 := by simpa only [mul_one] using (setup n).tsum_coe

private theorem singleSecretMultiDDHRandom_lsagAnonToMultiDDH_eq (setup : ℕ → PMF F.Desc)
    (ringSize chalBits : ℕ → ℕ) (adv : WordLSAGAnonAdversary F) (n : ℕ) :
    F.toPrimeOrderGroupFamily.singleSecretMultiDDHRandomGame setup ringSize
      (F.lsagAnonToMultiDDH chalBits adv false) n =
    F.toPrimeOrderGroupFamily.singleSecretMultiDDHRandomGame setup ringSize
      (F.lsagAnonToMultiDDH chalBits adv true) n := by
  simp only [PrimeOrderGroupFamily.singleSecretMultiDDHRandomGame,
    PrimeOrderGroupFamily.multiDDHRandomTupleLaw, PMF.monad_bind_eq_bind]
  refine congrArg (PMF.bind _) (funext fun d =>
    congrArg (PMF.bind _) (funext fun b => ?_))
  let μ := PMF.uniformOfFintype (ZMod (F.order d))
  let e : (Fin (ringSize n) → ZMod (F.order d)) × (Fin (ringSize n) → ZMod (F.order d)) ≃
      (Fin (ringSize n) → ZMod (F.order d) × ZMod (F.order d)) :=
    ⟨fun p i => (p.1 i, p.2 i), fun B => (fun i => (B i).1, fun i => (B i).2),
      fun ⟨_, _⟩ => rfl, fun _ => rfl⟩
  have hprod : PMF.uniformOfFintype (Fin (ringSize n) → ZMod (F.order d) × ZMod (F.order d)) =
      ((PMF.iid μ (ringSize n)).bind fun xVec =>
        (PMF.iid μ (ringSize n)).map fun yVec => e (xVec, yVec)) := by
    rw [Probability.PMF.iid_uniformOfFintype]
    ext B
    simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply]
    rw [tsum_fintype, Finset.sum_eq_single (e.symm B).1]
    · rw [tsum_fintype, Finset.sum_eq_single (e.symm B).2]
      · simp only [e.apply_symm_apply, ite_true, Fintype.card_pi, Fintype.card_prod,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card, Nat.cast_pow,
          Nat.cast_mul]
        have hord : ((F.order d : ℝ≥0∞) ^ ringSize n) ≠ 0 :=
          pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero (F.prime_order d)))
        rw [mul_pow, ENNReal.mul_inv (Or.inl hord) (Or.inr hord)]
      · intro y _ hy
        simp only [ite_eq_right_iff]
        intro h
        exact absurd (congrArg Prod.snd
          (e.injective (h.symm.trans (e.apply_symm_apply B).symm))) hy
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx
      rw [mul_eq_zero, tsum_eq_zero_iff]
      right
      intro y
      simp only [ite_eq_right_iff]
      intro h
      exact absurd (congrArg Prod.fst
        (e.injective (h.symm.trans (e.apply_symm_apply B).symm))) hx
    · intro h; exact absurd (Finset.mem_univ _) h
  have hlaw (bit : Bool) :
      ((PMF.uniformOfFintype (Fin (ringSize n) → ZMod (F.order d) × ZMod (F.order d))).map fun B =>
        fun i : Fin (ringSize n) => ((B i).1 • F.generator d, (B i).2 • F.generator d)).bind
          (fun tuple => ProbComp.eval (F.lsagAnonToMultiDDH chalBits adv bit n d
            (b • F.generator d) (List.ofFn tuple))) =
      ((PMF.iid μ (ringSize n)).bind fun xVec =>
        (PMF.iid μ (ringSize n)).bind fun yVec =>
          F.lsagAnonSimInner chalBits adv bit n d (F.encode d (b • F.generator d))
            (List.ofFn fun i : Fin (ringSize n) =>
              (F.encode d (xVec i • F.generator d), F.encode d (yVec i • F.generator d)))) := by
    rw [hprod]
    simp only [eval_lsagAnonToMultiDDH, PMF.bind_bind, PMF.map, PMF.pure_bind,
      List.map_ofFn, Function.comp_def, e, Equiv.coe_fn_mk]
  rw [hlaw false, hlaw true]
  refine congrArg (PMF.bind _) (funext fun xVec => ?_)
  exact Cslib.Probability.PMF.ext_bool
    (F.lsagAnonDDHRandBody_swap_eq ringSize chalBits adv n b xVec)

/-! ### Main word-level anonymity theorem -/

private theorem lsagAnonIdeal_err_split (setup : ℕ → PMF F.Desc) {n : ℕ}
    {ringSize Q1 rm1 out1 Q2 rm2 : ℕ → ℕ} :
    let A₀ : ℕ → ℕ := fun n =>
      1 + ringSize n + Q2 n * (rm2 n + 1) + (out1 n + 1) + Q1 n * (rm1 n + 1)
    let B : ℕ → ℕ := fun n =>
      Q2 n * (rm2 n * (Q1 n * max 1 (rm1 n) + max 1 (out1 n) + Q2 n * max 1 (rm2 n) + rm2 n)) +
        out1 n * (Q1 n * max 1 (rm1 n) + out1 n) +
        Q1 n * (rm1 n * (Q1 n * max 1 (rm1 n) + rm1 n))
    (((((1 + ringSize n : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) +
      (∑' d, setup n d *
        ((((Q2 n : ℕ) : ℝ≥0) * ((((rm2 n + 1 : ℕ) : ℝ≥0) / 2 ^ n) +
            ((rm2 n * (Q1 n * max 1 (rm1 n) + max 1 (out1 n) + Q2 n * max 1 (rm2 n) +
              rm2 n) : ℕ) : ℝ≥0) / F.order d) +
          (((out1 n + 1 : ℕ) : ℝ≥0) / 2 ^ n +
            ((out1 n * (Q1 n * max 1 (rm1 n) + out1 n) : ℕ) : ℝ≥0) / F.order d) +
          ((Q1 n : ℕ) : ℝ≥0) * ((((rm1 n + 1 : ℕ) : ℝ≥0) / 2 ^ n) +
            ((rm1 n * (Q1 n * max 1 (rm1 n) + rm1 n) : ℕ) : ℝ≥0) / F.order d) : ℝ≥0) : ℝ≥0∞))) =
      ((((A₀ n : ℝ≥0) / 2 ^ n) +
        (B n : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal : ℝ≥0) : ℝ≥0∞) := by
  intro A₀ B
  have hne : ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (F.expected_inv_order_le_one setup n)
  have hsplit (d : F.Desc) : (setup n d : ℝ≥0∞) *
      ((((Q2 n : ℕ) : ℝ≥0) * ((((rm2 n + 1 : ℕ) : ℝ≥0) / 2 ^ n) +
          ((rm2 n * (Q1 n * max 1 (rm1 n) + max 1 (out1 n) + Q2 n * max 1 (rm2 n) +
            rm2 n) : ℕ) : ℝ≥0) / F.order d) +
        (((out1 n + 1 : ℕ) : ℝ≥0) / 2 ^ n +
          ((out1 n * (Q1 n * max 1 (rm1 n) + out1 n) : ℕ) : ℝ≥0) / F.order d) +
        ((Q1 n : ℕ) : ℝ≥0) * ((((rm1 n + 1 : ℕ) : ℝ≥0) / 2 ^ n) +
          ((rm1 n * (Q1 n * max 1 (rm1 n) + rm1 n) : ℕ) : ℝ≥0) / F.order d) : ℝ≥0) : ℝ≥0∞) =
      setup n d * (((Q2 n * (rm2 n + 1) + (out1 n + 1) + Q1 n * (rm1 n + 1) : ℕ) : ℝ≥0) /
        2 ^ n : ℝ≥0) + (B n : ℝ≥0∞) * (setup n d * (F.order d : ℝ≥0∞)⁻¹) := by
    have hnn :
        (((Q2 n : ℕ) : ℝ≥0) * ((((rm2 n + 1 : ℕ) : ℝ≥0) / 2 ^ n) +
            ((rm2 n * (Q1 n * max 1 (rm1 n) + max 1 (out1 n) + Q2 n * max 1 (rm2 n) +
              rm2 n) : ℕ) : ℝ≥0) / F.order d) +
          (((out1 n + 1 : ℕ) : ℝ≥0) / 2 ^ n +
            ((out1 n * (Q1 n * max 1 (rm1 n) + out1 n) : ℕ) : ℝ≥0) / F.order d) +
          ((Q1 n : ℕ) : ℝ≥0) * ((((rm1 n + 1 : ℕ) : ℝ≥0) / 2 ^ n) +
            ((rm1 n * (Q1 n * max 1 (rm1 n) + rm1 n) : ℕ) : ℝ≥0) / F.order d)) =
        ((Q2 n * (rm2 n + 1) + (out1 n + 1) + Q1 n * (rm1 n + 1) : ℕ) : ℝ≥0) / 2 ^ n +
          (B n : ℝ≥0) * (F.order d : ℝ≥0)⁻¹ := by
      dsimp [B]; simp only [div_eq_mul_inv]; push_cast; ring
    rw [hnn, ENNReal.coe_add, mul_add, ENNReal.coe_mul,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero (F.prime_order d))),
      ENNReal.coe_natCast, ENNReal.coe_natCast]
    ring
  simp_rw [hsplit]
  rw [tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, (setup n).tsum_coe, one_mul]
  simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_toNNReal hne,
    ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_natCast, ENNReal.coe_pow,
    ENNReal.coe_ofNat]
  have hadd : (((1 + ringSize n : ℕ) : ℝ≥0∞) / 2 ^ n) +
      (((Q2 n * (rm2 n + 1) + (out1 n + 1) + Q1 n * (rm1 n + 1) : ℕ) : ℝ≥0∞) / 2 ^ n) =
      ((A₀ n : ℝ≥0∞) / 2 ^ n) := by
    rw [← ENNReal.add_div, ← Nat.cast_add]
    exact congrArg (fun k : ℕ => (k : ℝ≥0∞) / 2 ^ n) (by dsimp [A₀]; ring)
  rw [← add_assoc, hadd]

private theorem closeTo_lsagAnonGame_ideal_split (setup : ℕ → PMF F.Desc)
    {ringSize chalBits : ℕ → ℕ} (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k)
    (adv : WordLSAGAnonAdversary F) (hPPT : adv.IsPPT) (bit : Bool) :
    ∃ A B : ℕ → ℕ, PolynomiallyBounded A ∧ PolynomiallyBounded B ∧
      ∀ n, Game.advantage (F.lsagAnonGame setup ringSize chalBits adv bit n)
        (F.toPrimeOrderGroupFamily.singleSecretMultiDDHRealGame setup ringSize
          (F.lsagAnonToMultiDDH chalBits adv bit) n) ≤
        ((A n : ℝ≥0) / 2 ^ n) +
          (B n : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  obtain ⟨Q1, rm1, out1, Q2, rm2, hQ1P, hrm1P, hout1P, hQ2P, hrm2P, hGame⟩ :=
    F.closeTo_lsagAnonGame_ideal setup hring hchal hdesc adv hPPT bit
  obtain ⟨num, hnumP, hDDH⟩ :=
    F.closeTo_multiDDHReal_lsagAnonToMultiDDH_ideal setup hring hchal hdesc adv hPPT bit
  let A₀ : ℕ → ℕ := fun n =>
    1 + ringSize n + Q2 n * (rm2 n + 1) + (out1 n + 1) + Q1 n * (rm1 n + 1)
  let B : ℕ → ℕ := fun n =>
    Q2 n * (rm2 n * (Q1 n * max 1 (rm1 n) + max 1 (out1 n) + Q2 n * max 1 (rm2 n) + rm2 n)) +
      out1 n * (Q1 n * max 1 (rm1 n) + out1 n) +
      Q1 n * (rm1 n * (Q1 n * max 1 (rm1 n) + rm1 n))
  let A : ℕ → ℕ := fun n => A₀ n + num n
  have hringP := hring.polynomiallyBounded
  refine ⟨A, B, by dsimp [A, A₀]; fun_prop, by dsimp [B]; fun_prop, fun n => ?_⟩
  have h1 : CloseTo (F.lsagAnonGame setup ringSize chalBits adv bit n)
      (F.lsagAnonIdealGame setup ringSize chalBits adv bit n)
      ((((A₀ n : ℝ≥0) / 2 ^ n) +
        (B n : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal : ℝ≥0) : ℝ≥0∞) :=
    (hGame n).mono (le_of_eq (F.lsagAnonIdeal_err_split setup))
  have h2 := Game.closeTo_iff_advantage_le.mp (h1.trans (hDDH n).symm)
  refine h2.trans_eq ?_
  dsimp [A]
  push_cast
  ring

private theorem lsagAnon_advantage_triangle {setup : ℕ → PMF F.Desc}
    {ringSize chalBits : ℕ → ℕ} {adv : WordLSAGAnonAdversary F}
    {A0 B0 A1 B1 : ℕ → ℕ} (n : ℕ)
    (hg0 : Game.advantage (F.lsagAnonGame setup ringSize chalBits adv false n)
      (F.toPrimeOrderGroupFamily.singleSecretMultiDDHRealGame setup ringSize
        (F.lsagAnonToMultiDDH chalBits adv false) n) ≤
      (A0 n : ℝ≥0) / 2 ^ n +
        (B0 n : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal)
    (hg1 : Game.advantage (F.lsagAnonGame setup ringSize chalBits adv true n)
      (F.toPrimeOrderGroupFamily.singleSecretMultiDDHRealGame setup ringSize
        (F.lsagAnonToMultiDDH chalBits adv true) n) ≤
      (A1 n : ℝ≥0) / 2 ^ n +
        (B1 n : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal) :
    Game.advantage (F.lsagAnonGame setup ringSize chalBits adv false n)
      (F.lsagAnonGame setup ringSize chalBits adv true n) ≤
      ((A0 n : ℝ≥0) / 2 ^ n +
        (B0 n : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal) +
      Game.advantage
        (F.toPrimeOrderGroupFamily.singleSecretMultiDDHRealGame setup ringSize
          (F.lsagAnonToMultiDDH chalBits adv false) n)
        (F.toPrimeOrderGroupFamily.singleSecretMultiDDHRandomGame setup ringSize
          (F.lsagAnonToMultiDDH chalBits adv false) n) +
      Game.advantage
        (F.toPrimeOrderGroupFamily.singleSecretMultiDDHRealGame setup ringSize
          (F.lsagAnonToMultiDDH chalBits adv true) n)
        (F.toPrimeOrderGroupFamily.singleSecretMultiDDHRandomGame setup ringSize
          (F.lsagAnonToMultiDDH chalBits adv true) n) +
      ((A1 n : ℝ≥0) / 2 ^ n +
        (B1 n : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal) := by
  have heq := F.singleSecretMultiDDHRandom_lsagAnonToMultiDDH_eq setup ringSize chalBits adv n
  have hr : Game.advantage
      (F.toPrimeOrderGroupFamily.singleSecretMultiDDHRandomGame setup ringSize
        (F.lsagAnonToMultiDDH chalBits adv false) n)
      (F.toPrimeOrderGroupFamily.singleSecretMultiDDHRealGame setup ringSize
        (F.lsagAnonToMultiDDH chalBits adv true) n) =
      Game.advantage
        (F.toPrimeOrderGroupFamily.singleSecretMultiDDHRealGame setup ringSize
          (F.lsagAnonToMultiDDH chalBits adv true) n)
        (F.toPrimeOrderGroupFamily.singleSecretMultiDDHRandomGame setup ringSize
          (F.lsagAnonToMultiDDH chalBits adv true) n) := by
    rw [heq, Game.advantage_comm]
  have h01 := Game.advantage_comm
    (F.toPrimeOrderGroupFamily.singleSecretMultiDDHRealGame setup ringSize
      (F.lsagAnonToMultiDDH chalBits adv true) n)
    (F.lsagAnonGame setup ringSize chalBits adv true n)
  game_trans
    [F.toPrimeOrderGroupFamily.singleSecretMultiDDHRealGame setup ringSize
      (F.lsagAnonToMultiDDH chalBits adv false) n,
     F.toPrimeOrderGroupFamily.singleSecretMultiDDHRandomGame setup ringSize
      (F.lsagAnonToMultiDDH chalBits adv false) n,
     F.toPrimeOrderGroupFamily.singleSecretMultiDDHRealGame setup ringSize
      (F.lsagAnonToMultiDDH chalBits adv true) n]
    using [hg0, le_rfl, le_of_eq hr, h01 ▸ hg1]

end DecodablePrimeOrderGroupFamily

namespace PrimeOrderGroupFamily

open DecodablePrimeOrderGroupFamily

/-- **Intermediate step toward Liu–Wei–Wong (ACISP 2004, `#5293`, `#640`): word-level LSAG
signer anonymity under `DDH`** in the fixed-tag-base (`h` vs. `H₂(ring)`), no-`Corrupt` shared
random-oracle model. Any uniform strict oracle-PPT two-stage adversary making adaptive `Hash` and
`Sign` queries (without an adaptive `Corrupt` oracle) wins `lsagAnonGame` with negligible
distinguishing advantage between `bit = false` and `bit = true`. -/
theorem DDH.lsagFixedBaseNoCorruptAnonSecure {F : DecodablePrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    {ringSize chalBits : ℕ → ℕ}
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k) :
    F.LSAGFixedBaseNoCorruptAnonSecure setup ringSize chalBits := by
  intro adv hPPT
  obtain ⟨A0, B0, hA0, hB0, hg0⟩ :=
    F.closeTo_lsagAnonGame_ideal_split setup hring hchal hdesc adv hPPT false
  obtain ⟨A1, B1, hA1, hB1, hg1⟩ :=
    F.closeTo_lsagAnonGame_ideal_split setup hring hchal hdesc adv hPPT true
  have hMSDDH := hDDH.singleSecretMultiDDH hring
  have hd0 := hMSDDH _ (F.isPPT_lsagAnonToMultiDDH hchal hPPT false)
  have hd1 := hMSDDH _ (F.isPPT_lsagAnonToMultiDDH hchal hPPT true)
  have hinv := DDH.negligible_expected_inv_order hDDH
  have hle : ∀ n, Game.advantage (F.lsagAnonGame setup ringSize chalBits adv false n)
      (F.lsagAnonGame setup ringSize chalBits adv true n) ≤
      ((A0 n : ℝ≥0) / 2 ^ n +
        (B0 n : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal) +
      Game.advantage
        (F.toPrimeOrderGroupFamily.singleSecretMultiDDHRealGame setup ringSize
          (F.lsagAnonToMultiDDH chalBits adv false) n)
        (F.toPrimeOrderGroupFamily.singleSecretMultiDDHRandomGame setup ringSize
          (F.lsagAnonToMultiDDH chalBits adv false) n) +
      Game.advantage
        (F.toPrimeOrderGroupFamily.singleSecretMultiDDHRealGame setup ringSize
          (F.lsagAnonToMultiDDH chalBits adv true) n)
        (F.toPrimeOrderGroupFamily.singleSecretMultiDDHRandomGame setup ringSize
          (F.lsagAnonToMultiDDH chalBits adv true) n) +
      ((A1 n : ℝ≥0) / 2 ^ n +
        (B1 n : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal) := fun n =>
    F.lsagAnon_advantage_triangle n (hg0 n) (hg1 n)
  negligible using hle

end PrimeOrderGroupFamily
end Cslib.Crypto
