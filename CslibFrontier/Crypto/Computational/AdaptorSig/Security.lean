/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.AdaptorSig.Scheme
public import CslibFrontier.Crypto.Computational.SchnorrSignature.EncodedROM
public import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
import CslibFrontier.Crypto.Computational.SchnorrSignature.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Restricted random-oracle hardness results for word-level Schnorr adaptor signatures

This module proves two restricted asymptotic random-oracle hardness results for the word-level
Schnorr adaptor signature operations in `CslibFrontier.Crypto.Computational.AdaptorSig.Scheme`
under the standard discrete-logarithm assumption `PrimeOrderGroupFamily.DiscreteLog`, with zero
new hardness assumptions:

1. **Known-witness signing-only pre-signature unforgeability
   (`DiscreteLog.knownWitnessPreSigEufCma_schnorrAdaptor`)**: given `(d, pk)` and adaptive access
   only to standard `Sign` and `H` oracles (no `PreSign` oracle), every uniform oracle-PPT forger
   wins `knownWitnessPreSigEufCmaGame` — outputting a fresh `(msg, stmt, wit, preSig)` passing
   `schnorrPreVerify` and `schnorrCommitBits (d, wit) = stmt` — with negligible probability, via a
   direct uniform oracle-PPT reduction `knownWitnessPreSigToSigForger` to
   `DiscreteLog.eufCma_schnorrNativeROMScheme`.
2. **Hardness of witness-free committed adaptation under a random challenge statement
   (`DiscreteLog.witnessFreeAdapt_schnorrAdaptor`)**: given a public key `pk` and a uniformly
   sampled challenge statement `stmtStar = F.encode d (tStar • g)`, every uniform oracle-PPT
   adversary with full adaptive access to `Sign`, arbitrary-statement `PreSign`, and `Hash` wins
   `witnessFreeAdaptGame` — outputting `(msg, ps, sig)` passing `schnorrPreVerify` on `stmtStar`,
   `schnorrROMVerify`, and the commitment relation `sig.R = F.add (d, ps.R, stmtStar)` — with
   negligible probability, via a direct zero-rewinding uniform strict-PPT reduction
   `witnessFreeAdaptToDLAdversary` to `F.DiscreteLog`.

**Scope (not full `aEUF-CMA` or `aWitExt`).** Neither theorem is the full adaptor-signature
security notion of Aumayr et al. (EUROCRYPT 2021):

* Full `aEUF-CMA` (giving the adversary an adaptive `PreSign` oracle and allowing forgeries
  without revealing a witness `wit`, including unadapted forgeries on previously pre-signed
  messages) remains open (tracked in `#5293` and `#640`).
* Full adaptor witness extractability `aWitExt` (Aumayr et al., EUROCRYPT 2021, Def. 6 — where
  the adversary chooses `(m*, Y*)`, receives `ps ← PreSign(sk, m*, Y*)`, and wins by outputting
  any valid signature `sig` on fresh `m* ∉ Q_Sign` for which witness extraction fails, without
  requiring `sig.R = ps.R + Y*`) remains open (tracked in `#5293` and `#640`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.AdaptorOp`: signing, pre-signing, and hash oracle channels.
* `Cslib.Crypto.PrimeOrderGroupFamily.knownWitnessPreSigEufCmaGame`: signing-only ROM
  pre-signature forgery experiment where the forger also outputs a valid witness for `stmt`.
* `Cslib.Crypto.PrimeOrderGroupFamily.witnessFreeAdaptGame`: full-oracle experiment for producing
  a valid `(ps, sig)` pair with `sig.R = F.add (d, ps.R, stmtStar)` under a random challenge
  statement `stmtStar`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.knownWitnessPreSigEufCma_schnorrAdaptor`:
  known-witness signing-only pre-signature unforgeability under `F.DiscreteLog` (for computable
  group-description families).
* `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.witnessFreeAdapt_schnorrAdaptor`: hardness of
  witness-free committed adaptation under a random challenge statement from `F.DiscreteLog`.

## References

This module formalizes an unregistered step; the adaptor-signature paper below is cited for
background context and is not yet registered in `references.bib`.

* L. Aumayr, O. Ersoy, A. Erwig, S. Faust, K. Hostáková, M. Maffei, P. Moreno-Sanchez, and
  S. Riahi, *Generalized Channels from Limited Blockchain Scripts and Adaptor Signatures*,
  EUROCRYPT 2021.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 10.5 and 19.2.2.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability OracleComp Turing.MultiTapeTM Protocols Protocols.AdaptorSig
open Protocols.ROMSignature
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

/-! ### Oracle channel specification -/

/-- The oracle channels exposed to an adaptor-signature adversary: standard signing (`sign`),
pre-signing (`preSign`), and random-oracle queries (`hash`). -/
inductive AdaptorOp
  | sign
  | preSign
  | hash
  deriving DecidableEq, Fintype

/-- Explicit `FinEnum` instance for `AdaptorOp`, providing the computable embedding
`encFinEnum AdaptorOp : AdaptorOp ↪ List Bool`. -/
instance instFinEnumAdaptorOp : FinEnum AdaptorOp :=
  FinEnum.ofList [.sign, .preSign, .hash] (fun op => by cases op <;> simp)

/-! ### Encodings -/

/-- Three bit words `(x, y, z)`; `x` and `y` are framed, `z` is not. Used for adaptor
pre-signature payloads `(stmt, wit, preSig)` and committed-adaptation outputs `(msg, ps, sig)`. -/
abbrev encAdaptorTriple : (List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-! ### 1. Known-witness signing-only pre-signature unforgeability -/

/-- Known-witness signing-only ROM pre-signature forgery game for word-level Schnorr adaptor
signatures: the adversary has only standard `Sign` and `H` oracles (no `PreSign` oracle) and must
output a fresh `(msg, stmt, wit, preSig)` passing `schnorrPreVerify` together with a valid witness
`wit` satisfying `schnorrCommitBits (d, wit) = stmt`. This is a restricted step toward full
`aEUF-CMA` (tracked in `#5293` and `#640`). -/
@[expose] noncomputable def knownWitnessPreSigEufCmaGame (n : ℕ) (d : F.Desc) (m : ℕ)
    (forger : F.Desc × List Bool →
      FunctionOracleComp Bool (List Bool × List Bool × List Bool × List Bool)) : Game := do
  let (pk, sk) ← ProbComp.eval (F.schnorrSigKeyGen n d)
  let ((out, pairs), cache) ←
    ProbOracleComp.runWith (forgerWorldImpl (F.schnorrNativeROMScheme n d m) sk)
      (runLoggedForger (routeWordProgram (encBitString m)
        (do
          let (msg, stmt, wit, preSig) ← forger (d, pk)
          return (msg, encAdaptorTriple (stmt, wit, preSig))))) []
  let (msg, payload) := out
  let (decStmt, decWit, decPreSig) :=
    (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode payload
  let (preOk, _) ← ProbOracleComp.runWith (roWordReply m)
    (F.schnorrPreVerify d m pk decStmt msg decPreSig) cache
  return (preOk && decide (F.schnorrCommitBits (d, decWit) = decStmt) &&
    !(pairs.map Prod.fst).contains msg)

/-- Reduction transforming a known-witness signing-only pre-signature forger `forger` into a
native Schnorr EUF-CMA forger for `wordEufCmaGame`: forward `Sign` and `H` calls directly, and
adapt the output pre-signature with its returned witness word. -/
@[expose] def knownWitnessPreSigToSigForger (description : ℕ → F.Desc)
    (forger : ℕ → F.Desc × List Bool →
      FunctionOracleComp Bool (List Bool × List Bool × List Bool × List Bool))
    (n : ℕ) (pk : List Bool) : FunctionOracleComp Bool (List Bool × List Bool) := do
  let d := description n
  let (msg, _stmt, wit, preSig) ← forger n (d, pk)
  return (msg, F.schnorrAdapt d preSig wit)

/-- When `description` is computable in polynomial time and `forger` is uniformly strict oracle-PPT,
the reduced signature forger `knownWitnessPreSigToSigForger` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_knownWitnessPreSigToSigForger {description : ℕ → F.Desc}
    (hdesc : ComputableInPolyTime description encUnary F.encDesc)
    {forger : ℕ → F.Desc × List Bool →
      FunctionOracleComp Bool (List Bool × List Bool × List Bool × List Bool)}
    (hforger : IsOraclePPTOn F.encDiscreteLogInput
      (encProd encBits encAdaptorTriple)
      (fun input => forger input.1 input.2)) :
    IsOraclePPT (encProd encBits encBits)
      (F.knownWitnessPreSigToSigForger description forger) := by
  realize_ppt [knownWitnessPreSigToSigForger]

/-- Routing + logging + adapting a `knownWitnessPreSigToSigForger` call produces the same forger
output pairs and random-oracle cache as running `forger` directly, with `schnorrAdapt` applied to
the final signature. -/
private theorem runWith_knownWitnessPreSigToSigForger (n : ℕ) (d : F.Desc) (m : ℕ)
    (sk pk : List Bool)
    (forger : F.Desc × List Bool →
      FunctionOracleComp Bool (List Bool × List Bool × List Bool × List Bool)) :
    ProbOracleComp.runWith (forgerWorldImpl (F.schnorrNativeROMScheme n d m) sk)
      (runLoggedForger (routeWordProgram (encBitString m)
        (do let out ← forger (d, pk); return (out.1, F.schnorrAdapt d out.2.2.2 out.2.2.1))))
      [] =
      (ProbOracleComp.runWith (forgerWorldImpl (F.schnorrNativeROMScheme n d m) sk)
        (runLoggedForger (routeWordProgram (encBitString m)
          (do
            let r ← forger (d, pk)
            return (r.1, encProd encBits (encProd encBits encBits) r.2)))) []).map
        (fun ((out, pairs), cache) =>
          let (_decStmt, decWit, decPreSig) :=
            (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode out.2
          (((out.1, F.schnorrAdapt d decPreSig decWit), pairs), cache)) := by
  simp only [routeWordProgram, runLoggedForger, OracleComp.interpret_bind,
    OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_pure, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
    Decoder.decode_enc]

/-- At canonical `pk = F.encode d u` and witness `wit` with `schnorrCommitBits (d, wit) = stmt`,
if `schnorrPreVerify d m (F.encode d u) stmt msg preSig` returns `true` at cache `cache`, then the
native Schnorr verifier returns `true` on `(msg, schnorrAdapt d preSig wit)` at the same cache
`cache` with probability `1` (`PMF` value on `true`). -/
private theorem schnorrNativeVerify_adapt_of_preVerify (n : ℕ) (d : F.Desc) (m : ℕ)
    (u : F.Carrier d) (msg stmt wit preSig : List Bool)
    (cache : List (List Bool × BitString m))
    (hwit : F.schnorrCommitBits (d, wit) = stmt) :
    ((ProbOracleComp.runWith (roWordReply m)
      (F.schnorrPreVerify d m (F.encode d u) stmt msg preSig) cache).bind fun res =>
      PMF.pure res.1) true ≤
      ((OracleComp.interpret (oracle (BitString m))
        ((F.schnorrNativeROMScheme n d m).verify (F.encode d u) msg
          (F.schnorrAdapt d preSig wit))).run cache).bind (fun v => PMF.pure v.1) true := by
  have hstmt : stmt = F.encode d ((ofBits wit : ZMod (F.order d)) • F.generator d) :=
    hwit.symm.trans (F.schnorrCommitBits_eq_encode d wit)
  subst hstmt
  unfold roWordReply
  rw [F.runWith_schnorrPreVerify, F.schnorrAdapt_eq_encScalar_ofBits d preSig wit]
  simp only [schnorrNativeROMScheme, schnorrEncodedROMScheme]
  rw [OracleComp.interpret_map, StateT.run_map]
  simp only [OracleComp.interpret_query, Functor.map, PMF.map, PMF.bind_bind, PMF.pure_bind,
    Function.comp_def]
  rw [show ((Decoder.bits.pair Decoder.bits).decode
      (F.schnorrAdapt d preSig (F.encScalar d (ofBits wit : ZMod (F.order d))))).1 =
      F.add (d, ((Decoder.bits.pair Decoder.bits).decode preSig).1,
        F.encode d ((ofBits wit : ZMod (F.order d)) • F.generator d)) by
    rw [decode_schnorrAdapt, schnorrCommitBits_encScalar]]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨c, _⟩ _ => ?_
  by_cases hpre : F.schnorrSigVerifyBits (d, F.encode d u, msg,
      (Decoder.bits.pair Decoder.bits).decode preSig, List.ofFn c) = true
  · rw [hpre, F.schnorrSigVerifyBits_schnorrAdapt_of_preVerify d u _ msg preSig _ hpre]
  · simp [hpre]

/-- Pointwise win-probability domination: `knownWitnessPreSigEufCmaGame` wins at most as often as
`wordEufCmaGame` of the reduced signature forger `knownWitnessPreSigToSigForger`. -/
theorem succProbability_knownWitnessPreSigEufCmaGame_le_wordEufCmaGame
    (description : ℕ → F.Desc) (m : ℕ)
    (forger : ℕ → F.Desc × List Bool →
      FunctionOracleComp Bool (List Bool × List Bool × List Bool × List Bool)) (n : ℕ) :
    Game.succProbability (F.knownWitnessPreSigEufCmaGame n (description n) m (forger n)) ≤
      Game.succProbability (wordEufCmaGame (encBitString m)
        (F.schnorrNativeROMScheme n (description n) m)
        (F.knownWitnessPreSigToSigForger description forger n)) := by
  unfold Game.succProbability knownWitnessPreSigEufCmaGame wordEufCmaGame worldGame
  simp only [eval_world_worldRealize, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine Game.succProbability_mono ?_
  refine Probability.PMF.bind_apply_mono_on_support _ true fun keys hkeys => ?_
  rw [eval_schnorrSigKeyGen, PMF.mem_support_map_iff] at hkeys
  obtain ⟨α, -, rfl⟩ := hkeys
  simp only [knownWitnessPreSigToSigForger]
  rw [runWith_knownWitnessPreSigToSigForger, PMF.bind_map]
  dsimp only [Function.comp_def]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨⟨out, pairs⟩, cache⟩ _ => ?_
  let dec := (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode out.2
  change ((ProbOracleComp.runWith (roWordReply m)
      (F.schnorrPreVerify (description n) m
        (F.encode (description n) (α • F.generator (description n)))
        dec.1 out.1 dec.2.2) cache).bind fun res =>
      PMF.pure (res.1 && decide (F.schnorrCommitBits (description n, dec.2.1) = dec.1) &&
        !(pairs.map Prod.fst).contains out.1)) true ≤
    (((OracleComp.interpret (oracle (BitString m))
        ((F.schnorrNativeROMScheme n (description n) m).verify
          (F.encode (description n) (α • F.generator (description n))) out.1
          (F.schnorrAdapt (description n) dec.2.2 dec.2.1))).run cache).bind fun verified =>
      PMF.pure (verified.1 && !(pairs.map Prod.fst).contains out.1)) true
  by_cases hfresh : (pairs.map Prod.fst).contains out.1 = true
  · simp only [hfresh, Bool.not_true, Bool.and_false, PMF.bind_const, PMF.pure_apply,
      Bool.true_eq_false, ↓reduceIte]
    exact le_rfl
  · have hfr : (pairs.map Prod.fst).contains out.1 = false := Bool.eq_false_iff.mpr hfresh
    by_cases hwit : F.schnorrCommitBits (description n, dec.2.1) = dec.1
    · simp only [hfr, Bool.not_false, hwit, decide_true, Bool.and_true]
      exact F.schnorrNativeVerify_adapt_of_preVerify n (description n) m (α • F.generator _)
        out.1 dec.1 dec.2.1 dec.2.2 cache hwit
    · have hwf : decide (F.schnorrCommitBits (description n, dec.2.1) = dec.1) = false :=
        decide_eq_false hwit
      simp only [hwf, Bool.and_false, Bool.false_and, PMF.bind_const, PMF.pure_apply,
        Bool.true_eq_false, ↓reduceIte]
      exact zero_le

/-- **Known-witness signing-only pre-signature unforgeability under
`PrimeOrderGroupFamily.DiscreteLog`**: against an adversary with only standard `Sign` and `H`
oracles (no `PreSign` oracle) that must output a witness `wit` satisfying
`schnorrCommitBits (d, wit) = stmt`, winning `knownWitnessPreSigEufCmaGame` has negligible
probability for any computable group-description family `description` and challenge width `width`
satisfying `2 ^ width n ≤ F.order (description n)` and negligible `1 / 2 ^ width n`. This is a
restricted step and does not prove full `aEUF-CMA` (tracked in `#5293` and `#640`). -/
theorem DiscreteLog.knownWitnessPreSigEufCma_schnorrAdaptor {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdesc : ComputableInPolyTime description encUnary F.encDesc)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0))
    {forger : ℕ → F.Desc × List Bool →
      FunctionOracleComp Bool (List Bool × List Bool × List Bool × List Bool)}
    (hforger : IsOraclePPTOn F.encDiscreteLogInput
      (encProd encBits encAdaptorTriple)
      (fun input => forger input.1 input.2)) :
    Negligible fun n =>
      Game.succProbability
        (F.knownWitnessPreSigEufCmaGame n (description n) (width n) (forger n)) := by
  have hdescPB : PolynomiallyBounded fun n => (F.encDesc (description n)).length :=
    ((ComputableInPolyTime.encoding_length F.encDesc).comp hdesc).polynomiallyBounded
  have heuf := DiscreteLog.eufCma_schnorrNativeROMScheme (F := F) hDL hdescPB hwidth hwq hchallenge
  have hneg := heuf.negligible (F.knownWitnessPreSigToSigForger description forger)
    (F.isOraclePPT_knownWitnessPreSigToSigForger hdesc hforger)
  have hbound : ∀ n,
      Game.succProbability
        (F.knownWitnessPreSigEufCmaGame n (description n) (width n) (forger n)) ≤
      Game.succProbability (wordEufCmaGame (encBitString (width n))
        (F.schnorrNativeROMScheme n (description n) (width n))
        (F.knownWitnessPreSigToSigForger description forger n)) :=
    fun n => F.succProbability_knownWitnessPreSigEufCmaGame_le_wordEufCmaGame description
      (width n) forger n
  negligible using hbound

/-! ### 2. Hardness of witness-free committed adaptation (`witnessFreeAdaptGame`) -/

/-- The oracle handler for `witnessFreeAdaptGame`, serving `Sign`, arbitrary-statement `PreSign`,
and `Hash` queries against a shared `ROMSignature.oracle (BitString m)` cache. -/
@[expose] noncomputable def witnessFreeAdaptHandler (n : ℕ) (d : F.Desc) (m : ℕ) (sk : List Bool) :
    AdaptorOp × List Bool → StateT (List (List Bool × BitString m)) PMF (List Bool)
  | (.sign, msg), cache =>
    ProbOracleComp.runWith (roWordReply m) (F.schnorrROMSign n d m sk msg) cache
  | (.preSign, req), cache =>
    let sm := (Decoder.bits.pair Decoder.bits).decode req
    ProbOracleComp.runWith (roWordReply m) (F.schnorrPreSign n d m sk sm.1 sm.2) cache
  | (.hash, q), cache => roWordReply m ((), q) cache

/-- Random-oracle game for witness-free committed adaptation under a random challenge statement:
draw `tStar ← uniform ZMod q`, `stmtStar := F.encode d (tStar • g)`, `(pk, sk) ← schnorrSigKeyGen`,
give `forger` `(d, pk, stmtStar)` and full adaptive access to `Sign`, arbitrary-statement `PreSign`,
and `H`, and accept when the output `(msg, ps, sig)` passes `schnorrPreVerify` on `stmtStar`,
passes `schnorrROMVerify`, and satisfies `sig.R = F.add (d, ps.R, stmtStar)`. Note: this is not
Aumayr et al.'s `aWitExt` (EUROCRYPT 2021, Def. 6), where the adversary chooses `(m*, Y*)` and
wins with any valid `sig` on fresh `m* ∉ Q_Sign` failing extraction without requiring
`sig.R = ps.R + Y*` (tracked in `#5293` and `#640`). -/
@[expose] noncomputable def witnessFreeAdaptGame (n : ℕ) (d : F.Desc) (m : ℕ)
    (forger : F.Desc × List Bool × List Bool →
      FunctionOracleComp AdaptorOp (List Bool × List Bool × List Bool)) : Game := do
  let tStar ← PMF.uniformOfFintype (ZMod (F.order d))
  let stmtStar := F.encode d (tStar • F.generator d)
  let (pk, sk) ← ProbComp.eval (F.schnorrSigKeyGen n d)
  let ((msg, ps, sig), cache) ← ProbOracleComp.runWith (F.witnessFreeAdaptHandler n d m sk)
    (forger (d, pk, stmtStar)) []
  let (preOk, cache₁) ← ProbOracleComp.runWith (roWordReply m)
    (F.schnorrPreVerify d m pk stmtStar msg ps) cache
  let (sigOk, _) ← ProbOracleComp.runWith (roWordReply m)
    (F.schnorrROMVerify d m pk msg sig) cache₁
  let psR := ((Decoder.bits.pair Decoder.bits).decode ps).1
  let sigR := ((Decoder.bits.pair Decoder.bits).decode sig).1
  return (preOk && sigOk && decide (sigR = F.add (d, psR, stmtStar)))

/-- Closed `ProbComp` realization of `schnorrROMSign` against a list-based random-oracle cache
whose answers come from `BitString.sampleList m`. -/
private noncomputable def schnorrROMSignCached (n : ℕ) (d : F.Desc) (m : ℕ) (sk msg : List Bool)
    (cache : List (List Bool × List Bool)) :
    ProbComp (List Bool × List (List Bool × List Bool)) := do
  let r ← F.sampleExp n d
  let nonce := (r % F.order d).bits
  let t := F.schnorrCommitBits (d, nonce)
  let (c, cache') ←
    memoize (fun _ => BitString.sampleList m) (encProd encBits encBits (msg, t)) cache
  return (encProd encBits encBits (t, F.schnorrRespondBits (d, sk, nonce, List.take m c)), cache')

/-- Closed `ProbComp` realization of `schnorrPreSign` against a list-based random-oracle cache. -/
private noncomputable def schnorrPreSignCached (n : ℕ) (d : F.Desc) (m : ℕ)
    (sk stmt msg : List Bool) (cache : List (List Bool × List Bool)) :
    ProbComp (List Bool × List (List Bool × List Bool)) := do
  let r ← F.sampleExp n d
  let nonce := (r % F.order d).bits
  let rPoint := F.schnorrCommitBits (d, nonce)
  let rPlusT := F.add (d, rPoint, stmt)
  let (c, cache') ← memoize (fun _ => BitString.sampleList m)
    (encProd encBits encBits (msg, rPlusT)) cache
  return (encProd encBits encBits
    (rPoint, F.schnorrRespondBits (d, sk, nonce, List.take m c)), cache')

/-- Closed `ProbComp` oracle handler substituting into `forger` inside
`witnessFreeAdaptToDLAdversary`. -/
private noncomputable def witnessFreeAdaptClosedHandler (width : ℕ → ℕ)
    (caller : (ℕ × F.Desc × List Bool) × (List Bool × List Bool))
    (req : AdaptorOp × List Bool) (cache : List (List Bool × List Bool)) :
    ProbComp (List Bool × List (List Bool × List Bool)) :=
  let n := caller.1.1
  let d := caller.1.2.1
  let sk := caller.2.2
  if req.1 == .sign then
    F.schnorrROMSignCached n d (width n) sk req.2 cache
  else if req.1 == .preSign then
    let sm := (Decoder.bits.pair Decoder.bits).decode req.2
    F.schnorrPreSignCached n d (width n) sk sm.1 sm.2 cache
  else
    memoize (fun _ => BitString.sampleList (width n)) req.2 cache

/-- Direct zero-rewinding reduction from `witnessFreeAdaptGame` to `F.discreteLogGame`: generate
`(pk, sk) ← schnorrSigKeyGen`, simulate `forger` honestly using `sk` and a memoized random oracle
over `BitString.sampleList`, and extract the witness for `stmtStar` via `schnorrExtractWit`. -/
noncomputable def witnessFreeAdaptToDLAdversary (width : ℕ → ℕ)
    (forger : ℕ → F.Desc × List Bool × List Bool →
      FunctionOracleComp AdaptorOp (List Bool × List Bool × List Bool))
    (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) := do
  let (d, stmtStar) := input
  let (pk, sk) ← F.schnorrSigKeyGen n d
  (fun ((_msg, ps, sig), _cache) => F.schnorrExtractWit d ps sig) <$>
    (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (witnessFreeAdaptClosedHandler F width ((n, d, stmtStar), (pk, sk))))
      (forger n (d, pk, stmtStar))).run []

private abbrev WitnessFreeAdaptCaller (F : PrimeOrderGroupFamily) :=
  (ℕ × F.Desc × List Bool) × (List Bool × List Bool)

private abbrev encWitnessFreeAdaptCaller (F : PrimeOrderGroupFamily) :
    WitnessFreeAdaptCaller F ↪ List Bool :=
  encProd (encProd encUnary (encProd F.encDesc encBits)) (encProd encBits encBits)

private theorem isPPTOn_witnessFreeAdaptClosedHandler (width : ℕ → ℕ)
    (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn (encHandlerCall (encWitnessFreeAdaptCaller F) (encFinEnum AdaptorOp)
        (encMemoCache encBits encBits))
      (encProd encBits (encMemoCache encBits encBits))
      (fun ⟨caller, req, cache⟩ => witnessFreeAdaptClosedHandler F width caller req cache) := by
  have := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  have _ : IsPPTOn (encProd encUnary (encProd encBits (encMemoCache encBits encBits)))
      (encProd encBits (encMemoCache encBits encBits))
      (fun p : ℕ × List Bool × List (List Bool × List Bool) =>
        memoize (fun _ => BitString.sampleList (width p.1)) p.2.1 p.2.2) :=
    IsPPTOn.memoize (keyEncoding := encBits) (valueEncoding := encBits)
      (by realize_ppt) (by realize_ppt) (by realize_ppt)
  realize_ppt [witnessFreeAdaptClosedHandler, encHandlerCall, encWitnessFreeAdaptCaller,
    schnorrROMSignCached, schnorrPreSignCached]

private theorem preserve_witnessFreeAdaptClosedHandler (width : ℕ → ℕ)
    (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ∃ g : WitnessFreeAdaptCaller F → List Bool → ℕ,
      PolyBounded
        (fun pair : WitnessFreeAdaptCaller F × List Bool =>
          (encProd (encWitnessFreeAdaptCaller F) encBits pair).length)
        (fun pair => g pair.1 pair.2) ∧
      ∀ caller req cache,
        ∀ result ∈
          (ProbComp.eval (witnessFreeAdaptClosedHandler F width caller req cache)).support,
          (encMemoCache encBits encBits result.2).length ≤
            (encMemoCache encBits encBits cache).length + g caller req.2 := by
  let queries (p : (ℕ × F.Desc) × List Bool) : ProbComp (List Bool × List Bool) := do
    let r ← F.sampleExp p.1.1 p.1.2
    let t := F.schnorrCommitBits (p.1.2, (r % F.order p.1.2).bits)
    let sm := (Decoder.bits.pair Decoder.bits).decode p.2
    return (encProd encBits encBits (p.2, t),
      encProd encBits encBits (sm.2, F.add (p.1.2, t, sm.1)))
  have hq : IsPPTOn (encProd (encProd encUnary F.encDesc) encBits) (encProd encBits encBits)
      queries := by
    have := (Decoder.bits.pair Decoder.bits).computableInPolyTime; realize_ppt [queries]
  obtain ⟨c, e, hqlen⟩ := hq.length_le
  let g (caller : WitnessFreeAdaptCaller F) (w : List Bool) : ℕ :=
    4 * (c * ((encProd (encProd encUnary F.encDesc) encBits
      ((caller.1.1, caller.1.2.1), w)).length + 1) ^ e + w.length) + 2 * width caller.1.1 + 3
  refine ⟨g, ?_, fun ⟨⟨n, d, stmtStar⟩, ⟨pk, sk⟩⟩ ⟨op, w⟩ cache result hres => ?_⟩
  · have hwb : PolyBounded (fun p : WitnessFreeAdaptCaller F × List Bool =>
        (encProd (encWitnessFreeAdaptCaller F) encBits p).length) (fun p => width p.1.1.1) :=
      (hwidth.polyBounded_length.comp (g := fun p : WitnessFreeAdaptCaller F × List Bool => p.1.1.1)
        (by dsimp only [encWitnessFreeAdaptCaller]; growth_poly)).mono fun _ => by
          simp [encUnary_apply]
    dsimp only [g, encWitnessFreeAdaptCaller]; growth_poly
  · suffices ∃ q v, q.length ≤ c * ((encProd (encProd encUnary F.encDesc) encBits
        ((n, d), w)).length + 1) ^ e + w.length ∧
        (v, result.2) ∈
          (ProbComp.eval (memoize (fun _ => BitString.sampleList (width n)) q cache)).support by
      obtain ⟨q, v, hql, hmc⟩ := this
      rw [ProbComp.eval_memoize] at hmc
      have h3 := memoize_cache_growth_le encBits encBits
        (fun _ => ProbComp.eval (BitString.sampleList (width n))) q cache (width n)
        (fun u hu => by
          rw [BitString.eval_sampleList, BitString.mem_support_uniformList_iff] at hu; exact hu.le)
        (v, result.2) hmc
      simp only [encBits_apply] at h3; dsimp only [g]; omega
    have hqSupp {r} (hr : r ∈ (ProbComp.eval (F.sampleExp n d)).support) :=
      hqlen ((n, d), w) _ <| by
        simp only [queries, pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
        exact ⟨r, hr, rfl⟩
    cases op with
    | hash => exact ⟨w, result.1, Nat.le_add_left _ _, hres⟩
    | sign =>
      supp_cases hres [witnessFreeAdaptClosedHandler, schnorrROMSignCached,
        beq_iff_eq, ↓reduceIte] with ⟨r, hr, ⟨cc, cache'⟩, hc, rfl⟩
      exact ⟨_, cc, Nat.le_trans (by enc_len) ((hqSupp hr).trans (Nat.le_add_right _ _)), hc⟩
    | preSign =>
      supp_cases hres [witnessFreeAdaptClosedHandler, schnorrPreSignCached,
        beq_iff_eq, reduceCtorEq, ↓reduceIte] with ⟨r, hr, ⟨cc, cache'⟩, hc, rfl⟩
      exact ⟨_, cc, Nat.le_trans (by enc_len) ((hqSupp hr).trans (Nat.le_add_right _ _)), hc⟩

/-- The committed-adaptation reduction `witnessFreeAdaptToDLAdversary` is uniformly strict PPT in
the discrete-logarithm input `(n, (d, stmtStar))`. -/
theorem isPPTOn_witnessFreeAdaptToDLAdversary (width : ℕ → ℕ)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    {forger : ℕ → F.Desc × List Bool × List Bool →
      FunctionOracleComp AdaptorOp (List Bool × List Bool × List Bool)}
    (hforger : IsOraclePPTOn (encProd encUnary (encDescBitsPair F.encDesc))
      encAdaptorTriple
      (fun input => forger input.1 input.2)) :
    IsPPTOn F.encDiscreteLogInput encBits
      (fun input => F.witnessFreeAdaptToDLAdversary width forger input.1 input.2) := by
  obtain ⟨g, hg, hpres⟩ := preserve_witnessFreeAdaptClosedHandler F width hwidth
  have hsub := hforger.run_interpret_preprocess_of_bounded_growth
    (input := encWitnessFreeAdaptCaller F) (operationEncoding := encFinEnum AdaptorOp)
    (stateEncoding := encMemoCache encBits encBits)
    (handler := witnessFreeAdaptClosedHandler F width)
    (prepare := fun c => (c.1.1, (c.1.2.1, c.2.1, c.1.2.2)))
    (by dsimp only [encWitnessFreeAdaptCaller, encDescBitsPair]; fun_prop)
    (isPPTOn_witnessFreeAdaptClosedHandler F width hwidth)
    (.const []) (fun _ _ => True) (fun _ => trivial) hg
    fun a req cache _ res hres => ⟨trivial, hpres a req cache res hres⟩
  have hkey : IsPPTOn F.encDiscreteLogInput (encProd encBits encBits)
      (fun a => F.schnorrSigKeyGen a.1 a.2.1) := by
    simpa only [Function.comp_def] using F.isPPTOn_schnorrSigKeyGen.preprocess
      (prepare := fun a : ℕ × F.Desc × List Bool => (a.1, a.2.1))
      (by dsimp only [encDiscreteLogInput]; fun_prop)
  have hfext : ComputableInPolyTime
      (fun p : WitnessFreeAdaptCaller F ×
        ((List Bool × List Bool × List Bool) × List (List Bool × List Bool)) =>
        F.schnorrExtractWit p.1.1.2.1 p.2.1.2.1 p.2.1.2.2)
      (encProd (encWitnessFreeAdaptCaller F)
        (encProd encAdaptorTriple (encMemoCache encBits encBits))) encBits := by
    dsimp only [encWitnessFreeAdaptCaller, encAdaptorTriple]; fun_prop
  refine (hkey.keep_input.bind (hsub.map_with
      (f := fun p out => F.schnorrExtractWit p.1.2.1 out.1.2.1 out.1.2.2) hfext)).congr
    fun ⟨n, d, stmtStar⟩ => ?_
  simp only [witnessFreeAdaptToDLAdversary, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map,
    Function.comp_def]

/-- Encode a typed `BitString m` hash cache into a bit-word hash cache. -/
private def encodeROCache {m : ℕ} (c : List (List Bool × BitString m)) :
    List (List Bool × List Bool) :=
  c.map fun e => (e.1, List.ofFn e.2)

private theorem memoize_sampleList_encodeROCache {m : ℕ} (q : List Bool)
    (c : List (List Bool × BitString m)) :
    (oracle (BitString m) q c).map (fun (ans, c') => (List.ofFn ans, encodeROCache c')) =
      ProbComp.eval (memoize (fun _ => BitString.sampleList m) q (encodeROCache c)) := by
  rw [oracle]
  dsimp only [Cslib.memoize]
  rw [encodeROCache, List.lookup_beq_congr List.instBEq instBEqOfDecidableEq,
    @List.lookup_map_snd _ _ _ instBEqOfDecidableEq]
  cases hl : @List.lookup _ _ instBEqOfDecidableEq q c with
  | some ans =>
    simp [ProbComp.eval_pure, PMF.map, PMF.pure_bind, encodeROCache]
  | none =>
    simp only [Option.map_none, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, BitString.uniformList, PMF.map, PMF.bind_bind, PMF.pure_bind,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, Function.comp_def, encodeROCache]
    rfl

private theorem adaptorHandler_encodeROCache (width : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (sk pk stmtStar : List Bool) (req : AdaptorOp × List Bool)
    (c : List (List Bool × BitString (width n))) :
    (F.witnessFreeAdaptHandler n d (width n) sk req c).map
        (fun (ans, c') => (ans, encodeROCache c')) =
      ProbComp.eval
        (witnessFreeAdaptClosedHandler F width ((n, d, stmtStar), (pk, sk)) req
          (encodeROCache c)) := by
  rcases req with ⟨op, w⟩
  cases op with
  | hash =>
    simpa [witnessFreeAdaptHandler, witnessFreeAdaptClosedHandler, roWordReply, PMF.map_comp,
      Prod.map_apply, Function.comp_def] using memoize_sampleList_encodeROCache w c
  | sign =>
    simp only [witnessFreeAdaptHandler, witnessFreeAdaptClosedHandler, schnorrROMSignCached,
      schnorrROMSign, beq_iff_eq, ↓reduceIte, runWith_norm, pmf_norm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_
    rw [← memoize_sampleList_encodeROCache]
    simp [roWordReply, pmf_norm, Function.comp_def]
  | preSign =>
    simp only [witnessFreeAdaptHandler, witnessFreeAdaptClosedHandler, schnorrPreSignCached,
      schnorrPreSign, beq_iff_eq, reduceCtorEq, ↓reduceIte, runWith_norm, pmf_norm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_
    rw [← memoize_sampleList_encodeROCache]
    simp [roWordReply, pmf_norm, Function.comp_def]

private theorem witnessFreeAdapt_verify_le_extract_eq (d : F.Desc) (m : ℕ)
    (u : F.Carrier d) (tStar : ZMod (F.order d))
    (msg ps sig : List Bool) (cache : List (List Bool × BitString m)) :
    ((ProbOracleComp.runWith (roWordReply m)
      (F.schnorrPreVerify d m (F.encode d u)
        (F.encode d (tStar • F.generator d)) msg ps) cache).bind fun preRes =>
      (ProbOracleComp.runWith (roWordReply m)
        (F.schnorrROMVerify d m (F.encode d u) msg sig) preRes.2).bind fun sigRes =>
        PMF.pure (preRes.1 && sigRes.1 &&
          decide (((Decoder.bits.pair Decoder.bits).decode sig).1 =
            F.add (d, ((Decoder.bits.pair Decoder.bits).decode ps).1,
              F.encode d (tStar • F.generator d))))) true ≤
      PMF.pure (decide ((ofBits (F.schnorrExtractWit d ps sig) : ZMod (F.order d)) = tStar))
        true := by
  by_cases hext : (ofBits (F.schnorrExtractWit d ps sig) : ZMod (F.order d)) = tStar
  · simp only [hext, decide_true, PMF.pure_apply, ↓reduceIte]
    exact PMF.coe_le_one _ true
  · have hrhs :
        PMF.pure (decide ((ofBits (F.schnorrExtractWit d ps sig) : ZMod (F.order d)) = tStar))
          true = 0 := by
      simp [hext]
    rw [hrhs]
    refine Probability.PMF.bind_apply_le_on_support _ fun ⟨preOk, cache₁⟩ hpre => ?_
    refine Probability.PMF.bind_apply_le_on_support _ fun ⟨sigOk, cache₂⟩ hsig => ?_
    rw [PMF.pure_apply]
    split_ifs with hwin
    · have hwin' : (preOk && sigOk && decide (((Decoder.bits.pair Decoder.bits).decode sig).1 =
          F.add (d, ((Decoder.bits.pair Decoder.bits).decode ps).1,
            F.encode d (tStar • F.generator d)))) = true := hwin.symm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin'
      rcases hwin' with ⟨⟨rfl, rfl⟩, hR⟩
      exact absurd (F.ofBits_schnorrExtractWit_eq_of_verify d m u tStar
        msg ps sig cache cache₁ cache₂ hpre hsig hR) hext
    · rfl

/-- Pointwise win-probability domination: every winning run of `witnessFreeAdaptGame` induces an
exact witness extraction in `F.discreteLogGame` of `witnessFreeAdaptToDLAdversary`. -/
theorem succProbability_witnessFreeAdaptGame_le_discreteLogGame
    (description : ℕ → F.Desc) (width : ℕ → ℕ)
    (forger : ℕ → F.Desc × List Bool × List Bool →
      FunctionOracleComp AdaptorOp (List Bool × List Bool × List Bool)) (n : ℕ) :
    Game.succProbability (F.witnessFreeAdaptGame n (description n) (width n) (forger n)) ≤
      Game.succProbability (F.discreteLogGame (fun n => PMF.pure (description n))
        (F.witnessFreeAdaptToDLAdversary width forger) n) := by
  unfold Game.succProbability witnessFreeAdaptGame discreteLogGame witnessFreeAdaptToDLAdversary
  simp only [pmf_norm, Function.comp_def]
  refine Game.succProbability_mono ?_
  refine Probability.PMF.bind_apply_mono_on_support _ true fun tStar _ => ?_
  refine Probability.PMF.bind_apply_mono_on_support _ true fun keys hkeys => ?_
  rw [eval_schnorrSigKeyGen, PMF.mem_support_map_iff] at hkeys
  obtain ⟨α, -, rfl⟩ := hkeys
  dsimp only
  let d := description n
  let m := width n
  let pk := F.encode d (α • F.generator d)
  let stmt := F.encode d (tStar • F.generator d)
  have hsim := ProbOracleComp.runWith_map_state
    (F.witnessFreeAdaptHandler n d m (F.encScalar d α))
    (fun q c => ProbComp.eval
      (witnessFreeAdaptClosedHandler F width ((n, d, stmt), (pk, F.encScalar d α)) q c))
    encodeROCache
    (fun q c => F.adaptorHandler_encodeROCache width n d (F.encScalar d α) pk stmt q c)
    (forger n (d, pk, stmt)) []
  rw [← ProbOracleComp.eval_run_interpret_eq_runWith] at hsim
  have hmrg := congrArg (PMF.map fun p : (List Bool × List Bool × List Bool) ×
      List (List Bool × List Bool) =>
    decide ((ofBits (F.schnorrExtractWit d p.1.2.1 p.1.2.2) : ZMod (F.order d)) = tStar)) hsim
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, encodeROCache,
    List.map_nil] at hmrg
  dsimp only [d, m, pk, stmt] at hmrg
  rw [← hmrg]
  exact PMF.bind_apply_mono_on_support _ true fun ⟨⟨msg, ps, sig⟩, cache⟩ _ =>
    F.witnessFreeAdapt_verify_le_extract_eq d m (α • F.generator d) tStar msg ps sig cache

/-- **Hardness of witness-free committed adaptation under `PrimeOrderGroupFamily.DiscreteLog`**:
given a random challenge statement `stmtStar = F.encode d (tStar • g)`, every uniform oracle-PPT
adversary with adaptive `Sign`, arbitrary-statement `PreSign`, and `Hash` access wins
`witnessFreeAdaptGame` — producing a valid `(ps, sig)` pair with `sig.R = F.add (d, ps.R, stmtStar)`
— with negligible probability. This does not prove Aumayr et al.'s `aWitExt` (EUROCRYPT 2021,
Def. 6), which remains open (tracked in `#5293` and `#640`). -/
theorem DiscreteLog.witnessFreeAdapt_schnorrAdaptor {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    {forger : ℕ → F.Desc × List Bool × List Bool →
      FunctionOracleComp AdaptorOp (List Bool × List Bool × List Bool)}
    (hforger : IsOraclePPTOn (encProd encUnary (encDescBitsPair F.encDesc))
      encAdaptorTriple
      (fun input => forger input.1 input.2)) :
    Negligible fun n =>
      Game.succProbability (F.witnessFreeAdaptGame n (description n) (width n) (forger n)) := by
  have hbreak := hDL (F.witnessFreeAdaptToDLAdversary width forger)
    (F.isPPTOn_witnessFreeAdaptToDLAdversary width hwidth hforger)
  have hbound : ∀ n,
      Game.succProbability (F.witnessFreeAdaptGame n (description n) (width n) (forger n)) ≤
      Game.succProbability (F.discreteLogGame (fun n => PMF.pure (description n))
        (F.witnessFreeAdaptToDLAdversary width forger) n) :=
    fun n => F.succProbability_witnessFreeAdaptGame_le_discreteLogGame description width forger n
  negligible using hbound

end Cslib.Crypto.PrimeOrderGroupFamily
