/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Crypto.Computational.ForgerBridge
public import CslibFrontier.Crypto.Computational.GeneratorReindex
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Domain
public import CslibFrontier.Crypto.Game.Forgery
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Norm
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler
import CslibFrontier.Probability.PMF
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform message authentication codes and PRF-based MACs

A uniform symmetric message authentication code (`MACScheme`) consists of a polynomial-time
message-length schedule `msgLen : ℕ → ℕ` (defaulting to `id`), a strict probabilistic
polynomial-time key generator `keyGen`, a strict probabilistic polynomial-time tag generator `sign`,
and a deterministic polynomial-time tag verifier `verify` that accepts every tag produced by `sign`
on a `msgLen n`-bit message under a secret key sampled at security parameter `n`. Unlike digital
signatures (`SignatureScheme`), verification uses the same secret key as tag generation, and the
adversary receives no public key.

We formalize both strong (fresh-pair) existential unforgeability under adaptive chosen-message
attack (`sufCmaGame`, `SUFCMA`) and under one-time adaptive chosen-message attack (`sufOneTimeGame`,
`OneTimeSUFCMA`) as in
[Boneh and Shoup, Attack Game 6.1 / Definition 6.2 and Section 7.6][BonehShoup2023],
and ordinary fresh-message existential unforgeability under adaptive chosen-message attack
(`eufCmaGame`, `EUFCMA`) and under one-time adaptive chosen-message attack (`eufOneTimeGame`,
`OneTimeEUFCMA`) against uniform strict oracle-PPT forgers (`IsOraclePPT`). Both adaptive games
share the pair-logging execution core `signingPairOracle` (and `oneTimeSigningPairOracle` in the
one-time setting): `sufCmaGame` records returned
`(msg, tag)` pairs and accepts any valid `msgLen n`-bit forgery pair `(msg, tag)` that was never
returned (`!queriedPairs.contains (msg, tag)`), even on a previously queried message, whereas
`eufCmaGame` rejects any candidate forgery whose message was previously queried
(`!queried.contains msg`). As in the source, tagging queries lie in the message space: at parameter
`n` every tagging oracle answers a query that is not a `msgLen n`-bit word with the empty word,
without tagging or recording it, so such a query does not use up a one-time answer. We also provide
schedule reindexing (`MACScheme.reindex`,
`MACScheme.reindexForger`, `SUFCMA.reindex`, `OneTimeSUFCMA.reindex`, `EUFCMA.reindex`,
`OneTimeEUFCMA.reindex`), which
adapts any `MACScheme` along a strictly monotone polynomial-time parameter schedule `ℓ : ℕ → ℕ` so
that at security parameter `n` it authenticates `M.msgLen (ℓ n)`-bit messages.
We prove the quantitative bounds
$$\Pr[\text{EUF-CMA}] \le \Pr[\text{SUF-CMA}], \qquad
  \Pr[\text{1-EUF-CMA}] \le \Pr[\text{1-SUF-CMA}]$$
(`succProbability_eufCmaGame_le_sufCmaGame`, `succProbability_eufOneTimeGame_le_sufOneTimeGame`)
and the security implications `SUFCMA → EUFCMA`, `SUFCMA → OneTimeSUFCMA`, and
`OneTimeSUFCMA → OneTimeEUFCMA` (`SUFCMA.eufCma`, `SUFCMA.oneTimeSUFCMA`,
`OneTimeSUFCMA.oneTimeEUFCMA`). For randomized `MACScheme.sign` algorithms the two notions differ;
for MACs with a unique valid tag per `(sk, msg)` (`eval_sufCmaGame_eq_eufCmaGame_of_unique_tag`,
`sufCma_iff_eufCma_of_unique_tag`, `eval_sufOneTimeGame_eq_eufOneTimeGame_of_unique_tag`,
`oneTimeSUFCMA_iff_oneTimeEUFCMA_of_unique_tag`), including `prfMAC`, fresh-message and fresh-pair
unforgeability coincide.

We then prove that any uniform `PseudorandomFunction` yields a `SUFCMA`-, `OneTimeSUFCMA`-,
`EUFCMA`-, and `OneTimeEUFCMA`-secure deterministic MAC (`prfMAC`,
`PseudorandomFunction.sufCma_prfMAC`, `PseudorandomFunction.oneTimeSUFCMA_prfMAC`,
`PseudorandomFunction.eufCma_prfMAC`, `PseudorandomFunction.oneTimeEUFCMA_prfMAC`), with the
quantitative security reduction of
[Boneh and Shoup, Section 6.3, Theorem 6.2][BonehShoup2023]:
$$\Pr[\text{Forge}] \le \mathrm{Adv}_{\mathrm{PRF}}(B(\mathcal{A}), n) + 2^{-n}.$$

## Main definitions

* `Cslib.Crypto.encBitsTriple`: three bit words, the input encoding of MAC verification and of
  nonce-based tagging.
* `Cslib.Crypto.MACScheme`: uniform symmetric message authentication code on `msgLen n`-bit
  messages (defaulting to `n`-bit messages).
* `Cslib.Crypto.MACScheme.signingPairOracleOn`: the guarded pair-logging tagging oracle, of which
  the full and one-time pair oracles are instances.
* `Cslib.Crypto.MACScheme.signingPairOracle`, `sufCmaGame`, `SUFCMA`: pair-logging tagging oracle
  and strong (fresh-pair) adaptive SUF-CMA experiment and security predicate
  ([Boneh and Shoup, Attack Game 6.1 / Definition 6.2][BonehShoup2023]).
* `Cslib.Crypto.MACScheme.oneTimeSigningPairOracle`, `sufOneTimeGame`, `OneTimeSUFCMA`: one-time
  pair-logging tagging oracle and strong (fresh-pair) one-time MAC experiment and security predicate
  ([Boneh and Shoup, Section 7.6, printed p. 275][BonehShoup2023]).
* `Cslib.Crypto.MACScheme.signingOracle`, `eufCmaGame`, `EUFCMA`: fresh-message adaptive EUF-CMA
  experiment and security predicate.
* `Cslib.Crypto.MACScheme.oneTimeSigningOracle`, `eufOneTimeGame`, `OneTimeEUFCMA`: one-time
  fresh-message adaptive EUF-CMA experiment and security predicate.
* `Cslib.Crypto.MACScheme.toForgeExperiment`: `PK = Unit` typed forgery-experiment bridge for
  `MACScheme`, reusing `Forger.toTyped`.
* `Cslib.Crypto.MACScheme.reindex`, `Cslib.Crypto.MACScheme.reindexForger`: schedule reindexing of
  a `MACScheme` and its adaptive forger reduction (via `GeneratorReindex.parameter`).
* `Cslib.Crypto.prfMACOver`, `Cslib.Crypto.prfMAC`: canonical deterministic MACs constructed from a
  keyed function family ([Boneh and Shoup, Section 6.3][BonehShoup2023]).
* `Cslib.Crypto.macChannelLogHandlerOn`, `Cslib.Crypto.macChannelSigningOracleOn`: query logging
  and deterministic tagging on several oracle channels with a caller-chosen log entry, shared by
  the single-key MAC reductions and the aggregate-MAC reductions.
* `Cslib.Crypto.macLogHandlerOn`,
  `Cslib.Crypto.macToPrfOnDistinguisher`, `Cslib.Crypto.macToPrfDistinguisher`:
  domain-parameterized and fixed-length query logging and MAC-to-PRF reductions.
* `Cslib.Crypto.NonceMessage`, `Cslib.Crypto.encNonceMessage`,
  `Cslib.Crypto.NonceTaggedMessage`, `Cslib.Crypto.encNonceTaggedMessage`: documented records for
  nonce-bearing messages `(msg, nonce)` and nonce-tagged messages `((msg, nonce), tag)` with their
  `enc_structure` encodings.
* `Cslib.Crypto.NonceMACForger`, `Cslib.Crypto.NonceMACScheme`: uniform nonce-based message
  authentication code (`sign : Key → Msg → Nonce → ProbComp Tag`) and adaptive forger
  ([Boneh and Shoup, Section 7.5, Attack Game 7.4][BonehShoup2023]).
* `Cslib.Crypto.NonceMACScheme.signingPairOracle`, `sufCmaGame`, `eufCmaGame`, `SUFCMA`,
  `EUFCMA`: nonce-respecting adaptive chosen-message security experiments and predicates requiring
  distinct queried nonces (`(tr.map (·.nonce)).Nodup`).

## Main results

* `Cslib.Crypto.MACScheme.isPPTOn_run_signingOracle`, `isPPTOn_sufCmaGame`, `isPPT_sufCmaGame`,
  `isPPTOn_sufOneTimeGame`, `isPPT_sufOneTimeGame`, `isPPTOn_eufCmaGame`, `isPPT_eufCmaGame`: strict
  PPT certificates for the MAC SUF-CMA, one-time SUF-CMA, and EUF-CMA experiments.
* `Cslib.Crypto.MACScheme.eufCmaGame_eq_forgeExperiment`,
  `eufOneTimeGame_eq_forgeExperiment`, `sufCmaGame_eq_forgeExperiment`,
  `sufOneTimeGame_eq_forgeExperiment`: at each security parameter `n`, the four word-level MAC
  games have the exact distributions of `forgeExperiment` with `PK = Unit`.
* `Cslib.Crypto.MACScheme.succProbability_eufCmaGame_le_sufCmaGame`,
  `succProbability_eufOneTimeGame_le_sufOneTimeGame`,
  `SUFCMA.eufCma`, `SUFCMA.oneTimeSUFCMA`, `OneTimeSUFCMA.oneTimeEUFCMA`,
  `SUFCMA.oneTimeEUFCMA`: quantitative and asymptotic implications between strong, ordinary, and
  one-time unforgeability derived via `forgeExperiment`.
* `Cslib.Crypto.MACScheme.eval_sufCmaGame_eq_eufCmaGame_of_unique_tag`,
  `sufCma_iff_eufCma_of_unique_tag`,
  `eval_sufOneTimeGame_eq_eufOneTimeGame_of_unique_tag`,
  `oneTimeSUFCMA_iff_oneTimeEUFCMA_of_unique_tag`: equivalence of strong and fresh-message
  unforgeability (multi-query and one-time) for MACs with a unique valid tag per message.
* `Cslib.Crypto.MACScheme.isPPTOn_eufOneTimeGame`, `isPPT_eufOneTimeGame`: strict PPT certificates
  for the one-time MAC EUF-CMA experiment.
* `Cslib.Crypto.MACScheme.EUFCMA.oneTimeEUFCMA`: full EUF-CMA security implies one-time EUF-CMA
  security.
* `Cslib.Crypto.MACScheme.isOraclePPT_reindexForger`,
  `Cslib.Crypto.MACScheme.sufCmaGame_reindex`,
  `Cslib.Crypto.MACScheme.sufOneTimeGame_reindex`,
  `Cslib.Crypto.MACScheme.eufCmaGame_reindex`,
  `Cslib.Crypto.MACScheme.eufOneTimeGame_reindex`,
  `Cslib.Crypto.MACScheme.SUFCMA.reindex`,
  `Cslib.Crypto.MACScheme.OneTimeSUFCMA.reindex`,
  `Cslib.Crypto.MACScheme.EUFCMA.reindex`,
  `Cslib.Crypto.MACScheme.OneTimeEUFCMA.reindex`: schedule reindexing preserves `SUFCMA`,
  `OneTimeSUFCMA`, `EUFCMA`, and `OneTimeEUFCMA` along any strictly monotone polynomial-time
  schedule.
* `Cslib.Crypto.isQueryBounded_macChannelLogHandlerOn`,
  `Cslib.Crypto.isOraclePPTOn_run_macChannelLogHandlerOn`,
  `Cslib.Crypto.eval_run_macChannelLogHandlerOn`: query-bound, strict oracle-PPT, and
  deterministic-oracle joint-law certificates for the shared channel-aware MAC log handler.
* `Cslib.Crypto.eval_sufCmaGame_prfMAC`, `Cslib.Crypto.sufCma_prfMAC_iff_eufCma`,
  `Cslib.Crypto.eval_sufOneTimeGame_prfMAC`,
  `Cslib.Crypto.oneTimeSUFCMA_prfMAC_iff_oneTimeEUFCMA`,
  `Cslib.Crypto.isOraclePPTOn_run_macLogHandlerOn`,
  `Cslib.Crypto.isOraclePPT_macToPrfOnDistinguisher`,
  `Cslib.Crypto.isOraclePPT_macToPrfDistinguisher`,
  `Cslib.Crypto.isQueryBounded_macToPrfOnDistinguisher`,
  `Cslib.Crypto.isQueryBounded_macToPrfDistinguisher`,
  `Cslib.Crypto.queriesSatisfy_macToPrfOnDistinguisher`,
  `Cslib.Crypto.eval_prfRealGameOn_macToPrfOnDistinguisher`,
  `Cslib.Crypto.eval_prfRealGame_macToPrfOnDistinguisher_over`,
  `Cslib.Crypto.eval_prfRealGame_macToPrfDistinguisher`,
  `Cslib.Crypto.eval_prfRealGame_macToPrfDistinguisher_eq_sufCmaGame`,
  `Cslib.Crypto.succProbability_prfIdealGameOn_macToPrfOnDistinguisher_le`,
  `Cslib.Crypto.succProbability_prfIdealGame_macToPrfDistinguisher_le`,
  `Cslib.Crypto.succProbability_macEufCmaGameOn_le`,
  `Cslib.Crypto.succProbability_sufCmaGame_prfMACOver_le`,
  `Cslib.Crypto.succProbability_eufCmaGame_prfMAC_le`,
  `Cslib.Crypto.succProbability_sufCmaGame_prfMAC_le`: quantitative PRF-to-MAC forgery reduction
  ([Boneh and Shoup, Theorem 6.2][BonehShoup2023]).
* `Cslib.Crypto.PseudorandomFunctionOver.sufCma_prfMACOver`: security for scheduled message and
  tag widths when the reciprocal tag-space size is negligible.
* `Cslib.Crypto.PseudorandomFunction.sufCma_prfMAC`,
  `Cslib.Crypto.PseudorandomFunction.oneTimeSUFCMA_prfMAC`,
  `Cslib.Crypto.PseudorandomFunction.eufCma_prfMAC`,
  `Cslib.Crypto.PseudorandomFunction.oneTimeEUFCMA_prfMAC`: any secure uniform
  `PseudorandomFunction` yields a `SUFCMA`-, `OneTimeSUFCMA`-, `EUFCMA`-, and
  `OneTimeEUFCMA`-secure `MACScheme`.
* `Cslib.Crypto.NonceMACScheme.exists_sign_length_bound`,
  `Cslib.Crypto.NonceMACScheme.isPPTOn_run_signingPairOracle`,
  `Cslib.Crypto.NonceMACScheme.isPPTOn_sufCmaGame`, `isPPT_sufCmaGame`, `isPPTOn_eufCmaGame`,
  `isPPT_eufCmaGame`, `succProbability_eufCmaGame_le_sufCmaGame`, `SUFCMA.eufCma`,
  `eval_sufCmaGame_eq_freshPair_of_unique_tag`: polynomial tag-length bound, strict PPT
  certificates, quantitative / asymptotic implication from `SUFCMA` to `EUFCMA`, and unique-tag
  pair-freshness characterization for nonce-based MACs.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Chapter 6,
  Sections 6.1–6.3 (Definitions 6.1–6.2 and Theorem 6.2) and Chapter 7, Section 7.5 (Attack Game
  7.4).
* [O. Goldreich, S. Goldwasser, S. Micali, *How to Construct Random Functions*][GGM1986].
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open SignatureScheme (isPPTOn_run_signingOracleOn isPPTOn_run_oneTimeSigningOracleOn)
open scoped NNReal ENNReal

/-- Three bit words `(x, y, z)`; `x` and `y` are framed, `z` is not. It encodes the verification
input `(sk, msg, tag)` of a `MACScheme`, the tagging input `(sk, msg, nonce)` of a
`NonceMACScheme`, and the part `(msg, nonce, tag)` of its verification input after the key. -/
abbrev encBitsTriple : List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-- A uniform symmetric message authentication code (MAC) on `msgLen n`-bit messages at security
parameter `n` (defaulting to `msgLen = id`, i.e., `n`-bit messages), with plain polynomial-time
message-length schedule, strict polynomial-time key generation and tag generation, deterministic
polynomial-time verification, and perfect completeness on supported keys, `msgLen n`-bit messages,
and tags [Boneh and Shoup, Definition 6.1][BonehShoup2023]. -/
structure MACScheme where
  /-- Message length authenticated at unary security parameter `n` (defaults to `n`). -/
  msgLen : ℕ → ℕ := fun n => n
  /-- The message-length schedule is computable in plain polynomial time in unary. -/
  msgLen_polyTime : ComputableInPolyTime msgLen encUnary encUnary := by
    exact ComputableInPolyTime.id'
  /-- Sample a secret MAC key `sk` at unary security parameter `n`. -/
  keyGen : ℕ → ProbComp (List Bool)
  /-- Compute a MAC tag on message `msg` using the secret key `sk`. -/
  sign : List Bool → List Bool → ProbComp (List Bool)
  /-- Deterministically verify a candidate `tag` on `msg` under secret key `sk`. -/
  verify : List Bool → List Bool → List Bool → Bool
  /-- Key generation is uniformly strict PPT in the unary security parameter. -/
  keyGen_ppt : IsPPTOn encUnary encBits keyGen
  /-- Tag generation is uniformly strict PPT in the encoded secret key and message. -/
  sign_ppt : IsPPTOn (encProd encBits encBits) encBits (fun p => sign p.1 p.2)
  /-- Verification is computable in plain polynomial time on `(sk, msg, tag)`. -/
  verify_polyTime : ComputableInPolyTime
    (fun p : List Bool × List Bool × List Bool => verify p.1 p.2.1 p.2.2)
    encBitsTriple encBool
  /-- Every tag produced by `sign` on a `msgLen n`-bit message under a supported secret key at
  security parameter `n` is accepted by `verify`. -/
  verify_sign : ∀ n sk, sk ∈ (ProbComp.eval (keyGen n)).support →
    ∀ msg, msg.length = msgLen n →
    ∀ tag, tag ∈ (ProbComp.eval (sign sk msg)).support →
    verify sk msg tag = true

namespace MACScheme

attribute [program_certificate] msgLen_polyTime keyGen_ppt sign_ppt verify_polyTime

/-- Composing `M.msgLen` with a plain polynomial-time unary parameter function is plain
polynomial-time. -/
@[program_certificate]
theorem computableInPolyTime_msgLen_comp (M : MACScheme) {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun a => M.msgLen (n a)) encIn encUnary :=
  M.msgLen_polyTime.comp hn

/-- Composing `M.keyGen` with a plain polynomial-time unary parameter function is strict PPT. -/
@[program_certificate]
theorem isPPTOn_keyGen_comp (M : MACScheme) {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary) :
    IsPPTOn encIn encBits (fun a => M.keyGen (n a)) :=
  M.keyGen_ppt.preprocess hn

/-- Composing `M.sign` with plain polynomial-time key and message selectors is strict PPT. -/
@[program_certificate]
theorem isPPTOn_sign_comp (M : MACScheme) {γ : Type} {encIn : γ ↪ List Bool}
    {sk msg : γ → List Bool}
    (hsk : ComputableInPolyTime sk encIn encBits)
    (hmsg : ComputableInPolyTime msg encIn encBits) :
    IsPPTOn encIn encBits (fun a => M.sign (sk a) (msg a)) :=
  M.sign_ppt.preprocess (hsk.prod hmsg)

/-- Composing `M.verify` with plain polynomial-time key, message, and tag selectors is plain
polynomial-time. -/
@[program_certificate]
theorem computableInPolyTime_verify_comp (M : MACScheme)
    {γ : Type} {encIn : γ ↪ List Bool} {sk msg tag : γ → List Bool}
    (hsk : ComputableInPolyTime sk encIn encBits)
    (hmsg : ComputableInPolyTime msg encIn encBits)
    (htag : ComputableInPolyTime tag encIn encBits) :
    ComputableInPolyTime (fun a => M.verify (sk a) (msg a) (tag a)) encIn encBool :=
  M.verify_polyTime.comp (hsk.prod (hmsg.prod htag))

/-! ### Guarded pair-logging oracle -/

/-- Guarded pair-logging MAC tagging oracle: answers `request` with `M.sign sk` and prepends
`(request.2, tag)` when `admit request.2 queriedPairs = true`, and answers `[]` without updating
`queriedPairs` otherwise. The full and one-time pair oracles are its instances
(`signingPairOracle`, `oneTimeSigningPairOracle`). -/
noncomputable def signingPairOracleOn (M : MACScheme)
    (admit : List Bool → List (List Bool × List Bool) → Bool) (sk : List Bool)
    (request : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  fun queriedPairs =>
    if admit request.2 queriedPairs then do
      let tag ← M.sign sk request.2
      return (tag, (request.2, tag) :: queriedPairs)
    else
      return ([], queriedPairs)

private theorem isPPTOn_run_signingPairOracleOn (M : MACScheme)
    {admit : ℕ → List Bool → List (List Bool × List Bool) → Bool}
    (hadmit : ComputableInPolyTime
      (fun p : ℕ × List Bool × List (List Bool × List Bool) => admit p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits (encList (encProd encBits encBits)))) encBool)
    {adversary : Forger} (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPTOn (encProd encUnary encBits)
      (encProd (encProd encBits encBits) (encList (encProd encBits encBits)))
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (M.signingPairOracleOn (admit caller.1) caller.2))
          (adversary caller.1 [])).run []) := by
  obtain ⟨c, d, hlen⟩ := M.sign_ppt.length_le
  apply hadversary.on.run_interpret_preprocess_of_cons_le (operationEncoding := encFinEnum Unit)
    (prepare := fun caller : ℕ × List Bool => (caller.1, ([] : List Bool)))
    (initial := fun _ => ([] : List (List Bool × List Bool)))
    (entryBound := fun caller query =>
      2 * query.length + c * (2 * caller.2.length + 1 + query.length + 1) ^ d + 1)
    (by realize_ppt) (by realize_ppt [signingPairOracleOn]) (by realize_ppt) (by growth_poly)
  intro caller request queriedPairs result hresult
  unfold signingPairOracleOn at hresult
  split_ifs at hresult with hpol
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hresult
    obtain ⟨tag, htag, rfl⟩ := hresult
    have htagLen := hlen (caller.2, request.2) tag htag
    simp only [encBits_apply, length_encProd] at htagLen
    exact Or.inr ⟨(request.2, tag), rfl, by enc_len⟩
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hresult
    exact Or.inl (congrArg Prod.snd hresult)

/-! ### Full adaptive chosen-message security (`EUFCMA`) -/

/-- Stateful MAC tagging oracle at parameter `n`: it tags a `M.msgLen n`-bit requested message
under `sk` and prepends the message to the list of queried messages, and it answers a request of any
other length with the empty word, without tagging or recording it
(`SignatureScheme.signingOracleOn` on the `M.msgLen n`-bit words). -/
noncomputable def signingOracle (M : MACScheme) (n : ℕ) (sk : List Bool)
    (request : Unit × List Bool) : StateT (List (List Bool)) ProbComp (List Bool) :=
  SignatureScheme.signingOracleOn (·.length == M.msgLen n) M.sign sk request

/-- The fresh-message MAC EUF-CMA experiment: sample `sk ← M.keyGen n`, run the adaptive forger on
`(n, [])` with oracle access to `M.signingOracle n sk`, which tags `M.msgLen n`-bit messages only,
and accept when the forger outputs a valid `(msg, tag)` pair on a `M.msgLen n`-bit message `msg`
that was never queried to the tagging oracle.

Unlike [Boneh and Shoup, Attack Game 6.1 / Definition 6.2][BonehShoup2023], which logs `(msg, tag)`
pairs and rejects only previously returned pairs, this experiment logs queried messages and rejects
any previously queried message (`!out.2.contains msg`). The two notions differ for randomized
`sign` algorithms, and coincide for deterministic canonical MACs such as `prfMAC`. -/
noncomputable def eufCmaGame (M : MACScheme) (adversary : Forger) (n : ℕ) :
    ProbComp Bool := do
  let sk ← M.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (M.signingOracle n sk)) (adversary n [])).run []
  let (msg, tag) := out.1
  return (msg.length == M.msgLen n) && !out.2.contains msg &&
    M.verify sk msg tag

/-- Running an oracle-PPT forger against `signingOracle` is uniformly strict PPT in the unary
security parameter and secret key. -/
@[program_certificate]
theorem isPPTOn_run_signingOracle (M : MACScheme) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPTOn (encProd encUnary encBits)
      (encProd (encProd encBits encBits) (encList encBits))
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (M.signingOracle caller.1 caller.2)) (adversary caller.1 [])).run []) :=
  (isPPTOn_run_signingOracleOn (adm := fun n m => m.length == M.msgLen n) (by realize_ppt)
    M.sign_ppt hadversary).preprocess (prepare := fun p : ℕ × _ => (p.1, [], p.2)) (by realize_ppt)

/-- Run the complete MAC EUF-CMA experiment on its unary security parameter for any oracle-PPT
forger. -/
@[program_certificate]
theorem isPPTOn_eufCmaGame (M : MACScheme) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPTOn encUnary encBool (M.eufCmaGame adversary) := by
  have _ := M.isPPTOn_run_signingOracle hadversary
  realize_ppt [eufCmaGame]

/-- The MAC EUF-CMA experiment is uniformly strict PPT, independently of unused auxiliary input. -/
@[program_certificate]
theorem isPPT_eufCmaGame (M : MACScheme) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPT encBool (fun n _ => M.eufCmaGame adversary n) :=
  ((M.isPPTOn_eufCmaGame hadversary).preprocess (by realize_ppt)).isPPT

/-- Fresh-message existential unforgeability under adaptive chosen-message attack (`EUFCMA`) for a
symmetric MAC against uniform strict oracle-PPT adversaries.

Note that `eufCmaGame` enforces fresh-message unforgeability (`msg ∉ queried`), whereas
[Boneh and Shoup, Attack Game 6.1 / Definition 6.2][BonehShoup2023] defines the stronger fresh-pair
variant (`(msg, tag) ∉ queriedPairs`) for general (possibly randomized) signing algorithms. As in
the source, tagging queries and the forgery lie in the message space of `msgLen n`-bit words: the
tagging oracle answers a query of any other length with the empty word, without tagging or
recording it. The notion is therefore weaker than the source's, which implies it
(`SUFCMA.eufCma`). -/
def EUFCMA (M : MACScheme) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (M.eufCmaGame adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encProd encBits encBits))

/-- Full EUF-CMA security gives negligible forgery probability for every oracle-PPT forger. -/
theorem EUFCMA.negligible {M : MACScheme} (h : M.EUFCMA)
    (adversary : Forger) (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    Negligible (fun n => Game.succProbability (ProbComp.eval (M.eufCmaGame adversary n))) :=
  Game.Indistinguishable.negligible_succProbability h adversary hadversary

/-- Establish EUF-CMA security by bounding every oracle-PPT forger's success probability. -/
theorem EUFCMA.of_negligible {M : MACScheme}
    (h : ∀ adversary, IsOraclePPT (encProd encBits encBits) adversary →
      Negligible (fun n => Game.succProbability (ProbComp.eval (M.eufCmaGame adversary n)))) :
    M.EUFCMA :=
  Game.Indistinguishable.of_negligible_succProbability h

/-! ### One-time adaptive chosen-message security (`OneTimeEUFCMA`) -/

/-- One-time MAC oracle at parameter `n` that answers at most the first `M.msgLen n`-bit tagging
query using `M.sign sk` and returns the empty word without tagging or recording on any other query
(`SignatureScheme.oneTimeSigningOracleOn` on the `M.msgLen n`-bit words). A query of another length
does not use up the one answer. -/
noncomputable def oneTimeSigningOracle (M : MACScheme) (n : ℕ) (sk : List Bool)
    (request : Unit × List Bool) : StateT (List (List Bool)) ProbComp (List Bool) :=
  SignatureScheme.oneTimeSigningOracleOn (·.length == M.msgLen n) M.sign sk request

/-- The one-time MAC EUF-CMA experiment: sample `sk ← M.keyGen n`, run the adaptive forger on
`(n, [])` with oracle access to `M.oneTimeSigningOracle n sk`, which answers at most one tagging
query, on a `M.msgLen n`-bit message, and accept when the forger outputs a valid tag on a
`M.msgLen n`-bit message distinct from the queried message (if any). -/
noncomputable def eufOneTimeGame (M : MACScheme) (adversary : Forger) (n : ℕ) :
    ProbComp Bool := do
  let sk ← M.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (M.oneTimeSigningOracle n sk)) (adversary n [])).run []
  let (msg, tag) := out.1
  return (msg.length == M.msgLen n) && !out.2.contains msg &&
    M.verify sk msg tag

/-- Running an oracle-PPT forger against `oneTimeSigningOracle` is uniformly strict PPT in the
unary security parameter and secret key. -/
@[program_certificate]
theorem isPPTOn_run_oneTimeSigningOracle (M : MACScheme) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPTOn (encProd encUnary encBits)
      (encProd (encProd encBits encBits) (encList encBits))
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (M.oneTimeSigningOracle caller.1 caller.2)) (adversary caller.1 [])).run []) :=
  (isPPTOn_run_oneTimeSigningOracleOn (adm := fun n m => m.length == M.msgLen n) (by realize_ppt)
    M.sign_ppt hadversary).preprocess (prepare := fun p : ℕ × _ => (p.1, [], p.2)) (by realize_ppt)

/-- Run the complete one-time MAC EUF-CMA experiment on its unary security parameter for any
oracle-PPT forger. -/
@[program_certificate]
theorem isPPTOn_eufOneTimeGame (M : MACScheme) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPTOn encUnary encBool (M.eufOneTimeGame adversary) := by
  have _ := M.isPPTOn_run_oneTimeSigningOracle hadversary
  realize_ppt [eufOneTimeGame]

/-- The one-time MAC EUF-CMA experiment is uniformly strict PPT, independently of unused auxiliary
input. -/
@[program_certificate]
theorem isPPT_eufOneTimeGame (M : MACScheme) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPT encBool (fun n _ => M.eufOneTimeGame adversary n) :=
  ((M.isPPTOn_eufOneTimeGame hadversary).preprocess (by realize_ppt)).isPPT

/-- Fresh-message existential unforgeability of a symmetric MAC under a one-time adaptive
chosen-message attack, against uniform strict oracle-PPT forgers. It is the one-time game of
[BonehShoup2023], Section 7.6 (p. 275), Attack Game 6.1 (pp. 218–219) with a single signing query,
with two differences. Section 7.6 defines unconditional security, negligible advantage for all
adversaries, even computationally unbounded ones; here the forgers are efficient, as for the
one-time secure MAC of Theorem 9.2 (p. 367). A forgery counts only on a message that was not
queried, where the source accepts any new message–tag pair (`OneTimeSUFCMA`). As in the source, the
tagging query and the forgery lie in the message space of `msgLen n`-bit words: the oracle answers
only the first `msgLen n`-bit query, and it answers a query of any other length with the empty word,
without tagging or recording it, so such a query does not use up the one answer. The notion is
therefore weaker than the source's, which implies it (`OneTimeSUFCMA.oneTimeEUFCMA`). -/
def OneTimeEUFCMA (M : MACScheme) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (M.eufOneTimeGame adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encProd encBits encBits))

/-- One-time EUF-CMA security gives negligible forgery probability for every oracle-PPT forger. -/
theorem OneTimeEUFCMA.negligible {M : MACScheme} (h : M.OneTimeEUFCMA)
    (adversary : Forger) (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    Negligible (fun n => Game.succProbability (ProbComp.eval (M.eufOneTimeGame adversary n))) :=
  Game.Indistinguishable.negligible_succProbability h adversary hadversary

/-- Establish one-time EUF-CMA security by bounding every oracle-PPT forger's success
probability. -/
theorem OneTimeEUFCMA.of_negligible {M : MACScheme}
    (h : ∀ adversary, IsOraclePPT (encProd encBits encBits) adversary →
      Negligible (fun n => Game.succProbability (ProbComp.eval (M.eufOneTimeGame adversary n)))) :
    M.OneTimeEUFCMA :=
  Game.Indistinguishable.of_negligible_succProbability h

private theorem exists_oneTimeTagBound (M : MACScheme) :
    ∃ bound : ℕ → ℕ → ℕ,
      ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2) (encProd encUnary encUnary) encUnary ∧
      ∀ n, ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support, ∀ msg tag,
        tag ∈ (ProbComp.eval (M.sign sk msg)).support → tag.length ≤ bound n msg.length := by
  obtain ⟨ck, dk, hlenk⟩ := M.keyGen_ppt.length_le
  obtain ⟨cs, ds, hlens⟩ := M.sign_ppt.length_le
  refine ⟨fun n L => cs * (2 * (ck * (n + 1) ^ dk) + L + 2) ^ ds, by fun_prop,
    fun n sk hsk msg tag htag => ?_⟩
  have hskLen : sk.length ≤ ck * (n + 1) ^ dk := by
    simpa only [encUnary_apply, List.length_replicate, encBits_apply] using hlenk n sk hsk
  exact le_trans (by simpa only [length_encProd, encBits_apply] using hlens (sk, msg) tag htag)
    (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by lia) ds))

/-- Every `MACScheme` admits a plain polynomial-time bound `tagBound : ℕ → ℕ` on the length of tags
produced on `M.msgLen n`-bit messages under keys sampled from `M.keyGen n`. -/
theorem exists_tag_length_bound_of_length_eq (M : MACScheme) :
    ∃ tagBound : ℕ → ℕ,
      ComputableInPolyTime tagBound encUnary encUnary ∧
      ∀ n, ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support,
        ∀ msg, msg.length = M.msgLen n →
        ∀ tag ∈ (ProbComp.eval (M.sign sk msg)).support, tag.length ≤ tagBound n := by
  obtain ⟨bound, hpoly, hb⟩ := M.exists_oneTimeTagBound
  have hlen := M.msgLen_polyTime
  refine ⟨fun n => bound n (M.msgLen n), by fun_prop,
    fun n sk hsk msg hmsg tag htag => by simpa only [hmsg] using hb n sk hsk msg tag htag⟩

/-! ### Strong adaptive chosen-message security (`SUFCMA`, Boneh–Shoup Attack Game 6.1) -/

/-- Stateful MAC tagging oracle at parameter `n` that tags a `M.msgLen n`-bit requested message
under `sk` and prepends the returned `(msg, tag)` pair to the transcript of queried message/tag
pairs ([Boneh and Shoup, Attack Game 6.1][BonehShoup2023]). It answers a request of any other
length with the empty word, without tagging or recording it, so tagging queries lie in the message
space. -/
noncomputable def signingPairOracle (M : MACScheme) (n : ℕ) (sk : List Bool)
    (request : Unit × List Bool) : StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  M.signingPairOracleOn (fun msg _ => msg.length == M.msgLen n) sk request

/-- The strong (fresh-pair) MAC SUF-CMA experiment
([Boneh and Shoup, Attack Game 6.1 / Definition 6.2][BonehShoup2023]): sample `sk ← M.keyGen n`,
run the adaptive forger on `(n, [])` with oracle access to `M.signingPairOracle n sk`, and accept
when the forger outputs a valid `(msg, tag)` pair on a `M.msgLen n`-bit message `msg` such that
`(msg, tag)` was never returned by the tagging oracle (`!out.2.contains out.1`). -/
noncomputable def sufCmaGame (M : MACScheme) (adversary : Forger) (n : ℕ) :
    ProbComp Bool := do
  let sk ← M.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (M.signingPairOracle n sk)) (adversary n [])).run []
  let (msg, tag) := out.1
  return (msg.length == M.msgLen n) && !out.2.contains out.1 &&
    M.verify sk msg tag

/-- Running an oracle-PPT forger against `signingPairOracle` is uniformly strict PPT in the unary
security parameter and secret key. -/
@[program_certificate]
theorem isPPTOn_run_signingPairOracle (M : MACScheme) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPTOn (encProd encUnary encBits)
      (encProd (encProd encBits encBits) (encList (encProd encBits encBits)))
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (M.signingPairOracle caller.1 caller.2)) (adversary caller.1 [])).run []) :=
  M.isPPTOn_run_signingPairOracleOn (admit := fun n msg _ => msg.length == M.msgLen n)
    (by realize_ppt) hadversary

/-- Run the complete MAC SUF-CMA experiment on its unary security parameter for any oracle-PPT
forger. -/
@[program_certificate]
theorem isPPTOn_sufCmaGame (M : MACScheme) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPTOn encUnary encBool (M.sufCmaGame adversary) := by
  have _ := M.isPPTOn_run_signingPairOracle hadversary
  realize_ppt [sufCmaGame]

/-- The MAC SUF-CMA experiment is uniformly strict PPT, independently of unused auxiliary input. -/
@[program_certificate]
theorem isPPT_sufCmaGame (M : MACScheme) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPT encBool (fun n _ => M.sufCmaGame adversary n) :=
  ((M.isPPTOn_sufCmaGame hadversary).preprocess (by realize_ppt)).isPPT

/-- Strong (fresh-pair) existential unforgeability under adaptive chosen-message attack (`SUFCMA`)
for a symmetric MAC against uniform strict oracle-PPT adversaries
([Boneh and Shoup, Attack Game 6.1 / Definition 6.2][BonehShoup2023]), on the message space of
`msgLen n`-bit words. Tagging queries and the forgery both lie in that space: the tagging oracle
answers a query of any other length with the empty word, without tagging or recording it. -/
def SUFCMA (M : MACScheme) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (M.sufCmaGame adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encProd encBits encBits))

/-- Strong unforgeability gives negligible SUF-CMA forgery probability for every oracle-PPT
forger. -/
theorem SUFCMA.negligible {M : MACScheme} (h : M.SUFCMA)
    (adversary : Forger) (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    Negligible (fun n => Game.succProbability (ProbComp.eval (M.sufCmaGame adversary n))) :=
  Game.Indistinguishable.negligible_succProbability h adversary hadversary

/-- Establish SUF-CMA security by bounding every oracle-PPT forger's success probability. -/
theorem SUFCMA.of_negligible {M : MACScheme}
    (h : ∀ adversary, IsOraclePPT (encProd encBits encBits) adversary →
      Negligible (fun n => Game.succProbability (ProbComp.eval (M.sufCmaGame adversary n)))) :
    M.SUFCMA :=
  Game.Indistinguishable.of_negligible_succProbability h

/-! ### Strong one-time adaptive chosen-message security (`OneTimeSUFCMA`, Boneh–Shoup Section 7.6)
-/

/-- One-time pair-logging MAC tagging oracle at parameter `n` ([Boneh and Shoup, Section 7.6,
printed p. 275][BonehShoup2023]): answers at most the first `M.msgLen n`-bit tagging query using
`M.sign sk`, recording the returned `(msg, tag)` pair, and returns `[]` without tagging or recording
on any other query. A query of another length does not use up the one answer. -/
noncomputable def oneTimeSigningPairOracle (M : MACScheme) (n : ℕ) (sk : List Bool)
    (request : Unit × List Bool) : StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  M.signingPairOracleOn
    (fun msg queriedPairs => msg.length == M.msgLen n && queriedPairs.isEmpty) sk request

/-- The strong (fresh-pair) one-time MAC experiment
([Boneh and Shoup, Attack Game 6.1 and Section 7.6, printed p. 275][BonehShoup2023]): sample
`sk ← M.keyGen n`, run the adaptive forger on `(n, [])` with oracle access to
`M.oneTimeSigningPairOracle n sk` (which answers at most one signing query, on a `M.msgLen n`-bit
message), and accept when the forger outputs a valid `(msg, tag)` pair on a `M.msgLen n`-bit message
`msg` distinct from the queried `(msg, tag)` pair (if any). -/
noncomputable def sufOneTimeGame (M : MACScheme) (adversary : Forger) (n : ℕ) :
    ProbComp Bool := do
  let sk ← M.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (M.oneTimeSigningPairOracle n sk)) (adversary n [])).run []
  let (msg, tag) := out.1
  return (msg.length == M.msgLen n) && !out.2.contains out.1 &&
    M.verify sk msg tag

/-- Running an oracle-PPT forger against `oneTimeSigningPairOracle` is uniformly strict PPT in the
unary security parameter and secret key. -/
@[program_certificate]
theorem isPPTOn_run_oneTimeSigningPairOracle (M : MACScheme) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPTOn (encProd encUnary encBits)
      (encProd (encProd encBits encBits) (encList (encProd encBits encBits)))
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (M.oneTimeSigningPairOracle caller.1 caller.2)) (adversary caller.1 [])).run []) :=
  M.isPPTOn_run_signingPairOracleOn
    (admit := fun n msg queriedPairs => msg.length == M.msgLen n && queriedPairs.isEmpty)
    (by realize_ppt) hadversary

/-- Run the complete strong one-time MAC experiment on its unary security parameter for any
oracle-PPT forger. -/
@[program_certificate]
theorem isPPTOn_sufOneTimeGame (M : MACScheme) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPTOn encUnary encBool (M.sufOneTimeGame adversary) := by
  have _ := M.isPPTOn_run_oneTimeSigningPairOracle hadversary
  realize_ppt [sufOneTimeGame]

/-- The strong one-time MAC experiment is uniformly strict PPT, independently of unused auxiliary
input. -/
@[program_certificate]
theorem isPPT_sufOneTimeGame (M : MACScheme) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPT encBool (fun n _ => M.sufOneTimeGame adversary n) :=
  ((M.isPPTOn_sufOneTimeGame hadversary).preprocess (by realize_ppt)).isPPT

/-- Strong (fresh-pair) existential unforgeability under one-time adaptive chosen-message attack
(`OneTimeSUFCMA`) for a symmetric MAC against uniform strict oracle-PPT adversaries: the
advantage `MAC1adv` of [BonehShoup2023], Section 7.6 (p. 275), in Attack Game 6.1 (pp. 218–219)
with a single signing query, is negligible, as for the one-time secure MAC of Theorem 9.2
(p. 367), on the message space of `msgLen n`-bit words. The tagging query and the forgery both lie
in that space: the oracle answers only the first `msgLen n`-bit query, and it answers a query of any
other length with the empty word, without tagging or recording it, so such a query does not use up
the one answer. -/
def OneTimeSUFCMA (M : MACScheme) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (M.sufOneTimeGame adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encProd encBits encBits))

/-- Strong one-time unforgeability gives negligible `sufOneTimeGame` forgery probability for every
oracle-PPT forger. -/
theorem OneTimeSUFCMA.negligible {M : MACScheme} (h : M.OneTimeSUFCMA)
    (adversary : Forger) (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    Negligible (fun n => Game.succProbability (ProbComp.eval (M.sufOneTimeGame adversary n))) :=
  Game.Indistinguishable.negligible_succProbability h adversary hadversary

/-- Establish `OneTimeSUFCMA` security by bounding every oracle-PPT forger's success probability. -/
theorem OneTimeSUFCMA.of_negligible {M : MACScheme}
    (h : ∀ adversary, IsOraclePPT (encProd encBits encBits) adversary →
      Negligible (fun n => Game.succProbability (ProbComp.eval (M.sufOneTimeGame adversary n)))) :
    M.OneTimeSUFCMA :=
  Game.Indistinguishable.of_negligible_succProbability h

/-! ### Bridge to `forgeExperiment` (`PK = Unit`) and SUF/EUF/one-time consequences -/

/-- The typed `PK = Unit` forgery experiment of `M` at security parameter `n` under signing policy
`signer` and freshness test `fresh`: sample `sk ← M.keyGen n` (with public key `()`), run
`adversary.toTyped n []` against `signer sk`, and accept when the candidate `(msg, tag)` has
`msg.length = M.msgLen n`, verifies under `sk`, and satisfies `fresh`. -/
noncomputable abbrev toForgeExperiment (M : MACScheme)
    (signer : Signer (List Bool) (List Bool) (List Bool))
    (fresh : List Bool → List Bool → List (List Bool × List Bool) → Bool)
    (adversary : Forger) (n : ℕ) : Experiment :=
  forgeExperiment (((), ·) <$> M.keyGen n) signer
    (fun () sk msg tag => (msg.length == M.msgLen n) && M.verify sk msg tag)
    fresh (fun () => adversary.toTyped n [])

private theorem eval_toForgeExperiment_eq_map (M : MACScheme) {σ : Type}
    (signer : Signer (List Bool) (List Bool) (List Bool))
    (oracle : List Bool → Unit × List Bool → StateT σ ProbComp (List Bool))
    (represent : List (List Bool × List Bool) → σ)
    (step : ∀ sk (request : Unit × List Bool) (log : List (List Bool × List Bool)),
      (ProbComp.eval (ProbOracleComp.logOracle (signer sk) request.2 log)).map
          (fun (a, log') => (a, represent log')) =
        ProbComp.eval (oracle sk request (represent log)))
    (fresh : List Bool → List Bool → List (List Bool × List Bool) → Bool)
    (check : List Bool → List Bool → σ → Bool)
    (hfresh : ∀ msg tag log, fresh msg tag log = check msg tag (represent log))
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval (M.toForgeExperiment signer fresh adversary n) =
      ProbComp.eval (do
        let sk ← M.keyGen n
        let out ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (oracle sk)) (adversary n [])).run (represent [])
        let (msg, tag) := out.1
        return (msg.length == M.msgLen n) && check msg tag out.2 &&
          M.verify sk msg tag) := by
  simp only [toForgeExperiment, forgeExperiment, Forger.toTyped, pmf_norm]
  refine congrArg _ (funext fun sk => ?_)
  rw [← Forger.eval_runLogWith_rename_state (adversary n []) (fun w => w) (signer sk) (oracle sk)
    represent (step sk), PMF.bind_map]
  refine congrArg _ (funext fun ⟨⟨msg, tag⟩, log⟩ => ?_)
  simp [Function.comp_apply, hfresh msg tag log, Bool.and_right_comm]

/-- One call of the logging run of the signer that tags `M.msgLen n`-bit messages only is one call
of `signingPairOracle n`, with the log kept newest first. -/
private theorem logOracle_restrict_eq_signingPairOracle (M : MACScheme) (n : ℕ) (sk : List Bool)
    (request : Unit × List Bool) (log : List (List Bool × List Bool)) :
    (ProbComp.eval (ProbOracleComp.logOracle
        ((Signer.ofSign M.sign).restrict (·.length == M.msgLen n) sk) request.2 log)).map
        (fun (a, log') => (a, List.reverse log')) =
      ProbComp.eval (M.signingPairOracle n sk request (List.reverse log)) := by
  cases hadm : request.2.length == M.msgLen n <;>
    simp [ProbOracleComp.logOracle, signingPairOracle, signingPairOracleOn, hadm, ProbComp.eval_map,
      PMF.map_comp,
      Function.comp_def, show (default : List Bool) = [] from rfl]

/-- One call of the logging run of the one-time signer on `M.msgLen n`-bit messages is one call of
`oneTimeSigningPairOracle n`, with the log kept newest first. -/
private theorem logOracle_restrict_oneTime_eq_oneTimeSigningPairOracle (M : MACScheme) (n : ℕ)
    (sk : List Bool) (request : Unit × List Bool) (log : List (List Bool × List Bool)) :
    (ProbComp.eval (ProbOracleComp.logOracle
        (((Signer.ofSign M.sign).restrict (·.length == M.msgLen n)).oneTime sk) request.2 log)).map
        (fun (a, log') => (a, List.reverse log')) =
      ProbComp.eval (M.oneTimeSigningPairOracle n sk request (List.reverse log)) := by
  cases hadm : request.2.length == M.msgLen n <;> cases log <;>
    simp [ProbOracleComp.logOracle, oneTimeSigningPairOracle, signingPairOracleOn, hadm,
      show (default : List Bool) = [] from rfl, ProbComp.eval_map, PMF.map_comp, Function.comp_def]

/-- At each parameter `n`, `M.sufCmaGame adversary n` has the distribution of `forgeExperiment`
with `PK = Unit`, the policy `(Signer.ofSign M.sign).restrict (·.length == M.msgLen n)`, which tags
`M.msgLen n`-bit messages only, and freshness `freshPair`. -/
theorem sufCmaGame_eq_forgeExperiment (M : MACScheme) (adversary : Forger) (n : ℕ) :
    ProbComp.eval (M.sufCmaGame adversary n) =
      ProbComp.eval (M.toForgeExperiment
        ((Signer.ofSign M.sign).restrict (·.length == M.msgLen n)) freshPair adversary n) :=
  (M.eval_toForgeExperiment_eq_map _ (M.signingPairOracle n) List.reverse
    (M.logOracle_restrict_eq_signingPairOracle n) freshPair
    (fun msg tag pairs => !pairs.contains (msg, tag))
    (fun _ _ _ => by simp [freshPair]) adversary n).symm

/-- At each parameter `n`, `M.sufOneTimeGame adversary n` has the distribution of `forgeExperiment`
with `PK = Unit`, the policy `((Signer.ofSign M.sign).restrict (·.length == M.msgLen n)).oneTime`,
which answers the first `M.msgLen n`-bit query and refuses every other query, and freshness
`freshPair`. -/
theorem sufOneTimeGame_eq_forgeExperiment (M : MACScheme) (adversary : Forger) (n : ℕ) :
    ProbComp.eval (M.sufOneTimeGame adversary n) =
      ProbComp.eval (M.toForgeExperiment
        ((Signer.ofSign M.sign).restrict (·.length == M.msgLen n)).oneTime freshPair adversary n) :=
  (M.eval_toForgeExperiment_eq_map _ (M.oneTimeSigningPairOracle n) List.reverse
    (M.logOracle_restrict_oneTime_eq_oneTimeSigningPairOracle n) freshPair
    (fun msg tag pairs => !pairs.contains (msg, tag))
    (fun _ _ _ => by simp [freshPair]) adversary n).symm

/-- At each parameter `n`, `M.eufCmaGame adversary n` has the distribution of `forgeExperiment`
with `PK = Unit`, the policy `(Signer.ofSign M.sign).restrict (·.length == M.msgLen n)`, and
freshness `freshMessage`. -/
theorem eufCmaGame_eq_forgeExperiment (M : MACScheme) (adversary : Forger) (n : ℕ) :
    ProbComp.eval (M.eufCmaGame adversary n) =
      ProbComp.eval (M.toForgeExperiment
        ((Signer.ofSign M.sign).restrict (·.length == M.msgLen n)) freshMessage adversary n) :=
  (M.eval_toForgeExperiment_eq_map _ (M.signingOracle n)
    (fun log => (log.map Prod.fst).reverse)
    (fun _ request _ => by
      cases hadm : request.2.length == M.msgLen n <;>
        simp [ProbOracleComp.logOracle, signingOracle, SignatureScheme.signingOracleOn, hadm,
          ProbComp.eval_map, PMF.map_comp, Function.comp_def,
          show (default : List Bool) = [] from rfl])
    freshMessage (fun msg _ msgs => !msgs.contains msg)
    (fun _ _ _ => by simp [freshMessage]) adversary n).symm

/-- At each parameter `n`, `M.eufOneTimeGame adversary n` has the distribution of `forgeExperiment`
with `PK = Unit`, the policy `((Signer.ofSign M.sign).restrict (·.length == M.msgLen n)).oneTime`,
and freshness `freshMessage`. -/
theorem eufOneTimeGame_eq_forgeExperiment (M : MACScheme) (adversary : Forger) (n : ℕ) :
    ProbComp.eval (M.eufOneTimeGame adversary n) =
      ProbComp.eval (M.toForgeExperiment
        ((Signer.ofSign M.sign).restrict (·.length == M.msgLen n)).oneTime freshMessage
        adversary n) :=
  (M.eval_toForgeExperiment_eq_map _ (M.oneTimeSigningOracle n)
    (fun log => (log.map Prod.fst).reverse)
    (fun _ request log => by
      cases hadm : request.2.length == M.msgLen n <;> cases log <;>
        simp [ProbOracleComp.logOracle, oneTimeSigningOracle,
          SignatureScheme.oneTimeSigningOracleOn, hadm, show (default : List Bool) = [] from rfl,
          ProbComp.eval_map, PMF.map_comp, Function.comp_def])
    freshMessage (fun msg _ msgs => !msgs.contains msg)
    (fun _ _ _ => by simp [freshMessage]) adversary n).symm

private theorem run_limitToOneQuery_eq_oneTimeSigningPairOracle (M : MACScheme)
    (bound : ℕ → ℕ → ℕ) (n : ℕ) (sk : List Bool)
    (hbound : ∀ msg tag, tag ∈ (ProbComp.eval (M.sign sk msg)).support →
      tag.length ≤ bound n msg.length)
    (prog : FunctionOracleComp Unit (List Bool × List Bool)) :
    ProbComp.eval (Prod.map Prod.fst id <$> ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (M.signingPairOracle n sk))
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (SignatureScheme.oneTimeFilterHandler (fun n m => m.length == M.msgLen n) bound
            (n, [])))
        prog).run false)).run [])) =
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (M.oneTimeSigningPairOracle n sk)) prog).run []) := by
  rw [ProbComp.eval_map, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.eval_run_interpret_eq_runWith]
  refine (congrArg (PMF.map _) (ProbOracleComp.runWith_run_interpret_map
    (SignatureScheme.oneTimeFilterHandler (fun n m => m.length == M.msgLen n) bound (n, []))
    (fun q s => ProbComp.eval (M.signingPairOracle n sk q s))
    (fun q s => ProbComp.eval (M.oneTimeSigningPairOracle n sk q s))
    (fun queriedPairs => !queriedPairs.isEmpty) (fun queriedPairs => queriedPairs) (by
      intro ⟨⟨⟩, msg⟩ queriedPairs
      rw [ProbOracleComp.runWith_eq_run_interpret]
      change _ = ((OracleComp.interpret (m := StateT (List (List Bool × List Bool)) PMF) _
        (SignatureScheme.oneTimeFilterHandler (fun n m => m.length == M.msgLen n) bound (n, [])
          ((), msg) (!queriedPairs.isEmpty))).run queriedPairs).map _
      cases queriedPairs with
      | nil =>
        by_cases hadm : (msg.length == M.msgLen n) = true
        · simp only [oneTimeSigningPairOracle, signingPairOracleOn, hadm, List.isEmpty_nil,
            Bool.and_self, ↓reduceIte, Bool.not_true, SignatureScheme.oneTimeFilterHandler,
            Bool.false_eq_true, Functor.map_map, OracleComp.interpret_map, StateT.run_map,
            ProbOracleComp.interpret_query, signingPairOracle, pmf_norm]
          simp only [StateT.run, PMF.map_bind]
          refine PMF.bind_congr_on_support _ _ _ fun tag htag => ?_
          simp [List.take_of_length_le (hbound msg tag htag)]
        · simp [oneTimeSigningPairOracle, signingPairOracleOn, SignatureScheme.oneTimeFilterHandler,
            hadm,
            OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure]
      | cons head tail =>
        simp [oneTimeSigningPairOracle, signingPairOracleOn, SignatureScheme.oneTimeFilterHandler,
          OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure])
    prog [])).trans ?_
  rw [PMF.map_comp]
  exact (congrArg (PMF.map · _) (funext fun _ => rfl : _ = id)).trans (PMF.map_id _)

private theorem eval_toForgeExperiment_limitToOneQuery (M : MACScheme)
    (bound : ℕ → ℕ → ℕ) (n : ℕ)
    (hbound : ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support, ∀ msg tag,
      tag ∈ (ProbComp.eval (M.sign sk msg)).support → tag.length ≤ bound n msg.length)
    (fresh : List Bool → List Bool → List (List Bool × List Bool) → Bool)
    (adversary : Forger) :
    ProbComp.eval
        (M.toForgeExperiment ((Signer.ofSign M.sign).restrict (·.length == M.msgLen n)) fresh
          (SignatureScheme.limitToOneQuery (fun n m => m.length == M.msgLen n) bound
            adversary) n) =
      ProbComp.eval
        (M.toForgeExperiment ((Signer.ofSign M.sign).restrict (·.length == M.msgLen n)).oneTime
          fresh adversary n) := by
  simp only [toForgeExperiment, forgeExperiment, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun sk hsk => ?_
  congr 1
  refine Cslib.Probability.PMF.map_injective
    (f := fun p : (List Bool × List Bool) × List (List Bool × List Bool) => (p.1, p.2.reverse))
    (fun _ _ h => Prod.ext (Prod.mk.inj h).1 (List.reverse_injective (Prod.mk.inj h).2)) ?_
  rw [Forger.toTyped, Forger.toTyped,
    Forger.eval_runLogWith_rename_state
      (SignatureScheme.limitToOneQuery (fun n m => m.length == M.msgLen n) bound adversary n [])
      (fun w => w) ((Signer.ofSign M.sign).restrict (·.length == M.msgLen n) sk)
      (M.signingPairOracle n sk) List.reverse
      (M.logOracle_restrict_eq_signingPairOracle n sk),
    Forger.eval_runLogWith_rename_state (adversary n []) (fun w => w)
      (((Signer.ofSign M.sign).restrict (·.length == M.msgLen n)).oneTime sk)
      (M.oneTimeSigningPairOracle n sk) List.reverse
      (M.logOracle_restrict_oneTime_eq_oneTimeSigningPairOracle n sk)]
  dsimp only [List.reverse_nil]
  unfold SignatureScheme.limitToOneQuery
  rw [OracleComp.interpret_map, StateT.run_map]
  exact run_limitToOneQuery_eq_oneTimeSigningPairOracle M bound n sk (hbound sk hsk)
    (adversary n [])

private theorem oneTime_of_full_forge (M : MACScheme)
    {fullGame oneTimeGame : Forger → ℕ → ProbComp Bool}
    (fresh : List Bool → List Bool → List (List Bool × List Bool) → Bool)
    (hfull : ∀ adversary n, ProbComp.eval (fullGame adversary n) =
      ProbComp.eval (M.toForgeExperiment
        ((Signer.ofSign M.sign).restrict (·.length == M.msgLen n)) fresh adversary n))
    (hone : ∀ adversary n, ProbComp.eval (oneTimeGame adversary n) =
      ProbComp.eval (M.toForgeExperiment
        ((Signer.ofSign M.sign).restrict (·.length == M.msgLen n)).oneTime fresh adversary n))
    (h : Game.Indistinguishable (fun A n => ProbComp.eval (fullGame A n))
      (fun _ _ => PMF.pure false) (IsOraclePPT (encProd encBits encBits))) :
    Game.Indistinguishable (fun A n => ProbComp.eval (oneTimeGame A n))
      (fun _ _ => PMF.pure false) (IsOraclePPT (encProd encBits encBits)) := by
  obtain ⟨bound, hbound_poly, htagBound⟩ := M.exists_oneTimeTagBound
  refine h.of_succProbability_reduction
    (SignatureScheme.limitToOneQuery (fun n m => m.length == M.msgLen n) bound)
    (fun _ => SignatureScheme.isOraclePPT_limitToOneQuery (by fun_prop) hbound_poly)
    fun adversary _ n => ?_
  refine le_of_eq (congrArg Game.succProbability ?_)
  rw [hone, hfull, M.eval_toForgeExperiment_limitToOneQuery bound n (htagBound n) fresh adversary]

/-- Full EUF-CMA security implies one-time EUF-CMA security for any `MACScheme`. -/
theorem EUFCMA.oneTimeEUFCMA {M : MACScheme} (h : M.EUFCMA) : M.OneTimeEUFCMA :=
  M.oneTime_of_full_forge freshMessage M.eufCmaGame_eq_forgeExperiment
    M.eufOneTimeGame_eq_forgeExperiment h

/-- Full strong unforgeability (`SUFCMA`) implies one-time strong unforgeability (`OneTimeSUFCMA`)
for any `MACScheme`. -/
theorem SUFCMA.oneTimeSUFCMA {M : MACScheme} (h : M.SUFCMA) : M.OneTimeSUFCMA :=
  M.oneTime_of_full_forge freshPair M.sufCmaGame_eq_forgeExperiment
    M.sufOneTimeGame_eq_forgeExperiment h

/-- **Quantitative EUF-CMA vs. SUF-CMA bound**: for every `MACScheme`, adaptive forger, and
security parameter `n`, the fresh-message EUF-CMA forgery probability is at most the strong
fresh-pair SUF-CMA forgery probability. -/
theorem succProbability_eufCmaGame_le_sufCmaGame (M : MACScheme)
    (adversary : Forger) (n : ℕ) :
    Game.succProbability (ProbComp.eval (M.eufCmaGame adversary n)) ≤
      Game.succProbability (ProbComp.eval (M.sufCmaGame adversary n)) := by
  rw [M.eufCmaGame_eq_forgeExperiment, M.sufCmaGame_eq_forgeExperiment]
  exact succProbability_forgeExperiment_freshMessage_le
    (keyGen := ((), ·) <$> M.keyGen n)
    (signer := (Signer.ofSign M.sign).restrict (·.length == M.msgLen n))
    (verify := fun () sk msg tag => (msg.length == M.msgLen n) && M.verify sk msg tag)
    (fun () => adversary.toTyped n [])

/-- **Quantitative one-time EUF-CMA vs. one-time SUF-CMA bound**: for every `MACScheme`, adaptive
forger, and security parameter `n`, the one-time fresh-message forgery probability is at most the
one-time fresh-pair forgery probability. -/
theorem succProbability_eufOneTimeGame_le_sufOneTimeGame (M : MACScheme)
    (adversary : Forger) (n : ℕ) :
    Game.succProbability (ProbComp.eval (M.eufOneTimeGame adversary n)) ≤
      Game.succProbability (ProbComp.eval (M.sufOneTimeGame adversary n)) := by
  rw [M.eufOneTimeGame_eq_forgeExperiment, M.sufOneTimeGame_eq_forgeExperiment]
  exact succProbability_forgeExperiment_freshMessage_le
    (keyGen := ((), ·) <$> M.keyGen n)
    (signer := ((Signer.ofSign M.sign).restrict (·.length == M.msgLen n)).oneTime)
    (verify := fun () sk msg tag => (msg.length == M.msgLen n) && M.verify sk msg tag)
    (fun () => adversary.toTyped n [])

/-- Strong unforgeability (`SUFCMA`) implies ordinary fresh-message unforgeability (`EUFCMA`) for
every `MACScheme`. -/
theorem SUFCMA.eufCma {M : MACScheme} (h : M.SUFCMA) : M.EUFCMA :=
  h.of_succProbability_le fun adversary _ => M.succProbability_eufCmaGame_le_sufCmaGame adversary

/-- Strong one-time unforgeability (`OneTimeSUFCMA`) implies ordinary fresh-message one-time
unforgeability (`OneTimeEUFCMA`) for every `MACScheme`. -/
theorem OneTimeSUFCMA.oneTimeEUFCMA {M : MACScheme} (h : M.OneTimeSUFCMA) : M.OneTimeEUFCMA :=
  h.of_succProbability_le fun adversary _ =>
    M.succProbability_eufOneTimeGame_le_sufOneTimeGame adversary

/-- Strong unforgeability (`SUFCMA`) implies one-time unforgeability (`OneTimeEUFCMA`) for every
`MACScheme`. -/
theorem SUFCMA.oneTimeEUFCMA {M : MACScheme} (h : M.SUFCMA) : M.OneTimeEUFCMA :=
  h.eufCma.oneTimeEUFCMA

private theorem toForgeExperiment_freshPair_eq_freshMessage_of_unique_tag (M : MACScheme)
    {signer : Signer (List Bool) (List Bool) (List Bool)}
    (hsigner : ∀ sk log m program, signer sk log m = some program → program = M.sign sk m)
    (huniq : ∀ n sk, sk ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = M.msgLen n → ∀ tag tag',
      M.verify sk msg tag = true →
      tag' ∈ (ProbComp.eval (M.sign sk msg)).support → tag' = tag)
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval (M.toForgeExperiment signer freshPair adversary n) =
      ProbComp.eval (M.toForgeExperiment signer freshMessage adversary n) := by
  refine forgeExperiment_freshPair_eq_freshMessage_of_unique
    (fun keys hkeys msg tag hver log program hprog tag' htag' => ?_)
    (fun () => adversary.toTyped n [])
  rcases keys with ⟨⟨⟩, sk⟩
  simp only [ProbComp.eval_map, PMF.mem_support_map_iff, Prod.mk.injEq, true_and] at hkeys
  obtain ⟨sk, hsk, rfl⟩ := hkeys
  simp only [Bool.and_eq_true, beq_iff_eq] at hver
  exact huniq n sk hsk msg hver.1 tag tag' hver.2 (hsigner sk log msg program hprog ▸ htag')

/-- For any `MACScheme` whose valid tags on `M.msgLen n`-bit messages under supported secret keys
agree with every tag in the support of `M.sign`, the `sufCmaGame` and `eufCmaGame` distributions
are identical. -/
theorem eval_sufCmaGame_eq_eufCmaGame_of_unique_tag (M : MACScheme)
    (huniq : ∀ n sk, sk ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = M.msgLen n → ∀ tag tag',
      M.verify sk msg tag = true →
      tag' ∈ (ProbComp.eval (M.sign sk msg)).support → tag' = tag)
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval (M.sufCmaGame adversary n) =
      ProbComp.eval (M.eufCmaGame adversary n) := by
  rw [M.sufCmaGame_eq_forgeExperiment, M.eufCmaGame_eq_forgeExperiment]
  refine M.toForgeExperiment_freshPair_eq_freshMessage_of_unique_tag
    (fun sk log m program h => ?_) huniq adversary n
  unfold Signer.restrict Signer.ofSign at h
  split_ifs at h
  exact (Option.some.inj h).symm

/-- For a `MACScheme` with unique valid tags per `(sk, msg)`, the SUF-CMA and EUF-CMA forgery
probabilities are equal for every forger and security parameter `n`. -/
theorem succProbability_sufCmaGame_eq_eufCmaGame_of_unique_tag (M : MACScheme)
    (huniq : ∀ n sk, sk ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = M.msgLen n → ∀ tag tag',
      M.verify sk msg tag = true →
      tag' ∈ (ProbComp.eval (M.sign sk msg)).support → tag' = tag)
    (adversary : Forger) (n : ℕ) :
    Game.succProbability (ProbComp.eval (M.sufCmaGame adversary n)) =
      Game.succProbability (ProbComp.eval (M.eufCmaGame adversary n)) := by
  rw [M.eval_sufCmaGame_eq_eufCmaGame_of_unique_tag huniq adversary n]

/-- For a `MACScheme` with unique valid tags per `(sk, msg)`, strong unforgeability (`SUFCMA`) is
equivalent to ordinary fresh-message unforgeability (`EUFCMA`). -/
theorem sufCma_iff_eufCma_of_unique_tag (M : MACScheme)
    (huniq : ∀ n sk, sk ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = M.msgLen n → ∀ tag tag',
      M.verify sk msg tag = true →
      tag' ∈ (ProbComp.eval (M.sign sk msg)).support → tag' = tag) :
    M.SUFCMA ↔ M.EUFCMA :=
  ⟨SUFCMA.eufCma, fun h => h.of_succProbability_le fun adversary _ n =>
    (M.succProbability_sufCmaGame_eq_eufCmaGame_of_unique_tag huniq adversary n).le⟩

/-- For any `MACScheme` whose valid tags on `M.msgLen n`-bit messages under supported secret keys
agree with every tag in the support of `M.sign`, the `sufOneTimeGame` and `eufOneTimeGame`
distributions are identical. -/
theorem eval_sufOneTimeGame_eq_eufOneTimeGame_of_unique_tag (M : MACScheme)
    (huniq : ∀ n sk, sk ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = M.msgLen n → ∀ tag tag',
      M.verify sk msg tag = true →
      tag' ∈ (ProbComp.eval (M.sign sk msg)).support → tag' = tag)
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval (M.sufOneTimeGame adversary n) =
      ProbComp.eval (M.eufOneTimeGame adversary n) := by
  rw [M.sufOneTimeGame_eq_forgeExperiment, M.eufOneTimeGame_eq_forgeExperiment]
  refine M.toForgeExperiment_freshPair_eq_freshMessage_of_unique_tag
    (fun sk log m program h => ?_) huniq adversary n
  unfold Signer.oneTime Signer.restrict Signer.ofSign at h
  split_ifs at h
  exact (Option.some.inj h).symm

/-- For a `MACScheme` with unique valid tags per `(sk, msg)`, the `sufOneTimeGame` and
`eufOneTimeGame` forgery probabilities are equal for every forger and security parameter `n`. -/
theorem succProbability_sufOneTimeGame_eq_eufOneTimeGame_of_unique_tag (M : MACScheme)
    (huniq : ∀ n sk, sk ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = M.msgLen n → ∀ tag tag',
      M.verify sk msg tag = true →
      tag' ∈ (ProbComp.eval (M.sign sk msg)).support → tag' = tag)
    (adversary : Forger) (n : ℕ) :
    Game.succProbability (ProbComp.eval (M.sufOneTimeGame adversary n)) =
      Game.succProbability (ProbComp.eval (M.eufOneTimeGame adversary n)) := by
  rw [M.eval_sufOneTimeGame_eq_eufOneTimeGame_of_unique_tag huniq adversary n]

/-- For a `MACScheme` with unique valid tags per `(sk, msg)`, strong one-time unforgeability
(`OneTimeSUFCMA`) is equivalent to ordinary fresh-message one-time unforgeability
(`OneTimeEUFCMA`). -/
theorem oneTimeSUFCMA_iff_oneTimeEUFCMA_of_unique_tag (M : MACScheme)
    (huniq : ∀ n sk, sk ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = M.msgLen n → ∀ tag tag',
      M.verify sk msg tag = true →
      tag' ∈ (ProbComp.eval (M.sign sk msg)).support → tag' = tag) :
    M.OneTimeSUFCMA ↔ M.OneTimeEUFCMA :=
  ⟨OneTimeSUFCMA.oneTimeEUFCMA, fun h => h.of_succProbability_le fun adversary _ n =>
    (M.succProbability_sufOneTimeGame_eq_eufOneTimeGame_of_unique_tag huniq adversary n).le⟩

/-! ### Schedule reindexing of a `MACScheme` (`reindex`, `reindexForger`) -/

/-- Reindex a `MACScheme` along a polynomial-time parameter schedule `ℓ : ℕ → ℕ`: at security
parameter `n`, `M.reindex ℓ hℓ` samples keys via `M.keyGen (ℓ n)` and authenticates messages of
length `M.msgLen (ℓ n)`. -/
noncomputable def reindex (M : MACScheme) (ℓ : ℕ → ℕ)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) : MACScheme where
  msgLen n := M.msgLen (ℓ n)
  msgLen_polyTime := M.computableInPolyTime_msgLen_comp hℓ
  keyGen n := M.keyGen (ℓ n)
  sign := M.sign
  verify := M.verify
  keyGen_ppt := M.isPPTOn_keyGen_comp hℓ
  sign_ppt := M.sign_ppt
  verify_polyTime := M.verify_polyTime
  verify_sign := fun n sk hsk msg hmsg tag htag =>
    M.verify_sign (ℓ n) sk hsk msg hmsg tag htag

/-- Wrap a forger `adversary` against `M.reindex ℓ hℓ` into a forger against `M`: given unary
parameter `m` and auxiliary input `aux`, recover `n := GeneratorReindex.parameter ℓ m`; if
`ℓ n == m`, run `adversary n aux`, and otherwise return `([], [])` without querying the oracle. -/
def reindexForger (ℓ : ℕ → ℕ) (adversary : Forger) : Forger :=
  fun m aux =>
    let n := GeneratorReindex.parameter ℓ m
    if ℓ n == m then
      adversary n aux
    else
      pure ([], [])

/-- At any parameter `m = ℓ n` of a strictly monotone schedule `ℓ`, `reindexForger ℓ adversary`
executes `adversary n`. -/
@[simp]
theorem reindexForger_apply_of_strictMono {ℓ : ℕ → ℕ} (hmono : StrictMono ℓ)
    (adversary : Forger) (n : ℕ) (aux : List Bool) :
    reindexForger ℓ adversary (ℓ n) aux = adversary n aux := by
  simp [reindexForger, GeneratorReindex.parameter_apply_of_strictMono hmono]

/-- `reindexForger ℓ adversary` preserves strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_reindexForger {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT (encProd encBits encBits) (reindexForger ℓ adversary) := by
  realize_ppt [reindexForger]

/-- For a strictly monotone schedule `ℓ`, `(M.reindex ℓ hℓ).sufCmaGame adversary n` is identical to
`M.sufCmaGame (reindexForger ℓ adversary) (ℓ n)`. -/
@[simp]
theorem sufCmaGame_reindex (M : MACScheme) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hmono : StrictMono ℓ)
    (adversary : Forger) (n : ℕ) :
    (M.reindex ℓ hℓ).sufCmaGame adversary n =
      M.sufCmaGame (reindexForger ℓ adversary) (ℓ n) := by
  unfold sufCmaGame signingPairOracle signingPairOracleOn reindex
  rw [reindexForger_apply_of_strictMono hmono]

/-- For a strictly monotone schedule `ℓ`, `(M.reindex ℓ hℓ).sufOneTimeGame adversary n` is identical
to `M.sufOneTimeGame (reindexForger ℓ adversary) (ℓ n)`. -/
@[simp]
theorem sufOneTimeGame_reindex (M : MACScheme) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hmono : StrictMono ℓ)
    (adversary : Forger) (n : ℕ) :
    (M.reindex ℓ hℓ).sufOneTimeGame adversary n =
      M.sufOneTimeGame (reindexForger ℓ adversary) (ℓ n) := by
  unfold sufOneTimeGame oneTimeSigningPairOracle signingPairOracleOn reindex
  rw [reindexForger_apply_of_strictMono hmono]

/-- For a strictly monotone schedule `ℓ`, `(M.reindex ℓ hℓ).eufCmaGame adversary n` is identical to
`M.eufCmaGame (reindexForger ℓ adversary) (ℓ n)`. -/
@[simp]
theorem eufCmaGame_reindex (M : MACScheme) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hmono : StrictMono ℓ)
    (adversary : Forger) (n : ℕ) :
    (M.reindex ℓ hℓ).eufCmaGame adversary n =
      M.eufCmaGame (reindexForger ℓ adversary) (ℓ n) := by
  unfold eufCmaGame signingOracle reindex
  rw [reindexForger_apply_of_strictMono hmono]

/-- For a strictly monotone schedule `ℓ`, `(M.reindex ℓ hℓ).eufOneTimeGame adversary n` is
identical to `M.eufOneTimeGame (reindexForger ℓ adversary) (ℓ n)`. -/
@[simp]
theorem eufOneTimeGame_reindex (M : MACScheme) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hmono : StrictMono ℓ)
    (adversary : Forger) (n : ℕ) :
    (M.reindex ℓ hℓ).eufOneTimeGame adversary n =
      M.eufOneTimeGame (reindexForger ℓ adversary) (ℓ n) := by
  unfold eufOneTimeGame oneTimeSigningOracle reindex
  rw [reindexForger_apply_of_strictMono hmono]

private theorem indistinguishable_reindex {G G' : Forger → ℕ → ProbComp Bool}
    {ℓ : ℕ → ℕ} (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hmono : StrictMono ℓ)
    (hgame : ∀ adversary n, G' adversary n = G (reindexForger ℓ adversary) (ℓ n))
    (h : Game.Indistinguishable (fun A n => ProbComp.eval (G A n))
      (fun _ _ => PMF.pure false) (IsOraclePPT (encProd encBits encBits))) :
    Game.Indistinguishable (fun A n => ProbComp.eval (G' A n))
      (fun _ _ => PMF.pure false) (IsOraclePPT (encProd encBits encBits)) := by
  apply Game.Indistinguishable.of_negligible_succProbability
  intro adversary hadversary
  refine ((h.negligible_succProbability (reindexForger ℓ adversary)
    (isOraclePPT_reindexForger hℓ hadversary)).comp_polynomiallyLowerBounded
      (.mono_of_le .id hmono.id_le)).congr fun n => ?_
  rw [hgame adversary n]

/-- Strong unforgeability (`SUFCMA`) is preserved under reindexing along any strictly monotone
plain polynomial-time schedule `ℓ`. -/
theorem SUFCMA.reindex {M : MACScheme} (h : M.SUFCMA) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hmono : StrictMono ℓ) :
    (M.reindex ℓ hℓ).SUFCMA :=
  indistinguishable_reindex hℓ hmono (M.sufCmaGame_reindex hℓ hmono) h

/-- Strong one-time unforgeability (`OneTimeSUFCMA`) is preserved under reindexing along any
strictly monotone plain polynomial-time schedule `ℓ`. -/
theorem OneTimeSUFCMA.reindex {M : MACScheme} (h : M.OneTimeSUFCMA) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hmono : StrictMono ℓ) :
    (M.reindex ℓ hℓ).OneTimeSUFCMA :=
  indistinguishable_reindex hℓ hmono (M.sufOneTimeGame_reindex hℓ hmono) h

/-- Ordinary fresh-message unforgeability (`EUFCMA`) is preserved under reindexing along any
strictly monotone plain polynomial-time schedule `ℓ`. -/
theorem EUFCMA.reindex {M : MACScheme} (h : M.EUFCMA) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hmono : StrictMono ℓ) :
    (M.reindex ℓ hℓ).EUFCMA :=
  indistinguishable_reindex hℓ hmono (M.eufCmaGame_reindex hℓ hmono) h

/-- One-time unforgeability (`OneTimeEUFCMA`) is preserved under reindexing along any strictly
monotone plain polynomial-time schedule `ℓ`. -/
theorem OneTimeEUFCMA.reindex {M : MACScheme} (h : M.OneTimeEUFCMA) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hmono : StrictMono ℓ) :
    (M.reindex ℓ hℓ).OneTimeEUFCMA :=
  indistinguishable_reindex hℓ hmono (M.eufOneTimeGame_reindex hℓ hmono) h

end MACScheme

/-! ### Canonical PRF-based MAC (`prfMAC`, Boneh–Shoup Section 6.3 & Theorem 6.2) -/

/-- Deterministic MAC from a keyed family with `n`-bit keys and `msgLen n`-bit messages.
Signing returns the family's full output on well-formed messages, and verification compares
that output with the supplied tag. Malformed messages receive `[]` and always fail verification.
This is the word-model construction in [BonehShoup2023], v0.6, §6.3, printed p. 223. -/
noncomputable def prfMACOver (msgLen : ℕ → ℕ)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits) : MACScheme where
  msgLen := msgLen
  msgLen_polyTime := hmsgLen
  keyGen n := BitString.sampleList n
  sign sk msg := pure (prfOracle family (msgLen sk.length) sk msg)
  verify sk msg tag := (msg.length == msgLen sk.length) && (family sk msg == tag)
  keyGen_ppt := by exact isPPTOn_sampleList
  sign_ppt := by realize_ppt [prfOracle]
  verify_polyTime := by realize_ppt
  verify_sign := by
    intro n sk hsk msg hmsg tag htag
    rw [BitString.eval_sampleList] at hsk
    have hskLen : sk.length = n := BitString.length_of_mem_support_uniformList hsk
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag
    subst htag
    simp [prfOracle, hskLen, hmsg]

/-- `prfMACOver` specialized to equal message and key widths. -/
noncomputable abbrev prfMAC (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits) : MACScheme :=
  prfMACOver id ComputableInPolyTime.id' family hpoly

/-- Open stateful handler on oracle channels `K` forwarding `valid n`-admissible signing requests
to the external oracle on the same channel (truncating the reply to `outLen n` bits) and
prepending `record request` to the query log; invalid requests receive `[]` without querying or
recording. `macLogHandlerOn` is the single-channel case whose log entry is the message. -/
def macChannelLogHandlerOn {K L : Type} (valid : ℕ → List Bool → Bool) (outLen : ℕ → ℕ)
    (record : K × List Bool → L) (n : ℕ) (request : K × List Bool) :
    StateT (List L) (FunctionOracleComp K) (List Bool) :=
  fun queried =>
    if valid n request.2 then
      (fun tag => (tag, record request :: queried)) <$>
        (List.take (outLen n) <$> ProbOracleComp.query request)
    else
      pure ([], queried)

/-- Open stateful handler forwarding `valid n`-admissible MAC signing requests to the external
PRF/random-function oracle (truncating the reply to `outLen n` bits) and recording the queried
message in the query log; invalid requests receive `[]` without querying or recording
([Boneh and Shoup, Section 6.3, Theorem 6.2][BonehShoup2023]). -/
def macLogHandlerOn (valid : ℕ → List Bool → Bool) (outLen : ℕ → ℕ)
    (n : ℕ) (request : Unit × List Bool) :
    StateT (List (List Bool)) (FunctionOracleComp Unit) (List Bool) :=
  macChannelLogHandlerOn valid outLen Prod.snd n request

/-- One activation of `macChannelLogHandlerOn` makes at most one external query. -/
theorem isQueryBounded_macChannelLogHandlerOn {K L : Type} (valid : ℕ → List Bool → Bool)
    (outLen : ℕ → ℕ) (record : K × List Bool → L) (n : ℕ) (request : K × List Bool)
    (queried : List L) :
    (macChannelLogHandlerOn valid outLen record n request queried).IsQueryBounded 1 := by
  dsimp only [macChannelLogHandlerOn]
  split_ifs
  · simp only [OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.IsQueryBounded.query _
  · exact OracleComp.IsCostBounded.pure ([], queried) 1

/-- Running a strict oracle-PPT program against `macChannelLogHandlerOn` is uniformly strict
oracle-PPT in the unary security parameter and auxiliary input. The channel encoding `encK`, the
log-entry encoding `encL` and the map `aux` applied to the auxiliary input are the caller's. -/
theorem isOraclePPTOn_run_macChannelLogHandlerOn {K L α : Type} [DecidableEq K]
    {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ}
    (hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encProd encUnary encBits) encBool)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (encK : K ↪ List Bool) {encL : L ↪ List Bool} {record : K × List Bool → L}
    (hrecord : ComputableInPolyTime record (encProd encK encBits) encL)
    {encOut : α ↪ List Bool} {program : ℕ → List Bool → FunctionOracleComp K α}
    (hprogram : IsOraclePPT encOut program)
    {aux : List Bool → List Bool} (haux : ComputableInPolyTime aux encBits encBits) :
    IsOraclePPTOn (encProd encUnary encBits) (encProd encOut (encList encL))
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (macChannelLogHandlerOn valid outLen record caller.1))
          (program caller.1 (aux caller.2))).run []) := by
  have : Finite K := hprogram.on.finite_operations
  let _ : Fintype K := Fintype.ofFinite K
  let opMax : ℕ := Finset.univ.sup fun k : K => (encK k).length
  have hopMax (k : K) : (encK k).length ≤ opMax :=
    Finset.le_sup (f := fun k : K => (encK k).length) (Finset.mem_univ k)
  obtain ⟨c, d, hrec⟩ := hrecord.polyBounded_length.exists_le
  refine hprogram.run_interpret_preprocess_open_of_cons_le
    (operationEncoding := encK) (entryEncoding := encL)
    (handler := fun caller => macChannelLogHandlerOn valid outLen record caller.1)
    (prepare := fun caller : ℕ × List Bool => (caller.1, aux caller.2)) (initial := fun _ => [])
    (entryBound := fun _ query => c * (2 * opMax + query.length + 2 + 1) ^ d)
    (by realize_ppt) (by realize_ppt [macChannelLogHandlerOn]) (by realize_ppt) (by growth_poly) ?_
  intro caller request queried result hresult
  unfold macChannelLogHandlerOn at hresult
  split_ifs at hresult
  · obtain ⟨tag, htag, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp htag
    have hrecLen := hrec request
    have hop := hopMax request.1
    have hpow : ((encProd encK encBits request).length + 1) ^ d ≤
        (2 * opMax + request.2.length + 2 + 1) ^ d := by
      gcongr; enc_len
    exact Or.inr ⟨record request, rfl, hrecLen.trans (Nat.mul_le_mul_left c hpow)⟩
  · exact Or.inl (congrArg Prod.snd (OracleComp.eq_of_mem_supportWith_pure hresult))

/-- Running an oracle-PPT forger against `macLogHandlerOn valid` is uniformly strict oracle-PPT in
the unary security parameter and auxiliary input whenever `valid` is computable in polynomial time
on `(1ⁿ, msg)` and `outLen` is computable in polynomial time on unary inputs. -/
theorem isOraclePPTOn_run_macLogHandlerOn {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ}
    (hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encProd encUnary encBits) encBool)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {adversary : Forger} (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPTOn (encProd encUnary encBits) encForgeryLog
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (macLogHandlerOn valid outLen caller.1))
          (adversary caller.1 [])).run []) := by
  exact isOraclePPTOn_run_macChannelLogHandlerOn hvalid houtLen (encFinEnum Unit)
    (record := Prod.snd) (.snd _ _) hadversary (aux := fun _ => []) (.const [])

/-- Run a MAC forger with `macLogHandlerOn valid` and check its final candidate tag with one
external PRF query if the message is valid and fresh. This is the domain-restricted wrapper
from [BonehShoup2023], Section 6.3, Theorem 6.2, printed p. 224. -/
def macToPrfOnDistinguisher (valid : ℕ → List Bool → Bool) (outLen : ℕ → ℕ)
    (adversary : Forger) :
    OracleDistinguisher :=
  fun n _ => do
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (macLogHandlerOn valid outLen n))
      (adversary n [])).run []
    let ((msg, tag), queried) := out
    if valid n msg && !queried.contains msg then
      (· == tag) <$> (List.take (outLen n) <$> ProbOracleComp.query ((), msg))
    else
      pure false

/-- `macToPrfOnDistinguisher valid outLen adversary` is uniform strict oracle PPT whenever
`valid` is computable in polynomial time on `(1ⁿ, msg)`, `outLen` is polynomial time on unary
inputs, and `adversary` is uniform strict oracle PPT. -/
theorem isOraclePPT_macToPrfOnDistinguisher {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ}
    (hvalid : ComputableInPolyTime (fun (n, msg) => valid n msg)
      (encProd encUnary encBits) encBool)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {adversary : Forger} (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT encBool (macToPrfOnDistinguisher valid outLen adversary) := by
  have _ := isOraclePPTOn_run_macLogHandlerOn hvalid houtLen hadversary
  realize_ppt [macToPrfOnDistinguisher]

/-- A forger making at most `Q` signing queries yields a PRF distinguisher making at most `Q + 1`
queries (`Q` signing queries plus one verification query). -/
theorem isQueryBounded_macToPrfOnDistinguisher (valid : ℕ → List Bool → Bool) (outLen : ℕ → ℕ)
    (adversary : Forger)
    {n Q : ℕ} (hQ : (adversary n []).IsQueryBounded Q) :
    (macToPrfOnDistinguisher valid outLen adversary n []).IsQueryBounded (Q + 1) := by
  unfold macToPrfOnDistinguisher
  refine (ProbOracleComp.IsCostBounded.run_interpret
    (isQueryBounded_macChannelLogHandlerOn valid outLen Prod.snd n) hQ []).bind
    fun ⟨⟨msg, tag⟩, queried⟩ => ?_
  dsimp only
  split_ifs
  · rw [OracleComp.isCostBounded_map_iff, OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.IsQueryBounded.query _
  · exact OracleComp.IsCostBounded.pure false 1

/-- The MAC-to-PRF reduction forwards only requests admitted by its message guard. -/
theorem queriesSatisfy_macToPrfOnDistinguisher (valid : ℕ → List Bool → Bool) (outLen : ℕ → ℕ)
    (adversary : Forger) (n : ℕ) (aux : List Bool) :
    (macToPrfOnDistinguisher valid outLen adversary n aux).QueriesSatisfy
      (fun req => valid n req.2 = true) := by
  classical
  unfold macToPrfOnDistinguisher
  let cost : (ℕ ⊕ (Unit × List Bool)) → ℕ :=
    fun q => if Sum.elim (fun _ => True) (fun req => valid n req.2 = true) q then 0 else 1
  have hHandler (q : ℕ ⊕ (Unit × List Bool)) (st : List (List Bool)) :
      OracleComp.IsCostBounded cost
        ((OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (macLogHandlerOn valid outLen n) q).run st) 0 := by
    rcases q with k | req
    · change (ProbOracleComp.sample (ProbComp.unifFin k) >>= fun a => pure (a, st)).QueriesSatisfy
        (fun req : Unit × List Bool => valid n req.2 = true)
      exact OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _)
        (fun a => OracleComp.QueriesSatisfy.pure (a, st))
    · change OracleComp.IsCostBounded cost (macLogHandlerOn valid outLen n req st) 0
      dsimp only [macLogHandlerOn, macChannelLogHandlerOn]
      split_ifs with h
      · simp only [OracleComp.isCostBounded_map_iff]
        exact ProbOracleComp.QueriesSatisfy.query h
      · exact OracleComp.IsCostBounded.pure ([], st) 0
  have hRun := OracleComp.IsCostBounded.run_interpret
    (cost := fun _ => 0) hHandler
    (OracleComp.IsCostBounded.of_forall_cost_eq_zero (fun _ => rfl) (adversary n [])) []
  refine OracleComp.QueriesSatisfy.bind hRun fun ⟨⟨msg, tag⟩, queried⟩ => ?_
  dsimp only
  split_ifs with h
  · simp only [OracleComp.queriesSatisfy_map_iff]
    rw [Bool.and_eq_true] at h
    exact ProbOracleComp.QueriesSatisfy.query h.1
  · exact OracleComp.QueriesSatisfy.pure false

/-- PRF distinguisher obtained from a MAC forger on `n`-bit messages by specializing
`macToPrfOnDistinguisher` to the domain of `prfMAC`. -/
def macToPrfDistinguisher (adversary : Forger) : OracleDistinguisher :=
  macToPrfOnDistinguisher (fun n msg => msg.length == n) id adversary

/-- `macToPrfDistinguisher` preserves strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_macToPrfDistinguisher {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT encBool (macToPrfDistinguisher adversary) :=
  isOraclePPT_macToPrfOnDistinguisher (by realize_ppt) ComputableInPolyTime.id' hadversary

/-- Query-count step for the length-preserving word case of [BonehShoup2023], Theorem 6.2,
printed p. 224. A forger with at most `Q` signing queries gives a distinguisher with at most
`Q + 1` PRF queries, including the final candidate-tag check. -/
theorem isQueryBounded_macToPrfDistinguisher {adversary : Forger} {n Q : ℕ}
    (hQ : (adversary n []).IsQueryBounded Q) :
    (macToPrfDistinguisher adversary n []).IsQueryBounded (Q + 1) :=
  isQueryBounded_macToPrfOnDistinguisher (fun n msg => msg.length == n) id adversary hQ

/-- Log-recording tagging oracle on oracle channels `K` for a deterministic tag map: a
`valid n`-admissible request returns `tag request` and prepends `record request` to the log, while
an invalid request receives `[]` without recording. `macSigningOracleOn` is the single-channel
case whose log entry is the message. -/
def macChannelSigningOracleOn {K L : Type} (valid : ℕ → List Bool → Bool)
    (tag : K × List Bool → List Bool) (record : K × List Bool → L) (n : ℕ)
    (request : K × List Bool) : StateT (List L) ProbComp (List Bool) :=
  fun queried =>
    if valid n request.2 then
      pure (tag request, record request :: queried)
    else
      pure ([], queried)

/-- Message-logging tagging oracle for a deterministic keyed family `tagFamily` on `valid n`: valid
messages return `tagFamily sk msg` and record `msg`, while invalid requests receive `[]` without
recording. -/
def macSigningOracleOn (valid : ℕ → List Bool → Bool)
    (tagFamily : List Bool → List Bool → List Bool) (n : ℕ) (sk : List Bool)
    (request : Unit × List Bool) :
    StateT (List (List Bool)) ProbComp (List Bool) :=
  macChannelSigningOracleOn valid (fun request => tagFamily sk request.2) Prod.snd n request

/-- Ordinary (fresh-message) adaptive chosen-message experiment on message domain `valid`: sample
`sk ← BitString.sampleList n`, run `adversary n []` with `macSigningOracleOn`, and accept a valid
message `msg` never queried to the tagging oracle together with `tag = tagFamily sk msg`. -/
noncomputable def macEufCmaGameOn (valid : ℕ → List Bool → Bool)
    (tagFamily : List Bool → List Bool → List Bool) (adversary : Forger) (n : ℕ) :
    ProbComp Bool := do
  let sk ← BitString.sampleList n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (macSigningOracleOn valid tagFamily n sk))
    (adversary n [])).run []
  let ((msg, tag), queried) := out
  return valid n msg && !queried.contains msg && (tagFamily sk msg == tag)

/-- **The log handler against a deterministic oracle is the signing oracle.** If the external
oracle answers every request with the fixed word `oracle request`, of at most `outLen n` bits on
`valid n`-admissible requests, then running a program through `macChannelLogHandlerOn` has the
joint law of result and log of running it against `macChannelSigningOracleOn` with tag map
`oracle`: truncation to `outLen n` bits changes nothing. -/
theorem eval_run_macChannelLogHandlerOn {K L α : Type}
    {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ} (record : K × List Bool → L) (n : ℕ)
    (oracle : K × List Bool → List Bool)
    (hlen : ∀ request, valid n request.2 = true → (oracle request).length ≤ outLen n)
    (prog : FunctionOracleComp K α) (queried : List L) :
    ProbComp.eval (OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifFin (fun request => pure (oracle request)))
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (macChannelLogHandlerOn valid outLen record n))
        prog).run queried)) =
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (macChannelSigningOracleOn valid oracle record n)) prog).run queried) := by
  have hfst := congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_readOnly
    (fun request (_ : Unit) => PMF.pure (oracle request))
    ((OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (macChannelLogHandlerOn valid outLen record n))
      prog).run queried) ())
  rw [PMF.map_comp] at hfst
  erw [PMF.map_id] at hfst
  simp only [PMF.pure_map] at hfst
  simp only [ProbOracleComp.eval_interpret, ProbComp.eval_pure]
  rw [← OracleComp.evalWith_eq_interpret, ← hfst, ProbOracleComp.eval_run_interpret_eq_runWith]
  refine (congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_run_interpret_map
    (macChannelLogHandlerOn valid outLen record n)
    (fun request (u : Unit) => PMF.pure (oracle request, u))
    (fun q s => ProbComp.eval (macChannelSigningOracleOn valid oracle record n q s))
    (fun s => s) (fun _ => ()) (fun request queried' => by
      rw [ProbOracleComp.runWith_eq_run_interpret]
      unfold macChannelSigningOracleOn macChannelLogHandlerOn
      dsimp only [StateT.run]
      by_cases hv : valid n request.2 = true
      · simp only [hv, ↓reduceIte, Functor.map_map, OracleComp.interpret_map,
          ProbOracleComp.interpret_query]
        dsimp only [Functor.map, StateT.map]
        simp only [List.take_of_length_le (hlen request hv), ProbComp.eval_pure, pmf_norm]
      · simp only [Bool.eq_false_iff.mpr hv, Bool.false_eq_true, ↓reduceIte,
          OracleComp.interpret_pure, ProbComp.eval_pure]
        dsimp only [Pure.pure, StateT.pure]
        simp only [PMF.pure_map])
    prog queried)).trans ?_
  rw [PMF.map_comp]
  exact (congrArg (PMF.map · _) (funext fun _ => rfl : _ = id)).trans (PMF.map_id _)

/-- Against a deterministic guarded reply function, the MAC-to-PRF distinguisher accepts
exactly when the forger run with the corresponding signing oracle returns a valid fresh
message with the correct tag. The reply length bound makes truncation immaterial. -/
theorem eval_run_macToPrfOnDistinguisher
    {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ}
    (adversary : Forger) (n : ℕ) (tag : List Bool → List Bool)
    (hLength : ∀ msg, valid n msg = true → (tag msg).length ≤ outLen n) :
    ProbComp.eval ((macToPrfOnDistinguisher valid outLen adversary n []).run
      (fun req => pure (if valid n req.2 then tag req.2 else []))) =
      (ProbComp.eval (((adversary n []).runState
        (macChannelSigningOracleOn valid (fun req => tag req.2) Prod.snd n)).run [])).map
        (fun ((msg, reply), log) => valid n msg && !log.contains msg && (tag msg == reply)) := by
  simp only [macToPrfOnDistinguisher, ProbOracleComp.run_bind, ProbComp.eval_bind]
  let oracle (req : Unit × List Bool) := if valid n req.2 then tag req.2 else []
  have hOracleLength (req : Unit × List Bool) (hv : valid n req.2 = true) :
      (oracle req).length ≤ outLen n := by
    simpa only [oracle, hv, ↓reduceIte] using hLength req.2 hv
  have hSigning : macChannelSigningOracleOn valid oracle Prod.snd n =
      macChannelSigningOracleOn valid (fun req : Unit × List Bool => tag req.2) Prod.snd n := by
    funext req log
    by_cases hv : valid n req.2 = true <;> simp [macChannelSigningOracleOn, oracle, hv]
  have hRun := eval_run_macChannelLogHandlerOn Prod.snd n oracle hOracleLength (adversary n []) []
  change ProbComp.eval ((OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (macLogHandlerOn valid outLen n)) (adversary n []) |>.run []).run
      (fun req => pure (oracle req))) = _ at hRun
  rw [hSigning] at hRun
  rw [hRun, ← PMF.bind_pure_comp]
  congr 1
  funext out
  obtain ⟨⟨msg, reply⟩, log⟩ := out
  by_cases h : (valid n msg && !log.contains msg) = true
  · obtain ⟨hv, hf⟩ := Bool.and_eq_true_iff.mp h
    simp only [↓reduceIte, ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure,
      hv, List.take_of_length_le (hLength msg hv), ProbComp.eval_pure, hf, Bool.true_and,
      Function.comp_apply]
  · simp only [Function.comp_apply, Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte,
      ProbOracleComp.run_pure, ProbComp.eval_pure, Bool.false_and]

/-- Against `prfRealGameOn valid tagFamily`, `macToPrfOnDistinguisher valid outLen adversary`
has the exact output law of `macEufCmaGameOn valid tagFamily adversary`. -/
theorem eval_prfRealGameOn_macToPrfOnDistinguisher
    {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ}
    {tagFamily : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, valid key.length query = true →
      (tagFamily key query).length = outLen key.length)
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval
      (prfRealGameOn valid tagFamily (macToPrfOnDistinguisher valid outLen adversary) n) =
      ProbComp.eval (macEufCmaGameOn valid tagFamily adversary n) := by
  simp only [prfRealGameOn, macEufCmaGameOn, ProbComp.eval_bind, BitString.eval_sampleList]
  refine PMF.bind_congr_on_support _ _ _ fun sk hsk => ?_
  have hskLen := BitString.length_of_mem_support_uniformList hsk
  have hLength (msg : List Bool) (hv : valid n msg = true) :
      (tagFamily sk msg).length ≤ outLen n := by
    rw [← hskLen] at hv ⊢
    exact (hlen sk msg hv).le
  unfold macSigningOracleOn
  simpa only [prfOracleOn, ProbComp.eval_pure, ← PMF.bind_pure_comp, ProbOracleComp.runState,
    Function.comp_def] using
    eval_run_macToPrfOnDistinguisher adversary n (tagFamily sk) hLength

private theorem eval_macEufCmaGameOn_length_eq
    {inLen : ℕ → ℕ} {family : List Bool → List Bool → List Bool}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval (macEufCmaGameOn (fun m msg => msg.length == inLen m) family adversary n) =
      ProbComp.eval ((prfMACOver inLen hinLen family hpoly).eufCmaGame adversary n) := by
  simp only [macEufCmaGameOn, MACScheme.eufCmaGame, ProbComp.eval_bind, prfMACOver]
  refine PMF.bind_congr_on_support _ _ _ fun sk hsk => ?_
  have hskLen : sk.length = n := BitString.length_of_mem_support_uniformList
    (by rwa [BitString.eval_sampleList] at hsk)
  have horacle : macSigningOracleOn (fun m msg => msg.length == inLen m) family n sk =
      (prfMACOver inLen hinLen family hpoly).signingOracle n sk := by
    funext request queried
    simp only [macSigningOracleOn, macChannelSigningOracleOn, MACScheme.signingOracle,
      SignatureScheme.signingOracleOn, prfMACOver, prfOracle, hskLen, pure_bind, beq_iff_eq]
    split <;> rfl
  rw [horacle]
  refine PMF.bind_congr_on_support _ _ _ fun out _ => ?_
  by_cases hmsg : out.1.1.length == inLen n <;> simp [hskLen, hmsg]

/-- The PRF reduction and the EUF-CMA game for the scheduled MAC have the same real-game law
when the external PRF replies have width `outLen n`. -/
theorem eval_prfRealGame_macToPrfOnDistinguisher_over
    {inLen outLen : ℕ → ℕ} {family : List Bool → List Bool → List Bool}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = inLen key.length →
      (family key query).length = outLen key.length)
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval (prfRealGame inLen family
      (macToPrfOnDistinguisher (fun m msg => msg.length == inLen m) outLen adversary) n) =
      ProbComp.eval ((prfMACOver inLen hinLen family hpoly).eufCmaGame adversary n) := by
  rw [← eval_prfRealGameOn_length_eq,
    eval_prfRealGameOn_macToPrfOnDistinguisher
      (fun key query h => hlen key query (beq_iff_eq.mp h)),
    eval_macEufCmaGameOn_length_eq hinLen hpoly]

/-- Running `macToPrfDistinguisher adversary` in `prfRealGame id family` has the EUF-CMA law
for the length-preserving `prfMAC family`. -/
theorem eval_prfRealGame_macToPrfDistinguisher
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval (prfRealGame id family (macToPrfDistinguisher adversary) n) =
      ProbComp.eval ((prfMAC family hpoly).eufCmaGame adversary n) :=
  eval_prfRealGame_macToPrfOnDistinguisher_over (outLen := id)
    ComputableInPolyTime.id' hpoly hlen adversary n

private noncomputable def prfIdealLogOracleOn
    (valid : ℕ → List Bool → Bool) (outLen : ℕ → ℕ) (n : ℕ) (q : Unit × List Bool) :
    StateT (List (List Bool) × List (List Bool × List Bool)) PMF (List Bool) :=
  fun state =>
    ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
        (fun request s => (cachedRandomFunctionOracle (valid n) (outLen n) request.2 s).eval))
      ((macLogHandlerOn valid outLen n q).run state.1)).run state.2).map
        (fun result => (result.1.1, result.1.2, result.2))

private theorem prfIdealLogOracleOn_inv (valid : ℕ → List Bool → Bool) (outLen : ℕ → ℕ)
    (adversary : Forger) (n : ℕ) {result : List Bool × List Bool}
    {state : List (List Bool) × List (List Bool × List Bool)}
    (hmem : (result, state) ∈ ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
        (prfIdealLogOracleOn valid outLen n))
      (adversary n [])).run ([], [])).support) :
    ∀ entry ∈ state.2, entry.1 ∈ state.1 := by
  rw [← ProbOracleComp.runWith_eq_run_interpret] at hmem
  refine ProbOracleComp.runWith_invariant (prfIdealLogOracleOn valid outLen n)
    (fun s => ∀ entry ∈ s.2, entry.1 ∈ s.1)
    ?_ (adversary n []) ([], []) (by simp) result state hmem
  intro ⟨⟨⟩, msg⟩ ⟨queried, cache⟩ hstate _ ⟨queried', cache'⟩ hstep
  dsimp only [prfIdealLogOracleOn, macLogHandlerOn, macChannelLogHandlerOn, StateT.run] at hstep
  by_cases hv : valid n msg = true
  · simp only [hv, ↓reduceIte, Functor.map_map, OracleComp.interpret_map,
      ProbOracleComp.interpret_query] at hstep
    dsimp only [Functor.map, StateT.map, StateT.run] at hstep
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.mem_support_map_iff,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hstep
    obtain ⟨_, ⟨⟨v, nextCache⟩, hans, rfl⟩, hpair⟩ := hstep
    rcases Prod.mk.inj hpair with ⟨-, rfl, rfl⟩
    have htail : ∀ e ∈ cache, e.1 ∈ msg :: queried :=
      fun e he => List.mem_cons_of_mem _ (hstate e he)
    rcases cachedSamplerOracle_cache_of_mem_support hans with hnext | ⟨-, -, hnext⟩ <;>
      dsimp only at hnext ⊢ <;> rw [hnext]
    · exact htail
    · exact List.forall_mem_cons.mpr ⟨List.mem_cons_self, htail⟩
  · simp only [Bool.eq_false_iff.mpr hv, Bool.false_eq_true, ↓reduceIte,
      OracleComp.interpret_pure] at hstep
    dsimp only [Pure.pure, StateT.pure] at hstep
    simp only [PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
    rcases hstep with ⟨-, rfl, rfl⟩
    exact hstate

/-- In the domain-restricted ideal game, the final tag guess succeeds with probability at
most `1 / 2 ^ outLen n`. The fresh candidate message misses the reply cache. -/
theorem succProbability_prfIdealGameOn_macToPrfOnDistinguisher_le
    (valid : ℕ → List Bool → Bool) (outLen : ℕ → ℕ) (adversary : Forger) (n : ℕ) :
    Game.succProbability (ProbComp.eval (prfIdealGameOn valid outLen
      (macToPrfOnDistinguisher valid outLen adversary) n)) ≤
      (1 : ℝ≥0) / 2 ^ outLen n := by
  let post : (List Bool × List Bool) × List (List Bool) × List (List Bool × List Bool) →
      PMF Bool := fun ⟨(msg, tag), queried, cache⟩ =>
    if valid n msg && !queried.contains msg then
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
          (fun request s => (cachedRandomFunctionOracle (valid n) (outLen n) request.2 s).eval))
        ((· == tag) <$> (List.take (outLen n) <$> ProbOracleComp.query ((), msg)))).run cache).map
        Prod.fst
    else
      PMF.pure false
  have heval : ProbComp.eval
        (prfIdealGameOn valid outLen (macToPrfOnDistinguisher valid outLen adversary) n) =
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
          (prfIdealLogOracleOn valid outLen n))
        (adversary n [])).run ([], [])).bind post := by
    rw [prfIdealGameOn, ProbComp.eval_map, ProbOracleComp.eval_run_interpret]
    dsimp only [macToPrfOnDistinguisher, prfIdealLogOracleOn]
    simp only [OracleComp.interpret_bind, StateT.run_bind,
      ProbOracleComp.run_interpret_run_interpret, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨(msg, tag), queried, cache⟩ _ => ?_
    dsimp only [post]
    by_cases hcond : (valid n msg && !queried.contains msg) = true
    · simp only [hcond, ↓reduceIte]
    · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte,
        OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_map]
  have hpostLe : ∀ {out : List Bool × List Bool} {queried : List (List Bool)}
      {cache : List (List Bool × List Bool)},
      (∀ entry ∈ cache, entry.1 ∈ queried) →
      post (out, queried, cache) true ≤ (1 : ℝ≥0∞) / 2 ^ outLen n := by
    rintro ⟨msg, tag⟩ queried cache hinv
    dsimp only [post]
    by_cases hcond : (valid n msg && !queried.contains msg) = true
    · simp only [hcond, ↓reduceIte]
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      have hmiss : cache.lookup msg = none := by
        refine List.lookup_eq_none_iff.mpr fun e he => bne_iff_ne.mpr fun heq => ?_
        have hmemQ : msg ∈ queried := heq.symm ▸ hinv e he
        exact Bool.false_ne_true (hcond.2.symm.trans (List.contains_iff_mem.mpr hmemQ))
      simp only [Functor.map_map, OracleComp.interpret_map, StateT.run_map,
        ProbOracleComp.interpret_query, PMF.monad_map_eq_map, PMF.map_comp, Function.comp_def]
      unfold cachedRandomFunctionOracle cachedSamplerOracle
      simp only [hcond.1, ↓reduceIte, ProbComp.eval_memoize, BitString.eval_sampleList]
      dsimp only [StateT.run]
      rw [memoize, hmiss, BitString.uniformList]
      simp only [← PMF.bind_pure_comp, pmf_norm, List.length_ofFn, le_refl, List.take_of_length_le]
      refine (PMF.uniformOfFintype_bind_pure_apply_true_le (E := fun x => List.ofFn x == tag)
        fun a ha b hb => List.ofFn_injective
          ((beq_iff_eq.mp ha).trans (beq_iff_eq.mp hb).symm)).trans_eq ?_
      simp
    · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte, PMF.pure_apply,
        reduceCtorEq, zero_le]
  ennreal_to_nnreal [heval, Game.succProbability] using
    PMF.bind_apply_le_on_support (f := post) _ fun _ hmem =>
      hpostLe (prfIdealLogOracleOn_inv valid outLen adversary n hmem)

/-- The ideal-game tag guessing bound for length-preserving word PRFs. -/
theorem succProbability_prfIdealGame_macToPrfDistinguisher_le (adversary : Forger) (n : ℕ) :
    Game.succProbability (ProbComp.eval (prfIdealGame id id (macToPrfDistinguisher adversary) n)) ≤
      (1 : ℝ≥0) / 2 ^ n := by
  rw [← eval_prfIdealGameOn_length_eq]
  exact succProbability_prfIdealGameOn_macToPrfOnDistinguisher_le
    (fun m msg => msg.length == m) id adversary n

private theorem unique_tag_prfMACOver
    {family : List Bool → List Bool → List Bool}
    {inLen : ℕ → ℕ} (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits) :
    ∀ n sk, sk ∈ (ProbComp.eval ((prfMACOver inLen hinLen family hpoly).keyGen n)).support →
      ∀ msg, msg.length = inLen n → ∀ tag tag',
      (prfMACOver inLen hinLen family hpoly).verify sk msg tag = true →
      tag' ∈ (ProbComp.eval ((prfMACOver inLen hinLen family hpoly).sign sk msg)).support →
      tag' = tag := by
  intro n sk hsk msg hmsg tag tag' hver htag'
  dsimp [prfMACOver] at hsk hver htag'
  rw [BitString.eval_sampleList] at hsk
  have hskLen : sk.length = n := BitString.length_of_mem_support_uniformList hsk
  simp only [Bool.and_eq_true, beq_iff_eq] at hver
  simp only [PMF.mem_support_pure_iff, prfOracle, hskLen, hmsg, ↓reduceIte] at htag'
  exact htag'.trans hver.2

/-- Because `prfMAC` is deterministic with a unique valid tag per `(sk, msg)`, its strong
fresh-pair `sufCmaGame` distribution is identical to its fresh-message `eufCmaGame`
distribution. -/
theorem eval_sufCmaGame_prfMAC
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval ((prfMAC family hpoly).sufCmaGame adversary n) =
      ProbComp.eval ((prfMAC family hpoly).eufCmaGame adversary n) :=
  (prfMAC family hpoly).eval_sufCmaGame_eq_eufCmaGame_of_unique_tag
    (unique_tag_prfMACOver (inLen := id) ComputableInPolyTime.id' hpoly) adversary n

/-- For `prfMAC`, strong unforgeability (`SUFCMA`) and fresh-message unforgeability (`EUFCMA`)
coincide. -/
theorem sufCma_prfMAC_iff_eufCma
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits) :
    (prfMAC family hpoly).SUFCMA ↔ (prfMAC family hpoly).EUFCMA :=
  (prfMAC family hpoly).sufCma_iff_eufCma_of_unique_tag
    (unique_tag_prfMACOver (inLen := id) ComputableInPolyTime.id' hpoly)

/-- Because `prfMAC` is deterministic with a unique valid tag per `(sk, msg)`, its strong
one-time fresh-pair `sufOneTimeGame` distribution is identical to its one-time fresh-message
`eufOneTimeGame` distribution. -/
theorem eval_sufOneTimeGame_prfMAC
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval ((prfMAC family hpoly).sufOneTimeGame adversary n) =
      ProbComp.eval ((prfMAC family hpoly).eufOneTimeGame adversary n) :=
  (prfMAC family hpoly).eval_sufOneTimeGame_eq_eufOneTimeGame_of_unique_tag
    (unique_tag_prfMACOver (inLen := id) ComputableInPolyTime.id' hpoly) adversary n

/-- For `prfMAC`, strong one-time unforgeability (`OneTimeSUFCMA`) and fresh-message one-time
unforgeability (`OneTimeEUFCMA`) coincide. -/
theorem oneTimeSUFCMA_prfMAC_iff_oneTimeEUFCMA
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits) :
    (prfMAC family hpoly).OneTimeSUFCMA ↔ (prfMAC family hpoly).OneTimeEUFCMA :=
  (prfMAC family hpoly).oneTimeSUFCMA_iff_oneTimeEUFCMA_of_unique_tag
    (unique_tag_prfMACOver (inLen := id) ComputableInPolyTime.id' hpoly)

/-- Running `macToPrfDistinguisher adversary` in `prfRealGame id family` produces the exact same
Boolean distribution as the strong SUF-CMA experiment for `prfMAC family`. -/
theorem eval_prfRealGame_macToPrfDistinguisher_eq_sufCmaGame
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval (prfRealGame id family (macToPrfDistinguisher adversary) n) =
      ProbComp.eval ((prfMAC family hpoly).sufCmaGame adversary n) := by
  rw [eval_sufCmaGame_prfMAC hpoly adversary n]
  exact eval_prfRealGame_macToPrfDistinguisher hpoly hlen adversary n

/-- For a deterministic tag family on `valid n`, fresh-message forgery success is at most
the reduction's PRF advantage plus the reciprocal of the tag-space size. -/
theorem succProbability_macEufCmaGameOn_le
    {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ}
    {tagFamily : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, valid key.length query = true →
      (tagFamily key query).length = outLen key.length)
    (adversary : Forger) (n : ℕ) :
    let reduction := macToPrfOnDistinguisher valid outLen adversary
    Game.succProbability (ProbComp.eval (macEufCmaGameOn valid tagFamily adversary n)) ≤
      Game.advantage (ProbComp.eval (prfRealGameOn valid tagFamily reduction n))
        (ProbComp.eval (prfIdealGameOn valid outLen reduction n)) + (1 : ℝ≥0) / 2 ^ outLen n := by
  intro reduction
  rw [← eval_prfRealGameOn_macToPrfOnDistinguisher hlen adversary n, ← Game.advantage_pure_false]
  refine (Game.advantage_triangle _ _ _).trans (add_le_add le_rfl ?_)
  simpa only [Game.advantage_pure_false] using
    succProbability_prfIdealGameOn_macToPrfOnDistinguisher_le valid outLen adversary n

/-- Scheduled word-model step of [BonehShoup2023], v0.6, Theorem 6.2, printed p. 224.
The fresh-pair forgery probability is bounded by the PRF advantage plus the reciprocal
of the tag-space size. The reduction's query count is certified by
`isQueryBounded_macToPrfOnDistinguisher`. -/
theorem succProbability_sufCmaGame_prfMACOver_le
    {inLen outLen : ℕ → ℕ} {family : List Bool → List Bool → List Bool}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = inLen key.length →
      (family key query).length = outLen key.length)
    (adversary : Forger) (n : ℕ) :
    let reduction := macToPrfOnDistinguisher (fun m msg => msg.length == inLen m) outLen adversary
    Game.succProbability
        (ProbComp.eval ((prfMACOver inLen hinLen family hpoly).sufCmaGame adversary n)) ≤
      Game.advantage (ProbComp.eval (prfRealGame inLen family reduction n))
        (ProbComp.eval (prfIdealGame inLen outLen reduction n)) + (1 : ℝ≥0) / 2 ^ outLen n := by
  intro reduction
  rw [(prfMACOver inLen hinLen family hpoly).eval_sufCmaGame_eq_eufCmaGame_of_unique_tag
      (unique_tag_prfMACOver hinLen hpoly) adversary n,
    ← eval_macEufCmaGameOn_length_eq hinLen hpoly,
    ← eval_prfRealGameOn_length_eq, ← eval_prfIdealGameOn_length_eq]
  exact succProbability_macEufCmaGameOn_le
    (fun key query h => hlen key query (beq_iff_eq.mp h)) adversary n

/-- Step of `succProbability_sufCmaGame_prfMAC_le`, the bound of
[Boneh and Shoup, Theorem 6.2][BonehShoup2023], not the cited result: its fresh-message form. For
every adaptive MAC forger `adversary` and every security parameter `n`, the EUF-CMA forgery
probability against `prfMAC family` is at most the PRF distinguishing advantage of
`macToPrfDistinguisher adversary` plus `1 / 2 ^ n`. -/
theorem succProbability_eufCmaGame_prfMAC_le
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : Forger) (n : ℕ) :
    Game.succProbability (ProbComp.eval ((prfMAC family hpoly).eufCmaGame adversary n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame id family (macToPrfDistinguisher adversary) n))
        (ProbComp.eval (prfIdealGame id id (macToPrfDistinguisher adversary) n)) +
      (1 : ℝ≥0) / 2 ^ n := by
  rw [← eval_sufCmaGame_prfMAC hpoly adversary n]
  exact succProbability_sufCmaGame_prfMACOver_le (outLen := id)
    ComputableInPolyTime.id' hpoly hlen adversary n

/-- **Quantitative PRF-to-SUF-CMA forgery bound** [Boneh and Shoup, Theorem 6.2][BonehShoup2023]:
for every adaptive MAC forger `adversary` and every security parameter `n`, the strong SUF-CMA
forgery probability against `prfMAC family` is at most the PRF distinguishing advantage of
`macToPrfDistinguisher adversary` plus `1 / 2 ^ n`. -/
theorem succProbability_sufCmaGame_prfMAC_le
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : Forger) (n : ℕ) :
    Game.succProbability (ProbComp.eval ((prfMAC family hpoly).sufCmaGame adversary n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame id family (macToPrfDistinguisher adversary) n))
        (ProbComp.eval (prfIdealGame id id (macToPrfDistinguisher adversary) n)) +
      (1 : ℝ≥0) / 2 ^ n :=
  succProbability_sufCmaGame_prfMACOver_le (outLen := id)
    ComputableInPolyTime.id' hpoly hlen adversary n

/-- Scheduled word-model step of the PRF-to-MAC implication in [BonehShoup2023], v0.6,
Theorem 6.2, printed p. 224. Uniform keys have width `n`, messages and tags have widths
`inLen n` and `outLen n`, and the reciprocal of the tag-space size is negligible.
Deterministic tagging equates the fresh-pair and fresh-message games. -/
theorem PseudorandomFunctionOver.sufCma_prfMACOver
    {inLen outLen : ℕ → ℕ} {family : List Bool → List Bool → List Bool}
    (hprf : PseudorandomFunctionOver inLen outLen family)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (htag : Negligible (fun n => (1 : ℝ≥0) / 2 ^ outLen n)) :
    (prfMACOver inLen hinLen family hprf.polyTime).SUFCMA := by
  apply MACScheme.SUFCMA.of_negligible
  intro adversary hadversary
  let reduction := macToPrfOnDistinguisher (fun m msg => msg.length == inLen m) outLen adversary
  have hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.length == inLen p.1)
      (encProd encUnary encBits) encBool := by realize_ppt
  have hdist := hprf.secure reduction
    (isOraclePPT_macToPrfOnDistinguisher hvalid (hprf.outLen_polyTime hinLen) hadversary)
  exact negligible_of_le (hdist.add htag) fun n =>
    succProbability_sufCmaGame_prfMACOver_le hinLen hprf.polyTime hprf.length_eq adversary n

/-- Step of `PseudorandomFunction.sufCma_prfMAC` ([Boneh and Shoup, Theorem 6.2][BonehShoup2023]),
not the cited result: every uniform `PseudorandomFunction` yields an `EUFCMA`-secure `MACScheme`,
the fresh-message form of the theorem's conclusion. -/
theorem PseudorandomFunction.eufCma_prfMAC
    {family : List Bool → List Bool → List Bool}
    (hprf : PseudorandomFunction family) :
    (prfMAC family hprf.polyTime).EUFCMA :=
  (hprf.sufCma_prfMACOver ComputableInPolyTime.id' (by negligible)).eufCma

/-- **PRF-to-SUF-CMA security theorem** [Boneh and Shoup, Theorem 6.2][BonehShoup2023]:
every uniform `PseudorandomFunction` yields a strongly unforgeable (`SUFCMA`) `MACScheme`. -/
theorem PseudorandomFunction.sufCma_prfMAC
    {family : List Bool → List Bool → List Bool}
    (hprf : PseudorandomFunction family) :
    (prfMAC family hprf.polyTime).SUFCMA :=
  hprf.sufCma_prfMACOver ComputableInPolyTime.id' (by negligible)

/-- Every uniform `PseudorandomFunction` also yields a `OneTimeEUFCMA`-secure `MACScheme`. -/
theorem PseudorandomFunction.oneTimeEUFCMA_prfMAC
    {family : List Bool → List Bool → List Bool}
    (hprf : PseudorandomFunction family) :
    (prfMAC family hprf.polyTime).OneTimeEUFCMA :=
  hprf.eufCma_prfMAC.oneTimeEUFCMA

/-- Every uniform `PseudorandomFunction` also yields a strongly one-time unforgeable
(`OneTimeSUFCMA`) `MACScheme`. -/
theorem PseudorandomFunction.oneTimeSUFCMA_prfMAC
    {family : List Bool → List Bool → List Bool}
    (hprf : PseudorandomFunction family) :
    (prfMAC family hprf.polyTime).OneTimeSUFCMA :=
  hprf.sufCma_prfMAC.oneTimeSUFCMA

/-! ### Nonce-based message authentication codes (`NonceMACScheme`, Boneh–Shoup Section 7.5) -/

/-- A message paired with a nonce, the authenticated input of a nonce-based MAC. -/
@[ext] structure NonceMessage where
  /-- Authenticated message bit word. -/
  msg : List Bool
  /-- Nonce bit word paired with `msg`. -/
  nonce : List Bool
  deriving DecidableEq

/-- Multi-tape encoding of `NonceMessage` as the framed pair `(msg, nonce)`: the message word is
framed and the nonce word is not. -/
enc_structure encNonceMessage : NonceMessage where
  msg : encBits, nonce : encBits

/-- A nonce-tagged message `((msg, nonce), tag)`: the output of a nonce-based MAC forger and an
entry of the signing oracle's log. -/
@[ext] structure NonceTaggedMessage extends NonceMessage where
  /-- Authentication tag bit word for `(msg, nonce)`. -/
  tag : List Bool
  deriving DecidableEq

/-- Multi-tape encoding of `NonceTaggedMessage` as `((msg, nonce), tag)`: `toNonceMessage`
(`(msg, nonce)`, with `msg` framed inside it) is framed, followed by the tag word. -/
enc_structure encNonceTaggedMessage : NonceTaggedMessage where
  toNonceMessage : encNonceMessage, tag : encBits

/-- An adaptive nonce-based MAC forger receives a unary security parameter and an auxiliary word,
queries a nonce-respecting tagging oracle on encoded `(message, nonce)` pairs
(`encProd encBits encBits (msg, nonce)`), and outputs a candidate `NonceTaggedMessage`
([Boneh and Shoup, Section 7.5, Attack Game 7.4][BonehShoup2023]). -/
abbrev NonceMACForger :=
  ℕ → List Bool → FunctionOracleComp Unit NonceTaggedMessage

/-- A uniform symmetric nonce-based message authentication code (`NonceMACScheme`) on `msgLen n`-bit
messages and `nonceLen n`-bit nonces at security parameter `n` (both defaulting to `n`), with plain
polynomial-time length schedules, strict polynomial-time key generation and tag generation,
deterministic polynomial-time verification, and perfect completeness on supported keys,
`msgLen n`-bit messages, `nonceLen n`-bit nonces, and tags
([Boneh and Shoup, Section 7.5, Attack Game 7.4][BonehShoup2023]). -/
structure NonceMACScheme where
  /-- Message length authenticated at unary security parameter `n` (defaults to `n`). -/
  msgLen : ℕ → ℕ := fun n => n
  /-- The message-length schedule is computable in plain polynomial time in unary. -/
  msgLen_polyTime : ComputableInPolyTime msgLen encUnary encUnary := by
    exact ComputableInPolyTime.id'
  /-- Nonce length required at unary security parameter `n` (defaults to `n`). -/
  nonceLen : ℕ → ℕ := fun n => n
  /-- The nonce-length schedule is computable in plain polynomial time in unary. -/
  nonceLen_polyTime : ComputableInPolyTime nonceLen encUnary encUnary := by
    exact ComputableInPolyTime.id'
  /-- Sample a secret MAC key `sk` at unary security parameter `n`. -/
  keyGen : ℕ → ProbComp (List Bool)
  /-- Compute a MAC tag on message `msg` and nonce `nonce` using the secret key `sk`. -/
  sign : List Bool → List Bool → List Bool → ProbComp (List Bool)
  /-- Deterministically verify a candidate `tag` on `(msg, nonce)` under secret key `sk`. -/
  verify : List Bool → List Bool → List Bool → List Bool → Bool
  /-- Key generation is uniformly strict PPT in the unary security parameter. -/
  keyGen_ppt : IsPPTOn encUnary encBits keyGen
  /-- Tag generation is uniformly strict PPT in the encoded `(sk, msg, nonce)`. -/
  sign_ppt : IsPPTOn encBitsTriple encBits (fun p => sign p.1 p.2.1 p.2.2)
  /-- Verification is computable in plain polynomial time on `(sk, msg, nonce, tag)`. -/
  verify_polyTime : ComputableInPolyTime
    (fun p : List Bool × List Bool × List Bool × List Bool => verify p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encProd encBits encBitsTriple) encBool
  /-- Every tag produced by `sign` on a `msgLen n`-bit message and `nonceLen n`-bit nonce under a
  supported secret key at security parameter `n` is accepted by `verify`. -/
  verify_sign : ∀ n sk, sk ∈ (ProbComp.eval (keyGen n)).support →
    ∀ msg, msg.length = msgLen n →
    ∀ nonce, nonce.length = nonceLen n →
    ∀ tag, tag ∈ (ProbComp.eval (sign sk msg nonce)).support →
    verify sk msg nonce tag = true

namespace NonceMACScheme

attribute [program_certificate]
  msgLen_polyTime nonceLen_polyTime keyGen_ppt sign_ppt verify_polyTime

/-- Composing `M.msgLen` with a plain polynomial-time unary parameter function is plain
polynomial-time. -/
@[program_certificate]
theorem computableInPolyTime_msgLen_comp (M : NonceMACScheme) {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun a => M.msgLen (n a)) encIn encUnary :=
  M.msgLen_polyTime.comp hn

/-- Composing `M.nonceLen` with a plain polynomial-time unary parameter function is plain
polynomial-time. -/
@[program_certificate]
theorem computableInPolyTime_nonceLen_comp (M : NonceMACScheme) {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun a => M.nonceLen (n a)) encIn encUnary :=
  M.nonceLen_polyTime.comp hn

/-- Composing `M.keyGen` with a plain polynomial-time unary parameter function is strict PPT. -/
@[program_certificate]
theorem isPPTOn_keyGen_comp (M : NonceMACScheme) {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary) :
    IsPPTOn encIn encBits (fun a => M.keyGen (n a)) :=
  M.keyGen_ppt.preprocess hn

/-- Composing `M.sign` with plain polynomial-time key, message, and nonce selectors is strict
PPT. -/
@[program_certificate]
theorem isPPTOn_sign_comp (M : NonceMACScheme) {γ : Type} {encIn : γ ↪ List Bool}
    {sk msg nonce : γ → List Bool}
    (hsk : ComputableInPolyTime sk encIn encBits)
    (hmsg : ComputableInPolyTime msg encIn encBits)
    (hnonce : ComputableInPolyTime nonce encIn encBits) :
    IsPPTOn encIn encBits (fun a => M.sign (sk a) (msg a) (nonce a)) :=
  M.sign_ppt.preprocess (hsk.prod (hmsg.prod hnonce))

/-- Composing `M.verify` with plain polynomial-time key, message, nonce, and tag selectors is plain
polynomial-time. -/
@[program_certificate]
theorem computableInPolyTime_verify_comp (M : NonceMACScheme)
    {γ : Type} {encIn : γ ↪ List Bool} {sk msg nonce tag : γ → List Bool}
    (hsk : ComputableInPolyTime sk encIn encBits)
    (hmsg : ComputableInPolyTime msg encIn encBits)
    (hnonce : ComputableInPolyTime nonce encIn encBits)
    (htag : ComputableInPolyTime tag encIn encBits) :
    ComputableInPolyTime
      (fun a => M.verify (sk a) (msg a) (nonce a) (tag a)) encIn encBool :=
  M.verify_polyTime.comp (hsk.prod (hmsg.prod (hnonce.prod htag)))

/-- Tags have polynomially bounded length: some plain polynomial-time `bound n ℓ` bounds every tag
on an `ℓ`-bit message under a `M.nonceLen n`-bit nonce and a key sampled at parameter `n`. -/
theorem exists_sign_length_bound (M : NonceMACScheme) :
    ∃ bound : ℕ → ℕ → ℕ,
      ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2) (encProd encUnary encUnary) encUnary ∧
      ∀ n, ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support, ∀ msg nonce,
        nonce.length = M.nonceLen n → ∀ tag ∈ (ProbComp.eval (M.sign sk msg nonce)).support,
          tag.length ≤ bound n msg.length := by
  obtain ⟨ck, dk, hlenk⟩ := M.keyGen_ppt.length_le
  obtain ⟨cs, ds, hlens⟩ := M.sign_ppt.length_le
  have := M.nonceLen_polyTime
  refine ⟨fun n ℓ => cs * (2 * (ck * (n + 1) ^ dk) + 2 * ℓ + M.nonceLen n + 4) ^ ds,
    by fun_prop, fun n sk hsk msg nonce hnonceLen tag htag => ?_⟩
  have hkeyLen := hlenk n sk hsk
  have htagLen := hlens (sk, msg, nonce) tag htag
  simp only [encUnary_apply, List.length_replicate, length_encProd,
    encBits_apply] at hkeyLen htagLen
  exact htagLen.trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by lia) ds))

/-- Stateful nonce-based MAC tagging oracle at parameter `n` that decodes `(msg, nonce)` from the
framed query word `request.2`, tags `(msg, nonce)` under `sk` when `msg` has `M.msgLen n` bits and
`nonce` has `M.nonceLen n` bits, and prepends the returned `NonceTaggedMessage` entry to the
transcript ([Boneh and Shoup, Section 7.5, Attack Game 7.4][BonehShoup2023]). It answers any other
request with the empty word, without tagging or recording it, so queries lie in the message and
nonce spaces. -/
noncomputable def signingPairOracle (M : NonceMACScheme) (n : ℕ) (sk : List Bool)
    (request : Unit × List Bool) :
    StateT (List NonceTaggedMessage) ProbComp (List Bool) :=
  fun queriedTriples =>
    let msg := undelimit request.2
    let nonce := dropDelimited request.2
    if (msg.length == M.msgLen n) && (nonce.length == M.nonceLen n) then do
      let tag ← M.sign sk msg nonce
      return (tag, ⟨⟨msg, nonce⟩, tag⟩ :: queriedTriples)
    else
      return ([], queriedTriples)

/-- The strong nonce-based MAC SUF-CMA experiment
([Boneh and Shoup, Section 7.5, Attack Game 7.4][BonehShoup2023]): sample `sk ← M.keyGen n`, run
the adaptive forger on `(n, [])` with oracle access to `M.signingPairOracle n sk`, and accept when:
1. the candidate message has length `M.msgLen n` and the candidate nonce has length `M.nonceLen n`,
2. all nonces queried during the signing phase are pairwise distinct
   (`decide (out.2.map (·.nonce)).Nodup`),
3. the candidate `NonceTaggedMessage` was never returned by the tagging oracle
   (`!out.2.contains out.1`), and
4. `M.verify sk cand.msg cand.nonce cand.tag = true`. -/
noncomputable def sufCmaGame (M : NonceMACScheme) (adversary : NonceMACForger) (n : ℕ) :
    ProbComp Bool := do
  let sk ← M.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (M.signingPairOracle n sk)) (adversary n [])).run []
  let cand := out.1
  return (cand.msg.length == M.msgLen n) && (cand.nonce.length == M.nonceLen n) &&
    decide (out.2.map (·.nonce)).Nodup && !out.2.contains cand &&
    M.verify sk cand.msg cand.nonce cand.tag

/-- The fresh-message nonce-based MAC EUF-CMA experiment: identical to `sufCmaGame` except that the
candidate message `cand.msg` must never have been queried during the signing phase
(`!(out.2.map (·.msg)).contains cand.msg`). -/
noncomputable def eufCmaGame (M : NonceMACScheme) (adversary : NonceMACForger) (n : ℕ) :
    ProbComp Bool := do
  let sk ← M.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (M.signingPairOracle n sk)) (adversary n [])).run []
  let cand := out.1
  return (cand.msg.length == M.msgLen n) && (cand.nonce.length == M.nonceLen n) &&
    decide (out.2.map (·.nonce)).Nodup &&
    !(out.2.map (·.msg)).contains cand.msg &&
    M.verify sk cand.msg cand.nonce cand.tag

/-- Running an oracle-PPT nonce-MAC forger against `signingPairOracle` is uniformly strict PPT in
the unary security parameter and secret key. -/
@[program_certificate]
theorem isPPTOn_run_signingPairOracle (M : NonceMACScheme) {adversary : NonceMACForger}
    (hadversary : IsOraclePPT encNonceTaggedMessage adversary) :
    IsPPTOn (encProd encUnary encBits)
      (encProd encNonceTaggedMessage (encList encNonceTaggedMessage))
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (M.signingPairOracle caller.1 caller.2)) (adversary caller.1 [])).run []) := by
  obtain ⟨c, d, hlen⟩ := M.sign_ppt.length_le
  apply hadversary.on.run_interpret_preprocess_of_cons_le (operationEncoding := encFinEnum Unit)
    (prepare := fun caller : ℕ × List Bool => (caller.1, ([] : List Bool)))
    (initial := fun _ => ([] : List NonceTaggedMessage))
    (entryBound := fun caller query =>
      4 * query.length + c * (2 * caller.2.length + query.length + 3) ^ d + 3)
    (by realize_ppt) (by realize_ppt [signingPairOracle]) (by realize_ppt) (by growth_poly)
  intro caller request queriedTriples result hresult
  dsimp only [signingPairOracle] at hresult
  split_ifs at hresult
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hresult
    obtain ⟨tag, htag, rfl⟩ := hresult
    have htagLen := hlen (caller.2, undelimit request.2, dropDelimited request.2) tag htag
    simp only [encBits_apply, length_encProd] at htagLen
    have hframe := length_undelimit_add_dropDelimited_le request.2
    have htag_le : tag.length ≤ c * (2 * caller.2.length + request.2.length + 3) ^ d :=
      htagLen.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d))
    exact Or.inr ⟨_, rfl, by enc_len [encNonceTaggedMessage_apply, encNonceMessage_apply]⟩
  · exact Or.inl (congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp hresult))

/-- Run the complete nonce-based MAC SUF-CMA experiment on its unary security parameter for any
oracle-PPT forger. -/
@[program_certificate]
theorem isPPTOn_sufCmaGame (M : NonceMACScheme) {adversary : NonceMACForger}
    (hadversary : IsOraclePPT encNonceTaggedMessage adversary) :
    IsPPTOn encUnary encBool (M.sufCmaGame adversary) := by
  have _ := M.isPPTOn_run_signingPairOracle hadversary
  realize_ppt [sufCmaGame]

/-- The nonce-based MAC SUF-CMA experiment is uniformly strict PPT, independently of unused
auxiliary input. -/
@[program_certificate]
theorem isPPT_sufCmaGame (M : NonceMACScheme) {adversary : NonceMACForger}
    (hadversary : IsOraclePPT encNonceTaggedMessage adversary) :
    IsPPT encBool (fun n _ => M.sufCmaGame adversary n) :=
  ((M.isPPTOn_sufCmaGame hadversary).preprocess (by realize_ppt)).isPPT

/-- Run the complete nonce-based MAC EUF-CMA experiment on its unary security parameter for any
oracle-PPT forger. -/
@[program_certificate]
theorem isPPTOn_eufCmaGame (M : NonceMACScheme) {adversary : NonceMACForger}
    (hadversary : IsOraclePPT encNonceTaggedMessage adversary) :
    IsPPTOn encUnary encBool (M.eufCmaGame adversary) := by
  have _ := M.isPPTOn_run_signingPairOracle hadversary
  realize_ppt [eufCmaGame]

/-- The nonce-based MAC EUF-CMA experiment is uniformly strict PPT, independently of unused
auxiliary input. -/
@[program_certificate]
theorem isPPT_eufCmaGame (M : NonceMACScheme) {adversary : NonceMACForger}
    (hadversary : IsOraclePPT encNonceTaggedMessage adversary) :
    IsPPT encBool (fun n _ => M.eufCmaGame adversary n) :=
  ((M.isPPTOn_eufCmaGame hadversary).preprocess (by realize_ppt)).isPPT

/-- Strong existential unforgeability under nonce-respecting adaptive chosen-message attack
(`SUFCMA`) for a `NonceMACScheme` against uniform strict oracle-PPT adversaries
([Boneh and Shoup, Section 7.5, Attack Game 7.4][BonehShoup2023]). A run that repeats a nonce
loses, as the source forbids repeated nonces. As in the source, tagging queries and the forgery lie
in the spaces of `msgLen n`-bit messages and `nonceLen n`-bit nonces: the oracle answers any other
query with the empty word, without tagging or recording it. -/
def SUFCMA (M : NonceMACScheme) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (M.sufCmaGame adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT encNonceTaggedMessage)

/-- Strong nonce-based unforgeability gives negligible SUF-CMA forgery probability for every
oracle-PPT forger. -/
theorem SUFCMA.negligible {M : NonceMACScheme} (h : M.SUFCMA)
    (adversary : NonceMACForger)
    (hadversary : IsOraclePPT encNonceTaggedMessage adversary) :
    Negligible (fun n => Game.succProbability (ProbComp.eval (M.sufCmaGame adversary n))) :=
  Game.Indistinguishable.negligible_succProbability h adversary hadversary

/-- Establish nonce-based SUF-CMA security by bounding every oracle-PPT forger's success
probability. -/
theorem SUFCMA.of_negligible {M : NonceMACScheme}
    (h : ∀ adversary, IsOraclePPT encNonceTaggedMessage adversary →
      Negligible (fun n => Game.succProbability (ProbComp.eval (M.sufCmaGame adversary n)))) :
    M.SUFCMA :=
  Game.Indistinguishable.of_negligible_succProbability h

/-- Fresh-message existential unforgeability under nonce-respecting adaptive chosen-message attack
(`EUFCMA`) for a `NonceMACScheme` against uniform strict oracle-PPT adversaries: [BonehShoup2023],
Attack Game 7.4 and Definition 7.6 (p. 274), with one difference. A forgery counts only on a
message that was never queried, where the source accepts any new triple `(m, t, N)` (`SUFCMA`). As
in the source, tagging queries and the forgery lie in the spaces of `msgLen n`-bit messages and
`nonceLen n`-bit nonces: the oracle answers any other query with the empty word, without tagging or
recording it. The notion is therefore weaker than the source's, which implies it (`SUFCMA.eufCma`).
A run that repeats a nonce loses, as the source forbids repeated nonces. -/
def EUFCMA (M : NonceMACScheme) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (M.eufCmaGame adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT encNonceTaggedMessage)

/-- Nonce-based EUF-CMA security gives negligible forgery probability for every oracle-PPT
forger. -/
theorem EUFCMA.negligible {M : NonceMACScheme} (h : M.EUFCMA)
    (adversary : NonceMACForger)
    (hadversary : IsOraclePPT encNonceTaggedMessage adversary) :
    Negligible (fun n => Game.succProbability (ProbComp.eval (M.eufCmaGame adversary n))) :=
  Game.Indistinguishable.negligible_succProbability h adversary hadversary

/-- Establish nonce-based EUF-CMA security by bounding every oracle-PPT forger's success
probability. -/
theorem EUFCMA.of_negligible {M : NonceMACScheme}
    (h : ∀ adversary, IsOraclePPT encNonceTaggedMessage adversary →
      Negligible (fun n => Game.succProbability (ProbComp.eval (M.eufCmaGame adversary n)))) :
    M.EUFCMA :=
  Game.Indistinguishable.of_negligible_succProbability h

/-- **Quantitative EUF-CMA vs. SUF-CMA bound for `NonceMACScheme`**: for every `NonceMACScheme`,
adaptive forger, and security parameter `n`, the fresh-message `eufCmaGame` forgery probability is
at most the strong fresh-triple `sufCmaGame` forgery probability. -/
theorem succProbability_eufCmaGame_le_sufCmaGame (M : NonceMACScheme)
    (adversary : NonceMACForger) (n : ℕ) :
    Game.succProbability (ProbComp.eval (M.eufCmaGame adversary n)) ≤
      Game.succProbability (ProbComp.eval (M.sufCmaGame adversary n)) := by
  simp only [eufCmaGame, sufCmaGame, ProbComp.eval_bind, ProbComp.eval_pure]
  refine Game.succProbability_bind_mono_on_support _ fun sk _ =>
    Game.succProbability_bind_mono_on_support _ fun ⟨cand, tr⟩ _ => ?_
  cases h : tr.contains cand
  · cases (tr.map (·.msg)).contains cand.msg <;> simp [Game.succProbability]
  · have hmsg : (tr.map (·.msg)).contains cand.msg = true :=
      List.contains_iff_mem.mpr (List.mem_map_of_mem (List.contains_iff_mem.mp h))
    rw [hmsg]

/-- Strong unforgeability (`SUFCMA`) implies fresh-message unforgeability (`EUFCMA`) for every
`NonceMACScheme`. -/
theorem SUFCMA.eufCma {M : NonceMACScheme} (h : M.SUFCMA) : M.EUFCMA :=
  h.of_succProbability_le fun adversary _ => M.succProbability_eufCmaGame_le_sufCmaGame adversary

private theorem mem_support_signingPairOracle (M : NonceMACScheme) (n : ℕ) (sk : List Bool)
    (prog : FunctionOracleComp Unit NonceTaggedMessage)
    (result : NonceTaggedMessage)
    (queriedTriples : List NonceTaggedMessage)
    (hmem : (result, queriedTriples) ∈ (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (M.signingPairOracle n sk)) prog).run [])).support) :
    ∀ entry ∈ queriedTriples,
      entry.tag ∈ (ProbComp.eval (M.sign sk entry.msg entry.nonce)).support := by
  rw [ProbOracleComp.eval_run_interpret_eq_runWith] at hmem
  refine ProbOracleComp.runWith_invariant
    (fun q s => ProbComp.eval (M.signingPairOracle n sk q s))
    (fun s => ∀ entry ∈ s,
      entry.tag ∈ (ProbComp.eval (M.sign sk entry.msg entry.nonce)).support)
    ?_ prog [] (by simp) result queriedTriples hmem
  intro ⟨⟨⟩, raw⟩ s hs a s' hstep entry hentry
  dsimp only [signingPairOracle] at hstep
  split_ifs at hstep
  swap
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
    exact hs entry (hstep.2 ▸ hentry)
  simp only [ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hstep
  obtain ⟨tag, htag, ⟨⟩⟩ := hstep
  exact (List.mem_cons.mp hentry).elim (· ▸ htag) (hs entry)

/-- For any `NonceMACScheme` whose valid tags on `M.msgLen n`-bit messages and `M.nonceLen n`-bit
nonces under supported secret keys agree with every tag in the support of `M.sign`, strong
triple-freshness (`!out.2.contains out.1`) in `sufCmaGame` is identical to `NonceMessage`
freshness (`!(out.2.map (·.toNonceMessage)).contains out.1.toNonceMessage`). -/
theorem eval_sufCmaGame_eq_freshPair_of_unique_tag (M : NonceMACScheme)
    (huniq : ∀ n sk, sk ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = M.msgLen n →
      ∀ nonce, nonce.length = M.nonceLen n → ∀ tag tag',
      M.verify sk msg nonce tag = true →
      tag' ∈ (ProbComp.eval (M.sign sk msg nonce)).support → tag' = tag)
    (adversary : NonceMACForger) (n : ℕ) :
    ProbComp.eval (M.sufCmaGame adversary n) =
      ProbComp.eval (do
        let sk ← M.keyGen n
        let out ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (M.signingPairOracle n sk)) (adversary n [])).run []
        let cand := out.1
        return (cand.msg.length == M.msgLen n) && (cand.nonce.length == M.nonceLen n) &&
          decide (out.2.map (·.nonce)).Nodup &&
          !(out.2.map (·.toNonceMessage)).contains cand.toNonceMessage &&
          M.verify sk cand.msg cand.nonce cand.tag) := by
  simp only [sufCmaGame, ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_congr_on_support _ _ _ fun sk hsk => ?_
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨⟨msg, nonce⟩, tag⟩, queriedTriples⟩ hout => ?_
  have hinv := M.mem_support_signingPairOracle n sk (adversary n [])
    ⟨⟨msg, nonce⟩, tag⟩ queriedTriples hout
  congr 1
  cases hpre : ((msg.length == M.msgLen n) && (nonce.length == M.nonceLen n) &&
      decide (queriedTriples.map (·.nonce)).Nodup)
  · simp
  · cases hver : M.verify sk msg nonce tag
    · simp
    · simp only [Bool.and_eq_true, beq_iff_eq] at hpre
      have hmem_iff : (⟨⟨msg, nonce⟩, tag⟩ : NonceTaggedMessage) ∈ queriedTriples ↔
          ⟨msg, nonce⟩ ∈ queriedTriples.map (·.toNonceMessage) :=
        ⟨fun h => List.mem_map_of_mem h, fun h => by
          obtain ⟨⟨_, qtag⟩, hmemEntry, ⟨⟩⟩ := List.mem_map.mp h
          exact huniq n sk hsk msg hpre.1.1 nonce hpre.1.2 tag qtag hver
            (hinv _ hmemEntry) ▸ hmemEntry⟩
      simp [List.contains_eq_mem, decide_eq_decide.mpr hmem_iff]

end NonceMACScheme

end Cslib.Crypto
