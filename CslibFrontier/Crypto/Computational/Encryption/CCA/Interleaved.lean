/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.CCA.Interleaved.Basic
public import CslibFrontier.Crypto.Computational.Encryption.CCA.Interleaved.Reduction
public import CslibFrontier.Crypto.Computational.Encryption.CCA.Interleaved.Hybrid
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Adaptive
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.Encryption.DecryptionBound
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.Negligible

/-!
# Fully adaptive interleaved-query multi-challenge CCA security (Attack Game 12.1)

This module is the umbrella entry point for fully adaptive interleaved-query multi-challenge CCA
security ([Boneh and Shoup, Section 12.1, Attack Game 12.1, Definition 12.1, and Theorem 12.1,
printed pp. 467–469][BonehShoup2023]; see also [Katz and Lindell, Section 12.2][KatzLindell2020]).

It re-exports three supporting sub-modules:

* `CslibFrontier.Crypto.Computational.Encryption.CCA.Interleaved.Basic`: combined queries and
  responses (`CCAQuery`, `CCAResponse`), stateful `interleavedCcaOracle`, round-structured
  adversaries (`InterleavedCCA2AdversaryOf`), `interleavedCca2GameOn`, `INDCCA2InterleavedOn`, and
  the implication to single-challenge 1CCA (`INDCCA2InterleavedOn.indcca2On`).
* `CslibFrontier.Crypto.Computational.Encryption.CCA.Interleaved.Reduction`: single-challenge
  reductions `interleavedToSingleAt` and `interleavedToSingle`, decryption-query filtering,
  query-budget preservation (`isQueryBounded_interleavedToSingle`), and multi-round oracle
  simulation.
* `CslibFrontier.Crypto.Computational.Encryption.CCA.Interleaved.Hybrid`: the `split`-hybrid
  experiment `interleavedHybridGameOn`, single-step hybrid identity, and quantitative `dyadicSize`
  advantage bound (`advantage_interleavedCca2GameOn`).

On top of these sub-modules, this file proves uniform strict oracle PPT admissibility of
`interleavedToSingleAt` and `interleavedToSingle` and derives Boneh–Shoup Theorem 12.1 (that
single-challenge 1CCA security implies—and is equivalent to—fully adaptive interleaved-query
multi-challenge CCA security).

## Main results

* `Cslib.Crypto.Encryption.isPPT_interleavedToSingleAt`,
  `Cslib.Crypto.Encryption.isPPT_interleavedToSingle`:
  uniform strict oracle PPT certificates for the fixed-split and dyadically randomized
  single-challenge reductions.
* `Cslib.Crypto.Encryption.INDCCA2On.indcca2InterleavedOn`,
  `Cslib.Crypto.Encryption.indcca2InterleavedOn_iff_indcca2On`:
  single-challenge 1CCA security implies—and is equivalent to—fully adaptive interleaved-query
  multi-challenge CCA security ([BonehShoup2023], Theorem 12.1), with exact hybrid advantage
  scaling `dyadicSize (Q n)`.
* `Cslib.Crypto.Encryption.INDCCA2Of.indcca2InterleavedOf`,
  `Cslib.Crypto.Encryption.INDCCA2.indcca2Interleaved`,
  `Cslib.Crypto.Encryption.WordINDCCA2.wordINDCCA2Interleaved`:
  unrestricted, single-bit, and equal-length bit-word specializations of Theorem 12.1.

The Multiplicative Cramer–Shoup instance
`Cslib.Crypto.PrimeOrderGroupFamily.DDH.indcca2InterleavedOn_cramerShoup` is in
`CslibFrontier.Crypto.Computational.CramerShoup.Interleaved`.

## Implementation notes

* The private `enc_structure` records `LoopKey` (`encLoopKey`) and `InterleavedLoopInput`
  (`EInterleavedLoop`) frame the round-loop iteration state for
  `IsOraclePPTOn.iterateWith_of_bounded_growth` with bit-for-bit tuple-encoding compatibility.
* Uniform output-length bounds on `adversary.step`, `encrypt`, and `decBound` yield the additive
  per-round growth polynomial `interleavedLoopGrowth`, avoiding exponential state blowup across
  polynomially many rounds.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 12.1 (Attack Game 12.1, Definitions 12.1–12.2, and
  Theorem 12.1, printed pp. 467–469) and Section 12.5 (Theorem 12.9, printed pp. 490–491).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 12.2.
-/

public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM

attribute [local fun_prop]
  ComputableInPolyTime.cons'
  ComputableInPolyTime.unary_lt'
  ComputableInPolyTime.bool_and'

/-! ### Strict oracle PPT certification for `interleavedToSingleAt` and `interleavedToSingle` -/

/-- Running a strict oracle PPT program through `interleavedFilterHandler` is uniformly strict
oracle PPT whenever the reply-length cap and forbidden ciphertext list are computable in polynomial
time from the caller's input. -/
private theorem isOraclePPTOn_run_interleavedFilterHandler {Caller β : Type}
    {ECaller : Caller ↪ List Bool} {EOut : β ↪ List Bool}
    {cap : Caller → List Bool → ℕ} {cts : Caller → List (List Bool)}
    {prog : Caller → FunctionOracleComp Unit β}
    (hcap : ComputableInPolyTime (fun p : Caller × List Bool => cap p.1 p.2)
      (encProd ECaller encBits) encUnary)
    (hcts : ComputableInPolyTime cts ECaller (encList encBits))
    (hprog : IsOraclePPTOn (Operation := Unit) ECaller EOut prog) :
    IsOraclePPTOn (Operation := Unit) ECaller (encProd EOut (encFinEnum Unit))
      (fun a =>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (interleavedFilterHandler (cap a) (cts a)))
          (prog a)).run ()) := by
  exact hprog.run_interpret_preprocess_open_of_finite (operationEncoding := encFinEnum Unit)
    (stateEncoding := encFinEnum Unit) (prepare := id) (initial := fun _ => ())
    ComputableInPolyTime.id' (by realize_ppt [interleavedFilterHandler, encHandlerCall]) (.const ())

private theorem isOraclePPTOn_filterInterleaved {α β : Type}
    {Eα : α ↪ List Bool} {EOut : β ↪ List Bool}
    {decBound : ℕ → List Bool → ℕ} {nOf : α → ℕ}
    {prog : α × InterleavedLoopState → FunctionOracleComp Unit β}
    (hn : ComputableInPolyTime nOf Eα encUnary)
    (hdecBound : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encProd encUnary encBits) encUnary)
    (hprog : IsOraclePPTOn (encProd Eα encInterleavedLoopState) EOut prog) :
    IsOraclePPTOn (Operation := Unit) (encProd Eα encInterleavedLoopState) EOut
      (fun a =>
        Prod.fst <$> (OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (interleavedFilterHandler (decBound (nOf a.1)) a.2.forbidden))
          (prog a)).run ()) :=
  (isOraclePPTOn_run_interleavedFilterHandler
    (ECaller := encProd Eα encInterleavedLoopState) (EOut := EOut)
    (cap := fun a req => decBound (nOf a.1) req) (cts := fun a => a.2.forbidden)
    (by fun_prop) (by fun_prop) hprog).map
    (ComputableInPolyTime.fst _ _)

private theorem mem_support_of_mem_support_run_interpret {α : Type}
    (handler : Unit × List Bool → StateT Unit (FunctionOracleComp Unit) (List Bool))
    (prog : FunctionOracleComp Unit α) {result : α}
    (h : (result, ()) ∈ OracleComp.support ((OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        handler)
      prog).run ())) :
    result ∈ OracleComp.support prog := by
  obtain ⟨State, oracle, s, s', hrun⟩ := ProbOracleComp.mem_support_iff_exists.mp h
  rw [ProbOracleComp.run_interpret_run_interpret, PMF.mem_support_map_iff] at hrun
  obtain ⟨⟨r, u, s''⟩, hmem, heq⟩ := hrun
  obtain rfl : r = result := (Prod.mk.inj (Prod.mk.inj heq).1).1
  rw [← ProbOracleComp.runWith_eq_run_interpret] at hmem
  exact ProbOracleComp.mem_support_of_mem _ hmem

/-- `interleavedInnerRound` is uniformly strict oracle PPT on `((n, pk), st)`. -/
private theorem isOraclePPTOn_interleavedInnerRound {Msg : Type} [Inhabited Msg]
    {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decBound : ℕ → List Bool → ℕ}
    {adversary : InterleavedCCA2AdversaryOf Msg}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits
      (fun ⟨n, pk, m⟩ => encrypt n pk m))
    (hdecBound : ComputableInPolyTime (fun ⟨n, req⟩ => decBound n req)
      (encProd encUnary encBits) encUnary)
    (hA : adversary.IsPPT encMsg) (roundBit : Bool) :
    IsOraclePPTOn (Operation := Unit)
      (encProd (encProd encUnary encBits) encInterleavedLoopState)
      encInterleavedLoopState
      (fun ⟨⟨n, pk⟩, st⟩ =>
        interleavedInnerRound valid encrypt decBound adversary roundBit n pk st) := by
  have := hA.step
  dsimp only [interleavedInnerRound]
  cases roundBit <;> fun_prop

/-- `interleavedOpenRoundStep` is uniformly strict oracle PPT on `((n, pk), st)`. -/
private theorem isOraclePPTOn_interleavedOpenRoundStep {Msg : Type} [Inhabited Msg]
    {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decBound : ℕ → List Bool → ℕ}
    {adversary : InterleavedCCA2AdversaryOf Msg}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits
      (fun ⟨n, pk, m⟩ => encrypt n pk m))
    (hdecBound : ComputableInPolyTime (fun ⟨n, req⟩ => decBound n req)
      (encProd encUnary encBits) encUnary)
    (hA : adversary.IsPPT encMsg) (roundBit : Bool) :
    IsOraclePPTOn (Operation := Unit)
      (encProd (encProd encUnary encBits) encInterleavedLoopState)
      encInterleavedLoopState
      (fun ⟨⟨n, pk⟩, st⟩ =>
        interleavedOpenRoundStep valid encrypt decBound adversary roundBit n pk st) :=
  isOraclePPTOn_filterInterleaved (nOf := Prod.fst) (by fun_prop) hdecBound
    (isOraclePPTOn_interleavedInnerRound hvalid hencrypt hdecBound hA roundBit)

/-- Key context for the interleaved round loop: security parameter and public key. -/
private structure LoopKey where
  /-- Security parameter `n` (encoded in unary). -/
  secParam : ℕ
  /-- Challenge public key word. -/
  pk : List Bool

/-- Framing encoding of `LoopKey`: unary `secParam` followed by `pk`, matching
`encProd encUnary encBits`. -/
private enc_structure encLoopKey : LoopKey where
  secParam : encUnary, pk : encBits

/-- Input to the interleaved round-iteration loop: round count, key context, and initial state. -/
private structure InterleavedLoopInput where
  /-- Number of interleaved rounds to iterate (encoded in unary). -/
  count : ℕ
  /-- Security parameter and public key `(n, pk)`. -/
  key : LoopKey
  /-- Initial loop state. -/
  initState : InterleavedLoopState

/-- Framing encoding of `InterleavedLoopInput`: unary `count`, `encLoopKey key`, and
`encInterleavedLoopState initState` in field order, matching
`encProd encUnary (encProd (encProd encUnary encBits) encInterleavedLoopState)`. -/
private enc_structure EInterleavedLoop : InterleavedLoopInput where
  count : encUnary, key : encLoopKey, initState : encInterleavedLoopState

/-- Per-round state-length growth bound for `interleavedOpenRoundStep`. -/
private def interleavedLoopGrowth (cs ds ce de cd dd : ℕ)
    (q : InterleavedLoopInput) : ℕ :=
  let B := cs * (q.key.secParam + q.key.pk.length + 2) ^ ds
  let ctMax := ce * (2 * q.key.secParam + 2 * q.key.pk.length + B + 5) ^ de
  let decMax := cd * (2 * q.key.secParam + B + 3) ^ dd
  2 * B + 4 * ctMax + 2 * decMax + 8

private theorem polyBounded_interleavedLoopGrowth (cs ds ce de cd dd : ℕ) :
    PolyBounded (fun q => (EInterleavedLoop q).length)
      (interleavedLoopGrowth cs ds ce de cd dd) := by
  have hnPoly : PolyBounded (fun q => (EInterleavedLoop q).length) (fun q => q.key.secParam) :=
    PolyBounded.self.mono fun q => by enc_len [EInterleavedLoop_apply, encLoopKey_apply]
  have hpkPoly : PolyBounded (fun q => (EInterleavedLoop q).length) (fun q => q.key.pk.length) :=
    PolyBounded.self.mono fun q => by enc_len [EInterleavedLoop_apply, encLoopKey_apply]
  unfold interleavedLoopGrowth
  growth_poly

/-- Single-step encoded state growth bound for `interleavedOpenRoundStep` in terms of concrete
component bounds `(B, ctMax, decMax)`. -/
private theorem length_interleavedOpenRoundStep_le_aux {Msg : Type} [Inhabited Msg]
    {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decBound : ℕ → List Bool → ℕ}
    {adversary : InterleavedCCA2AdversaryOf Msg}
    {roundBit : Bool} {n : ℕ} {pk : List Bool} {st : InterleavedLoopState}
    {B ctMax decMax : ℕ}
    (hlenStep : ∀ out ∈ OracleComp.support (adversary.step n pk st.state st.lastReply),
      (encProd (encCCAQuery encMsg) encBits out).length ≤ B)
    (hlenEnc : ∀ m : Msg, (encMsg m).length ≤ B →
      ∀ ct ∈ (ProbComp.eval (encrypt n pk m)).support, ct.length ≤ ctMax)
    (hlenDec : ∀ c : List Bool, c.length ≤ B → decBound n c ≤ decMax) :
    ∀ next ∈ OracleComp.support
        (interleavedOpenRoundStep valid encrypt decBound adversary roundBit n pk st),
      (encInterleavedLoopState next).length ≤
        (encInterleavedLoopState st).length + (2 * B + 4 * ctMax + 2 * decMax + 8) := by
  intro next hnext
  unfold interleavedOpenRoundStep at hnext
  supp_cases hnext with ⟨⟨next', ⟨⟩⟩, hmemRun, rfl⟩
  have hmemInner := mem_support_of_mem_support_run_interpret
    (interleavedFilterHandler (decBound n) st.forbidden)
    (interleavedInnerRound valid encrypt decBound adversary roundBit n pk st) hmemRun
  unfold interleavedInnerRound at hmemInner
  obtain ⟨⟨q, state'⟩, hstepOut, hbranch⟩ := OracleComp.mem_supportWith_bind_iff.mp hmemInner
  have hstepLen := hlenStep (q, state') hstepOut
  have hs'Len : state'.length ≤ B := by enc_len at hstepLen
  have hqLen : (encCCAQuery encMsg q).length ≤ B := by enc_len at hstepLen
  cases q with
  | challenge m₀ m₁ =>
    simp only [CCAQuery.isChallenge, ↓reduceIte, CCAQuery.challengePair] at hbranch
    have hmLen : (encMsg (if roundBit then m₁ else m₀)).length ≤ B := by
      simp only [encCCAQuery_apply, CCAQuery.toOptionPair, length_encProd, encSilentOption,
        Function.Embedding.coeFn_mk, Option.elim, List.length_cons, encBits_apply,
        List.length_nil] at hqLen
      cases roundBit <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
    by_cases hv : valid n pk m₀ m₁ = true
    · simp only [hv, ↓reduceIte] at hbranch
      supp_cases hbranch with ⟨ct, hctSample, rfl⟩
      have hctLen := hlenEnc _ hmLen ct ((ProbOracleComp.support_sample _).subset hctSample)
      enc_len [encInterleavedLoopState_apply, encInterleavedLoopStateFields]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hbranch
      supp_cases hbranch
      enc_len [encInterleavedLoopState_apply, encInterleavedLoopStateFields]
  | decrypt c =>
    simp only [CCAQuery.isChallenge, Bool.false_eq_true, ↓reduceIte,
      CCAQuery.decryptCiphertext] at hbranch
    supp_cases hbranch with ⟨_, ⟨rawReply, -, rfl⟩, rfl⟩
    have hcLen : c.length ≤ B := by
      enc_len [encCCAQuery_apply, CCAQuery.toOptionPair, encSilentOption,
        Function.Embedding.coeFn_mk, Option.elim] at hqLen
    have := (List.length_take_le (decBound n c) rawReply).trans (hlenDec c hcLen)
    enc_len [encInterleavedLoopState_apply, encInterleavedLoopStateFields]

/-- Single-step encoded state growth bound for `interleavedOpenRoundStep` in terms of polynomial
coefficients `(cs, ds, ce, de, cd, dd)`. -/
private theorem length_interleavedOpenRoundStep_le {Msg : Type} [Inhabited Msg]
    {encMsg : Msg ↪ List Bool}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decBound : ℕ → List Bool → ℕ}
    {adversary : InterleavedCCA2AdversaryOf Msg}
    (roundBit : Bool) {cs ds ce de cd dd : ℕ}
    (q : InterleavedLoopInput) (st : InterleavedLoopState)
    (hlenStep : ∀ out ∈ OracleComp.support
        (adversary.step q.key.secParam q.key.pk st.state st.lastReply),
      (encProd (encCCAQuery encMsg) encBits out).length ≤
        cs * (q.key.secParam + q.key.pk.length + 2) ^ ds)
    (hlenEnc : ∀ (n : ℕ) (pk : List Bool) (m : Msg) (result : List Bool),
      result ∈ (ProbComp.eval (encrypt n pk m)).support →
      (encBits result).length ≤
        ce * ((encProd encUnary (encProd encBits encMsg) (n, pk, m)).length + 1) ^ de)
    (hlenDec : ∀ (n : ℕ) (c : List Bool),
      (encUnary (decBound n c)).length ≤
        cd * ((encProd encUnary encBits (n, c)).length + 1) ^ dd) :
    ∀ next ∈ OracleComp.support
        (interleavedOpenRoundStep valid encrypt decBound adversary roundBit
          q.key.secParam q.key.pk st),
      (encInterleavedLoopState next).length ≤
        (encInterleavedLoopState st).length + interleavedLoopGrowth cs ds ce de cd dd q := by
  refine length_interleavedOpenRoundStep_le_aux hlenStep (fun m hm ct hct => ?_) (fun c hc => ?_)
  · have he := hlenEnc q.key.secParam q.key.pk m ct hct
    simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply] at he
    exact he.trans (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (by omega) de))
  · have hd := hlenDec q.key.secParam c
    simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply] at hd
    exact hd.trans (Nat.mul_le_mul_left cd (Nat.pow_le_pow_left (by omega) dd))

/-- Iterating `interleavedOpenRoundStep` `count` times from `initSt` is uniformly strict oracle PPT
in `(count, (n, pk), initSt)`. -/
private theorem isOraclePPTOn_iterate_interleavedOpenRoundStep {Msg : Type} [Inhabited Msg]
    {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decBound : ℕ → List Bool → ℕ}
    {adversary : InterleavedCCA2AdversaryOf Msg}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits
      (fun ⟨n, pk, m⟩ => encrypt n pk m))
    (hdecBound : ComputableInPolyTime (fun ⟨n, req⟩ => decBound n req)
      (encProd encUnary encBits) encUnary)
    (hA : adversary.IsPPT encMsg) (roundBit : Bool) :
    IsOraclePPTOn (Operation := Unit)
      (encProd encUnary (encProd (encProd encUnary encBits) encInterleavedLoopState))
      encInterleavedLoopState
      (fun ⟨count, ⟨n, pk⟩, initSt⟩ =>
        OracleComp.iterate count
          (interleavedOpenRoundStep valid encrypt decBound adversary roundBit n pk)
          initSt) := by
  obtain ⟨cs, ds, hlenStep⟩ := hA.step_length_le
  obtain ⟨ce, de, hlenEnc⟩ := hencrypt.length_le
  obtain ⟨cd, dd, hlenDec⟩ := hdecBound.polyBounded_length.exists_le
  have hiter : IsOraclePPTOn (Operation := Unit) EInterleavedLoop encInterleavedLoopState
      (fun q : InterleavedLoopInput =>
        OracleComp.iterate q.count
          (interleavedOpenRoundStep valid encrypt decBound adversary roundBit
            q.key.secParam q.key.pk)
          q.initState) :=
    IsOraclePPTOn.iterateWith_of_bounded_growth
      (initial := InterleavedLoopInput.initState)
      (count := InterleavedLoopInput.count)
      (step := fun q : InterleavedLoopInput =>
        interleavedOpenRoundStep valid encrypt decBound adversary roundBit
          q.key.secParam q.key.pk)
      (by fun_prop) (by fun_prop)
      ((isOraclePPTOn_interleavedOpenRoundStep hvalid hencrypt hdecBound hA roundBit).preprocess
        (prepare := fun pair : InterleavedLoopInput × InterleavedLoopState =>
          ((pair.1.key.secParam, pair.1.key.pk), pair.2)) (by fun_prop))
      (polyBounded_interleavedLoopGrowth cs ds ce de cd dd)
      (fun q st => length_interleavedOpenRoundStep_le valid roundBit q st
        (hlenStep q.key.secParam q.key.pk st.state st.lastReply)
        (fun n pk m => hlenEnc (n, pk, m))
        (fun n c => hlenDec (n, c)))
  exact hiter.preprocess (ComputableInPolyTime.of_eq
    (encIn := encProd encUnary (encProd (encProd encUnary encBits) encInterleavedLoopState))
    (f := fun ⟨count, ⟨n, pk⟩, initSt⟩ =>
      (⟨count, ⟨n, pk⟩, initSt⟩ : InterleavedLoopInput)) fun _ => rfl)

/-- Phase 1 (`choose`) of `interleavedToSingleAt` is uniformly strict oracle PPT in
`((n, pk), split)`. -/
private theorem isOraclePPTOn_interleavedToSingleAt_choose {Msg : Type} [Inhabited Msg]
    {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decBound : ℕ → List Bool → ℕ}
    {adversary : InterleavedCCA2AdversaryOf Msg}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits
      (fun ⟨n, pk, m⟩ => encrypt n pk m))
    (hdecBound : ComputableInPolyTime (fun ⟨n, req⟩ => decBound n req)
      (encProd encUnary encBits) encUnary)
    (hA : adversary.IsPPT encMsg) :
    IsOraclePPTOn (Operation := Unit)
      (encProd (encProd encUnary encBits) encUnary)
      (encChoiceOut encMsg)
      (fun ⟨⟨n, pk⟩, split⟩ =>
        (interleavedToSingleAt valid encrypt decBound adversary split).choose n pk) := by
  have := hA.numRounds
  have hiter := isOraclePPTOn_iterate_interleavedOpenRoundStep hvalid hencrypt hdecBound hA true
  have hstepFiltered := isOraclePPTOn_filterInterleaved
    (Eα := encProd (encProd encUnary encBits) encUnary) (nOf := fun ⟨⟨n, _⟩, _⟩ => n)
    (by realize_ppt) hdecBound
    (hA.step.preprocess (prepare := fun ⟨⟨⟨n, pk⟩, _⟩, st⟩ =>
      (n, pk, st.state, st.lastReply)) (by realize_ppt))
  realize_ppt [interleavedToSingleAt, encChoiceOut]

/-- Phase 2 (`guess`) of `interleavedToSingleAt` is uniformly strict oracle PPT in
`(n, state, ct)`. -/
private theorem isOraclePPTOn_interleavedToSingleAt_guess {Msg : Type} [Inhabited Msg]
    {encMsg : Msg ↪ List Bool}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    {decBound : ℕ → List Bool → ℕ}
    {adversary : InterleavedCCA2AdversaryOf Msg}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits
      (fun ⟨n, pk, m⟩ => encrypt n pk m))
    (hdecBound : ComputableInPolyTime (fun ⟨n, req⟩ => decBound n req)
      (encProd encUnary encBits) encUnary)
    (hA : adversary.IsPPT encMsg) (split : ℕ) :
    IsOraclePPTOn (Operation := Unit)
      encGuessInput encBool
      (fun ⟨n, state, ct⟩ =>
        (interleavedToSingleAt valid encrypt decBound adversary split).guess n state ct) := by
  have hiter := isOraclePPTOn_iterate_interleavedOpenRoundStep hvalid hencrypt hdecBound hA false
  have hfinishFiltered := isOraclePPTOn_run_interleavedFilterHandler
    (ECaller := encProd encGuessInput encInterleavedLoopState) (EOut := encBool)
    (cap := fun ⟨⟨n, _, _⟩, _⟩ req => decBound n req) (cts := fun a => a.2.forbidden)
    (by realize_ppt [encGuessInput]) (by realize_ppt)
    (hA.finish.preprocess
      (prepare := fun ⟨⟨n, state, _⟩, st⟩ =>
        (n, (interleavedSingleStateDecoder.decode state).pk, st.state, st.lastReply))
      (by realize_ppt [encGuessInput]))
  realize_ppt [interleavedToSingleAt, encGuessInput]

/-- `interleavedToSingleAt` preserves strict oracle PPT admissibility (`CCA2AdversaryOf.IsPPT`). -/
theorem isPPT_interleavedToSingleAt {Msg : Type} [Inhabited Msg]
    {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decBound : ℕ → List Bool → ℕ}
    {adversary : InterleavedCCA2AdversaryOf Msg}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits
      (fun ⟨n, pk, m⟩ => encrypt n pk m))
    (hdecBound : ComputableInPolyTime (fun ⟨n, req⟩ => decBound n req)
      (encProd encUnary encBits) encUnary)
    (hA : adversary.IsPPT encMsg) (split : ℕ) :
    (interleavedToSingleAt valid encrypt decBound adversary split).IsPPT encMsg where
  choose := ((isOraclePPTOn_interleavedToSingleAt_choose hvalid hencrypt hdecBound hA).preprocess
    (input := encProd encUnary encBits) (prepare := fun x => (x, split)) (by fun_prop)).isOraclePPT
  guess :=
    isOraclePPTOn_interleavedToSingleAt_guess valid encrypt hvalid hencrypt hdecBound hA split

/-- `interleavedToSingle` preserves strict oracle PPT admissibility (`CCA2AdversaryOf.IsPPT`). -/
theorem isPPT_interleavedToSingle {Msg : Type} [Inhabited Msg]
    {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decBound : ℕ → List Bool → ℕ} {Q : ℕ → ℕ}
    {adversary : InterleavedCCA2AdversaryOf Msg}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits
      (fun ⟨n, pk, m⟩ => encrypt n pk m))
    (hdecBound : ComputableInPolyTime (fun ⟨n, req⟩ => decBound n req)
      (encProd encUnary encBits) encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hA : adversary.IsPPT encMsg) :
    (interleavedToSingle valid encrypt decBound Q adversary).IsPPT encMsg where
  choose := by
    have hdy : IsPPTOn encUnary encUnary ProbComp.sampleDyadicIndex :=
      isPPTOn_sampleDyadicIndex .id'
    have := isOraclePPTOn_interleavedToSingleAt_choose hvalid hencrypt hdecBound hA
    realize_ppt [interleavedToSingle]
  guess := by
    have := isOraclePPTOn_interleavedToSingleAt_guess valid encrypt hvalid hencrypt hdecBound hA 0
    realize_ppt [interleavedToSingle, encGuessInput]

/-! ### Relationship 2: Single-challenge 1CCA implies Interleaved Multi-CCA2 (Theorem 12.1) -/

/-- **Single-challenge 1CCA security implies fully adaptive interleaved-query multi-challenge CCA
security** ([BonehShoup2023], Section 12.1, Theorem 12.1, printed p. 468) whenever `valid`,
`keyGen`, `encrypt`, and `decrypt` are polynomial-time / strict PPT. -/
theorem INDCCA2On.indcca2InterleavedOn {Msg Out : Type} [Inhabited Msg]
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encMsg : Msg ↪ List Bool} {encOut : Out ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Out}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits
      (fun ⟨n, pk, m⟩ => encrypt n pk m))
    (hdecrypt : ComputableInPolyTime
      (fun ⟨n, sk, ct⟩ => decrypt n sk ct)
      (encKeyedInput encBits) (encSilentOption encOut))
    (h : INDCCA2On valid encMsg encOut keyGen encrypt decrypt) :
    INDCCA2InterleavedOn valid encMsg encOut keyGen encrypt decrypt := by
  intro adversary hA
  obtain ⟨decBound, hdecBoundPoly, hdecBound⟩ := exists_decryption_length_bound hkeyGen hdecrypt
  obtain ⟨cq, dq, hlenQ⟩ := hA.numRounds.polyBounded_length.exists_le
  let Q : ℕ → ℕ := fun n => cq * (n + 1) ^ dq
  have hQPoly : ComputableInPolyTime Q encUnary encUnary := by
    dsimp only [Q]
    fun_prop
  have hQ (n : ℕ) : adversary.numRounds n ≤ Q n := by
    simpa [Q, encUnary_apply] using hlenQ n
  have hsingleNeg := h (interleavedToSingle valid encrypt decBound Q adversary)
    (isPPT_interleavedToSingle hvalid hencrypt hdecBoundPoly hQPoly hA)
  negligible using fun n => (advantage_interleavedCca2GameOn valid encOut keyGen encrypt decrypt
    decBound Q adversary n (hdecBound n) (hQ n)).le

/-- **Equivalence of single-challenge 1CCA and fully adaptive interleaved-query multi-challenge CCA
security** ([BonehShoup2023], Section 12.1, Theorem 12.1 together with Definition 12.2, printed
p. 468). -/
theorem indcca2InterleavedOn_iff_indcca2On {Msg Out : Type} [Inhabited Msg]
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encMsg : Msg ↪ List Bool} {encOut : Out ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Out}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits
      (fun ⟨n, pk, m⟩ => encrypt n pk m))
    (hdecrypt : ComputableInPolyTime
      (fun ⟨n, sk, ct⟩ => decrypt n sk ct)
      (encKeyedInput encBits) (encSilentOption encOut)) :
    INDCCA2InterleavedOn valid encMsg encOut keyGen encrypt decrypt ↔
      INDCCA2On valid encMsg encOut keyGen encrypt decrypt :=
  ⟨INDCCA2InterleavedOn.indcca2On,
    INDCCA2On.indcca2InterleavedOn hvalid hkeyGen hencrypt hdecrypt⟩

/-- **Unrestricted single-challenge 1CCA security implies unrestricted interleaved multi-challenge
CCA security** ([BonehShoup2023], Theorem 12.1). -/
theorem INDCCA2Of.indcca2InterleavedOf {Msg Out : Type} [Inhabited Msg]
    {encMsg : Msg ↪ List Bool} {encOut : Out ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Out}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits
      (fun ⟨n, pk, m⟩ => encrypt n pk m))
    (hdecrypt : ComputableInPolyTime
      (fun ⟨n, sk, ct⟩ => decrypt n sk ct)
      (encKeyedInput encBits) (encSilentOption encOut))
    (h : INDCCA2Of encMsg encOut keyGen encrypt decrypt) :
    INDCCA2InterleavedOf encMsg encOut keyGen encrypt decrypt :=
  INDCCA2On.indcca2InterleavedOn (ComputableInPolyTime.const true)
    hkeyGen hencrypt hdecrypt h

/-- **Bit single-challenge 1CCA security implies bit interleaved multi-challenge CCA security**
([BonehShoup2023], Theorem 12.1). -/
theorem INDCCA2.indcca2Interleaved
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Bool}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
      (fun ⟨n, pk, m⟩ => encrypt n pk m))
    (hdecrypt : ComputableInPolyTime
      (fun ⟨n, sk, ct⟩ => decrypt n sk ct)
      (encKeyedInput encBits) (encSilentOption encBool))
    (h : INDCCA2 keyGen encrypt decrypt) :
    INDCCA2Interleaved keyGen encrypt decrypt :=
  INDCCA2Of.indcca2InterleavedOf hkeyGen hencrypt hdecrypt h

/-- **Word single-challenge 1CCA security implies word interleaved multi-challenge CCA security**
([BonehShoup2023], Theorem 12.1). -/
theorem WordINDCCA2.wordINDCCA2Interleaved
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option (List Bool)}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBits) encBits
      (fun ⟨n, pk, m⟩ => encrypt n pk m))
    (hdecrypt : ComputableInPolyTime
      (fun ⟨n, sk, ct⟩ => decrypt n sk ct)
      (encKeyedInput encBits) (encSilentOption encBits))
    (h : WordINDCCA2 keyGen encrypt decrypt) :
    WordINDCCA2Interleaved keyGen encrypt decrypt :=
  INDCCA2On.indcca2InterleavedOn (by fun_prop) hkeyGen hencrypt hdecrypt h

end Cslib.Crypto.Encryption
