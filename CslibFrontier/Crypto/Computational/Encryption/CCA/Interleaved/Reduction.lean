/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.CCA.Interleaved.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Languages.Probabilistic.Iteration.Chain
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Coupling
import CslibFrontier.Tactic.SuppCases

/-!
# Interleaved-to-single-challenge CCA reduction and oracle simulation

This module constructs the single-challenge 1CCA reductions `interleavedToSingleAt` (at a fixed
hybrid round index `split`) and `interleavedToSingle` (sampling a uniform dyadic round index) for
Boneh–Shoup Theorem 12.1 ([Boneh and Shoup, Section 12.1, Theorem 12.1, printed
p. 468][BonehShoup2023]), together with their per-stage decryption-query bounds and round-level
oracle-simulation theorems.

## Main definitions

* `Cslib.Crypto.Encryption.InterleavedSingleState`: saved state passed from Phase 1 (`choose`) to
  Phase 2 (`guess`) of `interleavedToSingleAt`.
* `Cslib.Crypto.Encryption.interleavedFilterHandler`: stateless decryption-query filter handler
  that rejects forbidden challenge ciphertexts locally and forwards all other queries to the
  external 1CCA decryption oracle under a reply-length cap.
* `Cslib.Crypto.Encryption.interleavedInnerRound`,
  `Cslib.Crypto.Encryption.interleavedOpenRoundStep`: open single-round simulation step of the
  interleaved-to-single reduction.
* `Cslib.Crypto.Encryption.interleavedToSingleAt`,
  `Cslib.Crypto.Encryption.interleavedToSingle`: fixed-split and dyadically randomized
  single-challenge 1CCA reductions.

## Main results

* `Cslib.Crypto.Encryption.isQueryBounded_interleavedToSingle`: explicit Phase 1 and Phase 2
  decryption-query budgets for the clamped `interleavedToSingle` reduction.
* `Cslib.Crypto.Encryption.eval_run_interleavedFilterHandler`,
  `Cslib.Crypto.Encryption.eval_run_interleavedFilterHandler_phase1`: exact simulation of
  `interleavedDecryptOracle` by `interleavedFilterHandler` against Phase 2 and Phase 1 single-
  challenge decryption oracles.
* `Cslib.Crypto.Encryption.mem_S_of_mem_support_interleavedRoundStep`,
  `Cslib.Crypto.Encryption.eval_interpret_iterate_interleavedOpenRoundStep_phase1`,
  `Cslib.Crypto.Encryption.eval_interpret_iterate_interleavedOpenRoundStep_phase2`:
  forbidden-set monotonicity and multi-round simulation of `interleavedRoundStep` by iterated
  `interleavedOpenRoundStep` in Phase 1 and Phase 2.

## Implementation notes

* `encInterleavedSingleState`, `interleavedSingleStateDecoder`, `rejectInterleavedSingleState`,
  and `decode_rejectInterleavedSingleState` encode and decode `InterleavedSingleState` as the
  framed tuple `(active, pk, remRounds, state, forbidden)` (checked by an inline `private example`).
* Phase 2 of `interleavedToSingle` clamps `decoded.remRounds ≤ Q n` (returning `pure false`
  otherwise) so that `guess` remains query-bounded on arbitrary state words.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 12.1 (Theorem 12.1, printed p. 468).
-/

public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM

/-! ### Saved reduction state, decryption filter handler, and open round step -/

/-- Saved state passed from Phase 1 (`choose`) to Phase 2 (`guess`) of `interleavedToSingleAt`. -/
structure InterleavedSingleState where
  /-- Whether round `split < adversary.numRounds n` submitted an admissible challenge pair. -/
  active : Bool
  /-- Saved public key `pk` for running remaining rounds and `finish` in Phase 2. -/
  pk : List Bool
  /-- Number of remaining rounds `adversary.numRounds n - 1 - split` after round `split`. -/
  remRounds : ℕ
  /-- Saved adversary state word `state'` emitted by round `split`. -/
  state : List Bool
  /-- Forbidden challenge-ciphertext list `S` prior to round `split`. -/
  forbidden : List (List Bool)

/-- Standard bit-string encoding of `InterleavedSingleState` as the framed tuple
`(active, pk, remRounds, state, forbidden)`. -/
dec_structure encInterleavedSingleState interleavedSingleStateDecoder :
    InterleavedSingleState where
  active : Decoder.bool, pk : Decoder.bits, remRounds : Decoder.unary, state : Decoder.bits,
  forbidden : (Decoder.list Decoder.bits)

private example (s : InterleavedSingleState) :
    encInterleavedSingleState s =
      encProd encBool (encProd encBits (encProd encUnary (encProd encBits (encList encBits))))
        (s.active, s.pk, s.remRounds, s.state, s.forbidden) := rfl

/-- Inactive state returned when `split ≥ adversary.numRounds n` or round `split` does not submit an
admissible challenge pair. -/
@[expose] def rejectInterleavedSingleState : List Bool :=
  encInterleavedSingleState ⟨false, [], 0, [], []⟩

@[simp] theorem decode_rejectInterleavedSingleState :
    interleavedSingleStateDecoder.decode rejectInterleavedSingleState =
      ⟨false, [], 0, [], []⟩ :=
  interleavedSingleStateDecoder.decode_enc ⟨false, [], 0, [], []⟩

/-- Stateless decryption-query filter handler for the interleaved-to-single CCA reduction: reject
any decryption query `request.2 ∈ cts` with `[]`, and forward all other queries `request.2 ∉ cts`
to the external single-challenge decryption oracle (truncating the reply to `decBound request.2`
bits for strict oracle PPT certification). -/
@[expose] def interleavedFilterHandler (decBound : List Bool → ℕ) (cts : List (List Bool))
    (request : Unit × List Bool) :
    StateT Unit (FunctionOracleComp Unit) (List Bool) := fun s =>
  if decide (request.2 ∈ cts) then
    pure ([], s)
  else
    (fun reply => (reply, s)) <$>
      (List.take (decBound request.2) <$> ProbOracleComp.query ((), request.2))

/-- Each call to `interleavedFilterHandler` makes at most `1` external decryption query. -/
private theorem isQueryBounded_interleavedFilterHandler (decBound : List Bool → ℕ)
    (cts : List (List Bool)) (request : Unit × List Bool) (s : Unit) :
    (interleavedFilterHandler decBound cts request s).IsQueryBounded 1 := by
  unfold interleavedFilterHandler
  split_ifs
  · exact OracleComp.IsCostBounded.pure ([], s) 1
  · simpa only [Functor.map_map, OracleComp.isCostBounded_map_iff] using
      ProbOracleComp.IsQueryBounded.query ((), request.2)

/-- Inner single-round program for `interleavedOpenRoundStep`, where external queries
`List.take (decBound n q.decryptCiphertext) <$> ProbOracleComp.query ((), q.decryptCiphertext)`
represent bounded-prefix queries to `interleavedDecryptOracle` on the current forbidden ciphertext
list `st.forbidden`. -/
@[expose] noncomputable def interleavedInnerRound {Msg : Type} [Inhabited Msg]
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decBound : ℕ → List Bool → ℕ)
    (adversary : InterleavedCCA2AdversaryOf Msg)
    (roundBit : Bool) (n : ℕ) (pk : List Bool)
    (st : InterleavedLoopState) : FunctionOracleComp Unit InterleavedLoopState := do
  let stepOut ← adversary.step n pk st.state st.lastReply
  let q := stepOut.1
  let state' := stepOut.2
  if q.isChallenge then
    let pair := q.challengePair
    if valid n pk pair.1 pair.2 then do
      let ct ← ProbOracleComp.sample (encrypt n pk (if roundBit then pair.2 else pair.1))
      return ⟨state', true :: ct, ct :: st.forbidden⟩
    else
      return ⟨state', [], st.forbidden⟩
  else do
    let reply ←
      List.take (decBound n q.decryptCiphertext) <$>
        ProbOracleComp.query ((), q.decryptCiphertext)
    return ⟨state', reply, st.forbidden⟩

/-- Open single-round step for the interleaved-to-single CCA reduction: run `interleavedInnerRound`
through `interleavedFilterHandler (decBound n) st.forbidden`. -/
@[expose] noncomputable def interleavedOpenRoundStep {Msg : Type} [Inhabited Msg]
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decBound : ℕ → List Bool → ℕ)
    (adversary : InterleavedCCA2AdversaryOf Msg)
    (roundBit : Bool) (n : ℕ) (pk : List Bool)
    (st : InterleavedLoopState) : FunctionOracleComp Unit InterleavedLoopState :=
  Prod.fst <$> (OracleComp.interpret
    (OracleComp.sumHandler
      (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      (interleavedFilterHandler (decBound n) st.forbidden))
    (interleavedInnerRound valid encrypt decBound adversary roundBit n pk st)).run ()

/-! ### Single-challenge 1CCA reductions (`interleavedToSingleAt`, `interleavedToSingle`) -/

/-- Single-challenge `CCA2AdversaryOf Msg` reduction at fixed hybrid round index `split : ℕ`
([BonehShoup2023], Section 12.1, Theorem 12.1, printed p. 468):
* In Phase 1 (`choose`), if `split < adversary.numRounds n`, simulate the first `split` rounds using
  `roundBit = true` (`interleavedOpenRoundStep ... true`), then run `adversary.step` for round
  `split` through `interleavedFilterHandler`: if round `split` emits `.challenge m₀ m₁` with
  `valid n pk m₀ m₁ = true`, output `{ msg₀ := m₀, msg₁ := m₁, state := encInterleavedSingleState
  ⟨true, pk, adversary.numRounds n - 1 - split, state', S⟩ }`; otherwise output
  `rejectInterleavedSingleState`.
* In Phase 2 (`guess`), if `active = true`, prepend the external challenge ciphertext `ct` to `S`,
  simulate the remaining `remRounds` rounds using `roundBit = false`
  (`interleavedOpenRoundStep ... false`) starting from `(state', true :: ct, ct :: S)`, and run
  `adversary.finish` through `interleavedFilterHandler`. -/
@[expose] noncomputable def interleavedToSingleAt {Msg : Type} [Inhabited Msg]
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decBound : ℕ → List Bool → ℕ)
    (adversary : InterleavedCCA2AdversaryOf Msg) (split : ℕ) : CCA2AdversaryOf Msg where
  choose n pk := do
    if decide (split < adversary.numRounds n) then do
      let stMid ← OracleComp.iterate split
        (interleavedOpenRoundStep valid encrypt decBound adversary true n pk)
        initInterleavedLoopState
      let stepOut ← Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (interleavedFilterHandler (decBound n) stMid.forbidden))
        (adversary.step n pk stMid.state stMid.lastReply)).run ()
      let q := stepOut.1
      let state' := stepOut.2
      let pair := q.challengePair
      if q.isChallenge && valid n pk pair.1 pair.2 then
        return
          { msg₀ := pair.1, msg₁ := pair.2,
            state := encInterleavedSingleState
              ⟨true, pk, adversary.numRounds n - 1 - split, state', stMid.forbidden⟩ }
      else
        return { msg₀ := default, msg₁ := default, state := rejectInterleavedSingleState }
    else
      return { msg₀ := default, msg₁ := default, state := rejectInterleavedSingleState }
  guess n state ct :=
    let decoded := interleavedSingleStateDecoder.decode state
    if decoded.active then do
      let pk := decoded.pk
      let remRounds := decoded.remRounds
      let state' := decoded.state
      let S := decoded.forbidden
      let finalSt ← OracleComp.iterate remRounds
        (interleavedOpenRoundStep valid encrypt decBound adversary false n pk)
        ⟨state', true :: ct, ct :: S⟩
      let guessOut ← (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (interleavedFilterHandler (decBound n) finalSt.forbidden))
        (adversary.finish n pk finalSt.state finalSt.lastReply)).run ()
      return guessOut.1
    else
      pure false

/-- Single-challenge `CCA2AdversaryOf Msg` reduction that samples a uniform dyadic round index
`split ← ProbOracleComp.sample (sampleDyadicIndex (Q n))` in Phase 1 and runs
`interleavedToSingleAt valid encrypt decBound adversary split`
([BonehShoup2023], Section 12.1, Theorem 12.1, printed p. 468). Phase 2 clamps
`(interleavedSingleStateDecoder.decode state).remRounds ≤ Q n` (returning `pure false`
otherwise) so `guess` stays query-bounded on arbitrary `state` words, explaining why
`eval_cca2GameOn_interleavedToSingle` assumes `adversary.numRounds n ≤ Q n`. -/
@[expose] noncomputable def interleavedToSingle {Msg : Type} [Inhabited Msg]
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decBound : ℕ → List Bool → ℕ) (Q : ℕ → ℕ)
    (adversary : InterleavedCCA2AdversaryOf Msg) : CCA2AdversaryOf Msg where
  choose n pk := do
    let split ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex (Q n))
    (interleavedToSingleAt valid encrypt decBound adversary split).choose n pk
  guess n state ct :=
    if (interleavedSingleStateDecoder.decode state).remRounds ≤ Q n then
      (interleavedToSingleAt valid encrypt decBound adversary 0).guess n state ct
    else
      pure false

/-! ### Per-stage decryption-query bounds for `interleavedToSingle` -/

section QueryBounds

variable {Msg : Type} [Inhabited Msg]
  (valid : ℕ → List Bool → Msg → Msg → Bool)
  (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
  (decBound : ℕ → List Bool → ℕ)

private theorem isQueryBounded_interleavedInnerRound
    {adversary : InterleavedCCA2AdversaryOf Msg} {qStep : ℕ → ℕ}
    (hstep : ∀ n pk st lastReply,
      ProbOracleComp.IsQueryBounded (adversary.step n pk st lastReply) (qStep n))
    (roundBit : Bool) (n : ℕ) (pk : List Bool) (loopSt : InterleavedLoopState) :
    ProbOracleComp.IsQueryBounded
      (interleavedInnerRound valid encrypt decBound adversary roundBit n pk loopSt)
      (qStep n + 1) := by
  dsimp only [interleavedInnerRound]
  refine (hstep n pk loopSt.state loopSt.lastReply).bind fun ⟨qOut, _⟩ => ?_
  by_cases hch : qOut.isChallenge = true
  · simp only [hch, ↓reduceIte]
    by_cases hval : valid n pk qOut.challengePair.1 qOut.challengePair.2 = true
    · simp only [hval, ↓reduceIte]
      exact ((ProbOracleComp.IsQueryBounded.sample _).bind_pure).mono (Nat.zero_le 1)
    · simp only [hval, Bool.false_eq_true, ↓reduceIte]
      exact .pure _ 1
  · simp only [hch, Bool.false_eq_true, ↓reduceIte]
    exact ProbOracleComp.isCostBounded_query_map_bind fun _ => .pure _ 0

private theorem isQueryBounded_interleavedOpenRoundStep
    {adversary : InterleavedCCA2AdversaryOf Msg} {qStep : ℕ → ℕ}
    (hstep : ∀ n pk st lastReply,
      ProbOracleComp.IsQueryBounded (adversary.step n pk st lastReply) (qStep n))
    (roundBit : Bool) (n : ℕ) (pk : List Bool) (loopSt : InterleavedLoopState) :
    ProbOracleComp.IsQueryBounded
      (interleavedOpenRoundStep valid encrypt decBound adversary roundBit n pk loopSt)
      (qStep n + 1) :=
  ProbOracleComp.IsCostBounded.run_interpret_map_fst
    (isQueryBounded_interleavedFilterHandler (decBound n) loopSt.forbidden)
    (isQueryBounded_interleavedInnerRound valid encrypt decBound hstep roundBit n pk loopSt) ()

private theorem isQueryBounded_interleavedToSingle_choose (Q : ℕ → ℕ)
    {adversary : InterleavedCCA2AdversaryOf Msg} {qStep qFinish : ℕ → ℕ}
    (hQ : adversary.IsQueryBounded Q qStep qFinish) (n : ℕ) (pk : List Bool) :
    ProbOracleComp.IsQueryBounded
      ((interleavedToSingle valid encrypt decBound Q adversary).choose n pk)
      (Q n * (qStep n + 1)) := by
  dsimp only [interleavedToSingle, interleavedToSingleAt]
  refine ProbOracleComp.isCostBounded_sample_bind fun split => ?_
  by_cases hlt : split < adversary.numRounds n
  · simp only [hlt, decide_true, ↓reduceIte]
    have hiter := OracleComp.IsCostBounded.iterate
      (isQueryBounded_interleavedOpenRoundStep valid encrypt decBound hQ.step true n pk)
      split initInterleavedLoopState
    refine (hiter.bind (m := qStep n) fun stMid => ?_).mono ?_
    · refine (ProbOracleComp.IsCostBounded.run_interpret_map_fst
        (isQueryBounded_interleavedFilterHandler (decBound n) stMid.forbidden)
        (hQ.step n pk stMid.state stMid.lastReply) ()).bind_zero_right fun _ => ?_
      split_ifs <;> exact .pure _ 0
    · have hle : split + 1 ≤ Q n := lt_of_lt_of_le hlt (hQ.numRounds_le n)
      calc
        split * (qStep n + 1) + qStep n ≤ (split + 1) * (qStep n + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
          omega
        _ ≤ Q n * (qStep n + 1) := Nat.mul_le_mul_right _ hle
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact .pure _ (Q n * (qStep n + 1))

private theorem isQueryBounded_interleavedToSingle_guess (Q : ℕ → ℕ)
    {adversary : InterleavedCCA2AdversaryOf Msg} {qStep qFinish : ℕ → ℕ}
    (hQ : adversary.IsQueryBounded Q qStep qFinish) (n : ℕ) (state ct : List Bool) :
    ProbOracleComp.IsQueryBounded
      ((interleavedToSingle valid encrypt decBound Q adversary).guess n state ct)
      (Q n * (qStep n + 1) + qFinish n) := by
  dsimp only [interleavedToSingle, interleavedToSingleAt]
  set decSt := interleavedSingleStateDecoder.decode state
  split_ifs with hcap hact
  · have hiter := OracleComp.IsCostBounded.iterate
      (isQueryBounded_interleavedOpenRoundStep valid encrypt decBound hQ.step false n decSt.pk)
      decSt.remRounds ⟨decSt.state, true :: ct, ct :: decSt.forbidden⟩
    refine (hiter.bind fun finalSt => ?_).mono
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcap) _)
    exact (ProbOracleComp.IsCostBounded.run_interpret
      (isQueryBounded_interleavedFilterHandler (decBound n) finalSt.forbidden)
      (hQ.finish n decSt.pk finalSt.state finalSt.lastReply) ()).bind_pure
  · exact .pure _ (Q n * (qStep n + 1) + qFinish n)
  · exact .pure _ (Q n * (qStep n + 1) + qFinish n)

/-- `interleavedToSingle` satisfies an explicit Phase 1 query budget `Q n * (qStep n + 1)` and
Phase 2 query budget `Q n * (qStep n + 1) + qFinish n` whenever `adversary.IsQueryBounded Q qStep
qFinish`. -/
theorem isQueryBounded_interleavedToSingle (Q : ℕ → ℕ)
    {adversary : InterleavedCCA2AdversaryOf Msg} {qStep qFinish : ℕ → ℕ}
    (hQ : adversary.IsQueryBounded Q qStep qFinish) :
    (interleavedToSingle valid encrypt decBound Q adversary).IsQueryBounded
      (fun n => Q n * (qStep n + 1)) (fun n => Q n * (qStep n + 1) + qFinish n) :=
  ⟨isQueryBounded_interleavedToSingle_choose valid encrypt decBound Q hQ,
   isQueryBounded_interleavedToSingle_guess valid encrypt decBound Q hQ⟩

end QueryBounds

/-! ### Oracle and multi-round distributional simulation -/

/-- Shared simulation lemma for `interleavedFilterHandler`: any base oracle agreeing with
`decrypt` on every `req ∉ cts` induces `interleavedDecryptOracle` under
`interleavedFilterHandler`. -/
private theorem eval_run_interleavedFilterHandler_of_eq {Out α : Type}
    (encOut : Out ↪ List Bool) (decrypt : ℕ → List Bool → List Bool → Option Out)
    (decBound : List Bool → ℕ) (n : ℕ) (sk : List Bool) (cts : List (List Bool))
    (baseOracle : Unit × List Bool → StateT Unit ProbComp (List Bool))
    (hbase : ∀ req ∉ cts,
      baseOracle ((), req) () = pure (encSilentOption encOut (decrypt n sk req), ()))
    (hdecBound : ∀ req, (encSilentOption encOut (decrypt n sk req)).length ≤ decBound req)
    (prog : FunctionOracleComp Unit α) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) baseOracle)
      (Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (interleavedFilterHandler decBound cts))
        prog).run ())).run ()) =
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (interleavedDecryptOracle encOut decrypt n sk cts))
      prog).run ()) := by
  rw [OracleComp.interpret_map, StateT.run_map, ProbComp.eval_map,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.runWith_run_interpret_map (interleavedFilterHandler decBound cts)
      (fun q s => ProbComp.eval (baseOracle q s))
      (fun q s => ProbComp.eval (interleavedDecryptOracle encOut decrypt n sk cts q s))
      (fun _ => ()) (fun _ => ()) (by
      intro ⟨⟨⟩, req⟩ ⟨⟩
      dsimp only [StateT.run]
      by_cases hmem : req ∈ cts
      · simp [interleavedDecryptOracle, interleavedFilterHandler, hmem, ProbComp.eval_pure]
      · unfold interleavedDecryptOracle interleavedFilterHandler
        simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte, hbase req hmem,
          List.take_of_length_le (hdecBound req), runWith_norm, pmf_norm])
      prog (), PMF.map_comp]
  exact (congrArg (PMF.map · _) (funext fun _ => rfl : _ = id)).trans (PMF.map_id _)

/-- Interpreting `interleavedFilterHandler` against `cca2Phase2Oracle` on `ct ∈ cts` has the exact
same output distribution as running directly against `interleavedDecryptOracle` on `cts`, whenever
`decBound` upper-bounds every encoded decryption output length. -/
theorem eval_run_interleavedFilterHandler {Out α : Type}
    (encOut : Out ↪ List Bool)
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (decBound : List Bool → ℕ)
    (n : ℕ) (sk ct : List Bool) (cts : List (List Bool))
    (hct : ct ∈ cts)
    (hdecBound : ∀ req, (encSilentOption encOut (decrypt n sk req)).length ≤ decBound req)
    (prog : FunctionOracleComp Unit α) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (cca2Phase2Oracle encOut decrypt n sk ct))
      (Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (interleavedFilterHandler decBound cts))
        prog).run ())).run ()) =
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (interleavedDecryptOracle encOut decrypt n sk cts))
      prog).run ()) :=
  eval_run_interleavedFilterHandler_of_eq encOut decrypt decBound n sk cts
    (cca2Phase2Oracle encOut decrypt n sk ct)
    (fun req hmem => by
      have hne : (req == ct) = false := beq_eq_false_iff_ne.mpr fun heq => hmem (heq ▸ hct)
      simp [cca2Phase2Oracle, hne])
    hdecBound prog

/-- Interpreting `interleavedFilterHandler` against `cca2Phase1Oracle` has the exact same output
distribution as running directly against `interleavedDecryptOracle` on `cts`, whenever `decBound`
upper-bounds every encoded decryption output length. -/
theorem eval_run_interleavedFilterHandler_phase1 {Out α : Type}
    (encOut : Out ↪ List Bool)
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (decBound : List Bool → ℕ)
    (n : ℕ) (sk : List Bool) (cts : List (List Bool))
    (hdecBound : ∀ req, (encSilentOption encOut (decrypt n sk req)).length ≤ decBound req)
    (prog : FunctionOracleComp Unit α) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (cca2Phase1Oracle encOut decrypt n sk))
      (Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (interleavedFilterHandler decBound cts))
        prog).run ())).run ()) =
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (interleavedDecryptOracle encOut decrypt n sk cts))
      prog).run ()) :=
  eval_run_interleavedFilterHandler_of_eq encOut decrypt decBound n sk cts
    (cca2Phase1Oracle encOut decrypt n sk) (fun _ _ => rfl) hdecBound prog

/-- Interpreting `interleavedInnerRound` against `interleavedDecryptOracle` has the same
distribution as `interleavedRoundStep`. -/
private theorem eval_interpret_interleavedInnerRound {Msg Out : Type} [Inhabited Msg]
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encOut : Out ↪ List Bool)
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (decBound : ℕ → List Bool → ℕ)
    (adversary : InterleavedCCA2AdversaryOf Msg)
    (roundBit : Bool) (n : ℕ) (pk sk : List Bool) (st : InterleavedLoopState)
    (hdecBound : ∀ req, (encSilentOption encOut (decrypt n sk req)).length ≤ decBound n req) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (interleavedDecryptOracle encOut decrypt n sk st.forbidden))
      (interleavedInnerRound valid encrypt decBound adversary roundBit n pk st)).run ()) =
    (ProbComp.eval
      (interleavedRoundStep valid encOut encrypt decrypt adversary n pk sk roundBit st)).map
      (fun st' => (st', ())) := by
  unfold interleavedInnerRound interleavedRoundStep
  simp only [runWith_norm, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨q, state'⟩, ⟨⟩⟩ _ => ?_
  cases q with
  | challenge m₀ m₁ =>
    simp only [CCAQuery.isChallenge, ↓reduceIte, CCAQuery.challengePair,
      interleavedCcaFunctionOracle, interleavedCcaOracle]
    by_cases hv : valid n pk m₀ m₁ = true
    · simp only [hv, ↓reduceIte, encodeCCAResponseWord_inl_some, runWith_norm, pmf_norm]
    · simp [hv, runWith_norm, pmf_norm]
  | decrypt c =>
    simp only [CCAQuery.isChallenge, Bool.false_eq_true, ↓reduceIte, CCAQuery.decryptCiphertext,
      interleavedDecryptOracle, interleavedCcaFunctionOracle, interleavedCcaOracle, runWith_norm,
      pmf_norm]
    by_cases hmem : c ∈ st.forbidden
    · simp [hmem, ProbComp.eval_pure, encSilentOption]
    · simp [hmem, ProbComp.eval_pure, List.take_of_length_le (hdecBound c)]

/-- Interpreting `interleavedOpenRoundStep` against `cca2Phase1Oracle` has the same distribution as
`interleavedRoundStep`. -/
private theorem eval_interpret_interleavedOpenRoundStep_phase1 {Msg Out : Type} [Inhabited Msg]
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encOut : Out ↪ List Bool)
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (decBound : ℕ → List Bool → ℕ)
    (adversary : InterleavedCCA2AdversaryOf Msg)
    (roundBit : Bool) (n : ℕ) (pk sk : List Bool) (st : InterleavedLoopState)
    (hdecBound : ∀ req, (encSilentOption encOut (decrypt n sk req)).length ≤ decBound n req) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (cca2Phase1Oracle encOut decrypt n sk))
      (interleavedOpenRoundStep valid encrypt decBound adversary roundBit n pk st)).run ()) =
    (ProbComp.eval
      (interleavedRoundStep valid encOut encrypt decrypt adversary n pk sk roundBit st)).map
      (fun st' => (st', ())) := by
  unfold interleavedOpenRoundStep
  rw [eval_run_interleavedFilterHandler_phase1 encOut decrypt (decBound n) n sk st.forbidden
      hdecBound,
    eval_interpret_interleavedInnerRound valid encOut encrypt decrypt decBound adversary
      roundBit n pk sk st hdecBound]

/-- Interpreting `interleavedOpenRoundStep` against `cca2Phase2Oracle` on `ct ∈ st.forbidden` has
the same distribution as `interleavedRoundStep`. -/
private theorem eval_interpret_interleavedOpenRoundStep_phase2 {Msg Out : Type} [Inhabited Msg]
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encOut : Out ↪ List Bool)
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (decBound : ℕ → List Bool → ℕ)
    (adversary : InterleavedCCA2AdversaryOf Msg)
    (roundBit : Bool) (n : ℕ) (pk sk ct : List Bool) (st : InterleavedLoopState)
    (hct : ct ∈ st.forbidden)
    (hdecBound : ∀ req, (encSilentOption encOut (decrypt n sk req)).length ≤ decBound n req) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (cca2Phase2Oracle encOut decrypt n sk ct))
      (interleavedOpenRoundStep valid encrypt decBound adversary roundBit n pk st)).run ()) =
    (ProbComp.eval
      (interleavedRoundStep valid encOut encrypt decrypt adversary n pk sk roundBit st)).map
      (fun st' => (st', ())) := by
  unfold interleavedOpenRoundStep
  rw [eval_run_interleavedFilterHandler encOut decrypt (decBound n) n sk ct st.forbidden
      hct hdecBound,
    eval_interpret_interleavedInnerRound valid encOut encrypt decrypt decBound adversary
      roundBit n pk sk st hdecBound]

/-- Every supported transition of `interleavedRoundStep` preserves membership in the forbidden
challenge-ciphertext list `S`. -/
theorem mem_S_of_mem_support_interleavedRoundStep {Msg Out : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encOut : Out ↪ List Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Out}
    {adversary : InterleavedCCA2AdversaryOf Msg}
    {n : ℕ} {pk sk : List Bool} {roundBit : Bool}
    {st st' : InterleavedLoopState} {ct : List Bool}
    (hst' : st' ∈ (ProbComp.eval
      (interleavedRoundStep valid encOut encrypt decrypt adversary n pk sk roundBit st)).support)
    (hct : ct ∈ st.forbidden) :
    ct ∈ st'.forbidden := by
  unfold interleavedRoundStep interleavedCcaFunctionOracle interleavedCcaOracle at hst'
  supp_cases hst' with ⟨⟨⟨q, state'⟩, ⟨⟩⟩, -, _, ⟨out, hreply, rfl⟩, rfl⟩
  cases q with
  | challenge m₀ m₁ =>
    cases hv : valid n pk m₀ m₁ <;>
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at hreply
    · supp_cases hreply
      exact hct
    · supp_cases hreply
      exact List.mem_cons_of_mem _ hct
  | decrypt c =>
    by_cases hmem : c ∈ st.forbidden <;>
      simp only [hmem, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hreply
    · supp_cases hreply
      exact hct
    · supp_cases hreply
      exact hct

section RoundSimulation

variable {Msg Out : Type} [Inhabited Msg]
  (valid : ℕ → List Bool → Msg → Msg → Bool)
  (encOut : Out ↪ List Bool)
  (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
  (decrypt : ℕ → List Bool → List Bool → Option Out)
  (decBound : ℕ → List Bool → ℕ)

/-- Iterating `interleavedOpenRoundStep` `k` times under `cca2Phase1Oracle` has the same
distribution as iterating `interleavedRoundStep` `k` times. -/
theorem eval_interpret_iterate_interleavedOpenRoundStep_phase1
    (adversary : InterleavedCCA2AdversaryOf Msg)
    (roundBit : Bool) (n : ℕ) (pk sk : List Bool) (k : ℕ) (st : InterleavedLoopState)
    (hdecBound : ∀ req, (encSilentOption encOut (decrypt n sk req)).length ≤ decBound n req) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (cca2Phase1Oracle encOut decrypt n sk))
      (OracleComp.iterate k
        (interleavedOpenRoundStep valid encrypt decBound adversary roundBit n pk) st)).run ()) =
    (ProbComp.eval (OracleComp.iterate k
      (interleavedRoundStep valid encOut encrypt decrypt adversary n pk sk roundBit) st)).map
      (fun st' => (st', ())) := by
  simp only [OracleComp.run_interpret_iterate, ProbComp.eval_iterate]
  symm
  apply Probability.PMF.RepInv.map_eq (inv := fun _ => True)
  exact Probability.PMF.RepInv.iterate (fun _ _ => True) rfl trivial
    fun _ _ st' _ => .of_eq (eval_interpret_interleavedOpenRoundStep_phase1 valid encOut encrypt
      decrypt decBound adversary roundBit n pk sk st' hdecBound).symm

/-- Iterating `interleavedOpenRoundStep` `k` times under `cca2Phase2Oracle` on `ct ∈ st.forbidden`
has the same distribution as iterating `interleavedRoundStep` `k` times. -/
theorem eval_interpret_iterate_interleavedOpenRoundStep_phase2
    (adversary : InterleavedCCA2AdversaryOf Msg)
    (roundBit : Bool) (n : ℕ) (pk sk ct : List Bool) (k : ℕ) (st : InterleavedLoopState)
    (hct : ct ∈ st.forbidden)
    (hdecBound : ∀ req, (encSilentOption encOut (decrypt n sk req)).length ≤ decBound n req) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (cca2Phase2Oracle encOut decrypt n sk ct))
      (OracleComp.iterate k
        (interleavedOpenRoundStep valid encrypt decBound adversary roundBit n pk) st)).run ()) =
    (ProbComp.eval (OracleComp.iterate k
      (interleavedRoundStep valid encOut encrypt decrypt adversary n pk sk roundBit) st)).map
      (fun st' => (st', ())) := by
  simp only [OracleComp.run_interpret_iterate, ProbComp.eval_iterate]
  symm
  apply Probability.PMF.RepInv.map_eq (inv := fun st' => ct ∈ st'.forbidden)
  refine Probability.PMF.RepInv.iterate (fun (_ : ℕ) (st' : InterleavedLoopState) =>
      ct ∈ st'.forbidden)
    rfl hct fun _ _ st' hst' => ?_
  exact ⟨(eval_interpret_interleavedOpenRoundStep_phase2 valid encOut encrypt decrypt decBound
    adversary roundBit n pk sk ct st' hst' hdecBound).symm,
    fun _ h => mem_S_of_mem_support_interleavedRoundStep h hst'⟩

end RoundSimulation

end Cslib.Crypto.Encryption
