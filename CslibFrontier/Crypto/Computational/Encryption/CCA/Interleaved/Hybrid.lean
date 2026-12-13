/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.CCA.Interleaved.Reduction
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindCompare
import CslibFrontier.Tactic.UniformRelabel

/-!
# Hybrid argument and quantitative advantage scaling for interleaved multi-challenge CCA

This module defines the `split`-hybrid interleaved CCA experiment `interleavedHybridGameOn` and
proves the quantitative core of Boneh–Shoup Theorem 12.1
([Boneh and Shoup, Section 12.1, Theorem 12.1, printed p. 468][BonehShoup2023]):

* each adjacent hybrid step `split` vs `split + 1` matches the single-challenge 1CCA gap of
  `interleavedToSingleAt ... split` (`interleavedHybridGameOn_step_gap`);
* averaging uniformly over `Fin (dyadicSize (Q n))` in `interleavedToSingle` telescopes the
  hybrid chain (`interleavedCca2GameOn_gap`);
* consequently, the interleaved multi-challenge CCA advantage equals `dyadicSize (Q n)` times the
  single-challenge 1CCA advantage of `interleavedToSingle` (`advantage_interleavedCca2GameOn`).

## Main definitions

* `Cslib.Crypto.Encryption.interleavedHybridGameOn`: the `split`-hybrid interleaved CCA experiment
  running the first `min split (adversary.numRounds n)` rounds with `roundBit = true` and the
  remaining rounds with `roundBit = false`.

## Main results

* `Cslib.Crypto.Encryption.eval_interleavedHybridGameOn_of_le`: at `adversary.numRounds n ≤ split`,
  `interleavedHybridGameOn` coincides with `interleavedCca2GameOn ... true`.
* `Cslib.Crypto.Encryption.interleavedHybridGameOn_step_gap`: exact signed single-step hybrid
  identity relating `split` and `split + 1` to `interleavedToSingleAt ... split`.
* `Cslib.Crypto.Encryption.eval_cca2GameOn_interleavedToSingle`: uniform dyadic averaging identity
  for `interleavedToSingle` when `adversary.numRounds n ≤ Q n`.
* `Cslib.Crypto.Encryption.interleavedCca2GameOn_gap`,
  `Cslib.Crypto.Encryption.advantage_interleavedCca2GameOn`: exact `dyadicSize (Q n)` hybrid gap
  and advantage identities for Boneh–Shoup Theorem 12.1.

## Implementation notes

* `eval_interleavedHybridGameOn_zero` (`@[simp]`) provides the `split = 0` endpoint equation.
* Both adjacent hybrids at `split < adversary.numRounds n` factor through the private continuation
  `interleavedHybridAfterStep`, which depends on `roundBit` only when round `split` submits an
  admissible `.challenge` query.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 12.1 (Theorem 12.1, printed p. 468).
-/

public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM

/-! ### Hybrid interleaved CCA experiment (`interleavedHybridGameOn`) -/

section HybridGame

variable {Msg Out : Type}
  (valid : ℕ → List Bool → Msg → Msg → Bool)
  (encOut : Out ↪ List Bool)
  (keyGen : ℕ → ProbComp (List Bool × List Bool))
  (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
  (decrypt : ℕ → List Bool → List Bool → Option Out)

/-- Hybrid interleaved CCA experiment at round index `split : ℕ` ([BonehShoup2023], Section 12.1,
Theorem 12.1, printed p. 468): run the first `min split (adversary.numRounds n)` rounds with
`roundBit = true`, the remaining `adversary.numRounds n - split` rounds with `roundBit = false`, and
`adversary.finish` against the resulting forbidden challenge set `S`. -/
@[expose] noncomputable def interleavedHybridGameOn
    (adversary : InterleavedCCA2AdversaryOf Msg) (split n : ℕ) : ProbComp Bool := do
  let keys ← keyGen n
  let stMid ← OracleComp.iterate (min split (adversary.numRounds n))
    (interleavedRoundStep valid encOut encrypt decrypt adversary n keys.1 keys.2 true)
    initInterleavedLoopState
  let finalSt ← OracleComp.iterate (adversary.numRounds n - split)
    (interleavedRoundStep valid encOut encrypt decrypt adversary n keys.1 keys.2 false)
    stMid
  let guessOut ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (interleavedDecryptOracle encOut decrypt n keys.2 finalSt.forbidden))
    (adversary.finish n keys.1 finalSt.state finalSt.lastReply)).run ()
  return guessOut.1

/-- At `split = 0`, `interleavedHybridGameOn` coincides with `interleavedCca2GameOn ... false`. -/
@[simp] theorem eval_interleavedHybridGameOn_zero
    (adversary : InterleavedCCA2AdversaryOf Msg) (n : ℕ) :
    ProbComp.eval
      (interleavedHybridGameOn valid encOut keyGen encrypt decrypt adversary 0 n) =
    ProbComp.eval
      (interleavedCca2GameOn valid encOut keyGen encrypt decrypt adversary false n) := by
  simp [interleavedHybridGameOn, interleavedCca2GameOn]

/-- Whenever `adversary.numRounds n ≤ split`, `interleavedHybridGameOn` at `split` coincides with
`interleavedCca2GameOn ... true`. -/
theorem eval_interleavedHybridGameOn_of_le
    (adversary : InterleavedCCA2AdversaryOf Msg) (split n : ℕ)
    (hle : adversary.numRounds n ≤ split) :
    ProbComp.eval
      (interleavedHybridGameOn valid encOut keyGen encrypt decrypt adversary split n) =
    ProbComp.eval
      (interleavedCca2GameOn valid encOut keyGen encrypt decrypt adversary true n) := by
  simp [interleavedHybridGameOn, interleavedCca2GameOn,
    Nat.min_eq_right hle, Nat.sub_eq_zero_of_le hle]

/-- Continuation of `interleavedHybridGameOn` after round `split` has emitted `stepOut` from state
`stMid`, parameterized by the challenge bit `roundBit` used in round `split`. -/
private noncomputable def interleavedHybridAfterStep
    (adversary : InterleavedCCA2AdversaryOf Msg) (split n : ℕ)
    (pk sk : List Bool) (roundBit : Bool)
    (stMid : InterleavedLoopState)
    (stepOut : CCAQuery Msg (List Bool) × List Bool) : ProbComp Bool := do
  let replyOut ←
    interleavedCcaFunctionOracle valid encOut encrypt decrypt n pk sk roundBit
      stepOut.1 stMid.forbidden
  let finalSt ← OracleComp.iterate (adversary.numRounds n - 1 - split)
    (interleavedRoundStep valid encOut encrypt decrypt adversary n pk sk false)
    ⟨stepOut.2, replyOut.1, replyOut.2⟩
  let guessOut ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (interleavedDecryptOracle encOut decrypt n sk finalSt.forbidden))
    (adversary.finish n pk finalSt.state finalSt.lastReply)).run ()
  return guessOut.1

/-- Decomposition of `interleavedHybridGameOn ... (if roundBit then split + 1 else split)` at round
`split < adversary.numRounds n` through `interleavedHybridAfterStep`. -/
private theorem eval_interleavedHybridGameOn_split_of_lt
    (adversary : InterleavedCCA2AdversaryOf Msg) (split : ℕ) (roundBit : Bool) (n : ℕ)
    (hlt : split < adversary.numRounds n) :
    ProbComp.eval
      (interleavedHybridGameOn valid encOut keyGen encrypt decrypt adversary
        (if roundBit then split + 1 else split) n) =
    (ProbComp.eval (keyGen n)).bind fun keys =>
      (ProbComp.eval (OracleComp.iterate split
        (interleavedRoundStep valid encOut encrypt decrypt adversary n keys.1 keys.2 true)
        initInterleavedLoopState)).bind fun stMid =>
        (ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (interleavedDecryptOracle encOut decrypt n keys.2 stMid.forbidden))
          (adversary.step n keys.1 stMid.state stMid.lastReply)).run ())).bind
            fun ⟨stepOut, _⟩ =>
          ProbComp.eval
            (interleavedHybridAfterStep valid encOut encrypt decrypt adversary split n
              keys.1 keys.2 roundBit stMid stepOut) := by
  unfold interleavedHybridGameOn
  simp only [ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun keys _ => ?_
  cases roundBit
  · have hsub : adversary.numRounds n - split = (adversary.numRounds n - 1 - split) + 1 := by omega
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.min_eq_left (Nat.le_of_lt hlt), hsub,
      OracleComp.iterate_succ_bind, ProbComp.eval_bind, PMF.bind_bind]
    refine PMF.bind_congr_on_support _ _ _ fun stMid _ => ?_
    simp only [interleavedHybridAfterStep, interleavedRoundStep, pmf_norm]
  · have hsub : adversary.numRounds n - (split + 1) = adversary.numRounds n - 1 - split := by omega
    simp only [↓reduceIte, Nat.min_eq_left hlt, hsub, OracleComp.iterate_succ,
      ProbComp.eval_bind, PMF.bind_bind]
    refine PMF.bind_congr_on_support _ _ _ fun stMid _ => ?_
    simp only [interleavedHybridAfterStep, interleavedRoundStep, pmf_norm]

end HybridGame

/-! ### Single-step hybrid identity and quantitative Theorem 12.1 bounds -/

section HybridReduction

variable {Msg Out : Type} [Inhabited Msg]
  (valid : ℕ → List Bool → Msg → Msg → Bool)
  (encOut : Out ↪ List Bool)
  (keyGen : ℕ → ProbComp (List Bool × List Bool))
  (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
  (decrypt : ℕ → List Bool → List Bool → Option Out)
  (decBound : ℕ → List Bool → ℕ)

private theorem interleavedHybridAfterStep_eq_of_not_chalValid
    (adversary : InterleavedCCA2AdversaryOf Msg) (split n : ℕ)
    (pk sk : List Bool) (stMid : InterleavedLoopState)
    (stepOut : CCAQuery Msg (List Bool) × List Bool)
    (hnot : (stepOut.1.isChallenge &&
      valid n pk stepOut.1.challengePair.1 stepOut.1.challengePair.2) = false) :
    interleavedHybridAfterStep valid encOut encrypt decrypt adversary split n pk sk true
      stMid stepOut =
    interleavedHybridAfterStep valid encOut encrypt decrypt adversary split n pk sk false
      stMid stepOut := by
  rcases stepOut with ⟨m₀ | c, state'⟩
  · simp only [CCAQuery.isChallenge, Bool.true_and, CCAQuery.challengePair] at hnot
    simp [interleavedHybridAfterStep, interleavedCcaFunctionOracle, interleavedCcaOracle, hnot]
  · simp [interleavedHybridAfterStep, interleavedCcaFunctionOracle, interleavedCcaOracle]

private theorem eval_interleavedToSingleAt_guess_active
    (adversary : InterleavedCCA2AdversaryOf Msg) (split n remRounds : ℕ)
    (pk sk state' ct : List Bool) (S : List (List Bool))
    (hdecBound : ∀ req, (encSilentOption encOut (decrypt n sk req)).length ≤ decBound n req) :
    ProbComp.eval (do
      let guessOut ← (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (cca2Phase2Oracle encOut decrypt n sk ct))
        ((interleavedToSingleAt valid encrypt decBound adversary split).guess n
          (encInterleavedSingleState ⟨true, pk, remRounds, state', S⟩) ct)).run ()
      return guessOut.1) =
    ProbComp.eval (do
      let finalSt ← OracleComp.iterate remRounds
        (interleavedRoundStep valid encOut encrypt decrypt adversary n pk sk false)
        ⟨state', true :: ct, ct :: S⟩
      let guessOut ← (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (interleavedDecryptOracle encOut decrypt n sk finalSt.forbidden))
        (adversary.finish n pk finalSt.state finalSt.lastReply)).run ()
      return guessOut.1) := by
  unfold interleavedToSingleAt
  dsimp only
  rw [interleavedSingleStateDecoder.decode_enc]
  simp only [↓reduceIte, OracleComp.interpret_bind, StateT.run_bind, OracleComp.interpret_pure,
    StateT.run_pure, pmf_norm]
  rw [eval_interpret_iterate_interleavedOpenRoundStep_phase2 valid encOut encrypt decrypt decBound
    adversary false n pk sk ct remRounds ⟨state', true :: ct, ct :: S⟩ (List.mem_cons_self ..)
    hdecBound]
  simp only [PMF.bind_map, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun finalSt hfinalSt => ?_
  have hctFinal : ct ∈ finalSt.forbidden :=
    ProbComp.iterate_invariant remRounds
      (interleavedRoundStep valid encOut encrypt decrypt adversary n pk sk false)
      ⟨state', true :: ct, ct :: S⟩ (fun _ st => ct ∈ st.forbidden) (List.mem_cons_self ..)
      (fun _ _ _ hs _ hnext => mem_S_of_mem_support_interleavedRoundStep hnext hs)
      finalSt hfinalSt
  have hfin := eval_run_interleavedFilterHandler encOut decrypt (decBound n) n sk ct
    finalSt.forbidden hctFinal hdecBound (adversary.finish n pk finalSt.state finalSt.lastReply)
  have hmap := congrArg (fun p : PMF (Bool × Unit) => p.bind (fun x => PMF.pure x.1)) hfin
  simpa only [OracleComp.interpret_map, StateT.run_map, ProbComp.eval_map, PMF.bind_map,
    Function.comp_def, PMF.bind_pure] using hmap

@[simp] private theorem interleavedToSingleAt_guess_reject
    (adversary : InterleavedCCA2AdversaryOf Msg) (split n : ℕ) (ct : List Bool) :
    (interleavedToSingleAt valid encrypt decBound adversary split).guess n
      rejectInterleavedSingleState ct = pure false := by
  dsimp only [interleavedToSingleAt]
  rw [decode_rejectInterleavedSingleState]
  rfl

/-- In `cca2GameOn`, running `interleavedToSingleAt ... split` when `split < adversary.numRounds n`
evaluates the first `split` rounds via `interleavedRoundStep ... true`, runs round `split`'s
`adversary.step`, and either continues as `interleavedHybridAfterStep ... bit` (when round `split`
emits an admissible `.challenge` query) or outputs `false`. -/
private theorem eval_cca2GameOn_interleavedToSingleAt_of_lt
    (adversary : InterleavedCCA2AdversaryOf Msg) (split : ℕ) (bit : Bool) (n : ℕ)
    (hlt : split < adversary.numRounds n)
    (hdecBound : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ req, (encSilentOption encOut (decrypt n keys.2 req)).length ≤ decBound n req) :
    ProbComp.eval
      (cca2GameOn valid encOut keyGen encrypt decrypt
        (interleavedToSingleAt valid encrypt decBound adversary split) bit n) =
    (ProbComp.eval (keyGen n)).bind fun keys =>
      (ProbComp.eval (OracleComp.iterate split
        (interleavedRoundStep valid encOut encrypt decrypt adversary n keys.1 keys.2 true)
        initInterleavedLoopState)).bind fun stMid =>
        (ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (interleavedDecryptOracle encOut decrypt n keys.2 stMid.forbidden))
          (adversary.step n keys.1 stMid.state stMid.lastReply)).run ())).bind
            fun ⟨⟨q, state'⟩, _⟩ =>
          if q.isChallenge && valid n keys.1 q.challengePair.1 q.challengePair.2 then
            ProbComp.eval
              (interleavedHybridAfterStep valid encOut encrypt decrypt adversary split n
                keys.1 keys.2 bit stMid (q, state'))
          else
            PMF.pure false := by
  have hltDec : decide (split < adversary.numRounds n) = true := decide_eq_true hlt
  conv_lhs =>
    unfold cca2GameOn
    simp only [ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  set G := (interleavedToSingleAt valid encrypt decBound adversary split).guess with hG
  dsimp only [interleavedToSingleAt]
  simp only [hltDec, ↓reduceIte, OracleComp.interpret_bind, StateT.run_bind, ProbComp.eval_bind,
    PMF.bind_bind]
  rw [eval_interpret_iterate_interleavedOpenRoundStep_phase1 valid encOut encrypt decrypt decBound
    adversary true n keys.1 keys.2 split initInterleavedLoopState (hdecBound keys hkeys)]
  simp only [PMF.bind_map, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun stMid _ => ?_
  rw [eval_run_interleavedFilterHandler_phase1 encOut decrypt (decBound n) n keys.2
    stMid.forbidden (hdecBound keys hkeys) (adversary.step n keys.1 stMid.state stMid.lastReply)]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨q, state'⟩, ⟨⟩⟩ _ => ?_
  by_cases hcond : (q.isChallenge && valid n keys.1 q.challengePair.1 q.challengePair.2) = true
  · obtain ⟨hisC, hval⟩ := Bool.and_eq_true_iff.mp hcond
    cases q with
    | decrypt c => cases hisC
    | challenge m₀ m₁ =>
      simp only [CCAQuery.isChallenge, CCAQuery.challengePair] at hval ⊢
      simp only [hval, Bool.and_self, ↓reduceIte, OracleComp.interpret_pure, StateT.run_pure,
        ChoiceOut.msg₀, ChoiceOut.msg₁, ChoiceOut.state, interleavedHybridAfterStep,
        interleavedCcaFunctionOracle, interleavedCcaOracle, encodeCCAResponseWord_inl_some,
        pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun ct _ => ?_
      rw [hG]
      simpa only [ProbComp.eval_bind, ProbComp.eval_pure] using
        eval_interleavedToSingleAt_guess_active valid encOut encrypt decrypt decBound
          adversary split n (adversary.numRounds n - 1 - split) keys.1 keys.2 state' ct
          stMid.forbidden (hdecBound keys hkeys)
  · rw [hG]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_pure, StateT.run_pure,
      ProbComp.eval_pure, PMF.pure_bind, ChoiceOut.msg₀, ChoiceOut.msg₁, ChoiceOut.state,
      interleavedToSingleAt_guess_reject]
    by_cases hv : valid n keys.1 default default = true
    · simp only [hv, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
        PMF.bind_const]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]

/-- When `adversary.numRounds n ≤ split`, `interleavedToSingleAt ... split` always outputs `false`
in `cca2GameOn`. -/
private theorem eval_cca2GameOn_interleavedToSingleAt_of_le
    (adversary : InterleavedCCA2AdversaryOf Msg) (split : ℕ) (bit : Bool) (n : ℕ)
    (hle : adversary.numRounds n ≤ split) :
    ProbComp.eval
      (cca2GameOn valid encOut keyGen encrypt decrypt
        (interleavedToSingleAt valid encrypt decBound adversary split) bit n) =
    PMF.pure false := by
  have hltFalse : decide (split < adversary.numRounds n) = false :=
    decide_eq_false (Nat.not_lt_of_ge hle)
  conv_lhs =>
    unfold cca2GameOn
    simp only [ProbComp.eval_bind]
  drop_uniform with keys
  set G := (interleavedToSingleAt valid encrypt decBound adversary split).guess with hG
  dsimp only [interleavedToSingleAt]
  rw [hG]
  simp only [hltFalse, Bool.false_eq_true, ↓reduceIte, ChoiceOut.msg₀, ChoiceOut.msg₁,
    ChoiceOut.state, interleavedToSingleAt_guess_reject, runWith_norm, pmf_norm]
  by_cases hv : valid n keys.1 default default = true
  · simp only [hv, ↓reduceIte, PMF.bind_const, runWith_norm, pmf_norm]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]

/-- **Single-step hybrid identity for interleaved multi-challenge CCA** ([BonehShoup2023],
Theorem 12.1, printed p. 468): at any round index `split : ℕ`, the signed success-probability gap
between `interleavedHybridGameOn ... split` and `interleavedHybridGameOn ... (split + 1)` equals the
signed 1CCA gap of `interleavedToSingleAt ... split`. -/
theorem interleavedHybridGameOn_step_gap
    (adversary : InterleavedCCA2AdversaryOf Msg) (split n : ℕ)
    (hdecBound : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ req, (encSilentOption encOut (decrypt n keys.2 req)).length ≤ decBound n req) :
    Pr[interleavedHybridGameOn valid encOut keyGen encrypt decrypt adversary split n] -
        Pr[interleavedHybridGameOn valid encOut keyGen encrypt decrypt adversary (split + 1) n] =
      Pr[cca2GameOn valid encOut keyGen encrypt decrypt
          (interleavedToSingleAt valid encrypt decBound adversary split) false n] -
        Pr[cca2GameOn valid encOut keyGen encrypt decrypt
          (interleavedToSingleAt valid encrypt decBound adversary split) true n] := by
  refine Game.succProbability_sub_eq_of_add_eq ?_
  by_cases hlt : split < adversary.numRounds n
  · have hH0 := eval_interleavedHybridGameOn_split_of_lt valid encOut keyGen encrypt decrypt
      adversary split false n hlt
    have hH1 := eval_interleavedHybridGameOn_split_of_lt valid encOut keyGen encrypt decrypt
      adversary split true n hlt
    simp only [Bool.false_eq_true, ↓reduceIte] at hH0 hH1
    rw [hH0, hH1,
      eval_cca2GameOn_interleavedToSingleAt_of_lt valid encOut keyGen encrypt decrypt decBound
        adversary split true n hlt hdecBound,
      eval_cca2GameOn_interleavedToSingleAt_of_lt valid encOut keyGen encrypt decrypt decBound
        adversary split false n hlt hdecBound]
    refine PMF.bind_apply_add_eq_on_support fun keys _ =>
      PMF.bind_apply_add_eq_on_support fun stMid _ =>
      PMF.bind_apply_add_eq_on_support fun ⟨⟨q, state'⟩, _⟩ _ => ?_
    dsimp only
    by_cases hcond : (q.isChallenge && valid n keys.1 q.challengePair.1 q.challengePair.2) = true
    · simp only [hcond, ↓reduceIte, add_comm]
    · simp only [Bool.not_eq_true] at hcond
      rw [hcond, interleavedHybridAfterStep_eq_of_not_chalValid valid encOut encrypt decrypt
        adversary split n keys.1 keys.2 stMid (q, state') hcond]
  · have hle : adversary.numRounds n ≤ split := Nat.le_of_not_lt hlt
    have hle1 : adversary.numRounds n ≤ split + 1 := Nat.le_add_right_of_le hle
    rw [eval_interleavedHybridGameOn_of_le valid encOut keyGen encrypt decrypt adversary
        split n hle,
      eval_interleavedHybridGameOn_of_le valid encOut keyGen encrypt decrypt adversary
        (split + 1) n hle1,
      eval_cca2GameOn_interleavedToSingleAt_of_le valid encOut keyGen encrypt decrypt decBound
        adversary split true n hle,
      eval_cca2GameOn_interleavedToSingleAt_of_le valid encOut keyGen encrypt decrypt decBound
        adversary split false n hle]

/-! ### Uniform dyadic averaging and quantitative Theorem 12.1 bounds -/

private theorem remRounds_le_choose_interleavedToSingleAt (Q : ℕ → ℕ)
    (adversary : InterleavedCCA2AdversaryOf Msg) {split n : ℕ}
    (hQ : adversary.numRounds n ≤ Q n) {pk sk : List Bool} {choice : ChoiceOut Msg}
    (hmem : (choice, ()) ∈ (ProbOracleComp.runWith
      (fun q state => (cca2Phase1Oracle encOut decrypt n sk q state).eval)
      ((interleavedToSingleAt valid encrypt decBound adversary split).choose n pk) ()).support) :
    (interleavedSingleStateDecoder.decode choice.2).remRounds ≤ Q n := by
  dsimp only [interleavedToSingleAt] at hmem
  split_ifs at hmem with hlt
  · simp only [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hmem
    obtain ⟨_, -, _, -, hmem⟩ := hmem
    split_ifs at hmem
    · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, -⟩
      simp only [interleavedSingleStateDecoder.decode_enc]
      omega
    · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, -⟩
      simp only [decode_rejectInterleavedSingleState, Nat.zero_le]
  · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, -⟩
    simp only [decode_rejectInterleavedSingleState, Nat.zero_le]

/-- Running `interleavedToSingle` in `cca2GameOn` averages `interleavedToSingleAt` uniformly over
`Fin (dyadicSize (Q n))` whenever `adversary.numRounds n ≤ Q n`. -/
theorem eval_cca2GameOn_interleavedToSingle (Q : ℕ → ℕ)
    (adversary : InterleavedCCA2AdversaryOf Msg) (bit : Bool) (n : ℕ)
    (hQ : adversary.numRounds n ≤ Q n) :
    ProbComp.eval
      (cca2GameOn valid encOut keyGen encrypt decrypt
        (interleavedToSingle valid encrypt decBound Q adversary) bit n) =
      (PMF.uniformOfFintype (Fin (dyadicSize (Q n)))).bind
        (fun i =>
          ProbComp.eval
            (cca2GameOn valid encOut keyGen encrypt decrypt
              (interleavedToSingleAt valid encrypt decBound adversary i.val) bit n)) := by
  have hguess (i : ℕ) :
      (interleavedToSingleAt valid encrypt decBound adversary i).guess =
        (interleavedToSingleAt valid encrypt decBound adversary 0).guess := rfl
  simp only [cca2GameOn, interleavedToSingle, ProbComp.eval_sampleDyadicIndex,
    runWith_norm, pmf_norm]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun i _ =>
    PMF.bind_congr_on_support _ _ _ fun keys _ =>
    PMF.bind_congr_on_support _ _ _ fun ⟨choice, ⟨⟩⟩ hmem => ?_
  have hrem := remRounds_le_choose_interleavedToSingleAt valid encOut encrypt decrypt decBound Q
    adversary hQ hmem
  simp only [ChoiceOut.msg₀, ChoiceOut.msg₁, ChoiceOut.state, hguess i.val, hrem, ↓reduceIte]

/-- **Quantitative signed hybrid gap for interleaved multi-challenge CCA** ([BonehShoup2023],
Theorem 12.1, printed p. 468): when `adversary.numRounds n ≤ Q n`, the signed success-probability
gap of `interleavedCca2GameOn` equals `dyadicSize (Q n)` times the signed 1CCA gap of
`interleavedToSingle`. -/
theorem interleavedCca2GameOn_gap (Q : ℕ → ℕ)
    (adversary : InterleavedCCA2AdversaryOf Msg) (n : ℕ)
    (hdecBound : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ req, (encSilentOption encOut (decrypt n keys.2 req)).length ≤ decBound n req)
    (hQ : adversary.numRounds n ≤ Q n) :
    Pr[interleavedCca2GameOn valid encOut keyGen encrypt decrypt adversary false n] -
        Pr[interleavedCca2GameOn valid encOut keyGen encrypt decrypt adversary true n] =
      dyadicSize (Q n) *
        (Pr[cca2GameOn valid encOut keyGen encrypt decrypt
            (interleavedToSingle valid encrypt decBound Q adversary) false n] -
          Pr[cca2GameOn valid encOut keyGen encrypt decrypt
            (interleavedToSingle valid encrypt decBound Q adversary) true n]) := by
  have : NeZero (dyadicSize (Q n)) := ⟨(dyadicSize_pos (Q n)).ne'⟩
  have h0 := eval_interleavedHybridGameOn_zero valid encOut keyGen encrypt decrypt adversary n
  have htop := eval_interleavedHybridGameOn_of_le valid encOut keyGen encrypt decrypt adversary
    (dyadicSize (Q n)) n (hQ.trans (Nat.le_of_lt (lt_dyadicSize (Q n))))
  have hred := Game.succProbability_hybrid_reduction
    (games := fun split =>
      ProbComp.eval
        (interleavedHybridGameOn valid encOut keyGen encrypt decrypt adversary split n))
    (game1 := fun split =>
      ProbComp.eval
        (cca2GameOn valid encOut keyGen encrypt decrypt
          (interleavedToSingleAt valid encrypt decBound adversary split) false n))
    (game2 := fun split =>
      ProbComp.eval
        (cca2GameOn valid encOut keyGen encrypt decrypt
          (interleavedToSingleAt valid encrypt decBound adversary split) true n))
    (dyadicSize (Q n)) (dyadicSize (Q n)) le_rfl 1
    (fun split _ => by
      rw [one_mul]
      exact interleavedHybridGameOn_step_gap valid encOut keyGen encrypt decrypt decBound adversary
        split n hdecBound)
  simp only [Game.coe_succProbability] at hred
  rw [← h0, ← htop, hred, mul_one, eval_cca2GameOn_interleavedToSingle (hQ := hQ),
    eval_cca2GameOn_interleavedToSingle (hQ := hQ)]
  simp only [Fin.is_lt, ↓reduceIte]

/-- **Quantitative hybrid advantage bound for interleaved multi-challenge CCA** ([BonehShoup2023],
Theorem 12.1, printed p. 468): when `adversary.numRounds n ≤ Q n`, the interleaved multi-challenge
CCA advantage equals `dyadicSize (Q n)` times the single-challenge 1CCA advantage of
`interleavedToSingle`. -/
theorem advantage_interleavedCca2GameOn (Q : ℕ → ℕ)
    (adversary : InterleavedCCA2AdversaryOf Msg) (n : ℕ)
    (hdecBound : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ req, (encSilentOption encOut (decrypt n keys.2 req)).length ≤ decBound n req)
    (hQ : adversary.numRounds n ≤ Q n) :
    Game.advantage
      (ProbComp.eval
        (interleavedCca2GameOn valid encOut keyGen encrypt decrypt adversary false n))
      (ProbComp.eval
        (interleavedCca2GameOn valid encOut keyGen encrypt decrypt adversary true n)) =
      dyadicSize (Q n) *
        Game.advantage
          (ProbComp.eval
            (cca2GameOn valid encOut keyGen encrypt decrypt
              (interleavedToSingle valid encrypt decBound Q adversary) false n))
          (ProbComp.eval
            (cca2GameOn valid encOut keyGen encrypt decrypt
              (interleavedToSingle valid encrypt decBound Q adversary) true n)) := by
  apply NNReal.eq
  simp only [NNReal.coe_mul, Game.coe_advantage, Game.coe_succProbability, NNReal.coe_natCast]
  rw [interleavedCca2GameOn_gap valid encOut keyGen encrypt decrypt decBound Q adversary n
      hdecBound hQ, abs_mul, Nat.abs_cast]

end HybridReduction

end Cslib.Crypto.Encryption
