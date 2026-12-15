/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.CCA.Interleaved.Basic
public import CslibFrontier.Crypto.Computational.Encryption.LoRCPA.Concrete
import CslibFrontier.Languages.Probabilistic.Iteration.Chain
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Coupling
import CslibFrontier.Tactic.RealizePPT

/-!
# Multi-Round Leakage Amplification Separation for Interleaved CCA2

Complements `CslibFrontier.Crypto.Computational.Encryption.CCA.Interleaved` (`#4088`) with an
original multi-round challenge-leakage amplification counterexample comparing unbounded single-run
1CCA distinguishing against adaptive `qR`-round interleaved attackers.

## Model and scope (`#4088`, `#5285`, `[BonehShoup2023]` §12.1)

* **Scope of additions (no concrete finite-control transfer yet):** All definitions and theorems
  here are original counterexample constructions and bounds supporting
  `CslibFrontier.Crypto.Computational.Encryption.CCA.Interleaved`, not new cited Theorem 12.1
  endpoints. Because `Cslib.Probability.ComputesInControlTimeOn` currently covers closed
  `ProbComp` computations without an oracle-machine finite-control counterpart (`#5285`)—and
  query-only `Within` predicates on standard-model public-key CCA games allow a `0`-query
  adversary to inspect `(ProbComp.eval (keyGen n)).support`—concrete computational transfers
  between `1CCA` and `INDCCA2Interleaved` are deferred until oracle finite-control predicates
  exist (see `Cslib.Crypto.Encryption.advantage_interleavedCca2GameOn` in
  `CslibFrontier.Crypto.Computational.Encryption.CCA.Interleaved.Hybrid` and
  `Cslib.Crypto.Encryption.isQueryBounded_interleavedToSingle` in
  `CslibFrontier.Crypto.Computational.Encryption.CCA.Interleaved.Reduction` for the
  quantitative hybrid identity and query budget).
* **Non-decryptable leakage amplification separation (`leakyBitEncrypt`):** The counterexample
  scheme `(leakyKeyGen, leakyBitEncrypt k, fun _ _ _ => none)` has a constant-`none` decryption
  function and is **not** a decryptable/correct PKE. Every unbounded `1CCA` adversary obtains
  advantage at most `2⁻ᵏ` (`advantage_cca2GameOn_leakyBitEncrypt_le`), whereas the `0`-decryption-
  query strict-PPT `qR`-round attacker `interleavedMultiLeakAdversary qR` achieves exact
  `interleavedCca2Game` advantage `1 - (1 - 2⁻ᵏ) ^ qR n`
  (`advantage_interleavedCca2GameOn_multiLeak_eq`).

## Main definitions

* `Cslib.Crypto.Encryption.interleavedMultiLeakAdversary`: strict-PPT `0`-decryption-query
  `qR`-round adaptive challenge OR-detector against `leakyBitEncrypt`.

## Main results

* `Cslib.Crypto.Encryption.advantage_cca2GameOn_leakyBitEncrypt_le`: unconditional single-challenge
  1CCA advantage bound `≤ 2⁻ᵏ` for `(leakyKeyGen, leakyBitEncrypt k, fun _ _ _ => none)`.
* `Cslib.Crypto.Encryption.isPPT_interleavedMultiLeakAdversary`,
  `Cslib.Crypto.Encryption.isQueryBounded_interleavedMultiLeakAdversary`: uniform strict oracle-PPT
  and `(qR, 0, 0)`-query certificates for `interleavedMultiLeakAdversary qR`.
* `Cslib.Crypto.Encryption.advantage_interleavedCca2GameOn_multiLeak_eq`: exact `qR n`-round
  `interleavedCca2Game` advantage `1 - (1 - 2⁻ᵏ) ^ qR n` for `interleavedMultiLeakAdversary qR`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 12.1 (Attack Game 12.1, pp. 467–468) for the interleaved
  multi-challenge CCA model (`leakyBitEncrypt` and the multi-round separation below are original
  library constructions).
-/

public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Multi-Round Challenge Amplification Separation (`≤ 2⁻ᵏ` vs `1 - (1 - 2⁻ᵏ)^qR`) -/

private def cca2ToCPAWithNullDecrypt {Msg Out : Type} (encOut : Out ↪ List Bool)
    (adv : CCA2AdversaryOf Msg) : AdversaryOf Msg where
  choose n pk := Prod.fst <$> (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (cca2Phase1Oracle encOut (fun _ _ _ => none) n [])) (adv.choose n pk)).run ()
  guess n state ct := Prod.fst <$> (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (cca2Phase2Oracle encOut (fun _ _ _ => none) n [] ct)) (adv.guess n state ct)).run ()

private theorem eval_cca2GameOn_nullDecrypt_eq_gameOn {Msg Out : Type} (encOut : Out ↪ List Bool)
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adv : CCA2AdversaryOf Msg) (bit : Bool) (n : ℕ) :
    ProbComp.eval (cca2GameOn valid encOut keyGen encrypt (fun _ _ _ => none) adv bit n) =
      ProbComp.eval (gameOn valid keyGen encrypt (cca2ToCPAWithNullDecrypt encOut adv) bit n) := by
  simp only [cca2GameOn, gameOn, cca2ToCPAWithNullDecrypt, ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun keys _ => ?_
  have h1 : cca2Phase1Oracle encOut (fun _ _ _ => none) n keys.2 =
      cca2Phase1Oracle encOut (fun _ _ _ => none) n [] := rfl
  have h2 : ∀ ct, cca2Phase2Oracle encOut (fun _ _ _ => none) n keys.2 ct =
      cca2Phase2Oracle encOut (fun _ _ _ => none) n [] ct := fun _ => rfl
  simp only [h1, h2, ProbComp.eval_map, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ch _ => ?_
  dsimp only [Function.comp_def]
  by_cases hv : valid n keys.1 ch.1.msg₀ ch.1.msg₁
  · cases bit <;> simp [hv, ProbComp.eval_bind, ProbComp.eval_map]
  · simp [hv]

/-- Unconditional single-challenge 1CCA upper bound for the non-decryptable scheme
`(leakyKeyGen, leakyBitEncrypt k, fun _ _ _ => none)`: every `1CCA` adversary (regardless of
runtime or decryption query count) has distinguishing advantage at most `((2 : ℝ≥0) ^ k)⁻¹`. -/
theorem advantage_cca2GameOn_leakyBitEncrypt_le (k : ℕ)
    (valid : ℕ → List Bool → Bool → Bool → Bool) (adv : CCA2Adversary) (n : ℕ) :
    Game.advantage
      (ProbComp.eval
        (cca2GameOn valid encBool leakyKeyGen (leakyBitEncrypt k) (fun _ _ _ => none) adv false n))
      (ProbComp.eval
        (cca2GameOn valid encBool leakyKeyGen (leakyBitEncrypt k) (fun _ _ _ => none) adv true n)) ≤
      ((2 : ℝ≥0) ^ k)⁻¹ := by
  rw [eval_cca2GameOn_nullDecrypt_eq_gameOn encBool valid leakyKeyGen (leakyBitEncrypt k) adv
      false n,
    eval_cca2GameOn_nullDecrypt_eq_gameOn encBool valid leakyKeyGen (leakyBitEncrypt k) adv
      true n]
  exact leakyBitEncrypt_singleChallenge_indistinguishableWithin k valid n () _ trivial

/-- Strict-PPT `0`-decryption-query `qR`-round interleaved attacker against `leakyBitEncrypt k`:
each round submits `.challenge false true` and carries `[hit]` in its state word once `[true]` is
observed (`lastReply == [true, true]`). -/
@[expose] def interleavedMultiLeakAdversary (qR : ℕ → ℕ) : InterleavedCCA2Adversary where
  numRounds := qR
  step _ _ state lastReply :=
    pure (.challenge false true, [state.headD false || (lastReply == [true, true])])
  finish _ _ state lastReply :=
    pure (state.headD false || (lastReply == [true, true]))

/-- Uniform strict oracle PPT certificate for `interleavedMultiLeakAdversary qR` whenever `qR` is
computable in polynomial time on unary `n`. -/
theorem isPPT_interleavedMultiLeakAdversary {qR : ℕ → ℕ}
    (hqR : ComputableInPolyTime qR encUnary encUnary) :
    (interleavedMultiLeakAdversary qR).IsPPT where
  numRounds := hqR
  step := by realize_ppt [interleavedMultiLeakAdversary]
  finish := by realize_ppt [interleavedMultiLeakAdversary]
  step_length_le := by
    refine ⟨(encProd (encCCAQuery encBool) encBits (.challenge false true, [true])).length + 1,
      0, fun n pk state lastReply out hout => ?_⟩
    have hout' :
        out = (.challenge false true, [state.headD false || (lastReply == [true, true])]) := by
      simpa [interleavedMultiLeakAdversary] using hout
    subst hout'
    simp only [length_encProd, encCCAQuery_apply, CCAQuery.toOptionPair, encSilentOption,
      encBits_apply, Nat.pow_zero, Nat.mul_one]
    cases state.headD false || (lastReply == [true, true]) <;> decide

/-- `interleavedMultiLeakAdversary qR` executes at most `qR n` rounds and makes `0` decryption
queries in every round and in `finish`. -/
theorem isQueryBounded_interleavedMultiLeakAdversary (qR : ℕ → ℕ) :
    (interleavedMultiLeakAdversary qR).IsQueryBounded qR (fun _ => 0) (fun _ => 0) where
  numRounds_le _ := le_rfl
  step _ _ _ _ := OracleComp.IsCostBounded.pure _ 0
  finish _ _ _ _ := OracleComp.IsCostBounded.pure _ 0

private theorem eval_interleavedCca2Game_multiLeak_eq_lorGame (k : ℕ) (qR : ℕ → ℕ) (bit : Bool)
    (n : ℕ) :
    ProbComp.eval (interleavedCca2Game encBool leakyKeyGen (leakyBitEncrypt k) (fun _ _ _ => none)
      (interleavedMultiLeakAdversary qR) bit n) =
      ProbComp.eval (lorGame leakyKeyGen (leakyBitEncrypt k) qR lorAnyLeakAdversary bit n) := by
  let step₁ := interleavedRoundStep (fun _ _ _ _ => true) encBool (leakyBitEncrypt k)
    (fun _ _ _ => none) (interleavedMultiLeakAdversary qR) n [] [] bit
  let step₂ := lorStep (leakyBitEncrypt k) lorAnyLeakAdversary n [] bit
  let latch (st : InterleavedLoopState) : Bool :=
    st.state.headD false || (st.lastReply == [true, true])
  let rep (st : InterleavedLoopState) : List Bool × List (List Bool) := ([], st.forbidden)
  let inv (_ : ℕ) (st : InterleavedLoopState) : Prop := latch st = st.forbidden.contains [true]
  have hstep : ∀ i < qR n, ∀ st, inv i st →
      PMF.RepInv (ProbComp.eval (step₁ st)) (ProbComp.eval (step₂ (rep st))) rep (inv (i + 1)) := by
    intro i _ st hinv
    have h₁ : ProbComp.eval (step₁ st) = (ProbComp.eval (leakyBitEncrypt k n [] bit)).map
        fun ct => (⟨[latch st], true :: ct, ct :: st.forbidden⟩ : InterleavedLoopState) := by
      simp [step₁, interleavedRoundStep, interleavedMultiLeakAdversary,
        interleavedCcaFunctionOracle, interleavedCcaOracle, encodeCCAResponseWord, latch]
    have h₂ : ProbComp.eval (step₂ (rep st)) = (ProbComp.eval (leakyBitEncrypt k n [] bit)).map
        fun ct => ([], ct :: st.forbidden) := by
      simp [step₂, lorStepOn, lorAnyLeakAdversary, rep]
    rw [h₁, h₂]
    refine (PMF.RepInv.of_eq (PMF.map_id _)).map fun ct _ _ => ⟨rfl, ?_⟩
    simp only [inv, latch, List.headD_cons, hinv, List.contains_cons, Bool.or_comm]
    congr 1
    simp [eq_comm]
  have hiter := PMF.RepInv.iterate (step₁ := fun st => ProbComp.eval (step₁ st))
    (step₂ := fun p => ProbComp.eval (step₂ p)) (rep := rep) inv
    (init := initInterleavedLoopState) (init₂ := ([], []))
    rfl (by simp [inv, latch, initInterleavedLoopState]) hstep
  have hiterEq :
      (Nat.iterate (fun d => d.bind fun st => ProbComp.eval (step₁ st)) (qR n)
          (PMF.pure initInterleavedLoopState)).bind (fun st => PMF.pure (latch st)) =
        (Nat.iterate (fun d => d.bind fun p => ProbComp.eval (step₂ p)) (qR n)
          (PMF.pure ([], []))).bind (fun p => PMF.pure (p.2.contains [true])) := by
    calc
      _ = PMF.map ((fun p : List Bool × List (List Bool) => p.2.contains [true]) ∘ rep)
          ((fun d => d.bind fun st => ProbComp.eval (step₁ st))^[qR n]
            (PMF.pure initInterleavedLoopState)) :=
        PMF.bind_congr_on_support _ _ _ fun st hst => by
          have hin : latch st = st.forbidden.contains [true] := hiter.support_inv st hst
          simp [hin, rep]
      _ = _ := by rw [← PMF.map_comp, hiter.map_eq]; rfl
  have hfin (a : InterleavedLoopState) :
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (interleavedDecryptOracle encBool (fun _ _ _ => none) n [] a.forbidden))
        ((interleavedMultiLeakAdversary qR).finish n [] a.state a.lastReply)).run ()).eval.bind
        (fun x => PMF.pure x.1) = PMF.pure (latch a) := by
    simp [interleavedMultiLeakAdversary, latch]
  have hst0 : (lorAnyLeakAdversary.start n []).eval = PMF.pure [] := by
    simp [lorAnyLeakAdversary]
  have hguess (p : List Bool × List (List Bool)) :
      (lorAnyLeakAdversary.guess n p.1 p.2).eval = PMF.pure (p.2.contains [true]) := by
    simp [lorAnyLeakAdversary]
  have hnum : (interleavedMultiLeakAdversary qR).numRounds n = qR n := rfl
  simpa only [interleavedCca2Game, interleavedCca2GameOn, lorGame, lorGameOn, lorDistinguisherOn,
    lorRunOn, leakyKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    ProbComp.eval_iterate, hfin, hst0, hguess, hnum] using hiterEq

/-- Exact `qR n`-round `interleavedCca2Game` advantage of `interleavedMultiLeakAdversary qR` against
the non-decryptable scheme `(leakyKeyGen, leakyBitEncrypt k, fun _ _ _ => none)`:
`1 - (1 - 2⁻ᵏ) ^ qR n`. -/
theorem advantage_interleavedCca2GameOn_multiLeak_eq (k : ℕ) (qR : ℕ → ℕ) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (interleavedCca2Game encBool leakyKeyGen (leakyBitEncrypt k)
        (fun _ _ _ => none) (interleavedMultiLeakAdversary qR) false n))
      (ProbComp.eval (interleavedCca2Game encBool leakyKeyGen (leakyBitEncrypt k)
        (fun _ _ _ => none) (interleavedMultiLeakAdversary qR) true n)) =
      1 - (1 - ((2 : ℝ≥0) ^ k)⁻¹) ^ qR n := by
  rw [eval_interleavedCca2Game_multiLeak_eq_lorGame k qR false n,
    eval_interleavedCca2Game_multiLeak_eq_lorGame k qR true n]
  exact advantage_lorGame_leakyBitEncrypt_eq k qR n

end Cslib.Crypto.Encryption
