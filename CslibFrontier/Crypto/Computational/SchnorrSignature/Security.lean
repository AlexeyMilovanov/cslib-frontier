/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SchnorrSignature.ForkPass
public import CslibFrontier.Crypto.Computational.SchnorrSignature.StatisticalROM
public import CslibFrontier.Crypto.Computational.SchnorrEavesdrop
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip

/-!
# Schnorr signatures are EUF-CMA secure under discrete log

This module proves that Schnorr signatures are EUF-CMA secure in the random-oracle model under the
discrete-logarithm assumption ([BonehShoup2023], Theorem 19.7 and Lemma 19.8;
[PointchevalStern2000]; [BellareNeven2006]):

```
theorem DiscreteLog.eufCma_schnorrNativeROMScheme
    (hDL : F.DiscreteLog fun n => PMF.pure (description n)) … :
    ROMSignature.EUFCMA (fun n => encBitString (width n))
      (fun n => F.schnorrNativeROMScheme n (description n) (width n))
```

`schnorrNativeROMScheme` is the scheme as its native algorithms run it, with the actual key
generator `schnorrSigKeyGen` and nonce sampler `sampleExp`. `ROMSignature.EUFCMA` says that every
uniform oracle-PPT word forger wins its EUF-CMA game `ROMSignature.wordEufCmaGame` (adaptive
signing queries, hash queries on arbitrary words, final-message freshness) with negligible
probability. The other premises fix a group family, one description per security parameter with
encoded descriptions of polynomial length, and a challenge width `w` computable in polynomial time
with `2 ^ w ≤ q` and negligible `2⁻ʷ`.

The discrete-logarithm adversary is the explicit program `schnorrForkingAdversary`. It samples the
forger's tape, `2B` strict-PPT simulated transcripts (`schnorrSimulatedTranscript`) and two banks of
`B + 1` uniform answers, where `B` is the forger's saved-coin call budget. It then runs the native
pass `schnorrForkPass` on the first bank, runs it again with the answers from the named index on
taken from the second bank, and outputs `extractNat` of the two forgeries when the fork succeeds.
`isPPTOn_schnorrForkingAdversary` certifies it as strict PPT from the forger's certificate, so
`F.DiscreteLog` applies to it.

The proof chains three direct steps, each about existing objects:

1. `exists_closeTo_wordEufCmaGame_schnorrNativeROMScheme` moves from the actual samplers to the
   typed word game within `(B + 1) / 2 ^ n`;
2. `succProbability_eufCmaGame_schnorrWordROMScheme_sampled_le` applies
   `succProbability_eufCmaGame_le_of_closeTo` directly to `FiatShamir.reduction`
   with the strict-PPT simulator's law (`schnorrSampledSimulate`), paying `2B / 2 ^ n` outside the
   square root;
3. `discreteLogGame_schnorrForkingAdversary` identifies that one-way game with the discrete-log game
   of the native adversary, through `map_eval_schnorrForkingAdversary` and the exact pass agreement
   `eval_schnorrForkPass`.

The group family fixes one description per security parameter.
It need not be computable: the discrete-logarithm game gives the description to the reduction, and
the saved-coin budget needs only its encoded length to be polynomial. Random setups are not
covered, because the existing game gives the forger only the public key.

## Main definitions

* `schnorrForkingAdversary`: the native two-pass forking discrete-logarithm adversary.
* `schnorrForkOutput`: its extraction step.

## Main results

* `isPPTOn_schnorrForkingAdversary`: the adversary is uniform strict PPT.
* `map_eval_schnorrForkingAdversary`: its output law is that of `FiatShamir.reduction` with the
  sampled simulator.
* `succProbability_eufCmaGame_schnorrWordROMScheme_sampled_le`: the concrete word-ROM bound
  targeting the strict-PPT simulator's law directly.
* `discreteLogGame_schnorrForkingAdversary`: its discrete-log game is that typed one-way game.
* `DiscreteLog.eufCma_schnorrNativeROMScheme`: EUF-CMA security under `F.DiscreteLog`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 19.2.2 (Theorem 19.7 and Lemma 19.8).
* [D. Pointcheval, J. Stern, *Security Arguments for Digital Signatures and Blind
  Signatures*][PointchevalStern2000].
* [M. Bellare, G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006], Lemma 1.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.SigmaProtocol Protocols.ROMSignature
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

/-- The output of the forking adversary from two native passes: when the first pass names a
query `j`, the second pass on answers spliced at `j` names `j` too, and the two answers at `j`
differ, the witness `extractNat` computed from the two challenges and responses; otherwise the
empty word. -/
@[expose] def schnorrForkOutput (d : F.Desc) (answers answers' : List (List Bool))
    (first second : ℕ × List Bool × List Bool) : List Bool :=
  let (index, challenge, response) := first
  let (index', challenge', response') := second
  if index ≠ 0 ∧ index' = index ∧ answers.getD (index - 1) [] ≠ answers'.getD (index - 1) [] then
    (extractNat (F.order d) (ofBits challenge) (ofBits response) (ofBits challenge')
      (ofBits response')).bits
  else []

/-- **The native forking discrete-logarithm adversary** built from a native forger's guarded
saved-coin replay ([BonehShoup2023], Lemma 19.8; [BellareNeven2006], Lemma 1). On the group
description `d` and an encoded public key, it samples the forger's tape, `2B` simulated
transcripts and two banks of `B + 1` uniform `w n`-bit answers, where `B` is the saved-coin
budget. It runs `schnorrForkPass` once, runs it again with the answers from the named index on
replaced, and extracts a discrete logarithm from the two forgeries. -/
noncomputable def schnorrForkingAdversary {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) := do
  let (d, pk) := input
  let budget := savedCoinBudget c e keyC keyD n
  let tape ← BitString.sampleList budget
  let transcripts ← OracleComp.replicate (budget + budget)
    (F.schnorrSimulatedTranscript n d pk (width n))
  let answers ← OracleComp.replicate (budget + 1) (BitString.sampleList (width n))
  let answers' ← OracleComp.replicate (budget + 1) (BitString.sampleList (width n))
  let first ← F.schnorrForkPass machine c e keyC keyD d ⟨n, pk, tape, ⟨transcripts, answers⟩⟩
  let second ← F.schnorrForkPass machine c e keyC keyD d
    ⟨n, pk, tape, ⟨transcripts, answers.take (first.1 - 1) ++ answers'.drop (first.1 - 1)⟩⟩
  return F.schnorrForkOutput d answers answers' first second

/-! ### Efficiency of the forking adversary -/

/-- The output step of the forking adversary is computable in polynomial time. -/
theorem computableInPolyTime_schnorrForkOutput :
    ComputableInPolyTime
      (fun (d, answers, answers', first, second) =>
        F.schnorrForkOutput d answers answers' first second)
      (encProd F.encDesc (encProd (encList encBits) (encProd (encList encBits)
        (encProd (encProd encUnary (encProd encBits encBits))
          (encProd encUnary (encProd encBits encBits))))))
      encBits := by
  have hofBits : ComputableInPolyTime ofBits encBits encNat := ComputableInPolyTime.bitsToNat
  unfold schnorrForkOutput
  realize_ppt

/-- **The forking adversary is uniform strict PPT** whenever the challenge width is computable in
polynomial time. The forger enters only through its replay machine, whose full-input certificate
`isPPTOn_schnorrForkPass` is part of the native pass. -/
theorem isPPTOn_schnorrForkingAdversary {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => F.schnorrForkingAdversary machine c e keyC keyD width input.1 input.2) := by
  have hsim : IsPPTOn (encProd encUnary (encProd F.encDesc (encProd encBits encUnary)))
      encTranscript
      (fun x : ℕ × F.Desc × List Bool × ℕ =>
        F.schnorrSimulatedTranscript x.1 x.2.1 x.2.2.1 x.2.2.2) :=
    F.isPPTOn_schnorrSimulatedTranscript (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hpass := F.isPPTOn_schnorrForkPass machine c e keyC keyD
  have hout := F.computableInPolyTime_schnorrForkOutput
  unfold schnorrForkingAdversary
  realize_ppt

/-! ### The adversary's law -/

section Law

variable {F}

private theorem forkRunWords_eq {q m : ℕ} {M T Z Query : Type}
    (r : Option (Fin q) ×
      ((Option ℕ × ForkingReduction.Outcome M T (BitString m) Z) × List Query)) :
    forkRunWords r = (forkIndexCode r.1, List.ofFn r.2.1.2.challenge, r.2.1.2.response) := by
  obtain ⟨_, ⟨_, _⟩, _⟩ := r
  rfl

/-- Casting `schnorrForkOutput` on native pass indices `forkIndexCode idx₁` and `forkIndexCode idx₂`
to `ZMod (F.order d)` yields `extractNat` on a matching distinct-answer fork and `0` otherwise. -/
theorem ofBits_schnorrForkOutput_eq {m B : ℕ} (d : F.Desc)
    (answers answers' : Fin (B + 1) → BitString m)
    (idx₁ idx₂ : Option (Fin (B + 1))) (ch₁ z₁ ch₂ z₂ : List Bool) :
    (ofBits (F.schnorrForkOutput d ((List.ofFn answers).map List.ofFn)
        ((List.ofFn answers').map List.ofFn)
        (forkIndexCode idx₁, ch₁, z₁)
        (forkIndexCode idx₂, ch₂, z₂)) : ZMod (F.order d)) =
      match idx₁ with
      | none => 0
      | some j =>
        if idx₂ = some j ∧ answers j ≠ answers' j then
          extractNat (F.order d) (ofBits ch₁) (ofBits z₁) (ofBits ch₂) (ofBits z₂)
        else 0 := by
  simp only [schnorrForkOutput]
  rcases idx₁ with _ | j
  · simp [forkIndexCode, ofBits]
  · have hget (a : Fin (B + 1) → BitString m) :
        ((List.ofFn a).map List.ofFn).getD (forkIndexCode (some j) - 1) [] = List.ofFn (a j) := by
      simp only [forkIndexCode, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_ofFn, j.isLt, dite_true, Option.map_some,
        Option.getD_some]
    simp only [hget]
    rcases idx₂ with _ | j'
    · simp [forkIndexCode, ofBits]
    · by_cases hcond : j' = j ∧ answers j ≠ answers' j
      · obtain ⟨rfl, hne⟩ := hcond
        have hne' : List.ofFn (answers j') ≠ List.ofFn (answers' j') :=
          fun h => hne (List.ofFn_injective h)
        have hlhs : forkIndexCode (some j') ≠ 0 ∧ forkIndexCode (some j') =
            forkIndexCode (some j') ∧ List.ofFn (answers j') ≠ List.ofFn (answers' j') :=
          ⟨by simp [forkIndexCode], rfl, hne'⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hlhs),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, hne⟩), ofBits_bits]
      · have hl : ¬(forkIndexCode (some j) ≠ 0 ∧ forkIndexCode (some j') =
            forkIndexCode (some j) ∧ List.ofFn (answers j) ≠ List.ofFn (answers' j)) :=
          fun ⟨_, h₂, h₃⟩ =>
            hcond ⟨Fin.ext (by simpa [forkIndexCode] using h₂), fun h => h₃ (by rw [h])⟩
        have hr : ¬(some j' = some j ∧ answers j ≠ answers' j) := fun ⟨h₁, h₂⟩ =>
          hcond ⟨Option.some_injective _ h₁, h₂⟩
        simp only [hl, hr, ite_false]
        simp [ofBits]

/-- Two-pass native-to-typed equivalence at fixed `(s, answers, answers')`: for any deterministic
forking algorithm `alg` and any native pass whose evaluation on `(List.ofFn ans).map List.ofFn` is
`forkRunWords (alg s ans)`, splicing at the first pass's returned index and reading
`schnorrForkOutput` as a scalar agrees pointwise with `Probability.Forking.onTapes alg` followed by
`extractNat`. -/
theorem eval_schnorrTwoPassFork_of_pass {m B : ℕ} {Coins M T Query : Type} (d : F.Desc)
    (alg : Coins → (Fin (B + 1) → BitString m) →
      Option (Fin (B + 1)) ×
        ((Option ℕ × ForkingReduction.Outcome M T (BitString m) (List Bool)) × List Query))
    (s : Coins) (answers answers' : Fin (B + 1) → BitString m)
    (pass : List (List Bool) → ProbComp (ℕ × List Bool × List Bool))
    (hpass : ∀ ans : Fin (B + 1) → BitString m,
      ProbComp.eval (pass ((List.ofFn ans).map List.ofFn)) = PMF.pure (forkRunWords (alg s ans))) :
    ((ProbComp.eval (pass ((List.ofFn answers).map List.ofFn))).bind fun first =>
      (ProbComp.eval (pass (((List.ofFn answers).map List.ofFn).take (first.1 - 1) ++
        ((List.ofFn answers').map List.ofFn).drop (first.1 - 1)))).bind fun second =>
      PMF.pure (ofBits (F.schnorrForkOutput d ((List.ofFn answers).map List.ofFn)
        ((List.ofFn answers').map List.ofFn) first second) : ZMod (F.order d))) =
      PMF.pure (match Probability.Forking.onTapes alg s answers answers' with
        | none => 0
        | some (_, ((_, outcome), _), ((_, outcome'), _)) =>
          extractNat (F.order d) (ofBits (List.ofFn outcome.challenge)) (ofBits outcome.response)
            (ofBits (List.ofFn outcome'.challenge)) (ofBits outcome'.response)) := by
  rw [hpass answers, PMF.pure_bind, take_append_drop_forkRunWords, hpass _, PMF.pure_bind]
  congr 1
  simp only [Probability.Forking.onTapes, forkRunWords_eq, ofBits_schnorrForkOutput_eq]
  rcases (alg s answers).1 with _ | j
  · rfl
  · simp only [Option.getD_some]
    split_ifs <;> rfl

/-- **The native forking adversary realizes the typed forking reduction** with the sampled
simulator: on a canonical public key, its output read as a scalar has exactly the law of
`FiatShamir.reduction` for `schnorrWordROMScheme`, the decoded saved-coin forger and
`schnorrSampledSimulate`, with call budgets `B` and `B`. -/
theorem map_eval_schnorrForkingAdversary {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (d : F.Desc) (u : F.Carrier d) :
    (ProbComp.eval (F.schnorrForkingAdversary machine c e keyC keyD width n (d, F.encode d u))).map
        (fun guess => (ofBits guess : ZMod (F.order d))) =
      FiatShamir.reduction (encProd encBits encBits) (F.schnorrWordSigma d (width n))
        (schnorrSampledSimulate n d) (F.schnorrWordExtract d) 0
        (F.schnorrDecodedForger d (savedCoinForger machine (encBitString (width n))
          c e keyC keyD n))
        (savedCoinBudget c e keyC keyD n) (savedCoinBudget c e keyC keyD n) u := by
  simp only [schnorrForkingAdversary, BitString.eval_sampleList,
    eval_replicate_schnorrSimulatedTranscript, ProbComp.eval_replicate_sampleList,
    FiatShamir.reduction, Probability.Forking.fork, FiatShamir.coins, pmf_norm]
  refine congrArg _ (funext fun tape => congrArg _ (funext fun transcripts =>
    congrArg _ (funext fun answers => congrArg _ (funext fun answers' => ?_))))
  rw [eval_schnorrTwoPassFork_of_pass d
    (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString (width n)))
      (savedCoinBudget c e keyC keyD n + 1)
      (FiatShamir.forkingProgram (encProd encBits encBits) (F.schnorrWordSigma d (width n))
        (F.schnorrDecodedForger d (savedCoinForger machine (encBitString (width n))
          c e keyC keyD n))))
    (u, tape, List.ofFn transcripts) answers answers'
    (fun bank : List (List Bool) => F.schnorrForkPass machine c e keyC keyD d
      ⟨n, F.encode d u, tape, ⟨(List.ofFn transcripts).map transcriptWords, bank⟩⟩)
    (fun ans => eval_schnorrForkPass F machine c e keyC keyD n d u tape
      (List.ofFn transcripts) (by simp) ans (Classical.arbitrary _))]
  cases Probability.Forking.onTapes
      (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString (width n)))
        (savedCoinBudget c e keyC keyD n + 1)
        (FiatShamir.forkingProgram (encProd encBits encBits) (F.schnorrWordSigma d (width n))
          (F.schnorrDecodedForger d (savedCoinForger machine (encBitString (width n))
            c e keyC keyD n))))
      (u, tape, List.ofFn transcripts) answers answers' <;>
    rfl

/-! ### The statistical step -/

/-- The strict-PPT simulator's conversations are within `2⁻ⁿ` of the perfect simulator's. -/
theorem closeTo_simulateConversation_schnorrSampledSimulate (n : ℕ) (d : F.Desc) {m : ℕ}
    (u : F.Carrier d) :
    CloseTo (simulateConversation (F.schnorrWordSimulate d (m := m)) u)
      (simulateConversation (schnorrSampledSimulate n d (m := m)) u) (1 / 2 ^ n : ℝ≥0) := by
  unfold simulateConversation
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine CloseTo.bind_right _ fun c _ => CloseTo.bind_left ?_ _
  have h := (F.closeTo_uniform_sampleExp n d).map fun z : ZMod (F.order d) =>
    (F.encode d (z • F.generator d - (ofBits (List.ofFn c) : ZMod (F.order d)) • u), z.val.bits)
  simp only [schnorrWordSimulate, schnorrSampledSimulate, PMF.map_comp,
    Function.comp_def] at h ⊢
  exact h

/-- **The native adversary's discrete-log game is the typed one-way game** of the forking
reduction with the strict-PPT simulator's law, at a deterministic group description. -/
theorem discreteLogGame_schnorrForkingAdversary {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (description : ℕ → F.Desc) (n : ℕ) :
    F.discreteLogGame (fun n => PMF.pure (description n))
        (F.schnorrForkingAdversary machine c e keyC keyD width) n =
      oneWayGame (schnorrKeyGen (F.generator (description n)))
        (fun α u => α • F.generator (description n) = u)
        (FiatShamir.reduction (encProd encBits encBits)
          (F.schnorrWordSigma (description n) (width n))
          (schnorrSampledSimulate n (description n)) (F.schnorrWordExtract (description n)) 0
          (F.schnorrDecodedForger (description n)
            (savedCoinForger machine (encBitString (width n)) c e keyC keyD n))
          (savedCoinBudget c e keyC keyD n) (savedCoinBudget c e keyC keyD n)) := by
  rw [oneWayGame_schnorrKeyGen_eq]
  simp only [discreteLogGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
  refine congrArg _ (funext fun α => ?_)
  rw [← map_eval_schnorrForkingAdversary machine c e keyC keyD width n (description n),
    PMF.map_comp, ← PMF.bind_pure_comp]
  rfl

/-- **Direct finite-query word-ROM bound targeting the strict-PPT simulator's law**: replaces
`schnorrWordSimulate` by `schnorrSampledSimulate` before the forking reduction, paying
`(Qs + Qro) / 2 ^ n` outside the square root. -/
theorem succProbability_eufCmaGame_schnorrWordROMScheme_sampled_le (n : ℕ) (d : F.Desc)
    {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString m))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    (Game.succProbability (eufCmaGame (F.schnorrWordROMScheme d m) A) : ℝ) ≤
      Qs * (Qs + Qro) / F.order d + (Qs + Qro) / 2 ^ n + (Qro + 1) / 2 ^ m +
        √((Qro + 1) * Game.succProbability (oneWayGame (schnorrKeyGen (F.generator d))
          (fun α u => α • F.generator d = u)
          (FiatShamir.reduction (encProd encBits encBits) (F.schnorrWordSigma d m)
            (schnorrSampledSimulate n d) (F.schnorrWordExtract d) 0 A Qs Qro))) := by
  have hq : (F.order d : ℝ≥0) ≠ 0 := by exact_mod_cast (F.prime_order d).ne_zero
  have h := succProbability_eufCmaGame_le_of_closeTo (P := F.schnorrWordSigma d m)
    (δ := (F.order d : ℝ≥0)⁻¹) (δsim := (1 / 2 ^ n : ℝ≥0)) (encProd encBits encBits)
    (fun _ h => mem_support_schnorrKeyGen h)
    ((F.schnorrWordSigma_specialSoundness d hm).specialSoundOn (schnorrKeyGen (F.generator d)))
    (F.schnorrWordSigma_specialHVZK d m)
    (fun key _ => closeTo_simulateConversation_schnorrSampledSimulate n d key.2)
    (fun key _ t => by
      rw [ENNReal.coe_inv hq, ENNReal.coe_natCast]
      exact F.schnorrWordSigma_commit_map_fst_le d m key.1 key.2 t) 0 A hA
  simpa only [schnorrWordROMScheme, NNReal.coe_inv, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_ofNat, ← div_eq_mul_inv, mul_one_div,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using h

end Law

/-! ### Security under the discrete-logarithm assumption -/

variable {F} in
/-- **Schnorr signatures are EUF-CMA secure in the random-oracle model under the
discrete-logarithm assumption** ([BonehShoup2023], Theorem 19.7 and Lemma 19.8;
[PointchevalStern2000]; [BellareNeven2006]). Fix a group family `description`, one description
per security parameter with encoded length polynomial in `n`, and a challenge width `w` computable
in polynomial time with `2 ^ w n ≤ q` and negligible `1 / 2 ^ w n`. If discrete logarithms are
hard for the setup `fun n => PMF.pure (description n)`, then the native Schnorr scheme with
`w n`-bit challenges is EUF-CMA secure in the random-oracle model: every uniform oracle-PPT word
forger wins `ROMSignature.wordEufCmaGame` with negligible probability. The game uses the actual key
generator `schnorrSigKeyGen` and nonce sampler `sampleExp`, adaptive signing queries, hash queries
on arbitrary words, and final-message freshness.

The premises are the discrete-logarithm assumption and the parameter side conditions; the
forger's certificate is part of `ROMSignature.EUFCMA`. The proof applies `F.DiscreteLog` to the
explicit two-pass adversary `schnorrForkingAdversary`, whose certificate
`isPPTOn_schnorrForkingAdversary` is derived from the forger's, using
`succProbability_eufCmaGame_schnorrWordROMScheme_sampled_le` and
`discreteLogGame_schnorrForkingAdversary`.
The family need not be computable, because the discrete-logarithm game gives the description to the
reduction. Random setups are not covered: the game gives the forger only the public key. -/
theorem DiscreteLog.eufCma_schnorrNativeROMScheme {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0)) :
    ROMSignature.EUFCMA (fun n => encBitString (width n))
      (fun n => F.schnorrNativeROMScheme n (description n) (width n)) := by
  refine ROMSignature.EUFCMA.of_negligible fun program hprogram => ?_
  obtain ⟨k, Control, hfinite, machine, c, e, keyC, keyD, -, hgame⟩ :=
    F.exists_closeTo_wordEufCmaGame_schnorrNativeROMScheme description hdescription width hprogram
  have hadversary := F.isPPTOn_schnorrForkingAdversary machine c e keyC keyD hwidth
  have hbreak := hDL _ hadversary
  have hbudget := polynomiallyBounded_savedCoinBudget c e keyC keyD
  have hbound : ∀ n, (Game.succProbability (wordEufCmaGame (encBitString (width n))
      (F.schnorrNativeROMScheme n (description n) (width n)) (program n)) : ℝ) ≤
      savedCoinBudget c e keyC keyD n *
          (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) / 2 ^ width n +
        (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) / 2 ^ n +
        (savedCoinBudget c e keyC keyD n + 1) / 2 ^ width n +
        √((savedCoinBudget c e keyC keyD n + 1) *
          Game.succProbability (F.discreteLogGame (fun n => PMF.pure (description n))
            (F.schnorrForkingAdversary machine c e keyC keyD width) n)) +
        (savedCoinBudget c e keyC keyD n + 1) / 2 ^ n := by
    intro n
    obtain ⟨hcall, hclose⟩ := hgame n
    have hworld := Game.coe_succProbability_le_add_of_advantage_le
      (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hclose))
    have hforgery := succProbability_eufCmaGame_schnorrWordROMScheme_sampled_le n (description n)
      (hwq n) _ (F.callBounded_schnorrDecodedForger (description n) hcall)
    rw [← discreteLogGame_schnorrForkingAdversary machine c e keyC keyD width description n]
      at hforgery
    have hq : (savedCoinBudget c e keyC keyD n *
        (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) : ℝ) /
          F.order (description n) ≤
        savedCoinBudget c e keyC keyD n *
          (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) / 2 ^ width n := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast hwq n
    have hδ : ((((savedCoinBudget c e keyC keyD n + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) : ℝ) =
        (savedCoinBudget c e keyC keyD n + 1) / 2 ^ n := by
      push_cast
      ring
    rw [hδ] at hworld
    linarith
  negligible using hbound

end Cslib.Crypto.PrimeOrderGroupFamily
