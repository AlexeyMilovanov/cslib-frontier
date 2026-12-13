/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.KeyChain.CoinTape
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases

/-!
# Saved tapes for the link guessing stage

The replay decodes the original saved state and preserves its public keys and the challenge.
Its parameter-only coin law applies to valid active contexts or to the rejected context.
Support of the original choice sampler supplies the validity conditions.

## Main definitions

* `Cslib.Crypto.Homomorphic.Scheme.guessLinkCoins`: deterministic replay of the original guess.

## Main results

* `Cslib.Crypto.Homomorphic.Scheme.chooseLinkAt_support`: supported choices retain valid keys
  and a valid selected secret bit, or are the original rejection.
* `Cslib.Crypto.Homomorphic.Scheme.eval_guessLink_active_eq_map_coins`: the active guess law.
* `Cslib.Crypto.Homomorphic.Scheme.computableInPolyTime_guessLinkCoins`: total native replay.
-/

public section

namespace Cslib.Crypto.Homomorphic.Scheme

open Probability Turing.MultiTapeTM

/-- Every original choice is rejected or records the sampled keys and a genuine secret bit.
In particular, validity is derived from the sampler rather than assumed of every decoded word. -/
theorem chooseLinkAt_support (E : Scheme) (n beforeCount afterCount cut : ℕ)
    (challengePk : List Bool) (choice : Encryption.ChoiceOut Bool)
    (hchoice : choice ∈ (ProbComp.eval
      (E.chooseLinkAt n beforeCount afterCount cut challengePk)).support) :
    choice = rejectLinkChoice ∨ ∃ before predecessor after,
      before.length = beforeCount ∧ after.length = afterCount ∧
      (∀ key ∈ before ++ predecessor :: after, key ∈ (ProbComp.eval (E.keyGen n)).support) ∧
      cut < predecessor.2.length ∧
      choice =
        { msg₀ := predecessor.2.getD cut false, msg₁ := false,
          state := activeLinkState before predecessor challengePk after cut } := by
  supp_cases hchoice [chooseLinkAt, ProbComp.mem_support_replicate_iff,
      apply_ite ProbComp.eval] with
    ⟨before, ⟨hbeforeLength, hbeforeKeys⟩, predecessor, hpredecessor, after,
      ⟨hafterLength, hafterKeys⟩, ⟨hcut, rfl⟩ | ⟨_, rfl⟩⟩
  · exact Or.inr ⟨before, predecessor, after, hbeforeLength, hafterLength,
      fun key hkey => by grind, hcut, rfl⟩
  · exact Or.inl rfl

/-- Replay the actual guess, including total saved-state decoding and the inactive branch.
The test receives the original public artifact and its own independent suffix of the tape. -/
@[expose] def guessLinkCoins
    (evaluateEncrypt : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evaluateTest : (ℕ × List (List Bool) × List (List (List Bool))) → List Bool → Bool)
    (n encCoins capacity : ℕ) (state challenge tape : List Bool) : Bool :=
  let context := linkStateDecoder.decode state
  if context.active then
    let target := (context.challengePk, List.replicate context.predecessor.2.length false)
    let linkCoins := ((context.before.length + context.after.length + 1) * capacity - 1) * encCoins
    let links := spliceEncryptedKeyLinkCoins evaluateEncrypt n encCoins capacity
      context.before context.predecessor target context.after context.bitIndex challenge
      (tape.take linkCoins)
    evaluateTest (n, (context.before ++ context.predecessor :: target :: context.after).map
      Prod.fst, links) (tape.drop linkCoins)
  else false

/-- Exact replay on a valid active context. The test law is required only on public artifacts
that can arise from the actual splice, with no simulation conclusion among the hypotheses. -/
theorem eval_guessLink_active_eq_map_coins (E : Scheme)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (evaluateEncrypt : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evaluateTest : (ℕ × List (List Bool) × List (List (List Bool))) → List Bool → Bool)
    (n encCoins testCoins capacity : ℕ) (before : List (List Bool × List Bool))
    (predecessor : List Bool × List Bool) (targetKey : List Bool)
    (after : List (List Bool × List Bool)) (cut : ℕ) (challenge : List Bool)
    (hcut : cut < predecessor.2.length)
    (hwidth : ∀ key ∈ before ++ predecessor :: after, key.2.length ≤ capacity)
    (hencrypt : ∀ pk ∈ targetKey :: (before ++ predecessor :: after).map Prod.fst, ∀ bit,
      ProbComp.eval (E.encrypt n pk bit) =
        (BitString.uniformList encCoins).map (evaluateEncrypt (n, pk, bit)))
    (htest : ∀ links ∈ (ProbComp.eval (E.spliceEncryptedKeyLink n before predecessor
        (targetKey, List.replicate predecessor.2.length false) after cut challenge)).support,
      ProbComp.eval (test n
        ((before ++ predecessor :: (targetKey, List.replicate predecessor.2.length false) ::
          after).map Prod.fst, links)) = (BitString.uniformList testCoins).map
        (evaluateTest (n, (before ++ predecessor ::
          (targetKey, List.replicate predecessor.2.length false) :: after).map Prod.fst, links))) :
    ProbComp.eval (E.guessLink test n
      (activeLinkState before predecessor targetKey after cut) challenge) =
      (BitString.uniformList
        (((before.length + after.length + 1) * capacity - 1) * encCoins + testCoins)).map
        (guessLinkCoins evaluateEncrypt evaluateTest n encCoins capacity
          (activeLinkState before predecessor targetKey after cut) challenge) := by
  let target := (targetKey, List.replicate predecessor.2.length false)
  have hmem : ∀ key ∈ before ++ predecessor :: target :: after,
      key = target ∨ key ∈ before ++ predecessor :: after := fun key hkey => by grind
  have hsplice := E.eval_spliceEncryptedKeyLink_eq_map_coins evaluateEncrypt n encCoins
    capacity before predecessor target after cut challenge hcut
    (fun key hkey => (hmem key hkey).elim
      (fun h => by simpa [h, target] using hwidth predecessor (by simp)) (hwidth key))
    (fun key hkey bit => hencrypt key.1 ((hmem key hkey).elim
      (fun h => by simp [h, target]) (fun h => List.mem_cons_of_mem _ (List.mem_map_of_mem h))) bit)
  rw [guessLink_active, ProbComp.eval_bind,
    PMF.bind_congr_on_support _ _ _ htest, hsplice, PMF.bind_map]
  unfold guessLinkCoins
  simp only [Function.comp_def, linkStateDecoder_decode_active, ↓reduceIte]
  exact (BitString.uniformList_map_split _ _ _).symm

/-- Rejected coordinates ignore every tape and the supplied challenge. -/
@[simp] theorem guessLinkCoins_reject
    (evaluateEncrypt : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evaluateTest : (ℕ × List (List Bool) × List (List (List Bool))) → List Bool → Bool)
    (n encCoins capacity : ℕ) (challenge tape : List Bool) :
    guessLinkCoins evaluateEncrypt evaluateTest n encCoins capacity rejectLinkState
      challenge tape = false := by
  simp [guessLinkCoins]

/-- Deterministic replay is native polynomial time in the entire saved word, challenge, tape,
and unary budgets. This total certificate does not assume that the saved context is valid. -/
@[fun_prop] theorem computableInPolyTime_guessLinkCoins
    {evaluateEncrypt : (ℕ × List Bool × Bool) → List Bool → List Bool}
    {evaluateTest : (ℕ × List (List Bool) × List (List (List Bool))) → List Bool → Bool}
    (hencrypt : ComputableInPolyTime (fun (input, tape) => evaluateEncrypt input tape)
      (encProd (encProd encUnary (encProd encBits encBool)) encBits) encBits)
    (htest : ComputableInPolyTime (fun (input, tape) => evaluateTest input tape)
      (encProd (encProd encUnary (encProd (encList encBits) (encList (encList encBits))))
        encBits) encBool)
    {α : Type} {input : α ↪ List Bool} {n encCoins capacity : α → ℕ}
    {state challenge tape : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hcoins : ComputableInPolyTime encCoins input encUnary)
    (hcapacity : ComputableInPolyTime capacity input encUnary)
    (hstate : ComputableInPolyTime state input encBits)
    (hchallenge : ComputableInPolyTime challenge input encBits)
    (htape : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun a => guessLinkCoins evaluateEncrypt evaluateTest (n a)
      (encCoins a) (capacity a) (state a) (challenge a) (tape a)) input encBool := by
  polytime [guessLinkCoins]

end Cslib.Crypto.Homomorphic.Scheme
