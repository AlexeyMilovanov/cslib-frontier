/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.CCA
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.List.TakeQuantifiers
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Malleable encryption is not CCA secure

A public-key scheme is *malleable* when anyone can transform a ciphertext into a different
ciphertext whose plaintext is a known function of the original one. Such a scheme is not CCA
secure: the adversary asks the Phase 2 decryption oracle to decrypt the transformed challenge, which
the oracle must answer because it differs from the challenge, and reads off the hidden bit
([BonehShoup2023], Section 12.2.1, pp. 469–470, which describes this adversary and notes that it has
advantage `1`).

`maulAdversary msg₀ msg₁ maul target` is that adversary for the single-challenge game
`Encryption.cca2GameOn`. Phase 1 makes no query, chooses `(msg₀ n pk, msg₁ n pk)` and saves the
public key. Phase 2 queries the decryption oracle once, on `maul n pk ct`, and outputs whether the
reply is the word `target n pk`, reading only a reply prefix one bit longer than `target n pk`.
A scheme instantiates it by supplying its transformation and the reply that world `1` produces.

## Main definitions

* `Cslib.Crypto.Encryption.maulAdversary`: the one-query malleability adversary.

## Main results

* `Cslib.Crypto.Encryption.isPPT_maulAdversary`,
  `Cslib.Crypto.Encryption.isQueryBounded_maulAdversary`: the adversary is strict oracle PPT
  when its message choices, transformation and target are polynomial-time, and makes `0` Phase 1
  queries and at most `1` Phase 2 query.
* `Cslib.Crypto.Encryption.runWith_maulAdversary_guess`: running Phase 2 of `maulAdversary`
  against a pure query-answering oracle.
* `Cslib.Crypto.Encryption.eval_cca2GameOn_maulAdversary`: if the challenge pair is admissible
  under every honest public key, and on every honest key pair and challenge ciphertext of world
  `bit` the transformation changes the ciphertext and its decryption encodes to `target` exactly
  when `bit = true`, then world `bit` outputs `bit` with probability `1`. The decryption need not
  change, as in `Encryption.advantage_cca2GameOn_sloppyAdversary`.
* `Cslib.Crypto.Encryption.not_indcca2On_of_maulAdversary`: under these conditions at every
  parameter, the scheme fails `INDCCA2On`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 12.1 (Attack Game 12.1, Definition 12.2, pp. 467–468) and
  Section 12.2.1 (pp. 469–470).
-/

public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM

/-- **The one-query malleability adversary** ([BonehShoup2023], Section 12.2.1, pp. 469–470).
Phase 1 makes no query, chooses `(msg₀ n pk, msg₁ n pk)` and saves the public key `pk` as its
state. Phase 2 queries the decryption oracle once on `maul n pk ct` and outputs whether the reply
is `target n pk`; it reads only a reply prefix one bit longer than `target n pk`. -/
@[expose]
def maulAdversary {Msg : Type} (msg₀ msg₁ : ℕ → List Bool → Msg)
    (maul : ℕ → List Bool → List Bool → List Bool) (target : ℕ → List Bool → List Bool) :
    CCA2AdversaryOf Msg where
  choose n pk := pure { msg₀ := msg₀ n pk, msg₁ := msg₁ n pk, state := pk }
  guess n pk ct := do
    let reply ← List.take ((target n pk).length + 1) <$>
      ProbOracleComp.query ((), maul n pk ct)
    return reply == target n pk

/-- `maulAdversary` is strict oracle PPT whenever its message choices, transformation and target
are computable in polynomial time. -/
theorem isPPT_maulAdversary {Msg : Type} {encMsg : Msg ↪ List Bool}
    {msg₀ msg₁ : ℕ → List Bool → Msg} {maul : ℕ → List Bool → List Bool → List Bool}
    {target : ℕ → List Bool → List Bool}
    (hmsg₀ : ComputableInPolyTime (fun ⟨n, pk⟩ => msg₀ n pk) (encProd encUnary encBits) encMsg)
    (hmsg₁ : ComputableInPolyTime (fun ⟨n, pk⟩ => msg₁ n pk) (encProd encUnary encBits) encMsg)
    (hmaul : ComputableInPolyTime (fun ⟨n, pk, ct⟩ => maul n pk ct) encGuessInput encBits)
    (htarget : ComputableInPolyTime (fun ⟨n, pk⟩ => target n pk) (encProd encUnary encBits)
      encBits) :
    (maulAdversary msg₀ msg₁ maul target).IsPPT encMsg where
  choose := by realize_ppt [maulAdversary]
  guess := by realize_ppt [maulAdversary]

/-- The malleability attacker `maulAdversary` makes `0` Phase 1 decryption queries and at most `1`
Phase 2 decryption query. -/
theorem isQueryBounded_maulAdversary {Msg : Type} (msg₀ msg₁ : ℕ → List Bool → Msg)
    (maul : ℕ → List Bool → List Bool → List Bool) (target : ℕ → List Bool → List Bool) :
    (maulAdversary msg₀ msg₁ maul target).IsQueryBounded (fun _ => 0) (fun _ => 1) :=
  ⟨fun _ _ => .pure _ 0,
    fun _ _ _ => ProbOracleComp.isCostBounded_query_map_bind fun _ => .pure _ 0⟩

/-- Running Phase 2 (`guess`) of `maulAdversary` against any oracle answering query
`maul n pk ct` with `PMF.pure (reply, s)` returns `decide (reply = target n pk)` without
changing `s`. -/
theorem runWith_maulAdversary_guess {Msg State : Type} (msg₀ msg₁ : ℕ → List Bool → Msg)
    (maul : ℕ → List Bool → List Bool → List Bool) (target : ℕ → List Bool → List Bool)
    {oracle : Unit × List Bool → StateT State PMF (List Bool)} {n : ℕ} {pk ct : List Bool}
    {s : State} {reply : List Bool}
    (hquery : oracle ((), maul n pk ct) s = PMF.pure (reply, s)) :
    ProbOracleComp.runWith oracle ((maulAdversary msg₀ msg₁ maul target).guess n pk ct) s =
      PMF.pure (decide (reply = target n pk), s) := by
  simp only [maulAdversary, runWith_norm, hquery, pmf_norm, List.take_length_succ_beq]

private theorem maulAdversary_choose {Msg : Type} (msg₀ msg₁ : ℕ → List Bool → Msg)
    (maul : ℕ → List Bool → List Bool → List Bool) (target : ℕ → List Bool → List Bool)
    (n : ℕ) (pk : List Bool) :
    (maulAdversary msg₀ msg₁ maul target).choose n pk =
      pure { msg₀ := msg₀ n pk, msg₁ := msg₁ n pk, state := pk } :=
  rfl

/-- **A malleable scheme loses the 1CCA game with certainty** ([BonehShoup2023],
Section 12.2.1, pp. 469–470). Suppose the challenge pair of `maulAdversary` is admissible under
every honest public key and that, for every honest key pair and every challenge ciphertext `ct` of
world `bit`, the transformation `maul` changes `ct` and the decryption of `maul n pk ct` encodes to
`target` exactly when `bit = true`. Then world `bit` outputs `bit` with probability `1`. -/
theorem eval_cca2GameOn_maulAdversary {Msg Out : Type} {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encOut : Out ↪ List Bool} {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Out}
    {msg₀ msg₁ : ℕ → List Bool → Msg} {maul : ℕ → List Bool → List Bool → List Bool}
    {target : ℕ → List Bool → List Bool} {n : ℕ} {bit : Bool}
    (hvalid : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      valid n keys.1 (msg₀ n keys.1) (msg₁ n keys.1) = true)
    (hmaul : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ ct ∈ (ProbComp.eval
        (encrypt n keys.1 (if bit then msg₁ n keys.1 else msg₀ n keys.1))).support,
        maul n keys.1 ct ≠ ct ∧
          (encSilentOption encOut (decrypt n keys.2 (maul n keys.1 ct)) = target n keys.1 ↔
            bit = true)) :
    ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt
      (maulAdversary msg₀ msg₁ maul target) bit n) = PMF.pure bit := by
  simp only [cca2GameOn, maulAdversary_choose, ProbComp.eval_bind, runWith_norm, pmf_norm]
  rw [← PMF.bind_const (ProbComp.eval (keyGen n)) (PMF.pure bit)]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  simp only [hvalid keys hkeys, ↓reduceIte, ProbComp.eval_bind]
  rw [← PMF.bind_const (ProbComp.eval (encrypt n keys.1 _)) (PMF.pure bit)]
  refine PMF.bind_congr_on_support _ _ _ fun ct hct => ?_
  obtain ⟨hne, hiff⟩ := hmaul keys hkeys ct hct
  have hct' : (maul n keys.1 ct == ct) = false := beq_eq_false_iff_ne.mpr hne
  have hguess := runWith_maulAdversary_guess msg₀ msg₁ maul target
    (oracle := fun req s => ProbComp.eval (cca2Phase2Oracle encOut decrypt n keys.2 ct req s))
    (n := n) (pk := keys.1) (ct := ct) (s := ())
    (reply := encSilentOption encOut (decrypt n keys.2 (maul n keys.1 ct)))
    (by simp [cca2Phase2Oracle, hct'])
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, hguess]
  simp only [pmf_norm]
  exact congrArg PMF.pure (Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hiff))

/-- Under the hypotheses of `eval_cca2GameOn_maulAdversary` for both worlds, `maulAdversary` has
1CCA advantage exactly `1`. -/
theorem advantage_cca2GameOn_maulAdversary {Msg Out : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encOut : Out ↪ List Bool} {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Out}
    {msg₀ msg₁ : ℕ → List Bool → Msg} {maul : ℕ → List Bool → List Bool → List Bool}
    {target : ℕ → List Bool → List Bool} {n : ℕ}
    (hvalid : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      valid n keys.1 (msg₀ n keys.1) (msg₁ n keys.1) = true)
    (hmaul : ∀ bit, ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ ct ∈ (ProbComp.eval
        (encrypt n keys.1 (if bit then msg₁ n keys.1 else msg₀ n keys.1))).support,
        maul n keys.1 ct ≠ ct ∧
          (encSilentOption encOut (decrypt n keys.2 (maul n keys.1 ct)) = target n keys.1 ↔
            bit = true)) :
    Game.advantage
      (ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt
        (maulAdversary msg₀ msg₁ maul target) false n))
      (ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt
        (maulAdversary msg₀ msg₁ maul target) true n)) = 1 := by
  rw [eval_cca2GameOn_maulAdversary hvalid (hmaul false),
    eval_cca2GameOn_maulAdversary hvalid (hmaul true), Game.advantage_pure_false_left]
  simp [Game.succProbability]

/-- **A malleable scheme is not 1CCA secure** ([BonehShoup2023], Section 12.2.1, pp. 469–470):
if `maulAdversary msg₀ msg₁ maul target` has polynomial-time ingredients and satisfies the
hypotheses of `eval_cca2GameOn_maulAdversary` in both worlds at every parameter, then the scheme
fails `INDCCA2On valid encMsg encOut`. -/
theorem not_indcca2On_of_maulAdversary {Msg Out : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encMsg : Msg ↪ List Bool}
    {encOut : Out ↪ List Bool} {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Out}
    {msg₀ msg₁ : ℕ → List Bool → Msg} {maul : ℕ → List Bool → List Bool → List Bool}
    {target : ℕ → List Bool → List Bool}
    (hmsg₀ : ComputableInPolyTime (fun ⟨n, pk⟩ => msg₀ n pk) (encProd encUnary encBits) encMsg)
    (hmsg₁ : ComputableInPolyTime (fun ⟨n, pk⟩ => msg₁ n pk) (encProd encUnary encBits) encMsg)
    (hmaulPoly : ComputableInPolyTime (fun ⟨n, pk, ct⟩ => maul n pk ct) encGuessInput encBits)
    (htarget : ComputableInPolyTime (fun ⟨n, pk⟩ => target n pk) (encProd encUnary encBits)
      encBits)
    (hvalid : ∀ n, ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      valid n keys.1 (msg₀ n keys.1) (msg₁ n keys.1) = true)
    (hmaul : ∀ n bit, ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ ct ∈ (ProbComp.eval
        (encrypt n keys.1 (if bit then msg₁ n keys.1 else msg₀ n keys.1))).support,
        maul n keys.1 ct ≠ ct ∧
          (encSilentOption encOut (decrypt n keys.2 (maul n keys.1 ct)) = target n keys.1 ↔
            bit = true)) :
    ¬ INDCCA2On valid encMsg encOut keyGen encrypt decrypt := by
  intro hcca
  have hneg := hcca _ (isPPT_maulAdversary hmsg₀ hmsg₁ hmaulPoly htarget)
  simp only [advantage_cca2GameOn_maulAdversary (hvalid _) (hmaul _)] at hneg
  exact not_negligible_const one_ne_zero hneg

end Cslib.Crypto.Encryption
