/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Crypto.Computational.Encryption.CCA.AssociatedData
import CslibFrontier.Crypto.Computational.Encryption.CCA.Malleability

/-!
# Tests for 1CCA security with associated data

A client of `CslibFrontier.Crypto.Computational.Encryption.CCA.AssociatedData` on one fixture, the
*echo* scheme on words: the ciphertext of a message is the message, and decryption returns the
ciphertext. It is correct and, because it is malleable, not 1CCA secure.

* Used as an associated-data scheme that ignores its associated data, the echo scheme loses the
  1CCA-AD game to `adIgnoreAdversary` with advantage `1` at every parameter, so it satisfies
  neither `WordINDCCA2AD` nor, through `INDCCA2ADOf.indcca2ADOn`, `INDCCA2ADOf`.
* The *gated* echo scheme decrypts only under the empty associated data. Changing the associated
  data of the challenge gains nothing against it, since the reply is then `none` in both worlds.
  It still fails `WordINDCCA2AD`: at the empty associated data it is the echo scheme, so
  `INDCCA2ADOn.indcca2On` would make the echo scheme 1CCA secure. The same attack is run directly:
  the malleability adversary, sent through `CCA2AdversaryOf.toADFramed`, is strict oracle PPT and
  has 1CCA-AD advantage `1` against the gated scheme.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.CCAAssociatedData

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Encryption Turing.MultiTapeTM

/-! ### The echo scheme -/

private def echoKeyGen (_ : ℕ) : ProbComp (List Bool × List Bool) := pure ([], [])

private def echoEncrypt (_ : ℕ) (_ msg : List Bool) : ProbComp (List Bool) := pure msg

private def echoDecrypt (_ : ℕ) (_ ct : List Bool) : Option (List Bool) := some ct

private theorem echo_correct (n : ℕ) :
    (PKE.mk (echoKeyGen n) (echoEncrypt n) (echoDecrypt n)).Correct := by
  intro _ _ msg ct hct
  simp only [echoEncrypt, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hct
  simp [echoDecrypt, hct]

/-- The reply that the decryption oracle gives in world `1` to the malleability adversary below. -/
private def echoTarget : List Bool := encSilentOption encBits (some [true, false])

/-- Appending a bit to an echo ciphertext changes it, and the changed ciphertext decrypts to
`echoTarget` exactly in world `1`. -/
private theorem echo_maul (n : ℕ) (bit : Bool) (keys : List Bool × List Bool) (ct : List Bool)
    (hct : ct ∈ (ProbComp.eval
      (echoEncrypt n keys.1 (if bit then [true] else [false]))).support) :
    ct ++ [false] ≠ ct ∧
      (encSilentOption encBits (echoDecrypt n keys.2 (ct ++ [false])) = echoTarget ↔
        bit = true) := by
  simp only [echoEncrypt, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hct
  subst hct
  cases bit <;> simp [echoDecrypt, echoTarget]

private theorem computableInPolyTime_appendFalse :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2 ++ [false])
      encGuessInput encBits := by
  fun_prop

/-- The echo scheme is malleable, hence not 1CCA secure. -/
private theorem not_wordINDCCA2_echo : ¬ WordINDCCA2 echoKeyGen echoEncrypt echoDecrypt :=
  not_indcca2On_of_maulAdversary (msg₀ := fun _ _ => [false]) (msg₁ := fun _ _ => [true])
    (maul := fun _ _ ct => ct ++ [false]) (target := fun _ _ => echoTarget)
    (.const _) (.const _) computableInPolyTime_appendFalse (.const _)
    (fun _ _ _ => rfl) fun n bit keys _ ct hct => echo_maul n bit keys ct hct

/-! ### Associated data that decryption ignores -/

-- The adversary that changes the associated data of the challenge is strict oracle PPT and has
-- 1CCA-AD advantage `1` against the echo scheme at every parameter.
example (n : ℕ) :
    (adIgnoreAdversary encBool (fun _ _ => [false]) (fun _ _ => [true])
      (fun _ _ => false) (fun _ _ => true)
      (fun _ _ => encSilentOption encBits (some [true]))).IsPPT encBits encBool ∧
    Game.advantage
      (ProbComp.eval (cca2ADGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) encBool encBits
        echoKeyGen (fun m pk msg _ => echoEncrypt m pk msg) (fun m sk ct _ => echoDecrypt m sk ct)
        (adIgnoreAdversary encBool (fun _ _ => [false]) (fun _ _ => [true])
          (fun _ _ => false) (fun _ _ => true)
          (fun _ _ => encSilentOption encBits (some [true]))) false n))
      (ProbComp.eval (cca2ADGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) encBool encBits
        echoKeyGen (fun m pk msg _ => echoEncrypt m pk msg) (fun m sk ct _ => echoDecrypt m sk ct)
        (adIgnoreAdversary encBool (fun _ _ => [false]) (fun _ _ => [true])
          (fun _ _ => false) (fun _ _ => true)
          (fun _ _ => encSilentOption encBits (some [true]))) true n)) = 1 :=
  ⟨isPPT_adIgnoreAdversary encBool (.const _) (.const _) (.const _) (.const _) (.const _),
    advantage_cca2ADGameOn_ignoreAD_eq_one (echo_correct n) (fun _ _ => rfl)
      (fun _ _ => by simp) (fun _ _ => by simp)⟩

/-- The echo scheme, ignoring its associated data, is not 1CCA-AD secure under the equal-length
rule. -/
private theorem not_wordINDCCA2AD_echo :
    ¬ WordINDCCA2AD encBool echoKeyGen
      (fun m pk msg _ => echoEncrypt m pk msg) (fun m sk ct _ => echoDecrypt m sk ct) :=
  not_indcca2ADOn_ignoreAD (msg₀ := fun _ _ => [false]) (msg₁ := fun _ _ => [true])
    (ad₀ := fun _ _ => false) (ad₁ := fun _ _ => true)
    (.const _) (.const _) (.const _) (.const _) echo_correct
    (fun _ _ _ => rfl) (fun _ _ _ => by simp) (fun _ _ _ => by simp)

/-- The equal-length rule is a polynomial-time admissibility predicate, so the unrestricted notion
fails as well. -/
private theorem not_indcca2ADOf_echo :
    ¬ INDCCA2ADOf encBits encBool encBits echoKeyGen
      (fun m pk msg _ => echoEncrypt m pk msg) (fun m sk ct _ => echoDecrypt m sk ct) :=
  fun h => not_wordINDCCA2AD_echo (h.indcca2ADOn (by fun_prop))

/-! ### Associated data that decryption checks -/

/-- Encryption of the gated echo scheme: the ciphertext is the message. -/
private def gatedEncrypt (_ : ℕ) (_ msg _ : List Bool) : ProbComp (List Bool) := pure msg

/-- Decryption of the gated echo scheme: it returns the ciphertext under the empty associated
data and rejects under every other associated data. -/
private def gatedDecrypt (_ : ℕ) (_ ct ad : List Bool) : Option (List Bool) :=
  if ad = [] then some ct else none

-- At the empty associated data the gated scheme is the echo scheme, so it is not 1CCA-AD secure.
example : ¬ WordINDCCA2AD encBits echoKeyGen gatedEncrypt gatedDecrypt := fun h =>
  not_wordINDCCA2_echo (h.indcca2On []
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by simp [gatedDecrypt, echoDecrypt]))

-- The malleability adversary, with each query paired with the empty associated data, is strict
-- oracle PPT and has 1CCA-AD advantage `1` against the gated scheme.
example (n : ℕ) :
    ((maulAdversary (fun _ _ => [false]) (fun _ _ => [true]) (fun _ _ ct => ct ++ [false])
      (fun _ _ => echoTarget)).toADFramed encBits []).IsPPT encBits encBits ∧
    Game.advantage
      (ProbComp.eval (cca2ADGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) encBits encBits
        echoKeyGen gatedEncrypt gatedDecrypt
        ((maulAdversary (fun _ _ => [false]) (fun _ _ => [true]) (fun _ _ ct => ct ++ [false])
          (fun _ _ => echoTarget)).toADFramed encBits []) false n))
      (ProbComp.eval (cca2ADGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) encBits encBits
        echoKeyGen gatedEncrypt gatedDecrypt
        ((maulAdversary (fun _ _ => [false]) (fun _ _ => [true]) (fun _ _ ct => ct ++ [false])
          (fun _ _ => echoTarget)).toADFramed encBits []) true n)) = 1 := by
  refine ⟨CCA2AdversaryOf.IsPPT.toADFramed
    (isPPT_maulAdversary (.const _) (.const _) computableInPolyTime_appendFalse (.const _)), ?_⟩
  have hgame := fun bit => eval_cca2ADGameOn_toADFramed
    (fun _ _ m₀ m₁ => m₀.length == m₁.length) encBits [] encBits
    echoKeyGen echoEncrypt gatedEncrypt echoDecrypt gatedDecrypt
    (maulAdversary (fun _ _ => [false]) (fun _ _ => [true]) (fun _ _ ct => ct ++ [false])
      (fun _ _ => echoTarget)) bit n (fun _ _ _ => rfl)
    (fun _ _ _ => by simp [gatedDecrypt, echoDecrypt])
  rw [hgame false, hgame true]
  exact advantage_cca2GameOn_maulAdversary (fun _ _ => rfl)
    fun bit keys _ ct hct => echo_maul n bit keys ct hct

-- `maulAdversary` is exposed to `module` clients, so both `.choose` and `.guess` reduce by `rfl`.
example {Msg : Type} (msg₀ msg₁ : ℕ → List Bool → Msg)
    (maul : ℕ → List Bool → List Bool → List Bool) (target : ℕ → List Bool → List Bool)
    (n : ℕ) (pk ct : List Bool) :
    (maulAdversary msg₀ msg₁ maul target).choose n pk =
        pure { msg₀ := msg₀ n pk, msg₁ := msg₁ n pk, state := pk } ∧
      (maulAdversary msg₀ msg₁ maul target).guess n pk ct =
        (do
          let reply ← List.take ((target n pk).length + 1) <$>
            ProbOracleComp.query ((), maul n pk ct)
          return reply == target n pk) :=
  ⟨rfl, rfl⟩

end CslibFrontierTests.Crypto.CCAAssociatedData
