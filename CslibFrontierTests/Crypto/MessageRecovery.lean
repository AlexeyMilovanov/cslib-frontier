/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Encryption.MessageRecovery
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind

/-!
# Tests for message-recovery security from semantic security

Checked client and counterexamples for
`CslibFrontier.Crypto.Computational.Encryption.MessageRecovery`:
* A uniform word guesser is PPT and achieves negligible message-recovery advantage against any
  cipher that is semantically secure on its message space `{0, 1}^{msgLen n}`.
* Counterexamples showing `hvalid` (concrete) and `hA_len` (word-level) are both necessary.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MessageRecovery

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

section WordClient

/-- Positive word-level client: uniformly guessing a `msgLen n`-bit string has negligible
message-recovery advantage against any cipher that is semantically secure on `msgLen n`-bit
messages. -/
example {msgLen keyLen : ℕ → ℕ}
    {encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hsec : DEMOneTimeKeyINDCPAOn
      (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n) encBits keyLen encryptSym)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary) :
    Negligible (messageRecoveryWordAdvantage msgLen keyLen encryptSym
      (fun n _ => BitString.sampleList (msgLen n))) := by
  refine hsec.negligible_messageRecoveryWordAdvantage hmsgLen ?_ ?_
  · refine IsPPTOn.preprocess isPPTOn_sampleList (hmsgLen.comp' (.fst _ _))
  · intro n _ mHat hmHat
    rw [BitString.eval_sampleList] at hmHat
    exact BitString.length_of_mem_support_uniformList hmHat

end WordClient

section Counterexamples

/-- Shows `hvalid : ∀ m₀ m₁ : M, valid m₀ m₁ = true` is needed in
`messageRecoveryAdvantage_eq_advantage_messageRecoveryReduction`: a cipher revealing `m.isSome`
with `valid` checking equal option-length gives `MRadv = 1/3` while `SSadv = 0`. -/
theorem cex_messageRecovery_invalid_length :
    ∃ (M : Type) (_ : Fintype M) (_ : Nonempty M) (_ : DecidableEq M)
      (E : Cipher Unit M Bool) (sampleKey : ProbComp Unit) (valid : M → M → Bool)
      (A : Bool → ProbComp M),
      messageRecoveryAdvantage E sampleKey A = (1 : ℝ≥0) / 3 ∧
        Experiment.advantage
          (E.oneTimeExperiment sampleKey valid
            (messageRecoveryReduction (ProbComp.uniform M) A) false)
          (E.oneTimeExperiment sampleKey valid
            (messageRecoveryReduction (ProbComp.uniform M) A) true) = 0 := by
  let E : Cipher Unit (Option Bool) Bool :=
    ⟨fun _ m => pure m.isSome, fun _ _ => pure none⟩
  let A : Bool → ProbComp (Option Bool) := fun c => pure (if c then some false else none)
  refine ⟨Option Bool, inferInstance, inferInstance, inferInstance,
    E, pure (), fun m₀ m₁ => m₀.isSome == m₁.isSome, A, ?_, ?_⟩
  · have hsucc : Game.succProbability (ProbComp.eval (messageRecoveryExperiment E (pure ()) A)) =
        (2 : ℝ≥0) / 3 := by
      apply NNReal.coe_injective
      rw [Game.coe_succProbability]
      simp only [messageRecoveryExperiment, E, A, ProbComp.eval_bind, ProbComp.eval_pure,
        ProbComp.eval_uniform, PMF.pure_bind]
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
      · simp [PMF.uniformOfFintype_apply, Fintype.card_option, Fintype.card_bool]
        norm_num
      · intro a _; simp only [PMF.uniformOfFintype_apply, Fintype.card_option, Fintype.card_bool,
          Nat.reduceAdd, Nat.cast_ofNat, PMF.pure_apply, Bool.true_eq, beq_iff_eq, mul_ite,
          mul_one, mul_zero, ne_eq]
        repeat' split_ifs <;> norm_num
    rw [messageRecoveryAdvantage, hsucc]
    simp only [Fintype.card_option, Fintype.card_bool, Nat.reduceAdd, Nat.cast_ofNat]
    apply NNReal.coe_injective
    rw [coe_nnDist, NNReal.dist_eq]
    norm_num [abs_of_pos]
  · rw [Experiment.advantage, Game.advantage, nnDist_eq_zero]
    refine congrArg Game.succProbability ?_
    simp only [Cipher.oneTimeExperiment, E, A, messageRecoveryReduction, lrExperiment,
      MessagePair.select_false, MessagePair.select_true, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind]
    refine congrArg _ (funext fun m₀ => congrArg _ (funext fun m₁ => ?_))
    cases hm₀ : m₀.isSome <;> cases hm₁ : m₁.isSome <;> simp

private theorem messageRecoveryWordAdvantage_pure_nil (keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool)) (n : ℕ) :
    messageRecoveryWordAdvantage (fun _ => 1) keyLen encryptSym (fun _ _ => pure []) n =
      (1 : ℝ≥0) / 2 := by
  have hfalse : ProbComp.eval
      (messageRecoveryWordExperiment (fun _ => 1) keyLen encryptSym (fun _ _ => pure []) n) =
      PMF.pure false := by
    simp only [messageRecoveryWordExperiment, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, PMF.pure_bind, PMF.bind_const]
    trans (BitString.uniformList 1).bind fun _ => PMF.pure false
    · refine Probability.PMF.bind_congr_on_support _ _ _ fun m hm => ?_
      have hlen : m.length = 1 := BitString.length_of_mem_support_uniformList hm
      have hne : ([] == m) = false := by
        simp only [beq_eq_false_iff_ne]
        intro heq
        have := congrArg List.length heq
        simp [hlen] at this
      simp [hne]
    · simp [PMF.bind_const]
  have hsucc : Game.succProbability (ProbComp.eval
      (messageRecoveryWordExperiment (fun _ => 1) keyLen encryptSym (fun _ _ => pure []) n)) =
      0 := by
    rw [hfalse]
    apply NNReal.coe_injective
    simp [Game.coe_succProbability]
  rw [messageRecoveryWordAdvantage, hsucc]
  apply NNReal.coe_injective
  rw [coe_nnDist, NNReal.dist_eq]
  norm_num [abs_of_neg]

/-- Shows `hA_len` is needed in `messageRecoveryWordAdvantage_eq_demKeyGameOn`: an adversary
outputting `[]` when `msgLen n = 1` achieves `messageRecoveryWordAdvantage = 1/2` while the
DEM advantage is `0`. -/
theorem cex_messageRecoveryWord_bad_length :
    let msgLen : ℕ → ℕ := fun _ => 1
    let keyLen : ℕ → ℕ := fun _ => 0
    let encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool) := fun _ _ _ => pure []
    let A : ℕ → List Bool → ProbComp (List Bool) := fun _ _ => pure []
    messageRecoveryWordAdvantage msgLen keyLen encryptSym A 0 = (1 : ℝ≥0) / 2 ∧
      Game.advantage
        (ProbComp.eval (demKeyGameOn
          (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n)
          keyLen encryptSym (messageRecoveryWordToDEMAdversary msgLen A) false 0))
        (ProbComp.eval (demKeyGameOn
          (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n)
          keyLen encryptSym (messageRecoveryWordToDEMAdversary msgLen A) true 0)) = 0 := by
  intro msgLen keyLen encryptSym A
  refine ⟨messageRecoveryWordAdvantage_pure_nil keyLen encryptSym 0, ?_⟩
  have heq : ProbComp.eval (demKeyGameOn
        (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n)
        keyLen encryptSym (messageRecoveryWordToDEMAdversary msgLen A) false 0) =
      ProbComp.eval (demKeyGameOn
        (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n)
        keyLen encryptSym (messageRecoveryWordToDEMAdversary msgLen A) true 0) := by
    simp only [demKeyGameOn, messageRecoveryWordToDEMAdversary,
      Bool.false_eq_true, ↓reduceIte, encryptSym, A, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind]
  rw [heq, Game.advantage_self]

/-- Dropping `hA_len` also falsifies the conclusion of
`DEMOneTimeKeyINDCPAOn.negligible_messageRecoveryWordAdvantage`: `A = fun _ _ => pure []`
against `otpKeyWordEncrypt keyLen` has constant message-recovery advantage `1/2` at every `n`. -/
theorem cex_messageRecoveryWord_not_negligible (keyLen : ℕ → ℕ) :
    let msgLen : ℕ → ℕ := fun _ => 1
    let A : ℕ → List Bool → ProbComp (List Bool) := fun _ _ => pure []
    DEMOneTimeKeyINDCPAOn (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n)
        encBits keyLen (otpKeyWordEncrypt keyLen) ∧
      ComputableInPolyTime msgLen encUnary encUnary ∧
      IsPPTOn (encProd encUnary encBits) encBits (fun ⟨n, ct⟩ => A n ct) ∧
      ¬ Negligible (messageRecoveryWordAdvantage msgLen keyLen (otpKeyWordEncrypt keyLen) A) := by
  intro msgLen A
  have hm₀ : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × List Bool => p.2.2.1.length == 1)
      (encChallengePairInput encBits) encBool :=
    (ComputableInPolyTime.length_bits_comp
      ((ComputableInPolyTime.fst encBits encBits).comp
        ((ComputableInPolyTime.snd encBits (encProd encBits encBits)).comp
          (ComputableInPolyTime.snd encUnary _)))).beq (.const 1)
  have hm₁ : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × List Bool => p.2.2.2.length == 1)
      (encChallengePairInput encBits) encBool :=
    (ComputableInPolyTime.length_bits_comp
      ((ComputableInPolyTime.snd encBits encBits).comp
        ((ComputableInPolyTime.snd encBits (encProd encBits encBits)).comp
          (ComputableInPolyTime.snd encUnary _)))).beq (.const 1)
  refine ⟨(demOneTimeKeyINDCPA_otpKeyWordEncrypt keyLen).demOneTimeKeyINDCPAOn
      (ComputableInPolyTime.bool_and.comp (hm₀.prod hm₁)),
    .const 1, (ComputableInPolyTime.const []).isPPTOn, fun hneg => ?_⟩
  exact not_negligible_const (by norm_num : (1 : ℝ≥0) / 2 ≠ 0)
    (hneg.congr fun n => messageRecoveryWordAdvantage_pure_nil keyLen (otpKeyWordEncrypt keyLen) n)

end Counterexamples

end CslibFrontierTests.Crypto.MessageRecovery
