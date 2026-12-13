/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Encryption.Deterministic
import CslibFrontier.Tactic.PPT
import CslibFrontier.Crypto.Computational.Encryption.Functional
import CslibFrontier.Crypto.Computational.EqualPlaintextsProtocol
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Tactic.NormNum.Prime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Finite
import CslibFrontier.Crypto.Computational.Encryption.LinearChecksum
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Support

/-!
# Encryption Experiment, Deterministic PKE, Functional Encryption, and Linear Checksum Tests

Consolidated tests for two-stage experiment encodings (`encMessagePair`), deterministic PKE,
functional encryption, equal-plaintext security, and linear-checksum ciphertext integrity.
-/

set_option linter.privateModule false

section

namespace CslibFrontierTests.Experiment

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/- ### Experiments and advantage -/

/- ### Games with a setup law -/

/- ### Experiments with a setup program -/

/- ### Two-stage adversaries and the left-or-right experiment -/

/-- The adversary that chooses `(false, true)` and guesses the challenge it receives. -/
def echo : TwoStage Unit (MessagePair Bool) Bool Bool Unit where
  choose _ := pure (⟨false, true⟩, ())
  guess _ challenge := pure challenge

-- Against the identity encryption, `echo` guesses the challenge bit.
theorem lrExperiment_echo (b : Bool) :
    lrExperiment (fun _ _ _ => true) (fun _ m => pure m) echo b () = pure b := by
  cases b <;> simp [lrExperiment, echo]

-- So the two sides of the left-or-right experiment are distinguished with advantage one.
example : (Experiment.advantage
    (lrExperiment (fun _ _ _ => true) (fun _ m => pure m) echo true ())
    (lrExperiment (fun _ _ _ => true) (fun _ m => pure m) echo false ()) : ℝ) = 1 := by
  rw [lrExperiment_echo, lrExperiment_echo, Experiment.coe_advantage, ProbComp.probability_pure,
    ProbComp.probability_pure]
  norm_num

-- An inadmissible pair outputs `false` on both sides.
example (b : Bool) :
    lrExperiment (fun _ _ _ => false) (fun _ m => pure m) echo b () = pure false := by
  simp [lrExperiment, echo]

-- A family with deterministic polynomial-time stages is PPT. The saved state is a typed pair, a
-- flag and the public key; the guess reads the flag back.
example : TwoStage.IsPPT encBits (encMessagePair encBits) encBits encBool
    (encProd encBool encBits)
    (fun _ => ⟨fun pk => pure (⟨pk, pk⟩, (true, pk)), fun state _ => pure state.1⟩) where
  choose := by
    refine ComputableInPolyTime.isPPTOn ?_
    have hpk := ComputableInPolyTime.snd encUnary encBits
    exact (encMessagePair_mk_polyTime hpk hpk).prod
      ((ComputableInPolyTime.const true).prod hpk)
  guess := ComputableInPolyTime.isPPTOn
    (ComputableInPolyTime.fst' (ComputableInPolyTime.fst'
      (ComputableInPolyTime.snd encUnary (encProd (encProd encBool encBits) encBits))))

/- ### Word-level adversaries are the instance `σ := List Bool` -/

-- Encoded words unchanged: a message pair and its saved state are encoded exactly as the word
-- choice output `((m₀, m₁), state)` under `Encryption.encChoiceOut`.
example {Msg : Type} (encMsg : Msg ↪ List Bool) (pair : MessagePair Msg) (state : List Bool) :
    encProd (encMessagePair encMsg) encBits (pair, state) =
      Encryption.encChoiceOut encMsg ((pair.msg₀, pair.msg₁), state) :=
  rfl

end CslibFrontierTests.Experiment

end

section

namespace CslibFrontierTests.Crypto.DeterministicPKE

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Encryption Turing.MultiTapeTM

/-- The empty key pair (as in `CslibFrontierTests.Crypto.AssumptionNonvacuity`). -/
noncomputable def emptyKeys : ℕ → ProbComp (List Bool × List Bool) := fun _ => pure ([], [])

/-- Send the plaintext bit as the one-bit ciphertext. -/
noncomputable def plaintext : ℕ → List Bool → Bool → ProbComp (List Bool) := fun _ _ b => pure [b]

-- Sending the plaintext bit is not IND-CPA, as an instance of `not_indcpaOn_of_deterministic`.
example : ¬ Encryption.INDCPA emptyKeys plaintext :=
  not_indcpaOn_of_deterministic (fun _ _ c => c.head?) (m₀ := fun _ => false)
    (m₁ := fun _ => true) 0
    (by unfold plaintext; ppt) (by fun_prop) (by fun_prop)
    (fun n _ keys _ m c hc => by
      simp only [plaintext, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hc
      simp [hc])
    (by simp) (by simp) (fun n _ keys _ => ⟨[false], by simp [plaintext]⟩)

-- `Encryption.detAdversary` against `plaintext` with messages `false` and `true` is uniform strict
-- PPT and achieves `game` advantage `1` at every security parameter.
example : (Encryption.detAdversary plaintext (fun _ => false) (fun _ => true)).IsPPT encBool :=
  isPPT_detAdversary (by unfold plaintext; ppt) (by fun_prop) (by fun_prop)

example (n : ℕ) :
    Encryption.advantage (Encryption.game emptyKeys plaintext
      (Encryption.detAdversary plaintext (fun _ => false) (fun _ => true))) n = 1 :=
  advantage_gameOn_detAdversary (fun _ _ _ _ => true) emptyKeys plaintext (fun _ => false)
    (fun _ => true) n (by simp) (fun _ _ => ⟨[false], by simp [plaintext]⟩)
    (fun _ _ c₁ hc₁ hc₀ => by simp_all [plaintext])

/-- Probe 1 (`hcorrect`): the constant ciphertext `[]` is deterministic with two distinct admissible
messages and satisfies `INDCPA`. -/
noncomputable def constCipher : ℕ → List Bool → Bool → ProbComp (List Bool) := fun _ _ _ => pure []

example : Encryption.INDCPA emptyKeys constCipher := fun A _ =>
  negligible_zero.congr fun n => by
    simp [Encryption.gameOn, constCipher, Game.advantage]

-- Probe 2 (`hvalid`): with no admissible message pair, the plaintext cipher satisfies `INDCPAOn`.
example : Encryption.INDCPAOn (fun _ _ _ _ => false) encBool emptyKeys plaintext := fun A _ =>
  negligible_zero.congr fun n => by
    simp [Encryption.gameOn, Game.advantage]

/-- Probe 3 (`hm`): on a one-message space, the deterministic, correct cipher is secure. -/
noncomputable def unitCipher : ℕ → List Bool → Unit → ProbComp (List Bool) := fun _ _ _ => pure []

example : (PKE.mk (emptyKeys 0) (unitCipher 0) (fun _ _ => some ())).Correct :=
  fun _ _ _ _ _ => rfl

example (encU : Unit ↪ List Bool) : Encryption.INDCPAOf encU emptyKeys unitCipher := fun A _ =>
  negligible_zero.congr fun n => by
    simp [Encryption.gameOn, unitCipher, Game.advantage]

/-- Probe 4 (`hdet`), at a fixed parameter: with a fresh uniform bit appended, the scheme is
correct, but the adversary's experiment `false` is not the point mass at `false`. -/
noncomputable def coinCipher : PKE Unit Unit Bool (Bool × Bool) where
  keyGen := pure ((), ())
  encrypt _ m := do
    let r ← ProbComp.uniform Bool
    return (m, r)
  decrypt _ c := some c.1

example : coinCipher.Correct := by
  intro keys _ m c hc
  simp only [coinCipher, ProbComp.eval_bind, ProbComp.eval_pure, PMF.support_bind,
    PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hc
  obtain ⟨r, -, rfl⟩ := hc
  rfl

example : true ∈ (ProbComp.eval (coinCipher.cpaExperiment (fun _ _ _ => true)
    (coinCipher.detAdversary false true) false)).support := by
  simp only [PKE.cpaExperiment, lrExperiment, PKE.detAdversary, coinCipher, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  simp

end CslibFrontierTests.Crypto.DeterministicPKE

end

section

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.Crypto.FunctionalEncryption

open Cslib Cslib.Crypto Cslib.Crypto.FE Cslib.Probability

/-- A functionality whose null function is constant on `Bool`. -/
abbrev constLeak : Functionality (Option Unit) Bool (Bool ⊕ Unit) :=
  Functionality.pke fun _ => ()

-- The cleartext scheme is correct and robust for `constLeak`.
example : (cleartext constLeak).Correct constLeak ∧ (cleartext constLeak).Robust constLeak :=
  ⟨cleartext_correct constLeak, cleartext_robust constLeak⟩

/-- The adversary that submits `(false, true)`, asks for no key and outputs the challenge. -/
abbrev readChallenge : Adversary Unit (Option Unit) (Option Unit) Bool Bool Unit :=
  Adversary.ofTwoStage ⟨fun _ => pure (⟨false, true⟩, ()), fun _ c => pure c⟩

/-- Against the cleartext scheme that adversary's experiment `b` outputs `b`. -/
theorem eval_ssExperiment_cleartext_readChallenge (b : Bool) :
    ProbComp.eval ((cleartext constLeak).ssExperiment constLeak readChallenge b) = PMF.pure b := by
  cases b <;>
    simp [ssExperiment, cleartext, Adversary.ofTwoStage, ProbOracleComp.runLog,
      Functionality.admissible, Functionality.pke]

-- The cleartext scheme hides nothing: with a constant null function the game is won outright.
example :
    Experiment.advantage ((cleartext constLeak).ssExperiment constLeak readChallenge false)
      ((cleartext constLeak).ssExperiment constLeak readChallenge true) = 1 := by
  simp [Experiment.advantage, eval_ssExperiment_cleartext_readChallenge, Game.succProbability]

-- With an injective null function the same scheme has advantage zero (Remark 15.13).
example (A : Adversary Unit (Option Unit) (Option Unit) Bool Bool Unit) :
    Experiment.advantage
      ((cleartext (Functionality.pke (id : Bool → Bool))).ssExperiment (Functionality.pke id)
        A false)
      ((cleartext (Functionality.pke (id : Bool → Bool))).ssExperiment (Functionality.pke id)
        A true) = 0 :=
  advantage_ssExperiment_pke_eq_zero _ Function.injective_id A

/-- A scheme whose two keys read one ciphertext inconsistently: the full key returns `c`, the null
key returns `!c`. -/
def inconsistent : FE Unit Unit (Option Unit) (Option Unit) Bool Bool (Bool ⊕ Bool) where
  setup := pure ((), ())
  keyGen _ f := pure f
  encrypt _ m := pure m
  decrypt f c := match f with
    | some _ => some (Sum.inl c)
    | none => some (Sum.inr (!c))

-- Robustness is not vacuous: `inconsistent` is not robust for the functionality that reveals
-- the message under both identifiers.
example : ¬ inconsistent.Robust (Functionality.pke id) := by
  intro h
  obtain ⟨m, hm⟩ := h ((), ()) (by simp [inconsistent]) true
  have h₁ := hm (some ()) (some ()) (by simp [inconsistent]) (Sum.inl true) rfl (Sum.inl m) rfl
  have h₂ := hm none none (by simp [inconsistent]) (Sum.inr false) rfl (Sum.inr m) rfl
  cases m <;> simp_all

/-- The public-key scheme on bits that encrypts by the identity. -/
def idPKE : PKE Unit Unit Bool Bool where
  keyGen := pure ((), ())
  encrypt _ m := pure m
  decrypt _ c := some c

-- Example 15.1 on `idPKE`: with the leakage read correctly, `toFE` is correct.
example : (idPKE.toFE id).Correct (Functionality.pke id) := by
  refine (idPKE.toFE_correct_iff id id).2 ⟨?_, ?_⟩
  · intro keys _ m c hc
    simp only [idPKE, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hc
    simp [idPKE, hc]
  · intro keys _ m c hc
    simpa [idPKE] using hc

-- With a null key that reads the wrong leakage, `toFE` is not correct.
example : ¬ (idPKE.toFE id).Correct (Functionality.pke not) := by
  intro h
  have := ((idPKE.toFE_correct_iff not id).1 h).2 ((), ()) (by simp [idPKE]) true true
    (by simp [idPKE])
  simp at this

-- Without key queries the game of `toFE` is the chosen-plaintext game.
example (A : TwoStage Unit (MessagePair Bool) Bool Bool Unit) (b : Bool) :
    ProbComp.eval ((idPKE.toFE id).ssExperiment (Functionality.pke id)
        (Adversary.ofTwoStage A) b) =
      ProbComp.eval (idPKE.cpaExperiment (fun _ m₀ m₁ => decide (id m₀ = id m₁)) A b) :=
  idPKE.eval_ssExperiment_toFE_ofTwoStage id id A b

/-- Null function `⊥` everywhere; the other identifier reveals nothing. -/
def blind : Functionality (Option Unit) Bool Bool where
  eval f _ := f.map fun _ => true
  null := none

/-- Null function `⊥` everywhere; the other identifier reveals the message. -/
def reveal : Functionality (Option Unit) Bool Bool where
  eval f m := f.map fun _ => m
  null := none

/-- Asks for the key of `some ()` before the challenge, submits `(false, true)`, and outputs the
challenge. -/
def askFirst : Adversary Unit (Option Unit) (Option Unit) Bool Bool Unit where
  choose _ _ := do
    let _ ← ProbOracleComp.query (spec := fun _ : Option Unit => Option Unit) (some ())
    return (⟨false, true⟩, ())
  guess _ c := pure c

/-- Submits `(false, true)`, asks for the key of `some ()` after the challenge, and outputs the
challenge. -/
def askLast : Adversary Unit (Option Unit) (Option Unit) Bool Bool Unit where
  choose _ _ := pure (⟨false, true⟩, ())
  guess _ c := do
    let _ ← ProbOracleComp.query (spec := fun _ : Option Unit => Option Unit) (some ())
    return c

-- An admissible key query before the challenge succeeds with law `PMF.pure b`.
example (b : Bool) :
    ProbComp.eval ((cleartext blind).ssExperiment blind askFirst b) = PMF.pure b := by
  simp only [ssExperiment, cleartext, blind, ProbOracleComp.runLog, askFirst, bind_pure_comp,
    map_pure, ProbOracleComp.runState_map, ProbOracleComp.runState_query, StateT.run_map,
    MessagePair.select, cond_eq_ite, ProbOracleComp.runState_pure, StateT.run_pure,
    Functionality.admissible, List.map_append, decide_true, List.all_cons, List.all_append,
    List.all_map, Function.true_comp, Bool.true_and, List.all_nil, Bool.and_true, Functor.map_map,
    Bool.ite_false_right, Bool.decide_eq_true, pure_bind, ProbComp.eval_map]
  cases b <;> simp [StateT.run]

-- An admissible key query after the challenge succeeds with law `PMF.pure b`.
example (b : Bool) :
    ProbComp.eval ((cleartext blind).ssExperiment blind askLast b) = PMF.pure b := by
  simp only [ssExperiment, cleartext, blind, ProbOracleComp.runLog, askLast, bind_pure_comp,
    map_pure, ProbOracleComp.runState_pure, StateT.run_pure, MessagePair.select, cond_eq_ite,
    ProbOracleComp.runState_map, ProbOracleComp.runState_query, StateT.run_map,
    Functionality.admissible, List.map_append, decide_true, List.all_cons, List.all_append,
    List.all_map, Function.true_comp, Bool.true_and, Functor.map_map, pure_bind,
    Bool.ite_false_right, Bool.decide_eq_true, Bool.and_true, List.all_nil, ProbComp.eval_map]
  cases b <;> simp [StateT.run]

-- A key query before the challenge that distinguishes the messages makes the experiment output
-- `false`.
example (b : Bool) :
    ProbComp.eval ((cleartext reveal).ssExperiment reveal askFirst b) = PMF.pure false := by
  simp only [ssExperiment, cleartext, reveal, ProbOracleComp.runLog, askFirst, bind_pure_comp,
    map_pure, ProbOracleComp.runState_map, ProbOracleComp.runState_query, StateT.run_map,
    MessagePair.select, cond_eq_ite, ProbOracleComp.runState_pure, StateT.run_pure,
    Functionality.admissible, List.map_append, List.all_cons, Option.map_none, decide_true,
    List.all_append, List.all_map, Bool.true_and, List.all_nil, Bool.and_true, Functor.map_map,
    Bool.ite_false_right, Bool.decide_eq_true, pure_bind, ProbComp.eval_map]
  cases b <;> simp [StateT.run]

-- A key query after the challenge that distinguishes the messages makes the experiment output
-- `false`.
example (b : Bool) :
    ProbComp.eval ((cleartext reveal).ssExperiment reveal askLast b) = PMF.pure false := by
  simp only [ssExperiment, cleartext, reveal, ProbOracleComp.runLog, askLast, bind_pure_comp,
    map_pure, ProbOracleComp.runState_pure, StateT.run_pure, MessagePair.select, cond_eq_ite,
    ProbOracleComp.runState_map, ProbOracleComp.runState_query, StateT.run_map,
    Functionality.admissible, List.map_append, List.all_cons, Option.map_none, decide_true,
    List.all_append, List.all_map, Bool.true_and, Functor.map_map, pure_bind, Bool.ite_false_right,
    Bool.decide_eq_true, Bool.and_true, List.all_nil, ProbComp.eval_map]
  cases b <;> simp [StateT.run]

end CslibFrontierTests.Crypto.FunctionalEncryption

end

section

namespace CslibFrontierTests.Crypto.EqualPlaintextsSecurity

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.DecodablePrimeOrderGroupFamily
open scoped NNReal

private def d23 : schnorrDecodableGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/- ### PPT re-encryption adversary and fixed-group non-vacuity separation -/

/-- Uniform strict-PPT adversary choosing canonical `(0, 0)` and testing whether `ct₁` encodes
`(0, 0)`. -/
private noncomputable def reencryptZeroTester (F : DecodablePrimeOrderGroupFamily) :
    WordEqualPlaintextsReencryptAdversary F where
  choose _ x := pure (⟨F.encode x.1 0, F.encode x.1 0⟩, [])
  guess _ inp :=
    pure (decide (inp.ct₁.v = F.encode inp.desc 0) && decide (inp.ct₁.e = F.encode inp.desc 0))

private theorem reencryptZeroTester_isPPT (F : DecodablePrimeOrderGroupFamily) :
    (reencryptZeroTester F).IsPPT := by
  refine ⟨ComputableInPolyTime.isPPTOn (by fun_prop),
    ComputableInPolyTime.isPPTOn (by fun_prop)⟩

private theorem reencryptZeroTester_real_close (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (n : ℕ) :
    Game.advantage
      (F.equalPlaintextsReencryptRealGame (fun _ => PMF.pure d) (reencryptZeroTester F) n)
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun β : ZMod (F.order d) =>
        PMF.pure (decide (β = 0))) ≤ 1 / 2 ^ n := by
  have heval :
      F.equalPlaintextsReencryptRealGame (fun _ => PMF.pure d) (reencryptZeroTester F) n =
      (ProbComp.eval (F.sampleExp n d)).bind fun β =>
        PMF.pure (decide ((β : ZMod (F.order d)) = 0)) := by
    simp only [equalPlaintextsReencryptRealGame, Game.withSetup_pure, reencryptZeroTester,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, F.isElem_encode, Bool.and_self,
      ↓reduceIte, F.add_encode, zero_add, (F.encode_injective d).eq_iff,
      smul_eq_zero, F.generator_ne_zero, or_false, ← Bool.decide_and, and_or_left, and_self,
      or_iff_left_of_imp And.left, PMF.bind_const]
  rw [heval]
  exact F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_le n d fun β => PMF.pure (decide (β = 0))

private theorem reencryptZeroTester_sim_close (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (n : ℕ) :
    Game.advantage
      (F.equalPlaintextsReencryptSimGame (fun _ => PMF.pure d) (reencryptZeroTester F) n)
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun v₁ : ZMod (F.order d) =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun e₁ : ZMod (F.order d) =>
          PMF.pure (decide (v₁ = 0) && decide (e₁ = 0))) ≤ 2 / 2 ^ n := by
  have heval :
      F.equalPlaintextsReencryptSimGame (fun _ => PMF.pure d) (reencryptZeroTester F) n =
      (ProbComp.eval (F.sampleExp n d)).bind fun v₁ =>
        (ProbComp.eval (F.sampleExp n d)).bind fun e₁ =>
          PMF.pure
            (decide ((v₁ : ZMod (F.order d)) = 0) && decide ((e₁ : ZMod (F.order d)) = 0)) := by
    simp only [equalPlaintextsReencryptSimGame, Game.withSetup_pure, reencryptZeroTester,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, F.isElem_encode, Bool.and_self,
      ↓reduceIte, (F.encode_injective d).eq_iff, smul_eq_zero, F.generator_ne_zero, or_false,
      PMF.bind_const]
  rw [heval]
  exact F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le n d fun v₁ e₁ =>
    PMF.pure (decide (v₁ = 0) && decide (e₁ = 0))

private theorem uniform_zero_succ (q : ℕ) [NeZero q] :
    Game.succProbability
      ((PMF.uniformOfFintype (ZMod q)).bind fun β : ZMod q => PMF.pure (decide (β = 0))) =
      (q : ℝ≥0)⁻¹ := by
  have h := PMF.uniformOfFintype_bind_decide_eq_apply_true (0 : ZMod q)
  simp only [ZMod.card, eq_comm] at h
  rw [Game.succProbability, ← h, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

private theorem uniform_pair_zero_succ (q : ℕ) [NeZero q] :
    Game.succProbability
      ((PMF.uniformOfFintype (ZMod q)).bind fun v₁ : ZMod q =>
        (PMF.uniformOfFintype (ZMod q)).bind fun e₁ : ZMod q =>
          PMF.pure (decide (v₁ = 0) && decide (e₁ = 0))) =
      (q : ℝ≥0)⁻¹ ^ 2 := by
  rw [Game.succProbability, ← ENNReal.toNNReal_natCast, ← ENNReal.toNNReal_inv,
    ← ENNReal.toNNReal_pow]
  congr 1
  simp [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, PMF.pure_apply, ite_and,
    Finset.sum_ite_eq', sq]

/-- Unconditional fixed-group non-vacuity witness: over any fixed prime-order group `d`, no
protocol security theorem holds for re-encryption + honest `equalPlaintexts` proofs because the
PPT adversary `reencryptZeroTester` achieves non-negligible distinguishing advantage
`1 / q - 1 / q² - O(2⁻ⁿ)`. -/
private theorem not_equalPlaintextsReencrypt_const (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) :
    ¬ ∀ A : WordEqualPlaintextsReencryptAdversary F, A.IsPPT →
      Negligible fun n =>
        Game.advantage (F.equalPlaintextsReencryptRealGame (fun _ => PMF.pure d) A n)
          (F.equalPlaintextsReencryptSimGame (fun _ => PMF.pure d) A n) := by
  intro hall
  have hneg := hall (reencryptZeroTester F) (reencryptZeroTester_isPPT F)
  let q := F.order d
  have hgap : ∀ n : ℕ, ((q : ℝ≥0)⁻¹ - (q : ℝ≥0)⁻¹ ^ 2) ≤
      Game.advantage (F.equalPlaintextsReencryptRealGame (fun _ => PMF.pure d)
          (reencryptZeroTester F) n)
        (F.equalPlaintextsReencryptSimGame (fun _ => PMF.pure d) (reencryptZeroTester F) n) +
        3 / 2 ^ n := by
    intro n
    have hreal :
        Game.advantage
          ((PMF.uniformOfFintype (ZMod q)).bind fun β : ZMod q => PMF.pure (decide (β = 0)))
          (F.equalPlaintextsReencryptRealGame (fun _ => PMF.pure d)
            (reencryptZeroTester F) n) ≤ 1 / 2 ^ n := by
      rw [Game.advantage_comm]
      exact reencryptZeroTester_real_close F d n
    have hsim := reencryptZeroTester_sim_close F d n
    have htri :
        Game.advantage
          ((PMF.uniformOfFintype (ZMod q)).bind fun β : ZMod q => PMF.pure (decide (β = 0)))
          ((PMF.uniformOfFintype (ZMod q)).bind fun v₁ : ZMod q =>
            (PMF.uniformOfFintype (ZMod q)).bind fun e₁ : ZMod q =>
              PMF.pure (decide (v₁ = 0) && decide (e₁ = 0))) ≤
        Game.advantage (F.equalPlaintextsReencryptRealGame (fun _ => PMF.pure d)
            (reencryptZeroTester F) n)
          (F.equalPlaintextsReencryptSimGame (fun _ => PMF.pure d) (reencryptZeroTester F) n) +
          3 / 2 ^ n := by
      have h1 := (Game.advantage_triangle
        ((PMF.uniformOfFintype (ZMod q)).bind fun β : ZMod q => PMF.pure (decide (β = 0)))
        (F.equalPlaintextsReencryptRealGame (fun _ => PMF.pure d) (reencryptZeroTester F) n)
        ((PMF.uniformOfFintype (ZMod q)).bind fun v₁ : ZMod q =>
          (PMF.uniformOfFintype (ZMod q)).bind fun e₁ : ZMod q =>
            PMF.pure (decide (v₁ = 0) && decide (e₁ = 0)))).trans
        (add_le_add hreal
          ((Game.advantage_triangle
            (F.equalPlaintextsReencryptRealGame (fun _ => PMF.pure d) (reencryptZeroTester F) n)
            (F.equalPlaintextsReencryptSimGame (fun _ => PMF.pure d) (reencryptZeroTester F) n)
            _).trans (add_le_add le_rfl hsim)))
      exact h1.trans_eq (by ring)
    have hudiff : ((q : ℝ≥0)⁻¹ - (q : ℝ≥0)⁻¹ ^ 2) ≤
        Game.advantage
          ((PMF.uniformOfFintype (ZMod q)).bind fun β : ZMod q => PMF.pure (decide (β = 0)))
          ((PMF.uniformOfFintype (ZMod q)).bind fun v₁ : ZMod q =>
            (PMF.uniformOfFintype (ZMod q)).bind fun e₁ : ZMod q =>
              PMF.pure (decide (v₁ = 0) && decide (e₁ = 0))) := by
      rw [← NNReal.coe_le_coe, Game.coe_advantage, uniform_zero_succ, uniform_pair_zero_succ]
      have hle : (q : ℝ≥0)⁻¹ ^ 2 ≤ (q : ℝ≥0)⁻¹ := by
        simpa [sq] using mul_le_of_le_one_right zero_le
          (inv_le_one_of_one_le₀ (by exact_mod_cast (F.prime_order d).one_lt.le))
      rw [NNReal.coe_sub hle]
      exact le_abs_self _
    exact hudiff.trans htri
  have hconst := negligible_of_le (hneg.add (negligible_const_div_two_pow 3)) hgap
  refine not_negligible_const ?_ hconst
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast (F.prime_order d).two_le
  intro hzero
  have hr : ((q : ℝ))⁻¹ - ((q : ℝ))⁻¹ ^ 2 ≤ 0 := by
    have h0 : ((q : ℝ≥0)⁻¹ - (q : ℝ≥0)⁻¹ ^ 2 : ℝ≥0) = 0 := hzero
    have hle : (q : ℝ≥0)⁻¹ ≤ (q : ℝ≥0)⁻¹ ^ 2 := tsub_eq_zero_iff_le.mp h0
    have hler : ((q : ℝ))⁻¹ ≤ ((q : ℝ))⁻¹ ^ 2 := by
      simpa only [NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_natCast] using
        NNReal.coe_le_coe.mpr hle
    linarith
  field_simp at hr
  nlinarith

private theorem not_equalPlaintextsReencrypt_d23 :
    ¬ ∀ A : WordEqualPlaintextsReencryptAdversary schnorrDecodableGroups, A.IsPPT →
      Negligible fun n =>
        Game.advantage
          (schnorrDecodableGroups.equalPlaintextsReencryptRealGame (fun _ => PMF.pure d23) A n)
          (schnorrDecodableGroups.equalPlaintextsReencryptSimGame (fun _ => PMF.pure d23) A n) :=
  not_equalPlaintextsReencrypt_const schnorrDecodableGroups d23

/-- External `module` clients can unfold all six word-level protocol algorithms, the simulator,
and the explicit DDH reduction in `EqualPlaintextsProtocol.lean` by definitional equality. -/
example (F : DecodablePrimeOrderGroupFamily) (i : ℕ × F.Desc) (y stmtW cW : List Bool)
    (rest : List Bool × List Bool × List Bool)
    (stmt : F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2))
    (c : ZMod (F.order i.2)) (A : WordEqualPlaintextsReencryptAdversary F)
    (n : ℕ) (d : F.Desc) (pk u₁ u₂ : F.Carrier d) :
    (F.equalPlaintextsTripleWord (i, y) =
        let pkW := undelimit y
        let ct₀W := undelimit (dropDelimited y)
        let ct₁W := dropDelimited (dropDelimited y)
        encProd encBits (encProd encBits encBits)
          (pkW, F.wordSub i.2 (undelimit ct₀W) (undelimit ct₁W),
            F.wordSub i.2 (dropDelimited ct₀W) (dropDelimited ct₁W))) ∧
      (F.equalPlaintextsCommitWord (i, y) =
        F.chaumPedersenCommitWord (i, F.equalPlaintextsTripleWord (i, y))) ∧
      (F.equalPlaintextsVerifyWord (i, stmtW, rest) =
        F.chaumPedersenVerifyWord (i, F.equalPlaintextsTripleWord (i, stmtW), rest)) ∧
      (F.equalPlaintextsSimulator i stmt c =
        F.chaumPedersenSimulator i (Protocols.SigmaProtocol.equalPlaintextsTriple stmt) c) ∧
      (F.equalPlaintextsSimulateWord (i, stmtW, cW) =
        F.chaumPedersenSimulateWord (i, F.equalPlaintextsTripleWord (i, stmtW), cW)) ∧
      (F.equalPlaintextsReencryptToDDH A n d pk u₁ u₂ =
        (do
          let pkW := F.encode d pk
          let (ct₀, state) ← A.choose n (d, pkW)
          if F.isElem (d, ct₀.v) && F.isElem (d, ct₀.e) then
            let ct₁ : WordElGamalCiphertext :=
              ⟨F.add (d, ct₀.v, F.encode d u₁), F.add (d, ct₀.e, F.encode d u₂)⟩
            let proof ← reencryptSimProof F n d ⟨pkW, ct₀, ct₁⟩
            A.guess n ⟨state, d, pkW, ct₀, ct₁, proof⟩
          else
            return false)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end CslibFrontierTests.Crypto.EqualPlaintextsSecurity

end

section

namespace CslibFrontierTests.Crypto.LinearChecksum

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM

/-- A length-preserving family, computable in polynomial time. -/
def xorFamily (key query : List Bool) : List Bool :=
  List.zipWith xor key query

theorem xorFamily_polyTime :
    ComputableInPolyTime (fun pair : List Bool × List Bool => xorFamily pair.1 pair.2)
      (encProd encBits encBits) encBits :=
  ComputableInPolyTime.bitsZipWithInput xor (by fun_prop) (by fun_prop)

theorem xorFamily_length (key query : List Bool) (h : query.length = key.length) :
    (xorFamily key query).length = key.length := by
  simp [xorFamily, h]

/-- The one-bit parity checksum. -/
def parity (m : List Bool) : List Bool :=
  [m.foldl xor false]

theorem parity_polyTime : ComputableInPolyTime parity encBits encBits := by
  have hfold : ComputableInPolyTime (fun m : List Bool => m.foldl xor false) encBits encBool :=
    ComputableInPolyTime.bitsFoldlWithInput xor
      (ComputableInPolyTime.id' (encIn := encBits)) (ComputableInPolyTime.const false)
  have hsingleton : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
    ComputableInPolyTime.of_finite (fun b => [b])
  exact hsingleton.comp hfold

/-- Parity is linear, with `L` the parity itself. -/
theorem parity_linear (m d : List Bool) (h : m.length = d.length) :
    parity (List.zipWith xor m d) = List.zipWith xor (parity m) (parity d) := by
  have hsum := (List.sum_add_sum_eq_sum_zipWith_of_length_eq m d h).symm
  simp only [List.sum_eq_foldl, Bool.add_eq_xor] at hsum
  exact congrArg (fun b => [b]) hsum

/-- With the parity checksum, `prfChecksumCipher` has no ciphertext integrity. -/
example : ¬ (prfChecksumCipher xorFamily xorFamily_polyTime xorFamily_length parity
    parity_polyTime (fun _ => 1) (by fun_prop) (fun _ => rfl)).CiphertextIntegrity :=
  not_ciphertextIntegrity_prfChecksumCipher xorFamily xorFamily_polyTime xorFamily_length
    parity parity_polyTime (fun _ => 1) (by fun_prop) (fun _ => rfl) parity parity_polyTime
    parity_linear

/-- The book's sentence for the parity instance: from an encryption of `[false, true]`, an
encryption of `[true, true]`, by the mask `[true, false] ++ parity [true, false]`. -/
example {k ct : List Bool}
    (hct : ct ∈ (ProbComp.eval ((prfChecksumCipher xorFamily xorFamily_polyTime xorFamily_length
      parity parity_polyTime (fun _ => 1) (by fun_prop) (fun _ => rfl)).encrypt 2 k
        [false, true])).support) :
    ivStreamXorBody 3 ([true, false] ++ parity [true, false]) ct ∈
      (ProbComp.eval ((prfChecksumCipher xorFamily xorFamily_polyTime xorFamily_length
        parity parity_polyTime (fun _ => 1) (by fun_prop) (fun _ => rfl)).encrypt 2 k
          [true, true])).support := by
  simpa using ivStreamXorBody_mem_support_encrypt_prfChecksumCipher xorFamily
    xorFamily_polyTime xorFamily_length parity parity_polyTime (fun _ => 1) (by fun_prop)
    (fun _ => rfl) parity parity_linear (msg := [false, true]) (delta := [true, false]) rfl rfl
    hct

/-- The constant checksum `[false]`. It is linear for the constant-zero `L`, but not for
`L = parity`. -/
def constChecksum (_ : List Bool) : List Bool := [false]

/-- Without the linearity relation for the adversary's `L` the attack fails: with the constant
checksum and `L = parity`, which do not satisfy it, the modified ciphertext carries checksum
`[true]` and is rejected, so the adversary never wins at `n = 1`. -/
example : ProbComp.eval ((prfChecksumCipher xorFamily xorFamily_polyTime xorFamily_length
      constChecksum (ComputableInPolyTime.const [false]) (fun _ => 1) (by fun_prop)
      (fun _ => rfl)).ciOneTimeGame (prfChecksumCIAdversary (fun _ => 1) parity) 1) =
    PMF.pure false := by
  set E := prfChecksumCipher xorFamily xorFamily_polyTime xorFamily_length constChecksum
    (ComputableInPolyTime.const [false]) (fun _ => 1) (by fun_prop) (fun _ => rfl)
  simp only [SymmetricCipher.ciOneTimeGame, prfChecksumCIAdversary, SymmetricCipher.maulCIAdversary,
    SymmetricCipher.oneTimeCIEncryptionOracle, List.isEmpty_nil, List.length_replicate,
    beq_self_eq_true, Bool.and_self, ↓reduceIte, runWith_norm, pmf_norm]
  refine PMF.bind_eq_pure_of_forall_mem_support fun k hk =>
    PMF.bind_eq_pure_of_forall_mem_support fun ct hct => ?_
  let P := prfCipher xorFamily xorFamily_polyTime xorFamily_length
  have hk' : k ∈ (ProbComp.eval (P.keyGen 2)).support := hk
  have hct' : ct ∈ (ProbComp.eval (P.encrypt 2 k [false, false])).support := hct
  have hctLen : ct.length = 2 * 2 :=
    prfCipher_ciphertext_length xorFamily xorFamily_polyTime xorFamily_length 2 k hk' _ rfl
      ct hct'
  rw [List.take_of_length_le hctLen.le]
  have hdec : P.decrypt 2 k (ivStreamXorBody 2 [true, true] ct) = some [true, true] :=
    P.decrypt_encrypt 2 k hk' _ rfl _
      (ivStreamXorBody_mem_support_ivStreamEncrypt (keystream := fun _ k iv _ =>
        xorFamily k iv) (msg := [false, false]) (delta := [true, true]) le_rfl hct')
  have hdecE : E.decrypt 1 k (ivStreamXorBody 2 [true, true] ct) = none := by
    change (P.decrypt 2 k _).elim none _ = none
    rw [hdec]
    decide
  change (PMF.pure (!_ && (E.decrypt 1 k (ivStreamXorBody 2 [true, true] ct)).isSome)) = _
  rw [hdecE]
  simp

/-- At `n = 0` the mask is `[] ++ parity [] = [false]`, so the adversary outputs the ciphertext
it was given, and it never wins: `1 ≤ n` is needed. -/
example : ProbComp.eval ((prfChecksumCipher xorFamily xorFamily_polyTime xorFamily_length
      parity parity_polyTime (fun _ => 1) (by fun_prop) (fun _ => rfl)).ciOneTimeGame
      (prfChecksumCIAdversary (fun _ => 1) parity) 0) = PMF.pure false := by
  set E := prfChecksumCipher xorFamily xorFamily_polyTime xorFamily_length parity
    parity_polyTime (fun _ => 1) (by fun_prop) (fun _ => rfl)
  simp only [SymmetricCipher.ciOneTimeGame, prfChecksumCIAdversary, SymmetricCipher.maulCIAdversary,
    SymmetricCipher.oneTimeCIEncryptionOracle, List.isEmpty_nil, List.length_replicate,
    beq_self_eq_true, Bool.and_self, ↓reduceIte, runWith_norm, pmf_norm]
  refine PMF.bind_eq_pure_of_forall_mem_support fun k hk =>
    PMF.bind_eq_pure_of_forall_mem_support fun ct hct => ?_
  let P := prfCipher xorFamily xorFamily_polyTime xorFamily_length
  have hk' : k ∈ (ProbComp.eval (P.keyGen 1)).support := hk
  have hct' : ct ∈ (ProbComp.eval (P.encrypt 1 k [false])).support := hct
  have hctLen : ct.length = 2 * 1 :=
    prfCipher_ciphertext_length xorFamily xorFamily_polyTime xorFamily_length 1 k hk' _ rfl
      ct hct'
  rw [List.take_of_length_le hctLen.le]
  rcases ct with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hctLen
  simp [ivStreamXorBody, parity]

end CslibFrontierTests.Crypto.LinearChecksum

end
