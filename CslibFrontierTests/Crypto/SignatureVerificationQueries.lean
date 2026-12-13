/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test suite)

import CslibFrontier.Crypto.Computational.Signature.VerificationQueries
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT

set_option linter.privateModule false

/-!
# Tests for word-level signature security with verification queries

Exercises `Cslib.Crypto.WordSignatureScheme.SUFCMA`, `Cslib.Crypto.WordSignatureScheme.SUFCMAVq`,
and the signature analogue of Theorem 6.1 (`wordVqToForger` / `vqToForger`) as an ordinary `module`
client:

* **Randomized two-signature counterexample (`twoSigScheme`):** under `pk = [false]`, every
  message admits two valid 1-bit signatures `[false]` and `[true]`. Signing `pk`, flipping the
  returned bit, and querying the verification oracle wins `sufCmaVqGame` with probability `1`
  (`not_sufCmaVq_twoSigScheme`), and `wordVqToForger` at `Q_v = 1`, `width = 0` wins `sufCmaGame`
  with probability `1` without access to `sk`
  (`succProbability_wordVqToForger_twoSigScheme_eq_one`), refuting `twoSigScheme.SUFCMA` as well.
* **`Q_v = 0` boundary:** an adversary making a signing query and zero verification queries has
  `Game.succProbability = 0` via `succProbability_sufCmaVqGame_zero`.
* **Replay branching `(msg, sig) ∈ log`:** replaying a signed pair returns `[true]` without
  latching `won = true`; an adversary branching on that reply still evaluates to `PMF.pure false`.
* **Total-decoding boundary on unterminated words:** `sufCmaVqOracle` decodes totally via
  `(undelimit raw, dropDelimited raw)` without a delimiter-validity guard (so `raw = []` decodes
  to `([], [])` and `[true, true]` decodes to `([true], [])`). `eval_sufCmaVqGame_malformed`
  evaluates to `PMF.pure false` on `twoSigScheme` specifically because `twoSigScheme.verify`
  requires a 1-bit signature and rejects `sig = []`.
-/

namespace CslibFrontierTests.Crypto.SignatureVerificationQueries

open Cslib Cslib.Crypto Cslib.Crypto.WordSignatureScheme Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private noncomputable def twoSigScheme : WordSignatureScheme where
  keyGen _ := pure ([false], [true])
  sign _ _ := do
    let b ← ProbComp.uniform Bool
    return [b]
  verify pk _ sig := pk == [false] && (sig == [false] || sig == [true])
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by fun_prop
  verify_sign n pk sk hkeys msg sig hsig := by
    obtain ⟨rfl, rfl⟩ : pk = [false] ∧ sk = [true] := by simpa using hkeys
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hsig
    obtain ⟨b, _, rfl⟩ := hsig
    cases b <;> rfl

private theorem twoSigScheme_sign_length_le_one {n : ℕ} {pk sk : List Bool}
    (_ : (pk, sk) ∈ (ProbComp.eval (twoSigScheme.keyGen n)).support) (msg sig : List Bool)
    (hsig : sig ∈ (ProbComp.eval (twoSigScheme.sign sk msg)).support) :
    sig.length ≤ 1 := by
  simp only [twoSigScheme, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsig
  obtain ⟨b, _, rfl⟩ := hsig
  simp

private def signAndStopAdversary : VqForger :=
  fun _ _ => do
    let _ ← List.take 1 <$> ProbOracleComp.query (false, [true, false])
    return ()

private theorem isOraclePPT_signAndStopAdversary :
    IsOraclePPT (encFinEnum Unit) signAndStopAdversary := by
  ppt [signAndStopAdversary]

private theorem succProbability_signAndStop_eq_zero (n : ℕ) :
    Game.succProbability (ProbComp.eval (twoSigScheme.sufCmaVqGame signAndStopAdversary n)) = 0 :=
  twoSigScheme.succProbability_sufCmaVqGame_zero fun _ _ _ =>
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (IsWordVerificationQueryBounded.query_sign [true, false])).bind fun _ => .pure () 0

private def flipFirstBitVq : VqForger :=
  fun _ pk => do
    let sig ← List.take 1 <$> ProbOracleComp.query (false, pk)
    let _ ← List.take 0 <$>
      ProbOracleComp.query (true, encProd encBits encBits (pk, [!sig.headD false]))
    return ()

private theorem isOraclePPT_flipFirstBitVq :
    IsOraclePPT (encFinEnum Unit) flipFirstBitVq := by
  have hsign : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool => List.take 1 <$> ProbOracleComp.query (false, p.2)) :=
    IsOraclePPTOn.query_take false (by polytime) (by polytime)
  have hvq : IsOraclePPTOn (encProd (encProd encUnary encBits) encBits) (encFinEnum Unit)
      (fun pair : (ℕ × List Bool) × List Bool => do
        let _ ← List.take 0 <$>
          ProbOracleComp.query (true, encProd encBits encBits (pair.1.2, [!pair.2.headD false]))
        pure ()) := by
    ppt
  unfold flipFirstBitVq
  exact (hsign.bind_with hvq).isOraclePPT

private theorem eval_sufCmaVqGame_flipFirstBitVq (n : ℕ) :
    ProbComp.eval (twoSigScheme.sufCmaVqGame flipFirstBitVq n) = PMF.pure true := by
  simp only [twoSigScheme, sufCmaVqGame, flipFirstBitVq, sufCmaVqOracle,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.bind_map,
    Function.comp_def, Prod.map]
  simp only [encProd_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append,
    Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind]
  rw [← PMF.bind_const (PMF.uniformOfFintype Bool) (PMF.pure true)]
  refine PMF.bind_congr_on_support _ _ _ fun b _ => ?_
  cases b <;> simp [List.contains_eq_mem]

private theorem not_sufCmaVq_twoSigScheme : ¬ twoSigScheme.SUFCMAVq := by
  intro h
  have hneg := h.negligible flipFirstBitVq isOraclePPT_flipFirstBitVq
  have hnot := not_negligible_const (c := (1 : NNReal)) one_ne_zero
  apply hnot
  refine hneg.congr fun n => ?_
  simp [Game.succProbability, eval_sufCmaVqGame_flipFirstBitVq]

private theorem flipFirstBitVq_vq_bound (n : ℕ) (pk : List Bool) :
    IsWordVerificationQueryBounded (flipFirstBitVq n pk) 1 :=
  (((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (IsWordVerificationQueryBounded.query_sign pk)).bind fun _ =>
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (IsWordVerificationQueryBounded.query_verify _)).bind fun _ => .pure () 0).mono
    (by decide)

private theorem succProbability_wordVqToForger_twoSigScheme_eq_one (n : ℕ) :
    Game.succProbability
      (ProbComp.eval
        (twoSigScheme.sufCmaGame
          (wordVqToForger (fun _ _ => true) (fun _ _ => 1) (fun _ => 0) (fun _ => 1) true
            flipFirstBitVq)
          n)) = 1 := by
  have hbound := twoSigScheme.succProbability_sufCmaVqGame_le_mul
    (sigBound := fun _ _ => 1) (fun _ => 0) (fun _ => 1) (n := n)
    (fun _ _ hkeys msg sig hsig => twoSigScheme_sign_length_le_one hkeys msg sig hsig)
    (Or.inr ⟨1, by norm_num⟩)
    (fun pk _ _ => flipFirstBitVq_vq_bound n pk)
  rw [eval_sufCmaVqGame_flipFirstBitVq] at hbound
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one,
    Nat.cast_one, one_mul] at hbound
  exact le_antisymm
    (ENNReal.toNNReal_mono (by simp) (PMF.coe_le_one _ _))
    hbound

private theorem isOraclePPT_twoSig_wordVqToForger {width Qv : ℕ → ℕ}
    {adv : VqForger} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hQv : ComputableInPolyTime Qv encUnary encUnary)
    (hadv : IsOraclePPT (encFinEnum Unit) adv) :
    IsOraclePPT (encProd encBits encBits)
      (wordVqToForger (fun _ _ => true) (fun _ _ => 1) width Qv true adv) :=
  isOraclePPT_wordVqToForger
    (admit := fun _ _ => true) (by fun_prop)
    (replyBound := fun _ _ => 1) (by fun_prop)
    hwidth hQv true hadv

private theorem not_sufCma_twoSigScheme : ¬ twoSigScheme.SUFCMA := by
  intro h
  have hred := isOraclePPT_twoSig_wordVqToForger (width := fun _ => 0) (Qv := fun _ => 1)
    (by fun_prop) (by fun_prop) isOraclePPT_flipFirstBitVq
  have hneg := h.negligible _ hred
  have hnot := not_negligible_const (c := (1 : NNReal)) one_ne_zero
  apply hnot
  exact hneg.congr fun n => succProbability_wordVqToForger_twoSigScheme_eq_one n

private def replayBranchAdversary : VqForger :=
  fun _ pk => do
    let sig ← List.take 1 <$> ProbOracleComp.query (false, pk)
    let ok ← List.take 1 <$>
      ProbOracleComp.query (true, encProd encBits encBits (pk, sig))
    if ok != [true] then
      let flipped := match sig with
        | b :: _ => [!b]
        | [] => [false]
      let _ ← List.take 0 <$> ProbOracleComp.query (true, encProd encBits encBits (pk, flipped))
      return ()
    else
      return ()

private theorem eval_sufCmaVqGame_replayBranch (n : ℕ) :
    ProbComp.eval (twoSigScheme.sufCmaVqGame replayBranchAdversary n) = PMF.pure false := by
  simp only [twoSigScheme, sufCmaVqGame, replayBranchAdversary, sufCmaVqOracle,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, PMF.pure_bind, PMF.bind_map,
    Function.comp_def, Prod.map]
  simp only [encProd_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append,
    Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind]
  rw [← PMF.bind_const (PMF.uniformOfFintype Bool) (PMF.pure false)]
  refine PMF.bind_congr_on_support _ _ _ fun b _ => ?_
  cases b <;> simp [List.contains_eq_mem, ProbOracleComp.runWith_pure]

private def malformedVqAdversary : VqForger :=
  fun _ _ => do
    let okEmpty ← List.take 1 <$> ProbOracleComp.query (true, [])
    let okShort ← List.take 1 <$> ProbOracleComp.query (true, [true, true])
    if okEmpty == [true] || okShort == [true] then
      let _ ← List.take 0 <$>
        ProbOracleComp.query (true, encProd encBits encBits ([false], [false]))
      return ()
    else
      return ()

private theorem eval_sufCmaVqGame_malformed (n : ℕ) :
    ProbComp.eval (twoSigScheme.sufCmaVqGame malformedVqAdversary n) = PMF.pure false := by
  simp only [twoSigScheme, sufCmaVqGame, malformedVqAdversary, sufCmaVqOracle,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, PMF.pure_bind, PMF.pure_map,
    Prod.map, ↓reduceIte, undelimit, dropDelimited, List.contains_eq_mem]
  simp

end CslibFrontierTests.Crypto.SignatureVerificationQueries
