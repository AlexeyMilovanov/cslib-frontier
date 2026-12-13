/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.PianoAvailability
import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.PianoPRF
import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.Plinko
import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.Relocation
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Single-Server Preprocessing PIR (Piano, Plinko, and Relocation)

Consolidated concrete witnesses, boundary checks, and choice-free axiom audits:
1. Generic preprocessing PIR non-vacuity (`downloadScheme`) and Piano `2 × 2` execution,
   all-`true` parity regression, primary-hint miss, `M₂ = 0` backup-exhaustion, ideal-random-set
   probabilistic failure-rate witnesses (`PianoFailure`), adaptive Lemma C.2 / without-replacement
   random-permutation Theorem C.3 witnesses (`PianoAvailability`), and PRF table instantiation,
   correctness transport, and word-channel computational privacy step witnesses (`PianoPRF`).
2. Invertible PRF negative boundary (`emptyInverseIPRF`) and Plinko `c = 4, w = 2` regular-hint,
   backup-promotion, cache-hit, and post-promotion database update execution.
3. Wang–Ren Relocation multi-step chain trace (`1 → 3 → 2`), `history.Nodup` violation
   (`not_valid_s₁_dup`), self-selected empty cell (`idealUpdate`), and `realExperiment` support.
4. Choice-free `[propext]` axiom guards for `Piano.findHint_eq_some` and `Relocation.valid_init`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Protocols.PIR.Preprocessing

open Cslib Cslib.Crypto.PRF Cslib.Crypto.Protocols.PIR.Preprocessing

/-! ### 1. Generic preprocessing PIR and Piano witnesses -/

section Piano

open Cslib.Crypto.Protocols.PIR.Preprocessing.Piano

private def downloadScheme (ι : Type) : Scheme ι (ι → Bool) Bool Unit Unit where
  preprocess x := pure x
  query h i := pure (h i, ())
  answer _ _ := ()
  reconstruct b _ := b
  refresh h _ _ _ := pure h

example (ι : Type) :
    (downloadScheme ι).IsCorrect ∧ (downloadScheme ι).IsPerfectlyPrivateWith (pure ()) := by
  refine ⟨?_, ?_⟩
  · refine Scheme.isCorrect_of_forall_preprocess fun x is h₀ hmem => ?_
    simp only [downloadScheme, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hmem
    subst hmem
    induction is with
    | nil => exact Scheme.isCorrectFrom_nil _ _ _
    | cons i is ih =>
      refine Scheme.isCorrectFrom_cons fun h' β hmem => ?_
      simp only [Scheme.step, downloadScheme, bind_pure_comp, map_pure, ProbComp.eval_pure,
        PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact ⟨rfl, ih⟩
  · intro St adv x k st₀
    simp only [Scheme.realAdaptiveView, downloadScheme, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind]
    induction k generalizing st₀ with
    | zero => simp [Scheme.realAdaptiveFrom, idealAdaptiveView]
    | succ k ih =>
      simp [Scheme.realAdaptiveFrom, idealAdaptiveView, idealAdaptiveStep, Scheme.realAdaptiveStep,
        ih]

private def exampleDB : Fin 2 × Fin 2 → Bool
  | (0, 0) => true
  | (0, 1) => false
  | (1, 0) => true
  | (1, 1) => true

private def examplePrimarySets : Fin 2 → Fin 2 → Fin 2
  | 0, 0 => 0
  | 0, 1 => 1
  | 1, 0 => 1
  | 1, 1 => 0

private def exampleReplOffsets : Fin 2 → Fin 2 → Fin 2
  | 0, 0 => 1
  | 0, 1 => 0
  | 1, 0 => 0
  | 1, 1 => 1

private def exampleBackupSets : Fin 2 → Fin 2 → Fin 2 → Fin 2
  | _, k, j => examplePrimarySets k j

private def exampleTable : HintTable 2 2 (Fin 2) (Fin 2) :=
  streamPreprocess exampleDB examplePrimarySets exampleReplOffsets exampleBackupSets

private def missPrimarySets : Fin 1 → Fin 2 → Fin 2 := fun _ _ => 1

private def missTable : HintTable 1 2 (Fin 2) (Fin 2) :=
  streamPreprocess exampleDB missPrimarySets exampleReplOffsets exampleBackupSets

/-- Concrete Piano execution: `findHint`, single- and two-query reconstruction, and primary-hint
miss boundary (`used 0` still increments to `1`, returning `false`). -/
example :
    findHint examplePrimarySets (0, 0) = some 0 ∧
      findHint examplePrimarySets (0, 1) = some 1 ∧
      (exampleTable.onlineStep exampleDB (0, 0)).2 = exampleDB (0, 0) ∧
      (exampleTable.onlineStep exampleDB (0, 0)).1.used 0 = 1 ∧
      (exampleTable.runOnlineSteps exampleDB [(0, 0), (0, 1)]).2 =
        [(0, 0), (0, 1)].map exampleDB ∧
      findHint missPrimarySets (0, 0) = none ∧
      (missTable.onlineStep exampleDB (0, 0)).1.used 0 = 1 ∧
      (missTable.onlineStep exampleDB (0, 0)).2 = false := by
  decide

private def allTrueDB : Fin 2 × Fin 2 → Bool := fun _ => true

private def allTrueTable : HintTable 2 2 (Fin 2) (Fin 2) :=
  streamPreprocess allTrueDB examplePrimarySets exampleReplOffsets exampleBackupSets

/-- Regression witness for `allTrueDB` (every set parity is `false`) across hint refresh. -/
example :
    ProbComp.eval
      (Prod.snd <$>
        (pianoIdealScheme 2 2 (Fin 2) (Fin 2)).runQueriesFrom allTrueDB allTrueTable
          [(0, 0), (0, 1)]) =
      PMF.pure [true, true] :=
  (HintTable.isCorrectFrom_pianoIdealScheme_of_canAnswerSeq (xs := [(0, 0), (0, 1)])
    (HintTable.valid_streamPreprocess allTrueDB examplePrimarySets exampleReplOffsets
      exampleBackupSets)
    ⟨⟨⟨0, rfl⟩, by decide⟩, ⟨⟨1, rfl⟩, by decide⟩, trivial⟩).1

/-- Backup-exhaustion boundary (`M₂ = 0`): `step` deterministically returns `(t, false)` without
mutating `t`. -/
private def exhaustedTable : HintTable 2 0 (Fin 2) (Fin 2) :=
  streamPreprocess allTrueDB examplePrimarySets (fun _ k => Fin.elim0 k) (fun _ k => Fin.elim0 k)

example :
    ProbComp.eval
      ((pianoIdealScheme 2 0 (Fin 2) (Fin 2)).step allTrueDB exhaustedTable (0, 0)) =
      PMF.pure (exhaustedTable, false) := by
  rw [HintTable.eval_step_pianoIdealScheme]
  rfl

/--
info: 'Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.findHint_eq_some' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms findHint_eq_some

end Piano

private theorem exp_neg_two_lt_quarter : Real.exp (-2 : ℝ) < 1 / 4 := by
  have he_gt : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hsq : (4 : ℝ) < Real.exp 2 := by
    calc (4 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
      _ = Real.exp 2 := by
        rw [← Real.exp_add]
        norm_num
  rw [show (-2 : ℝ) = -(2 : ℝ) from rfl, Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 2)]
  linarith

private theorem log_four_le_two : Real.log (2 + 2 : ℝ) ≤ 2 := by
  have he_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlt : (2 + 2 : ℝ) ≤ Real.exp 2 := by
    calc (2 + 2 : ℝ) ≤ 2.7 * 2.7 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := by nlinarith
      _ = Real.exp 2 := by
        rw [← Real.exp_add]
        norm_num
  calc Real.log (2 + 2 : ℝ) ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) hlt
    _ = 2 := Real.log_exp 2

private theorem sqrt_two_mul_two_add_log_four_le_three :
    Real.sqrt (2 * (2 + Real.log (2 + 2))) ≤ 3 := by
  have harg : 2 * (2 + Real.log (2 + 2)) ≤ 9 := by linarith [log_four_le_two]
  calc Real.sqrt (2 * (2 + Real.log (2 + 2))) ≤ Real.sqrt 9 := Real.sqrt_le_sqrt harg
    _ = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

section PianoFailure

open Cslib.Crypto.Protocols.PIR.Preprocessing.Piano
open Probability

private def cappedQueries : List (Fin 2 × Fin 2) := [(0, 0), (1, 1), (0, 1)]

/-- Deterministic chunk-capped `runQueries` failure probability is at most `3 / 16 < 1`. -/
example :
    ((ProbComp.eval ((pianoIdealScheme 4 2 (Fin 2) (Fin 2)).runQueries exampleDB
      cappedQueries)).toOuterMeasure {βs | βs ≠ cappedQueries.map exampleDB}).toReal ≤ 3 / 16 := by
  have h := toOuterMeasure_runQueries_pianoIdealScheme_ne_le (M₁ := 4) (M₂ := 2) exampleDB
    cappedQueries (by
      intro j
      fin_cases j <;> decide)
  rw [Fintype.card_fin] at h
  simp only [cappedQueries, List.length_cons, List.length_nil] at h ⊢
  norm_num at h
  exact h

/-- Positive non-vacuity instance on `Fin 2 × Fin 2` for
`toOuterMeasure_runQueries_replicate_pianoIdealScheme_ne_le`: for `Q = 2`, `M₁ = 8`, `M₂ = 4`, all
hypotheses hold and the joint failure bound is strictly `< 1`. -/
example :
    ((ProbComp.eval (do
      let xs ← OracleComp.replicate 2 (ProbComp.uniform (Fin 2 × Fin 2))
      let βs ← (pianoIdealScheme 8 4 (Fin 2) (Fin 2)).runQueries exampleDB xs
      pure (xs, βs))).toOuterMeasure {p | p.2 ≠ p.1.map exampleDB}).toReal < 1 := by
  have h := toOuterMeasure_runQueries_replicate_pianoIdealScheme_ne_le (Chunk := Fin 2)
    (Offset := Fin 2) exampleDB 2 8 4 (by simp only [Fintype.card_fin]; norm_num)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  have hpow : (2 : ℝ) * (((2 : ℝ) - 1) / 2) ^ 8 = 1 / 128 := by norm_num
  have hexp :
      Real.exp (-(((4 : ℝ) + 1 - 2 / 2) ^ 2 / ((4 : ℝ) + 1 + 2 / 2))) ≤ Real.exp (-2) :=
    Real.exp_le_exp.mpr (by norm_num)
  linarith [exp_neg_two_lt_quarter]

/-- Positive non-vacuity instance for
`toOuterMeasure_runQueries_replicate_pianoIdealScheme_ne_le_exp`: for `Q = 2`, `M₁ = 8`, `M₂ = 7`,
`κ = 2`, all threshold hypotheses hold and failure probability is `< 1`. -/
example :
    ((ProbComp.eval (do
      let xs ← OracleComp.replicate 2 (ProbComp.uniform (Fin 2 × Fin 2))
      let βs ← (pianoIdealScheme 8 7 (Fin 2) (Fin 2)).runQueries exampleDB xs
      pure (xs, βs))).toOuterMeasure {p | p.2 ≠ p.1.map exampleDB}).toReal < 1 := by
  have h := toOuterMeasure_runQueries_replicate_pianoIdealScheme_ne_le_exp (Chunk := Fin 2)
    (Offset := Fin 2) exampleDB (Q := 2) (M₁ := 8) (M₂ := 7) (κ := 2) (by norm_num)
    (by
      simp only [Fintype.card_fin]
      push_cast
      linarith [log_four_le_two])
    (by
      simp only [Fintype.card_fin]
      push_cast
      simp only [div_self (by norm_num : (2 : ℝ) ≠ 0), mul_one]
      linarith [log_four_le_two, sqrt_two_mul_two_add_log_four_le_three])
  have hexp1 : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- Negative boundary witness: when `M₂ = 0`, any nonempty query sequence fails `CanAnswerSeq`
with probability `1`. -/
example :
    ((ProbComp.eval ((pianoIdealScheme 2 0 (Fin 2) (Fin 2)).preprocess exampleDB)).toOuterMeasure
      {t | ¬ t.CanAnswerSeq exampleDB [(0, 0)]}).toReal = 1 := by
  have huniv : {t : HintTable 2 0 (Fin 2) (Fin 2) | ¬ t.CanAnswerSeq exampleDB [(0, 0)]} =
      Set.univ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, HintTable.CanAnswerSeq,
      HintTable.CanAnswer, not_and]
    intro _
    omega
  rw [huniv, PMF.toOuterMeasure_apply]
  simp [PMF.tsum_coe]

/-- Boundary witness: `Q = 0` queries satisfies the direct bound `< 1` even at `M₂ = 0`. -/
example :
    ((ProbComp.eval (do
      let xs ← OracleComp.replicate 0 (ProbComp.uniform (Fin 2 × Fin 2))
      let βs ← (pianoIdealScheme 4 0 (Fin 2) (Fin 2)).runQueries exampleDB xs
      pure (xs, βs))).toOuterMeasure {p | p.2 ≠ p.1.map exampleDB}).toReal < 1 := by
  have h := toOuterMeasure_runQueries_replicate_pianoIdealScheme_ne_le (Chunk := Fin 2)
    (Offset := Fin 2) exampleDB 0 4 0 (by simp only [Fintype.card_fin]; norm_num)
  simp only [Fintype.card_fin, Nat.cast_zero, zero_mul, zero_add, zero_div, sub_zero, add_zero,
    one_pow, div_one, Nat.cast_ofNat] at h
  have hexp1 : Real.exp (-1 : ℝ) < 1 / 2 := by
    rw [show (-1 : ℝ) = -(1 : ℝ) from rfl, Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]
    linarith [Real.exp_one_gt_d9]
  linarith

/-- Boundary witness: `Q = 0` queries satisfies the exponential bound `≤ Real.exp (-1)` at
`M₂ = 1`, `κ = 1`. -/
example :
    ((ProbComp.eval (do
      let xs ← OracleComp.replicate 0 (ProbComp.uniform (Fin 2 × Fin 2))
      let βs ← (pianoIdealScheme 4 1 (Fin 2) (Fin 2)).runQueries exampleDB xs
      pure (xs, βs))).toOuterMeasure {p | p.2 ≠ p.1.map exampleDB}).toReal ≤ Real.exp (-1) := by
  have hlog : Real.log (0 + 2 : ℝ) ≤ 1 := by
    calc Real.log (0 + 2 : ℝ) ≤ Real.log (Real.exp 1) :=
          Real.log_le_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
      _ = 1 := Real.log_exp 1
  exact toOuterMeasure_runQueries_replicate_pianoIdealScheme_ne_le_exp (Chunk := Fin 2)
    (Offset := Fin 2) exampleDB (Q := 0) (M₁ := 4) (M₂ := 1) (κ := 1) (by norm_num)
    (by simp only [Fintype.card_fin]; push_cast; linarith)
    (by
      simp only [Fintype.card_fin]
      push_cast
      rw [zero_div, mul_zero, zero_mul, Real.sqrt_zero]
      linarith)

end PianoFailure

section PianoAvailability

open Cslib.Crypto.Protocols.PIR.Preprocessing.Piano
open Probability

/-- Concrete stateful adaptive server over `Fin 2 × Fin 2` whose next query depends on the
previously observed server message `q 0`. -/
private def statefulAdaptiveServer :
    AdaptiveServer (Fin 2 × Fin 2) (Fin 2 → Fin 2) Bool (Fin 2) where
  chooseQuery st := pure (st, (st, st))
  onQuery _ q := pure (q 0, false)

/-- Adaptive Lemma C.2 witness: after `k = 2` adaptive steps against `statefulAdaptiveServer`, the
next adaptively chosen query misses all `M₁ = 4` primary hints with exact probability `1 / 16`. -/
example :
    ((ProbComp.eval (do
      let (T, st) ← realAdaptiveWithPrimarySets (M₁ := 4) (M₂ := 2)
        statefulAdaptiveServer exampleDB 2 0
      let (_, x) ← statefulAdaptiveServer.chooseQuery st
      pure (T, x))).toOuterMeasure
        {p | let (T, x) := p; ¬ ∃ i : Fin 4, T i x.1 = x.2}).toReal = 1 / 16 := by
  have h := toOuterMeasure_adaptive_noHint_pianoIdealScheme_eq (M₁ := 4) (M₂ := 2)
    statefulAdaptiveServer exampleDB 2 0
  refine h.trans ?_
  simp only [Fintype.card_fin]
  norm_num

/-- Fixed two-query injection placing both queries in chunk `0` before random permutation. -/
private def twoDistinctQueries : Fin 2 ↪ Fin 2 × Fin 2 :=
  ⟨fun i => (0, i), fun _ _ h => (Prod.mk.inj h).2⟩

/-- Full-database four-query injection covering all elements of `Fin 2 × Fin 2`. -/
private def allFourQueries : Fin 4 ↪ Fin 2 × Fin 2 :=
  ⟨fun i => (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩), fun a b h => by
    have h1 : a.val / 2 = b.val / 2 := congrArg Fin.val (Prod.mk.inj h).1
    have h2 : a.val % 2 = b.val % 2 := congrArg Fin.val (Prod.mk.inj h).2
    exact Fin.ext (by omega)⟩

/-- Exponential threshold Theorem C.3 witness (`Q = 2`, `M₁ = 8`, `M₂ = 7`, `κ = 2`): under a
uniform random database-index permutation of `Fin 2 × Fin 2`, failure probability is at most
`Real.exp (-2)`. -/
example :
    ((ProbComp.eval (do
      let π ← ProbComp.uniform (Equiv.Perm (Fin 2 × Fin 2))
      let xs := List.ofFn (twoDistinctQueries.trans π.toEmbedding)
      (pianoIdealScheme 8 7 (Fin 2) (Fin 2)).runQueries (exampleDB ∘ π.symm) xs)).toOuterMeasure
        {βs | βs ≠ (List.ofFn twoDistinctQueries).map exampleDB}).toReal ≤ Real.exp (-2) :=
  toOuterMeasure_runQueries_perm_pianoIdealScheme_ne_le_exp exampleDB (M₁ := 8) (M₂ := 7)
    twoDistinctQueries (κ := 2) (by norm_num)
    (by
      simp only [Fintype.card_fin]
      push_cast
      linarith [log_four_le_two])
    (by
      simp only [Fintype.card_fin]
      push_cast
      simp only [div_self (by norm_num : (2 : ℝ) ≠ 0), mul_one]
      linarith [log_four_le_two, sqrt_two_mul_two_add_log_four_le_three])

/-- Boundary witness (`Q = |Chunk × Offset| = 4`, full-database distinct queries, `M₁ = 8`,
`M₂ = 7`): `toOuterMeasure_runQueries_perm_pianoIdealScheme_ne_le` remains strictly `< 1`. -/
example :
    ((ProbComp.eval (do
      let π ← ProbComp.uniform (Equiv.Perm (Fin 2 × Fin 2))
      let xs := List.ofFn (allFourQueries.trans π.toEmbedding)
      (pianoIdealScheme 8 7 (Fin 2) (Fin 2)).runQueries (exampleDB ∘ π.symm) xs)).toOuterMeasure
        {βs | βs ≠ (List.ofFn allFourQueries).map exampleDB}).toReal < 1 := by
  have h := toOuterMeasure_runQueries_perm_pianoIdealScheme_ne_le exampleDB allFourQueries 8 7
    (by
      simp only [Fintype.card_fin]
      norm_num)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  have hpow : (4 : ℝ) * (((2 : ℝ) - 1) / 2) ^ 8 = 1 / 64 := by norm_num
  have hexp :
      Real.exp (-(((7 : ℝ) + 1 - 4 / 2) ^ 2 / ((7 : ℝ) + 1 + 4 / 2))) ≤ Real.exp (-2) :=
    Real.exp_le_exp.mpr (by norm_num)
  linarith [exp_neg_two_lt_quarter]

end PianoAvailability

section PianoPRF

open Cslib.Crypto Cslib.Crypto.Protocols.PIR.Preprocessing.Piano Cslib.Probability
  Turing.MultiTapeTM

private def prfTestDB : Fin 2 × BitString 1 → Bool
  | (0, δ) => δ 0
  | (1, δ) => !δ 0

private def prfTestWord : List Bool :=
  [false, false, true, true, true, false, false, true, false, true, true, false]

private theorem pianoTableBlocks_222_le (n : ℕ) :
    pianoTableBlocks 2 2 2 ≤ 2 ^ (n + 4) := by
  have h16 : 16 ≤ 2 ^ (n + 4) := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (n + 4) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left 4 n)
  simpa [pianoTableBlocks] using h16

/-- Concrete `pianoTableBlocks`, wire round-trip `decodePianoQuery_encodePianoQuery`, and
availability-conditioned `pianoPRFScheme` correctness witness on a non-constant `2 × 2` database. -/
example (family : List Bool → List Bool → List Bool) :
    pianoTableBlocks 2 2 1 = 10 ∧
      decodePianoQuery 2 2 (encodePianoQuery (c := 2) (ℓ := 2) (1, ![true, false])) =
        some (1, ![true, false]) ∧
      let tbl := decodePianoWord 2 1 2 1 prfTestWord
      let h := streamPreprocess prfTestDB tbl.primarySets tbl.replOffsets tbl.backupSets
      (pianoPRFScheme family (fun _ => 2) (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun n => n + 4)
        (pianoCoordPoints (fun _ => 2) (fun _ => 2) (fun _ => 1) (fun n => n + 4)
          (fun n => (by decide : pianoTableBlocks 2 2 1 ≤ 16).trans
            (by simpa [pianoTableBlocks] using pianoTableBlocks_222_le n))) 0).IsCorrectFrom
        prfTestDB h [(0, ![false]), (1, ![true])] := by
  refine ⟨rfl, decodePianoQuery_encodePianoQuery _, ?_⟩
  dsimp only
  have hval := HintTable.valid_streamPreprocess prfTestDB
    (decodePianoWord 2 1 2 1 prfTestWord).primarySets
    (decodePianoWord 2 1 2 1 prfTestWord).replOffsets
    (decodePianoWord 2 1 2 1 prfTestWord).backupSets
  have hcan : (streamPreprocess prfTestDB
      (decodePianoWord 2 1 2 1 prfTestWord).primarySets
      (decodePianoWord 2 1 2 1 prfTestWord).replOffsets
      (decodePianoWord 2 1 2 1 prfTestWord).backupSets).CanAnswerSeq prfTestDB
      [(0, ![false]), (1, ![true])] := by
    refine ⟨⟨⟨0, ?_⟩, by decide⟩, ⟨⟨1, ?_⟩, by decide⟩, trivial⟩
    · decide
    · decide
  exact (isCorrectFrom_pianoPRFScheme_of_canAnswerSeq family (fun _ => 2) (fun _ => 1)
    (fun _ => 2) (fun _ => 1) (fun n => n + 4) _ 0 hval hcan).1

/-- Adaptive, input-reading, two-query oracle adversary used to witness non-vacuity of
`isPPT_pianoPrivacyDistinguisher` and `pianoPRF_adaptivePrivate_canonical`: its first query depends
on `n`, and its second query's offset bit depends on the oracle's first reply. -/
private noncomputable def twoQueryPianoServer : OracleDistinguisher :=
  fun n _ => do
    let r₁ ← List.take 1 <$> ProbOracleComp.query ((), [n == 0, false])
    let r₂ ← List.take 1 <$> ProbOracleComp.query ((), [r₁.headD false, false, true])
    pure (r₂.headD false)

private theorem isOraclePPT_twoQueryPianoServer : IsOraclePPT encBool twoQueryPianoServer := by
  unfold twoQueryPianoServer
  have h1 : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool => List.take 1 <$> ProbOracleComp.query ((), [p.1 == 0, false])) :=
    IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
  have h2 : IsOraclePPTOn (encProd (encProd encUnary encBits) encBits) encBits
      (fun p : (ℕ × List Bool) × List Bool =>
        List.take 1 <$> ProbOracleComp.query ((), [p.2.headD false, false, true])) :=
    IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
  have h2m : IsOraclePPTOn (encProd (encProd encUnary encBits) encBits) encBool
      (fun p : (ℕ × List Bool) × List Bool => do
        let r₂ ← List.take 1 <$> ProbOracleComp.query ((), [p.2.headD false, false, true])
        pure (r₂.headD false)) := by
    have hm := h2.map (f := fun r₂ : List Bool => r₂.headD false) (output := encBool)
      (by realize_ppt)
    simpa only [bind_pure_comp] using hm
  exact (h1.bind_with (second := fun _ r₁ => do
      let r₂ ← List.take 1 <$> ProbOracleComp.query ((), [r₁.headD false, false, true])
      pure (r₂.headD false)) h2m).isOraclePPT

/-- Non-vacuity witness for `isPPT_pianoPrivacyDistinguisher`,
`computableInPolyTime_pianoCoordPoints`, and `pianoPRF_adaptivePrivate_canonical` instantiated on
the adaptive `twoQueryPianoServer`. -/
example (family : List Bool → List Bool → List Bool)
    (hfamily : PseudorandomFunctionOver (fun n => n + 4) (fun _ => 2) family)
    (db : ℕ → Fin 2 × BitString 2 → Bool) :
    IsPPT encBool (pianoPrivacyDistinguisher (fun _ => 2) (fun _ => 2) (fun _ => 2) (fun _ => 2)
      twoQueryPianoServer) ∧
      Negligible fun n =>
        Game.advantage
          (pianoPRFAdaptiveGame family (fun _ => 2) (fun _ => 2) (fun _ => 2) (fun _ => 2)
            (fun n => n + 4)
            (pianoCoordPoints (fun _ => 2) (fun _ => 2) (fun _ => 2) (fun n => n + 4)
              pianoTableBlocks_222_le)
            db twoQueryPianoServer n)
          (pianoSimAdaptiveGame (fun _ => 2) (fun _ => 2) twoQueryPianoServer n) := by
  have hc : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary := by realize_ppt
  have hin : ComputableInPolyTime (fun n : ℕ => n + 4) encUnary encUnary := by realize_ppt
  refine ⟨isPPT_pianoPrivacyDistinguisher hc hc hc hc isOraclePPT_twoQueryPianoServer, ?_⟩
  exact pianoPRF_adaptivePrivate_canonical hfamily hc hc hc hin pianoTableBlocks_222_le db
    twoQueryPianoServer isOraclePPT_twoQueryPianoServer

end PianoPRF

/-! ### 2. Invertible PRF negative boundary and Plinko `c = 4, w = 2` execution -/

section Plinko

open Cslib.Crypto.Protocols.PIR.Preprocessing.Plinko

private def emptyInverseIPRF : InvertiblePRF Unit (Fin 2) (Fin 2) where
  gen := pure ()
  eval _ x := x
  inv _ _ := ∅

example : ¬ emptyInverseIPRF.IsCorrectKey () := fun h => by
  simpa [emptyInverseIPRF] using (h 0 0).mpr rfl

private noncomputable abbrev exampleIPRF4 : InvertiblePRF (Fin 5 → Fin 2) (Fin 5) (Fin 2) :=
  idealInvertiblePRF (Fin 5) (Fin 2)

private theorem getHint_exampleIPRF4 (st : PlinkoState 4 2 3 2 (Fin 5 → Fin 2))
    (x : Fin 4 × Fin 2) :
    getHint exampleIPRF4 st x = getHintScan exampleIPRF4 st x :=
  getHint_eq_getHintScan st x (isCorrectKey_idealInvertiblePRF _)

private def exampleDB4 (x : Fin 4 × Fin 2) : Bool :=
  ![![true, false], ![false, true], ![true, true], ![false, true]] x.1 x.2

private def exampleKeys4 : Fin 4 → Fin 5 → Fin 2 :=
  ![![0, 1, 0, 1, 0], ![1, 0, 1, 0, 1], ![0, 0, 1, 1, 0], ![1, 1, 1, 0, 1]]

private def exampleRegBlocks4 : Fin 5 → Finset (Fin 4) :=
  ![{0, 1, 2}, {1, 2, 3}, {0, 2, 3}, {0, 1, 2}, {0, 1, 2}]

private def exampleBackupBlocks4 : Fin 5 → Finset (Fin 4) :=
  ![{0, 1}, {0, 1}, {0, 1}, {0, 1}, {2, 3}]

private noncomputable abbrev exampleState4 : PlinkoState 4 2 3 2 (Fin 5 → Fin 2) :=
  streamPreprocess exampleIPRF4 exampleDB4 exampleKeys4 exampleRegBlocks4 exampleBackupBlocks4

private theorem exampleState4_valid : exampleState4.Valid exampleIPRF4 exampleDB4 :=
  PlinkoState.valid_streamPreprocess (nReg := 3) (nBackup := 2) exampleIPRF4 exampleDB4
    exampleKeys4 exampleRegBlocks4 exampleBackupBlocks4

private theorem exampleState4_canAnswerSeq :
    exampleState4.CanAnswerSeq exampleIPRF4 exampleDB4 [(0, 0), (3, 0), (0, 0)] := by
  refine ⟨Or.inr ?_, Or.inr ?_, Or.inl ?_, trivial⟩ <;>
    simp only [PlinkoState.nextState, getHint_exampleIPRF4] <;> decide

/-- Concrete Plinko `c = 4, w = 2` trace: regular hint lookup, backup promotion of slot `3`,
promoted-hint lookup with effective block set `{0, 2, 3}`, and post-promotion database update. -/
example :
    let st1 := exampleState4.nextState exampleIPRF4 exampleDB4 (0, 0)
    let upd := updateHint exampleIPRF4 (updateDB exampleDB4 (0, 0) false).1 st1
    (getHintScan exampleIPRF4 exampleState4 (0, 0)).map MatchedHint.slot = some 0 ∧
      st1.cache (0, 0) = some (true, 3) ∧
      (getHintScan exampleIPRF4 st1 (3, 0)).map (fun t => (t.slot, t.blocks)) =
        some (3, {0, 2, 3}) ∧
      upd.cache (0, 0) = some (false, 3) := by
  dsimp only [PlinkoState.nextState, updateDB]
  simp only [getHint_exampleIPRF4]
  decide

example :
    let upd := updateHint exampleIPRF4 (updateDB exampleDB4 (0, 0) false).1
      (exampleState4.nextState exampleIPRF4 exampleDB4 (0, 0))
    (plinkoScheme 4 2 3 2 exampleIPRF4).IsCorrectFrom (updateDB exampleDB4 (0, 0) false).2
      upd [(3, 0), (0, 0)] := by
  have hval := PlinkoState.valid_updateHint (0, 0) false
    (PlinkoState.valid_nextState exampleState4_valid (isCorrectKey_idealInvertiblePRF _)
      exampleState4_canAnswerSeq.1)
    (by simp [isCorrectKey_idealInvertiblePRF])
  have hcan : (updateHint exampleIPRF4 (updateDB exampleDB4 (0, 0) false).1
      (exampleState4.nextState exampleIPRF4 exampleDB4 (0, 0))).CanAnswerSeq exampleIPRF4
      (updateDB exampleDB4 (0, 0) false).2 [(3, 0), (0, 0)] := by
    refine ⟨(PlinkoState.canAnswer_updateHint_iff _ _ _ _).mpr exampleState4_canAnswerSeq.2.1,
      Or.inl ?_, trivial⟩
    dsimp only [PlinkoState.nextState, updateDB]
    simp only [getHint_exampleIPRF4]
    decide
  exact (PlinkoState.isCorrectFrom_plinkoScheme_of_canAnswerSeq hval
    (fun _ => isCorrectKey_idealInvertiblePRF _) hcan).1

end Plinko

/-! ### 3. Wang–Ren Relocation trace, `Nodup` counterexample, and empty-cell boundary -/

section Relocation

open Cslib.Crypto.Protocols.PIR.Preprocessing.Relocation

/--
info: 'Cslib.Crypto.Protocols.PIR.Preprocessing.Relocation.valid_init' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms valid_init

private def testPerm : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3

private def s₀ : RelocationState 2 4 := init testPerm
private def s₁ : RelocationState 2 4 := relocate s₀ 1
private def s₂ : RelocationState 2 4 := relocate s₁ 3
private theorem hm24 : 2 ≤ 4 := by omega

/-- Concrete chain `1 → 3 → 2`, `realRunSteps` on occupied and empty slots, and ideal array
coupling. -/
example :
    locate s₀ 0 hm24 = 1 ∧ locate s₁ 0 hm24 = 3 ∧ locate s₂ 0 hm24 = 2 ∧
      startOfChain s₂ 2 = 1 ∧ endOfChain s₂ 1 = 2 ∧
      access s₂ 2 = some 0 ∧ access s₂ 0 = some 1 ∧
      (realRunSteps s₀ [1, 3] hm24).2 = [some 3, some 2] ∧
      (realRunSteps s₀ [2, 1] hm24).2 = [none, some 3] ∧
      stateToIdealArray s₂ 1 = .consumed ∧ stateToIdealArray s₂ 2 = .elem 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Non-empty relocation branch lies in the support of `realExperiment`. -/
example :
    (⟨fun e => locate s₀ e hm24, [some 3, some 2]⟩ : RelocationOutput 2 4) ∈
      (Relocation.realExperiment 2 4 2 ![1, 3] hm24).eval.support := by
  simp only [Relocation.realExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨testPerm, Cslib.Probability.PMF.mem_support_uniformOfFintype testPerm, rfl⟩

/-- Relocating position `1` twice violates `Valid` and places element `0` at two unconsumed
positions (`2` and `3`), breaking `locate`/`access` invertibility. -/
private def s₁_dup : RelocationState 2 4 := relocate s₁ 1

example :
    ¬ s₁_dup.Valid ∧ (2 : Fin 4) ∉ s₁_dup.history ∧ (3 : Fin 4) ∉ s₁_dup.history ∧
      access s₁_dup 2 = some 0 ∧ access s₁_dup 3 = some 0 ∧
      locate s₁_dup 0 hm24 = 3 ∧ locate s₁_dup 0 hm24 ≠ 2 := by
  refine ⟨?_, by decide, by decide, rfl, rfl, by decide, by decide⟩
  simp [RelocationState.Valid, s₁_dup, s₁, s₀, init, relocate]

/-- Querying empty position `1` when its destination is `1` itself consumes cell `1` and outputs
`none` (matching `realRunSteps`). -/
private def selfA : Fin 2 → IdealCell 1 := ![.elem 0, .empty]

example :
    (idealUpdate selfA 1 1).2 = none ∧ (idealUpdate selfA 1 1).1 1 = .consumed ∧
      (idealUpdate selfA 1 1).1 0 = .elem 0 ∧
      (realRunSteps (init (m := 1) (1 : Equiv.Perm (Fin 2))) [1] (by omega)).2 = [none] :=
  ⟨rfl, rfl, rfl, rfl⟩

end Relocation

end CslibFrontierTests.Crypto.Protocols.PIR.Preprocessing
