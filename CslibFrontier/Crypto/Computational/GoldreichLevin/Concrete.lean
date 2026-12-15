/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GoldreichLevin.HardCore
public import CslibFrontier.Crypto.Computational.GoldreichLevin.WordListDecoder
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.HardCore.Concrete
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate

/-!
# Conditional Goldreich–Levin reduction steps and oracle list-decoding bounds

Resource-parametric conditional `Game.IndistinguishableWithin` and `Game.SuccWithin` transfer
steps and closed-form oracle list-decoding query and simultaneous failure bounds for
Goldreich–Levin.

The concrete transfer theorems here are **conditional reduction steps**, not end-to-end concrete
security endpoints: the seeded Goldreich–Levin steps assume the caller supplies a seeded
evaluator whose `wordInverter` is admitted to the source inversion budget. Deriving explicit
concrete machine runtime and overhead budgets for `paddedPredictor` and `wordInverter` remains open
in `#4088`, whereas `CslibFrontier/Crypto/Computational/HardCore/Concrete.lean` provides the
shared conditional uniform step (`indistinguishableWithin_uniform_of_predictor_within`) and
finite-control accounting for `hardCorePredictor`.

## Main definitions

* `listDecodeFailureGame`: unpruned simultaneous list-decoding failure `Game` against a Boolean
  oracle.
* `listDecodePrunedFailureGame`: pruned simultaneous list-decoding failure `Game` against a
  Boolean oracle.

## Main results

* `parityPrediction_indistinguishableWithin_of_wordInverter_within`,
  `paddedPrediction_indistinguishableWithin_of_wordInverter_within`,
  `generator_indistinguishableWithin_of_wordInverter_within`: conditional resource-parametric
  seeded Goldreich–Levin transfer steps from inversion security.
* `oracleListDecode_isQueryBounded`, `oracleListDecode_queriesSatisfy`,
  `oracleListDecodePruned_isQueryBounded`, `oracleListDecodePruned_queriesSatisfy`: closed-form
  polynomial query-count and query-length budgets for `oracleListDecode` and
  `oracleListDecodePruned`.
* `succProbability_listDecodeFailureGame_le_quarter`,
  `succProbability_listDecodePrunedFailureGame_le_half`: pointwise `1 / 4` and `1 / 2` simultaneous
  failure bounds.

## References

* [O. Goldreich, L. Levin, *A Hard-Core Predicate for All One-Way Functions*][GoldreichLevin1989]
* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*][Goldreich2008], Theorem 7.8
* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*, March 2007 draft
  `r4.pdf`][Goldreich2007DraftR4], Theorem 7.7 and Proposition 8.9
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Chapter 9.
-/

public section

namespace Cslib.Crypto.GoldreichLevin

open Probability BitString Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Conditional seeded Goldreich–Levin reduction steps -/

/-- Exact nonnegative `Game.advantage` formulation of `word_prediction_advantage_le`. -/
private theorem parityPrediction_advantage_le_of_seeded (f : List Bool → List Bool)
    (adversary : Distinguisher) (evaluate : (ℕ × List Bool) → List Bool → Bool) (c d : ℕ)
    (hrealize : ∀ n input, ProbComp.eval (adversary n input) =
      (uniformList (c * ((encProd encUnary encBits (n, input)).length + 1) ^ d)).map
        (evaluate (n, input)))
    (degree n : ℕ) :
    Game.advantage (ProbComp.eval (parityPredictionGame f adversary n))
        (PMF.uniformOfFintype Bool) ≤
      8 * Game.succProbability
          (ProbComp.eval (inversionGame f (wordInverter f evaluate c d degree) n)) +
        1 / (precision degree n : ℝ≥0) := by
  apply NNReal.coe_le_coe.mp
  have hword := word_prediction_advantage_le f adversary evaluate c d hrealize degree n
  rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_natCast, Game.coe_succProbability]
  change (Game.guessingAdvantage (ProbComp.eval (parityPredictionGame f adversary n)) : ℝ) ≤ _
  rw [Game.coe_guessingAdvantage]
  exact hword.trans (by linarith)

/-- **Conditional Goldreich–Levin parity-prediction step:** given `(SourceWithin, ε)` inversion
security of `f`, this step transfers the concrete bound
`8 * ε n (mapRes n r) + 1 / precision (deg n r) n` to `parityPredictionGame f` under the explicit
premise `hrealize` that each `A` in `TargetWithin n r` admits a seeded evaluator `evaluate` (fixing
its output law and polynomial tape length, without constraining machine runtime) whose constructed
`wordInverter f evaluate c d (deg n r)` belongs to `SourceWithin n (mapRes n r)`. Deriving concrete
machine overhead budgets for `wordInverter` remains open in `#4088`. -/
theorem parityPrediction_indistinguishableWithin_of_wordInverter_within
    {SourceResource TargetResource : Type*} {f : List Bool → List Bool}
    {SourceWithin : ℕ → SourceResource → Inverter → Prop}
    {TargetWithin : ℕ → TargetResource → Distinguisher → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hinv : Game.SuccWithin (fun I n => ProbComp.eval (inversionGame f I n)) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (deg : ℕ → TargetResource → ℕ)
    (hrealize : ∀ n r (A : Distinguisher), TargetWithin n r A →
      ∃ (c d : ℕ) (evaluate : (ℕ × List Bool) → List Bool → Bool),
        (∀ n' input, ProbComp.eval (A n' input) =
          (uniformList (c * ((encProd encUnary encBits (n', input)).length + 1) ^ d)).map
            (evaluate (n', input))) ∧
        SourceWithin n (mapRes n r) (wordInverter f evaluate c d (deg n r))) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (parityPredictionGame f A n))
      (fun _ _ => PMF.uniformOfFintype Bool)
      TargetWithin (fun n r => 8 * ε n (mapRes n r) + 1 / (precision (deg n r) n : ℝ≥0)) := by
  intro n r A hA
  obtain ⟨c, d, evaluate, hseed, hw⟩ := hrealize n r A hA
  have hle := hinv n (mapRes n r) (wordInverter f evaluate c d (deg n r)) hw
  exact (parityPrediction_advantage_le_of_seeded f A evaluate c d hseed (deg n r) n).trans
    (add_le_add (mul_le_mul_of_nonneg_left hle zero_le) le_rfl)

/-- Helper connecting `predictionGame (paddedFunction f) paddedPredicate` at parameter `n` to
`wordInverter` at `n / 2` along a seeded realization of `paddedPredictor A (n % 2)`. -/
private theorem paddedPrediction_advantage_le_of_seeded (f : List Bool → List Bool)
    (A : Distinguisher) (evaluate : (ℕ × List Bool) → List Bool → Bool) (c d n : ℕ)
    (hseed : ∀ n' input, ProbComp.eval (paddedPredictor A (n % 2) n' input) =
      (uniformList (c * ((encProd encUnary encBits (n', input)).length + 1) ^ d)).map
        (evaluate (n', input)))
    (degree : ℕ) :
    Game.advantage (ProbComp.eval (predictionGame (paddedFunction f) paddedPredicate A n))
        (PMF.uniformOfFintype Bool) ≤
      8 * Game.succProbability
          (ProbComp.eval (inversionGame f (wordInverter f evaluate c d degree) (n / 2))) +
        1 / (precision degree (n / 2) : ℝ≥0) := by
  have hgame := eval_paddedPrediction f A (n / 2) (n % 2) (by omega)
  rw [show 2 * (n / 2) + n % 2 = n by omega] at hgame
  rw [hgame]
  exact parityPrediction_advantage_le_of_seeded f (paddedPredictor A (n % 2)) evaluate c d
    hseed degree (n / 2)

/-- **Conditional padded hard-core prediction step:** given `(SourceWithin, ε)` inversion security
of `f`, this step transfers the concrete bound
`8 * ε (n / 2) (mapRes n r) + 1 / precision (deg n r) (n / 2)` to
`predictionGame (paddedFunction f) paddedPredicate` at both even and odd seed lengths `n`, under
the explicit premise `hrealize` supplying a seeded evaluator for `paddedPredictor A (n % 2)` whose
`wordInverter` belongs to `SourceWithin (n / 2) (mapRes n r)`. Concrete machine-overhead accounting
for `paddedPredictor` and `wordInverter` remains open in `#4088`. -/
theorem paddedPrediction_indistinguishableWithin_of_wordInverter_within
    {SourceResource TargetResource : Type*} {f : List Bool → List Bool}
    {SourceWithin : ℕ → SourceResource → Inverter → Prop}
    {TargetWithin : ℕ → TargetResource → Distinguisher → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hinv : Game.SuccWithin (fun I m => ProbComp.eval (inversionGame f I m)) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (deg : ℕ → TargetResource → ℕ)
    (hrealize : ∀ n r (A : Distinguisher), TargetWithin n r A →
      ∃ (c d : ℕ) (evaluate : (ℕ × List Bool) → List Bool → Bool),
        (∀ n' input, ProbComp.eval (paddedPredictor A (n % 2) n' input) =
          (uniformList (c * ((encProd encUnary encBits (n', input)).length + 1) ^ d)).map
            (evaluate (n', input))) ∧
        SourceWithin (n / 2) (mapRes n r) (wordInverter f evaluate c d (deg n r))) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (predictionGame (paddedFunction f) paddedPredicate A n))
      (fun _ _ => PMF.uniformOfFintype Bool)
      TargetWithin
      (fun n r => 8 * ε (n / 2) (mapRes n r) + 1 / (precision (deg n r) (n / 2) : ℝ≥0)) := by
  intro n r A hA
  obtain ⟨c, d, evaluate, hseed, hw⟩ := hrealize n r A hA
  have hle := hinv (n / 2) (mapRes n r) (wordInverter f evaluate c d (deg n r)) hw
  exact (paddedPrediction_advantage_le_of_seeded f A evaluate c d n hseed (deg n r)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hle zero_le) le_rfl)

/-- **Conditional one-bit PRG step from inversion security:** when `f` preserves uniform
distributions (for instance any length-preserving permutation via
`BitString.uniformList_map_of_bijective`), this step composes
`paddedPrediction_indistinguishableWithin_of_wordInverter_within` with
`Cslib.Crypto.indistinguishableWithin_uniform_of_predictor_within` (`HardCore.Concrete`) to bound
distinguishing advantage against `generator f` vs `BitString.uniformList (n + 1)` under the
explicit premise `hrealize` supplying, for both fixed trials `trial : Bool`, a seeded evaluator for
`paddedPredictor (hardCorePredictor D trial) (n % 2)` whose `wordInverter` is admitted to
`SourceWithin (n / 2) (mapRes n r)`. Concrete runtime/overhead accounting for `paddedPredictor`
and `wordInverter` remains open in `#4088`. -/
theorem generator_indistinguishableWithin_of_wordInverter_within
    {SourceResource TargetResource : Type*} {f : List Bool → List Bool}
    (huniform : ∀ n, (BitString.uniformList n).map f = BitString.uniformList n)
    {SourceWithin : ℕ → SourceResource → Inverter → Prop}
    {TargetWithin : ℕ → TargetResource → Distinguisher → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hinv : Game.SuccWithin (fun I m => ProbComp.eval (inversionGame f I m)) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (deg : ℕ → TargetResource → ℕ)
    (hrealize : ∀ n r (D : Distinguisher) (trial : Bool), TargetWithin n r D →
      ∃ (c d : ℕ) (evaluate : (ℕ × List Bool) → List Bool → Bool),
        (∀ n' input, ProbComp.eval (paddedPredictor (hardCorePredictor D trial) (n % 2) n' input) =
          (uniformList (c * ((encProd encUnary encBits (n', input)).length + 1) ^ d)).map
            (evaluate (n', input))) ∧
        SourceWithin (n / 2) (mapRes n r) (wordInverter f evaluate c d (deg n r))) :
    Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prgRealGame (generator f) D n))
      (fun D n => distinguishingGame (BitString.uniformList (n + 1)) (D n))
      TargetWithin
      (fun n r => 8 * ε (n / 2) (mapRes n r) + 1 / (precision (deg n r) (n / 2) : ℝ≥0)) := by
  have hunif : ∀ n, (BitString.uniformList n).map (paddedFunction f) = BitString.uniformList n :=
    paddedFunction_uniform huniform
  let PredWithin : ℕ → TargetResource → Distinguisher → Prop :=
    fun n r P => ∃ D : Distinguisher, TargetWithin n r D ∧
      (P = hardCorePredictor D false ∨ P = hardCorePredictor D true)
  have hpred : Game.IndistinguishableWithin
      (fun P n => ProbComp.eval (predictionGame (paddedFunction f) paddedPredicate P n))
      (fun _ _ => PMF.uniformOfFintype Bool)
      PredWithin
      (fun n r => 8 * ε (n / 2) (mapRes n r) + 1 / (precision (deg n r) (n / 2) : ℝ≥0)) := by
    refine paddedPrediction_indistinguishableWithin_of_wordInverter_within hinv mapRes deg ?_
    rintro n r P ⟨D, hD, rfl | rfl⟩
    · exact hrealize n r D false hD
    · exact hrealize n r D true hD
  refine indistinguishableWithin_uniform_of_predictor_within hunif hpred (fun _ r => r) ?_
  intro n r D hD
  exact ⟨⟨D, hD, Or.inl rfl⟩, ⟨D, hD, Or.inr rfl⟩⟩

/-! ### 2. Closed-form oracle list-decoding budgets and simultaneous failure bounds -/

private theorem length_listSingles (dimension : ℕ) :
    (listSingles dimension).length = dimension := by
  simp [listSingles_eq_ofFn]

private theorem length_of_mem_listSingles {dimension : ℕ} {c : List Bool}
    (hc : c ∈ listSingles dimension) : c.length = dimension := by
  rw [listSingles_eq_ofFn] at hc
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
  simp

private theorem length_nonzeroSelectors_le (k : ℕ) : (nonzeroSelectors k).length ≤ 2 ^ k := by
  unfold nonzeroSelectors
  exact (List.length_filter_le _ _).trans_eq (length_enumList k)

private theorem length_candidateQueries_eq (dimension : ℕ) (rows selectors : List (List Bool)) :
    (candidateQueries dimension rows selectors).length = dimension * selectors.length := by
  rw [candidateQueries,
    List.length_flatMap_of_forall_length_eq fun _ _ => List.length_map _,
    length_listSingles]

private theorem length_listDecodeQueries_le (dimension precision : ℕ) (masks : List Bool) :
    (listDecodeQueries dimension precision masks).length ≤
      dimension * (16 * dimension * precision ^ 4 + 2) := by
  rw [listDecodeQueries, length_candidateQueries_eq]
  exact Nat.mul_le_mul_left dimension
    ((length_nonzeroSelectors_le _).trans (guessCount_listMaskCount_le dimension precision))

private theorem length_listDecodePrunedQueries_le (dimension precision : ℕ)
    (masks samples : List Bool) :
    (listDecodePrunedQueries dimension precision masks samples).length ≤
      dimension * (16 * dimension * precision ^ 4 + 2) +
        256 * dimension * precision ^ 6 + 128 * precision ^ 2 := by
  rw [listDecodePrunedQueries, List.length_append, length_listRows]
  have h1 := length_listDecodeQueries_le dimension precision masks
  have h2 := pruneSampleCount_le dimension precision
  omega

private theorem mem_candidateQueries_length_le {dimension : ℕ}
    {rows selectors : List (List Bool)} {q : List Bool}
    (hq : q ∈ candidateQueries dimension rows selectors) :
    q.length ≤ dimension := by
  rw [candidateQueries, List.mem_flatMap] at hq
  rcases hq with ⟨c, hc, hmem⟩
  rw [List.mem_map] at hmem
  rcases hmem with ⟨s, _, rfl⟩
  exact (List.length_zipWith.trans_le (Nat.min_le_left _ _)).trans_eq
    (length_of_mem_listSingles hc)

private theorem mem_listDecodeQueries_length_le {dimension precision : ℕ} {masks q : List Bool}
    (hq : q ∈ listDecodeQueries dimension precision masks) :
    q.length ≤ dimension :=
  mem_candidateQueries_length_le hq

private theorem mem_listDecodePrunedQueries_length_le {dimension precision : ℕ}
    {masks samples q : List Bool}
    (hq : q ∈ listDecodePrunedQueries dimension precision masks samples) :
    q.length ≤ dimension := by
  rw [listDecodePrunedQueries, List.mem_append] at hq
  rcases hq with hq | hq
  · exact mem_listDecodeQueries_length_le hq
  · exact (length_of_mem_listRows hq).le

private theorem isQueryBounded_queryBatch (queries : List (List Bool)) :
    (queryBatch queries).IsQueryBounded queries.length := by
  unfold queryBatch
  have hstep : ∀ replies : List Bool, (queryBatchStep queries replies).IsQueryBounded 1 := by
    intro replies
    unfold queryBatchStep
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr <|
      (OracleComp.isCostBounded_map_iff _ _ _).mpr <|
        ProbOracleComp.IsQueryBounded.query ((), queries.getD replies.length [])
  simpa only [mul_one] using OracleComp.IsCostBounded.iterate hstep queries.length []

private theorem queriesSatisfy_queryBatch_length_le (queries : List (List Bool)) (dimension : ℕ)
    (hlen : ∀ q ∈ queries, q.length ≤ dimension) :
    (queryBatch queries).QueriesSatisfy (fun req => req.2.length ≤ dimension) := by
  have hget : ∀ i : ℕ, (queries.getD i []).length ≤ dimension := by
    intro i
    rw [List.getD_eq_getElem?_getD]
    cases h : queries[i]? with
    | none => simp
    | some q => exact hlen q (List.mem_of_getElem? h)
  have h1 : ∀ replies : List Bool,
      ProbOracleComp.QueriesSatisfy (fun req => req.2.length ≤ dimension)
        (queryBatchStep queries replies) := by
    intro replies
    unfold queryBatchStep
    exact (OracleComp.queriesSatisfy_map_iff _ _).mpr <|
      (OracleComp.queriesSatisfy_map_iff _ _).mpr <|
        ProbOracleComp.QueriesSatisfy.query (hget replies.length)
  unfold queryBatch
  simpa only [OracleComp.QueriesSatisfy, Nat.mul_zero] using
    OracleComp.IsCostBounded.iterate h1 queries.length []

/-- Closed-form polynomial query-count budget for the unpruned oracle list decoder
`oracleListDecode`. This bounds external oracle calls structurally without claiming a machine-time
bound. -/
theorem oracleListDecode_isQueryBounded (p : ListDecodeParams) :
    (oracleListDecode p).IsQueryBounded
      (p.dimension * (16 * p.dimension * p.precision ^ 4 + 2)) := by
  unfold oracleListDecode
  rw [show p.dimension * (16 * p.dimension * p.precision ^ 4 + 2) =
      0 + p.dimension * (16 * p.dimension * p.precision ^ 4 + 2) by omega]
  refine (ProbOracleComp.IsQueryBounded.sample _).bind fun masks => ?_
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    ((isQueryBounded_queryBatch _).mono
      (length_listDecodeQueries_le p.dimension p.precision masks))

/-- Every external query issued by `oracleListDecode p` has bit-length at most `p.dimension`. -/
theorem oracleListDecode_queriesSatisfy (p : ListDecodeParams) :
    (oracleListDecode p).QueriesSatisfy (fun req => req.2.length ≤ p.dimension) := by
  unfold oracleListDecode
  refine OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _) fun masks => ?_
  exact (OracleComp.queriesSatisfy_map_iff _ _).mpr
    (queriesSatisfy_queryBatch_length_le _ p.dimension
      fun _ hq => mem_listDecodeQueries_length_le hq)

/-- Closed-form polynomial query-count budget for the pruned oracle list decoder
`oracleListDecodePruned`. This is a structural query budget, not a machine-time claim. -/
theorem oracleListDecodePruned_isQueryBounded (p : ListDecodeParams) :
    (oracleListDecodePruned p).IsQueryBounded
      (p.dimension * (16 * p.dimension * p.precision ^ 4 + 2) +
        256 * p.dimension * p.precision ^ 6 + 128 * p.precision ^ 2) := by
  unfold oracleListDecodePruned
  set budget := p.dimension * (16 * p.dimension * p.precision ^ 4 + 2) +
    256 * p.dimension * p.precision ^ 6 + 128 * p.precision ^ 2
  rw [show budget = 0 + (0 + budget) by omega]
  refine (ProbOracleComp.IsQueryBounded.sample _).bind fun masks => ?_
  refine (ProbOracleComp.IsQueryBounded.sample _).bind fun samples => ?_
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    ((isQueryBounded_queryBatch _).mono
      (length_listDecodePrunedQueries_le p.dimension p.precision masks samples))

/-- Every external query issued by `oracleListDecodePruned p` has bit-length at most
`p.dimension`. -/
theorem oracleListDecodePruned_queriesSatisfy (p : ListDecodeParams) :
    (oracleListDecodePruned p).QueriesSatisfy (fun req => req.2.length ≤ p.dimension) := by
  unfold oracleListDecodePruned
  refine OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _) fun masks => ?_
  refine OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _) fun samples => ?_
  exact (OracleComp.queriesSatisfy_map_iff _ _).mpr
    (queriesSatisfy_queryBatch_length_le _ p.dimension
      fun _ hq => mem_listDecodePrunedQueries_length_le hq)

/-- Unpruned simultaneous list-decoding failure `Game` for `oracleListDecode` against Boolean
oracle `B`: succeeds (`true`) when the output list fails completeness at correlation
`1 / 2 + 1 / precision n`, `Nodup`, or size `≤ 16 * n * (precision n) ^ 4 + 2`. -/
@[expose] noncomputable def listDecodeFailureGame (precision : ℕ → ℕ)
    (B : ∀ n, BitString n → Bool) (n : ℕ) : Game :=
  letI := Classical.propDecidable
  (ProbOracleComp.runWith (bitStringOracle (B n)) (oracleListDecode ⟨n, precision n⟩) ()).map
    fun res => decide (¬ ((∀ x : BitString n,
      1 / 2 + 1 / (precision n : ℝ) ≤ agreement (B n) x → List.ofFn x ∈ res.1) ∧
      res.1.Nodup ∧ res.1.length ≤ 16 * n * (precision n) ^ 4 + 2))

/-- Pruned simultaneous list-decoding failure `Game` for `oracleListDecodePruned` against Boolean
oracle `B`: succeeds (`true`) when the output list fails Goldreich Theorem 7.8 completeness,
soundness (`1 / 2 + 1 / (2 * precision n)`), element length (`w.length = n`), `Nodup`, or
size `≤ (precision n) ^ 2`. -/
@[expose] noncomputable def listDecodePrunedFailureGame (precision : ℕ → ℕ)
    (B : ∀ n, BitString n → Bool) (n : ℕ) : Game :=
  letI := Classical.propDecidable
  (ProbOracleComp.runWith (bitStringOracle (B n))
      (oracleListDecodePruned ⟨n, precision n⟩) ()).map
    fun res => decide (¬ ((∀ x : BitString n,
      1 / 2 + 1 / (precision n : ℝ) ≤ agreement (B n) x → List.ofFn x ∈ res.1) ∧
      (∀ x : BitString n, List.ofFn x ∈ res.1 →
        1 / 2 + 1 / (2 * (precision n : ℝ)) ≤ agreement (B n) x) ∧
      (∀ w ∈ res.1, w.length = n) ∧
      res.1.Nodup ∧ res.1.length ≤ (precision n) ^ 2))

private theorem succProbability_map_decide_not_le {α : Type*} (p : PMF α) (P : α → Prop)
    (d : DecidablePred fun a => ¬ P a) {q : ℝ≥0∞} (hq : q ≠ ⊤)
    (h : p.toOuterMeasure {a | ¬ P a} ≤ q) :
    Game.succProbability (p.map fun a => @decide (¬ P a) (d a)) ≤ q.toNNReal := by
  have hsing : (p.map fun a => @decide (¬ P a) (d a)) true = p.toOuterMeasure {a | ¬ P a} := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    congr 1
    ext a
    simp
  rw [Game.succProbability, hsing]
  exact ENNReal.toNNReal_mono hq h

/-- Helper: `oracleListDecode` fails the unpruned simultaneous specification against
`bitStringOracle` with probability at most `1 / 4` whenever `0 < precision`. -/
private theorem oracleListDecode_bitStringOracle_failure_le_quarter
    (p : ListDecodeParams) (hprec : 0 < p.precision) (B : BitString p.dimension → Bool) :
    ((ProbOracleComp.runWith (bitStringOracle B) (oracleListDecode p) ()).map
        Prod.fst).toOuterMeasure
      {L : List (List Bool) |
        ¬ ((∀ x : BitString p.dimension,
            1 / 2 + 1 / (p.precision : ℝ) ≤ agreement B x → List.ofFn x ∈ L) ∧
          L.Nodup ∧ L.length ≤ 16 * p.dimension * p.precision ^ 4 + 2)} ≤
      (1 / 4 : ℝ≥0∞) := by
  rw [bitStringOracle, runWith_oracleListDecode_predictorOracle, PMF.map_comp]
  have hbase := decode_listMaskCount_simultaneous_failure_le_quarter
    (fun q : BitString p.dimension => bitStringPredictor B (List.ofFn q)) hprec
  rw [decode, ← uniformList_blocks, PMF.map_comp, PMF.toOuterMeasure_map_apply] at hbase
  rw [PMF.map_comp, PMF.toOuterMeasure_map_apply]
  refine le_trans ((uniformList _).toOuterMeasure.mono ?_) hbase
  intro masks hbad
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_def] at hbad ⊢
  intro hgood
  apply hbad
  refine ⟨fun x hx => (mem_wordListDecode_ofFn_iff _ masks x).mpr (hgood x (by
      simpa only [bitStringPredictor_ofFn] using hx)),
    nodup_wordListDecode _ _ _ masks, length_wordListDecode_le _ _ _ masks⟩

/-- Pointwise `1 / 4` failure bound for `listDecodeFailureGame` against any Boolean oracle `B`. -/
theorem succProbability_listDecodeFailureGame_le_quarter (precision : ℕ → ℕ)
    (B : ∀ n, BitString n → Bool) (n : ℕ) (hprec : 0 < precision n) :
    Game.succProbability (listDecodeFailureGame precision B n) ≤ 1 / 4 := by
  classical
  have hq := oracleListDecode_bitStringOracle_failure_le_quarter ⟨n, precision n⟩ hprec (B n)
  rw [PMF.toOuterMeasure_map_apply] at hq
  simp only [Set.preimage_ofPred_eq] at hq
  refine (succProbability_map_decide_not_le _ _ _ (by norm_num) hq).trans_eq ?_
  rw [one_div, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, ← one_div]

/-- Pointwise `1 / 2` failure bound for `listDecodePrunedFailureGame` against any Boolean oracle
`B`. -/
theorem succProbability_listDecodePrunedFailureGame_le_half (precision : ℕ → ℕ)
    (B : ∀ n, BitString n → Bool) (n : ℕ) (hprec : 0 < precision n) :
    Game.succProbability (listDecodePrunedFailureGame precision B n) ≤ 1 / 2 := by
  classical
  let p := (ProbOracleComp.runWith (bitStringOracle (B n))
    (oracleListDecodePruned ⟨n, precision n⟩) ()).map Prod.fst
  let Good : Set (List (List Bool)) := {L : List (List Bool) |
    (∀ x : BitString n, 1 / 2 + 1 / (precision n : ℝ) ≤ agreement (B n) x → List.ofFn x ∈ L) ∧
    (∀ x : BitString n, List.ofFn x ∈ L →
      1 / 2 + 1 / (2 * (precision n : ℝ)) ≤ agreement (B n) x) ∧
    (∀ w ∈ L, w.length = n) ∧
    L.Nodup ∧ L.length ≤ (precision n) ^ 2}
  have hgood := oracleListDecodePruned_bitStringOracle_simultaneous_success_ge_half
    ⟨n, precision n⟩ hprec (B n)
  have hcompl : p.toOuterMeasure Goodᶜ ≤ (1 / 2 : ℝ≥0∞) := by
    simpa only [one_div, ENNReal.one_sub_inv_two] using
      Probability.PMF.toOuterMeasure_compl_le_one_sub p Good hgood
  rw [PMF.toOuterMeasure_map_apply] at hcompl
  simp only [Good, Set.compl_ofPred, Set.preimage_ofPred_eq] at hcompl
  refine (succProbability_map_decide_not_le _ _ _ (by norm_num) hcompl).trans_eq ?_
  rw [one_div, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, ← one_div]

end Cslib.Crypto.GoldreichLevin
