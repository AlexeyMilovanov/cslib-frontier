/-
Copyright (c) 2026 Samuel Schlesinger, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.PianoFailure
public import Mathlib.Data.Fintype.Perm
import CslibFrontier.Foundations.Combinatorics.Hypergeometric.Chernoff
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.EmbeddingPerm
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Adaptive miss probability and without-replacement failure bounds for Piano PIR

This module completes the ideal-random-set availability analysis of
[Zhou, Park, Zheng and Shi][ZhouParkZhengShi2024] (ePrint 2023/452, 12 November 2023 revision) for
`pianoIdealScheme`, building on the adaptive joint primary-table uniformity proved in `Piano.lean`
(`eval_realAdaptiveWithPrimarySets_pianoIdealScheme`, Lemma C.2, pp. 24–26) and the shared
union-bound machinery in `PianoFailure.lean` (#6041):

1. **Exact adaptive single-step primary-hint miss probability (Lemma C.2 corollary):** when an
   adaptive malicious `AdaptiveServer` `adv` runs `k` adaptive steps and picks the next query `x`
   adaptively from its final state `st`, no primary hint contains `x` with exact probability
   `((|Offset| - 1) / |Offset|) ^ M₁` (`toOuterMeasure_adaptive_noHint_pianoIdealScheme_eq`).
2. **Without-replacement distinct-index failure bound (Theorem C.3, pp. 26–27, ideal-random-set
   random-permutation hybrid):** for `Q ≤ |Chunk × Offset|` distinct queries drawn from a uniform
   injection `e ← ProbComp.uniform (Fin Q ↪ Chunk × Offset)` — or equivalently any fixed `Q`
   distinct indices `e₀ : Fin Q ↪ Chunk × Offset` permuted by a uniform random permutation
   `π ← ProbComp.uniform (Equiv.Perm (Chunk × Offset))` — combining
   `Cslib.Hypergeometric.without_replacement_chernoff` with
   `toOuterMeasure_runQueries_dist_pianoIdealScheme_ne_le` gives the joint `(M₁, M₂)` failure bound
   (`toOuterMeasure_runQueries_embedding_pianoIdealScheme_ne_le`,
   `toOuterMeasure_runQueries_perm_pianoIdealScheme_ne_le`) and its `≤ Real.exp (-κ)` threshold
   instantiation (`toOuterMeasure_runQueries_perm_pianoIdealScheme_ne_le_exp`).

## Main results

In namespace `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano`:

* `toOuterMeasure_adaptive_noHint_pianoIdealScheme_eq`: exact single-step adaptive primary-hint
  miss probability `((|Offset| - 1) / |Offset|) ^ M₁` (ideal-random-set step after Lemma C.2;
  PRF-generated tables remain open, #6041).
* `toOuterMeasure_runQueries_embedding_pianoIdealScheme_ne_le`,
  `toOuterMeasure_runQueries_perm_pianoIdealScheme_ne_le`, and
  `toOuterMeasure_runQueries_perm_pianoIdealScheme_ne_le_exp`: without-replacement distinct-index
  joint `(M₁, M₂)` failure bounds for `pianoIdealScheme` (ideal-random-set random-permutation
  steps after Theorem C.3; PRF/PRP instantiation remains open, #6041).

## Scope

* All bounds here hold in the ideal-random-set model (`pianoIdealScheme`, truly uniform hint
  tables). PRF-instantiated computational privacy (Theorems 3.2 and C.1; an honest-answer
  word-channel step is proved in `CslibFrontier.Crypto.Protocols.PIR.Preprocessing.PianoPRF`),
  PRF-instantiated Theorem 3.3, the Appendix A server algorithm, and Theorem 3.4 client storage /
  runtime bounds remain tracked under #6041.

## References

* [M. Zhou, A. Park, W. Zheng, E. Shi, *Piano: Extremely Simple, Single-Server PIR with Sublinear
  Server Computation*][ZhouParkZhengShi2024], ePrint 2023/452 (12 November 2023 revision),
  Section 3.2 (Theorem 3.3, pp. 8–9) and Appendix C (Lemma C.2, pp. 24–26; Theorem C.3, pp. 26–27).
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Preprocessing.Piano

open Finset Probability
open scoped BigOperators ENNReal NNReal

section AdaptivePrimaryMiss

variable {M₁ M₂ : ℕ} {Chunk Offset : Type}
  [Fintype Chunk] [DecidableEq Chunk] [Fintype Offset] [DecidableEq Offset] [Nonempty Offset]

/-- Exact ideal-random-set adaptive single-step primary-hint miss probability (corollary of
[Zhou, Park, Zheng and Shi, Lemma C.2][ZhouParkZhengShi2024], pp. 24–26; PRF-generated tables
remain open under #6041): after `k` adaptive steps against any malicious server `adv` on any
database `db`, when `adv.chooseQuery` selects the `(k + 1)`-th query `x` adaptively from its view
`st`, no primary hint contains `x` with exact probability `((|Offset| - 1) / |Offset|) ^ M₁`. -/
theorem toOuterMeasure_adaptive_noHint_pianoIdealScheme_eq {St : Type}
    (adv : AdaptiveServer (Chunk × Offset) (Chunk → Offset) Bool St)
    (db : Chunk × Offset → Bool) (k : ℕ) (st₀ : St) :
    ((ProbComp.eval (do
      let (T, st) ← realAdaptiveWithPrimarySets (M₁ := M₁) (M₂ := M₂) adv db k st₀
      let (_, x) ← adv.chooseQuery st
      pure (T, x))).toOuterMeasure {p | let (T, x) := p; ¬ ∃ i : Fin M₁, T i x.1 = x.2}).toReal =
      (((Fintype.card Offset : ℝ) - 1) / Fintype.card Offset) ^ M₁ := by
  classical
  let μ_x : PMF (Chunk × Offset) :=
    (ProbComp.eval (idealAdaptiveView (ProbComp.uniform (Chunk → Offset)) adv k st₀)).bind fun st =>
      (ProbComp.eval (adv.chooseQuery st)).map Prod.snd
  have heval :
      ProbComp.eval (do
        let (T, st) ← realAdaptiveWithPrimarySets (M₁ := M₁) (M₂ := M₂) adv db k st₀
        let (_, x) ← adv.chooseQuery st
        pure (T, x)) =
        μ_x.bind fun x =>
          (PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).map (·, x) := by
    simp only [ProbComp.eval_bind, eval_realAdaptiveWithPrimarySets_pianoIdealScheme,
      ProbComp.eval_pure, μ_x, PMF.bind_bind, PMF.map, Function.comp_def, PMF.pure_bind]
    pmf_swap
  rw [heval]
  have hpoint (x : Chunk × Offset) :
      ((PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).map (·, x)).toOuterMeasure
          {p | let (T, q) := p; ¬ ∃ i : Fin M₁, T i q.1 = q.2} =
        ENNReal.ofReal ((((Fintype.card Offset : ℝ) - 1) / Fintype.card Offset) ^ M₁) := by
    rw [PMF.toOuterMeasure_map_apply, ← toOuterMeasure_noHint_uniform_toReal (Chunk := Chunk) M₁ x,
      ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top _ _)]
    rfl
  rw [PMF.toOuterMeasure_bind_apply]
  simp_rw [hpoint, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  exact ENNReal.toReal_ofReal (pow_nonneg
    (div_nonneg (sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos (α := Offset)))
      (Nat.cast_nonneg _)) M₁)

end AdaptivePrimaryMiss

section WithoutReplacementFailure

variable {Chunk Offset : Type} [Fintype Chunk] [DecidableEq Chunk] [Nonempty Chunk]
  [Fintype Offset] [DecidableEq Offset] [Nonempty Offset]

omit [Nonempty Chunk] [DecidableEq Offset] [Nonempty Offset] in
private lemma card_filter_fst_eq (j : Chunk) :
    #(Finset.univ.filter fun x : Chunk × Offset => x.1 = j) = Fintype.card Offset :=
  Finset.card_bij (fun x _ => x.2) (fun _ _ => Finset.mem_univ _)
    (fun _ ha _ hb hab => Prod.ext
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hab)
    (fun δ _ => ⟨(j, δ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)

omit [Nonempty Chunk] [Nonempty Offset] in
private lemma countP_ofFn_eq_card_inter_map {Q : ℕ} (j : Chunk) (e : Fin Q ↪ Chunk × Offset) :
    (List.ofFn e).countP (fun x => decide (x.1 = j)) =
      ((Finset.univ.filter fun x : Chunk × Offset => x.1 = j) ∩ Finset.univ.map e).card := by
  classical
  rw [List.countP_ofFn]
  refine Finset.card_bij (fun i _ => e i)
    (fun i hi => Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      of_decide_eq_true (Finset.mem_filter.mp hi).2⟩,
      Finset.mem_map_of_mem e (Finset.mem_univ i)⟩)
    (fun _ _ _ _ h => e.injective h)
    (fun x hx => by
      obtain ⟨hxS, hxm⟩ := Finset.mem_inter.mp hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hxm
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        decide_eq_true (Finset.mem_filter.mp hxS).2⟩, rfl⟩)

omit [DecidableEq Offset] in
/-- Per-chunk overflow probability under `Q` distinct queries sampled uniformly without replacement
(`e ← PMF.uniformOfFintype (Fin Q ↪ Chunk × Offset)`), proved via
`Cslib.Hypergeometric.without_replacement_chernoff`. -/
private theorem toOuterMeasure_embedding_countP_gt_le (Q M₂ : ℕ)
    (hQ : Q ≤ Fintype.card (Chunk × Offset)) (j : Chunk)
    (hM₂ : (Q : ℝ) / Fintype.card Chunk ≤ (M₂ : ℝ) + 1) :
    haveI : Nonempty (Fin Q ↪ Chunk × Offset) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hQ)
    ((ProbComp.eval ((fun e : Fin Q ↪ Chunk × Offset => List.ofFn e) <$>
        ProbComp.uniform (Fin Q ↪ Chunk × Offset))).toOuterMeasure
      {xs | M₂ < xs.countP (fun x => decide (x.1 = j))}).toReal ≤
      Real.exp (-(((M₂ : ℝ) + 1 - Q / Fintype.card Chunk) ^ 2 /
        ((M₂ : ℝ) + 1 + Q / Fintype.card Chunk))) := by
  classical
  have : Nonempty (Fin Q ↪ Chunk × Offset) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hQ)
  rcases Nat.eq_zero_or_pos Q with rfl | hQpos
  · simp only [ProbComp.eval_map, ProbComp.eval_uniform, PMF.toOuterMeasure_map_apply]
    have hempty :
        (fun e : Fin 0 ↪ Chunk × Offset => List.ofFn e) ⁻¹'
            {xs : List (Chunk × Offset) | M₂ < xs.countP (fun x => decide (x.1 = j))} = ∅ := by
      ext e
      simp [List.ofFn_zero]
    rw [hempty]
    simpa using (Real.exp_pos _).le
  let S : Finset (Chunk × Offset) := Finset.univ.filter fun x => x.1 = j
  have hmean :
      ((Q : ℝ) / Fintype.card (Chunk × Offset)) * (#S : ℝ) = (Q : ℝ) / Fintype.card Chunk := by
    rw [card_filter_fst_eq (Offset := Offset) j, Fintype.card_prod, Nat.cast_mul]
    have hc : (Fintype.card Chunk : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have ho : (Fintype.card Offset : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp
  let μ : ℝ := (Q : ℝ) / Fintype.card Chunk
  let δ : ℝ := ((M₂ : ℝ) + 1 - μ) / μ
  have hμ_pos : 0 < μ :=
    div_pos (by exact_mod_cast hQpos) (by exact_mod_cast Fintype.card_pos (α := Chunk))
  have hδ_nn : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hM₂) hμ_pos.le
  have hmul : (1 + δ) * ((Q : ℝ) / Fintype.card Chunk) = (M₂ : ℝ) + 1 := by
    simp [δ, μ, add_mul, div_mul_cancel₀ _ hμ_pos.ne']
  rw [ProbComp.eval_map, ProbComp.eval_uniform, PMF.toOuterMeasure_map_apply]
  let P : Finset (Chunk × Offset) → Prop :=
    fun U => (1 + δ) * (((Q : ℝ) / Fintype.card (Chunk × Offset)) * (#S : ℝ)) ≤ ((S ∩ U).card : ℝ)
  have hev :
      (fun e : Fin Q ↪ Chunk × Offset => List.ofFn e) ⁻¹'
          {xs : List (Chunk × Offset) | M₂ < xs.countP (fun x => decide (x.1 = j))} =
        {e : Fin Q ↪ Chunk × Offset | P (Finset.univ.map e)} := by
    ext e
    have hcnt : (List.ofFn e).countP (fun x => decide (x.1 = j)) = (S ∩ Finset.univ.map e).card :=
      countP_ofFn_eq_card_inter_map (Offset := Offset) j e
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, P, hmean, hmul, ← hcnt]
    exact ⟨fun h => by exact_mod_cast (Nat.succ_le_of_lt h), fun h => by
      have h' : M₂ + 1 ≤ (List.ofFn e).countP (fun x => decide (x.1 = j)) := by exact_mod_cast h
      omega⟩
  rw [hev, PMF.toOuterMeasure_uniformOfFintype_embedding_map_image hQ P]
  have hch := Cslib.Hypergeometric.without_replacement_chernoff S Fintype.card_pos hQ hδ_nn
  have hprob :
      ((((Finset.univ : Finset (Chunk × Offset)).powersetCard Q).filter P).card : ℝ) /
          ((Fintype.card (Chunk × Offset)).choose Q : ℝ) ≤
        Real.exp (-(δ ^ 2 * μ / (2 + δ))) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hQ))]
    calc ((((Finset.univ : Finset (Chunk × Offset)).powersetCard Q).filter P).card : ℝ)
        ≤ ((Fintype.card (Chunk × Offset)).choose Q : ℝ) *
            Real.exp (-(δ ^ 2 * (((Q : ℝ) / Fintype.card (Chunk × Offset)) * (#S : ℝ)) /
              (2 + δ))) := by
          convert hch using 2
      _ = Real.exp (-(δ ^ 2 * μ / (2 + δ))) * ((Fintype.card (Chunk × Offset)).choose Q : ℝ) := by
          rw [hmean, mul_comm]
  exact hprob.trans_eq (congrArg (fun x => Real.exp (-x))
    (Probability.PMF.chernoff_ratio_exponent_eq hμ_pos (hμ_pos.le.trans hM₂)))

/-- Without-replacement distinct-index failure bound for `pianoIdealScheme` (ideal-random-set
step for [Zhou, Park, Zheng and Shi, Theorem 3.3 & Theorem C.3][ZhouParkZhengShi2024], pp. 26–27;
PRF/PRP instantiation remains open under #6041): for `Q ≤ |Chunk × Offset|` distinct queries
sampled uniformly without replacement (`e ← ProbComp.uniform (Fin Q ↪ Chunk × Offset)`) with
`Q / |Chunk| ≤ M₂ + 1`, `pianoIdealScheme` fails with probability at most
`Q * ((|Offset| - 1) / |Offset|) ^ M₁ +`
`|Chunk| * exp (-((M₂ + 1 - Q / |Chunk|) ^ 2 / (M₂ + 1 + Q / |Chunk|)))`. -/
theorem toOuterMeasure_runQueries_embedding_pianoIdealScheme_ne_le
    (db : Chunk × Offset → Bool) (Q M₁ M₂ : ℕ)
    (hQ : Q ≤ Fintype.card (Chunk × Offset))
    (hM₂ : (Q : ℝ) / Fintype.card Chunk ≤ (M₂ : ℝ) + 1) :
    haveI : Nonempty (Fin Q ↪ Chunk × Offset) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hQ)
    ((ProbComp.eval (do
      let e ← ProbComp.uniform (Fin Q ↪ Chunk × Offset)
      let xs := List.ofFn e
      let βs ← (pianoIdealScheme M₁ M₂ Chunk Offset).runQueries db xs
      pure (xs, βs))).toOuterMeasure {p | p.2 ≠ p.1.map db}).toReal ≤
      Q * (((Fintype.card Offset : ℝ) - 1) / Fintype.card Offset) ^ M₁ +
        Fintype.card Chunk *
          Real.exp (-(((M₂ : ℝ) + 1 - Q / Fintype.card Chunk) ^ 2 /
            ((M₂ : ℝ) + 1 + Q / Fintype.card Chunk))) := by
  have : Nonempty (Fin Q ↪ Chunk × Offset) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hQ)
  have hbind :
      (do
        let e ← ProbComp.uniform (Fin Q ↪ Chunk × Offset)
        let xs := List.ofFn e
        let βs ← (pianoIdealScheme M₁ M₂ Chunk Offset).runQueries db xs
        pure (xs, βs)) =
      (do
        let xs ← (fun e : Fin Q ↪ Chunk × Offset => List.ofFn e) <$>
          ProbComp.uniform (Fin Q ↪ Chunk × Offset)
        let βs ← (pianoIdealScheme M₁ M₂ Chunk Offset).runQueries db xs
        pure (xs, βs)) := by
    simp [bind_map_left]
  rw [hbind]
  refine toOuterMeasure_runQueries_dist_pianoIdealScheme_ne_le db Q M₁ M₂ _ (fun xs hsupp => ?_)
    (fun j => toOuterMeasure_embedding_countP_gt_le Q M₂ hQ j hM₂)
  rw [ProbComp.eval_map, PMF.support_map] at hsupp
  rcases hsupp with ⟨e, -, rfl⟩
  exact List.length_ofFn

/-- Random-permutation distinct-index failure bound for `pianoIdealScheme` (ideal-random-set
random-permutation hybrid of [Zhou, Park, Zheng and Shi, Theorem C.3][ZhouParkZhengShi2024],
pp. 26–27; PRF/PRP instantiation remains open under #6041): for any database `db` and any fixed `Q`
distinct logical queries `e₀ : Fin Q ↪ Chunk × Offset`, under a uniformly random database-index
permutation `π ← ProbComp.uniform (Equiv.Perm (Chunk × Offset))` running `pianoIdealScheme` on the
permuted database `db ∘ π.symm` at physical indices `π (e₀ i)`, when `Q / |Chunk| ≤ M₂ + 1` the
reconstructed answers disagree with `(List.ofFn e₀).map db` with probability at most
`Q * ((|Offset| - 1) / |Offset|) ^ M₁ +`
`|Chunk| * exp (-((M₂ + 1 - Q / |Chunk|) ^ 2 / (M₂ + 1 + Q / |Chunk|)))`. -/
theorem toOuterMeasure_runQueries_perm_pianoIdealScheme_ne_le
    (db : Chunk × Offset → Bool) {Q : ℕ} (e₀ : Fin Q ↪ Chunk × Offset) (M₁ M₂ : ℕ)
    (hM₂ : (Q : ℝ) / Fintype.card Chunk ≤ (M₂ : ℝ) + 1) :
    ((ProbComp.eval (do
      let π ← ProbComp.uniform (Equiv.Perm (Chunk × Offset))
      let xs := List.ofFn (e₀.trans π.toEmbedding)
      (pianoIdealScheme M₁ M₂ Chunk Offset).runQueries (db ∘ π.symm) xs)).toOuterMeasure
        {βs | βs ≠ (List.ofFn e₀).map db}).toReal ≤
      Q * (((Fintype.card Offset : ℝ) - 1) / Fintype.card Offset) ^ M₁ +
        Fintype.card Chunk *
          Real.exp (-(((M₂ : ℝ) + 1 - Q / Fintype.card Chunk) ^ 2 /
            ((M₂ : ℝ) + 1 + Q / Fintype.card Chunk))) := by
  classical
  have hQ : Q ≤ Fintype.card (Chunk × Offset) := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e₀ e₀.injective
  have : Nonempty (Fin Q ↪ Chunk × Offset) := ⟨e₀⟩
  let μ := PMF.uniformOfFintype (Equiv.Perm (Chunk × Offset))
  let pre : Set (Equiv.Perm (Chunk × Offset)) :=
    {π | ∀ j : Chunk, (List.ofFn (e₀.trans π.toEmbedding)).countP (fun x => decide (x.1 = j)) ≤ M₂}
  have hstep : ∀ π ∈ μ.support, π ∈ pre →
      ((ProbComp.eval ((pianoIdealScheme M₁ M₂ Chunk Offset).runQueries (db ∘ π.symm)
        (List.ofFn (e₀.trans π.toEmbedding)))).toOuterMeasure
          {βs | βs ≠ (List.ofFn e₀).map db}).toReal ≤
        Q * (((Fintype.card Offset : ℝ) - 1) / Fintype.card Offset) ^ M₁ := by
    intro π _ hpre
    have hne := toOuterMeasure_runQueries_pianoIdealScheme_ne_le (M₁ := M₁) (M₂ := M₂)
      (db ∘ π.symm) (List.ofFn (e₀.trans π.toEmbedding)) hpre
    simpa [List.map_ofFn, Function.comp_def, List.length_ofFn] using hne
  have hbound := Probability.PMF.toOuterMeasure_bind_failure_toReal_le μ
    (fun π => ProbComp.eval ((pianoIdealScheme M₁ M₂ Chunk Offset).runQueries (db ∘ π.symm)
      (List.ofFn (e₀.trans π.toEmbedding))))
    pre {βs | βs ≠ (List.ofFn e₀).map db}
    (mul_nonneg (Nat.cast_nonneg Q)
      (pow_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos (α := Offset)))
        (Nat.cast_nonneg _)) M₁))
    hstep
  have hcompl : (μ.toOuterMeasure preᶜ).toReal ≤ Fintype.card Chunk *
      Real.exp (-(((M₂ : ℝ) + 1 - Q / Fintype.card Chunk) ^ 2 /
        ((M₂ : ℝ) + 1 + Q / Fintype.card Chunk))) := by
    refine (Probability.PMF.toOuterMeasure_toReal_le_card_mul μ (Finset.univ : Finset Chunk)
      (fun j => {π | M₂ < (List.ofFn (e₀.trans π.toEmbedding)).countP (fun x => decide (x.1 = j))})
      (fun π hπ => by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, pre] at hπ
        obtain ⟨j, hj⟩ := hπ
        exact ⟨j, Finset.mem_univ j, hj⟩)
      (fun j _ => by
        have heq : μ.toOuterMeasure
            {π | M₂ < (List.ofFn (e₀.trans π.toEmbedding)).countP (fun x => decide (x.1 = j))} =
            (ProbComp.eval ((fun e : Fin Q ↪ Chunk × Offset => List.ofFn e) <$>
              ProbComp.uniform (Fin Q ↪ Chunk × Offset))).toOuterMeasure
                {xs | M₂ < xs.countP (fun x => decide (x.1 = j))} := by
          rw [ProbComp.eval_map, ProbComp.eval_uniform, ← PMF.uniformOfFintype_perm_map_trans e₀,
            PMF.map_comp, PMF.toOuterMeasure_map_apply]
          rfl
        exact heq ▸ toOuterMeasure_embedding_countP_gt_le Q M₂ hQ j hM₂)).trans_eq (by simp)
  rw [ProbComp.eval_bind, ProbComp.eval_uniform]
  linarith [hbound, hcompl]

/-- Explicit exponential threshold instantiation of
`toOuterMeasure_runQueries_perm_pianoIdealScheme_ne_le` (ideal-random-set random-permutation
hybrid of [Zhou, Park, Zheng and Shi, Theorem C.3][ZhouParkZhengShi2024], pp. 26–27; PRF/PRP
instantiation remains open under #6041): for any `κ ≥ 0` and any fixed `Q` distinct logical
queries `e₀ : Fin Q ↪ Chunk × Offset`, whenever `M₁ ≥ |Offset| * (κ + log (Q + |Chunk|))` and
`M₂ + 1 ≥ Q / |Chunk| + κ + log (Q + |Chunk|) + √(2 * (Q / |Chunk|) * (κ + log (Q + |Chunk|)))`,
the without-replacement failure probability under a uniform random permutation of `db` is at most
`Real.exp (-κ)`. -/
theorem toOuterMeasure_runQueries_perm_pianoIdealScheme_ne_le_exp
    (db : Chunk × Offset → Bool) {Q M₁ M₂ : ℕ} (e₀ : Fin Q ↪ Chunk × Offset) {κ : ℝ} (hκ : 0 ≤ κ)
    (hM₁ : Fintype.card Offset * (κ + Real.log (Q + Fintype.card Chunk)) ≤ M₁)
    (hM₂ : (Q : ℝ) / Fintype.card Chunk + (κ + Real.log (Q + Fintype.card Chunk)) +
      Real.sqrt (2 * ((Q : ℝ) / Fintype.card Chunk) *
        (κ + Real.log (Q + Fintype.card Chunk))) ≤ (M₂ : ℝ) + 1) :
    ((ProbComp.eval (do
      let π ← ProbComp.uniform (Equiv.Perm (Chunk × Offset))
      let xs := List.ofFn (e₀.trans π.toEmbedding)
      (pianoIdealScheme M₁ M₂ Chunk Offset).runQueries (db ∘ π.symm) xs)).toOuterMeasure
        {βs | βs ≠ (List.ofFn e₀).map db}).toReal ≤
      Real.exp (-κ) :=
  piano_joint_failure_le_exp_of_bound (Chunk := Chunk) (Offset := Offset) hκ hM₁ hM₂
    (toOuterMeasure_runQueries_perm_pianoIdealScheme_ne_le db e₀ M₁ M₂)

end WithoutReplacementFailure

end Cslib.Crypto.Protocols.PIR.Preprocessing.Piano
