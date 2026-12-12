/-
Copyright (c) 2026 Karn Seth, Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Logics.Propositional.DNF
public import CslibFrontier.Logics.Propositional.Resolution.ResK
public import CslibFrontier.Probability.PMF
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Logics.Propositional.Resolution.TotalSpace
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Segerlind–Buss–Impagliazzo covering-number switching lemma

This module formalizes the covering-number switching lemma for small random restrictions from
Segerlind, Buss, and Impagliazzo [SegerlindBussImpagliazzo2004], together with the generic
DNF normalization, greedy packing-vs-cover dichotomy, and shallow decision-tree vocabulary reused
by both the `w`-CNF lower bound (`ResKLowerBound`) and the `Res(k) ⊊ Res(k + 1)` hierarchy
(`ResKHierarchy`).

Over the finite product space `ω : V → Fin (2 * M)`, `decodeRestrict M ω` fixes each variable
independently to `true` or `false` with probability `1 / (2 * M)` each and leaves it free with
probability `1 - 1 / M`. Every `k`-DNF `F` simplifies under `decodeRestrict M ω` to a function
computed by a `DecisionTree` of depth at most `sbiHeight M k b` except on a fraction at most
`(1 / 2 : ℝ) ^ b` of outcomes (`sbiSwitching_prob_le`).

The primary text of [SegerlindBussImpagliazzo2004] was not directly consulted for theorem-level
locators; the statements below are presented as self-contained formalizations in this library's
exact models.

## Main definitions

* `Cslib.Logic.PL.SBI.decodeCoord`, `Cslib.Logic.PL.SBI.decodeRestrict`,
  `Cslib.Logic.PL.SBI.restrictProb`: finite probability space for independent `1 / M` random
  restrictions.
* `Cslib.Logic.PL.SBI.termSatisfiedBy`, `Cslib.Logic.PL.SBI.normalizeDNF`,
  `Cslib.Logic.PL.SBI.termKeys`: DNF normalization and literal-key extraction.
* `Cslib.Logic.PL.SBI.sbiCover`, `Cslib.Logic.PL.SBI.sbiHeight`,
  `Cslib.Logic.PL.SBI.HasShallowTree`: cover thresholds, decision-tree depth bounds, and shallow
  decision-tree existence after restriction.

## Main results

* `Cslib.Logic.PL.SBI.normalizeDNF_spec`: deduplicating literals and dropping contradictory terms
  preserves DNF semantics while enforcing variable-nodup terms.
* `Cslib.Logic.PL.SBI.exists_disjoint_or_cover_by`: greedy key-disjoint packing vs. small
  key-cover dichotomy for `k`-DNFs without the empty term.
* `Cslib.Logic.PL.SBI.sbiSwitching_prob_le`: Segerlind–Buss–Impagliazzo covering-number switching
  lemma for small restrictions.

## Implementation notes

* `restrictProb M P` is defined via `Probability.PMF.uniformOfFintype (V → Fin (2 * M))` (with
  `0` on the empty sample space `M = 0`), so coordinate-disjoint events factor via
  `Probability.PMF.toOuterMeasure_pi_inter_eq_mul`.
* The packing-vs-cover dichotomy is parameterized by an arbitrary key map `key : Literal W → U`
  (`exists_disjoint_or_cover_by`), letting `ResKLowerBound` specialize to single variables
  (`Prod.fst`) and `ResKHierarchy` specialize to XOR blocks (`Prod.fst ∘ Prod.fst`).

## References

* [N. Segerlind, S. Buss, R. Impagliazzo, *A switching lemma for small restrictions and lower
  bounds for k-DNF resolution*][SegerlindBussImpagliazzo2004]
-/

public section

namespace Cslib.Logic.PL

namespace SBI

open Cslib.BitString Finset
open CNF (clauseVars)

/-! ### Finite probability space and independence for small restrictions -/

/-- Decode a coordinate sample in `Fin (2 * M)` into a partial truth value: `0 ↦ some true`,
`1 ↦ some false`, and all remaining `2 * M - 2` values map to `none` (free). -/
@[expose] def decodeCoord (M : ℕ) (a : Fin (2 * M)) : Option Bool :=
  if a.val = 0 then some true
  else if a.val = 1 then some false
  else none

/-- Decode a sample `ω : V → Fin (2 * M)` into a partial assignment of `V`. -/
@[expose] def decodeRestrict {V : Type*} (M : ℕ) (ω : V → Fin (2 * M)) :
    PartialAssignment V :=
  fun v => decodeCoord M (ω v)

private lemma card_decodeCoord_eq_some {M : ℕ} (hM : 1 ≤ M) (b : Bool) :
    (Finset.univ.filter fun a : Fin (2 * M) => decodeCoord M a = some b).card = 1 := by
  let a₀ : Fin (2 * M) := ⟨if b then 0 else 1, by cases b <;> simp <;> omega⟩
  have hset : (Finset.univ.filter fun a : Fin (2 * M) => decodeCoord M a = some b) = {a₀} := by
    ext a
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, decodeCoord, a₀, Fin.ext_iff]
    cases b <;> split_ifs <;> simp_all
  rw [hset, card_singleton]

private lemma card_decodeCoord_ne_none {M : ℕ} (hM : 1 ≤ M) :
    (Finset.univ.filter fun a : Fin (2 * M) => decodeCoord M a ≠ none).card = 2 := by
  have h0 : 0 < 2 * M := by omega
  have h1 : 1 < 2 * M := by omega
  have hset : (Finset.univ.filter fun a : Fin (2 * M) => decodeCoord M a ≠ none) =
      {⟨0, h0⟩, ⟨1, h1⟩} := by
    ext a
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, decodeCoord, Fin.ext_iff]
    split_ifs <;> simp_all
  rw [hset, card_pair]
  simp [Fin.ext_iff]

section RestrictProb

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Uniform probability over the finite space `V → Fin (2 * M)` (zero when the space is empty). -/
@[expose] noncomputable def restrictProb (M : ℕ) (P : (V → Fin (2 * M)) → Prop) : ℝ :=
  open Classical in
  if _ : Nonempty (V → Fin (2 * M)) then
    ((Probability.PMF.uniformOfFintype (V → Fin (2 * M))).toOuterMeasure {ω | P ω}).toReal
  else 0

variable {M : ℕ}

private lemma restrictProb_eq_uniform [Nonempty (Fin (2 * M))]
    (P : (V → Fin (2 * M)) → Prop) :
    restrictProb M P =
      ((Probability.PMF.uniformOfFintype (V → Fin (2 * M))).toOuterMeasure {ω | P ω}).toReal := by
  have h : Nonempty (V → Fin (2 * M)) := inferInstance
  simp [restrictProb, h]

private lemma restrictProb_nonneg (P : (V → Fin (2 * M)) → Prop) : 0 ≤ restrictProb M P := by
  classical
  unfold restrictProb
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

private lemma restrictProb_eq_one_of_forall (hM : 1 ≤ M)
    {P : (V → Fin (2 * M)) → Prop} (h : ∀ ω, P ω) : restrictProb M P = 1 := by
  have : Nonempty (Fin (2 * M)) := ⟨⟨0, by omega⟩⟩
  rw [restrictProb_eq_uniform, Set.eq_univ_iff_forall.mpr h, PMF.toOuterMeasure_apply,
    Set.indicator_univ, PMF.tsum_coe, ENNReal.toReal_one]

private lemma restrictProb_eq_zero_of_not {P : (V → Fin (2 * M)) → Prop} (h : ∀ ω, ¬ P ω) :
    restrictProb M P = 0 := by
  classical
  unfold restrictProb
  split_ifs
  · rw [Set.eq_empty_iff_forall_notMem.mpr h]
    simp
  · rfl

private lemma restrictProb_and_of_disjoint (hM : 1 ≤ M) {S T : Finset V} (hST : Disjoint S T)
    {P Q : (V → Fin (2 * M)) → Prop}
    (hP : ∀ ω₁ ω₂, (∀ v ∈ S, ω₁ v = ω₂ v) → (P ω₁ ↔ P ω₂))
    (hQ : ∀ ω₁ ω₂, (∀ v ∈ T, ω₁ v = ω₂ v) → (Q ω₁ ↔ Q ω₂)) :
    restrictProb M (fun ω => P ω ∧ Q ω) = restrictProb M P * restrictProb M Q := by
  have : Nonempty (Fin (2 * M)) := ⟨⟨0, by omega⟩⟩
  simp only [restrictProb_eq_uniform, ← Probability.PMF.pi_uniformOfFintype]
  rw [Set.ofPred_and,
    Probability.PMF.toOuterMeasure_pi_inter_eq_mul _ (Finset.disjoint_coe.mpr hST)
      (fun _ _ h => propext (hP _ _ h)) (fun _ _ h => propext (hQ _ _ h)),
    ENNReal.toReal_mul]

/-- `restrictProb` is monotone with respect to pointwise implication of events. -/
theorem restrictProb_mono {P Q : (V → Fin (2 * M)) → Prop} (hPQ : ∀ ω, P ω → Q ω) :
    restrictProb M P ≤ restrictProb M Q := by
  classical
  unfold restrictProb
  split_ifs
  · exact ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono fun ω hω => hPQ ω hω)
  · exact le_rfl

private lemma restrictProb_eq_of_iff {P Q : (V → Fin (2 * M)) → Prop} (hPQ : ∀ ω, P ω ↔ Q ω) :
    restrictProb M P = restrictProb M Q := by
  congr 1
  funext ω
  exact propext (hPQ ω)

private lemma restrictProb_single (hM : 1 ≤ M) (v : V) (P : Fin (2 * M) → Prop)
    [DecidablePred P] :
    restrictProb M (fun ω : V → Fin (2 * M) => P (ω v)) =
      ((Finset.univ.filter P).card : ℝ) / (2 * M : ℝ) := by
  have : Nonempty (Fin (2 * M)) := ⟨⟨0, by omega⟩⟩
  rw [restrictProb_eq_uniform, ← Set.preimage_ofPred_eq, ← PMF.toOuterMeasure_map_apply,
    Probability.PMF.uniformOfFintype_pi_map_eval,
    Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  simp [Fintype.card_fin]

/-- Finite union bound for `restrictProb` over a `Fintype` index set. -/
theorem restrictProb_exists_le {α : Type*} [Fintype α] (P : α → (V → Fin (2 * M)) → Prop) :
    restrictProb M (fun ω => ∃ a, P a ω) ≤ ∑ a : α, restrictProb M (P a) := by
  classical
  unfold restrictProb
  split_ifs
  · rw [Set.ofPred_exists]
    simpa only [Finset.mem_univ, Set.iUnion_true] using
      Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le
        (Probability.PMF.uniformOfFintype _) Finset.univ fun a => {ω | P a ω}
  · simp

private lemma restrictProb_not (hM : 1 ≤ M) (P : (V → Fin (2 * M)) → Prop) :
    restrictProb M (fun ω => ¬ P ω) = 1 - restrictProb M P := by
  have : Nonempty (Fin (2 * M)) := ⟨⟨0, by omega⟩⟩
  rw [restrictProb_eq_uniform, restrictProb_eq_uniform]
  exact Probability.PMF.toOuterMeasure_toReal_compl
    (Probability.PMF.uniformOfFintype (V → Fin (2 * M))) {ω | P ω}

/-- Binary union bound for `restrictProb`. -/
theorem restrictProb_or_le (P Q : (V → Fin (2 * M)) → Prop) :
    restrictProb M (fun ω => P ω ∨ Q ω) ≤ restrictProb M P + restrictProb M Q := by
  classical
  unfold restrictProb
  split_ifs
  · exact Probability.PMF.toOuterMeasure_toReal_le_add _ fun _ h => h
  · simp

/-- Any event of probability strictly less than `1` fails on at least one sample `ω`. -/
theorem exists_not_of_restrictProb_lt_one (hM : 1 ≤ M)
    {P : (V → Fin (2 * M)) → Prop} (hlt : restrictProb M P < 1) :
    ∃ ω : V → Fin (2 * M), ¬ P ω := by
  by_contra hall
  push Not at hall
  linarith [restrictProb_eq_one_of_forall hM hall]

/-- Probability that every variable in a finite set `S` is fixed by `decodeRestrict M ω`. -/
theorem restrictProb_all_fixed (hM : 1 ≤ M) (S : Finset V) :
    restrictProb M (fun ω => ∀ v ∈ S, decodeCoord M (ω v) ≠ none) = (1 / (M : ℝ)) ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, pow_zero]
    exact restrictProb_eq_one_of_forall hM fun _ _ hv => absurd hv (Finset.notMem_empty _)
  | @insert v S hv ih =>
    have hdisj : Disjoint ({v} : Finset V) S := Finset.disjoint_singleton_left.mpr hv
    have hiff : ∀ ω : V → Fin (2 * M),
        (∀ u ∈ insert v S, decodeCoord M (ω u) ≠ none) ↔
          (decodeCoord M (ω v) ≠ none ∧ ∀ u ∈ S, decodeCoord M (ω u) ≠ none) :=
      fun _ => by simp
    rw [restrictProb_eq_of_iff hiff, restrictProb_and_of_disjoint hM hdisj
      (fun _ _ h => by rw [h v (mem_singleton_self v)])
      (fun _ _ h => forall₂_congr fun u hu => by rw [h u hu]),
      restrictProb_single hM v (fun a => decodeCoord M a ≠ none),
      card_decodeCoord_ne_none hM, Nat.cast_ofNat, ih, Finset.card_insert_of_notMem hv, pow_succ']
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    congr 1
    field_simp [hMpos.ne']

end RestrictProb

/-! ### Term satisfaction probabilities under small restrictions -/

/-- A partial assignment fixes every literal of a term `t` to `true`. -/
@[expose] def termSatisfiedBy {V : Type*} (ρ : PartialAssignment V) (t : Term V) : Prop :=
  ∀ l ∈ t, ρ l.1 = some l.2

private instance {V : Type*} (ρ : PartialAssignment V) (t : Term V) :
    Decidable (termSatisfiedBy ρ t) :=
  inferInstanceAs (Decidable (∀ l ∈ t, ρ l.1 = some l.2))

private lemma termSatisfiedBy_decodeRestrict_congr {V : Type*} [DecidableEq V] {M : ℕ}
    {t : Term V} {ω₁ ω₂ : V → Fin (2 * M)} (h : ∀ v ∈ clauseVars t, ω₁ v = ω₂ v) :
    termSatisfiedBy (decodeRestrict M ω₁) t ↔ termSatisfiedBy (decodeRestrict M ω₂) t := by
  simp only [termSatisfiedBy, decodeRestrict]
  exact forall₂_congr fun l hl => by rw [h l.1 (CNF.fst_mem_clauseVars hl)]

section TermProb

variable {V : Type*} [Fintype V] [DecidableEq V] {M : ℕ}

private lemma restrictProb_termSatisfiedBy (hM : 1 ≤ M) :
    ∀ (t : Term V), (t.map Prod.fst).Nodup →
      restrictProb M (fun ω => termSatisfiedBy (decodeRestrict M ω) t) =
        (1 / (2 * M : ℝ)) ^ t.length
  | [], _ => by
    rw [List.length_nil, pow_zero]
    exact restrictProb_eq_one_of_forall hM fun _ _ hl => absurd hl List.not_mem_nil
  | (v, b) :: rest, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hv, hnd_rest⟩ := hnd
    have hdisj : Disjoint ({v} : Finset V) (clauseVars rest) := by
      rw [Finset.disjoint_singleton_left, clauseVars, Finset.mem_image]
      rintro ⟨l, hl, rfl⟩
      exact hv (List.mem_map.mpr ⟨l, List.mem_toFinset.mp hl, rfl⟩)
    have hiff : ∀ ω : V → Fin (2 * M),
        termSatisfiedBy (decodeRestrict M ω) ((v, b) :: rest) ↔
          (decodeCoord M (ω v) = some b ∧ termSatisfiedBy (decodeRestrict M ω) rest) :=
      fun _ => by simp [termSatisfiedBy, decodeRestrict]
    rw [restrictProb_eq_of_iff hiff, restrictProb_and_of_disjoint hM hdisj
      (fun _ _ h => by rw [h v (mem_singleton_self v)])
      (fun _ _ h => termSatisfiedBy_decodeRestrict_congr h),
      restrictProb_single hM v (fun a => decodeCoord M a = some b),
      card_decodeCoord_eq_some hM b, Nat.cast_one,
      restrictProb_termSatisfiedBy hM rest hnd_rest, List.length_cons, pow_succ']

private lemma restrictProb_forall_not_termSatisfiedBy {k : ℕ} (hM : 1 ≤ M) :
    ∀ (ts : List (Term V)),
      (∀ t ∈ ts, (t.map Prod.fst).Nodup ∧ t.length ≤ k) →
      ts.Pairwise (fun t₁ t₂ => Disjoint (clauseVars t₁) (clauseVars t₂)) →
      restrictProb M (fun ω => ∀ t ∈ ts, ¬ termSatisfiedBy (decodeRestrict M ω) t) ≤
        (1 - (1 / (2 * M : ℝ)) ^ k) ^ ts.length
  | [], _, _ => by
    rw [List.length_nil, pow_zero]
    exact (restrictProb_eq_one_of_forall hM fun _ _ hl => absurd hl List.not_mem_nil).le
  | t :: rest, hts, hpw => by
    rw [List.pairwise_cons] at hpw
    obtain ⟨hdisj_t, hpw_rest⟩ := hpw
    have ht := hts t (List.mem_cons_self ..)
    have hrest := fun u hu => hts u (List.mem_cons_of_mem t hu)
    -- Split off the head term `t`, whose variables are disjoint from all remaining terms.
    let U : Finset V := (rest.flatMap (fun u => u.map Prod.fst)).toFinset
    have hdisj : Disjoint (clauseVars t) U := by
      rw [Finset.disjoint_left]
      intro v hv hvU
      simp only [U, List.mem_toFinset, List.mem_flatMap, List.mem_map] at hvU
      obtain ⟨u, hu, l, hl, rfl⟩ := hvU
      exact Finset.disjoint_left.mp (hdisj_t u hu) hv (CNF.fst_mem_clauseVars hl)
    have hiff : ∀ ω : V → Fin (2 * M),
        (∀ u ∈ t :: rest, ¬ termSatisfiedBy (decodeRestrict M ω) u) ↔
          (¬ termSatisfiedBy (decodeRestrict M ω) t ∧
            ∀ u ∈ rest, ¬ termSatisfiedBy (decodeRestrict M ω) u) :=
      fun _ => by simp
    rw [restrictProb_eq_of_iff hiff, restrictProb_and_of_disjoint hM hdisj
      (fun _ _ h => not_congr (termSatisfiedBy_decodeRestrict_congr h))
      (fun _ _ h => forall₂_congr fun u hu => not_congr <|
        termSatisfiedBy_decodeRestrict_congr fun v hv => by
          obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hv
          exact h l.1 (List.mem_toFinset.mpr
            (List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨l, List.mem_toFinset.mp hl, rfl⟩⟩))),
      restrictProb_not hM, restrictProb_termSatisfiedBy hM t ht.1, List.length_cons, pow_succ']
    -- Bound `1 - (1 / (2M))^|t|` above by `1 - (1 / (2M))^k` and multiply by the IH.
    have hq_le1 : 1 / (2 * M : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast (by omega : 1 ≤ 2 * M)
    have h1 : 1 - (1 / (2 * M : ℝ)) ^ t.length ≤ 1 - (1 / (2 * M : ℝ)) ^ k :=
      sub_le_sub_left (pow_le_pow_of_le_one (by positivity) hq_le1 ht.2) 1
    have hnn : 0 ≤ 1 - (1 / (2 * M : ℝ)) ^ k :=
      sub_nonneg.mpr (pow_le_one₀ (by positivity) hq_le1)
    exact mul_le_mul h1 (restrictProb_forall_not_termSatisfiedBy hM rest hrest hpw_rest)
      (restrictProb_nonneg _) hnn

end TermProb

/-! ### DNF normalization and greedy packing-vs-cover dichotomy -/

section Normalize

variable {V : Type*} [DecidableEq V]

/-- Normalize a DNF by deduplicating each term and dropping contradictory terms. -/
@[expose] def normalizeDNF (F : DNF V) : DNF V :=
  (F.map List.dedup).filter fun t => t.all fun l => decide ((l.1, !l.2) ∉ t)

/-- Normalized terms have distinct variables, bounded length, and identical evaluation to `F`. -/
theorem normalizeDNF_spec {k : ℕ} {F : DNF V} (hk : DNF.termWidth F ≤ k) :
    (∀ t ∈ normalizeDNF F, (t.map Prod.fst).Nodup ∧ t.length ≤ k) ∧
    (∀ σ, (normalizeDNF F).eval σ = F.eval σ) := by
  refine ⟨?_, ?_⟩
  · -- Deduplication plus consistency eliminates repeated variables and preserves width.
    intro t' ht'
    obtain ⟨hmem_map, hcons⟩ := List.mem_filter.1 ht'
    obtain ⟨t, htF, rfl⟩ := List.mem_map.1 hmem_map
    refine ⟨(List.nodup_dedup t).map_on fun x hx y hy heq => ?_, ?_⟩
    · by_cases hb : x.2 = y.2
      · exact Prod.ext heq hb
      · have hopp : (x.1, !x.2) ∉ t.dedup :=
          of_decide_eq_true (List.all_eq_true.1 hcons x hx)
        have hyeq : y = (x.1, !x.2) :=
          Prod.ext heq.symm (by cases h1 : x.2 <;> cases h2 : y.2 <;> simp_all)
        exact (hopp (hyeq ▸ hy)).elim
    · rw [← List.card_toFinset]
      exact (DNF.termWidth_le_iff.1 hk) t htF
  · -- Any satisfying assignment witnesses consistency of its satisfied deduplicated term.
    intro σ
    rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, DNF.eval_eq_true_iff]
    constructor
    · rintro ⟨t', ht', hev'⟩
      obtain ⟨hmem_map, -⟩ := List.mem_filter.1 ht'
      obtain ⟨t, htF, rfl⟩ := List.mem_map.1 hmem_map
      refine ⟨t, htF, (Term.eval_eq_true_iff σ t).2 fun l hl => ?_⟩
      exact (Term.eval_eq_true_iff σ t.dedup).1 hev' l (List.mem_dedup.2 hl)
    · rintro ⟨t, htF, hev⟩
      have hded : Term.eval σ t.dedup = true :=
        (Term.eval_eq_true_iff σ t.dedup).2 fun l hl =>
          (Term.eval_eq_true_iff σ t).1 hev l (List.mem_dedup.1 hl)
      have hcons : (t.dedup.all fun l => decide ((l.1, !l.2) ∉ t.dedup)) = true := by
        rw [List.all_eq_true]
        intro l hl
        rw [decide_eq_true_eq]
        intro hopp
        have h1 := (Term.eval_eq_true_iff σ t.dedup).1 hded l hl
        have h2 := (Term.eval_eq_true_iff σ t.dedup).1 hded (l.1, !l.2) hopp
        simp only at h2
        rw [h1] at h2
        cases l.2 <;> simp at h2
      exact ⟨t.dedup, List.mem_filter.2 ⟨List.mem_map.2 ⟨t, htF, rfl⟩, hcons⟩, hded⟩

end Normalize

section GreedyCover

variable {W U : Type*} [DecidableEq U]

/-- Finset of keys extracted from literals of a term `t` via `key : Literal W → U`. -/
@[expose] def termKeys (key : Literal W → U) (t : Term W) : Finset U :=
  (t.map key).toFinset

/-- Greedy maximal sublist of terms with pairwise disjoint `termKeys key`. -/
private def greedyDisjointBy (key : Literal W → U) : DNF W → List (Term W)
  | [] => []
  | t :: rest =>
    let ts := greedyDisjointBy key rest
    if ∀ u ∈ ts, Disjoint (termKeys key t) (termKeys key u) then t :: ts else ts

private lemma greedyDisjointBy_spec (key : Literal W → U) :
    ∀ F : DNF W,
      (∀ t ∈ greedyDisjointBy key F, t ∈ F) ∧
      (greedyDisjointBy key F).Pairwise
        (fun t₁ t₂ => Disjoint (termKeys key t₁) (termKeys key t₂)) ∧
      (∀ t ∈ F, t ≠ [] → ∃ u ∈ greedyDisjointBy key F,
        ¬ Disjoint (termKeys key t) (termKeys key u))
  | [] => by simp [greedyDisjointBy]
  | t :: rest => by
    obtain ⟨hsub, hpw, hmax⟩ := greedyDisjointBy_spec key rest
    simp only [greedyDisjointBy]
    split_ifs with h
    · refine ⟨?_, List.pairwise_cons.2 ⟨h, hpw⟩, ?_⟩
      · intro u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem t (hsub u hu)
      · intro w hw hne
        rcases List.mem_cons.1 hw with rfl | hw
        · refine ⟨w, List.mem_cons_self, ?_⟩
          rw [Finset.not_disjoint_iff]
          cases w with
          | nil => exact absurd rfl hne
          | cons l _ =>
            exact ⟨key l, List.mem_toFinset.2 (List.mem_map.2 ⟨l, List.mem_cons_self, rfl⟩),
              List.mem_toFinset.2 (List.mem_map.2 ⟨l, List.mem_cons_self, rfl⟩)⟩
        · obtain ⟨u, hu, hnd⟩ := hmax w hw hne
          exact ⟨u, List.mem_cons_of_mem t hu, hnd⟩
    · refine ⟨fun u hu => List.mem_cons_of_mem t (hsub u hu), hpw, ?_⟩
      intro w hw hne
      rcases List.mem_cons.1 hw with rfl | hw
      · push Not at h
        exact h
      · exact hmax w hw hne

private lemma card_biUnion_termKeys_le (key : Literal W → U) {k : ℕ} :
    ∀ (ts : List (Term W)), (∀ t ∈ ts, t.length ≤ k) →
      (ts.flatMap (fun t => t.map key)).toFinset.card ≤ k * ts.length
  | [], _ => by simp
  | t :: rest, hk => by
    have h1 : (termKeys key t).card ≤ k :=
      ((List.toFinset_card_le _).trans (List.length_map _).le).trans (hk t List.mem_cons_self)
    have h2 := card_biUnion_termKeys_le key rest fun u hu => hk u (List.mem_cons_of_mem t hu)
    have hsub : ((t :: rest).flatMap (fun u => u.map key)).toFinset ⊆
        termKeys key t ∪ (rest.flatMap (fun u => u.map key)).toFinset := by
      intro v hv
      simp only [List.flatMap_cons, List.mem_toFinset, List.mem_append, mem_union,
        termKeys] at hv ⊢
      exact hv
    calc ((t :: rest).flatMap (fun u => u.map key)).toFinset.card
        ≤ (termKeys key t ∪ (rest.flatMap (fun u => u.map key)).toFinset).card :=
          Finset.card_le_card hsub
      _ ≤ (termKeys key t).card + (rest.flatMap (fun u => u.map key)).toFinset.card :=
          Finset.card_union_le _ _
      _ ≤ k + k * rest.length := add_le_add h1 h2
      _ = k * (t :: rest).length := by
          simp only [List.length_cons]
          ring

/-- Greedy key-disjoint packing vs. small key-cover dichotomy for a `k`-DNF without `[]`. -/
theorem exists_disjoint_or_cover_by (key : Literal W → U)
    {k : ℕ} {F : DNF W} (hk : ∀ t ∈ F, t.length ≤ k) (hnil : [] ∉ F) (s : ℕ) :
    (∃ ts : List (Term W), (∀ t ∈ ts, t ∈ F) ∧
      ts.Pairwise (fun t₁ t₂ => Disjoint (termKeys key t₁) (termKeys key t₂)) ∧
      s ≤ k * ts.length) ∨
    (∃ S : Finset U, S.card ≤ s ∧ ∀ t ∈ F, ∃ l ∈ t, key l ∈ S) := by
  let ts := greedyDisjointBy key F
  obtain ⟨hsub, hpw, hmax⟩ := greedyDisjointBy_spec key F
  by_cases hs : s ≤ k * ts.length
  · exact Or.inl ⟨ts, hsub, hpw, hs⟩
  · right
    let S : Finset U := (ts.flatMap (fun t => t.map key)).toFinset
    refine ⟨S, (card_biUnion_termKeys_le key ts fun t ht => hk t (hsub t ht)).trans (by omega), ?_⟩
    intro t ht
    have hne : t ≠ [] := fun h => hnil (h ▸ ht)
    obtain ⟨u, hu, hnd⟩ := hmax t ht hne
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨v, hv1, hv2⟩ := hnd
    simp only [termKeys, List.mem_toFinset, List.mem_map] at hv1 hv2
    obtain ⟨l, hl, rfl⟩ := hv1
    obtain ⟨l', hl', heq⟩ := hv2
    refine ⟨l, hl, List.mem_toFinset.2 (List.mem_flatMap.2 ⟨u, hu, List.mem_map.2 ⟨l', hl', heq⟩⟩)⟩

end GreedyCover

/-! ### Variable-cover substitution and decision-tree query lifting -/

section CoverSubst

variable {V : Type*} [DecidableEq V]

private lemma termKeys_fst_eq_clauseVars (t : Term V) :
    termKeys Prod.fst t = clauseVars t := by
  ext v
  simp [termKeys, clauseVars]

/-- Greedy packing-vs-cover dichotomy for a `k`-DNF without the empty term. -/
private lemma exists_disjoint_or_cover {k : ℕ} {F : DNF V}
    (hk : ∀ t ∈ F, t.length ≤ k) (hnil : [] ∉ F) (s : ℕ) :
    (∃ ts : List (Term V), (∀ t ∈ ts, t ∈ F) ∧
      ts.Pairwise (fun t₁ t₂ => Disjoint (clauseVars t₁) (clauseVars t₂)) ∧
      s ≤ k * ts.length) ∨
    (∃ S : Finset V, S.card ≤ s ∧ ∀ t ∈ F, ∃ l ∈ t, l.1 ∈ S) := by
  simpa only [termKeys_fst_eq_clauseVars] using exists_disjoint_or_cover_by Prod.fst hk hnil s

/-- Restrict a DNF by an assignment `α : S → Bool` to a finset of variables `S`. -/
private def substFinset (F : DNF V) (S : Finset V) (α : S → Bool) : DNF V :=
  F.filterMap fun t =>
    if ∀ l ∈ t, ∀ h : l.1 ∈ S, α ⟨l.1, h⟩ = l.2 then
      some (t.filter fun l => decide (l.1 ∉ S))
    else
      none

private lemma substFinset_width_le {k : ℕ} {F : DNF V} {S : Finset V}
    (hk : ∀ t ∈ F, t.length ≤ k + 1) (hcov : ∀ t ∈ F, ∃ l ∈ t, l.1 ∈ S) (α : S → Bool) :
    DNF.termWidth (substFinset F S α) ≤ k := by
  rw [DNF.termWidth_le_iff]
  intro t' ht'
  rw [substFinset, List.mem_filterMap] at ht'
  obtain ⟨t, htF, hspec⟩ := ht'
  split_ifs at hspec with hok
  · cases hspec
    obtain ⟨l, hl, hlS⟩ := hcov t htF
    have hlt : (t.filter fun x => decide (x.1 ∉ S)).length < t.length := by
      have hle := List.length_filter_le (fun x : Literal V => decide (x.1 ∉ S)) t
      have hne : (t.filter fun x => decide (x.1 ∉ S)).length ≠ t.length := by
        intro heq
        have hall := List.filter_eq_self.mp (List.Sublist.eq_of_length List.filter_sublist heq)
        have hmem := hall l hl
        simp [hlS] at hmem
      omega
    have htk := hk t htF
    exact (List.toFinset_card_le _).trans (by omega)

private lemma eval_substFinset (F : DNF V) (S : Finset V) (α : S → Bool) {x : V → Bool}
    (hx : ∀ v (hv : v ∈ S), x v = α ⟨v, hv⟩) :
    (substFinset F S α).eval x = F.eval x := by
  rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, DNF.eval_eq_true_iff]
  constructor
  · rintro ⟨t', ht', hev'⟩
    rw [substFinset, List.mem_filterMap] at ht'
    obtain ⟨t, htF, hspec⟩ := ht'
    split_ifs at hspec with hok
    · cases hspec
      refine ⟨t, htF, (Term.eval_eq_true_iff x t).mpr fun l hl => ?_⟩
      by_cases hlS : l.1 ∈ S
      · rw [hx l.1 hlS, hok l hl hlS]
      · exact (Term.eval_eq_true_iff x _).mp hev' l (List.mem_filter.mpr ⟨hl, by simp [hlS]⟩)
  · rintro ⟨t, htF, hev⟩
    have hok : ∀ l ∈ t, ∀ h : l.1 ∈ S, α ⟨l.1, h⟩ = l.2 := fun l hl h => by
      rw [← hx l.1 h]
      exact (Term.eval_eq_true_iff x t).mp hev l hl
    refine ⟨t.filter fun l => decide (l.1 ∉ S), ?_, ?_⟩
    · rw [substFinset, List.mem_filterMap]
      exact ⟨t, htF, ite_eq_left_iff.mpr fun h => absurd hok h⟩
    · rw [Term.eval_eq_true_iff]
      intro l hl
      exact (Term.eval_eq_true_iff x t).mp hev l (List.mem_filter.mp hl).1

/-- Build a decision tree querying the free variables of `L` under `ρ`, then branching to the
corresponding leaf tree `leafTree α`. -/
private def queryList (ρ : PartialAssignment V) :
    List V → ((V → Bool) → DecisionTree V Bool) → (V → Bool) → DecisionTree V Bool
  | [], leafTree, acc => leafTree acc
  | v :: rest, leafTree, acc =>
    match ρ v with
    | some b => queryList ρ rest leafTree (Function.update acc v b)
    | none =>
      DecisionTree.node v
        (queryList ρ rest leafTree (Function.update acc v false))
        (queryList ρ rest leafTree (Function.update acc v true))

private lemma depth_queryList_le (ρ : PartialAssignment V) (h : ℕ) :
    ∀ (L : List V) (leafTree : (V → Bool) → DecisionTree V Bool) (acc : V → Bool),
      (∀ α, (leafTree α).depth ≤ h) →
      (queryList ρ L leafTree acc).depth ≤ L.length + h
  | [], leafTree, acc, hleaf => by
    simp only [queryList, List.length_nil, zero_add]
    exact hleaf acc
  | v :: rest, leafTree, acc, hleaf => by
    simp only [queryList, List.length_cons]
    cases hρ : ρ v with
    | some b =>
      exact (depth_queryList_le ρ h rest leafTree _ hleaf).trans (by omega)
    | none =>
      simp only [DecisionTree.depth]
      have h0 := depth_queryList_le ρ h rest leafTree (Function.update acc v false) hleaf
      have h1 := depth_queryList_le ρ h rest leafTree (Function.update acc v true) hleaf
      omega

private lemma eval_queryList (ρ : PartialAssignment V) :
    ∀ (L : List V) (leafTree : (V → Bool) → DecisionTree V Bool)
      (acc x : V → Bool),
      ∃ α : V → Bool,
        (∀ v ∈ L, α v = ρ.fill x v) ∧
        (∀ v ∉ L, α v = acc v) ∧
        (queryList ρ L leafTree acc).eval x = (leafTree α).eval x
  | [], leafTree, acc, x => ⟨acc, by simp, fun _ _ => rfl, rfl⟩
  | v :: rest, leafTree, acc, x => by
    have hstep : (queryList ρ (v :: rest) leafTree acc).eval x =
        (queryList ρ rest leafTree (Function.update acc v (ρ.fill x v))).eval x := by
      simp only [queryList]
      cases hρ : ρ v with
      | some b => simp [PartialAssignment.fill_of_eq_some hρ]
      | none =>
        simp only [DecisionTree.eval, PartialAssignment.fill_of_eq_none hρ]
        cases x v <;> rfl
    obtain ⟨α, hαL, hαout, hev⟩ :=
      eval_queryList ρ rest leafTree (Function.update acc v (ρ.fill x v)) x
    refine ⟨α, ?_, ?_, hstep.trans hev⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · by_cases hur : u ∈ rest
        · exact hαL u hur
        · rw [hαout u hur, Function.update_self]
      · exact hαL u hu
    · intro u hu
      have huv : u ≠ v := fun h => hu (h ▸ List.mem_cons_self ..)
      have hur : u ∉ rest := fun h => hu (List.mem_cons_of_mem v h)
      rw [hαout u hur, Function.update_of_ne huv]

end CoverSubst

/-! ### Cover thresholds, shallow decision trees, and the SBI switching lemma -/

/-- Cover threshold at level `k` for target failure exponent `b` and restriction parameter `M`. -/
@[expose] def sbiCover (M k b : ℕ) : ℕ :=
  k * b * (2 * M) ^ k

/-- Decision-tree depth bound in the SBI covering-number switching lemma. -/
@[expose] def sbiHeight (M : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, b => sbiCover M (k + 1) b + sbiHeight M k (b + sbiCover M (k + 1) b)

private lemma add_sbiHeight_le (M : ℕ) (hM : 1 ≤ M) :
    ∀ k b : ℕ, b + sbiHeight M k b ≤ b * (k + 1) ^ k * (2 * M) ^ (k * (k + 1) / 2)
  | 0, b => by simp [sbiHeight]
  | k + 1, b => by
    simp only [sbiHeight]
    rw [← add_assoc]
    have ih := add_sbiHeight_le M hM k (b + sbiCover M (k + 1) b)
    have hstep : b + sbiCover M (k + 1) b ≤ b * (k + 2) * (2 * M) ^ (k + 1) := by
      have hpow : 1 ≤ (2 * M) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      simp only [sbiCover]
      nlinarith
    have htri : k * (k + 1) / 2 + (k + 1) = (k + 1) * (k + 2) / 2 := by
      obtain ⟨q, hq⟩ := (Nat.even_mul_succ_self k).two_dvd
      have h2 : (k + 1) * (k + 2) = 2 * (q + (k + 1)) := by nlinarith
      rw [hq, h2, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
    calc (b + sbiCover M (k + 1) b) + sbiHeight M k (b + sbiCover M (k + 1) b)
        ≤ (b + sbiCover M (k + 1) b) * (k + 1) ^ k * (2 * M) ^ (k * (k + 1) / 2) := ih
      _ ≤ (b * (k + 2) * (2 * M) ^ (k + 1)) * (k + 2) ^ k * (2 * M) ^ (k * (k + 1) / 2) := by
          apply Nat.mul_le_mul_right
          exact Nat.mul_le_mul hstep (Nat.pow_le_pow_left (by omega) k)
      _ = b * (k + 2) ^ (k + 1) * (2 * M) ^ (k * (k + 1) / 2 + (k + 1)) := by
          rw [pow_succ', pow_add]
          ring
      _ = b * (k + 2) ^ (k + 1) * (2 * M) ^ ((k + 1) * (k + 2) / 2) := by rw [htri]

/-- Explicit upper bound on `sbiHeight M k b`. -/
theorem sbiHeight_le {M : ℕ} (hM : 1 ≤ M) (k b : ℕ) :
    sbiHeight M k b ≤ b * (k + 1) ^ k * (2 * M) ^ (k * (k + 1) / 2) :=
  (Nat.le_add_left _ _).trans (add_sbiHeight_le M hM k b)

/-- Predicate saying `F ↾ ρ` has a decision tree of depth at most `h`. -/
@[expose] def HasShallowTree {V : Type*} (F : DNF V) (ρ : PartialAssignment V) (h : ℕ) : Prop :=
  ∃ T : DecisionTree V Bool, T.depth ≤ h ∧ T.Computes (fun x => F.eval (ρ.fill x))

/-- Semantically equivalent DNFs have the same shallow decision-tree depth under any restriction. -/
theorem hasShallowTree_iff_of_eval_eq {V : Type*} {F₁ F₂ : DNF V}
    (heq : ∀ σ, F₁.eval σ = F₂.eval σ) (ρ : PartialAssignment V) (h : ℕ) :
    HasShallowTree F₁ ρ h ↔ HasShallowTree F₂ ρ h :=
  exists_congr fun _ => and_congr_right fun _ =>
    forall_congr' fun _ => by simp only [heq]

/-- A `0`-width DNF is constant under every restriction, so it has a depth-`0` decision tree. -/
theorem hasShallowTree_zero_of_termWidth_zero {V : Type*} [DecidableEq V] {F : DNF V}
    (hF : DNF.termWidth F ≤ 0) (ρ : PartialAssignment V) : HasShallowTree F ρ 0 := by
  by_cases hnil : [] ∈ F
  · refine ⟨DecisionTree.leaf true, le_rfl, fun x => ?_⟩
    symm
    exact (DNF.eval_eq_true_iff _ F).mpr ⟨[], hnil, rfl⟩
  · refine ⟨DecisionTree.leaf false, le_rfl, fun x => ?_⟩
    simp only [DecisionTree.eval_leaf]
    symm
    rw [Bool.eq_false_iff]
    intro htrue
    obtain ⟨t, htF, _⟩ := (DNF.eval_eq_true_iff _ F).mp htrue
    have hw0 : t.toFinset.card = 0 := Nat.le_zero.mp ((DNF.termWidth_le_iff.mp hF) t htF)
    have hte : t = [] := by
      cases t with
      | nil => rfl
      | cons l rest =>
        have hpos : 0 < (l :: rest).toFinset.card :=
          Finset.card_pos.mpr ⟨l, List.mem_toFinset.mpr List.mem_cons_self⟩
        omega
    exact hnil (hte ▸ htF)

/-- If a restriction satisfies some term of `F`, then `F ↾ ρ` evaluates to `true` and admits a
depth-`0` (hence depth-`≤ h`) decision tree. -/
theorem hasShallowTree_of_termSatisfiedBy {V : Type*} {F : DNF V} {ρ : PartialAssignment V}
    {h : ℕ} {t : Term V} (ht : t ∈ F) (hsat : termSatisfiedBy ρ t) :
    HasShallowTree F ρ h := by
  refine ⟨DecisionTree.leaf true, Nat.zero_le _, fun x => ?_⟩
  simp only [DecisionTree.eval_leaf]
  symm
  rw [DNF.eval_eq_true_iff]
  exact ⟨t, ht, (Term.eval_eq_true_iff _ t).mpr fun l hl =>
    PartialAssignment.fill_of_eq_some (hsat l hl) x⟩

/-- Exponential packing bound `(1 - (1 / D) ^ k) ^ m ≤ (1 / 2) ^ b` when `b * D ^ k ≤ m`. -/
theorem one_sub_inv_pow_le_half_pow {D : ℝ} (hD : 1 ≤ D) {k b m : ℕ}
    (hm : (b : ℝ) * D ^ k ≤ (m : ℝ)) :
    (1 - (1 / D) ^ k) ^ m ≤ (1 / 2 : ℝ) ^ b := by
  have hDpos : (0 : ℝ) < D := by linarith
  have hq_le1 : (1 / D) ^ k ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one hDpos).mpr hD)
  have hbase : 1 - (1 / D) ^ k ≤ Real.exp (-((1 / D) ^ k)) := by
    linarith [Real.add_one_le_exp (-((1 / D) ^ k))]
  refine (pow_le_pow_left₀ (by linarith) hbase m).trans ?_
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hbm : (b : ℝ) ≤ (m : ℝ) * (1 / D) ^ k := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact hm
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  real_log [he]

/-- Union-bound cancellation `2 ^ a * (1 / 2) ^ (b + C) ≤ (1 / 2) ^ b` when `a ≤ C`. -/
theorem two_pow_mul_half_pow_add_le {a C b : ℕ} (ha : a ≤ C) :
    ((2 ^ a : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (b + C) ≤ (1 / 2 : ℝ) ^ b := by
  have hpow : ((2 ^ a : ℕ) : ℝ) ≤ (2 : ℝ) ^ C := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) ha
  calc ((2 ^ a : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (b + C)
      ≤ (2 : ℝ) ^ C * (1 / 2 : ℝ) ^ (b + C) := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (1 / 2 : ℝ) ^ b := by
        rw [pow_add, one_div, inv_pow, inv_pow, ← mul_assoc, mul_comm ((2 : ℝ) ^ C), mul_assoc,
          mul_inv_cancel₀ (by positivity), mul_one]

private lemma hasShallowTree_of_cover_subst {V : Type*} [DecidableEq V] {F : DNF V}
    {ρ : PartialAssignment V} {S : Finset V} {c h : ℕ} (hScard : S.card ≤ c)
    (hall : ∀ α : S → Bool, HasShallowTree (substFinset F S α) ρ h) :
    HasShallowTree F ρ (c + h) := by
  choose T hTd hTc using hall
  let leafTree : (V → Bool) → DecisionTree V Bool := fun acc => T (fun v => acc v.val)
  let Tbig := queryList ρ S.toList leafTree (fun _ => false)
  refine ⟨Tbig, ?_, fun x => ?_⟩
  · have hdepth := depth_queryList_le ρ h S.toList leafTree (fun _ => false)
      fun acc => hTd (fun v => acc v.val)
    rw [Finset.length_toList] at hdepth
    exact hdepth.trans (Nat.add_le_add_right hScard h)
  · obtain ⟨α, hαL, -, hev⟩ := eval_queryList ρ S.toList leafTree (fun _ => false) x
    rw [hev]
    dsimp only [leafTree]
    rw [hTc (fun v => α v.val) x]
    exact eval_substFinset F S (fun v => α v.val) fun v hv =>
      (hαL v (Finset.mem_toList.mpr hv)).symm

/-- **Segerlind–Buss–Impagliazzo covering-number switching lemma for small restrictions**
[SegerlindBussImpagliazzo2004]: for every `k`-DNF `F` over `V` and every `M ≥ 1`, `b : ℕ`, the
fraction of random restrictions `ω : V → Fin (2 * M)` under which `F ↾ ρ` fails to have a decision
tree of depth at most `sbiHeight M k b` is at most `(1 / 2 : ℝ) ^ b`. -/
theorem sbiSwitching_prob_le {V : Type*} [Fintype V] [DecidableEq V] {M : ℕ} (hM : 1 ≤ M) :
    ∀ (k b : ℕ) (F : DNF V), DNF.termWidth F ≤ k →
      restrictProb M (fun ω => ¬ HasShallowTree F (decodeRestrict M ω) (sbiHeight M k b)) ≤
        (1 / 2 : ℝ) ^ b
  | 0, b, F, hk => by
    classical
    rw [sbiHeight, restrictProb_eq_zero_of_not fun ω =>
      not_not.mpr (hasShallowTree_zero_of_termWidth_zero hk (decodeRestrict M ω))]
    positivity
  | k + 1, b, F, hk => by
    classical
    -- Normalize `F` to variable-nodup terms `F'` and dispose of the tautological `[] ∈ F'` case.
    let F' := normalizeDNF F
    obtain ⟨hF'spec, hF'eval⟩ := normalizeDNF_spec hk
    rw [restrictProb_eq_of_iff fun ω =>
      not_congr (hasShallowTree_iff_of_eval_eq (fun σ => (hF'eval σ).symm)
        (decodeRestrict M ω) (sbiHeight M (k + 1) b))]
    by_cases hnil : [] ∈ F'
    · rw [restrictProb_eq_zero_of_not fun ω =>
        not_not.mpr (hasShallowTree_of_termSatisfiedBy hnil fun _ hl => (List.not_mem_nil hl).elim)]
      positivity
    · -- Dichotomy: either a large disjoint packing `ts` or a small hitting set `S`.
      rcases exists_disjoint_or_cover (fun t ht => (hF'spec t ht).2) hnil
          (sbiCover M (k + 1) b) with ⟨ts, hts_sub, hts_pw, hts_len⟩ | ⟨S, hScard, hScov⟩
      · -- Case 1: every bad restriction must falsify all terms in the disjoint packing `ts`.
        have hm : b * (2 * M) ^ (k + 1) ≤ ts.length := by
          simp only [sbiCover] at hts_len
          exact Nat.le_of_mul_le_mul_left (by linarith) (Nat.succ_pos k)
        calc restrictProb M (fun ω =>
                ¬ HasShallowTree F' (decodeRestrict M ω) (sbiHeight M (k + 1) b))
            ≤ restrictProb M (fun ω => ∀ t ∈ ts, ¬ termSatisfiedBy (decodeRestrict M ω) t) :=
              restrictProb_mono fun ω hbad t ht hsat =>
                hbad (hasShallowTree_of_termSatisfiedBy (hts_sub t ht) hsat)
          _ ≤ (1 - (1 / (2 * M : ℝ)) ^ (k + 1)) ^ ts.length :=
              restrictProb_forall_not_termSatisfiedBy hM ts
                (fun t ht => hF'spec t (hts_sub t ht)) hts_pw
          _ ≤ (1 / 2 : ℝ) ^ b :=
              one_sub_inv_pow_le_half_pow (by exact_mod_cast (by omega : 1 ≤ 2 * M))
                (by exact_mod_cast hm)
      · -- Case 2: query all variables of `S` and union-bound over `α : S → Bool` via the IH.
        let b' := b + sbiCover M (k + 1) b
        calc restrictProb M (fun ω =>
                ¬ HasShallowTree F' (decodeRestrict M ω) (sbiHeight M (k + 1) b))
            ≤ restrictProb M (fun ω => ∃ α : S → Bool,
                ¬ HasShallowTree (substFinset F' S α) (decodeRestrict M ω) (sbiHeight M k b')) :=
              restrictProb_mono fun ω hbad => by
                by_contra hall
                push Not at hall
                exact hbad (hasShallowTree_of_cover_subst hScard hall)
          _ ≤ ∑ α : S → Bool, restrictProb M (fun ω =>
                ¬ HasShallowTree (substFinset F' S α) (decodeRestrict M ω) (sbiHeight M k b')) :=
              restrictProb_exists_le _
          _ ≤ ∑ _α : S → Bool, (1 / 2 : ℝ) ^ b' :=
              Finset.sum_le_sum fun α _ =>
                sbiSwitching_prob_le hM k b' (substFinset F' S α)
                  (substFinset_width_le (fun t ht => (hF'spec t ht).2) hScov α)
          _ ≤ (1 / 2 : ℝ) ^ b := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                Fintype.card_coe, nsmul_eq_mul]
              exact two_pow_mul_half_pow_add_le hScard

end SBI

end Cslib.Logic.PL
