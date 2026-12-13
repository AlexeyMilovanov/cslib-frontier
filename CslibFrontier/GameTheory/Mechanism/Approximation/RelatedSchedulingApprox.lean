/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.Mechanism.Approximation.RelatedScheduling
public import Mathlib.Data.Finset.Sort
import CslibFrontier.Foundations.Data.Finset.OrderedFilter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truthful Approximation Mechanisms for Scheduling on Related Machines

This module formalizes Section 12.2.1 and Exercise 12.3 of Ron Lavi,
*Computationally Efficient Approximation Mechanisms* ([Lavi2007], Chapter 12 of
[NisanRoughgardenTardosVazirani2007], pp. 305–310 and p. 328), building on the Archer–Tardos
characterization and related-machine model in
`CslibFrontier.GameTheory.Mechanism.Approximation.RelatedScheduling`.

Machines `i : M` have private positive unit costs `c i > 0` (speeds `s i = (c i)⁻¹ > 0`), and
public nonnegative job weights `w : J → ℝ` are assigned to machines to minimize the makespan
`relatedMakespan w c a = max_i c i * work w a i`.

1. **Makespan lower bound (`jobLB`, `makespanLB`, Lemma 12.3, p. 306):** After sorting jobs and
   machines in nonincreasing order `p₀ ≥ … ≥ p_{n-1}` and `s₀ ≥ … ≥ s_{m-1}`, the estimate
   `T_j = min_i max (p_j / s_i) ((∑_{k ≤ j} p_k) / (∑_{l ≤ i} s_l))` and `T_LB = max_j T_j`
   satisfy `T_LB ≤ optRelatedMakespan w c` (and in fact `T_LB ≤ T` for every feasible fractional
   schedule of makespan `T`).
2. **Fractional allocation (`fracJobWork`, `fracWork`, Definition 12.4, Lemmas 12.5–12.6,
   pp. 306–307):** Filling machine capacities `T_LB * s_i` sequentially in sorted order assigns all
   jobs (`∑_i fracJobWork = p_j`), guarantees `p_j / s_i ≤ T_LB` whenever job `j` receives positive
   work on machine `i`, splits each job across at most two consecutive machines, and has antitone
   load `IsAntitoneWork (fracWork w)` in unit costs `c` (equivalently, monotone nondecreasing in
   speeds `s`).
   *Note on printed source typo (Lemma 12.6, p. 307):* The printed proof writes "if `s_i` increases
   to `s'_i = α · s_i` (`α > 1`) then `l'_i ≤ l_i`" and "`T''_LB = α · T_LB`" for `s''_l = α · s_l`,
   which is backwards because speeds appear in the denominator of `T_j`. Scaling speeds *down* to
   `s'_i = s_i / α` (`α > 1`, increasing cost `c_i`) yields `T_LB ≤ T'_LB ≤ α · T_LB` and
   `l'_i ≤ l_i`.
3. **Coupled randomized rounding (`coupledRoundAlloc`, `coupledRoundMechanism`, Definition 12.7,
   Theorem 12.8, pp. 307–308):** Sampling a single threshold `α ∈ [0, 1]` uniformly at random and
   assigning each split job `(i, i + 1)` to `i` iff its fraction on `i` is at least `α` yields:
   - ex-post (for every `α ∈ [0, 1]`) makespan at most `2 * makespanLB ≤ 2 * optRelatedMakespan`
     (in particular, `optRelatedMakespan ≤ 2 * makespanLB`);
   - exact expected load `∫ α in Icc 0 1, work w (coupledRoundAlloc w c α) i = fracWork w c i`;
   - hence, paired with `archerTardosPayment`, a truthful-in-expectation and individually rational
     `2`-approximation mechanism (`coupledRoundMechanism_isDSIC`, `coupledRoundMechanism_isIR`).
   *Note on printed source typo (Theorem 12.8, p. 307):* The printed proof writes
   `max {p_j, p_k} ≤ T_LB` where `max {p_j / s_i, p_k / s_i} ≤ T_LB` (i.e.,
   `max {p_j, p_k} ≤ T_LB * s_i`) is intended.
4. **Natural deterministic greedy rounding (`greedyRoundAlloc`, Exercise 12.3, p. 328):** Placing
   every job on the first machine receiving a positive fraction (`coupledRoundAlloc w c 0`) gives a
   deterministic `2`-approximation (`relatedMakespan_greedyRoundAlloc_le`), yet violates
   monotonicity (`not_isAntitoneWork_greedyRoundWork`), witnessed on `3` machines and `4` jobs.
5. **Andelman–Azar–Sorani deterministic `5`-approximation (`aasAlloc`, `aasMechanism`,
   Definition 12.9, Lemma 12.10, Theorem 12.11, pp. 308–309):** Rounding speeds to virtual speeds
   `d_{i*} = (8/5) s_{i*}` and `d_i = s_{i*} / (5/2)^k ≤ s_i` (`k ≥ 1`, breaking ties among equal
   virtual speeds by fixed machine index) and greedily filling each machine to capacity
   `≥ T_LB(d) * d_i` is antitone in unit costs (`aasWork_isAntitoneWork`), has compactly supported
   integrable tails for `m ≥ 2` (`aasWork_hasIntegrableTail`), and paired with
   `archerTardosPayment` gives a deterministic DSIC, IR `5`-approximation mechanism
   (`aasMechanism_isDSIC`, `aasMechanism_isIR`, `relatedMakespan_aasAlloc_le`).

No machine-model running-time claim is made in this module (the polynomial-time clauses of Theorems
12.8 and 12.11 remain tracked under `#7789`).

## Main definitions

* `Cslib.GameTheory.Mechanism.RelatedScheduling.descOrderEquiv`: canonical descending-order
  equivalence `Fin (Fintype.card α) ≃ α` breaking ties by `LinearOrder α`.
* `Cslib.GameTheory.Mechanism.RelatedScheduling.jobLB`, `makespanLB`, `makespanLBOf`: sorted and
  unsorted lower-bound estimates `T_j` and `T_LB` ([Lavi2007], (12.2)–(12.3), p. 306).
* `Cslib.GameTheory.Mechanism.RelatedScheduling.jobBefore`, `fracJobWork`, `fracLoadSorted`,
  `fracWork`: cumulative prior job weight, fractional allocation, and machine loads ([Lavi2007],
  Definition 12.4, p. 306).
* `Cslib.GameTheory.Mechanism.RelatedScheduling.firstFracMachine`, `firstFracRatio`,
  `coupledRoundSorted`, `coupledRoundAlloc`, `coupledRoundMechanism`: split-machine helper,
  coupled uniform-threshold randomized rounding, and its expected-load Archer–Tardos mechanism
  ([Lavi2007], Definition 12.7, p. 307).
* `Cslib.GameTheory.Mechanism.RelatedScheduling.greedyRoundAlloc`: deterministic natural rounding
  of the fractional schedule ([Lavi2007], Exercise 12.3, p. 328).
* `Cslib.GameTheory.Mechanism.RelatedScheduling.aasExponent`, `aasVirtualSpeedFrom`,
  `prefixSumNat`, `aasNextEnd`, `aasEndIdx`, `aasAssignSorted`, `aasAllocFrom`, `aasAlloc`,
  `aasWork`, `aasMechanism`: Andelman–Azar–Sorani virtual-speed rounding, greedy capacity
  assignment, and resulting mechanism ([Lavi2007], Definition 12.9, p. 308).

## Main results

* `makespanLB_le_of_fracFeasible`, `makespanLBOf_le_optRelatedMakespan`: **Lemma 12.3**
  ([Lavi2007], p. 306).
* `sum_fracJobWork_eq`, `job_div_speed_le_makespanLB_of_fracJobWork_pos`,
  `fracJobWork_support_adjacent`: **Lemma 12.5** ([Lavi2007], p. 307) and two-machine splitting.
* `fracWork_isAntitoneWork`, `fracWork_hasIntegrableTail`: **Lemma 12.6** ([Lavi2007], p. 307,
  with corrected speed direction) and tail integrability.
* `relatedMakespan_coupledRoundAlloc_le`, `integral_work_coupledRoundAlloc`,
  `coupledRoundMechanism_isDSIC`, `coupledRoundMechanism_isIR`,
  `optRelatedMakespan_le_two_mul_makespanLBOf`: **Theorem 12.8** ([Lavi2007], pp. 307–308;
  game-theoretic and ex-post `2`-approximation core).
* `relatedMakespan_greedyRoundAlloc_le`, `not_isAntitoneWork_greedyRoundWork`: **Exercise 12.3**
  ([Lavi2007], p. 328).
* `aasWork_isAntitoneWork`, `aasWork_hasIntegrableTail`, `relatedMakespan_aasAlloc_le_makespanLBOf`,
  `relatedMakespan_aasAlloc_le`, `aasMechanism_isDSIC`, `aasMechanism_isIR`: **Lemma 12.10** and
  **Theorem 12.11** ([Lavi2007], pp. 308–309; deterministic DSIC, IR `5`-approximation core).

## References

* [R. Lavi, *Computationally Efficient Approximation Mechanisms*, Chapter 12, §12.2.1 and
  Exercise 12.3, pp. 305–310 and 328][Lavi2007]
* [A. Archer and É. Tardos, *Truthful Mechanisms for One-Parameter Agents*][ArcherTardos2001]
-/

open MeasureTheory Finset

public section

namespace Cslib.GameTheory.Mechanism.RelatedScheduling

/-! ### Canonical Descending Sort with Index Tie-Breaking -/

section DescSort

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- Descending comparison on `α` by real score `f`, breaking ties in favor of the smaller index
under `LinearOrder α`. -/
private def descRel (f : α → ℝ) (a b : α) : Prop :=
  f b < f a ∨ (f b = f a ∧ a ≤ b)

private instance (f : α → ℝ) : IsTrans α (descRel f) where
  trans a b c hab hbc := by
    rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
    · exact Or.inl (h2.trans h1)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1 ▸ h2)
    · exact Or.inr ⟨h2.trans h1, h1'.trans h2'⟩

private instance (f : α → ℝ) : Std.Antisymm (descRel f) where
  antisymm a b hab hba := by
    rcases hab with h1 | ⟨_, h1'⟩
    · rcases hba with h2 | ⟨h2, _⟩
      · exact (lt_asymm h1 h2).elim
      · exact (h1.ne h2.symm).elim
    · rcases hba with h2 | ⟨_, h2'⟩
      · exact (h2.ne (by linarith)).elim
      · exact le_antisymm h1' h2'

private instance (f : α → ℝ) : Std.Total (descRel f) where
  total a b := by
    rcases lt_trichotomy (f b) (f a) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a b with hab | hba
      · exact Or.inl (Or.inr ⟨h, hab⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hba⟩)
    · exact Or.inr (Or.inl h)

/-- Canonical list of all elements of `α` sorted in nonincreasing order of `f`, breaking ties by
increasing `LinearOrder α`. -/
private noncomputable def descList (f : α → ℝ) : List α :=
  open Classical in (Finset.univ : Finset α).sort (descRel f)

private theorem length_descList (f : α → ℝ) : (descList f).length = Fintype.card α := by
  classical
  simpa only [descList, Finset.card_univ] using (Finset.univ : Finset α).length_sort (descRel f)

private theorem nodup_descList (f : α → ℝ) : (descList f).Nodup := by
  classical exact (Finset.univ : Finset α).sort_nodup (descRel f)

private theorem mem_descList (f : α → ℝ) (x : α) : x ∈ descList f := by
  classical
  simpa only [descList, Finset.mem_sort] using Finset.mem_univ x

private theorem pairwise_descList (f : α → ℝ) : (descList f).Pairwise (descRel f) := by
  classical exact (Finset.univ : Finset α).pairwise_sort (descRel f)

/-- Canonical descending-order equivalence `Fin (Fintype.card α) ≃ α` sorting `f` nonincreasingly
and breaking ties in favor of smaller elements of `α`. -/
noncomputable def descOrderEquiv (f : α → ℝ) : Fin (Fintype.card α) ≃ α :=
  Equiv.ofBijective
    (fun k => (descList f).get (k.cast (length_descList f).symm))
    ⟨fun i j hij => by
      have h := (List.nodup_iff_injective_get.mp (nodup_descList f)) hij
      exact Fin.ext (by simpa using congrArg Fin.val h),
     fun x => by
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp (mem_descList f x)
      exact ⟨k.cast (length_descList f), by simpa using hk⟩⟩

private theorem descRel_of_le (f : α → ℝ) {i j : Fin (Fintype.card α)} (hij : i ≤ j) :
    descRel f (descOrderEquiv f i) (descOrderEquiv f j) := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact Or.inr ⟨rfl, le_rfl⟩
  · exact List.pairwise_iff_get.mp (pairwise_descList f)
      (i.cast (length_descList f).symm) (j.cast (length_descList f).symm) hlt

private theorem le_iff_descRel (f : α → ℝ) (i j : Fin (Fintype.card α)) :
    i ≤ j ↔ descRel f (descOrderEquiv f i) (descOrderEquiv f j) := by
  refine ⟨descRel_of_le f, fun h => ?_⟩
  rcases le_total i j with hij | hji
  · exact hij
  · have h2 := descRel_of_le f hji
    have heq : descOrderEquiv f i = descOrderEquiv f j :=
      Std.Antisymm.antisymm _ _ h h2
    exact ((descOrderEquiv f).injective heq).le

theorem antitone_comp_descOrderEquiv (f : α → ℝ) : Antitone (f ∘ descOrderEquiv f) := by
  intro i j hij
  rcases descRel_of_le f hij with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

open Classical in
private theorem descOrderEquiv_symm_val (f : α → ℝ) (x : α) :
    ((descOrderEquiv f).symm x).val =
      (Finset.univ.filter fun y => descRel f y x ∧ y ≠ x).card := by
  have himg : (Finset.Iio ((descOrderEquiv f).symm x)).image (descOrderEquiv f) =
      Finset.univ.filter fun y => descRel f y x ∧ y ≠ x := by
    ext y
    simp only [Finset.mem_image, Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩
      refine ⟨Equiv.apply_symm_apply _ x ▸ descRel_of_le f hk.le, fun h => hk.ne ?_⟩
      rw [← h, Equiv.symm_apply_apply]
    · rintro ⟨hrel, hne⟩
      refine ⟨(descOrderEquiv f).symm y, ?_, Equiv.apply_symm_apply _ y⟩
      have hle : (descOrderEquiv f).symm y ≤ (descOrderEquiv f).symm x := by
        rw [le_iff_descRel f, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hrel
      exact hle.lt_of_ne fun h => hne ((descOrderEquiv f).symm.injective h)
  rw [← Fin.card_Iio, ← Finset.card_image_of_injective _ (descOrderEquiv f).injective, himg]

/-- Strict tie-breaking for `descOrderEquiv`: if two ranks `i < j` have equal score, the
earlier rank holds the strictly smaller element in `LinearOrder α`. -/
theorem descOrderEquiv_lt_of_eq (f : α → ℝ) {i j : Fin (Fintype.card α)} (hij : i < j)
    (heq : f (descOrderEquiv f i) = f (descOrderEquiv f j)) :
    descOrderEquiv f i < descOrderEquiv f j := by
  rcases descRel_of_le f hij.le with hlt | ⟨_, hle⟩
  · exact absurd heq hlt.ne'
  · exact hle.lt_of_ne fun h => hij.ne ((descOrderEquiv f).injective h)

/-- Characterization of `descOrderEquiv f`: it is the unique equivalence
`e : Fin (Fintype.card α) ≃ α` sorting `f ∘ e` antitonely and breaking equal-score ties in
increasing `LinearOrder α` order. -/
theorem descOrderEquiv_eq_iff (f : α → ℝ) (e : Fin (Fintype.card α) ≃ α) :
    descOrderEquiv f = e ↔
      Antitone (f ∘ e) ∧
        ∀ i j : Fin (Fintype.card α), i < j → f (e i) = f (e j) → e i < e j := by
  constructor
  · rintro rfl
    exact ⟨antitone_comp_descOrderEquiv f, fun _ _ hij heq => descOrderEquiv_lt_of_eq f hij heq⟩
  · rintro ⟨hanti, htie⟩
    classical
    have hrel_iff : ∀ a b : α, descRel f a b ↔ e.symm a ≤ e.symm b := fun a b => by
      constructor
      · intro hrel
        by_contra hlt
        have hba : e.symm b < e.symm a := not_le.mp hlt
        have hfa_le : f a ≤ f b := by
          simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hanti hba.le
        rcases hrel with hgt | ⟨heq, hle⟩
        · exact not_lt.mpr hfa_le hgt
        · have hlt_ab := htie (e.symm b) (e.symm a) hba
            (by simpa only [Equiv.apply_symm_apply] using heq)
          simp only [Equiv.apply_symm_apply] at hlt_ab
          exact not_lt.mpr hle hlt_ab
      · intro hle
        rcases hle.eq_or_lt with heq | hlt
        · rw [e.symm.injective heq]
          exact Or.inr ⟨rfl, le_rfl⟩
        · have hfb_le : f b ≤ f a := by
            simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hanti hlt.le
          rcases hfb_le.lt_or_eq with hgt | heq
          · exact Or.inl hgt
          · refine Or.inr ⟨heq, ?_⟩
            simpa only [Equiv.apply_symm_apply] using
              (htie (e.symm a) (e.symm b) hlt
                (by simpa only [Equiv.apply_symm_apply] using heq.symm)).le
    refine Equiv.ext fun i => ?_
    have hcount : ∀ x : α, ((descOrderEquiv f).symm x).val = (e.symm x).val := fun x => by
      rw [descOrderEquiv_symm_val, ← Fin.card_Iio (e.symm x),
        ← Finset.card_image_of_injective _ e.injective]
      refine congrArg Finset.card ?_
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Iio]
      constructor
      · rintro ⟨hrel, hne⟩
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        exact ((hrel_iff y x).mp hrel).lt_of_ne fun h => hne (e.symm.injective h)
      · rintro ⟨k, hk, rfl⟩
        refine ⟨(hrel_iff (e k) x).mpr (by simpa only [Equiv.symm_apply_apply] using hk.le),
          fun h => hk.ne ?_⟩
        rw [← h, Equiv.symm_apply_apply]
    have h1 := hcount (descOrderEquiv f i)
    rw [Equiv.symm_apply_apply] at h1
    have h2 : i = e.symm (descOrderEquiv f i) := Fin.ext h1
    simpa only [Equiv.apply_symm_apply] using (congrArg e h2).symm

/-- If `f : Fin k → ℝ` is already antitone, then `descOrderEquiv f` is the canonical identity
`finCongr (Fintype.card_fin k)` (breaking equal-value ties in increasing index order). -/
theorem descOrderEquiv_of_antitone {k : ℕ} {f : Fin k → ℝ} (hf : Antitone f) :
    descOrderEquiv f = finCongr (Fintype.card_fin k) :=
  (descOrderEquiv_eq_iff f (finCongr (Fintype.card_fin k))).mpr
    ⟨fun _ _ hij => hf (Fin.le_def.mpr (Fin.le_def.mp hij)),
      fun _ _ hij _ => Fin.lt_def.mpr (Fin.lt_def.mp hij)⟩

/-- The top-ranked element `descOrderEquiv f ⟨0, Fintype.card_pos⟩` achieves the maximum value of
`f` over `α`. -/
theorem descOrderEquiv_zero_max [Nonempty α] (f : α → ℝ) (x : α) :
    f x ≤ f (descOrderEquiv f ⟨0, Fintype.card_pos⟩) := by
  have h0 : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card α)) ≤ (descOrderEquiv f).symm x :=
    Fin.zero_le _
  have := antitone_comp_descOrderEquiv f h0
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using this

/-- Any element attaining the maximum score of `f` has `LinearOrder α` index at least
`descOrderEquiv f ⟨0, Fintype.card_pos⟩`. -/
theorem descOrderEquiv_zero_tie [Nonempty α] (f : α → ℝ) {x : α}
    (hx : f x = f (descOrderEquiv f ⟨0, Fintype.card_pos⟩)) :
    descOrderEquiv f ⟨0, Fintype.card_pos⟩ ≤ x := by
  have hrel := descRel_of_le f
    (show (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card α)) ≤ (descOrderEquiv f).symm x from
      Fin.zero_le _)
  rw [Equiv.apply_symm_apply] at hrel
  rcases hrel with hlt | ⟨_, hle⟩
  · linarith
  · exact hle

/-- Characterization of the top-ranked element `descOrderEquiv f ⟨0, Fintype.card_pos⟩`:
it maximizes `f` over `α`, breaking ties in favor of the smallest element under
`LinearOrder α`. -/
theorem descOrderEquiv_zero_eq_iff [Nonempty α] (f : α → ℝ) (i₀ : α) :
    descOrderEquiv f ⟨0, Fintype.card_pos⟩ = i₀ ↔
      (∀ x, f x ≤ f i₀) ∧ (∀ x, f x = f i₀ → i₀ ≤ x) := by
  constructor
  · rintro rfl
    exact ⟨descOrderEquiv_zero_max f, fun _ hx => descOrderEquiv_zero_tie f hx⟩
  · rintro ⟨hmax, htie⟩
    set k := descOrderEquiv f ⟨0, Fintype.card_pos⟩
    have hfk : f k = f i₀ := le_antisymm (hmax k) (descOrderEquiv_zero_max f i₀)
    exact le_antisymm (descOrderEquiv_zero_tie f hfk.symm) (htie k hfk)

private theorem descOrderEquiv_le_of_le_comp_equiv {f g : α → ℝ} (τ : α ≃ α)
    (hfg : ∀ x, f x ≤ g (τ x)) (k : Fin (Fintype.card α)) :
    f (descOrderEquiv f k) ≤ g (descOrderEquiv g k) := by
  by_contra hlt
  push Not at hlt
  let S : Finset α := Finset.univ.filter fun x => f (descOrderEquiv f k) ≤ f x
  have hS_ge : k.val + 1 ≤ S.card := by
    let T : Finset (Fin (Fintype.card α)) := Finset.Iic k
    have hsub : T.image (descOrderEquiv f) ⊆ S := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, antitone_comp_descOrderEquiv f (Finset.mem_Iic.mp hi)⟩
    calc k.val + 1 = T.card := (Fin.card_Iic k).symm
      _ = (T.image (descOrderEquiv f)).card :=
          (Finset.card_image_of_injective T (descOrderEquiv f).injective).symm
      _ ≤ S.card := Finset.card_le_card hsub
  have hS_le : S.card ≤ k.val := by
    let U : Finset (Fin (Fintype.card α)) := Finset.Iio k
    have hsub : (S.image τ).image (descOrderEquiv g).symm ⊆ U := by
      intro i hi
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have hfx : f (descOrderEquiv f k) ≤ f x := (Finset.mem_filter.mp hx).2
      have hgx : g (descOrderEquiv g k) < g (τ x) := hlt.trans_le (hfx.trans (hfg x))
      refine Finset.mem_Iio.mpr ?_
      by_contra hge
      have := antitone_comp_descOrderEquiv g (not_lt.mp hge)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
      linarith
    calc S.card = (S.image τ).card := (Finset.card_image_of_injective S τ.injective).symm
      _ = ((S.image τ).image (descOrderEquiv g).symm).card :=
          (Finset.card_image_of_injective _ (descOrderEquiv g).symm.injective).symm
      _ ≤ U.card := Finset.card_le_card hsub
      _ = k.val := Fin.card_Iio k
  omega

/-- Order-statistic monotonicity: if `f ≤ g` pointwise, then the sorted descending values satisfy
`f (descOrderEquiv f k) ≤ g (descOrderEquiv g k)` for every rank `k`. -/
theorem descOrderEquiv_mono_of_le {f g : α → ℝ} (hfg : ∀ x, f x ≤ g x)
    (k : Fin (Fintype.card α)) :
    f (descOrderEquiv f k) ≤ g (descOrderEquiv g k) :=
  descOrderEquiv_le_of_le_comp_equiv (Equiv.refl α) hfg k

/-- Sorted descending scores are invariant under permuting the domain by any equivalence `σ`. -/
theorem descOrderEquiv_comp_equiv (f : α → ℝ) (σ : α ≃ α) (k : Fin (Fintype.card α)) :
    (f ∘ σ) (descOrderEquiv (f ∘ σ) k) = f (descOrderEquiv f k) :=
  le_antisymm
    (descOrderEquiv_le_of_le_comp_equiv σ (fun _ => le_rfl) k)
    (descOrderEquiv_le_of_le_comp_equiv σ.symm (fun x => by simp) k)

/-- Scaling a score function by `α > 0` leaves the canonical descending order unchanged. -/
theorem descOrderEquiv_const_mul (f : α → ℝ) {c : ℝ} (hc : 0 < c) :
    descOrderEquiv (fun x => c * f x) = descOrderEquiv f := by
  have hrel : descRel (fun x => c * f x) = descRel f := by
    funext a b
    exact propext ⟨by
      rintro (hlt | ⟨heq, hle⟩)
      · exact Or.inl (lt_of_mul_lt_mul_left hlt hc.le)
      · exact Or.inr ⟨mul_left_cancel₀ hc.ne' heq, hle⟩, by
      rintro (hlt | ⟨heq, hle⟩)
      · exact Or.inl (mul_lt_mul_of_pos_left hlt hc)
      · exact Or.inr ⟨congrArg (c * ·) heq, hle⟩⟩
  have hlist : descList (fun x => c * f x) = descList f := by
    classical
    simp only [descList, hrel]
  ext k
  simp only [descOrderEquiv]
  exact List.get_of_eq hlist _

/-- Prefix stability under lowering one coordinate: if `f' = update f i x` with `x < f i`, then
every rank `k` strictly before `i`'s original rank holds the exact same element under `f'`, and
`i`'s new rank is at least its original rank. -/
theorem descOrderEquiv_update_prefix_eq {f : α → ℝ} {i : α} {x : ℝ} (hxi : x < f i) :
    let e := descOrderEquiv f
    let e' := descOrderEquiv (Function.update f i x)
    (∀ k : Fin (Fintype.card α), k < e.symm i → e' k = e k) ∧
      e.symm i ≤ e'.symm i := by
  classical
  intro e e'
  set f' := Function.update f i x
  have hrank_eq : ∀ a : α, e.symm a < e.symm i → e'.symm a = e.symm a := fun a ha => by
    have ha_ne : a ≠ i := fun h => ha.ne (congrArg e.symm h)
    have hfa_ge : f i ≤ f a := by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply, e] using
        antitone_comp_descOrderEquiv f ha.le
    refine Fin.ext ?_
    rw [descOrderEquiv_symm_val f' a, descOrderEquiv_symm_val f a]
    refine congrArg Finset.card ?_
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hyi : y = i
    · rw [hyi]
      have hnot' : ¬ descRel f' i a := by
        rintro (hlt | ⟨heq, _⟩)
        · simp only [f', Function.update_self, Function.update_of_ne ha_ne] at hlt
          linarith
        · simp only [f', Function.update_self, Function.update_of_ne ha_ne] at heq
          linarith
      have hnot : ¬ descRel f i a := fun hrel => by
        have hle : e.symm i ≤ e.symm a := by
          rw [le_iff_descRel f, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact hrel
        exact not_le.mpr ha hle
      simp [hnot', hnot]
    · simp only [descRel, f', Function.update_of_ne hyi, Function.update_of_ne ha_ne]
  have hprefix : ∀ k : Fin (Fintype.card α), k < e.symm i → e' k = e k := fun k hk => by
    have hk' : e'.symm (e k) = k := by
      simpa only [Equiv.symm_apply_apply] using
        hrank_eq (e k) (by simpa only [Equiv.symm_apply_apply] using hk)
    calc e' k = e' (e'.symm (e k)) := congrArg e' hk'.symm
      _ = e k := e'.apply_symm_apply _
  refine ⟨hprefix, ?_⟩
  by_contra hlt
  have hk := hprefix (e'.symm i) (not_le.mp hlt)
  rw [e'.apply_symm_apply] at hk
  have hi_eq : e'.symm i = e.symm i := by
    simpa only [e.symm_apply_apply] using (congrArg e.symm hk).symm
  exact (not_le.mp hlt).ne hi_eq

end DescSort

/-! ### Makespan Lower Bound `T_j` and `T_LB` (Lemma 12.3, p. 306) -/

section LowerBound

variable {m n : ℕ}

/-- Prefix sum of sorted job weights `∑_{k ≤ j} p k`. -/
@[expose] def jobPrefix (p : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ k : Fin n with k ≤ j, p k

/-- Strict prefix sum of sorted job weights `∑_{k < j} p k`. -/
@[expose] def jobBefore (p : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ k : Fin n with k < j, p k

/-- Prefix sum of sorted machine speeds `∑_{l ≤ i} s l`. -/
@[expose] def speedPrefix (s : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∑ l : Fin m with l ≤ i, s l

/-- Strict prefix sum of sorted machine speeds `∑_{l < i} s l`. -/
@[expose] def speedBefore (s : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∑ l : Fin m with l < i, s l

private theorem jobPrefix_eq_jobBefore_add (p : Fin n → ℝ) (j : Fin n) :
    jobPrefix p j = jobBefore p j + p j := by
  have hsplit : (Finset.univ.filter fun k : Fin n => k ≤ j) =
      insert j (Finset.univ.filter fun k : Fin n => k < j) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, le_iff_eq_or_lt]
  have hnot : j ∉ Finset.univ.filter fun k : Fin n => k < j := by simp
  rw [jobPrefix, jobBefore, hsplit, Finset.sum_insert hnot, add_comm]

private theorem speedPrefix_eq_speedBefore_add (s : Fin m → ℝ) (i : Fin m) :
    speedPrefix s i = speedBefore s i + s i := by
  have hsplit : (Finset.univ.filter fun l : Fin m => l ≤ i) =
      insert i (Finset.univ.filter fun l : Fin m => l < i) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, le_iff_eq_or_lt]
  have hnot : i ∉ Finset.univ.filter fun l : Fin m => l < i := by simp
  rw [speedPrefix, speedBefore, hsplit, Finset.sum_insert hnot, add_comm]

private theorem jobPrefix_nonneg {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) (j : Fin n) :
    0 ≤ jobPrefix p j :=
  Finset.sum_nonneg fun k _ => hp k

private theorem jobBefore_nonneg {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) (j : Fin n) :
    0 ≤ jobBefore p j :=
  Finset.sum_nonneg fun k _ => hp k

private theorem speedPrefix_pos {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (i : Fin m) :
    0 < speedPrefix s i :=
  Finset.sum_pos (fun l _ => hs l) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩

private theorem speedBefore_nonneg {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (i : Fin m) :
    0 ≤ speedBefore s i :=
  Finset.sum_nonneg fun l _ => (hs l).le

private theorem speedBefore_le_speedPrefix_of_lt {s : Fin m → ℝ} (hs : ∀ i, 0 < s i)
    {i₁ i₂ : Fin m} (h : i₁ < i₂) : speedPrefix s i₁ ≤ speedBefore s i₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun l hl => Finset.mem_filter.mpr ⟨Finset.mem_univ l,
      lt_of_le_of_lt (Finset.mem_filter.mp hl).2 h⟩)
    (fun l _ _ => (hs l).le)

private theorem speedBefore_eq_speedPrefix_of_val_eq_succ {s : Fin m → ℝ} {i₀ i₁ : Fin m}
    (h : i₁.val = i₀.val + 1) : speedBefore s i₁ = speedPrefix s i₀ := by
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def]
  omega

private theorem jobPrefix_last [NeZero n] (p : Fin n → ℝ) :
    jobPrefix p ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ = ∑ k : Fin n, p k := by
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
  have hk := k.isLt
  omega

/-- Per-job lower bound estimate `T_j = min_i max (p j / s i) (jobPrefix p j / speedPrefix s i)`
([Lavi2007], §12.2.1, equation (12.2), p. 306). -/
@[expose] noncomputable def jobLB [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ) (j : Fin n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i : Fin m =>
    max (p j / s i) (jobPrefix p j / speedPrefix s i)

/-- Overall makespan lower bound estimate `T_LB = max_j T_j` (`0` when `n = 0`)
([Lavi2007], §12.2.1, equation (12.3), p. 306). -/
@[expose] noncomputable def makespanLB [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h (jobLB p s)
  else 0

theorem jobLB_nonneg [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) {s : Fin m → ℝ}
    (hs : ∀ i, 0 < s i) (j : Fin n) : 0 ≤ jobLB p s j := by
  simp only [jobLB, Finset.le_inf'_iff, Finset.mem_univ, forall_const]
  intro i
  exact le_max_of_le_left (div_nonneg (hp j) (hs i).le)

theorem makespanLB_nonneg [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) {s : Fin m → ℝ}
    (hs : ∀ i, 0 < s i) : 0 ≤ makespanLB p s := by
  simp only [makespanLB]
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    exact (jobLB_nonneg hp hs j).trans (Finset.le_sup' (jobLB p s) hj)
  · exact le_rfl

theorem jobLB_le_makespanLB [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ) (j : Fin n) :
    jobLB p s j ≤ makespanLB p s := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨j, Finset.mem_univ j⟩
  simp only [makespanLB, hne, ↓reduceDIte]
  exact Finset.le_sup' (jobLB p s) (Finset.mem_univ j)

/-- Work form of the fractional Lemma 12.3: `y j i` is the work of sorted job `j` placed on sorted
machine `i`. -/
private theorem makespanLB_le_of_workFeasible [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hp_anti : Antitone p) {s : Fin m → ℝ} (hs : ∀ i, 0 < s i)
    {T : ℝ} (hT0 : 0 ≤ T) (y : Fin n → Fin m → ℝ)
    (hy_nonneg : ∀ j i, 0 ≤ y j i) (hy_sum : ∀ j, ∑ i, y j i = p j)
    (hy_job : ∀ j i, 0 < y j i → p j / s i ≤ T)
    (hy_load : ∀ i, ∑ j, y j i ≤ T * s i) :
    makespanLB p s ≤ T := by
  simp only [makespanLB]
  split_ifs with hne
  · simp only [Finset.sup'_le_iff, Finset.mem_univ, forall_const]
    intro j
    by_contra hlt
    push Not at hlt
    let S : Finset (Fin m) := Finset.univ.filter fun i => p j / s i ≤ T
    have hS_ne : S.Nonempty := by
      simp only [S, Finset.filter_nonempty_iff, Finset.mem_univ, true_and]
      rcases (hp j).eq_or_lt with h0 | hpos
      · exact ⟨0, by rw [← h0, zero_div]; exact hT0⟩
      · rw [← hy_sum j] at hpos
        obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ))
          (by simpa using hpos)
        exact ⟨i, hy_job j i hi⟩
    let i₀ : Fin m := S.max' hS_ne
    have hi₀_mem : i₀ ∈ S := S.max'_mem hS_ne
    have hp_le : p j / s i₀ ≤ T := (Finset.mem_filter.mp hi₀_mem).2
    have hjobLB_le : jobLB p s j ≤ max (p j / s i₀) (jobPrefix p j / speedPrefix s i₀) :=
      Finset.inf'_le _ (Finset.mem_univ i₀)
    have hpref_gt : T < jobPrefix p j / speedPrefix s i₀ := by
      have hmax_gt : T < max (p j / s i₀) (jobPrefix p j / speedPrefix s i₀) :=
        hlt.trans_le hjobLB_le
      rcases max_choice (p j / s i₀) (jobPrefix p j / speedPrefix s i₀) with h | h
      · rw [h] at hmax_gt; linarith
      · rw [h] at hmax_gt; exact hmax_gt
    -- Every job `k ≤ j` only has positive work on machines `i ≤ i₀`.
    have hzero_gt : ∀ k : Fin n, k ≤ j → ∀ i : Fin m, i₀ < i → y k i = 0 := by
      intro k hkj i hi
      by_contra hne0
      have hpk_le : p k / s i ≤ T := hy_job k i ((hy_nonneg k i).lt_of_ne' hne0)
      have hpj_le : p j / s i ≤ T :=
        (div_le_div_of_nonneg_right (hp_anti hkj) (hs i).le).trans hpk_le
      have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpj_le⟩
      exact (lt_of_lt_of_le hi (S.le_max' i hi_mem)).ne rfl
    have hsum_pref : jobPrefix p j ≤ T * speedPrefix s i₀ := by
      calc jobPrefix p j
        _ = ∑ k : Fin n with k ≤ j, ∑ i : Fin m with i ≤ i₀, y k i := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [← hy_sum k]
            refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
            intro i _ hi
            exact hzero_gt k (Finset.mem_filter.mp hk).2 i (not_le.mp fun hle =>
              hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩))
        _ = ∑ i : Fin m with i ≤ i₀, ∑ k : Fin n with k ≤ j, y k i := Finset.sum_comm
        _ ≤ ∑ i : Fin m with i ≤ i₀, ∑ k : Fin n, y k i :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun k _ _ => hy_nonneg k i
        _ ≤ ∑ i : Fin m with i ≤ i₀, T * s i := Finset.sum_le_sum fun i _ => hy_load i
        _ = T * speedPrefix s i₀ := by rw [speedPrefix, Finset.mul_sum]
    have hdiv_le : jobPrefix p j / speedPrefix s i₀ ≤ T :=
      (div_le_iff₀ (speedPrefix_pos hs i₀)).mpr hsum_pref
    linarith
  · exact hT0

/-- **Fractional Lemma 12.3** ([Lavi2007], §12.2.1, p. 306): for sorted nonnegative job weights
`p` and sorted positive speeds `s`, any feasible fractional schedule `x` with makespan at most `T`
and per-job ratio `p j / s i ≤ T` on its support satisfies `makespanLB p s ≤ T`. -/
theorem makespanLB_le_of_fracFeasible [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hp_anti : Antitone p) {s : Fin m → ℝ} (hs : ∀ i, 0 < s i)
    {T : ℝ} (hT0 : 0 ≤ T) (x : Fin n → Fin m → ℝ)
    (hx_nonneg : ∀ j i, 0 ≤ x j i) (hx_sum : ∀ j, ∑ i, x j i = 1)
    (hx_job : ∀ j i, 0 < x j i → p j / s i ≤ T)
    (hx_load : ∀ i, (∑ j, x j i * p j) / s i ≤ T) :
    makespanLB p s ≤ T :=
  makespanLB_le_of_workFeasible hp hp_anti hs hT0 (fun j i => x j i * p j)
    (fun j i => mul_nonneg (hx_nonneg j i) (hp j))
    (fun j => by rw [← Finset.sum_mul, hx_sum j, one_mul])
    (fun j i h => hx_job j i (pos_of_mul_pos_left h (hp j)))
    (fun i => (div_le_iff₀ (hs i)).mp (hx_load i))

/-- Homogeneity of `makespanLB`: scaling all speeds by `α > 0` divides `makespanLB` by `α`. -/
theorem makespanLB_const_mul [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ) {α : ℝ} (hα : 0 < α) :
    makespanLB p (fun i => α * s i) = makespanLB p s / α := by
  have hsp : ∀ i : Fin m, speedPrefix (fun l => α * s l) i = α * speedPrefix s i := fun i => by
    simp only [speedPrefix, ← Finset.mul_sum]
  have hmax_div : ∀ a b : ℝ, max (a / α) (b / α) = max a b / α := fun a b => by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab, max_eq_right (div_le_div_of_nonneg_right hab hα.le)]
    · rw [max_eq_left hba, max_eq_left (div_le_div_of_nonneg_right hba hα.le)]
  have hjob : ∀ j : Fin n, jobLB p (fun i => α * s i) j = jobLB p s j / α := fun j => by
    have hterm : ∀ i : Fin m,
        max (p j / (α * s i)) (jobPrefix p j / speedPrefix (fun l => α * s l) i) =
          max (p j / s i) (jobPrefix p j / speedPrefix s i) / α := fun i => by
      rw [hsp i, div_mul_eq_div_div_swap, div_mul_eq_div_div_swap, hmax_div]
    simp only [jobLB, hterm]
    refine le_antisymm ?_ ?_
    · rw [le_div_iff₀ hα, Finset.le_inf'_iff]
      intro i _
      exact (le_div_iff₀ hα).mp (Finset.inf'_le
        (fun k : Fin m => max (p j / s k) (jobPrefix p j / speedPrefix s k) / α)
        (Finset.mem_univ i))
    · rw [Finset.le_inf'_iff]
      intro i _
      exact div_le_div_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) hα.le
  simp only [makespanLB]
  split_ifs with hne
  · simp_rw [hjob]
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le _ _ fun j _ =>
        div_le_div_of_nonneg_right (Finset.le_sup' (jobLB p s) (Finset.mem_univ j)) hα.le
    · rw [div_le_iff₀ hα, Finset.sup'_le_iff]
      intro j _
      exact (div_le_iff₀ hα).mp
        (Finset.le_sup' (fun k => jobLB p s k / α) (Finset.mem_univ j))
  · simp

/-- Antitonicity of `makespanLB` in speeds: decreasing speeds pointwise cannot decrease
`makespanLB`. -/
theorem makespanLB_anti_of_le [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s₁ s₂ : Fin m → ℝ} (hs₁ : ∀ i, 0 < s₁ i) (hle : ∀ i, s₁ i ≤ s₂ i) :
    makespanLB p s₂ ≤ makespanLB p s₁ := by
  have hs₂ : ∀ i, 0 < s₂ i := fun i => (hs₁ i).trans_le (hle i)
  have hjob : ∀ j : Fin n, jobLB p s₂ j ≤ jobLB p s₁ j := fun j => by
    simp only [jobLB, Finset.le_inf'_iff, Finset.mem_univ, forall_const]
    intro i
    refine (Finset.inf'_le _ (Finset.mem_univ i)).trans (max_le_max ?_ ?_)
    · exact div_le_div_of_nonneg_left (hp j) (hs₁ i) (hle i)
    · exact div_le_div_of_nonneg_left (jobPrefix_nonneg hp j) (speedPrefix_pos hs₁ i)
        (Finset.sum_le_sum fun l _ => hle l)
  simp only [makespanLB]
  split_ifs with hne
  · exact Finset.sup'_le _ _ fun j _ => (hjob j).trans (Finset.le_sup' _ (Finset.mem_univ j))
  · exact le_rfl

/-- Unsorted makespan lower bound `T_LB(w, c)` for arbitrary finite linearly ordered machine and
job types, computed on the canonical descending orderings of `w` and `s i = (c i)⁻¹`. -/
@[expose] noncomputable def makespanLBOf {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] (w : J → ℝ) (c : M → ℝ) : ℝ :=
  haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  makespanLB (w ∘ descOrderEquiv w) (fun i => (c (descOrderEquiv (fun k => (c k)⁻¹) i))⁻¹)

/-- **Lemma 12.3** ([Lavi2007], §12.2.1, p. 306): for any nonnegative job weights `w` and positive
unit costs `c`, `makespanLBOf w c ≤ optRelatedMakespan w c`. -/
theorem makespanLBOf_le_optRelatedMakespan {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {c : M → ℝ} (hc : c ∈ posCosts) :
    makespanLBOf w c ≤ optRelatedMakespan w c := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty (α := J → M)) (fun a => relatedMakespan w c a)
  rw [optRelatedMakespan, ha]
  set s : M → ℝ := fun k => (c k)⁻¹
  set eM := descOrderEquiv s
  set eJ := descOrderEquiv w
  set p := w ∘ eJ
  set sSorted := s ∘ eM
  have hp : ∀ j, 0 ≤ p j := fun j => hw (eJ j)
  have hs : ∀ i, 0 < sSorted i := fun i => inv_pos.mpr (hc (eM i))
  have hT0 : 0 ≤ relatedMakespan w c a := by
    let i0 : M := Classical.arbitrary M
    exact (mul_nonneg (hc i0).le (work_nonneg hw a i0)).trans
      (cost_mul_work_le_relatedMakespan w c a i0)
  let x : Fin (Fintype.card J) → Fin (Fintype.card M) → ℝ :=
    fun j i => if a (eJ j) = eM i then 1 else 0
  refine makespanLB_le_of_fracFeasible hp (antitone_comp_descOrderEquiv w) hs hT0 x ?_ ?_ ?_ ?_
  · intro j i; dsimp only [x]; split_ifs <;> norm_num
  · intro j
    rw [Fintype.sum_eq_single (eM.symm (a (eJ j)))]
    · simp [x]
    · intro i hi
      have : a (eJ j) ≠ eM i := fun h =>
        hi ((eM.symm_apply_apply i).symm.trans (congrArg eM.symm h.symm))
      simp [x, this]
  · intro j i hpos
    have heq : a (eJ j) = eM i := by
      by_contra hne
      simp [x, hne] at hpos
    have hw_le : p j ≤ work w a (eM i) := by
      simpa only [p, Function.comp_apply, work] using
        Finset.single_le_sum (fun k _ => hw k)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (eJ j), heq⟩)
    calc p j / sSorted i
      _ = c (eM i) * p j := by simp only [sSorted, Function.comp_apply, s, div_inv_eq_mul, mul_comm]
      _ ≤ c (eM i) * work w a (eM i) := mul_le_mul_of_nonneg_left hw_le (hc (eM i)).le
      _ ≤ relatedMakespan w c a := cost_mul_work_le_relatedMakespan w c a (eM i)
  · intro i
    have hsum_eq : ∑ j : Fin (Fintype.card J), x j i * p j = work w a (eM i) := by
      simp only [x, p, Function.comp_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      refine Finset.sum_equiv eJ (fun j => by simp) (fun j _ => rfl)
    rw [hsum_eq]
    calc work w a (eM i) / sSorted i
      _ = c (eM i) * work w a (eM i) := by
          simp only [sSorted, Function.comp_apply, s, div_inv_eq_mul, mul_comm]
      _ ≤ relatedMakespan w c a := cost_mul_work_le_relatedMakespan w c a (eM i)

end LowerBound

/-! ### Interval-Overlap Telescoping Helper and Fractional Allocation (Def. 12.4, Lem. 12.5–12.6) -/

section FractionalAllocation

variable {m n : ℕ}

/-- Length of the intersection of `[a, b]` and `[c, d]`, i.e., `max 0 (min b d - max a c)`. -/
private def intervalOverlap (a b c d : ℝ) : ℝ :=
  max 0 (min b d - max a c)

private theorem intervalOverlap_nonneg (a b c d : ℝ) : 0 ≤ intervalOverlap a b c d :=
  le_max_left 0 _

private theorem intervalOverlap_eq_zero_of_ge {a b c d : ℝ} (hba : b ≤ a) :
    intervalOverlap a b c d = 0 :=
  max_eq_left (sub_nonpos.mpr ((min_le_left b d).trans (hba.trans (le_max_left a c))))

private theorem intervalOverlap_eq_clamp_sub {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    intervalOverlap a b c d = min b (max a d) - min b (max a c) := by
  unfold intervalOverlap
  by_cases h1 : min b d ≤ max a c
  · rw [max_eq_left (sub_nonpos.mpr h1)]
    rcases le_total b d with hbd | hdb
    · rw [min_eq_left hbd] at h1
      rw [min_eq_left (hbd.trans (le_max_right a d)), min_eq_left h1, sub_self]
    · rw [min_eq_right hdb] at h1
      have hmax : max a d = max a c := by
        rcases max_cases a c with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h, max_eq_left (by linarith)]
        · rw [show d = c by linarith]
      rw [hmax, sub_self]
  · push Not at h1
    have hca : c ≤ b := (le_max_right a c).trans_lt h1 |>.le.trans (min_le_left b d)
    have had : a ≤ d := (le_max_left a c).trans_lt h1 |>.le.trans (min_le_right b d)
    rw [max_eq_right (sub_nonneg.mpr h1.le), max_eq_right had, min_eq_right (max_le hab hca)]

private theorem sum_intervalOverlap_fin {k : ℕ} (L R : ℝ) (f : Fin k → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i : Fin k, intervalOverlap L R (∑ r : Fin k with r < i, f r)
        (∑ r : Fin k with r ≤ i, f r) =
      intervalOverlap L R 0 (∑ r : Fin k, f r) := by
  rcases le_total L R with hLR | hRL
  · let F (m : ℕ) : ℝ := min R (max L (∑ r : Fin k with r.val < m, f r))
    have hterm (i : Fin k) :
        intervalOverlap L R (∑ r : Fin k with r < i, f r) (∑ r : Fin k with r ≤ i, f r) =
          F (i.val + 1) - F i.val := by
      have hlt_eq : (∑ r : Fin k with r < i, f r) = ∑ r : Fin k with r.val < i.val, f r := rfl
      have hle_eq : (∑ r : Fin k with r ≤ i, f r) = ∑ r : Fin k with r.val < i.val + 1, f r :=
        Finset.sum_congr (by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Nat.lt_succ_iff.symm) fun _ _ => rfl
      rw [hlt_eq, hle_eq, intervalOverlap_eq_clamp_sub hLR
        (Finset.sum_le_sum_of_subset_of_nonneg
          (fun r hr => Finset.mem_filter.mpr
            ⟨Finset.mem_univ r, Nat.lt_succ_of_lt (Finset.mem_filter.mp hr).2⟩)
          fun r _ _ => hf r)]
    have hFk : F k = min R (max L (∑ r : Fin k, f r)) := by
      have hfilt : (Finset.univ.filter fun r : Fin k => r.val < k) = Finset.univ := by
        ext r
        simp
      simp only [F, hfilt]
    rw [Finset.sum_congr rfl fun i _ => hterm i,
      Fin.sum_univ_eq_sum_range (fun j => F (j + 1) - F j),
      Finset.sum_range_sub F k, hFk, show F 0 = min R (max L 0) by simp [F],
      intervalOverlap_eq_clamp_sub hLR (Finset.sum_nonneg fun r _ => hf r)]
  · simp [intervalOverlap_eq_zero_of_ge hRL]

/-- Work of sorted job `j` fractionally assigned to sorted machine `i` ([Lavi2007], Definition
12.4, p. 306): the overlap length of job `j`'s interval `[jobBefore p j, jobPrefix p j]` with
machine `i`'s capacity interval `[T_LB * speedBefore s i, T_LB * speedPrefix s i]`. -/
@[expose] noncomputable def fracJobWork [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ)
    (j : Fin n) (i : Fin m) : ℝ :=
  let T := makespanLB p s
  max 0 (min (jobPrefix p j) (T * speedPrefix s i) - max (jobBefore p j) (T * speedBefore s i))

theorem fracJobWork_nonneg [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ) (j : Fin n) (i : Fin m) :
    0 ≤ fracJobWork p s j i :=
  intervalOverlap_nonneg _ _ _ _

/-- Fractional work of sorted job `j` on any single machine cannot exceed `p j`. -/
theorem fracJobWork_le [NeZero m] {p : Fin n → ℝ} {j : Fin n} (hpj : 0 ≤ p j)
    (s : Fin m → ℝ) (i : Fin m) : fracJobWork p s j i ≤ p j := by
  simp only [fracJobWork]
  have h1 := jobPrefix_eq_jobBefore_add p j
  have h2 := min_le_left (jobPrefix p j) (makespanLB p s * speedPrefix s i)
  have h3 := le_max_left (jobBefore p j) (makespanLB p s * speedBefore s i)
  exact max_le hpj (by linarith)

/-- Positive work of sorted job `j` on sorted machine `i` means their intervals cross: the job
starts before the machine's capacity ends and ends after it starts. -/
private theorem lt_of_fracJobWork_pos [NeZero m] {p : Fin n → ℝ} {s : Fin m → ℝ} {j : Fin n}
    {i : Fin m} (h : 0 < fracJobWork p s j i) :
    jobBefore p j < makespanLB p s * speedPrefix s i ∧
      makespanLB p s * speedBefore s i < jobPrefix p j := by
  simp only [fracJobWork, lt_max_iff, lt_self_iff_false, false_or, sub_pos,
    max_lt_iff, lt_min_iff] at h
  exact ⟨h.2.1, h.1.2⟩

/-- Closed-form total fractional load of sorted machine `i` ([Lavi2007], Definition 12.4, p. 306):
`min (T_LB * s i) (max 0 (P - T_LB * speedBefore s i))`. -/
@[expose] noncomputable def fracLoadSorted [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ)
    (i : Fin m) : ℝ :=
  let T := makespanLB p s
  let P := ∑ j : Fin n, p j
  min (T * s i) (max 0 (P - T * speedBefore s i))

/-- Sum of `fracJobWork` over all jobs equals the closed-form `fracLoadSorted`. -/
theorem sum_fracJobWork_jobs [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (i : Fin m) :
    ∑ j : Fin n, fracJobWork p s j i = fracLoadSorted p s i := by
  set T := makespanLB p s
  have hT : 0 ≤ T := makespanLB_nonneg hp hs
  have hsymm : ∀ a b c d : ℝ, intervalOverlap a b c d = intervalOverlap c d a b := fun a b c d => by
    simp only [intervalOverlap, min_comm, max_comm]
  have hrew : ∑ j : Fin n, fracJobWork p s j i =
      ∑ j : Fin n, intervalOverlap (T * speedBefore s i) (T * speedPrefix s i)
        (∑ k : Fin n with k < j, p k) (∑ k : Fin n with k ≤ j, p k) :=
    Finset.sum_congr rfl fun j _ => hsymm _ _ _ _
  rw [hrew, sum_intervalOverlap_fin _ _ p hp]
  simp only [intervalOverlap, fracLoadSorted, T]
  have hC : 0 ≤ T * speedBefore s i := mul_nonneg hT (speedBefore_nonneg hs i)
  have hCD : T * speedPrefix s i = T * speedBefore s i + T * s i := by
    rw [speedPrefix_eq_speedBefore_add, mul_add]
  rw [max_eq_left hC, hCD]
  set C := T * speedBefore s i
  set cap := T * s i
  set P := ∑ j : Fin n, p j
  have hcap : 0 ≤ cap := mul_nonneg hT (hs i).le
  rcases le_total P C with hPC | hCP
  · have h1 : min (C + cap) P = P := min_eq_right (hPC.trans (by linarith))
    rw [h1, max_eq_left (sub_nonpos.mpr hPC), min_eq_right hcap]
  · rw [max_eq_right (sub_nonneg.mpr hCP)]
    rcases le_total P (C + cap) with hle | hge
    · rw [min_eq_right hle, max_eq_right (sub_nonneg.mpr hCP), min_eq_right (by linarith)]
    · rw [min_eq_left hge, show C + cap - C = cap by ring, max_eq_right hcap,
        min_eq_left (by linarith)]

private theorem exists_jobLB_minimizer [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ) (j : Fin n) :
    ∃ i : Fin m, p j / s i ≤ makespanLB p s ∧ jobPrefix p j / speedPrefix s i ≤ makespanLB p s := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun k : Fin m => max (p j / s k) (jobPrefix p j / speedPrefix s k))
  have hle : max (p j / s i) (jobPrefix p j / speedPrefix s i) ≤ makespanLB p s :=
    hi.symm.trans_le (jobLB_le_makespanLB p s j)
  exact ⟨i, (le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩

/-- **Lemma 12.5 (part 1: total capacity suffices)** ([Lavi2007], §12.2.1, p. 307):
there is enough space to fractionally assign all jobs: `∑ j, p j ≤ T_LB * ∑ i, s i`, and every
job `j` is completely assigned (`∑ i, fracJobWork p s j i = p j`). -/
theorem sum_jobs_le_makespanLB_mul_sum_speeds [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) :
    ∑ j : Fin n, p j ≤ makespanLB p s * ∑ i : Fin m, s i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact mul_nonneg (makespanLB_nonneg hp hs) (Finset.sum_nonneg fun i _ => (hs i).le)
  · have : NeZero n := ⟨hn.ne'⟩
    let jLast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    obtain ⟨i, _, hi⟩ := exists_jobLB_minimizer p s jLast
    have hpref : jobPrefix p jLast ≤ makespanLB p s * speedPrefix s i :=
      (div_le_iff₀ (speedPrefix_pos hs i)).mp hi
    rw [jobPrefix_last] at hpref
    refine hpref.trans (mul_le_mul_of_nonneg_left ?_ (makespanLB_nonneg hp hs))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun l _ _ => (hs l).le

/-- **Lemma 12.5 (part 1, per-job completeness)** ([Lavi2007], §12.2.1, p. 307):
for every sorted job `j`, the fractional work assigned across machines sums to `p j`. -/
theorem sum_fracJobWork_eq [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (j : Fin n) :
    ∑ i : Fin m, fracJobWork p s j i = p j := by
  set T := makespanLB p s
  have hT : 0 ≤ T := makespanLB_nonneg hp hs
  have hrew : ∑ i : Fin m, fracJobWork p s j i =
      ∑ i : Fin m, intervalOverlap (jobBefore p j) (jobPrefix p j)
        (∑ l : Fin m with l < i, T * s l) (∑ l : Fin m with l ≤ i, T * s l) :=
    Finset.sum_congr rfl fun i _ => by
      simp only [fracJobWork, intervalOverlap, speedBefore, speedPrefix, Finset.mul_sum, T]
  rw [hrew, sum_intervalOverlap_fin _ _ (fun l => T * s l) (fun l => mul_nonneg hT (hs l).le)]
  simp only [intervalOverlap, ← Finset.mul_sum]
  have hA0 : 0 ≤ jobBefore p j := jobBefore_nonneg hp j
  have hB_le : jobPrefix p j ≤ T * ∑ l : Fin m, s l :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => hp k).trans
      (sum_jobs_le_makespanLB_mul_sum_speeds hp hs)
  rw [min_eq_left hB_le, max_eq_left hA0, jobPrefix_eq_jobBefore_add, add_sub_cancel_left,
    max_eq_right (hp j)]

/-- **Lemma 12.5 (part 2: per-job makespan feasibility)** ([Lavi2007], §12.2.1, p. 307):
if sorted job `j` receives positive fractional work on sorted machine `i`, then
`p j / s i ≤ makespanLB p s`. -/
theorem job_div_speed_le_makespanLB_of_fracJobWork_pos [NeZero m] {p : Fin n → ℝ}
    (hp : ∀ j, 0 ≤ p j) {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (hs_anti : Antitone s)
    {j : Fin n} {i : Fin m} (hpos : 0 < fracJobWork p s j i) :
    p j / s i ≤ makespanLB p s := by
  set T := makespanLB p s
  have hT : 0 ≤ T := makespanLB_nonneg hp hs
  obtain ⟨ij, hij_p, hij_pref⟩ := exists_jobLB_minimizer p s j
  have hC_lt_B : T * speedBefore s i < jobPrefix p j := (lt_of_fracJobWork_pos hpos).2
  have hB_le : jobPrefix p j ≤ T * speedPrefix s ij :=
    (div_le_iff₀ (speedPrefix_pos hs ij)).mp hij_pref
  have hi_le : i ≤ ij := by
    by_contra hgt
    have hlt : ij < i := not_le.mp hgt
    have h1 : T * speedPrefix s ij ≤ T * speedBefore s i :=
      mul_le_mul_of_nonneg_left (speedBefore_le_speedPrefix_of_lt hs hlt) hT
    linarith
  exact (div_le_div_of_nonneg_left (hp j) (hs ij) (hs_anti hi_le)).trans hij_p

/-- Each job receives positive fractional work on at most two consecutive sorted machines:
if `fracJobWork p s j i₁ > 0` and `fracJobWork p s j i₂ > 0`, then `i₂.val ≤ i₁.val + 1`. -/
theorem fracJobWork_support_adjacent [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (hs_anti : Antitone s)
    {j : Fin n} {i₁ i₂ : Fin m} (h₁ : 0 < fracJobWork p s j i₁)
    (h₂ : 0 < fracJobWork p s j i₂) :
    i₂.val ≤ i₁.val + 1 := by
  by_contra hgt
  push Not at hgt
  set T := makespanLB p s
  have hT : 0 ≤ T := makespanLB_nonneg hp hs
  have hA_lt_D1 : jobBefore p j < T * speedPrefix s i₁ := (lt_of_fracJobWork_pos h₁).1
  have hC2_lt_B : T * speedBefore s i₂ < jobPrefix p j := (lt_of_fracJobWork_pos h₂).2
  let iMid : Fin m := ⟨i₁.val + 1, by omega⟩
  have h1mid : i₁ < iMid := by simp [iMid, Fin.lt_def]
  have hmid2 : iMid < i₂ := by simp [iMid, Fin.lt_def]; omega
  have hD1_le_Cmid : speedPrefix s i₁ ≤ speedBefore s iMid :=
    speedBefore_le_speedPrefix_of_lt hs h1mid
  have hDmid_le_C2 : speedPrefix s iMid ≤ speedBefore s i₂ :=
    speedBefore_le_speedPrefix_of_lt hs hmid2
  have hp_le_mid : p j ≤ T * s iMid := by
    have hdiv2 : p j / s i₂ ≤ T := job_div_speed_le_makespanLB_of_fracJobWork_pos hp hs hs_anti h₂
    have hdivM : p j / s iMid ≤ T :=
      (div_le_div_of_nonneg_left (hp j) (hs i₂) (hs_anti hmid2.le)).trans hdiv2
    exact (div_le_iff₀ (hs iMid)).mp hdivM
  have hchain : T * speedPrefix s i₁ + T * s iMid ≤ T * speedBefore s i₂ := by
    calc T * speedPrefix s i₁ + T * s iMid
      _ ≤ T * speedBefore s iMid + T * s iMid :=
          add_le_add_left (mul_le_mul_of_nonneg_left hD1_le_Cmid hT) _
      _ = T * speedPrefix s iMid := by rw [speedPrefix_eq_speedBefore_add, mul_add]
      _ ≤ T * speedBefore s i₂ := mul_le_mul_of_nonneg_left hDmid_le_C2 hT
  rw [jobPrefix_eq_jobBefore_add] at hC2_lt_B
  linarith

/-- Fractional work assigned to unsorted machine `i : M` on unit-cost profile `c : M → ℝ`
([Lavi2007], Definition 12.4, p. 306). -/
@[expose] noncomputable def fracWork {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] (w : J → ℝ) (c : M → ℝ) (i : M) : ℝ :=
  haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  let s : M → ℝ := fun k => (c k)⁻¹
  let eM := descOrderEquiv s
  fracLoadSorted (w ∘ descOrderEquiv w) (s ∘ eM) (eM.symm i)

theorem fracWork_nonneg {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {c : M → ℝ}
    (hc : c ∈ posCosts) (i : M) : 0 ≤ fracWork w c i := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  simp only [fracWork, fracLoadSorted]
  have hs : ∀ k : Fin (Fintype.card M),
      0 < (c (descOrderEquiv (fun r => (c r)⁻¹) k))⁻¹ := fun k => inv_pos.mpr (hc _)
  exact le_min (mul_nonneg (makespanLB_nonneg (fun j => hw _) hs) (hs _).le) (le_max_left 0 _)

/-- Reducing `IsAntitoneWork` in positive unit costs `c` to monotonicity in positive speeds
`s = fun k => (c k)⁻¹` under lowering a single machine's speed. -/
private theorem isAntitoneWork_of_inv_mono {M : Type*} [DecidableEq M]
    {g : (M → ℝ) → M → ℝ}
    (hmono : ∀ ⦃s : M → ℝ⦄, (∀ m, 0 < s m) → ∀ (i : M) {x : ℝ}, 0 < x → x < s i →
      g (Function.update s i x) i ≤ g s i) :
    IsAntitoneWork (fun c => g fun k => (c k)⁻¹) := by
  intro c hc i a ha b hb hab
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  set ca := Function.update c i a
  set cb := Function.update c i b
  have hca : ca ∈ posCosts := update_mem_posCosts hc i ha
  have hcb : cb ∈ posCosts := update_mem_posCosts hc i hb
  set sa : M → ℝ := fun k => (ca k)⁻¹
  set sb : M → ℝ := fun k => (cb k)⁻¹
  have hsa : ∀ k, 0 < sa k := fun k => inv_pos.mpr (hca k)
  have hsb_eq : sb = Function.update sa i b⁻¹ := funext fun k => by
    rcases eq_or_ne k i with rfl | hne
    · simp [sa, sb, cb]
    · simp [sa, sb, ca, cb, Function.update_of_ne hne]
  have hlt_s : b⁻¹ < sa i := by
    simpa only [sa, ca, Function.update_self] using inv_strictAnti₀ ha hlt
  simpa only [sb, cb, sa, ca, hsb_eq] using hmono hsa i (inv_pos.mpr hb) hlt_s

private theorem makespanLB_le_div_of_mul_le {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] {p : Fin (Fintype.card J) → ℝ} (hp : ∀ j, 0 ≤ p j) {f g : M → ℝ}
    (hf : ∀ m, 0 < f m) {γ : ℝ} (hγ : 0 < γ) (hfg : ∀ m, γ * f m ≤ g m) :
    haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
    makespanLB p (g ∘ descOrderEquiv g) ≤ makespanLB p (f ∘ descOrderEquiv f) / γ := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  rw [← makespanLB_const_mul p (f ∘ descOrderEquiv f) hγ]
  refine makespanLB_anti_of_le hp (fun k => mul_pos hγ (hf (descOrderEquiv f k))) fun k => ?_
  simpa only [Function.comp_apply, descOrderEquiv_const_mul f hγ] using
    descOrderEquiv_mono_of_le hfg k

/-- **Lemma 12.6** ([Lavi2007], §12.2.1, p. 307, correcting the printed speed-direction typo):
the fractional load `fracWork w` is antitone in each machine's unit cost `c i` (equivalently,
monotone nondecreasing in its speed `s i = 1 / c i`). -/
theorem fracWork_isAntitoneWork {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    IsAntitoneWork (fracWork (M := M) (J := J) w) := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  refine isAntitoneWork_of_inv_mono (g := fun s i =>
    fracLoadSorted (w ∘ descOrderEquiv w) (s ∘ descOrderEquiv s) ((descOrderEquiv s).symm i))
    fun sa hsa i x hx hlt_s => ?_
  set sb := Function.update sa i x
  have hsb : ∀ k, 0 < sb k := fun k => by
    rcases eq_or_ne k i with rfl | hne
    · simpa [sb] using hx
    · simpa [sb, Function.update_of_ne hne] using hsa k
  have hsb_le_sa : ∀ k, sb k ≤ sa k := fun k => by
    rcases eq_or_ne k i with rfl | hne
    · simpa [sb] using hlt_s.le
    · simp [sb, Function.update_of_ne hne]
  set α : ℝ := x / sa i
  have hα_pos : 0 < α := div_pos hx (hsa i)
  have hα_lt_one : α < 1 := (div_lt_one (hsa i)).mpr hlt_s
  have hα_mul : ∀ k, α * sa k ≤ sb k := fun k => by
    rcases eq_or_ne k i with rfl | hne
    · simp only [sb, Function.update_self, α, div_mul_cancel₀ _ (hsa k).ne']
      exact le_rfl
    · simp only [sb, Function.update_of_ne hne]
      exact mul_le_of_le_one_left (hsa k).le hα_lt_one.le
  set p := w ∘ descOrderEquiv w
  have hp : ∀ j, 0 ≤ p j := fun j => hw _
  set ea := descOrderEquiv sa
  set eb := descOrderEquiv sb
  set Ta := makespanLB p (sa ∘ ea)
  set Tb := makespanLB p (sb ∘ eb)
  have hTa_le_Tb : Ta ≤ Tb :=
    makespanLB_anti_of_le hp (fun k => hsb (eb k)) (descOrderEquiv_mono_of_le hsb_le_sa)
  have hTb_le : Tb ≤ Ta / α := makespanLB_le_div_of_mul_le hp hsa hα_pos hα_mul
  obtain ⟨hpref_eq, hrank_le⟩ := descOrderEquiv_update_prefix_eq hlt_s
  have hcap_le : Tb * (sb ∘ eb) (eb.symm i) ≤ Ta * (sa ∘ ea) (ea.symm i) := by
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    have hsbi : sb i = α * sa i := by
      simp only [sb, Function.update_self, α, div_mul_cancel₀ _ (hsa i).ne']
    rw [hsbi]
    calc Tb * (α * sa i)
      _ ≤ (Ta / α) * (α * sa i) := mul_le_mul_of_nonneg_right hTb_le (mul_pos hα_pos (hsa i)).le
      _ = Ta * sa i := by field_simp [hα_pos.ne']
  have hbefore_le : Ta * speedBefore (sa ∘ ea) (ea.symm i) ≤
      Tb * speedBefore (sb ∘ eb) (eb.symm i) := by
    have hsum_le : speedBefore (sa ∘ ea) (ea.symm i) ≤ speedBefore (sb ∘ eb) (eb.symm i) := by
      simp only [speedBefore]
      calc ∑ l : Fin (Fintype.card M) with l < ea.symm i, (sa ∘ ea) l
        _ = ∑ l : Fin (Fintype.card M) with l < ea.symm i, (sb ∘ eb) l := by
            refine Finset.sum_congr rfl fun l hl => ?_
            have hlt_l : l < ea.symm i := (Finset.mem_filter.mp hl).2
            have hne_i : descOrderEquiv sa l ≠ i :=
              fun h => hlt_l.ne (by rw [← h, ea.symm_apply_apply])
            simp only [Function.comp_apply, ea, eb, sb, hpref_eq l hlt_l,
              Function.update_of_ne hne_i]
        _ ≤ ∑ l : Fin (Fintype.card M) with l < eb.symm i, (sb ∘ eb) l :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun l hl => Finset.mem_filter.mpr
                ⟨Finset.mem_univ l, lt_of_lt_of_le (Finset.mem_filter.mp hl).2 hrank_le⟩)
              (fun l _ _ => (hsb (eb l)).le)
    calc Ta * speedBefore (sa ∘ ea) (ea.symm i)
      _ ≤ Tb * speedBefore (sa ∘ ea) (ea.symm i) :=
          mul_le_mul_of_nonneg_right hTa_le_Tb (speedBefore_nonneg (fun k => hsa (ea k)) _)
      _ ≤ Tb * speedBefore (sb ∘ eb) (eb.symm i) :=
          mul_le_mul_of_nonneg_left hsum_le (makespanLB_nonneg hp (fun k => hsb (eb k)))
  simp only [fracLoadSorted]
  exact min_le_min hcap_le (max_le_max_left 0 (sub_le_sub_left hbefore_le _))

private theorem eq_zero_or_exists_max_pos {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) :
    (∀ j, p j = 0) ∨ ∃ jStar : Fin n, 0 < p jStar ∧ ∑ j : Fin n, p j = jobPrefix p jStar := by
  let posJobs : Finset (Fin n) := Finset.univ.filter fun j => 0 < p j
  by_cases hne : posJobs.Nonempty
  · right
    let jStar : Fin n := posJobs.max' hne
    refine ⟨jStar, (Finset.mem_filter.mp (posJobs.max'_mem hne)).2, ?_⟩
    rw [jobPrefix]
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro j _ hj
    have hgt : jStar < j := not_le.mp fun hle =>
      hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩)
    by_contra hne0
    have hmem : j ∈ posJobs := Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hp j).lt_of_ne' hne0⟩
    exact (lt_of_lt_of_le hgt (posJobs.le_max' j hmem)).ne rfl
  · left
    intro j
    exact le_antisymm
      (not_lt.mp fun hpos => hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩⟩) (hp j)

/-- If machine `i` is strictly slowest under speed vector `v` and `jobLB` at `jStar` is strictly
smaller than `p jStar / v i`, then `jStar`'s minimizer precedes `i` and total weight fits before
machine `i`. -/
private theorem sum_jobs_le_makespanLB_mul_speedBefore_of_strict_slowest
    {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M] [Fintype J]
    {p : Fin (Fintype.card J) → ℝ} (hp : ∀ j, 0 ≤ p j)
    {jStar : Fin (Fintype.card J)} (hP_eq : ∑ j, p j = jobPrefix p jStar)
    {v : M → ℝ} (hv : ∀ m, 0 < v m) {i : M} (hi_slow : ∀ r, r ≠ i → v i < v r)
    {T0 : ℝ} (hjobLB : jobLB p (v ∘ descOrderEquiv v) jStar ≤ T0) (hT0_lt : T0 < p jStar / v i) :
    haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
    ∑ j, p j ≤ makespanLB p (v ∘ descOrderEquiv v) *
      speedBefore (v ∘ descOrderEquiv v) ((descOrderEquiv v).symm i) := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  set ev := descOrderEquiv v
  have hrank_last : ∀ r : Fin (Fintype.card M), r ≠ ev.symm i → r < ev.symm i := fun r hr => by
    have hne_i : ev r ≠ i := fun h => hr (by rw [← h, ev.symm_apply_apply])
    have hle : r ≤ ev.symm i := by
      rw [le_iff_descRel v r (ev.symm i), Equiv.apply_symm_apply]
      exact Or.inl (hi_slow (ev r) hne_i)
    exact hle.lt_of_ne hr
  obtain ⟨rMin, -, hrMin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun r : Fin (Fintype.card M) =>
      max (p jStar / (v ∘ ev) r) (jobPrefix p jStar / speedPrefix (v ∘ ev) r))
  have hrMin_le_T0 :
      max (p jStar / (v ∘ ev) rMin) (jobPrefix p jStar / speedPrefix (v ∘ ev) rMin) ≤ T0 :=
    hrMin.symm.trans_le hjobLB
  have hrMin_ne : rMin ≠ ev.symm i := by
    intro heq
    have h1 : p jStar / v i ≤ T0 := by
      simpa only [heq, Function.comp_apply, Equiv.apply_symm_apply] using
        (le_max_left _ _).trans hrMin_le_T0
    linarith
  have hrMin_lt : rMin < ev.symm i := hrank_last rMin hrMin_ne
  have h1 : jobPrefix p jStar / speedPrefix (v ∘ ev) rMin ≤ makespanLB p (v ∘ ev) :=
    (le_max_right _ _).trans (hrMin.symm.trans_le (jobLB_le_makespanLB p (v ∘ ev) jStar))
  have h2 : ∑ j, p j ≤ makespanLB p (v ∘ ev) * speedPrefix (v ∘ ev) rMin := by
    rw [hP_eq]
    exact (div_le_iff₀ (speedPrefix_pos (fun r => hv (ev r)) rMin)).mp h1
  exact h2.trans (mul_le_mul_of_nonneg_left
    (speedBefore_le_speedPrefix_of_lt (fun r => hv (ev r)) hrMin_lt)
    (makespanLB_nonneg hp fun r => hv (ev r)))

/-- Threshold cost above which machine `i` receives zero load under any virtual speed vector `v`
with `v i ≤ x⁻¹` and `α * (c r)⁻¹ ≤ v r` for `r ≠ i`. -/
private noncomputable def largeCostThreshold {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]
    (p : Fin (Fintype.card J) → ℝ) (jStar : Fin (Fintype.card J)) (c : M → ℝ) (k₀ : M)
    (α : ℝ) : ℝ :=
  let cMax := Finset.univ.sup' Finset.univ_nonempty c
  max (α⁻¹ * cMax) (max (p jStar * (α⁻¹ * cMax)) ((∑ j, p j) * (α⁻¹ * c k₀)) / p jStar)

/-- Shared large-cost threshold bound for both `fracWork` (`α = 1`) and `aasWork` (`α = 2 / 5`):
once `x > largeCostThreshold p jStar c k₀ α`, any positive virtual speed vector `v` with
`v i ≤ x⁻¹` and `α * (c r)⁻¹ ≤ v r` (`r ≠ i`) places all job weight before `i`. -/
private theorem sum_jobs_le_makespanLB_mul_speedBefore_of_large_cost {M J : Type*} [Fintype M]
    [LinearOrder M] [Nonempty M] [Fintype J] {p : Fin (Fintype.card J) → ℝ} (hp : ∀ j, 0 ≤ p j)
    {jStar : Fin (Fintype.card J)} (hjStar_pos : 0 < p jStar)
    (hP_eq : ∑ j, p j = jobPrefix p jStar) {c : M → ℝ} (hc : c ∈ posCosts) {i k₀ : M}
    (hk₀ : k₀ ≠ i) {α : ℝ} (hα : 0 < α) {x : ℝ}
    (hx : largeCostThreshold p jStar c k₀ α < x)
    {v : M → ℝ} (hv : ∀ m, 0 < v m) (hvi : v i ≤ x⁻¹)
    (hvr : ∀ r, r ≠ i → α * (c r)⁻¹ ≤ v r) :
    haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
    ∑ j, p j ≤ makespanLB p (v ∘ descOrderEquiv v) *
      speedBefore (v ∘ descOrderEquiv v) ((descOrderEquiv v).symm i) := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  set cMax := Finset.univ.sup' Finset.univ_nonempty c
  set P := ∑ j, p j
  set T0 := max (p jStar * (α⁻¹ * cMax)) (P * (α⁻¹ * c k₀))
  have hx_cMax : α⁻¹ * cMax < x := (le_max_left _ _).trans_lt hx
  have hx_T0 : T0 < p jStar * x := by
    have := (div_lt_iff₀ hjStar_pos).mp ((le_max_right _ _).trans_lt hx)
    linarith
  have hv_lt : ∀ r, r ≠ i → v i < v r := fun r hr => by
    have hcr : α⁻¹ * c r < x :=
      (mul_le_mul_of_nonneg_left (Finset.le_sup' c (Finset.mem_univ r))
        (inv_pos.mpr hα).le).trans_lt hx_cMax
    have hinv : x⁻¹ < α * (c r)⁻¹ := by
      simpa only [mul_inv, inv_inv] using inv_strictAnti₀ (mul_pos (inv_pos.mpr hα) (hc r)) hcr
    exact (hvi.trans_lt hinv).trans_le (hvr r hr)
  set ev := descOrderEquiv v
  have hjobLB : jobLB p (v ∘ ev) jStar ≤ T0 := by
    let rk := ev.symm k₀
    have hvk : α * (c k₀)⁻¹ ≤ v k₀ := hvr k₀ hk₀
    have hpos_vk : 0 < α * (c k₀)⁻¹ := mul_pos hα (inv_pos.mpr (hc k₀))
    have hdiv_eq (a : ℝ) : a / (α * (c k₀)⁻¹) = a * (α⁻¹ * c k₀) := by
      field_simp [hα.ne', (hc k₀).ne']
    refine (Finset.inf'_le _ (Finset.mem_univ rk)).trans (max_le ?_ ?_)
    · have h1 := (div_le_div_of_nonneg_left hjStar_pos.le hpos_vk hvk).trans_eq (hdiv_eq _)
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Finset.le_sup' c (Finset.mem_univ k₀)) (inv_pos.mpr hα).le)
        hjStar_pos.le
      simpa only [Function.comp_apply, Equiv.apply_symm_apply, rk] using
        (h1.trans h2).trans (le_max_left _ _)
    · have hsp_ge : α * (c k₀)⁻¹ ≤ speedPrefix (v ∘ ev) rk := by
        rw [speedPrefix]
        have hmem : rk ∈ Finset.univ.filter fun l : Fin (Fintype.card M) => l ≤ rk :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ rk, le_rfl⟩
        exact hvk.trans (by
          simpa only [Function.comp_apply, Equiv.apply_symm_apply, rk] using
            Finset.single_le_sum (fun l _ => (hv (ev l)).le) hmem)
      rw [← hP_eq]
      exact ((div_le_div_of_nonneg_left (Finset.sum_nonneg fun j _ => hp j) hpos_vk hsp_ge).trans_eq
        (hdiv_eq P)).trans (le_max_right _ _)
  have hT0_lt : T0 < p jStar / v i :=
    hx_T0.trans_le (by
      rw [← div_inv_eq_mul]
      exact div_le_div_of_nonneg_left hjStar_pos.le (hv i) hvi)
  exact sum_jobs_le_makespanLB_mul_speedBefore_of_strict_slowest hp hP_eq hv hv_lt hjobLB hT0_lt

/-- With at least two machines (`[Nontrivial M]`), `fracWork w` assigns zero load to machine `i`
whenever `c i` is sufficiently large. -/
theorem fracWork_eq_zero_of_large_cost {M J : Type*} [Fintype M] [LinearOrder M] [Nontrivial M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {c : M → ℝ}
    (hc : c ∈ posCosts) (i : M) :
    ∃ C : ℝ, ∀ x : ℝ, C < x → fracWork w (Function.update c i x) i = 0 := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨k₀, hk₀⟩ := exists_ne i
  set p := w ∘ descOrderEquiv w
  have hp : ∀ j, 0 ≤ p j := fun j => hw _
  rcases eq_zero_or_exists_max_pos hp with hp0 | ⟨jStar, hjStar_pos, hP_eq⟩
  · refine ⟨0, fun x hx => ?_⟩
    set sx : M → ℝ := fun r => (Function.update c i x r)⁻¹
    have hsx : ∀ r, 0 < sx r := fun r => inv_pos.mpr (update_mem_posCosts hc i hx r)
    have hP0 : ∑ j : Fin (Fintype.card J), p j = 0 := Finset.sum_eq_zero fun j _ => hp0 j
    have hT0 : makespanLB p (sx ∘ descOrderEquiv sx) = 0 := by
      refine le_antisymm ?_ (makespanLB_nonneg hp fun r => hsx (descOrderEquiv sx r))
      simp only [makespanLB]
      split_ifs with hneJ
      · refine Finset.sup'_le _ _ fun j _ => (Finset.inf'_le _
          (Finset.mem_univ ⟨0, Fintype.card_pos⟩)).trans ?_
        simp [jobPrefix, hp0]
      · exact le_rfl
    change fracLoadSorted p (sx ∘ descOrderEquiv sx) ((descOrderEquiv sx).symm i) = 0
    simp [fracLoadSorted, hP0, hT0]
  · refine ⟨largeCostThreshold p jStar c k₀ 1, fun x hx => ?_⟩
    have hcMax_pos : 0 < Finset.univ.sup' Finset.univ_nonempty c :=
      (hc i).trans_le (Finset.le_sup' c (Finset.mem_univ i))
    have hx_pos : 0 < x := by
      have h1 := (le_max_left _ _).trans_lt hx
      rw [inv_one, one_mul] at h1
      exact hcMax_pos.trans h1
    set sx : M → ℝ := fun r => (Function.update c i x r)⁻¹
    have hsx : ∀ r, 0 < sx r := fun r => inv_pos.mpr (update_mem_posCosts hc i hx_pos r)
    have hP_le := sum_jobs_le_makespanLB_mul_speedBefore_of_large_cost hp hjStar_pos hP_eq hc hk₀
      one_pos hx hsx (by simp [sx]) (fun r hr => by simp [sx, Function.update_of_ne hr])
    change fracLoadSorted p (sx ∘ descOrderEquiv sx) ((descOrderEquiv sx).symm i) = 0
    simp only [fracLoadSorted, max_eq_left (sub_nonpos.mpr hP_le)]
    exact min_eq_right (mul_nonneg (makespanLB_nonneg hp fun r => hsx (descOrderEquiv sx r))
      (hsx _).le)

/-- With at least two machines (`[Nontrivial M]`), `fracWork w` has an integrable tail on every
`(a, ∞)`. -/
theorem fracWork_hasIntegrableTail {M J : Type*} [Fintype M] [LinearOrder M] [Nontrivial M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    HasIntegrableTail (fracWork (M := M) (J := J) w) :=
  hasIntegrableTail_of_antitone_of_eventually_zero (fracWork_isAntitoneWork hw)
    fun _ hc i => fracWork_eq_zero_of_large_cost hw hc i

end FractionalAllocation

/-! ### Coupled Uniform-Threshold Randomized Rounding (Def. 12.7, Thm. 12.8) and Exercise 12.3 -/

section CoupledRounding

variable {m n : ℕ}

/-- The earliest sorted machine receiving positive fractional work from job `j` (or machine `0` if
`p j = 0` or no such machine exists). -/
@[expose] noncomputable def firstFracMachine [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ)
    (j : Fin n) : Fin m :=
  open Classical in
  if h : (Finset.univ.filter fun i : Fin m => 0 < fracJobWork p s j i).Nonempty then
    (Finset.univ.filter fun i : Fin m => 0 < fracJobWork p s j i).min' h
  else ⟨0, NeZero.pos m⟩

/-- When `0 < p j`, `firstFracMachine p s j` receives positive fractional work and precedes every
other sorted machine receiving positive fractional work from job `j`. -/
theorem firstFracMachine_spec [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) {j : Fin n} (hpj : 0 < p j) :
    0 < fracJobWork p s j (firstFracMachine p s j) ∧
      ∀ i : Fin m, 0 < fracJobWork p s j i → firstFracMachine p s j ≤ i := by
  classical
  have hne : (Finset.univ.filter fun i : Fin m => 0 < fracJobWork p s j i).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall0 : ∀ i : Fin m, fracJobWork p s j i = 0 := fun i => by
      have hnot : i ∉ Finset.univ.filter fun k : Fin m => 0 < fracJobWork p s j k := by
        rw [hempty]; exact Finset.notMem_empty i
      exact le_antisymm (not_lt.mp (by simpa using hnot)) (fracJobWork_nonneg p s j i)
    have hsum := sum_fracJobWork_eq hp hs j
    simp [hall0] at hsum
    linarith
  simp only [firstFracMachine, hne, ↓reduceDIte]
  exact ⟨(Finset.mem_filter.mp (Finset.min'_mem _ hne)).2,
    fun i hi => Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)⟩

/-- If sorted machine `i₀` is the earliest machine receiving positive fractional work from job `j`,
then `firstFracMachine p s j = i₀`. -/
theorem firstFracMachine_eq_of_pos [NeZero m] {p : Fin n → ℝ} {s : Fin m → ℝ} {j : Fin n}
    {i₀ : Fin m} (hpos : 0 < fracJobWork p s j i₀)
    (hprev : ∀ k : Fin m, k < i₀ → fracJobWork p s j k = 0) :
    firstFracMachine p s j = i₀ := by
  classical
  have hne : (Finset.univ.filter fun i : Fin m => 0 < fracJobWork p s j i).Nonempty :=
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hpos⟩⟩
  simp only [firstFracMachine, hne, ↓reduceDIte]
  refine le_antisymm
    (Finset.min'_le _ i₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hpos⟩)) ?_
  by_contra hlt
  have hk := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  rw [hprev _ (not_le.mp hlt)] at hk
  exact lt_irrefl 0 hk

/-- Fraction of job `j` placed on its first machine `firstFracMachine p s j` (`1` if `p j = 0`). -/
@[expose] noncomputable def firstFracRatio [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ)
    (j : Fin n) : ℝ :=
  if p j = 0 then 1 else fracJobWork p s j (firstFracMachine p s j) / p j

/-- Coupled threshold rounding on sorted jobs and machines ([Lavi2007], Definition 12.7, p. 307):
for threshold `α ∈ [0, 1]`, job `j` goes to `i₀ = firstFracMachine p s j` if `α ≤ firstFracRatio`,
and otherwise to `i₀ + 1` (which exists whenever `firstFracRatio < 1`). -/
@[expose] noncomputable def coupledRoundSorted [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ)
    (α : ℝ) (j : Fin n) : Fin m :=
  let i₀ := firstFracMachine p s j
  if α ≤ firstFracRatio p s j then i₀
  else if h : i₀.val + 1 < m then ⟨i₀.val + 1, h⟩ else i₀

private theorem fracJobWork_eq_zero_of_ne_pair [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (hs_anti : Antitone s) {j : Fin n} (hpj : 0 < p j)
    {i : Fin m} (h1 : i ≠ firstFracMachine p s j)
    (h2 : i.val ≠ (firstFracMachine p s j).val + 1) :
    fracJobWork p s j i = 0 := by
  by_contra hne0
  have hpos : 0 < fracJobWork p s j i := (fracJobWork_nonneg p s j i).lt_of_ne' hne0
  obtain ⟨hfirst_pos, hfirst_min⟩ := firstFracMachine_spec hp hs hpj
  have hle := hfirst_min i hpos
  have hadj := fracJobWork_support_adjacent hp hs hs_anti hfirst_pos hpos
  have hval_ne : i.val ≠ (firstFracMachine p s j).val := fun hv => h1 (Fin.ext hv)
  have hle_val : (firstFracMachine p s j).val ≤ i.val := hle
  omega

private theorem firstFracRatio_of_pos [NeZero m] {p : Fin n → ℝ} (s : Fin m → ℝ) {j : Fin n}
    (hpj : 0 < p j) :
    firstFracRatio p s j = fracJobWork p s j (firstFracMachine p s j) / p j := by
  simp only [firstFracRatio, hpj.ne', ↓reduceIte]

/-- For nonnegative job weights, `firstFracRatio p s j` lies in `(0, 1]`. -/
theorem firstFracRatio_mem_Ioc [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (j : Fin n) :
    0 < firstFracRatio p s j ∧ firstFracRatio p s j ≤ 1 := by
  rcases (hp j).eq_or_lt with h0 | hpj
  · simp [firstFracRatio, ← h0]
  · rw [firstFracRatio_of_pos s hpj]
    exact ⟨div_pos (firstFracMachine_spec hp hs hpj).1 hpj,
      (div_le_one hpj).mpr (fracJobWork_le (hp j) s _)⟩

/-- At threshold `α = 0` (`greedyRoundAlloc`), every job `j` is assigned to
`firstFracMachine p s j`. -/
theorem coupledRoundSorted_zero_eq_firstFracMachine [NeZero m] (p : Fin n → ℝ)
    (s : Fin m → ℝ) (j : Fin n) :
    coupledRoundSorted p s 0 j = firstFracMachine p s j := by
  have hratio : 0 ≤ firstFracRatio p s j := by
    rcases lt_trichotomy (p j) 0 with hneg | h0 | hpos
    · have hw0 : fracJobWork p s j (firstFracMachine p s j) = 0 := by
        have h1 := jobPrefix_eq_jobBefore_add p j
        have h2 := min_le_left (jobPrefix p j)
          (makespanLB p s * speedPrefix s (firstFracMachine p s j))
        have h3 := le_max_left (jobBefore p j)
          (makespanLB p s * speedBefore s (firstFracMachine p s j))
        have hle : fracJobWork p s j (firstFracMachine p s j) ≤ 0 := by
          simp only [fracJobWork]
          exact max_le le_rfl (by linarith)
        exact le_antisymm hle (fracJobWork_nonneg p s j (firstFracMachine p s j))
      simp only [firstFracRatio, hneg.ne, ↓reduceIte, hw0, zero_div, le_rfl]
    · simp [firstFracRatio, h0]
    · rw [firstFracRatio_of_pos s hpos]
      exact div_nonneg (fracJobWork_nonneg _ _ _ _) hpos.le
  simp only [coupledRoundSorted, hratio, ↓reduceIte]

/-- A job split between its first machine `i₀` and the next machine `i₁ = i₀ + 1` (which carries
the rest of the job) goes to `i₀` exactly when the threshold is at most the first fraction. -/
theorem coupledRoundSorted_eq_ite_of_split [NeZero m] {p : Fin n → ℝ}
    (hp : ∀ j, 0 ≤ p j) {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (hs_anti : Antitone s)
    {j : Fin n} (hsplit : fracJobWork p s j (firstFracMachine p s j) < p j) :
    ∃ i₁ : Fin m, i₁.val = (firstFracMachine p s j).val + 1 ∧
      fracJobWork p s j i₁ = p j - fracJobWork p s j (firstFracMachine p s j) ∧
      ∀ α, coupledRoundSorted p s α j =
        if α ≤ firstFracRatio p s j then firstFracMachine p s j else i₁ := by
  set i₀ := firstFracMachine p s j
  have hpj : 0 < p j := (fracJobWork_nonneg p s j i₀).trans_lt hsplit
  have hsum := sum_fracJobWork_eq hp hs j
  have hzero : ∀ i : Fin m, i ≠ i₀ → i.val ≠ i₀.val + 1 → fracJobWork p s j i = 0 :=
    fun i h1 h2 => fracJobWork_eq_zero_of_ne_pair hp hs hs_anti hpj h1 h2
  by_cases hlt_m : i₀.val + 1 < m
  · let i₁ : Fin m := ⟨i₀.val + 1, hlt_m⟩
    have hne : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₁])
    rw [← Finset.sum_subset (Finset.subset_univ {i₀, i₁}) fun i _ hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact hzero i hi.1 fun h => hi.2 (Fin.ext h), Finset.sum_pair hne] at hsum
    exact ⟨i₁, rfl, by linarith, fun α => by simp only [coupledRoundSorted, hlt_m, ↓reduceDIte,
      i₀, i₁]⟩
  · rw [Finset.sum_eq_single i₀ (fun i _ hi => hzero i hi (by have := i.isLt; omega))
      (by simp)] at hsum
    linarith

/-- Key ex-post bound of **Theorem 12.8** ([Lavi2007], pp. 307–308): for every threshold
`α ∈ [0, 1]` and every sorted machine `i`, the rounded work on `i` is at most
`2 * makespanLB p s * s i`. -/
theorem coupledRoundSorted_work_le [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (hs_anti : Antitone s)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (i : Fin m) :
    (∑ j : Fin n with coupledRoundSorted p s α j = i, p j) ≤ 2 * makespanLB p s * s i := by
  set T := makespanLB p s
  have hTs : 0 ≤ T * s i := mul_nonneg (makespanLB_nonneg hp hs) (hs i).le
  -- The jobs whose open interval `(jobBefore p j, jobPrefix p j)` contains `x`: at most one.
  let straddle (x : ℝ) : Finset (Fin n) :=
    Finset.univ.filter fun j => jobBefore p j < x ∧ x < jobPrefix p j
  have hstraddle : ∀ x, (straddle x).card ≤ 1 := fun x => by
    refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
    simp only [straddle, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    have hstep : ∀ a b : Fin n, a < b → jobPrefix p a ≤ jobBefore p b := fun a b hab =>
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk => Finset.mem_filter.mpr
          ⟨Finset.mem_univ k, lt_of_le_of_lt (Finset.mem_filter.mp hk).2 hab⟩)
        (fun k _ _ => hp k)
    rcases lt_trichotomy j₁ j₂ with h | h | h
    · linarith [hstep _ _ h]
    · exact h
    · linarith [hstep _ _ h]
  -- The rounding excess `p j - fracJobWork p s j i` of a job sent to `i` is below `α * T * s i`
  -- for a job moved up from `i - 1`, which straddles `T * speedBefore s i`, and below
  -- `(1 - α) * T * s i` for a job kept on `i` but split with `i + 1`, which straddles
  -- `T * speedPrefix s i`.
  have hpoint : ∀ j, (if coupledRoundSorted p s α j = i then p j - fracJobWork p s j i else 0) ≤
      (if j ∈ straddle (T * speedBefore s i) then α * (T * s i) else 0) +
        (if j ∈ straddle (T * speedPrefix s i) then (1 - α) * (T * s i) else 0) := by
    intro j
    have h0 : 0 ≤ (if j ∈ straddle (T * speedBefore s i) then α * (T * s i) else 0) +
        (if j ∈ straddle (T * speedPrefix s i) then (1 - α) * (T * s i) else 0) := by
      split_ifs <;> nlinarith
    by_cases hj : coupledRoundSorted p s α j = i
    swap
    · simpa only [hj, ↓reduceIte] using h0
    simp only [hj, ↓reduceIte]
    rcases (hp j).eq_or_lt with h0p | hpj
    · linarith [fracJobWork_nonneg p s j i]
    have hfirst := (firstFracMachine_spec hp hs hpj).1
    have hr := firstFracRatio_of_pos s hpj
    rcases (fracJobWork_le (hp j) s (firstFracMachine p s j)).eq_or_lt with hfull | hsplit
    · -- An unsplit job sits wholly on `i`: no excess.
      obtain rfl : firstFracMachine p s j = i := by
        have hα : α ≤ firstFracRatio p s j := by rwa [hr, hfull, div_self hpj.ne']
        rw [← hj, coupledRoundSorted]; simp only [hα, ↓reduceIte]
      linarith
    obtain ⟨i₁, hval, hwork₁, hcs⟩ := coupledRoundSorted_eq_ite_of_split hp hs hs_anti hsplit
    have hpos₁ : 0 < fracJobWork p s j i₁ := by rw [hwork₁]; linarith
    -- `j` straddles the boundary `T * speedBefore s i₁ = T * speedPrefix s i₀` of its two machines.
    have hSB := speedBefore_eq_speedPrefix_of_val_eq_succ (s := s) hval
    have hmid : jobBefore p j < T * speedBefore s i₁ ∧ T * speedBefore s i₁ < jobPrefix p j :=
      ⟨hSB ▸ (lt_of_fracJobWork_pos hfirst).1, (lt_of_fracJobWork_pos hpos₁).2⟩
    rw [hcs α, hr] at hj
    split_ifs at hj with hα
    · -- Kept on `i`: excess `p j - fracJobWork p s j i ≤ (1 - α) * p j`.
      subst hj
      rw [le_div_iff₀ hpj] at hα
      have hpT := (div_le_iff₀ (hs _)).mp
        (job_div_speed_le_makespanLB_of_fracJobWork_pos hp hs hs_anti hfirst)
      rw [← hSB]
      simp only [straddle, Finset.mem_filter, Finset.mem_univ, true_and, hmid, and_self,
        ↓reduceIte]
      split_ifs <;> nlinarith
    · -- Moved up to `i`: excess `fracJobWork p s j i₀ < α * p j`.
      subst hj
      rw [not_le, div_lt_iff₀ hpj] at hα
      have hpT := (div_le_iff₀ (hs _)).mp
        (job_div_speed_le_makespanLB_of_fracJobWork_pos hp hs hs_anti hpos₁)
      simp only [straddle, Finset.mem_filter, Finset.mem_univ, true_and, hmid, and_self,
        ↓reduceIte, hwork₁]
      split_ifs <;> nlinarith
  have hfrac : ∑ j : Fin n with coupledRoundSorted p s α j = i, fracJobWork p s j i ≤ T * s i :=
    calc _ ≤ ∑ j : Fin n, fracJobWork p s j i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun j _ _ => fracJobWork_nonneg p s j i
      _ = fracLoadSorted p s i := sum_fracJobWork_jobs hp hs i
      _ ≤ T * s i := min_le_left _ _
  have hexcess :
      ∑ j : Fin n with coupledRoundSorted p s α j = i, (p j - fracJobWork p s j i) ≤ T * s i :=
    calc _ ≤ ∑ j : Fin n, ((if j ∈ straddle (T * speedBefore s i) then α * (T * s i) else 0) +
            (if j ∈ straddle (T * speedPrefix s i) then (1 - α) * (T * s i) else 0)) := by
          rw [Finset.sum_filter]; exact Finset.sum_le_sum fun j _ => hpoint j
      _ = (straddle (T * speedBefore s i)).card * (α * (T * s i)) +
            (straddle (T * speedPrefix s i)).card * ((1 - α) * (T * s i)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (α * (T * s i)) + 1 * ((1 - α) * (T * s i)) := by
          have hC : ((straddle (T * speedBefore s i)).card : ℝ) ≤ 1 := by exact_mod_cast hstraddle _
          have hD : ((straddle (T * speedPrefix s i)).card : ℝ) ≤ 1 := by exact_mod_cast hstraddle _
          exact add_le_add (mul_le_mul_of_nonneg_right hC (mul_nonneg hα0 hTs))
            (mul_le_mul_of_nonneg_right hD (mul_nonneg (sub_nonneg.mpr hα1) hTs))
      _ = T * s i := by ring
  rw [Finset.sum_sub_distrib] at hexcess
  linarith

/-- Coupled uniform-threshold randomized rounding allocation on arbitrary finite linearly ordered
machines `M` and jobs `J` ([Lavi2007], Definition 12.7, p. 307). -/
@[expose] noncomputable def coupledRoundAlloc {M J : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] [Fintype J] [LinearOrder J] (w : J → ℝ) (c : M → ℝ) (α : ℝ) (j : J) : M :=
  haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  let s : M → ℝ := fun k => (c k)⁻¹
  let eM := descOrderEquiv s
  let eJ := descOrderEquiv w
  eM (coupledRoundSorted (w ∘ eJ) (s ∘ eM) α (eJ.symm j))

/-- **Theorem 12.8 (ex-post `2`-approximation)** ([Lavi2007], §12.2.1, pp. 307–308): for every
threshold `α ∈ [0, 1]`, `coupledRoundAlloc w c α` achieves makespan at most
`2 * makespanLBOf w c` (hence at most `2 * optRelatedMakespan w c` by
`makespanLBOf_le_optRelatedMakespan`). -/
theorem relatedMakespan_coupledRoundAlloc_le {M J : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    {c : M → ℝ} (hc : c ∈ posCosts) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    relatedMakespan w c (coupledRoundAlloc w c α) ≤ 2 * makespanLBOf w c := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  rw [relatedMakespan_le_iff]
  intro i
  set s : M → ℝ := fun k => (c k)⁻¹
  set eM := descOrderEquiv s
  set eJ := descOrderEquiv w
  set p := w ∘ eJ
  set sSorted := s ∘ eM
  have hwork_eq : work w (coupledRoundAlloc w c α) i =
      ∑ j : Fin (Fintype.card J) with coupledRoundSorted p sSorted α j = eM.symm i, p j := by
    rw [work]
    refine (Finset.sum_equiv eJ ?_ ?_).symm
    · intro j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change coupledRoundSorted p sSorted α j = eM.symm i ↔
        eM (coupledRoundSorted p sSorted α (eJ.symm (eJ j))) = i
      rw [eJ.symm_apply_apply]
      exact ⟨fun h => by rw [h, eM.apply_symm_apply], fun h => by rw [← h, eM.symm_apply_apply]⟩
    · intro j _; rfl
  rw [hwork_eq]
  have hle := coupledRoundSorted_work_le (fun j => hw (eJ j)) (fun k => inv_pos.mpr (hc (eM k)))
    (antitone_comp_descOrderEquiv s) hα0 hα1 (eM.symm i)
  have hci : c i * sSorted (eM.symm i) = 1 := by
    simp only [sSorted, Function.comp_apply, Equiv.apply_symm_apply, s]
    exact mul_inv_cancel₀ (hc i).ne'
  calc c i * ∑ j : Fin (Fintype.card J) with coupledRoundSorted p sSorted α j = eM.symm i, p j
    _ ≤ c i * (2 * makespanLB p sSorted * sSorted (eM.symm i)) :=
        mul_le_mul_of_nonneg_left hle (hc i).le
    _ = 2 * makespanLB p sSorted * (c i * sSorted (eM.symm i)) := by ring
    _ = 2 * makespanLBOf w c := by rw [hci, mul_one]; rfl

/-- The makespan lower bound `makespanLBOf w c` is within a factor of `2` of `optRelatedMakespan`:
`makespanLBOf w c ≤ optRelatedMakespan w c ≤ 2 * makespanLBOf w c`. -/
theorem optRelatedMakespan_le_two_mul_makespanLBOf {M J : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    {c : M → ℝ} (hc : c ∈ posCosts) :
    optRelatedMakespan w c ≤ 2 * makespanLBOf w c :=
  (optRelatedMakespan_le w c (coupledRoundAlloc w c 0)).trans
    (relatedMakespan_coupledRoundAlloc_le hw hc le_rfl zero_le_one)

private theorem integrableOn_and_setIntegral_Icc_piecewise {f : ℝ} (a b : ℝ)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    {g : ℝ → ℝ} (hg1 : ∀ α ∈ Set.Icc (0 : ℝ) f, g α = a)
    (hg2 : ∀ α ∈ Set.Ioc f 1, g α = b) :
    IntegrableOn g (Set.Icc 0 1) volume ∧
      ∫ α in Set.Icc (0 : ℝ) 1, g α = f * a + (1 - f) * b := by
  have hunion : Set.Icc (0 : ℝ) 1 = Set.Icc 0 f ∪ Set.Ioc f 1 :=
    (Set.Icc_union_Ioc_eq_Icc hf0 hf1).symm
  have hdisj : Disjoint (Set.Icc (0 : ℝ) f) (Set.Ioc f 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2.1
  have hmeas1 : volume (Set.Icc (0 : ℝ) f) ≠ ⊤ := by simp [Real.volume_Icc]
  have hmeas2 : volume (Set.Ioc f 1) ≠ ⊤ := by simp
  have hint1 : IntegrableOn g (Set.Icc 0 f) volume :=
    (integrableOn_const (C := a) (hs := hmeas1)).congr_fun
      (fun α hα => (hg1 α hα).symm) measurableSet_Icc
  have hint2 : IntegrableOn g (Set.Ioc f 1) volume :=
    (integrableOn_const (C := b) (hs := hmeas2)).congr_fun
      (fun α hα => (hg2 α hα).symm) measurableSet_Ioc
  refine ⟨hunion ▸ hint1.union hint2, ?_⟩
  rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint1 hint2,
    setIntegral_congr_fun measurableSet_Icc hg1, setIntegral_const,
    setIntegral_congr_fun measurableSet_Ioc hg2, setIntegral_const,
    Measure.real, Measure.real, Real.volume_Icc, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hf0, ENNReal.toReal_ofReal (sub_nonneg.mpr hf1),
    smul_eq_mul, smul_eq_mul]

/-- **Theorem 12.8 (unbiased expected load)** ([Lavi2007], §12.2.1, pp. 307–308): under uniform
`α ∼ U[0, 1]`, the expected work assigned to every machine `i` by `coupledRoundAlloc` equals its
exact fractional load `fracWork w c i`. -/
theorem integral_work_coupledRoundAlloc {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    {c : M → ℝ} (hc : c ∈ posCosts) (i : M) :
    ∫ α in Set.Icc (0 : ℝ) 1, work w (coupledRoundAlloc w c α) i = fracWork w c i := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  set s : M → ℝ := fun k => (c k)⁻¹
  set eM := descOrderEquiv s
  set eJ := descOrderEquiv w
  set p := w ∘ eJ
  set sSorted := s ∘ eM
  have hp : ∀ j, 0 ≤ p j := fun j => hw (eJ j)
  have hs : ∀ k, 0 < sSorted k := fun k => inv_pos.mpr (hc (eM k))
  have hs_anti : Antitone sSorted := antitone_comp_descOrderEquiv s
  set r : Fin (Fintype.card M) := eM.symm i
  have hwork_fn : ∀ α : ℝ, work w (coupledRoundAlloc w c α) i =
      ∑ j : Fin (Fintype.card J), if coupledRoundSorted p sSorted α j = r then p j else 0 := by
    intro α
    rw [work, Finset.sum_filter]
    refine (Finset.sum_equiv eJ (fun _ => by simp) fun j _ => ?_).symm
    have hiff : coupledRoundSorted p sSorted α j = r ↔
        coupledRoundAlloc w c α (eJ j) = i := by
      change coupledRoundSorted p sSorted α j = eM.symm i ↔
        eM (coupledRoundSorted p sSorted α (eJ.symm (eJ j))) = i
      rw [eJ.symm_apply_apply]
      exact ⟨fun h => by rw [h, eM.apply_symm_apply], fun h => by rw [← h, eM.symm_apply_apply]⟩
    simp only [hiff, p, Function.comp_apply]
  simp_rw [hwork_fn]
  have hterm : ∀ j : Fin (Fintype.card J),
      IntegrableOn (fun α : ℝ => if coupledRoundSorted p sSorted α j = r then p j else 0)
        (Set.Icc 0 1) volume ∧
      (∫ α in Set.Icc (0 : ℝ) 1, if coupledRoundSorted p sSorted α j = r then p j else 0) =
        fracJobWork p sSorted j r := by
    intro j
    rcases (hp j).eq_or_lt with hp0 | hpj
    · have hzero : (fun α : ℝ => if coupledRoundSorted p sSorted α j = r then p j else 0) =
          fun _ => 0 := funext fun _ => by simp [← hp0]
      rw [hzero, le_antisymm ((fracJobWork_le (hp j) sSorted r).trans hp0.ge)
        (fracJobWork_nonneg p sSorted j r)]
      exact ⟨integrableOn_zero, integral_zero _ _⟩
    set i₀ := firstFracMachine p sSorted j with hi₀
    obtain ⟨hf0, hf1⟩ := firstFracRatio_mem_Ioc hp hs j
    rcases (fracJobWork_le (hp j) sSorted i₀).eq_or_lt with hfull | hsplit
    · -- Unsplit: every `α ≤ 1` sends `j` to `i₀`, which carries all of `j`.
      have hf : firstFracRatio p sSorted j = 1 := by
        rw [firstFracRatio_of_pos _ hpj, hfull, div_self hpj.ne']
      obtain ⟨hint, heq⟩ := integrableOn_and_setIntegral_Icc_piecewise
        (if i₀ = r then p j else 0) 0 zero_le_one le_rfl
        (g := fun α => if coupledRoundSorted p sSorted α j = r then p j else 0)
        (fun α hα => by
          have hle : α ≤ firstFracRatio p sSorted j := hf ▸ hα.2
          simp only [coupledRoundSorted, hle, ↓reduceIte, i₀])
        (fun α hα => absurd hα.2 (not_le.mpr hα.1))
      refine ⟨hint, heq.trans ?_⟩
      rw [one_mul, sub_self, zero_mul, add_zero]
      split_ifs with hir
      · rw [← hir, hfull]
      · have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i₀, r})
          fun k _ _ => fracJobWork_nonneg p sSorted j k
        rw [Finset.sum_pair hir, sum_fracJobWork_eq hp hs j, hfull] at this
        linarith [fracJobWork_nonneg p sSorted j r]
    obtain ⟨iNext, hval, hnext_work, hcs⟩ :=
      coupledRoundSorted_eq_ite_of_split hp hs hs_anti hsplit
    rw [← hi₀] at hval hnext_work hcs
    have hne_pair : i₀ ≠ iNext := Fin.ne_of_val_ne (by omega)
    by_cases h1 : r = i₀
    · rw [h1]
      obtain ⟨hint, heq⟩ := integrableOn_and_setIntegral_Icc_piecewise (p j) 0 hf0.le hf1
        (g := fun α => if coupledRoundSorted p sSorted α j = i₀ then p j else 0)
        (fun α hα => by simp [hcs α, hα.2])
        (fun α hα => by simp [hcs α, not_le.mpr hα.1, hne_pair.symm])
      refine ⟨hint, heq.trans ?_⟩
      rw [mul_zero, add_zero, firstFracRatio_of_pos _ hpj, div_mul_cancel₀ _ hpj.ne']
    by_cases h2 : r = iNext
    · rw [h2]
      obtain ⟨hint, heq⟩ := integrableOn_and_setIntegral_Icc_piecewise 0 (p j) hf0.le hf1
        (g := fun α => if coupledRoundSorted p sSorted α j = iNext then p j else 0)
        (fun α hα => by simp [hcs α, hα.2, hne_pair])
        (fun α hα => by simp [hcs α, not_le.mpr hα.1])
      refine ⟨hint, heq.trans ?_⟩
      rw [mul_zero, zero_add, hnext_work, firstFracRatio_of_pos _ hpj, ← hi₀]
      field_simp
    have hfn : (fun α : ℝ => if coupledRoundSorted p sSorted α j = r then p j else 0) =
        fun _ => 0 := funext fun α => by
      rw [hcs α]
      by_cases hc : α ≤ firstFracRatio p sSorted j <;> simp [hc, Ne.symm h1, Ne.symm h2]
    rw [hfn, fracJobWork_eq_zero_of_ne_pair hp hs hs_anti hpj h1
      fun hv => h2 (Fin.ext (hv.trans hval.symm))]
    exact ⟨integrableOn_zero, integral_zero _ _⟩
  rw [integral_finsetSum Finset.univ fun j _ => (hterm j).1]
  calc ∑ j : Fin (Fintype.card J),
        ∫ α in Set.Icc (0 : ℝ) 1, if coupledRoundSorted p sSorted α j = r then p j else 0
    _ = ∑ j : Fin (Fintype.card J), fracJobWork p sSorted j r :=
        Finset.sum_congr rfl fun j _ => (hterm j).2
    _ = fracLoadSorted p sSorted r := sum_fracJobWork_jobs hp hs r
    _ = fracWork w c i := rfl

/-- The **coupled randomized rounding mechanism** ([Lavi2007], Definition 12.7 & Theorem 12.8,
pp. 307–308): pairs expected load `fracWork w` (realized by `coupledRoundAlloc w c α` for
`α ∼ U[0, 1]`) with Archer–Tardos payments. -/
@[expose] noncomputable def coupledRoundMechanism {M J : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] [Fintype J] [LinearOrder J] (w : J → ℝ) : CostMechanism M :=
  archerTardosMechanism (fracWork w)

/-- **Theorem 12.8 (truthfulness in expectation)** ([Lavi2007], §12.2.1, pp. 307–308):
for `m ≥ 2` related machines and nonnegative job weights, `coupledRoundMechanism w` is DSIC (i.e.,
the randomized mechanism `coupledRoundAlloc` with Archer–Tardos payments is truthful in
expectation). -/
theorem coupledRoundMechanism_isDSIC {M J : Type*} [Fintype M] [LinearOrder M] [Nontrivial M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    (coupledRoundMechanism (M := M) (J := J) w).IsDSIC :=
  archerTardosMechanism_isDSIC (fracWork_isAntitoneWork hw) (fracWork_hasIntegrableTail hw)

/-- **Theorem 12.8 (individual rationality)** ([Lavi2007], §12.2.1, pp. 307–308): for `m ≥ 2`
related machines and nonnegative job weights, `coupledRoundMechanism w` is individually
rational. -/
theorem coupledRoundMechanism_isIR {M J : Type*} [Fintype M] [LinearOrder M] [Nontrivial M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    (coupledRoundMechanism (M := M) (J := J) w).IsIR :=
  archerTardosMechanism_isIR (fun _ hc i => fracWork_nonneg hw hc i)
    (fracWork_hasIntegrableTail hw)

/-! ### Exercise 12.3: Natural Deterministic Greedy Rounding of Definition 12.4 -/

/-- Natural deterministic greedy rounding of the fractional schedule ([Lavi2007], Exercise 12.3,
p. 328): assigns each job in full to the first machine that receives a positive fraction of it
(equivalently `coupledRoundAlloc w c 0`). -/
@[expose] noncomputable def greedyRoundAlloc {M J : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] [Fintype J] [LinearOrder J] (w : J → ℝ) (c : M → ℝ) (j : J) : M :=
  coupledRoundAlloc w c 0 j

/-- **Exercise 12.3 (part 1: `2`-approximation)** ([Lavi2007], p. 328): natural deterministic
greedy rounding achieves makespan at most `2 * optRelatedMakespan w c` (via
`relatedMakespan_coupledRoundAlloc_le` and `makespanLBOf_le_optRelatedMakespan`). -/
theorem relatedMakespan_greedyRoundAlloc_le {M J : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    {c : M → ℝ} (hc : c ∈ posCosts) :
    relatedMakespan w c (greedyRoundAlloc w c) ≤ 2 * optRelatedMakespan w c :=
  (relatedMakespan_coupledRoundAlloc_le hw hc le_rfl zero_le_one).trans
    (mul_le_mul_of_nonneg_left (makespanLBOf_le_optRelatedMakespan hw hc) zero_le_two)

/-- **Exercise 12.3 (part 2: non-monotonicity)** ([Lavi2007], p. 328): on `3` machines and `4`
jobs of weights `![4, 3, 2, 1]`, increasing machine `1`'s unit cost from `1` to `10 / 9`
(slowing its speed from `1` to `9 / 10` while keeping speeds `2` and `1 / 2` fixed) strictly
increases machine `1`'s rounded load from `2` to `3`, violating `IsAntitoneWork`. -/
theorem not_isAntitoneWork_greedyRoundWork :
    ¬ IsAntitoneWork (fun c : Fin 3 → ℝ =>
        work (![4, 3, 2, 1] : Fin 4 → ℝ) (greedyRoundAlloc ![4, 3, 2, 1] c)) := by
  let w : Fin 4 → ℝ := ![4, 3, 2, 1]
  let c₁ : Fin 3 → ℝ := ![1 / 2, 1, 2]
  let c₂ : Fin 3 → ℝ := Function.update c₁ 1 (10 / 9)
  have hc₁ : c₁ ∈ posCosts := fun i => by fin_cases i <;> norm_num [c₁]
  have hw_nonneg : ∀ j : Fin 4, 0 ≤ w j := fun j => by fin_cases j <;> norm_num [w]
  have heJ : descOrderEquiv w = Equiv.refl (Fin 4) :=
    Equiv.ext fun i => Fin.ext (congrArg Fin.val (congrArg (fun e => e i)
      (descOrderEquiv_of_antitone fun a b hab => by
        fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | norm_num [w])))
  have hjp : ∀ j : Fin 4, jobPrefix w j = (![4, 7, 9, 10] : Fin 4 → ℝ) j := fun j => by
    fin_cases j <;> simp [jobPrefix, Finset.sum_filter, Fin.sum_univ_four, w] <;> norm_num
  have hjb : ∀ j : Fin 4, jobBefore w j = (![0, 4, 7, 9] : Fin 4 → ℝ) j := fun j => by
    fin_cases j <;> simp [jobBefore, Finset.sum_filter, Fin.sum_univ_four, w] <;> norm_num
  have halloc (c sp sb : Fin 3 → ℝ) (T : ℝ) (a : Fin 4 → Fin 3)
      (hs_pos : ∀ i, 0 < (c i)⁻¹) (hs_anti : Antitone fun i => (c i)⁻¹)
      (hsp : ∀ i, speedPrefix (fun k => (c k)⁻¹) i = sp i)
      (hsb : ∀ i, speedBefore (fun k => (c k)⁻¹) i = sb i)
      (hT_ge : ∀ i : Fin 3, T ≤ max (w 1 / (c i)⁻¹) (jobPrefix w 1 / sp i))
      (hT_le : ∀ j : Fin 4, ∃ i : Fin 3, max (w j / (c i)⁻¹) (jobPrefix w j / sp i) ≤ T)
      (hpos : ∀ j, 0 < intervalOverlap (jobBefore w j) (jobPrefix w j)
        (T * sb (a j)) (T * sp (a j)))
      (hprev : ∀ j k, k < a j →
        intervalOverlap (jobBefore w j) (jobPrefix w j) (T * sb k) (T * sp k) = 0) :
      greedyRoundAlloc w c = a := by
    let s : Fin 3 → ℝ := fun i => (c i)⁻¹
    have hT : makespanLB w s = T := le_antisymm
      (by
        simp only [makespanLB, Finset.univ_nonempty, ↓reduceDIte, Finset.sup'_le_iff,
          Finset.mem_univ, forall_const]
        intro j
        obtain ⟨i, hi⟩ := hT_le j
        exact (Finset.inf'_le _ (Finset.mem_univ i)).trans (by simpa only [s, hsp i] using hi))
      ((Finset.le_inf'_iff _ _).mpr (fun i _ => by simpa only [s, hsp i] using hT_ge i) |>.trans
        (jobLB_le_makespanLB w s 1))
    funext j
    have hpj : 0 < w j := by fin_cases j <;> norm_num [w]
    have h0le : (0 : ℝ) ≤ firstFracRatio w s j := (firstFracRatio_mem_Ioc hw_nonneg hs_pos j).1.le
    have heM : descOrderEquiv (fun i => (c i)⁻¹) = Equiv.refl (Fin 3) :=
      Equiv.ext fun i => Fin.ext (congrArg Fin.val (congrArg (fun e => e i)
        (descOrderEquiv_of_antitone hs_anti)))
    have hrew : greedyRoundAlloc w c j = firstFracMachine w s j := by
      rw [greedyRoundAlloc, coupledRoundAlloc]
      dsimp only
      rw [heJ, heM]
      change coupledRoundSorted w s 0 j = firstFracMachine w s j
      simp only [coupledRoundSorted, h0le, ↓reduceIte]
    obtain ⟨hf_pos, hf_min⟩ := firstFracMachine_spec hw_nonneg hs_pos hpj
    rw [hrew]
    have hfw : ∀ k, fracJobWork w s j k =
        intervalOverlap (jobBefore w j) (jobPrefix w j) (T * sb k) (T * sp k) := fun k => by
      rw [fracJobWork, hT]
      simp only [intervalOverlap, s, hsb, hsp]
    refine le_antisymm
      (hf_min (a j) ((hfw (a j)).symm ▸ hpos j))
      (by_contra fun hlt => hf_pos.ne' ((hfw _).symm ▸ hprev j _ (not_le.mp hlt)))
  have ha1 : greedyRoundAlloc w c₁ = ![0, 0, 1, 2] :=
    halloc c₁ ![2, 3, 7 / 2] ![0, 2, 3] 3 ![0, 0, 1, 2]
      (fun i => by fin_cases i <;> norm_num [c₁])
      (fun a b hab => by
        fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | norm_num [c₁])
      (fun i => by
        fin_cases i <;> simp [speedPrefix, Finset.sum_filter, Fin.sum_univ_three, c₁] <;> norm_num)
      (fun i => by
        fin_cases i <;> simp [speedBefore, Finset.sum_filter, Fin.sum_univ_three, c₁]
        norm_num)
      (fun i => by
        fin_cases i
        · exact le_max_of_le_right (by rw [hjp]; norm_num)
        · exact le_max_of_le_left (by norm_num [w, c₁])
        · exact le_max_of_le_left (by norm_num [w, c₁]))
      (fun j => by
        fin_cases j
        · exact ⟨0, max_le (by norm_num [w, c₁]) (by rw [hjp]; norm_num)⟩
        · exact ⟨1, max_le (by norm_num [w, c₁]) (by rw [hjp]; norm_num)⟩
        · exact ⟨1, max_le (by norm_num [w, c₁]) (by rw [hjp]; norm_num)⟩
        · exact ⟨2, max_le (by norm_num [w, c₁]) (by rw [hjp]; norm_num)⟩)
      (fun j => by fin_cases j <;> simp only [intervalOverlap, hjb, hjp] <;> norm_num)
      (fun j k hk => by fin_cases j <;> fin_cases k <;>
        first | exact absurd hk (by decide) | (simp only [intervalOverlap, hjb, hjp]; norm_num))
  have ha2 : greedyRoundAlloc w c₂ = ![0, 0, 1, 1] :=
    halloc c₂ ![2, 29 / 10, 17 / 5] ![0, 2, 29 / 10] (10 / 3) ![0, 0, 1, 1]
      (fun i => by fin_cases i <;> norm_num [c₂, c₁])
      (fun a b hab => by
        fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | norm_num [c₂, c₁])
      (fun i => by
        fin_cases i <;>
          simp [speedPrefix, Finset.sum_filter, Fin.sum_univ_three, c₂, c₁] <;> norm_num)
      (fun i => by
        fin_cases i <;> simp [speedBefore, Finset.sum_filter, Fin.sum_univ_three, c₂, c₁]
        norm_num)
      (fun i => by
        fin_cases i
        · exact le_max_of_le_right (by rw [hjp]; norm_num)
        · exact le_max_of_le_left (by norm_num [w, c₂, c₁])
        · exact le_max_of_le_left (by norm_num [w, c₂, c₁]))
      (fun j => by
        fin_cases j
        · exact ⟨0, max_le (by norm_num [w, c₂, c₁]) (by rw [hjp]; norm_num)⟩
        · exact ⟨1, max_le (by norm_num [w, c₂, c₁]) (by rw [hjp]; norm_num)⟩
        · exact ⟨1, max_le (by norm_num [w, c₂, c₁]) (by rw [hjp]; norm_num)⟩
        · exact ⟨2, max_le (by norm_num [w, c₂, c₁]) (by rw [hjp]; norm_num)⟩)
      (fun j => by fin_cases j <;> simp only [intervalOverlap, hjb, hjp] <;> norm_num)
      (fun j k hk => by fin_cases j <;> fin_cases k <;>
        first | exact absurd hk (by decide) | (simp only [intervalOverlap, hjb, hjp]; norm_num))
  intro hanti
  have hle := hanti c₁ hc₁ 1 (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 10 / 9)
    (by norm_num : (1 : ℝ) ≤ 10 / 9)
  change work w (greedyRoundAlloc w c₂) 1 ≤ work w (greedyRoundAlloc w (Function.update c₁ 1 1)) 1
    at hle
  rw [show Function.update c₁ 1 1 = c₁ from Function.update_eq_self 1 c₁, ha1, ha2] at hle
  have hw1 : work w (![0, 0, 1, 2] : Fin 4 → Fin 3) 1 = 2 := by
    rw [work, Finset.sum_filter, Fin.sum_univ_four]
    norm_num [w]
  have hw2 : work w (![0, 0, 1, 1] : Fin 4 → Fin 3) 1 = 3 := by
    rw [work, Finset.sum_filter, Fin.sum_univ_four]
    norm_num [w]
  linarith

end CoupledRounding

/-! ### Andelman–Azar–Sorani Deterministic `5`-Approximation (Def. 12.9, Lem. 12.10, Thm. 12.11) -/

section AndelmanAzarSorani

/-! #### Virtual Speeds (`d₁ = (8/5) s₁`, `d_i = s₁ / (5/2)^k ≤ s_i`) -/

private theorem exists_aas_exp {sMax si : ℝ} (_hMax : 0 < sMax) (hsi : 0 < si) :
    ∃ k : ℕ, 1 ≤ k ∧ sMax / (5 / 2 : ℝ) ^ k ≤ si := by
  have hpow_ge_nat : ∀ k : ℕ, (k : ℝ) ≤ (5 / 2 : ℝ) ^ k := fun k => by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ]
      have h1 : (1 : ℝ) ≤ (5 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      linarith
  obtain ⟨k', hk'⟩ := exists_nat_gt (sMax / si)
  refine ⟨max 1 k', le_max_left 1 k', ?_⟩
  have hpow_ge : (k' : ℝ) ≤ (5 / 2 : ℝ) ^ (max 1 k') :=
    (hpow_ge_nat k').trans (pow_le_pow_right₀ (by norm_num) (le_max_right 1 k'))
  have hpow_pos : (0 : ℝ) < (5 / 2 : ℝ) ^ (max 1 k') := by positivity
  rw [div_le_iff₀ hpow_pos]
  have h1 : sMax < si * (k' : ℝ) := by
    have := (div_lt_iff₀ hsi).mp hk'
    linarith
  have h2 : si * (k' : ℝ) ≤ si * (5 / 2 : ℝ) ^ (max 1 k') :=
    mul_le_mul_of_nonneg_left hpow_ge hsi.le
  linarith

/-- Minimal integer exponent `k ≥ 1` such that `sMax / (5 / 2) ^ k ≤ si` (defaulting to `1` when
`sMax ≤ 0` or `si ≤ 0`). -/
noncomputable def aasExponent (sMax si : ℝ) : ℕ :=
  open Classical in
  if h : 0 < sMax ∧ 0 < si then Nat.find (exists_aas_exp h.1 h.2) else 1

/-- For positive speeds `sMax, si > 0`, `aasExponent sMax si` is at least `1` and satisfies
`sMax / (5 / 2) ^ (aasExponent sMax si) ≤ si`. -/
theorem aasExponent_spec {sMax si : ℝ} (hMax : 0 < sMax) (hsi : 0 < si) :
    1 ≤ aasExponent sMax si ∧ sMax / (5 / 2 : ℝ) ^ (aasExponent sMax si) ≤ si := by
  classical
  simp only [aasExponent, hMax, hsi, and_self, ↓reduceDIte]
  exact Nat.find_spec (exists_aas_exp hMax hsi)

/-- Minimality of `aasExponent sMax si`: any `k ≥ 1` with `sMax / (5 / 2) ^ k ≤ si` satisfies
`aasExponent sMax si ≤ k`. -/
theorem aasExponent_min {sMax si : ℝ} (hMax : 0 < sMax) (hsi : 0 < si) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : sMax / (5 / 2 : ℝ) ^ k ≤ si) : aasExponent sMax si ≤ k := by
  classical
  simp only [aasExponent, hMax, hsi, and_self, ↓reduceDIte]
  exact Nat.find_min' (exists_aas_exp hMax hsi) ⟨hk1, hk⟩

private theorem aasExponent_eq_one_of_ge {sMax si : ℝ} (hMax : 0 < sMax) (hsi : 0 < si)
    (hge : (2 / 5 : ℝ) * sMax ≤ si) : aasExponent sMax si = 1 :=
  le_antisymm
    (aasExponent_min hMax hsi le_rfl (by rw [pow_one]; linarith))
    (aasExponent_spec hMax hsi).1

/-- Exact characterization of `aasExponent sMax si = k` for positive speeds `sMax, si > 0`. -/
theorem aasExponent_eq_iff {sMax si : ℝ} (hMax : 0 < sMax) (hsi : 0 < si) {k : ℕ} :
    aasExponent sMax si = k ↔
      1 ≤ k ∧ sMax / (5 / 2 : ℝ) ^ k ≤ si ∧
        (1 < k → si < sMax / (5 / 2 : ℝ) ^ (k - 1)) := by
  constructor
  · rintro rfl
    refine ⟨(aasExponent_spec hMax hsi).1, (aasExponent_spec hMax hsi).2, fun hgt => ?_⟩
    by_contra hle
    push Not at hle
    have hk_le := aasExponent_min hMax hsi (by omega) hle
    omega
  · rintro ⟨hk1, hle, hprev⟩
    refine le_antisymm (aasExponent_min hMax hsi hk1 hle) ?_
    by_contra hlt
    have hlt' : aasExponent sMax si < k := not_le.mp hlt
    have hk_gt1 : 1 < k := lt_of_le_of_lt (aasExponent_spec hMax hsi).1 hlt'
    have hspec := (aasExponent_spec hMax hsi).2
    have hpow : (5 / 2 : ℝ) ^ (aasExponent sMax si) ≤ (5 / 2 : ℝ) ^ (k - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hdiv : sMax / (5 / 2 : ℝ) ^ (k - 1) ≤ sMax / (5 / 2 : ℝ) ^ (aasExponent sMax si) :=
      div_le_div_of_nonneg_left hMax.le (by positivity) hpow
    linarith [hprev hk_gt1]

private theorem two_fifths_mul_le_virtual {sMax si : ℝ} (hMax : 0 < sMax) (hsi : 0 < si)
    (hle : si ≤ sMax) : (2 / 5 : ℝ) * si ≤ sMax / (5 / 2 : ℝ) ^ (aasExponent sMax si) := by
  set k := aasExponent sMax si
  have hk1 : 1 ≤ k := (aasExponent_spec hMax hsi).1
  rcases hk1.eq_or_lt with hk_eq1 | hk_gt1
  · rw [← hk_eq1, pow_one]; linarith
  · have hlt : k - 1 < k := by omega
    have hnot : ¬ (1 ≤ k - 1 ∧ sMax / (5 / 2 : ℝ) ^ (k - 1) ≤ si) := by
      classical
      have hspec := Nat.find_min (exists_aas_exp hMax hsi)
        (show k - 1 < Nat.find (exists_aas_exp hMax hsi) by
          simpa only [k, aasExponent, hMax, hsi, and_self, ↓reduceDIte] using hlt)
      exact hspec
    have hgt : si < sMax / (5 / 2 : ℝ) ^ (k - 1) := by
      by_contra hle'
      exact hnot ⟨by omega, not_lt.mp hle'⟩
    have hpow : (5 / 2 : ℝ) ^ k = (5 / 2 : ℝ) ^ (k - 1) * (5 / 2 : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hk1]
    rw [hpow, div_mul_eq_div_div]
    linarith

/-- Virtual speed vector `d` of Definition 12.9 (p. 308) with designated fastest machine `i₀`:
`d i₀ = (8 / 5) * s i₀`, and for `i ≠ i₀`, `d i = s i₀ / (5 / 2)^k` where `k ≥ 1` is minimal with
`d i ≤ s i`. -/
@[expose] noncomputable def aasVirtualSpeedFrom {M : Type*} [DecidableEq M] (i₀ : M) (s : M → ℝ)
    (i : M) : ℝ :=
  if i = i₀ then (8 / 5 : ℝ) * s i₀ else s i₀ / (5 / 2 : ℝ) ^ (aasExponent (s i₀) (s i))

private theorem aasVirtualSpeedFrom_pos {M : Type*} [DecidableEq M] {i₀ : M} {s : M → ℝ}
    (hs : ∀ m, 0 < s m) (i : M) : 0 < aasVirtualSpeedFrom i₀ s i := by
  simp only [aasVirtualSpeedFrom]
  split_ifs
  · exact mul_pos (by norm_num) (hs i₀)
  · exact div_pos (hs i₀) (by positivity)

private theorem aasVirtualSpeedFrom_le_of_ne {M : Type*} [DecidableEq M] {i₀ : M} {s : M → ℝ}
    (hs : ∀ m, 0 < s m) {i : M} (hne : i ≠ i₀) : aasVirtualSpeedFrom i₀ s i ≤ s i := by
  simp only [aasVirtualSpeedFrom, hne, ↓reduceIte]
  exact (aasExponent_spec (hs i₀) (hs i)).2

private theorem two_fifths_mul_le_aasVirtualSpeedFrom {M : Type*} [DecidableEq M] {i₀ : M}
    {s : M → ℝ} (hs : ∀ m, 0 < s m) (hmax : ∀ m, s m ≤ s i₀) (i : M) :
    (2 / 5 : ℝ) * s i ≤ aasVirtualSpeedFrom i₀ s i := by
  simp only [aasVirtualSpeedFrom]
  split_ifs with h
  · subst h; linarith [hs i]
  · exact two_fifths_mul_le_virtual (hs i₀) (hs i) (hmax i)

private theorem aasVirtualSpeedFrom_le_quarter_self {M : Type*} [DecidableEq M] {i₀ : M}
    {s : M → ℝ} (hs : ∀ m, 0 < s m) {i : M} (hne : i ≠ i₀) :
    aasVirtualSpeedFrom i₀ s i ≤ (1 / 4 : ℝ) * aasVirtualSpeedFrom i₀ s i₀ := by
  simp only [aasVirtualSpeedFrom, hne, ↓reduceIte]
  have hk1 : 1 ≤ aasExponent (s i₀) (s i) := (aasExponent_spec (hs i₀) (hs i)).1
  have hpow : (5 / 2 : ℝ) ^ (1 : ℕ) ≤ (5 / 2 : ℝ) ^ (aasExponent (s i₀) (s i)) :=
    pow_le_pow_right₀ (by norm_num) hk1
  have h1 : s i₀ / (5 / 2 : ℝ) ^ (aasExponent (s i₀) (s i)) ≤ s i₀ / (5 / 2 : ℝ) := by
    simpa only [pow_one] using div_le_div_of_nonneg_left (hs i₀).le (by norm_num) hpow
  linarith

private theorem aasVirtualSpeedFrom_lt_self {M : Type*} [DecidableEq M] {i₀ : M} {s : M → ℝ}
    (hs : ∀ m, 0 < s m) {i : M} (hne : i ≠ i₀) :
    aasVirtualSpeedFrom i₀ s i < aasVirtualSpeedFrom i₀ s i₀ := by
  have hq := aasVirtualSpeedFrom_le_quarter_self hs hne
  have hpos : 0 < aasVirtualSpeedFrom i₀ s i₀ := aasVirtualSpeedFrom_pos hs i₀
  linarith

private theorem descOrderEquiv_aasVirtualSpeedFrom_zero {M : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] {i₀ : M} {s : M → ℝ} (hs : ∀ m, 0 < s m) :
    descOrderEquiv (aasVirtualSpeedFrom i₀ s) ⟨0, Fintype.card_pos⟩ = i₀ := by
  by_contra hne
  have hmax := descOrderEquiv_zero_max (aasVirtualSpeedFrom i₀ s) i₀
  have hlt := aasVirtualSpeedFrom_lt_self hs hne
  linarith

private theorem aasVirtualSpeedFrom_update_ne_cases {M : Type*} [DecidableEq M] {i₀ : M}
    {s : M → ℝ} (hs : ∀ m, 0 < s m) {i : M} (hne : i ≠ i₀) {x : ℝ} (hx : 0 < x)
    (hxle : x ≤ s i) :
    let d := aasVirtualSpeedFrom i₀ s
    let d' := aasVirtualSpeedFrom i₀ (Function.update s i x)
    (∀ m ≠ i, d' m = d m) ∧ (d' i = d i ∨ d' i ≤ (2 / 5 : ℝ) * d i) := by
  intro d d'
  have hs'0 : Function.update s i x i₀ = s i₀ := Function.update_of_ne hne.symm _ _
  refine ⟨fun m hm => ?_, ?_⟩
  · simp only [d', d, aasVirtualSpeedFrom, hs'0]
    split_ifs
    · rfl
    · rw [Function.update_of_ne hm]
  · simp only [d', d, aasVirtualSpeedFrom, hne, ↓reduceIte, hs'0, Function.update_self]
    set k := aasExponent (s i₀) (s i)
    set k' := aasExponent (s i₀) x
    have hk_le : k ≤ k' :=
      aasExponent_min (hs i₀) (hs i) (aasExponent_spec (hs i₀) hx).1
        ((aasExponent_spec (hs i₀) hx).2.trans hxle)
    rcases hk_le.eq_or_lt with hEq | hlt
    · left; rw [hEq]
    · right
      have hpow : (5 / 2 : ℝ) ^ (k + 1) ≤ (5 / 2 : ℝ) ^ k' :=
        pow_le_pow_right₀ (by norm_num) hlt
      have h1 : s i₀ / (5 / 2 : ℝ) ^ k' ≤ s i₀ / (5 / 2 : ℝ) ^ (k + 1) :=
        div_le_div_of_nonneg_left (hs i₀).le (by positivity) hpow
      rw [pow_succ, div_mul_eq_div_div] at h1
      linarith

private theorem aasVirtualSpeedFrom_update_fastest_ge {M : Type*} [DecidableEq M] {i₀ : M}
    {s : M → ℝ} (hs : ∀ m, 0 < s m) {x : ℝ} (hx : 0 < x) (hxle : x ≤ s i₀) :
    let γ := x / s i₀
    aasVirtualSpeedFrom i₀ (Function.update s i₀ x) i₀ = γ * aasVirtualSpeedFrom i₀ s i₀ ∧
      ∀ m, γ * aasVirtualSpeedFrom i₀ s m ≤ aasVirtualSpeedFrom i₀ (Function.update s i₀ x) m := by
  intro γ
  have hγ_pos : 0 < γ := div_pos hx (hs i₀)
  have hγ_le1 : γ ≤ 1 := (div_le_one (hs i₀)).mpr hxle
  have hself : aasVirtualSpeedFrom i₀ (Function.update s i₀ x) i₀ =
      γ * aasVirtualSpeedFrom i₀ s i₀ := by
    simp only [aasVirtualSpeedFrom, ↓reduceIte, Function.update_self, γ]
    field_simp [(hs i₀).ne']
  refine ⟨hself, fun m => ?_⟩
  rcases eq_or_ne m i₀ with rfl | hne
  · exact hself.ge
  · simp only [aasVirtualSpeedFrom, hne, ↓reduceIte, Function.update_self,
      Function.update_of_ne hne]
    set k := aasExponent (s i₀) (s m)
    have hk1 : 1 ≤ k := (aasExponent_spec (hs i₀) (hs m)).1
    have hkx : x / (5 / 2 : ℝ) ^ k ≤ s m := by
      have h1 : x / (5 / 2 : ℝ) ^ k = γ * (s i₀ / (5 / 2 : ℝ) ^ k) := by
        dsimp only [γ]; field_simp [(hs i₀).ne']
      rw [h1]
      exact (mul_le_of_le_one_left (div_nonneg (hs i₀).le (by positivity)) hγ_le1).trans
        (aasExponent_spec (hs i₀) (hs m)).2
    have hk'_le : aasExponent x (s m) ≤ k := aasExponent_min hx (hs m) hk1 hkx
    have hpow : (5 / 2 : ℝ) ^ (aasExponent x (s m)) ≤ (5 / 2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) hk'_le
    have hdiv : x / (5 / 2 : ℝ) ^ k ≤ x / (5 / 2 : ℝ) ^ (aasExponent x (s m)) :=
      div_le_div_of_nonneg_left hx.le (by positivity) hpow
    have hEq : γ * (s i₀ / (5 / 2 : ℝ) ^ k) = x / (5 / 2 : ℝ) ^ k := by
      dsimp only [γ]; field_simp [(hs i₀).ne']
    linarith

private theorem aasVirtualSpeedFrom_swap {M : Type*} [DecidableEq M] {i₁ i₂ : M} {s : M → ℝ}
    (_hs : ∀ m, 0 < s m) (heq : s i₁ = s i₂) (m : M) :
    aasVirtualSpeedFrom i₂ s m = aasVirtualSpeedFrom i₁ s (Equiv.swap i₁ i₂ m) := by
  by_cases h1 : m = i₁
  · subst h1
    by_cases h12 : m = i₂
    · subst h12; simp
    · simp only [aasVirtualSpeedFrom, h12, ↓reduceIte, Equiv.swap_apply_left, Ne.symm h12]
      rw [heq]
  · by_cases h2 : m = i₂
    · subst h2
      simp only [aasVirtualSpeedFrom, ↓reduceIte, Equiv.swap_apply_right, heq]
    · simp only [aasVirtualSpeedFrom, h1, h2, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne h1 h2, heq]

/-! #### Greedy Prefix Assignment (Definition 12.9 step (iii)) -/

section GreedyPrefix

variable {m n : ℕ}

/-- Sum of the first `e` sorted job weights `∑ j : Fin n with j.val < e, p j`. -/
@[expose] def prefixSumNat (p : Fin n → ℝ) (e : ℕ) : ℝ :=
  ∑ j : Fin n with j.val < e, p j

private theorem prefixSumNat_zero (p : Fin n → ℝ) : prefixSumNat p 0 = 0 := by
  simp [prefixSumNat]

private theorem prefixSumNat_ge_n (p : Fin n → ℝ) {e : ℕ} (he : n ≤ e) :
    prefixSumNat p e = ∑ j : Fin n, p j := by
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact j.isLt.trans_le he

private theorem prefixSumNat_mono {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) {e₁ e₂ : ℕ} (h : e₁ ≤ e₂) :
    prefixSumNat p e₁ ≤ prefixSumNat p e₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj => Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 h⟩)
    (fun j _ _ => hp j)

/-- Stepping `prefixSumNat p` from `e` to `e + 1` adds `p ⟨e, he⟩`. -/
theorem prefixSumNat_succ (p : Fin n → ℝ) {e : ℕ} (he : e < n) :
    prefixSumNat p (e + 1) = prefixSumNat p e + p ⟨e, he⟩ := by
  have hnot : (⟨e, he⟩ : Fin n) ∉ Finset.univ.filter fun j : Fin n => j.val < e := by simp
  rw [prefixSumNat, prefixSumNat, Finset.filter_fin_lt_succ he, Finset.sum_insert hnot, add_comm]

private theorem prefixSumNat_eq_jobPrefix (p : Fin n → ℝ) (j : Fin n) :
    prefixSumNat p (j.val + 1) = jobPrefix p j := by
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
  omega

private theorem prefixSumNat_sub_eq_filter (p : Fin n → ℝ) {a b : ℕ} (hab : a ≤ b) :
    prefixSumNat p b - prefixSumNat p a =
      ∑ j : Fin n with a ≤ j.val ∧ j.val < b, p j := by
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin n => j.val < a)
      (Finset.univ.filter fun j : Fin n => a ≤ j.val ∧ j.val < b) :=
    Finset.disjoint_filter.mpr fun j _ h1 h2 => not_le.mpr h1 h2.1
  have hunion : (Finset.univ.filter fun j : Fin n => j.val < b) =
      (Finset.univ.filter fun j : Fin n => j.val < a) ∪
      (Finset.univ.filter fun j : Fin n => a ≤ j.val ∧ j.val < b) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  have hadd : prefixSumNat p b = prefixSumNat p a +
      ∑ j : Fin n with a ≤ j.val ∧ j.val < b, p j := by
    rw [prefixSumNat, hunion, Finset.sum_union hdisj, prefixSumNat]
  linarith

private theorem exists_aasNextEnd (p : Fin n → ℝ) (start : ℕ) (target : ℝ) :
    ∃ e : ℕ, e = n ∨ (start ≤ e ∧ e ≤ n ∧ target ≤ prefixSumNat p e - prefixSumNat p start) :=
  ⟨n, Or.inl rfl⟩

/-- Smallest cutoff `e ∈ [start, n]` achieving work at least `target` from `start` (or `n` if the
remaining jobs total less than `target`). -/
noncomputable def aasNextEnd (p : Fin n → ℝ) (start : ℕ) (target : ℝ) : ℕ :=
  open Classical in Nat.find (exists_aasNextEnd p start target)

/-- `aasNextEnd` never exceeds `n`. -/
theorem aasNextEnd_le_n (p : Fin n → ℝ) (start : ℕ) (target : ℝ) :
    aasNextEnd p start target ≤ n := by
  classical
  rcases Nat.find_spec (exists_aasNextEnd p start target) with h | ⟨_, h, _⟩
  · exact h.le
  · exact h

/-- For `start ≤ n`, `aasNextEnd p start target` is at least `start`. -/
theorem start_le_aasNextEnd (p : Fin n → ℝ) {start : ℕ} (hstart : start ≤ n)
    (target : ℝ) : start ≤ aasNextEnd p start target := by
  classical
  dsimp only [aasNextEnd]
  rcases Nat.find_spec (exists_aasNextEnd p start target) with h | ⟨h, _, _⟩
  · rw [h]; exact hstart
  · exact h

private theorem target_le_of_aasNextEnd_lt (p : Fin n → ℝ) {start : ℕ} {target : ℝ}
    (hlt : aasNextEnd p start target < n) :
    target ≤ prefixSumNat p (aasNextEnd p start target) - prefixSumNat p start := by
  classical
  rcases Nat.find_spec (exists_aasNextEnd p start target) with h | ⟨_, _, h⟩
  · exact absurd h hlt.ne
  · exact h

private theorem lt_target_of_lt_aasNextEnd (p : Fin n → ℝ) {start : ℕ} {target : ℝ}
    {e : ℕ} (hse : start ≤ e) (he : e < aasNextEnd p start target) :
    prefixSumNat p e - prefixSumNat p start < target := by
  classical
  have hnot := Nat.find_min (exists_aasNextEnd p start target) he
  have hlt_n : e < n := lt_of_lt_of_le he (aasNextEnd_le_n p start target)
  by_contra hge
  exact hnot (Or.inr ⟨hse, hlt_n.le, not_lt.mp hge⟩)

private theorem aasNextEnd_le_of_target {p : Fin n → ℝ} {start e : ℕ} {target : ℝ}
    (hse : start ≤ e) (hen : e ≤ n) (ht : target ≤ prefixSumNat p e - prefixSumNat p start) :
    aasNextEnd p start target ≤ e := by
  classical
  exact Nat.find_min' (exists_aasNextEnd p start target) (Or.inr ⟨hse, hen, ht⟩)

/-- Exact characterization of `aasNextEnd p start target = e` for `start ≤ e ≤ n`. -/
theorem aasNextEnd_eq_iff (p : Fin n → ℝ) {start e : ℕ} (hse : start ≤ e) (hen : e ≤ n)
    (target : ℝ) :
    aasNextEnd p start target = e ↔
      (∀ e' : ℕ, start ≤ e' → e' < e → prefixSumNat p e' - prefixSumNat p start < target) ∧
        (e = n ∨ target ≤ prefixSumNat p e - prefixSumNat p start) := by
  constructor
  · rintro rfl
    refine ⟨fun e' hse' he' => lt_target_of_lt_aasNextEnd p hse' he', ?_⟩
    rcases (aasNextEnd_le_n p start target).eq_or_lt with h | h
    · exact Or.inl h
    · exact Or.inr (target_le_of_aasNextEnd_lt p h)
  · rintro ⟨hlt, hge⟩
    have hle : aasNextEnd p start target ≤ e := by
      rcases hge with rfl | ht
      · exact aasNextEnd_le_n p start target
      · exact aasNextEnd_le_of_target hse hen ht
    refine le_antisymm hle ?_
    by_contra hlt'
    have hlt_nat : aasNextEnd p start target < e := not_le.mp hlt'
    have hlt_n : aasNextEnd p start target < n := lt_of_lt_of_le hlt_nat hen
    have hstart : start ≤ aasNextEnd p start target :=
      start_le_aasNextEnd p (hse.trans hen) target
    have h1 := target_le_of_aasNextEnd_lt p hlt_n
    have h2 := hlt (aasNextEnd p start target) hstart hlt_nat
    linarith

/-- Cumulative job cutoff after the first `r` sorted machines under capacity targets `cap`
([Lavi2007], Definition 12.9 step (iii), p. 308). -/
@[expose] noncomputable def aasEndIdx (p : Fin n → ℝ) (cap : Fin m → ℝ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => if h : r < m then aasNextEnd p (aasEndIdx p cap r) (cap ⟨r, h⟩) else n

/-- Every cumulative cutoff `aasEndIdx p cap r` is at most `n`. -/
theorem aasEndIdx_le_n (p : Fin n → ℝ) (cap : Fin m → ℝ) (r : ℕ) :
    aasEndIdx p cap r ≤ n := by
  cases r with
  | zero => exact Nat.zero_le n
  | succ r =>
    simp only [aasEndIdx]
    split_ifs
    · exact aasNextEnd_le_n _ _ _
    · exact le_rfl

/-- `aasEndIdx p cap` is monotone nondecreasing in the machine prefix count `r`. -/
theorem aasEndIdx_mono (p : Fin n → ℝ) (cap : Fin m → ℝ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    aasEndIdx p cap r₁ ≤ aasEndIdx p cap r₂ := by
  induction r₂, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine ih.trans ?_
    simp only [aasEndIdx]
    split_ifs
    · exact start_le_aasNextEnd p (aasEndIdx_le_n p cap k) _
    · exact aasEndIdx_le_n p cap k

/-- Prefix monotonicity of `aasEndIdx`: if `cap₁ l ≤ cap₂ l` for all `l < r`, then
`aasEndIdx p cap₁ r ≤ aasEndIdx p cap₂ r`. -/
private theorem aasEndIdx_mono_of_cap_le {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {cap₁ cap₂ : Fin m → ℝ} {r : ℕ} (hr : r ≤ m)
    (hcap : ∀ l : Fin m, l.val < r → cap₁ l ≤ cap₂ l) :
    aasEndIdx p cap₁ r ≤ aasEndIdx p cap₂ r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    have hrm : r < m := by omega
    have hprev : aasEndIdx p cap₁ r ≤ aasEndIdx p cap₂ r :=
      ih (by omega) fun l hl => hcap l (Nat.lt_succ_of_lt hl)
    simp only [aasEndIdx, hrm, ↓reduceDIte]
    set e₂ := aasNextEnd p (aasEndIdx p cap₂ r) (cap₂ ⟨r, hrm⟩)
    by_cases he₂ : e₂ = n
    · rw [he₂]; exact aasNextEnd_le_n _ _ _
    · have hlt_n : e₂ < n := (aasNextEnd_le_n p _ _).lt_of_ne he₂
      have hstart_le : aasEndIdx p cap₁ r ≤ e₂ :=
        hprev.trans (start_le_aasNextEnd p (aasEndIdx_le_n p cap₂ r) _)
      have ht2 : cap₂ ⟨r, hrm⟩ ≤ prefixSumNat p e₂ - prefixSumNat p (aasEndIdx p cap₂ r) :=
        target_le_of_aasNextEnd_lt p hlt_n
      have hpmono : prefixSumNat p (aasEndIdx p cap₁ r) ≤ prefixSumNat p (aasEndIdx p cap₂ r) :=
        prefixSumNat_mono hp hprev
      have ht1 : cap₁ ⟨r, hrm⟩ ≤ prefixSumNat p e₂ - prefixSumNat p (aasEndIdx p cap₁ r) := by
        linarith [hcap ⟨r, hrm⟩ (Nat.lt_succ_self r)]
      exact aasNextEnd_le_of_target hstart_le hlt_n.le ht1

private theorem sum_cap_le_prefixSumNat_aasEndIdx {p : Fin n → ℝ} (cap : Fin m → ℝ) {r : ℕ}
    (hr : r ≤ m) (hlt : aasEndIdx p cap r < n) :
    (∑ l : Fin m with l.val < r, cap l) ≤ prefixSumNat p (aasEndIdx p cap r) := by
  induction r with
  | zero => simp [prefixSumNat_zero, aasEndIdx]
  | succ r ih =>
    have hrm : r < m := by omega
    have hprev_lt : aasEndIdx p cap r < n :=
      lt_of_le_of_lt (aasEndIdx_mono p cap (Nat.le_succ r)) hlt
    have hih := ih (by omega) hprev_lt
    have hstep : cap ⟨r, hrm⟩ ≤
        prefixSumNat p (aasEndIdx p cap (r + 1)) - prefixSumNat p (aasEndIdx p cap r) := by
      have hlt' : aasNextEnd p (aasEndIdx p cap r) (cap ⟨r, hrm⟩) < n := by
        simpa only [aasEndIdx, hrm, ↓reduceDIte] using hlt
      simpa only [aasEndIdx, hrm, ↓reduceDIte] using target_le_of_aasNextEnd_lt p hlt'
    have hnot : (⟨r, hrm⟩ : Fin m) ∉ Finset.univ.filter fun l : Fin m => l.val < r := by simp
    rw [Finset.filter_fin_lt_succ hrm, Finset.sum_insert hnot]
    linarith

/-- Sorted greedy assignment of Definition 12.9 step (iii) (p. 308): assigns job `j` to the first
sorted machine `r` with `j.val < aasEndIdx p cap (r.val + 1)` (or the last machine if `j` is a
zero-weight trailing job with `aasEndIdx p cap m ≤ j.val`). -/
@[expose] noncomputable def aasAssignSorted [NeZero m] (p : Fin n → ℝ) (cap : Fin m → ℝ)
    (j : Fin n) : Fin m :=
  open Classical in
  if h : (Finset.univ.filter fun r : Fin m => j.val < aasEndIdx p cap (r.val + 1)).Nonempty then
    (Finset.univ.filter fun r : Fin m => j.val < aasEndIdx p cap (r.val + 1)).min' h
  else ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩

/-- Characterization of `aasAssignSorted p cap j = r` for jobs within `aasEndIdx p cap m`. -/
theorem aasAssignSorted_eq_iff_lt [NeZero m] (p : Fin n → ℝ) (cap : Fin m → ℝ)
    {j : Fin n} (hj : j.val < aasEndIdx p cap m) (r : Fin m) :
    aasAssignSorted p cap j = r ↔
      aasEndIdx p cap r.val ≤ j.val ∧ j.val < aasEndIdx p cap (r.val + 1) := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun l : Fin m => j.val < aasEndIdx p cap (l.val + 1)
  have hS_ne : S.Nonempty := by
    refine ⟨⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    dsimp only
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))]
    exact hj
  have hdef : aasAssignSorted p cap j = S.min' hS_ne := by
    simp only [aasAssignSorted, hS_ne, ↓reduceDIte, S]
  rw [hdef]
  constructor
  · intro heq
    have hr_mem : r ∈ S := heq ▸ Finset.min'_mem S hS_ne
    refine ⟨?_, (Finset.mem_filter.mp hr_mem).2⟩
    by_contra hlt
    push Not at hlt
    rcases Nat.eq_zero_or_pos r.val with h0 | hpos
    · rw [h0, aasEndIdx] at hlt; omega
    · let rPrev : Fin m := ⟨r.val - 1, by omega⟩
      have hrPrev_mem : rPrev ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa only [rPrev, Nat.sub_add_cancel hpos] using hlt
      have hle : r ≤ rPrev := heq ▸ Finset.min'_le S rPrev hrPrev_mem
      have : r.val ≤ r.val - 1 := hle
      omega
  · rintro ⟨hlo, hhi⟩
    have hr_mem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhi⟩
    refine le_antisymm (Finset.min'_le S r hr_mem) ?_
    by_contra hlt
    have hmin_lt : S.min' hS_ne < r := not_le.mp hlt
    have hmin_mem : S.min' hS_ne ∈ S := Finset.min'_mem S hS_ne
    have h1 : j.val < aasEndIdx p cap ((S.min' hS_ne).val + 1) := (Finset.mem_filter.mp hmin_mem).2
    have h2 : aasEndIdx p cap ((S.min' hS_ne).val + 1) ≤ aasEndIdx p cap r.val :=
      aasEndIdx_mono p cap hmin_lt
    omega

/-- A trailing job `j` with `aasEndIdx p cap m ≤ j.val` is placed on the last sorted machine
`m - 1`. -/
theorem aasAssignSorted_eq_last_of_le [NeZero m] (p : Fin n → ℝ) (cap : Fin m → ℝ)
    {j : Fin n} (hj : aasEndIdx p cap m ≤ j.val) :
    aasAssignSorted p cap j = ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩ := by
  unfold aasAssignSorted
  refine dite_eq_right fun ⟨r, hr⟩ => ?_
  have hlt := (Finset.mem_filter.mp hr).2
  have hle := aasEndIdx_mono p cap (show r.val + 1 ≤ m from r.isLt)
  omega

/-- Exact sorted work formula for `aasAssignSorted` whenever total capacity covers all jobs
(`∑ j, p j ≤ ∑ r, cap r`): machine `r` gets exact work
`prefixSumNat p (aasEndIdx p cap (r + 1)) - prefixSumNat p (aasEndIdx p cap r)`. -/
private theorem aasWorkSorted_eq [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {cap : Fin m → ℝ} (hcov : ∑ j : Fin n, p j ≤ ∑ r : Fin m, cap r) (r : Fin m) :
    (∑ j : Fin n with aasAssignSorted p cap j = r, p j) =
      prefixSumNat p (aasEndIdx p cap (r.val + 1)) - prefixSumNat p (aasEndIdx p cap r.val) := by
  have hzero_tail : ∀ j : Fin n, aasEndIdx p cap m ≤ j.val → p j = 0 := by
    intro j hj
    have hlt_n : aasEndIdx p cap m < n := lt_of_le_of_lt hj j.isLt
    have hsum_le := sum_cap_le_prefixSumNat_aasEndIdx cap le_rfl hlt_n
    have hflt_univ : (Finset.univ.filter fun l : Fin m => l.val < m) = Finset.univ := by
      ext l; simp
    rw [hflt_univ] at hsum_le
    have htail_sum : ∑ k : Fin n with aasEndIdx p cap m ≤ k.val, p k = 0 := by
      have hadd : prefixSumNat p (aasEndIdx p cap m) +
          ∑ k : Fin n with aasEndIdx p cap m ≤ k.val, p k = ∑ k : Fin n, p k := by
        have hdisj : Disjoint (Finset.univ.filter fun k : Fin n => k.val < aasEndIdx p cap m)
            (Finset.univ.filter fun k : Fin n => aasEndIdx p cap m ≤ k.val) :=
          Finset.disjoint_filter.mpr fun k _ h1 h2 => not_le.mpr h1 h2
        have hunion : (Finset.univ.filter fun k : Fin n => k.val < aasEndIdx p cap m) ∪
            (Finset.univ.filter fun k : Fin n => aasEndIdx p cap m ≤ k.val) = Finset.univ := by
          ext k
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          omega
        rw [prefixSumNat, ← Finset.sum_union hdisj, hunion]
      have hge0 : 0 ≤ ∑ k : Fin n with aasEndIdx p cap m ≤ k.val, p k :=
        Finset.sum_nonneg fun k _ => hp k
      linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hp k)).mp htail_sum j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  rw [prefixSumNat_sub_eq_filter p (aasEndIdx_mono p cap (Nat.le_succ r.val))]
  have hsub : (Finset.univ.filter fun j : Fin n =>
      aasEndIdx p cap r.val ≤ j.val ∧ j.val < aasEndIdx p cap (r.val + 1)) ⊆
      (Finset.univ.filter fun j : Fin n => aasAssignSorted p cap j = r) := by
    intro j hj
    obtain ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hj).2
    have hlt_m : j.val < aasEndIdx p cap m :=
      lt_of_lt_of_le hhi (aasEndIdx_mono p cap (by omega))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
      (aasAssignSorted_eq_iff_lt p cap hlt_m r).mpr ⟨hlo, hhi⟩⟩
  refine (Finset.sum_subset hsub ?_).symm
  intro j hj1 hj2
  have hassign : aasAssignSorted p cap j = r := (Finset.mem_filter.mp hj1).2
  by_cases hlt_m : j.val < aasEndIdx p cap m
  · exact (hj2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j,
      (aasAssignSorted_eq_iff_lt p cap hlt_m r).mp hassign⟩)).elim
  · exact hzero_tail j (not_lt.mp hlt_m)

/-- Upper bound on sorted greedy work for `r.val ≥ 1` (`≤ 2 * T * d r`) and for `r.val = 0`
(`≤ (5 / 4) * T * d 0` when `m ≥ 2` and `d 1 ≤ (1 / 4) * d 0`, or `≤ T * d 0` when `m = 1`). -/
private theorem aasWorkSorted_upper_bound [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {d : Fin m → ℝ} (hd : ∀ r, 0 < d r) (hd_anti : Antitone d)
    (hgap : ∀ r : Fin m, 0 < r.val → d r ≤ (1 / 4 : ℝ) * d ⟨0, NeZero.pos m⟩) (r : Fin m) :
    let T := makespanLB p d
    let cap : Fin m → ℝ := fun l => T * d l
    (r.val = 0 → (∑ j : Fin n with aasAssignSorted p cap j = r, p j) ≤ (5 / 4 : ℝ) * cap r) ∧
      (0 < r.val → (∑ j : Fin n with aasAssignSorted p cap j = r, p j) ≤ 2 * cap r) := by
  intro T cap
  have hT : 0 ≤ T := makespanLB_nonneg hp hd
  have hcov : ∑ j : Fin n, p j ≤ ∑ l : Fin m, cap l := by
    simpa only [cap, Finset.mul_sum] using sum_jobs_le_makespanLB_mul_sum_speeds hp hd
  have hwork := aasWorkSorted_eq hp hcov r
  rw [hwork]
  set e0 := aasEndIdx p cap r.val
  set e1 := aasEndIdx p cap (r.val + 1)
  have he01 : e0 ≤ e1 := aasEndIdx_mono p cap (Nat.le_succ r.val)
  have hcap_nonneg : 0 ≤ cap r := mul_nonneg hT (hd r).le
  -- Handle `e0 = e1` immediately (work = 0).
  rcases he01.eq_or_lt with heq | hlt
  · rw [heq, sub_self]
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  -- Otherwise `e0 < e1 ≤ n`, so `e1 - 1 ≥ e0` and `e1 - 1 < n`.
  have he1_le_n : e1 ≤ n := aasEndIdx_le_n p cap (r.val + 1)
  let jLast : Fin n := ⟨e1 - 1, by omega⟩
  have he1_eq : e1 = jLast.val + 1 := by simp [jLast]; omega
  have hprev_lt : prefixSumNat p jLast.val - prefixSumNat p e0 < cap r := by
    have hlt_next : jLast.val < aasNextEnd p e0 (cap r) := by
      have hsub : e1 - 1 < e1 := Nat.sub_lt (by omega) zero_lt_one
      simpa only [e1, aasEndIdx, r.isLt, ↓reduceDIte, jLast] using hsub
    exact lt_target_of_lt_aasNextEnd p (show e0 ≤ e1 - 1 by omega) hlt_next
  have hdiff_eq : prefixSumNat p e1 - prefixSumNat p e0 =
      (prefixSumNat p jLast.val - prefixSumNat p e0) + p jLast := by
    rw [he1_eq, prefixSumNat_succ p jLast.isLt]; ring
  rw [hdiff_eq]
  obtain ⟨ij, hij_p, hij_pref⟩ := exists_jobLB_minimizer p d jLast
  have hB_le : jobPrefix p jLast ≤ T * speedPrefix d ij :=
    (div_le_iff₀ (speedPrefix_pos hd ij)).mp hij_pref
  constructor
  · intro hr0
    have hr_eq0 : r = ⟨0, NeZero.pos m⟩ := Fin.ext hr0
    have he0_zero : e0 = 0 := by simp [e0, hr0, aasEndIdx]
    by_cases hover : prefixSumNat p e1 ≤ cap r
    · rw [he0_zero, prefixSumNat_zero, sub_zero] at hdiff_eq ⊢
      linarith
    · push Not at hover
      have hsp0 : speedPrefix d ⟨0, NeZero.pos m⟩ = d ⟨0, NeZero.pos m⟩ := by
        have hflt : (Finset.univ.filter fun l : Fin m => l ≤ (⟨0, NeZero.pos m⟩ : Fin m)) =
            {⟨0, NeZero.pos m⟩} := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, Fin.le_def]
          omega
        rw [speedPrefix, hflt, Finset.sum_singleton]
      have hij_pos : 0 < ij.val := by
        by_contra hij0
        have hij_eq : ij = ⟨0, NeZero.pos m⟩ := Fin.ext (by omega)
        rw [hij_eq, hsp0] at hB_le
        rw [← prefixSumNat_eq_jobPrefix, ← he1_eq] at hB_le
        rw [hr_eq0] at hover
        dsimp only [cap] at hover
        linarith
      have hd_ij : d ij ≤ (1 / 4 : ℝ) * d r := hr_eq0 ▸ hgap ij hij_pos
      have hp_last : p jLast ≤ (1 / 4 : ℝ) * cap r := by
        have h1 : p jLast ≤ T * d ij := (div_le_iff₀ (hd ij)).mp hij_p
        have h2 : T * d ij ≤ T * ((1 / 4 : ℝ) * d r) := mul_le_mul_of_nonneg_left hd_ij hT
        dsimp only [cap]; linarith
      linarith
  · intro hr_pos
    rcases (hp jLast).eq_or_lt with hp0 | hp_pos
    · rw [← hp0, add_zero]; linarith
    · -- Show `r ≤ ij` so `d ij ≤ d r` and `p jLast ≤ T * d r = cap r`.
      have he0_lt_n : e0 < n := lt_of_lt_of_le hlt he1_le_n
      have hsum_before : T * speedBefore d r ≤ prefixSumNat p e0 := by
        have h1 := sum_cap_le_prefixSumNat_aasEndIdx cap r.isLt.le he0_lt_n
        simpa only [cap, speedBefore, Finset.mul_sum, Fin.lt_def] using h1
      have hB_gt : T * speedBefore d r < jobPrefix p jLast := by
        rw [← prefixSumNat_eq_jobPrefix, ← he1_eq, he1_eq, prefixSumNat_succ p jLast.isLt]
        have hle_j : prefixSumNat p e0 ≤ prefixSumNat p jLast.val :=
          prefixSumNat_mono hp (by simp [jLast]; omega)
        linarith
      have hr_le_ij : r ≤ ij := by
        by_contra hlt_ij
        have h1 : T * speedPrefix d ij ≤ T * speedBefore d r :=
          mul_le_mul_of_nonneg_left (speedBefore_le_speedPrefix_of_lt hd (not_le.mp hlt_ij)) hT
        linarith
      have hp_last : p jLast ≤ cap r := by
        have h1 : p jLast ≤ T * d ij := (div_le_iff₀ (hd ij)).mp hij_p
        have h2 : T * d ij ≤ T * d r := mul_le_mul_of_nonneg_left (hd_anti hr_le_ij) hT
        exact h1.trans h2
      linarith

end GreedyPrefix

/-! #### Observation 1, Approximation (`5`), Monotonicity (Lem. 12.10), and Theorem 12.11 -/

/-- **Observation 1 of §12.2.1** ([Lavi2007], p. 308): lowering any non-fastest machine's virtual
speed increases `makespanLB` by at most a factor of `5 / 4`. -/
private theorem makespanLB_aas_slow_le {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {i₀ i : M} (hne : i ≠ i₀)
    {s : M → ℝ} (hs : ∀ m, 0 < s m) {β : ℝ} (hβ : 0 < β) :
    haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
    let p := w ∘ descOrderEquiv w
    let d := aasVirtualSpeedFrom i₀ s
    let d' := Function.update d i β
    makespanLB p (d' ∘ descOrderEquiv d') ≤ (5 / 4 : ℝ) * makespanLB p (d ∘ descOrderEquiv d) := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  intro p d d'
  set ed := descOrderEquiv d
  set T := makespanLB p (d ∘ ed)
  have hp : ∀ j, 0 ≤ p j := fun j => hw _
  have hd : ∀ m, 0 < d m := aasVirtualSpeedFrom_pos hs
  have hd_sorted : ∀ r, 0 < (d ∘ ed) r := fun r => hd (ed r)
  have hT0 : 0 ≤ T := makespanLB_nonneg hp hd_sorted
  have hdi : d i ≤ (1 / 4 : ℝ) * d i₀ := aasVirtualSpeedFrom_le_quarter_self hs hne
  have hd'_eq : ∀ m, m ≠ i → d' m = d m := fun m hm => Function.update_of_ne hm _ _
  have hd' : ∀ m, 0 < d' m := fun m => by
    rcases eq_or_ne m i with rfl | hm
    · simpa [d'] using hβ
    · exact hd'_eq m hm ▸ hd m
  -- The fractional schedule of Lemma 12.5 for `T`, indexed by machines.
  let W : Fin (Fintype.card J) → M → ℝ := fun j m => fracJobWork p (d ∘ ed) j (ed.symm m)
  have hW_nonneg : ∀ j m, 0 ≤ W j m := fun j m => fracJobWork_nonneg _ _ _ _
  have hW_sum : ∀ j, ∑ m, W j m = p j := fun j =>
    (Equiv.sum_comp ed.symm _).trans (sum_fracJobWork_eq hp hd_sorted j)
  have hW_job : ∀ j m, 0 < W j m → p j / d m ≤ T := fun j m h => by
    simpa using job_div_speed_le_makespanLB_of_fracJobWork_pos hp hd_sorted
      (antitone_comp_descOrderEquiv d) h
  have hW_load : ∀ m, ∑ j, W j m ≤ T * d m := fun m =>
    (sum_fracJobWork_jobs hp hd_sorted (ed.symm m)).trans_le
      ((min_le_left _ _).trans_eq (by simp only [Function.comp_apply, Equiv.apply_symm_apply, T]))
  -- Move the work of machine `i` onto the fastest machine `i₀`, which is `4` times faster.
  let Y : Fin (Fintype.card J) → M → ℝ := fun j m =>
    if m = i then 0 else if m = i₀ then W j i₀ + W j i else W j m
  have hY_sum : ∀ j, ∑ m, Y j m = p j := fun j => by
    have h : ∀ m, Y j m =
        W j m + (if m = i₀ then W j i else 0) - (if m = i then W j i else 0) := fun m => by
      simp only [Y]; split_ifs <;> simp_all
    simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, add_sub_cancel_right, hW_sum]
  have hY_nonneg : ∀ j m, 0 ≤ Y j m := fun j m => by
    simp only [Y]; split_ifs <;> linarith [hW_nonneg j m, hW_nonneg j i, hW_nonneg j i₀]
  have hY_job : ∀ j m, 0 < Y j m → p j / d' m ≤ 5 / 4 * T := fun j m h => by
    refine le_trans ?_ (by linarith : T ≤ 5 / 4 * T)
    by_cases hmi : m = i
    · simp [Y, hmi] at h
    rw [hd'_eq m hmi]
    by_cases hm0 : m = i₀
    · subst hm0
      simp only [Y, hmi, ↓reduceIte] at h
      rcases (hW_nonneg j m).eq_or_lt with h0 | h0
      · calc p j / d m ≤ p j / d i := div_le_div_of_nonneg_left (hp j) (hd i) (by linarith [hd i])
          _ ≤ T := hW_job j i (by linarith)
      · exact hW_job j m h0
    · simp only [Y, hmi, hm0, ↓reduceIte] at h
      exact hW_job j m h
  have hY_load : ∀ m, ∑ j, Y j m ≤ 5 / 4 * T * d' m := fun m => by
    by_cases hmi : m = i
    · simp only [Y, hmi, ↓reduceIte, Finset.sum_const_zero]
      exact mul_nonneg (by positivity) (hd' i).le
    rw [hd'_eq m hmi]
    by_cases hm0 : m = i₀
    · subst hm0
      simp only [Y, hmi, ↓reduceIte, Finset.sum_add_distrib]
      nlinarith [hW_load m, hW_load i, mul_le_mul_of_nonneg_left hdi hT0]
    · simp only [Y, hmi, hm0, ↓reduceIte]
      nlinarith [hW_load m, mul_nonneg hT0 (hd m).le]
  set ed' := descOrderEquiv d'
  exact makespanLB_le_of_workFeasible hp (antitone_comp_descOrderEquiv w) (fun k => hd' (ed' k))
    (by positivity) (fun j k => Y j (ed' k)) (fun j k => hY_nonneg j _)
    (fun j => (Equiv.sum_comp ed' (Y j)).trans (hY_sum j)) (fun j k => hY_job j _)
    (fun k => hY_load _)

/-- Andelman–Azar–Sorani schedule parameterized by a designated fastest machine `i₀` and speed
vector `s : M → ℝ`. -/
@[expose] noncomputable def aasAllocFrom {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] (w : J → ℝ) (i₀ : M) (s : M → ℝ) (j : J) : M :=
  haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  let d := aasVirtualSpeedFrom i₀ s
  let ed := descOrderEquiv d
  let eJ := descOrderEquiv w
  let p := w ∘ eJ
  let T := makespanLB p (d ∘ ed)
  ed (aasAssignSorted p (fun r => T * (d ∘ ed) r) (eJ.symm j))

/-- The **Andelman–Azar–Sorani deterministic schedule** ([Lavi2007], Definition 12.9, p. 308):
picks the fastest machine `i₀` (breaking ties by `LinearOrder M`), computes virtual speeds `d`,
sorts machines by `(d, index)`, and runs greedy capacity-`T_LB(d) * d_r` assignment. -/
@[expose] noncomputable def aasAlloc {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] (w : J → ℝ) (c : M → ℝ) (j : J) : M :=
  let s : M → ℝ := fun k => (c k)⁻¹
  let i₀ : M := descOrderEquiv s ⟨0, Fintype.card_pos⟩
  aasAllocFrom w i₀ s j

/-- Work assigned to machine `i` under `aasAlloc`. -/
@[expose] noncomputable def aasWork {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] (w : J → ℝ) (c : M → ℝ) (i : M) : ℝ :=
  work w (aasAlloc w c) i

private theorem work_aasAllocFrom_eq_sum {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] (w : J → ℝ) (i₀ : M) (s : M → ℝ) (i : M) :
    haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
    let d := aasVirtualSpeedFrom i₀ s
    let ed := descOrderEquiv d
    let p := w ∘ descOrderEquiv w
    let cap : Fin (Fintype.card M) → ℝ := fun r => makespanLB p (d ∘ ed) * (d ∘ ed) r
    work w (aasAllocFrom w i₀ s) i =
      ∑ j : Fin (Fintype.card J) with aasAssignSorted p cap j = ed.symm i, p j := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  intro d ed p cap
  set eJ := descOrderEquiv w
  rw [work]
  refine (Finset.sum_equiv eJ ?_ ?_).symm
  · intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change aasAssignSorted p cap j = ed.symm i ↔
      ed (aasAssignSorted p cap (eJ.symm (eJ j))) = i
    rw [eJ.symm_apply_apply]
    exact ⟨fun h => by rw [h, ed.apply_symm_apply], fun h => by rw [← h, ed.symm_apply_apply]⟩
  · intro j _; rfl

private theorem work_aasAllocFrom_eq {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {i₀ : M} {s : M → ℝ}
    (hs : ∀ m, 0 < s m) (i : M) :
    haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
    let d := aasVirtualSpeedFrom i₀ s
    let ed := descOrderEquiv d
    let p := w ∘ descOrderEquiv w
    let T := makespanLB p (d ∘ ed)
    let cap : Fin (Fintype.card M) → ℝ := fun r => T * (d ∘ ed) r
    work w (aasAllocFrom w i₀ s) i =
      prefixSumNat p (aasEndIdx p cap ((ed.symm i).val + 1)) -
        prefixSumNat p (aasEndIdx p cap (ed.symm i).val) := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  intro d ed p T cap
  set eJ := descOrderEquiv w
  rw [work_aasAllocFrom_eq_sum w i₀ s i]
  have hcov : ∑ j : Fin (Fintype.card J), p j ≤ ∑ r : Fin (Fintype.card M), cap r := by
    have := sum_jobs_le_makespanLB_mul_sum_speeds (p := p) (s := d ∘ ed) (fun j => hw (eJ j))
      (fun r => aasVirtualSpeedFrom_pos hs (ed r))
    simpa only [cap, Finset.mul_sum] using this
  exact aasWorkSorted_eq (fun j => hw (eJ j)) hcov (ed.symm i)

private theorem work_aasAllocFrom_bounds {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {i₀ : M} {s : M → ℝ}
    (hs : ∀ m, 0 < s m) (i : M) :
    haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
    let d := aasVirtualSpeedFrom i₀ s
    let ed := descOrderEquiv d
    let T := makespanLB (w ∘ descOrderEquiv w) (d ∘ ed)
    (i = i₀ → work w (aasAllocFrom w i₀ s) i ≤ (5 / 4 : ℝ) * (T * d i)) ∧
      (i ≠ i₀ → work w (aasAllocFrom w i₀ s) i ≤ 2 * (T * d i)) := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  intro d ed T
  set eJ := descOrderEquiv w
  set p := w ∘ eJ
  set cap : Fin (Fintype.card M) → ℝ := fun r => T * (d ∘ ed) r
  have hed0 : ed ⟨0, Fintype.card_pos⟩ = i₀ := descOrderEquiv_aasVirtualSpeedFrom_zero hs
  have hgap : ∀ r : Fin (Fintype.card M), 0 < r.val →
      (d ∘ ed) r ≤ (1 / 4 : ℝ) * (d ∘ ed) ⟨0, Fintype.card_pos⟩ := fun r hr => by
    simp only [Function.comp_apply, hed0]
    have hne : ed r ≠ i₀ := fun heq => by
      have hval : r.val = 0 := congrArg Fin.val (ed.injective (heq.trans hed0.symm))
      omega
    exact aasVirtualSpeedFrom_le_quarter_self hs hne
  rw [work_aasAllocFrom_eq_sum w i₀ s i]
  obtain ⟨h0, hpos⟩ := aasWorkSorted_upper_bound (p := p) (d := d ∘ ed) (fun j => hw (eJ j))
    (fun r => aasVirtualSpeedFrom_pos hs (ed r)) (antitone_comp_descOrderEquiv d) hgap (ed.symm i)
  have hcap_i : T * (d ∘ ed) (ed.symm i) = T * d i := by simp
  constructor
  · intro hi
    have hr0 : (ed.symm i).val = 0 := by
      have : ed.symm i = ⟨0, Fintype.card_pos⟩ := by rw [hi, ← hed0, ed.symm_apply_apply]
      simp [this]
    have h0' := h0 hr0
    change ∑ j with aasAssignSorted p cap j = ed.symm i, p j ≤ (5 / 4 : ℝ) * cap (ed.symm i) at h0'
    rwa [show cap (ed.symm i) = T * d i from hcap_i] at h0'
  · intro hne
    have hrpos : 0 < (ed.symm i).val := by
      by_contra h0'
      have hv : (ed.symm i).val = 0 := by omega
      have : ed.symm i = ⟨0, Fintype.card_pos⟩ := Fin.ext hv
      exact hne (by rw [← ed.apply_symm_apply i, this, hed0])
    have hpos' := hpos hrpos
    change ∑ j with aasAssignSorted p cap j = ed.symm i, p j ≤ 2 * cap (ed.symm i) at hpos'
    rwa [show cap (ed.symm i) = T * d i from hcap_i] at hpos'

/-- **Theorem 12.11 (`5`-approximation, makespan-lower-bound form)** ([Lavi2007], §12.2.1,
pp. 308–309): `aasAlloc w c` achieves makespan at most `5 * makespanLBOf w c` (the polynomial-time
clause is omitted and tracked under `#7789`). -/
theorem relatedMakespan_aasAlloc_le_makespanLBOf {M J : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {c : M → ℝ}
    (hc : c ∈ posCosts) :
    relatedMakespan w c (aasAlloc w c) ≤ 5 * makespanLBOf w c := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  rw [relatedMakespan_le_iff]
  intro i
  set s : M → ℝ := fun k => (c k)⁻¹
  have hs : ∀ m, 0 < s m := fun m => inv_pos.mpr (hc m)
  set i₀ : M := descOrderEquiv s ⟨0, Fintype.card_pos⟩
  have hmax : ∀ m, s m ≤ s i₀ := descOrderEquiv_zero_max s
  set d := aasVirtualSpeedFrom i₀ s
  set ed := descOrderEquiv d
  set p := w ∘ descOrderEquiv w
  set Td := makespanLB p (d ∘ ed)
  set Ts := makespanLB p (s ∘ descOrderEquiv s)
  -- `Td ≤ (5 / 2) * Ts` since `(2 / 5) * s m ≤ d m` for all `m`.
  have hTd_le : Td ≤ (5 / 2 : ℝ) * Ts := by
    have hscaled : makespanLB p (fun k => (2 / 5 : ℝ) * (s ∘ descOrderEquiv s) k) =
        Ts / (2 / 5 : ℝ) := makespanLB_const_mul p (s ∘ descOrderEquiv s) (by norm_num)
    have hle_scaled : Td ≤ makespanLB p (fun k => (2 / 5 : ℝ) * (s ∘ descOrderEquiv s) k) := by
      refine makespanLB_anti_of_le (fun j => hw _) (fun k => mul_pos (by norm_num) (hs _)) ?_
      intro k
      have hmono := descOrderEquiv_mono_of_le (two_fifths_mul_le_aasVirtualSpeedFrom hs hmax) k
      rw [descOrderEquiv_const_mul s (by norm_num : (0 : ℝ) < 2 / 5)] at hmono
      exact hmono
    rw [hscaled] at hle_scaled
    linarith
  obtain ⟨hb0, hbne⟩ := work_aasAllocFrom_bounds (i₀ := i₀) hw hs i
  have hci : c i * s i = 1 := mul_inv_cancel₀ (hc i).ne'
  have hTd0 : 0 ≤ Td := makespanLB_nonneg (fun j => hw _) fun r => aasVirtualSpeedFrom_pos hs (ed r)
  change c i * work w (aasAllocFrom w i₀ s) i ≤ 5 * Ts
  have hw_le : work w (aasAllocFrom w i₀ s) i ≤ 2 * Td * s i := by
    by_cases hi0 : i = i₀
    · have hdi : d i = (8 / 5 : ℝ) * s i := by simp [d, aasVirtualSpeedFrom, hi0]
      have h0 := hb0 hi0
      change work w (aasAllocFrom w i₀ s) i ≤ (5 / 4 : ℝ) * (Td * d i) at h0
      rw [hdi] at h0
      linarith
    · have hdi_le : d i ≤ s i := aasVirtualSpeedFrom_le_of_ne hs hi0
      have h1 := hbne hi0
      change work w (aasAllocFrom w i₀ s) i ≤ 2 * (Td * d i) at h1
      have h2 : Td * d i ≤ Td * s i := mul_le_mul_of_nonneg_left hdi_le hTd0
      linarith
  calc c i * work w (aasAllocFrom w i₀ s) i
    _ ≤ c i * (2 * Td * s i) := mul_le_mul_of_nonneg_left hw_le (hc i).le
    _ = 2 * Td * (c i * s i) := by ring
    _ = 2 * Td := by rw [hci, mul_one]
    _ ≤ 5 * Ts := by linarith

/-- **Theorem 12.11 (`5`-approximation)** ([Lavi2007], §12.2.1, pp. 308–309):
`aasAlloc w c` achieves makespan at most `5 * optRelatedMakespan w c` (proved via
`relatedMakespan_aasAlloc_le_makespanLBOf` and `makespanLBOf_le_optRelatedMakespan`; the
polynomial-time clause is omitted and tracked under `#7789`). -/
theorem relatedMakespan_aasAlloc_le {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {c : M → ℝ} (hc : c ∈ posCosts) :
    relatedMakespan w c (aasAlloc w c) ≤ 5 * optRelatedMakespan w c :=
  (relatedMakespan_aasAlloc_le_makespanLBOf hw hc).trans
    (mul_le_mul_of_nonneg_left (makespanLBOf_le_optRelatedMakespan hw hc) (by norm_num))

/-- If machine `i` does not exhaust the job list under `aasAllocFrom w i₀ s`, its assigned work is
at least its capacity `makespanLB * aasVirtualSpeedFrom i₀ s i`. -/
private theorem mul_le_work_aasAllocFrom_of_lt {M J : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {i₀ : M} {s : M → ℝ}
    (hs : ∀ m, 0 < s m) (i : M)
    (hfull :
      haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
      let d := aasVirtualSpeedFrom i₀ s
      let ed := descOrderEquiv d
      let p := w ∘ descOrderEquiv w
      aasEndIdx p (fun r => makespanLB p (d ∘ ed) * (d ∘ ed) r) ((ed.symm i).val + 1) <
        Fintype.card J) :
    haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
    let d := aasVirtualSpeedFrom i₀ s
    let ed := descOrderEquiv d
    makespanLB (w ∘ descOrderEquiv w) (d ∘ ed) * d i ≤ work w (aasAllocFrom w i₀ s) i := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  intro d ed
  set p := w ∘ descOrderEquiv w
  set cap : Fin (Fintype.card M) → ℝ := fun r => makespanLB p (d ∘ ed) * (d ∘ ed) r
  rw [work_aasAllocFrom_eq hw hs i]
  change makespanLB p (d ∘ ed) * d i ≤
    prefixSumNat p (aasEndIdx p cap ((ed.symm i).val + 1)) -
      prefixSumNat p (aasEndIdx p cap (ed.symm i).val)
  change aasEndIdx p cap ((ed.symm i).val + 1) < Fintype.card J at hfull
  have hlt' : aasNextEnd p (aasEndIdx p cap (ed.symm i).val) (cap (ed.symm i)) <
      Fintype.card J := by
    simpa only [aasEndIdx, (ed.symm i).isLt, ↓reduceDIte] using hfull
  have hstep : aasEndIdx p cap ((ed.symm i).val + 1) =
      aasNextEnd p (aasEndIdx p cap (ed.symm i).val) (cap (ed.symm i)) := by
    simp only [aasEndIdx, (ed.symm i).isLt, ↓reduceDIte]
  have hcap_eq : cap (ed.symm i) = makespanLB p (d ∘ ed) * d i := by simp [cap]
  rw [hstep, ← hcap_eq]
  exact target_le_of_aasNextEnd_lt p hlt'

/-- Case A of Lemma 12.10: when the designated fastest machine `i₀` slows down to `x ≤ s i₀`, its
assigned work under `aasAllocFrom w i₀` does not increase. -/
private theorem aasWorkFrom_mono_fastest {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {i₀ : M} {s : M → ℝ}
    (hs : ∀ m, 0 < s m) {x : ℝ} (hx : 0 < x) (hxle : x ≤ s i₀) :
    work w (aasAllocFrom w i₀ (Function.update s i₀ x)) i₀ ≤ work w (aasAllocFrom w i₀ s) i₀ := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  set s' := Function.update s i₀ x
  have hs' : ∀ m, 0 < s' m := fun m => by
    rcases eq_or_ne m i₀ with rfl | hne
    · simpa [s'] using hx
    · simpa [s', Function.update_of_ne hne] using hs m
  set d := aasVirtualSpeedFrom i₀ s
  set d' := aasVirtualSpeedFrom i₀ s'
  set ed := descOrderEquiv d
  set ed' := descOrderEquiv d'
  set p := w ∘ descOrderEquiv w
  set T := makespanLB p (d ∘ ed)
  set T' := makespanLB p (d' ∘ ed')
  set γ := x / s i₀
  have hγ : 0 < γ := div_pos hx (hs i₀)
  obtain ⟨hd'_self, hd'_ge⟩ := aasVirtualSpeedFrom_update_fastest_ge hs hx hxle
  have hT'_le : T' ≤ T / γ :=
    makespanLB_le_div_of_mul_le (fun j => hw _) (aasVirtualSpeedFrom_pos hs) hγ hd'_ge
  have hcap0_le : T' * d' i₀ ≤ T * d i₀ := by
    have hd'_eq : d' i₀ = γ * d i₀ := hd'_self
    rw [hd'_eq]
    calc T' * (γ * d i₀)
      _ ≤ (T / γ) * (γ * d i₀) :=
          mul_le_mul_of_nonneg_right hT'_le (mul_pos hγ (aasVirtualSpeedFrom_pos hs i₀)).le
      _ = T * d i₀ := by field_simp [hγ.ne']
  rw [work_aasAllocFrom_eq hw hs' i₀, work_aasAllocFrom_eq hw hs i₀]
  have hed0 : ed ⟨0, Fintype.card_pos⟩ = i₀ := descOrderEquiv_aasVirtualSpeedFrom_zero (i₀ := i₀) hs
  have hed'0 : ed' ⟨0, Fintype.card_pos⟩ = i₀ :=
    descOrderEquiv_aasVirtualSpeedFrom_zero (i₀ := i₀) hs'
  have hr0 : ed.symm i₀ = ⟨0, Fintype.card_pos⟩ := by rw [← hed0, ed.symm_apply_apply]
  have hr0' : ed'.symm i₀ = ⟨0, Fintype.card_pos⟩ := by rw [← hed'0, ed'.symm_apply_apply]
  change prefixSumNat p (aasEndIdx p (fun r => T' * (d' ∘ ed') r) ((ed'.symm i₀).val + 1)) -
      prefixSumNat p (aasEndIdx p (fun r => T' * (d' ∘ ed') r) (ed'.symm i₀).val) ≤
    prefixSumNat p (aasEndIdx p (fun r => T * (d ∘ ed) r) ((ed.symm i₀).val + 1)) -
      prefixSumNat p (aasEndIdx p (fun r => T * (d ∘ ed) r) (ed.symm i₀).val)
  rw [hr0, hr0']
  simp only [aasEndIdx, prefixSumNat_zero, sub_zero, Fintype.card_pos, ↓reduceDIte]
  refine prefixSumNat_mono (fun j => hw _) ?_
  have hcap_le : ∀ l : Fin (Fintype.card M), l.val < 1 →
      T' * (d' ∘ ed') l ≤ T * (d ∘ ed) l := fun l hl => by
    have hl0 : l = ⟨0, Fintype.card_pos⟩ := Fin.ext (Nat.lt_one_iff.mp hl)
    rw [hl0]
    simp only [Function.comp_apply, hed0, hed'0]
    exact hcap0_le
  simpa only [aasEndIdx, Fintype.card_pos, ↓reduceDIte] using
    aasEndIdx_mono_of_cap_le (p := p) (fun j => hw _) (r := 1) Fintype.card_pos hcap_le

/-- Case B of Lemma 12.10: when a non-fastest machine `i ≠ i₀` slows down to `x ≤ s i`, its
assigned work under `aasAllocFrom w i₀` does not increase. -/
private theorem aasWorkFrom_mono_nonfastest {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {i₀ i : M} (hne : i ≠ i₀)
    {s : M → ℝ} (hs : ∀ m, 0 < s m) {x : ℝ} (hx : 0 < x) (hxle : x ≤ s i) :
    work w (aasAllocFrom w i₀ (Function.update s i x)) i ≤ work w (aasAllocFrom w i₀ s) i := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  set s' := Function.update s i x
  have hs' : ∀ m, 0 < s' m := fun m => by
    rcases eq_or_ne m i with rfl | hmi
    · simpa [s'] using hx
    · simpa [s', Function.update_of_ne hmi] using hs m
  set d := aasVirtualSpeedFrom i₀ s
  set d' := aasVirtualSpeedFrom i₀ s'
  obtain ⟨hd'_other, hd'_cases⟩ := aasVirtualSpeedFrom_update_ne_cases hs hne hx hxle
  rcases hd'_cases with hd'_eq | hd'_drop
  · have hdeq : d' = d := funext fun m =>
      (eq_or_ne m i).elim (fun h => h ▸ hd'_eq) (hd'_other m)
    rw [work_aasAllocFrom_eq hw hs' i, work_aasAllocFrom_eq hw hs i]
    simp only [d', d] at hdeq
    simp only [hdeq, le_rfl]
  · have hd'_upd : d' = Function.update d i (d' i) := funext fun m => by
      rcases eq_or_ne m i with rfl | hmi
      · simp
      · rw [Function.update_of_ne hmi]; exact hd'_other m hmi
    have hd_pos : 0 < d i := aasVirtualSpeedFrom_pos hs i
    have hd'_pos : 0 < d' i := aasVirtualSpeedFrom_pos hs' i
    have hd'_lt : d' i < d i := by linarith
    set ed := descOrderEquiv d
    set ed' := descOrderEquiv d'
    set p := w ∘ descOrderEquiv w
    set T := makespanLB p (d ∘ ed)
    set T' := makespanLB p (d' ∘ ed')
    set cap : Fin (Fintype.card M) → ℝ := fun r => T * (d ∘ ed) r
    set cap' : Fin (Fintype.card M) → ℝ := fun r => T' * (d' ∘ ed') r
    have hp : ∀ j, 0 ≤ p j := fun j => hw _
    have hT0 : 0 ≤ T := makespanLB_nonneg hp fun r => aasVirtualSpeedFrom_pos hs (ed r)
    have hT_le_T' : T ≤ T' :=
      makespanLB_anti_of_le hp (fun r => aasVirtualSpeedFrom_pos hs' (ed' r))
        (descOrderEquiv_mono_of_le fun m => by
          rw [hd'_upd]
          rcases eq_or_ne m i with rfl | hmi
          · simpa using hd'_lt.le
          · simp [Function.update_of_ne hmi])
    have hT'_le : T' ≤ (5 / 4 : ℝ) * T := by
      have h := makespanLB_aas_slow_le hw hne hs hd'_pos
      change makespanLB p (Function.update d i (d' i) ∘
        descOrderEquiv (Function.update d i (d' i))) ≤ (5 / 4 : ℝ) * T at h
      rwa [← hd'_upd] at h
    by_cases hfull : aasEndIdx p cap ((ed.symm i).val + 1) < Fintype.card J
    · have hge : T * d i ≤ work w (aasAllocFrom w i₀ s) i :=
        mul_le_work_aasAllocFrom_of_lt (i₀ := i₀) hw hs i hfull
      have hle : work w (aasAllocFrom w i₀ s') i ≤ 2 * (T' * d' i) :=
        (work_aasAllocFrom_bounds hw hs' i).2 hne
      have h1 : T' * d' i ≤ ((5 / 4 : ℝ) * T) * ((2 / 5 : ℝ) * d i) :=
        mul_le_mul hT'_le hd'_drop hd'_pos.le (by positivity)
      linarith
    · have he1_eq : aasEndIdx p cap ((ed.symm i).val + 1) = Fintype.card J :=
        le_antisymm (aasEndIdx_le_n p cap _) (not_lt.mp hfull)
      obtain ⟨hpref_eq, hrank_le⟩ := descOrderEquiv_update_prefix_eq hd'_lt
      have hed'_eq : ed' = descOrderEquiv (Function.update d i (d' i)) :=
        congrArg descOrderEquiv hd'_upd
      have hcap_le : ∀ l : Fin (Fintype.card M), l.val < (ed.symm i).val → cap l ≤ cap' l := by
        intro l hl
        have hne_l : ed l ≠ i := fun h => (show l < ed.symm i from hl).ne
          (by rw [← h, ed.symm_apply_apply])
        have hd_eq : (d' ∘ ed') l = (d ∘ ed) l := by
          simp only [Function.comp_apply, hed'_eq, hpref_eq l hl]
          rw [hd'_upd, Function.update_of_ne hne_l]
        simp only [cap, cap', hd_eq]
        exact mul_le_mul_of_nonneg_right hT_le_T' (aasVirtualSpeedFrom_pos hs (ed l)).le
      have hstart_le : aasEndIdx p cap (ed.symm i).val ≤ aasEndIdx p cap' (ed'.symm i).val :=
        (aasEndIdx_mono_of_cap_le hp (ed.symm i).isLt.le hcap_le).trans
          (aasEndIdx_mono p cap' (hed'_eq ▸ hrank_le))
      rw [work_aasAllocFrom_eq hw hs' i, work_aasAllocFrom_eq hw hs i]
      change prefixSumNat p (aasEndIdx p cap' ((ed'.symm i).val + 1)) -
          prefixSumNat p (aasEndIdx p cap' (ed'.symm i).val) ≤
        prefixSumNat p (aasEndIdx p cap ((ed.symm i).val + 1)) -
          prefixSumNat p (aasEndIdx p cap (ed.symm i).val)
      rw [he1_eq]
      linarith [prefixSumNat_mono hp (aasEndIdx_le_n p cap' ((ed'.symm i).val + 1)),
        prefixSumNat_mono hp hstart_le]

/-- Bridge step of Case C of Lemma 12.10: when `s i₁ = s i₂` (both maximal), switching the
designated fastest machine from `i₁` to `i₂` does not increase machine `i₁`'s assigned work. -/
private theorem aasWorkFrom_swap_fastest {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {i₁ i₂ : M} (hne : i₁ ≠ i₂)
    {s : M → ℝ} (hs : ∀ m, 0 < s m) (heq : s i₁ = s i₂) :
    work w (aasAllocFrom w i₂ s) i₁ ≤ work w (aasAllocFrom w i₁ s) i₁ := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  set d₁ := aasVirtualSpeedFrom i₁ s
  set d₂ := aasVirtualSpeedFrom i₂ s
  set e₁ := descOrderEquiv d₁
  set e₂ := descOrderEquiv d₂
  set p := w ∘ descOrderEquiv w
  set T₁ := makespanLB p (d₁ ∘ e₁)
  set T₂ := makespanLB p (d₂ ∘ e₂)
  have hT_eq : T₂ = T₁ := by
    have hcomp : d₂ = d₁ ∘ Equiv.swap i₁ i₂ := funext (aasVirtualSpeedFrom_swap hs heq)
    have hsorted : d₂ ∘ e₂ = d₁ ∘ e₁ := funext fun k => by
      dsimp only [e₂, e₁, Function.comp_apply]
      rw [hcomp]
      exact descOrderEquiv_comp_equiv d₁ (Equiv.swap i₁ i₂) k
    simp only [T₂, T₁, hsorted]
  set cap₁ : Fin (Fintype.card M) → ℝ := fun r => T₁ * (d₁ ∘ e₁) r
  have he1_0 : e₁ ⟨0, Fintype.card_pos⟩ = i₁ :=
    descOrderEquiv_aasVirtualSpeedFrom_zero (i₀ := i₁) hs
  have hr0 : e₁.symm i₁ = ⟨0, Fintype.card_pos⟩ := by rw [← he1_0, e₁.symm_apply_apply]
  by_cases hfull : aasEndIdx p cap₁ 1 < Fintype.card J
  · have hge : T₁ * d₁ i₁ ≤ work w (aasAllocFrom w i₁ s) i₁ := by
      refine mul_le_work_aasAllocFrom_of_lt (i₀ := i₁) hw hs i₁ ?_
      change aasEndIdx p cap₁ ((e₁.symm i₁).val + 1) < Fintype.card J
      simpa only [hr0] using hfull
    have hle : work w (aasAllocFrom w i₂ s) i₁ ≤ 2 * (T₂ * d₂ i₁) :=
      (work_aasAllocFrom_bounds hw hs i₁).2 hne
    have hd1 : d₁ i₁ = (8 / 5 : ℝ) * s i₁ := by simp [d₁, aasVirtualSpeedFrom]
    have hd2 : d₂ i₁ = (2 / 5 : ℝ) * s i₁ := by
      have hexp : aasExponent (s i₂) (s i₁) = 1 :=
        aasExponent_eq_one_of_ge (hs i₂) (hs i₁) (by linarith [hs i₁])
      simp only [d₂, aasVirtualSpeedFrom, hne, ↓reduceIte]
      rw [hexp, pow_one, ← heq]
      ring
    have hT1_nonneg : 0 ≤ T₁ :=
      makespanLB_nonneg (fun j => hw _) fun r => aasVirtualSpeedFrom_pos hs (e₁ r)
    rw [hT_eq, hd2] at hle
    rw [hd1] at hge
    nlinarith [hs i₁]
  · have hp : ∀ j, 0 ≤ p j := fun j => hw (descOrderEquiv w j)
    have he1_eq : aasEndIdx p cap₁ 1 = Fintype.card J :=
      le_antisymm (aasEndIdx_le_n p cap₁ 1) (not_lt.mp hfull)
    have hall : work w (aasAllocFrom w i₁ s) i₁ = prefixSumNat p (Fintype.card J) := by
      rw [work_aasAllocFrom_eq hw hs i₁]
      change prefixSumNat p (aasEndIdx p cap₁ ((e₁.symm i₁).val + 1)) -
          prefixSumNat p (aasEndIdx p cap₁ (e₁.symm i₁).val) = prefixSumNat p (Fintype.card J)
      rw [hr0]
      change prefixSumNat p (aasEndIdx p cap₁ 1) - prefixSumNat p (aasEndIdx p cap₁ 0) = _
      rw [he1_eq, aasEndIdx, prefixSumNat_zero, sub_zero]
    rw [hall, work_aasAllocFrom_eq hw hs i₁]
    set cap₂ : Fin (Fintype.card M) → ℝ := fun r => T₂ * (d₂ ∘ e₂) r
    have hge0 : 0 ≤ prefixSumNat p (aasEndIdx p cap₂ (e₂.symm i₁).val) :=
      prefixSumNat_zero p ▸ prefixSumNat_mono hp (Nat.zero_le _)
    have hleN : prefixSumNat p (aasEndIdx p cap₂ ((e₂.symm i₁).val + 1)) ≤
        prefixSumNat p (Fintype.card J) :=
      prefixSumNat_mono hp (aasEndIdx_le_n p cap₂ ((e₂.symm i₁).val + 1))
    change prefixSumNat p (aasEndIdx p cap₂ ((e₂.symm i₁).val + 1)) -
        prefixSumNat p (aasEndIdx p cap₂ (e₂.symm i₁).val) ≤ prefixSumNat p (Fintype.card J)
    linarith

/-- **Lemma 12.10** ([Lavi2007], §12.2.1, p. 309): the Andelman–Azar–Sorani deterministic work
rule `aasWork w` is antitone in each machine's unit cost `c i` (equivalently, monotone
nondecreasing in its speed `s i = 1 / c i`). -/
theorem aasWork_isAntitoneWork {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    IsAntitoneWork (aasWork (M := M) (J := J) w) := by
  refine isAntitoneWork_of_inv_mono (g := fun s i =>
    work w (aasAllocFrom w (descOrderEquiv s ⟨0, Fintype.card_pos⟩) s) i)
    fun sa hsa i x hx hlt_s => ?_
  set sb := Function.update sa i x
  have hsb : ∀ k, 0 < sb k := fun k => by
    rcases eq_or_ne k i with rfl | hne
    · simpa [sb] using hx
    · simpa [sb, Function.update_of_ne hne] using hsa k
  set ia := descOrderEquiv sa ⟨0, Fintype.card_pos⟩
  set ib := descOrderEquiv sb ⟨0, Fintype.card_pos⟩
  by_cases hia : i = ia
  · rw [← hia]
    by_cases hib : i = ib
    · rw [← hib]
      exact aasWorkFrom_mono_fastest hw hsa hx hlt_s.le
    · have hsib_le : sa ib ≤ sa i := hia ▸ descOrderEquiv_zero_max sa ib
      have hx_le_sib : x ≤ sa ib := by
        have h1 : sb i ≤ sb ib := descOrderEquiv_zero_max sb i
        rw [show sb i = x from Function.update_self ..,
          show sb ib = sa ib from Function.update_of_ne (Ne.symm hib) ..] at h1
        exact h1
      set sMid := Function.update sa i (sa ib)
      have hsMid : ∀ m, 0 < sMid m := fun m => by
        rcases eq_or_ne m i with rfl | hmi
        · simpa [sMid] using hsa ib
        · simpa [sMid, Function.update_of_ne hmi] using hsa m
      have hsMid_eq : sMid i = sMid ib := by
        simp [sMid, Function.update_of_ne (Ne.symm hib)]
      have hsb_mid : sb = Function.update sMid i x := by simp [sb, sMid]
      have hstep1 : work w (aasAllocFrom w i sMid) i ≤ work w (aasAllocFrom w i sa) i :=
        aasWorkFrom_mono_fastest hw hsa (hsa ib) hsib_le
      have hstep2 : work w (aasAllocFrom w ib sMid) i ≤ work w (aasAllocFrom w i sMid) i :=
        aasWorkFrom_swap_fastest hw hib hsMid hsMid_eq
      have hstep3 : work w (aasAllocFrom w ib sb) i ≤ work w (aasAllocFrom w ib sMid) i := by
        rw [hsb_mid]
        exact aasWorkFrom_mono_nonfastest hw hib hsMid hx (by simpa [sMid] using hx_le_sib)
      exact hstep3.trans (hstep2.trans hstep1)
  · have hib_eq : ib = ia := by
      have hmax_ia : ∀ m, sb m ≤ sb ia := fun m => by
        by_cases hmi : m = i
        · rw [hmi, show sb i = x from Function.update_self ..,
            show sb ia = sa ia from Function.update_of_ne (Ne.symm hia) ..]
          exact hlt_s.le.trans (descOrderEquiv_zero_max sa i)
        · rw [show sb m = sa m from Function.update_of_ne hmi ..,
            show sb ia = sa ia from Function.update_of_ne (Ne.symm hia) ..]
          exact descOrderEquiv_zero_max sa m
      have hsb_eq_max : sb ib = sb ia :=
        le_antisymm (hmax_ia ib) (descOrderEquiv_zero_max sb ia)
      have hle1 : ib ≤ ia := descOrderEquiv_zero_tie sb hsb_eq_max.symm
      have hib_ne_i : ib ≠ i := by
        intro heq
        rw [heq, show sb i = x from Function.update_self ..,
          show sb ia = sa ia from Function.update_of_ne (Ne.symm hia) ..] at hsb_eq_max
        have := descOrderEquiv_zero_max sa i
        linarith
      have hsa_eq_max : sa ib = sa ia := by
        simpa only [sb, Function.update_of_ne hib_ne_i,
          Function.update_of_ne (Ne.symm hia)] using hsb_eq_max
      have hle2 : ia ≤ ib := descOrderEquiv_zero_tie sa hsa_eq_max
      exact le_antisymm hle1 hle2
    rw [hib_eq]
    exact aasWorkFrom_mono_nonfastest hw hia hsa hx hlt_s.le

/-- With at least two machines (`[Nontrivial M]`), `aasWork w` assigns zero work to machine `i`
whenever `c i` is sufficiently large. -/
theorem aasWork_eq_zero_of_large_cost {M J : Type*} [Fintype M] [LinearOrder M] [Nontrivial M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {c : M → ℝ}
    (hc : c ∈ posCosts) (i : M) :
    ∃ C : ℝ, ∀ x : ℝ, C < x → aasWork w (Function.update c i x) i = 0 := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨k₀, hk₀⟩ := exists_ne i
  set p := w ∘ descOrderEquiv w
  have hp : ∀ j, 0 ≤ p j := fun j => hw _
  rcases eq_zero_or_exists_max_pos hp with hp0 | ⟨jStar, hjStar_pos, hP_eq⟩
  · refine ⟨0, fun x _ => ?_⟩
    have hw0 : ∀ j : J, w j = 0 := fun j => by
      simpa [p] using hp0 ((descOrderEquiv w).symm j)
    simp [aasWork, work, hw0]
  · refine ⟨largeCostThreshold p jStar c k₀ (2 / 5), fun x hx => ?_⟩
    have hcMax_pos : 0 < Finset.univ.sup' Finset.univ_nonempty c :=
      (hc i).trans_le (Finset.le_sup' c (Finset.mem_univ i))
    have hx_gt_cMax : (2 / 5 : ℝ)⁻¹ * Finset.univ.sup' Finset.univ_nonempty c < x :=
      (le_max_left _ _).trans_lt hx
    have hx_pos : 0 < x := (mul_pos (by norm_num) hcMax_pos).trans hx_gt_cMax
    set cx := Function.update c i x
    set sx : M → ℝ := fun r => (cx r)⁻¹
    have hsx : ∀ r, 0 < sx r := fun r => inv_pos.mpr (update_mem_posCosts hc i hx_pos r)
    set i₀ : M := descOrderEquiv sx ⟨0, Fintype.card_pos⟩
    have hmax : ∀ m, sx m ≤ sx i₀ := descOrderEquiv_zero_max sx
    have hi_ne_i0 : i ≠ i₀ := fun heq => by
      have hle := hmax k₀
      rw [← heq] at hle
      simp only [sx, cx, Function.update_self, Function.update_of_ne hk₀] at hle
      have hck : c k₀ < x := by
        have := Finset.le_sup' c (Finset.mem_univ k₀)
        norm_num at hx_gt_cMax
        linarith
      linarith [inv_strictAnti₀ (hc k₀) hck]
    set d := aasVirtualSpeedFrom i₀ sx
    set ed := descOrderEquiv d
    have hP_le := sum_jobs_le_makespanLB_mul_speedBefore_of_large_cost hp hjStar_pos hP_eq hc hk₀
      (by norm_num : (0 : ℝ) < 2 / 5) hx (aasVirtualSpeedFrom_pos hsx)
      (by simpa only [sx, cx, Function.update_self] using aasVirtualSpeedFrom_le_of_ne hsx hi_ne_i0)
      (fun r hr => by
        simpa only [sx, cx, Function.update_of_ne hr] using
          two_fifths_mul_le_aasVirtualSpeedFrom hsx hmax r)
    set cap : Fin (Fintype.card M) → ℝ := fun r => makespanLB p (d ∘ ed) * (d ∘ ed) r
    have hP_le_before : ∑ j, p j ≤ ∑ l : Fin (Fintype.card M) with l.val < (ed.symm i).val, cap l :=
      by simpa only [cap, speedBefore, Finset.mul_sum, Fin.lt_def] using hP_le
    have hle_P (k : ℕ) : prefixSumNat p (aasEndIdx p cap k) ≤ ∑ j, p j := by
      rw [← prefixSumNat_ge_n p le_rfl]
      exact prefixSumNat_mono hp (aasEndIdx_le_n p cap k)
    have hpref_eq_P : prefixSumNat p (aasEndIdx p cap (ed.symm i).val) = ∑ j, p j := by
      by_cases hlt : aasEndIdx p cap (ed.symm i).val < Fintype.card J
      · exact le_antisymm (hle_P _)
          (hP_le_before.trans (sum_cap_le_prefixSumNat_aasEndIdx cap (ed.symm i).isLt.le hlt))
      · exact prefixSumNat_ge_n p (not_lt.mp hlt)
    have hpref_next_eq_P : prefixSumNat p (aasEndIdx p cap ((ed.symm i).val + 1)) = ∑ j, p j :=
      le_antisymm (hle_P _)
        (hpref_eq_P ▸ prefixSumNat_mono hp (aasEndIdx_mono p cap (Nat.le_succ _)))
    change work w (aasAllocFrom w i₀ sx) i = 0
    rw [work_aasAllocFrom_eq hw hsx i, hpref_eq_P, hpref_next_eq_P, sub_self]

/-- With at least two machines (`[Nontrivial M]`), `aasWork w` has an integrable tail on every
`(a, ∞)`. -/
theorem aasWork_hasIntegrableTail {M J : Type*} [Fintype M] [LinearOrder M] [Nontrivial M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    HasIntegrableTail (aasWork (M := M) (J := J) w) :=
  hasIntegrableTail_of_antitone_of_eventually_zero (aasWork_isAntitoneWork hw)
    fun _ hc i => aasWork_eq_zero_of_large_cost hw hc i

/-- The **Andelman–Azar–Sorani deterministic mechanism** ([Lavi2007], Definition 12.9 &
Theorem 12.11, pp. 308–309): pairs `aasWork w` with Archer–Tardos payments. -/
@[expose] noncomputable def aasMechanism {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] (w : J → ℝ) : CostMechanism M :=
  archerTardosMechanism (aasWork w)

/-- **Theorem 12.11 (deterministic truthfulness)** ([Lavi2007], §12.2.1, p. 309): for `m ≥ 2`
related machines and nonnegative job weights, `aasMechanism w` is DSIC. -/
theorem aasMechanism_isDSIC {M J : Type*} [Fintype M] [LinearOrder M] [Nontrivial M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    (aasMechanism (M := M) (J := J) w).IsDSIC :=
  archerTardosMechanism_isDSIC (aasWork_isAntitoneWork hw) (aasWork_hasIntegrableTail hw)

/-- **Theorem 12.11 (individual rationality)** ([Lavi2007], §12.2.1, p. 309): for `m ≥ 2`
related machines and nonnegative job weights, `aasMechanism w` is individually rational. -/
theorem aasMechanism_isIR {M J : Type*} [Fintype M] [LinearOrder M] [Nontrivial M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    (aasMechanism (M := M) (J := J) w).IsIR :=
  archerTardosMechanism_isIR (fun c _ i => work_nonneg hw (aasAlloc w c) i)
    (aasWork_hasIntegrableTail hw)

end AndelmanAzarSorani

end Cslib.GameTheory.Mechanism.RelatedScheduling
