/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LTCodes.Coupling

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.Code.LTCodes.Bounds
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product.Estimator
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# LT Codes: Phase-2 Late-Step Coverage Bound

This module establishes the **Phase 2 late-step recovery bound**
(`abstractRippleFail_late_le_exp` and `abstractRippleFail_late_le`) [Luby2002], proving that the
abstract dart-throwing ripple process fails after step `K - L_final` with probability at most
`δ / 4`.

## Main results

* `abstractRippleFail_late_le_exp`: generic exponential late-step failure upper bound
  `K * exp (-N * ltCoverageProb K w L)`.
* `abstractRippleFail_late_le`: Robust Soliton Phase-2 failure bound (`≤ δ / 4`) for
  `L_final = ⌊R / (4 * log (R / δ))⌋₊`.

## References

* M. Luby, *LT Codes*, Proceedings of the 43rd Annual IEEE Symposium on Foundations of Computer
  Science (FOCS 2002), pp. 271–280, doi:10.1109/SFCS.2002.1181950 [Luby2002].
-/

public section

namespace Cslib.Code.LTCodes

open scoped BigOperators ENNReal
open Cslib.Probability.PMF (uniformOfFinset uniformOfFinset_apply mem_support_uniformOfFinset_iff)

/-! ### Private PMF Helper -/

/-- Outer-measure bound for a `bind` via a support-wise upper bound on continuation mass. -/
private theorem toOuterMeasure_bind_toReal_le {α β : Type*} [Fintype α] (p : PMF α)
    (k : α → PMF β) (E : Set β) (g : α → ℝ)
    (hg : ∀ a ∈ p.support, ((k a).toOuterMeasure E).toReal ≤ g a) :
    ((p.bind k).toOuterMeasure E).toReal ≤ ∑ a : α, (p a).toReal * g a := by
  rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : a ∈ p.support
  · exact mul_le_mul_of_nonneg_left (hg a ha) ENNReal.toReal_nonneg
  · rw [(PMF.apply_eq_zero_iff p a).mpr ha, ENNReal.toReal_zero, zero_mul, zero_mul]

/-! ### Phase 2: Late-Step Coverage Failure Bound -/

/-- If `st.ripplePre = univ \ st.processed` and `st.processed.card = t` with `t + m = K`, then
every step `s ≥ t` of `rippleRunFrom` deterministically has a nonempty ripple. -/
private theorem rippleRunFrom_complete_of_full_ripple {K N : ℕ} (τ : Fin N → Fin K) (t m : ℕ)
    (st : RippleState K) (htm : t + m = K) (hPc : st.processed.card = t)
    (hfull : st.ripplePre = Finset.univ \ st.processed)
    {fin : RippleState K} (hfin : fin ∈ (rippleRunFrom τ t m st).support)
    {s : Fin K} (hs : t ≤ s.val) : (fin.histRipple s).Nonempty := by
  induction m generalizing t st with
  | zero =>
    have := s.isLt
    omega
  | succ m ih =>
    rw [rippleRunFrom, PMF.mem_support_bind_iff] at hfin
    obtain ⟨st₁, hst₁, hfin₁⟩ := hfin
    have hUcard : (Finset.univ \ st.processed).card = m + 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hUne : (Finset.univ \ st.processed).Nonempty := Finset.card_pos.mp (by omega)
    unfold rippleStepPMF at hst₁
    simp only [hUne, ↓reduceDIte, PMF.mem_support_map_iff] at hst₁
    obtain ⟨y, hy, rfl⟩ := hst₁
    set arr := (Finset.univ.filter fun j : Fin N => (τ j).val = t).image y
    have harrU : arr ⊆ Finset.univ \ st.processed := fun z hz => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      exact (mem_support_uniformOfFinset_iff _ _).mp
        ((Cslib.Probability.PMF.mem_support_pi_iff _ y).mp hy j)
    have hR_eq : st.ripplePre ∪ arr = Finset.univ \ st.processed := by
      rw [hfull]
      exact Finset.union_eq_left.mpr harrU
    rcases eq_or_lt_of_le hs with hts | hts
    · rw [rippleRunFrom_preserves_hist τ (t + 1) m _ (s₀ := s) (by omega) hfin₁,
        rippleUpdate_histRipple_eq, show s = ⟨t, by omega⟩ from Fin.ext hts.symm]
      simp [show t < K by omega, hR_eq, hUne]
    · have hst₁_Pc : (rippleUpdate t st arr).processed.card = t + 1 :=
        (rippleUpdate_inv_of_subset t st arr hPc (hfull ▸ Finset.Subset.rfl) hUne harrU).1
      have hst₁_full : (rippleUpdate t st arr).ripplePre =
          Finset.univ \ (rippleUpdate t st arr).processed := by
        rw [rippleUpdate_processed_eq, rippleUpdate_ripplePre_eq]
        have hRne : (st.ripplePre ∪ arr).Nonempty := hR_eq ▸ hUne
        simp only [hRne, ↓reduceDIte]
        have hx : (st.ripplePre ∪ arr).min' hRne = (Finset.univ \ st.processed).min' hUne := by
          simp only [hR_eq]
        rw [hx, hR_eq]
        ext z
        simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          true_and]
        tauto
      exact ih (t + 1) _ (by omega) hst₁_Pc hst₁_full hfin₁ (by omega)

/-- Coverage monotonicity: once `i ∈ st.processed ∨ i ∈ st.ripplePre`, it stays covered forever. -/
private theorem rippleRunFrom_covered_mono {K N : ℕ} (τ : Fin N → Fin K) (t m : ℕ)
    (st : RippleState K) {i : Fin K} (hcov : i ∈ st.processed ∨ i ∈ st.ripplePre)
    {fin : RippleState K} (hfin : fin ∈ (rippleRunFrom τ t m st).support) :
    i ∈ fin.processed ∨ i ∈ fin.ripplePre := by
  induction m generalizing t st with
  | zero =>
    simp only [rippleRunFrom, PMF.mem_support_pure_iff] at hfin
    rwa [hfin]
  | succ m ih =>
    rw [rippleRunFrom, PMF.mem_support_bind_iff] at hfin
    obtain ⟨st₁, hst₁, hfin₁⟩ := hfin
    refine ih (t + 1) st₁ ?_ hfin₁
    unfold rippleStepPMF at hst₁
    split_ifs at hst₁ with hU
    · rw [PMF.mem_support_map_iff] at hst₁
      obtain ⟨y, _, rfl⟩ := hst₁
      set arr := (Finset.univ.filter fun j : Fin N => (τ j).val = t).image y
      rw [rippleUpdate_processed_eq, rippleUpdate_ripplePre_eq]
      by_cases hR : (st.ripplePre ∪ arr).Nonempty
      · simp only [hR, ↓reduceDIte]
        rcases hcov with hp | hr
        · exact Or.inl (Finset.mem_insert_of_mem hp)
        · by_cases hx : i = (st.ripplePre ∪ arr).min' hR
          · exact Or.inl (hx ▸ Finset.mem_insert_self _ _)
          · exact Or.inr (Finset.mem_erase.mpr ⟨hx, Finset.mem_union_left _ hr⟩)
      · simp only [hR, hU, ↓reduceDIte]
        rcases hcov with hp | hr
        · exact Or.inl (Finset.mem_insert_of_mem hp)
        · exact absurd ⟨i, Finset.mem_union_left _ hr⟩ hR
    · rw [PMF.mem_support_pure_iff] at hst₁
      rwa [hst₁]

/-- Probability that no symbol releasing at step `t` hits `i ∈ U` under uniform targets on `U`. -/
private theorem prob_avoid_target_step {K N : ℕ} (τ : Fin N → Fin K) (t : ℕ)
    {U : Finset (Fin K)} (hU : U.Nonempty) {i : Fin K} (hiU : i ∈ U) :
    ((Cslib.Probability.PMF.pi fun _ : Fin N => uniformOfFinset U hU).toOuterMeasure
      {y | ∀ j : Fin N, (τ j).val = t → y j ≠ i}).toReal =
      ∏ j : Fin N, if (τ j).val = t then 1 - (1 : ℝ) / (U.card : ℝ) else 1 := by
  classical
  have hind (y : Fin N → Fin K) :
      (if y ∈ {y : Fin N → Fin K | ∀ j : Fin N, (τ j).val = t → y j ≠ i} then (1 : ℝ) else 0) =
        ∏ j : Fin N, if (τ j).val = t → y j ≠ i then (1 : ℝ) else 0 := by
    rw [Fintype.prod_boole]
    simp only [Set.mem_ofPred_eq]
    by_cases h : ∀ j : Fin N, (τ j).val = t → y j ≠ i <;> simp [h]
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  simp_rw [hind]
  rw [Cslib.Probability.PMF.sum_pi_mul_prod
    (f := fun j yj => if (τ j).val = t → yj ≠ i then (1 : ℝ) else 0)]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hjt : (τ j).val = t
  · simp only [hjt, true_imp_iff, ↓reduceIte]
    have hne : (∑ a : Fin K, (uniformOfFinset U hU a).toReal * if a ≠ i then (1 : ℝ) else 0) =
        1 - (uniformOfFinset U hU i).toReal := by
      have htot := Cslib.Probability.PMF.sum_toReal (uniformOfFinset U hU)
      have hsplit : ∑ a : Fin K, (uniformOfFinset U hU a).toReal =
          (uniformOfFinset U hU i).toReal +
            ∑ a ∈ Finset.univ.erase i, (uniformOfFinset U hU a).toReal :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      have hfilt : ∑ a : Fin K, (uniformOfFinset U hU a).toReal * (if a ≠ i then (1 : ℝ) else 0) =
          ∑ a ∈ Finset.univ.erase i, (uniformOfFinset U hU a).toReal := by
        simp_rw [mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by
          ext a
          simp [Finset.mem_erase]) fun _ _ => rfl
      linarith
    rw [hne, uniformOfFinset_apply]
    simp only [hiU, ↓reduceIte, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, one_div]
  · simp only [hjt, false_implies, ↓reduceIte, mul_one, Cslib.Probability.PMF.sum_toReal]

/-- Helper: hitting `i` in `arr` guarantees `i` is covered after `rippleUpdate`. -/
private theorem covered_after_hit {K : ℕ} (t : ℕ) (st : RippleState K) {arr : Finset (Fin K)}
    {i : Fin K} (hi : i ∈ arr) :
    i ∈ (rippleUpdate t st arr).processed ∨ i ∈ (rippleUpdate t st arr).ripplePre := by
  rw [rippleUpdate_processed_eq, rippleUpdate_ripplePre_eq]
  have hR : (st.ripplePre ∪ arr).Nonempty := ⟨i, Finset.mem_union_right _ hi⟩
  simp only [hR, ↓reduceDIte]
  by_cases hx : i = (st.ripplePre ∪ arr).min' hR
  · exact Or.inl (hx ▸ Finset.mem_insert_self _ _)
  · exact Or.inr (Finset.mem_erase.mpr ⟨hx, Finset.mem_union_right _ hi⟩)

/-- Helper: combining step-`t` avoidance with the inductive bound over `[t + 1, t + 1 + m)`. -/
private theorem prod_avoid_step_combine {K N : ℕ} (τ : Fin N → Fin K) (t m : ℕ) :
    (∏ j : Fin N, if (τ j).val = t then 1 - (1 : ℝ) / ((K - t : ℕ) : ℝ) else 1) *
      (∏ j : Fin N, if t + 1 ≤ (τ j).val ∧ (τ j).val < t + 1 + m then
        1 - (1 : ℝ) / ((K - (τ j).val : ℕ) : ℝ) else 1) =
      ∏ j : Fin N, if t ≤ (τ j).val ∧ (τ j).val < t + (m + 1) then
        1 - (1 : ℝ) / ((K - (τ j).val : ℕ) : ℝ) else 1 := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hjt : (τ j).val = t
  · have h1 : ¬ (t + 1 ≤ t ∧ t < t + 1 + m) := by omega
    have h2 : t ≤ t ∧ t < t + (m + 1) := by omega
    simp only [hjt, h1, h2, and_self, ↓reduceIte, mul_one]
  · by_cases hlt : t + 1 ≤ (τ j).val ∧ (τ j).val < t + 1 + m
    · have h2 : t ≤ (τ j).val ∧ (τ j).val < t + (m + 1) := by omega
      simp only [hjt, hlt, h2, ↓reduceIte, one_mul]
    · have h2 : ¬ (t ≤ (τ j).val ∧ (τ j).val < t + (m + 1)) := by omega
      simp only [hjt, hlt, h2, ↓reduceIte, one_mul]

/-- Conditioned on `τ`, the probability that input `i` remains uncovered after `m` steps starting at
`t` is at most `∏_{j : t ≤ τ j < t + m} (1 - 1 / (K - τ j))`. -/
private theorem rippleRunFrom_uncovered_le {K N : ℕ} (τ : Fin N → Fin K) (t m : ℕ)
    (st : RippleState K) (htm : t + m ≤ K) (hPc : st.processed.card = t)
    (hRU : st.ripplePre ⊆ Finset.univ \ st.processed) (i : Fin K) :
    ((rippleRunFrom τ t m st).toOuterMeasure {st' | i ∉ st'.processed ∧ i ∉ st'.ripplePre}).toReal
      ≤ ∏ j : Fin N,
          if t ≤ (τ j).val ∧ (τ j).val < t + m then
            1 - (1 : ℝ) / ((K - (τ j).val : ℕ) : ℝ) else 1 := by
  classical
  induction m generalizing t st with
  | zero =>
    rw [Finset.prod_eq_one fun j _ => by simp]
    exact Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _
  | succ m ih =>
    by_cases hcov : i ∈ st.processed ∨ i ∈ st.ripplePre
    · rw [Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun fin hfin
        (h : i ∉ fin.processed ∧ i ∉ fin.ripplePre) =>
        (rippleRunFrom_covered_mono τ t (m + 1) st hcov hfin).elim h.1 h.2, ENNReal.toReal_zero]
      exact Finset.prod_nonneg fun j _ => by
        split_ifs
        · exact sub_nonneg.mpr ((div_le_one (by
            exact_mod_cast (by
              have := (τ j).isLt
              omega : 0 < K - (τ j).val))).mpr
            (by
              exact_mod_cast (by
                have := (τ j).isLt
                omega : 1 ≤ K - (τ j).val)))
        · norm_num
    · push Not at hcov
      have hUcard : (Finset.univ \ st.processed).card = K - t := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      have hUne : (Finset.univ \ st.processed).Nonempty := Finset.card_pos.mp (by omega)
      have hiU : i ∈ Finset.univ \ st.processed := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hcov.1⟩
      rw [rippleRunFrom, rippleStepPMF]
      simp only [hUne, ↓reduceDIte, PMF.bind_map]
      refine (toOuterMeasure_bind_toReal_le _ _ _ (fun y =>
          (if y ∈ {y : Fin N → Fin K | ∀ j : Fin N, (τ j).val = t → y j ≠ i}
            then (1 : ℝ) else 0) * ∏ j : Fin N,
              if t + 1 ≤ (τ j).val ∧ (τ j).val < t + 1 + m then
                1 - (1 : ℝ) / ((K - (τ j).val : ℕ) : ℝ) else 1) fun y hy => ?_).trans
        (le_of_eq ?_)
      · set arr := (Finset.univ.filter fun j : Fin N => (τ j).val = t).image y
        have harrU : arr ⊆ Finset.univ \ st.processed := fun z hz => by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
          exact (mem_support_uniformOfFinset_iff _ _).mp
            ((Cslib.Probability.PMF.mem_support_pi_iff _ y).mp hy j)
        split_ifs with hav
        · rw [one_mul]
          have hinv := rippleUpdate_inv_of_subset t st arr hPc hRU hUne harrU
          exact ih (t + 1) _ (by omega) hinv.1 hinv.2
        · rw [zero_mul]
          simp only [Set.mem_ofPred_eq, not_forall, not_not] at hav
          obtain ⟨j, hjt, hjy⟩ := hav
          have hi_cov₁ := covered_after_hit t st (arr := arr)
            (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjt⟩, hjy⟩)
          dsimp only [Function.comp_apply]
          rw [Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun fin hfin
            (h : i ∉ fin.processed ∧ i ∉ fin.ripplePre) =>
            (rippleRunFrom_covered_mono τ (t + 1) m _ hi_cov₁ hfin).elim h.1 h.2,
            ENNReal.toReal_zero]
      · simp_rw [← mul_assoc]
        rw [← Finset.sum_mul,
          ← Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite _
            {y : Fin N → Fin K | ∀ j : Fin N, (τ j).val = t → y j ≠ i},
          prob_avoid_target_step τ t hUne hiU, hUcard]
        exact prod_avoid_step_combine τ t m

/-- Exact equality relating the `releaseTimePMF` coverage expectation to `ltCoverageProb`. -/
private theorem sum_releaseTimePMF_cov_eq {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hLK : L ≤ K)
    (μ : PMF (Finset.Icc 1 K)) :
    (∑ r : Fin K, (releaseTimePMF hK μ r).toReal *
      if r.val < K - L + 1 then 1 - (1 : ℝ) / ((K - r.val : ℕ) : ℝ) else 1) =
      1 - ltCoverageProb K
        (fun d => if h : d ∈ Finset.Icc 1 K then (μ ⟨d, h⟩).toReal else 0) L := by
  set w : ℕ → ℝ := fun d => if h : d ∈ Finset.Icc 1 K then (μ ⟨d, h⟩).toReal else 0
  have h1 : (∑ r : Fin K, (releaseTimePMF hK μ r).toReal *
      if r.val < K - L + 1 then 1 - (1 : ℝ) / ((K - r.val : ℕ) : ℝ) else 1) =
      1 - ∑ r : Fin K, if r.val < K - L + 1 then
        (releaseTimePMF hK μ r).toReal / ((K - r.val : ℕ) : ℝ) else 0 := by
    conv_rhs => rw [← Cslib.Probability.PMF.sum_toReal (releaseTimePMF hK μ),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> ring
  rw [h1, ltCoverageProb_eq_sum_release w hL hLK]
  congr 1
  have hsplit : (∑ r : Fin K, if r.val < K - L + 1 then
        (releaseTimePMF hK μ r).toReal / ((K - r.val : ℕ) : ℝ) else 0) =
      (releaseTimePMF hK μ ⟨0, hK⟩).toReal / (K : ℝ) +
        ∑ r ∈ Finset.univ.erase (⟨0, hK⟩ : Fin K), if r.val < K - L + 1 then
          (releaseTimePMF hK μ r).toReal / ((K - r.val : ℕ) : ℝ) else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hK⟩ : Fin K))]
    simp [show 0 < K - L + 1 by omega]
  rw [hsplit, releaseTimePMF_zero_toReal hK μ]
  have hw1 : w 1 = (μ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩).toReal := by
    simp [w, Finset.mem_Icc, hK]
  rw [hw1]
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun r _ => K - r.val) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hr
    have hpos : 1 ≤ r.val := Nat.pos_of_ne_zero fun h => hr.1 (Fin.ext h)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro r₁ _ r₂ _ heq
    have := r₁.isLt
    have := r₂.isLt
    exact Fin.ext (by omega)
  · intro m hm
    have hm' := Finset.mem_Icc.mp hm
    refine ⟨⟨K - m, by omega⟩, ?_, by
      dsimp
      omega⟩
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff]
    omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hr
    have hpos : 1 ≤ r.val := Nat.pos_of_ne_zero fun h => hr.1 (Fin.ext h)
    rw [releaseTimePMF_succ_toReal hK μ hpos]

/-- Per-schedule late-failure bound via union bound over uncovered indices at step `K - L + 1`. -/
private theorem late_fail_per_tau_le {K N L : ℕ} (hL : 1 ≤ L) (hLK : L ≤ K) (τ : Fin N → Fin K) :
    ((rippleRunFrom τ 0 K (rippleInit K)).toOuterMeasure
      {fin | ∃ s : Fin K, K - L < s.val ∧ ¬ (fin.histRipple s).Nonempty}).toReal ≤
      ∑ _i : Fin K, ∏ j : Fin N,
        if (τ j).val < K - L + 1 then 1 - (1 : ℝ) / ((K - (τ j).val : ℕ) : ℝ) else 1 := by
  set m := K - L + 1
  have hmK : m ≤ K := by omega
  have hsplit : rippleRunFrom τ 0 K (rippleInit K) =
      (rippleRunFrom τ 0 m (rippleInit K)).bind (rippleRunFrom τ m (K - m)) := by
    have h := rippleRunFrom_add τ 0 m (K - m) (rippleInit K)
    rw [Nat.add_sub_cancel' hmK, zero_add] at h
    exact h
  rw [hsplit]
  have hstep1 : (((rippleRunFrom τ 0 m (rippleInit K)).bind
        (rippleRunFrom τ m (K - m))).toOuterMeasure
        {fin | ∃ s : Fin K, K - L < s.val ∧ ¬ (fin.histRipple s).Nonempty}).toReal ≤
      ((rippleRunFrom τ 0 m (rippleInit K)).toOuterMeasure
        {st | ∃ i : Fin K, i ∉ st.processed ∧ i ∉ st.ripplePre}).toReal := by
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
    simpa only [mul_one] using Cslib.Probability.PMF.toOuterMeasure_bind_le_mul_ennreal
      (rippleRunFrom τ 0 m (rippleInit K)) (rippleRunFrom τ m (K - m))
      {st | ∃ i : Fin K, i ∉ st.processed ∧ i ∉ st.ripplePre}
      {fin | ∃ s : Fin K, K - L < s.val ∧ ¬ (fin.histRipple s).Nonempty}
      le_rfl (fun _ _ _ => Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
      fun st hst hnot => by
        have hinv := rippleRunFrom_support_inv τ 0 m (rippleInit K) (by omega) Finset.card_empty
          (by simp [rippleInit]) hst
        have hfull : st.ripplePre = Finset.univ \ st.processed := by
          refine Finset.Subset.antisymm hinv.2 fun i hi => ?_
          by_contra hnr
          exact hnot ⟨i, (Finset.mem_sdiff.mp hi).2, hnr⟩
        exact Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
          fun fin hfin ⟨s, hs, hne⟩ =>
            hne (rippleRunFrom_complete_of_full_ripple τ m (K - m) st (Nat.add_sub_cancel' hmK)
              (by simpa using hinv.1) hfull hfin (by omega))
  have hunion : {st : RippleState K | ∃ i : Fin K, i ∉ st.processed ∧ i ∉ st.ripplePre} =
      ⋃ i ∈ (Finset.univ : Finset (Fin K)),
        {st : RippleState K | i ∉ st.processed ∧ i ∉ st.ripplePre} := by
    ext st
    simp
  refine hstep1.trans ?_
  rw [hunion]
  refine (Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le _ _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  have hunc := rippleRunFrom_uncovered_le τ 0 m (rippleInit K) (by omega) Finset.card_empty
    (by simp [rippleInit]) i
  simpa [Nat.zero_le, zero_add] using hunc

/-- **Phase 2 Exponential Late-Step Failure Bound**: the probability that `abstractRipplePMF` has
an empty ripple after step `K - L` (`1 ≤ L ≤ K`) is at most
`K * exp (-N * ltCoverageProb K w L)`. -/
theorem abstractRippleFail_late_le_exp {K N L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hLK : L ≤ K)
    (μ : PMF (Finset.Icc 1 K)) :
    let w : ℕ → ℝ := fun d => if h : d ∈ Finset.Icc 1 K then (μ ⟨d, h⟩).toReal else 0
    ((abstractRipplePMF N hK μ).toOuterMeasure
      {fin | ∃ s : Fin K, K - L < s.val ∧ ¬ (fin.histRipple s).Nonempty}).toReal ≤
      (K : ℝ) * Real.exp (-(N : ℝ) * ltCoverageProb K w L) := by
  intro w
  set m := K - L + 1
  rw [abstractRipplePMF]
  refine (toOuterMeasure_bind_toReal_le _ _ _ _ fun τ _ => late_fail_per_tau_le hL hLK τ).trans ?_
  have hswap : (∑ τ : Fin N → Fin K,
        (Cslib.Probability.PMF.pi (fun _ : Fin N => releaseTimePMF hK μ) τ).toReal *
          ∑ _i : Fin K, ∏ j : Fin N,
            if (τ j).val < m then 1 - (1 : ℝ) / ((K - (τ j).val : ℕ) : ℝ) else 1) =
      (K : ℝ) * (1 - ltCoverageProb K w L) ^ N := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hconst : (∑ τ : Fin N → Fin K,
          (Cslib.Probability.PMF.pi (fun _ : Fin N => releaseTimePMF hK μ) τ).toReal *
            ∏ j : Fin N, if (τ j).val < m then 1 - (1 : ℝ) / ((K - (τ j).val : ℕ) : ℝ) else 1) =
        (1 - ltCoverageProb K w L) ^ N := by
      rw [Cslib.Probability.PMF.sum_pi_mul_prod
          (f := fun (_ : Fin N) (r : Fin K) =>
            if r.val < m then 1 - (1 : ℝ) / ((K - r.val : ℕ) : ℝ) else 1),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        sum_releaseTimePMF_cov_eq hK hL hLK μ]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hconst]
  rw [hswap]
  have hcov_le1 : ltCoverageProb K w L ≤ 1 := by
    have hnn : 0 ≤ ∑ r : Fin K, (releaseTimePMF hK μ r).toReal *
        if r.val < m then 1 - (1 : ℝ) / ((K - r.val : ℕ) : ℝ) else 1 :=
      Finset.sum_nonneg fun r _ => mul_nonneg ENNReal.toReal_nonneg (by
        split_ifs
        · have hpos : (1 : ℝ) ≤ ((K - r.val : ℕ) : ℝ) := by
            exact_mod_cast (by
              have := r.isLt
              omega : 1 ≤ K - r.val)
          linarith [(div_le_one (by linarith : (0 : ℝ) < ((K - r.val : ℕ) : ℝ))).mpr hpos]
        · norm_num)
    linarith [sum_releaseTimePMF_cov_eq hK hL hLK μ]
  have hexp : (1 - ltCoverageProb K w L) ^ N ≤ Real.exp (-(N : ℝ) * ltCoverageProb K w L) := by
    simpa [neg_mul] using Real.one_sub_pow_le_exp (R := N) hcov_le1 le_rfl
  exact mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg K)

/-- Helper: numeric exponential bound `K * exp (-N * cov) ≤ δ / 4` from the Phase 2 coverage
lower bound. -/
private theorem late_exp_le_quarter_delta {K L N : ℕ} {R δ : ℝ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hδ : 0 < δ) (hR0 : 0 < R) (hlog : 8 ≤ Real.log (R / δ))
    (hL_hi : (L : ℝ) ≤ R / (4 * Real.log (R / δ)))
    (hN_cov : Real.log ((K : ℝ) / (L : ℝ)) + Real.log (R / δ) - 3 / 4 ≤
      (N : ℝ) * ltCoverageProb K (robustSoliton K R δ) L) :
    (K : ℝ) * Real.exp (-(N : ℝ) * ltCoverageProb K (robustSoliton K R δ) L) ≤ δ / 4 := by
  have hK0 : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hL0 : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hexp34 : Real.exp (3 / 4 : ℝ) ≤ 4 := by
    have h1 : (1 / 4 : ℝ) ≤ (Real.exp (3 / 4 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]
      linarith [Real.add_one_le_exp (-(3 / 4 : ℝ))]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (3 / 4 : ℝ)).le
    rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at h2
    linarith
  have hLR : (L : ℝ) / R ≤ 1 / 32 := by
    rw [div_le_iff₀ hR0]
    exact hL_hi.trans ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
  calc (K : ℝ) * Real.exp (-(N : ℝ) * ltCoverageProb K (robustSoliton K R δ) L)
      ≤ (K : ℝ) * Real.exp (3 / 4 - Real.log ((K : ℝ) / (L : ℝ)) - Real.log (R / δ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hK0.le
    _ = (K : ℝ) * (Real.exp (3 / 4) * ((L : ℝ) / (K : ℝ)) * (δ / R)) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
          Real.exp_log (by positivity), Real.exp_log (by positivity), inv_div, inv_div]
    _ = Real.exp (3 / 4) * ((L : ℝ) / R) * δ := by field_simp [hK0.ne', hR0.ne']
    _ ≤ 4 * (1 / 32) * δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hexp34 hLR (by positivity) (by norm_num)) hδ.le
    _ ≤ δ / 4 := by linarith

/-- **Phase 2 Robust Soliton Late-Step Bound (`≤ δ / 4`)**: for `L_final = ⌊R / (4 log (R/δ))⌋₊`
under `8 ≤ log (R / δ)`, `4 * log (R / δ) ≤ R`, `R * log (R / δ) ≤ K / 4`, and `N ≥ β * K`,
the late-step ripple failure probability is at most `δ / 4`. -/
theorem abstractRippleFail_late_le {K N : ℕ} {R δ : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R)
    (hlog : 8 ≤ Real.log (R / δ)) (hRK_log : R * Real.log (R / δ) ≤ (K : ℝ) / 4)
    (hR_log : 4 * Real.log (R / δ) ≤ R)
    (hN : robustSolitonNorm K R δ * (K : ℝ) ≤ (N : ℝ)) :
    let L_final := ⌊R / (4 * Real.log (R / δ))⌋₊
    ((abstractRipplePMF N hK (robustSolitonPMF hK hδ hδR)).toOuterMeasure
      {fin | ∃ s : Fin K, K - L_final < s.val ∧ ¬ (fin.histRipple s).Nonempty}).toReal ≤
      δ / 4 := by
  intro L_final
  have hR0 : 0 < R := by linarith
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hRK : R ≤ (K : ℝ) := by nlinarith
  have hL1 : 1 ≤ L_final :=
    Nat.le_floor (by simpa only [Nat.cast_one] using (one_le_div (by positivity)).mpr hR_log)
  have hL_hi : (L_final : ℝ) ≤ R / (4 * Real.log (R / δ)) := Nat.floor_le (by positivity)
  have hLK : L_final ≤ K := by
    exact_mod_cast ((hL_hi.trans (div_le_self hR0.le (by linarith))).trans hRK)
  have hexp_le := abstractRippleFail_late_le_exp (N := N) hK hL1 hLK (robustSolitonPMF hK hδ hδR)
  dsimp only at hexp_le
  have hw_eq : ltCoverageProb K (fun d => if h : d ∈ Finset.Icc 1 K then
        (robustSolitonPMF hK hδ hδR ⟨d, h⟩).toReal else 0) L_final =
      ltCoverageProb K (robustSoliton K R δ) L_final := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd' := Finset.mem_Icc.mp hd
    have hmem : d ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hd'.1, by omega⟩
    simp only [hmem, ↓reduceDIte, robustSolitonPMF_toReal]
  rw [hw_eq] at hexp_le
  have hcov_nn : 0 ≤ ltCoverageProb K (robustSoliton K R δ) L_final :=
    Finset.sum_nonneg fun d _ => mul_nonneg (robustSoliton_nonneg hδ hδR d) (by positivity)
  have hcov_ge := robustSoliton_cov_sum_ge hL1 hδ hlog hRK_log hL_hi
  have hN_cov : Real.log ((K : ℝ) / (L_final : ℝ)) + Real.log (R / δ) - 3 / 4 ≤
      (N : ℝ) * ltCoverageProb K (robustSoliton K R δ) L_final := by
    have hmul := mul_le_mul_of_nonneg_right hN hcov_nn
    linarith [show (K : ℝ) * robustSolitonNorm K R δ * ltCoverageProb K (robustSoliton K R δ)
      L_final = robustSolitonNorm K R δ * (K : ℝ) * ltCoverageProb K (robustSoliton K R δ)
      L_final by ring]
  exact hexp_le.trans (late_exp_le_quarter_delta hK hL1 hδ hR0 hlog hL_hi hN_cov)

-- Non-vacuous parameter witness showing `K = 2 ^ 46`, `R = 2 ^ 34`, `δ = 1 / 4`,
-- `N = 2 ^ 46 + 2 ^ 40` (~1.56% overhead) satisfy `abstractRippleFail_late_le` with bound
-- `≤ 1 / 16 < 1`.
private example :
    let K : ℕ := 2 ^ 46
    let R : ℝ := (2 ^ 34 : ℝ)
    let δ : ℝ := (1 / 4 : ℝ)
    let N : ℕ := 2 ^ 46 + 2 ^ 40
    ∃ (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R),
      ((abstractRipplePMF N hK (robustSolitonPMF hK hδ hδR)).toOuterMeasure
        {fin | ∃ s : Fin K, K - ⌊R / (4 * Real.log (R / δ))⌋₊ < s.val ∧
          ¬ (fin.histRipple s).Nonempty}).toReal ≤ (1 / 16 : ℝ) := by
  intro K R δ N
  have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hK : 1 ≤ K := by norm_num [K]
  have hδ : 0 < δ := by norm_num [δ]
  have hδR : δ < R := by norm_num [δ, R]
  have hlogRδ : Real.log (R / δ) = 36 * Real.log 2 := by
    rw [show R / δ = (2 : ℝ) ^ (36 : ℕ) by norm_num [R, δ], Real.log_pow]
    norm_num
  have hlogKR : Real.log ((K : ℝ) / R) = 12 * Real.log 2 := by
    rw [show (K : ℝ) / R = (2 : ℝ) ^ (12 : ℕ) by norm_num [K, R], Real.log_pow]
    norm_num
  have hlog : 8 ≤ Real.log (R / δ) := by
    rw [hlogRδ]
    linarith
  have hRK_log : R * Real.log (R / δ) ≤ (K : ℝ) / 4 := by
    rw [hlogRδ]
    dsimp [K, R]
    nlinarith
  have hR_log : 4 * Real.log (R / δ) ≤ R := by
    rw [hlogRδ]
    dsimp [R]
    nlinarith
  have hN : robustSolitonNorm K R δ * (K : ℝ) ≤ (N : ℝ) := by
    have hov := robustSoliton_overhead_le hδ hδR (by norm_num [K, R] : R ≤ (K : ℝ))
    rw [hlogKR, hlogRδ] at hov
    have hK0 : (0 : ℝ) < (K : ℝ) := by norm_num [K]
    have hmul := mul_le_mul_of_nonneg_right hov hK0.le
    have hsimp : (1 + R / (K : ℝ) * (1 + 12 * Real.log 2 + 36 * Real.log 2)) * (K : ℝ) =
        (K : ℝ) + R * (1 + 48 * Real.log 2) := by
          field_simp [hK0.ne']
          ring
    rw [hsimp] at hmul
    dsimp [K, R, N] at hmul ⊢
    nlinarith
  exact ⟨hK, hδ, hδR, (abstractRippleFail_late_le hK hδ hδR hlog hRK_log hR_log hN).trans
    (by norm_num [δ])⟩

end Cslib.Code.LTCodes
