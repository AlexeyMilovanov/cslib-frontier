/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LTCodes.Basic
public import CslibFrontier.Probability.Product

import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Uniform

/-!
# LT Codes: Random Code Ensemble and Release-Time Law

This module defines the random LT code ensemble (`ltSymbolPMF`, `ltGraphPMF`) [Luby2002] and the
canonical release-step distribution (`releaseStep`, `releaseTimePMF`) with exact marginal formulas
matching `μ(1)` (`releaseTimePMF_zero_toReal`) and `ltReleaseProb` (`releaseTimePMF_succ_toReal`).

## Main definitions

* `ltSymbolPMF`, `ltGraphPMF`: single coded-symbol and `N`-symbol i.i.d. LT code ensemble.
* `releaseStep`, `releaseTimePMF`: canonical release-step map and induced marginal distribution.

## Main results

* `releaseStep_eq_iff`: exact element-and-singleton-tail characterization of `releaseStep hK A = t`.
* `releaseTimePMF_zero_toReal`, `releaseTimePMF_succ_toReal`: exact marginals of `releaseTimePMF`
  matching `μ(1)` at step `0` and `ltReleaseProb` at steps `1 ≤ t`.

## References

* M. Luby, *LT Codes*, Proceedings of the 43rd Annual IEEE Symposium on Foundations of Computer
  Science (FOCS 2002), pp. 271–280, doi:10.1109/SFCS.2002.1181950 [Luby2002].
-/

public section

namespace Cslib.Code.LTCodes

open scoped BigOperators ENNReal
open Cslib.Probability.PMF (uniformOfFinset uniformOfFinset_apply mem_support_uniformOfFinset_iff)

/-! ### Random LT Code Ensemble -/

/-- Single random LT coded symbol neighbor subset: draw degree `d ← μ` on `1..K`, then draw
a uniform `d`-element subset of `Fin K`. -/
@[expose] noncomputable def ltSymbolPMF {K : ℕ}
    (μ : PMF (Finset.Icc 1 K)) : PMF (Finset (Fin K)) :=
  μ.bind fun d =>
    uniformOfFinset ((Finset.univ : Finset (Fin K)).powersetCard d.val)
      (Finset.powersetCard_nonempty.mpr (by
        simpa [Finset.card_univ, Fintype.card_fin] using (Finset.mem_Icc.mp d.property).2))

/-- Random LT bipartite code graph drawing `N` i.i.d. coded symbols from `ltSymbolPMF μ`. -/
@[expose] noncomputable def ltGraphPMF {K : ℕ} (N : ℕ)
    (μ : PMF (Finset.Icc 1 K)) : PMF (Fin N → Finset (Fin K)) :=
  Cslib.Probability.PMF.pi fun _ : Fin N => ltSymbolPMF μ

/-! ### Release Step and Exact Marginal Distribution -/

/-- Canonical release step of a subset `A ⊆ Fin K` along `0, 1, ..., K - 1`:
`0` if `|A| ≤ 1`, and `secondMax(A) + 1` if `|A| ≥ 2`. -/
@[expose] def releaseStep {K : ℕ} (hK : 1 ≤ K) (A : Finset (Fin K)) : Fin K :=
  if h : 2 ≤ A.card then
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    let b := A.max' hne
    have hne' : (A.erase b).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.max'_mem A hne)]
      omega)
    let a := (A.erase b).max' hne'
    have hab : a < b := lt_of_le_of_ne
      (Finset.le_max' A a (Finset.mem_of_mem_erase (Finset.max'_mem _ hne')))
      (Finset.ne_of_mem_erase (Finset.max'_mem _ hne'))
    ⟨a.val + 1, by omega⟩
  else ⟨0, hK⟩

/-- Marginal release-step PMF induced by `ltSymbolPMF μ`. -/
@[expose] noncomputable def releaseTimePMF {K : ℕ} (hK : 1 ≤ K)
    (μ : PMF (Finset.Icc 1 K)) : PMF (Fin K) :=
  (ltSymbolPMF μ).map (releaseStep hK)

/-- Forward characterization of `releaseStep hK A = t` for `1 ≤ t.val`. -/
private theorem releaseStep_eq_mp {K : ℕ} (hK : 1 ≤ K) (A : Finset (Fin K)) {t : Fin K}
    (ht : 1 ≤ t.val) (h : releaseStep hK A = t) :
    ⟨t.val - 1, by omega⟩ ∈ A ∧ (A.filter fun s : Fin K => t.val ≤ s.val).card = 1 := by
  unfold releaseStep at h
  by_cases h2 : 2 ≤ A.card
  · simp only [h2, ↓reduceDIte] at h
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    set b := A.max' hne
    have hne' : (A.erase b).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.max'_mem A hne)]
      omega)
    set a := (A.erase b).max' hne'
    have ha1 : a.val + 1 = t.val := by simpa [a, b] using congrArg Fin.val h
    have ha_eq : a = ⟨t.val - 1, by
        have := t.isLt
        omega⟩ :=
      Fin.ext (by
        dsimp
        omega)
    have haA : a ∈ A := Finset.mem_of_mem_erase (Finset.max'_mem _ hne')
    have hab : a < b := lt_of_le_of_ne (Finset.le_max' A a haA)
      (Finset.ne_of_mem_erase (Finset.max'_mem _ hne'))
    refine ⟨ha_eq ▸ haA, ?_⟩
    have hfilt : A.filter (fun s : Fin K => t.val ≤ s.val) = {b} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro ⟨hsA, hst⟩
        by_contra hsb
        have hle : s ≤ a := Finset.le_max' _ s (Finset.mem_erase.mpr ⟨hsb, hsA⟩)
        exact absurd hle (not_le.mpr (show a < s from by
          change a.val < s.val
          omega))
      · rintro rfl
        exact ⟨Finset.max'_mem A hne, by
          have hab' : a.val < b.val := hab
          omega⟩
    rw [hfilt, Finset.card_singleton]
  · simp only [h2, ↓reduceDIte] at h
    have h0 : (0 : ℕ) = t.val := congrArg Fin.val h
    omega

/-- Characterization of `releaseStep hK A = t` for `1 ≤ t.val`: `⟨t.val - 1, _⟩ ∈ A` and `A` has
exactly one element with value `≥ t.val`. -/
theorem releaseStep_eq_iff {K : ℕ} (hK : 1 ≤ K) (A : Finset (Fin K)) {t : Fin K}
    (ht : 1 ≤ t.val) :
    releaseStep hK A = t ↔
      ⟨t.val - 1, by omega⟩ ∈ A ∧ (A.filter fun s : Fin K => t.val ≤ s.val).card = 1 := by
  refine ⟨releaseStep_eq_mp hK A ht, fun ⟨htA, hcard1⟩ => ?_⟩
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard1
  have hbF : b ∈ A.filter (fun s : Fin K => t.val ≤ s.val) :=
    hb.symm ▸ Finset.mem_singleton_self b
  have hbA : b ∈ A := (Finset.mem_filter.mp hbF).1
  have hbt : t.val ≤ b.val := (Finset.mem_filter.mp hbF).2
  have hne_ab : (⟨t.val - 1, by omega⟩ : Fin K) ≠ b := fun he => by
    have := congrArg Fin.val he
    dsimp at this
    omega
  have h2 : 2 ≤ A.card := Finset.one_lt_card.mpr ⟨⟨t.val - 1, by omega⟩, htA, b, hbA, hne_ab⟩
  unfold releaseStep
  simp only [h2, ↓reduceDIte]
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hmax : A.max' hne = b := le_antisymm
    (Finset.max'_le A hne b fun s hs => by
      by_cases hst : t.val ≤ s.val
      · exact le_of_eq (Finset.mem_singleton.mp (hb ▸ Finset.mem_filter.mpr ⟨hs, hst⟩))
      · exact le_of_lt (Fin.lt_def.mpr (by omega)))
    (Finset.le_max' A b hbA)
  have hne' : (A.erase (A.max' hne)).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.max'_mem A hne)]
    omega)
  have hmax' : (A.erase (A.max' hne)).max' hne' = ⟨t.val - 1, by omega⟩ := by
    refine le_antisymm (Finset.max'_le _ hne' _ fun s hs => ?_)
      (Finset.le_max' _ _ (Finset.mem_erase.mpr ⟨hmax.symm ▸ hne_ab, htA⟩))
    have hlt : s.val < t.val := by
      by_contra hge
      push Not at hge
      exact (hmax ▸ Finset.ne_of_mem_erase hs)
        (Finset.mem_singleton.mp (hb ▸ Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hs, hge⟩))
    exact Fin.le_def.mpr (by
      dsimp
      omega)
  apply Fin.ext
  change ((A.erase (A.max' hne)).max' hne').val + 1 = t.val
  rw [hmax']
  dsimp
  omega

/-- For `b ≥ t` and `H` below `t - 1`, the set `insert b (insert (t - 1) H)` has part `{b}` at
values `≥ t`, part `H` below `t - 1`, and cardinality `H.card + 2`. -/
private theorem insert_insert_releaseStep {K : ℕ} {t : Fin K} (ht : 1 ≤ t.val) {b : Fin K}
    {H : Finset (Fin K)} (hb : t.val ≤ b.val) (hH : ∀ s ∈ H, s.val < t.val - 1) :
    let A := insert b (insert (⟨t.val - 1, by omega⟩ : Fin K) H)
    A.filter (fun s : Fin K => t.val ≤ s.val) = {b} ∧
      A.filter (fun s : Fin K => s.val < t.val - 1) = H ∧ A.card = H.card + 2 := by
  intro A
  have hpH : (⟨t.val - 1, by omega⟩ : Fin K) ∉ H := fun hm => by
    have := hH _ hm
    dsimp at this
    omega
  have hbH : b ∉ insert (⟨t.val - 1, by omega⟩ : Fin K) H := by
    simp only [Finset.mem_insert, Fin.ext_iff]
    rintro (hbp | hbH)
    · omega
    · have := hH b hbH
      omega
  refine ⟨?_, ?_, by rw [Finset.card_insert_of_notMem hbH, Finset.card_insert_of_notMem hpH]⟩
  · ext s
    simp only [A, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hs, hts⟩ => ?_, fun hs => ⟨Or.inl hs, hs ▸ hb⟩⟩
    rcases hs with rfl | rfl | hs
    · rfl
    · dsimp at hts
      omega
    · have := hH s hs
      omega
  · ext s
    simp only [A, Finset.mem_filter, Finset.mem_insert]
    refine ⟨fun ⟨hs, hst⟩ => ?_, fun hs => ⟨Or.inr (Or.inr hs), hH s hs⟩⟩
    rcases hs with rfl | rfl | hs
    · omega
    · dsimp at hst
      omega
    · exact hs

/-- The `d`-subsets with `releaseStep = t` (`2 ≤ d`, `1 ≤ t.val`) are exactly the sets
`insert b (insert (t - 1) H)` for `b ≥ t` and a `(d - 2)`-subset `H` of the values below `t - 1`. -/
private theorem filter_releaseStep_eq_image {K d : ℕ} (hK : 1 ≤ K) {t : Fin K} (ht : 1 ≤ t.val)
    (hd : 2 ≤ d) :
    ((Finset.univ : Finset (Fin K)).powersetCard d).filter (fun A => releaseStep hK A = t) =
      ((Finset.univ.filter fun s : Fin K => t.val ≤ s.val) ×ˢ
        (Finset.univ.filter fun s : Fin K => s.val < t.val - 1).powersetCard (d - 2)).image
        fun bH => insert bH.1 (insert ⟨t.val - 1, by omega⟩ bH.2) := by
  set p : Fin K := ⟨t.val - 1, by omega⟩
  ext A
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    Finset.mem_image, releaseStep_eq_iff hK A ht]
  constructor
  · rintro ⟨hAd, hpA, hcard⟩
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard
    have hbA := Finset.mem_filter.mp (hb ▸ Finset.mem_singleton_self b)
    set H := A.filter fun s : Fin K => s.val < t.val - 1
    have hA : insert b (insert p H) = A := by
      ext s
      simp only [H, Finset.mem_insert, Finset.mem_filter]
      refine ⟨fun hs => ?_, fun hs => ?_⟩
      · rcases hs with rfl | rfl | ⟨hs, _⟩
        · exact hbA.1
        · exact hpA
        · exact hs
      · by_cases h1 : t.val ≤ s.val
        · exact Or.inl (Finset.mem_singleton.mp (hb ▸ Finset.mem_filter.mpr ⟨hs, h1⟩))
        · by_cases h2 : s.val = t.val - 1
          · exact Or.inr (Or.inl (Fin.ext h2))
          · exact Or.inr (Or.inr ⟨hs, by omega⟩)
    have hHc : H.card + 2 = d := by
      rw [← (insert_insert_releaseStep ht hbA.2 (H := H)
        fun s hs => (Finset.mem_filter.mp hs).2).2.2]
      exact (congrArg Finset.card hA).trans hAd
    refine ⟨(b, H), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbA.2⟩,
      Finset.mem_powersetCard.mpr ⟨fun s hs => Finset.mem_filter.mpr
        ⟨Finset.mem_univ s, (Finset.mem_filter.mp hs).2⟩, (by omega : H.card = d - 2)⟩⟩, hA⟩
  · rintro ⟨⟨b, H⟩, hbH, rfl⟩
    obtain ⟨hb, hH⟩ := Finset.mem_product.mp hbH
    obtain ⟨hf1, -, hc⟩ := insert_insert_releaseStep ht (Finset.mem_filter.mp hb).2
      fun s hs => (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hH).1 hs)).2
    have hHc := (Finset.mem_powersetCard.mp hH).2
    exact ⟨hc.trans (by omega), Finset.mem_insert_of_mem (Finset.mem_insert_self p H),
      by rw [hf1, Finset.card_singleton]⟩

/-- Exact count of `d`-subsets with `releaseStep = t` (`1 ≤ t.val`). -/
private theorem card_powersetCard_releaseStep {K d : ℕ} (hK : 1 ≤ K) {t : Fin K} (ht : 1 ≤ t.val) :
    (((Finset.univ : Finset (Fin K)).powersetCard d).filter
      fun A => releaseStep hK A = t).card =
      if 2 ≤ d then (K - t.val) * (t.val - 1).choose (d - 2) else 0 := by
  set p : Fin K := ⟨t.val - 1, by omega⟩
  by_cases hd : 2 ≤ d
  · have hfacts {bH : Fin K × Finset (Fin K)} (h : bH ∈ (Finset.univ.filter fun s : Fin K =>
        t.val ≤ s.val) ×ˢ (Finset.univ.filter fun s : Fin K => s.val < t.val - 1).powersetCard
          (d - 2)) :=
      insert_insert_releaseStep ht (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2
        fun s hs => (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp
          (Finset.mem_product.mp h).2).1 hs)).2
    rw [filter_releaseStep_eq_image hK ht hd, Finset.card_image_of_injOn, Finset.card_product,
      Finset.card_powersetCard, Cslib.ForMathlib.Fin.card_filter_le_val,
      Fin.card_filter_val_lt_of_le (by omega), ite_eq_left hd]
    intro bH hbH bH' hbH' h
    refine Prod.ext (Finset.singleton_injective ?_) ?_
    · rw [← (hfacts hbH).1, ← (hfacts hbH').1]
      exact congrArg (Finset.filter fun s : Fin K => t.val ≤ s.val) h
    · rw [← (hfacts hbH).2.1, ← (hfacts hbH').2.1]
      exact congrArg (Finset.filter fun s : Fin K => s.val < t.val - 1) h
  · simp only [hd, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro A hA hrel
    have hAd := (Finset.mem_powersetCard.mp hA).2
    have hr := (releaseStep_eq_iff hK A ht).mp hrel
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hr.2
    have hbF := Finset.mem_filter.mp (hb ▸ Finset.mem_singleton_self b)
    have hne : p ≠ b := fun he => by
      have h1 := congrArg Fin.val he
      dsimp [p] at h1
      omega
    have h2 : 2 ≤ A.card := Finset.one_lt_card.mpr ⟨p, hr.1, b, hbF.1, hne⟩
    omega

/-- `releaseTimePMF` rewritten as a bind over degree `d ← μ` followed by mapping `releaseStep`. -/
private theorem releaseTimePMF_eq_bind {K : ℕ} (hK : 1 ≤ K) (μ : PMF (Finset.Icc 1 K)) :
    releaseTimePMF hK μ = μ.bind fun d =>
      (uniformOfFinset ((Finset.univ : Finset (Fin K)).powersetCard d.val)
        (Finset.powersetCard_nonempty.mpr (by
          simpa [Finset.card_univ, Fintype.card_fin] using (Finset.mem_Icc.mp d.property).2))).map
        (releaseStep hK) := by
  rw [releaseTimePMF, ltSymbolPMF, PMF.map_bind]

/-- Exact release probability at step `0`: equals `μ(1)`. -/
theorem releaseTimePMF_zero_toReal {K : ℕ} (hK : 1 ≤ K) (μ : PMF (Finset.Icc 1 K)) :
    (releaseTimePMF hK μ ⟨0, hK⟩).toReal =
      (μ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩).toReal := by
  have hne (d : Finset.Icc 1 K) :
      ((Finset.univ : Finset (Fin K)).powersetCard d.val).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by
      simpa [Finset.card_univ, Fintype.card_fin] using (Finset.mem_Icc.mp d.property).2)
  rw [releaseTimePMF_eq_bind, Cslib.Probability.PMF.bind_apply_toReal,
    Finset.sum_eq_single ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩]
  · have hconst : (uniformOfFinset ((Finset.univ : Finset (Fin K)).powersetCard 1)
        (hne ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩)).map (releaseStep hK) = PMF.pure ⟨0, hK⟩ := by
      trans (uniformOfFinset ((Finset.univ : Finset (Fin K)).powersetCard 1)
        (hne ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩)).map (Function.const _ (⟨0, hK⟩ : Fin K))
      · apply Cslib.Probability.PMF.map_congr_on_support
        intro A hA
        have hc : A.card = 1 :=
          (Finset.mem_powersetCard.mp ((mem_support_uniformOfFinset_iff _ _).mp hA)).2
        simp [releaseStep, show ¬ (2 ≤ A.card) by omega]
      · simp
    rw [hconst, PMF.pure_apply_self, ENNReal.toReal_one, mul_one]
  · intro d _ hdne
    have hd2 : 2 ≤ d.val := by
      have := (Finset.mem_Icc.mp d.property).1
      have : d.val ≠ 1 := fun h => hdne (Subtype.ext h)
      omega
    have h0 : ((uniformOfFinset ((Finset.univ : Finset (Fin K)).powersetCard d.val) (hne d)).map
        (releaseStep hK) ⟨0, hK⟩) = 0 := by
      rw [PMF.map_apply]
      refine (tsum_congr fun A => ?_).trans tsum_zero
      by_cases hA : A ∈ (Finset.univ : Finset (Fin K)).powersetCard d.val
      · have hc : 2 ≤ A.card := (Finset.mem_powersetCard.mp hA).2.symm ▸ hd2
        have hne0 : (⟨0, hK⟩ : Fin K) ≠ releaseStep hK A := fun heq => by
          have hv := congrArg Fin.val heq
          simp [releaseStep, hc] at hv
        simp [hne0]
      · simp [uniformOfFinset_apply, hA]
    simp [h0]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Exact release probability at step `t` (`1 ≤ t.val`): equals `ltReleaseProb K w (K - t.val)`. -/
theorem releaseTimePMF_succ_toReal {K : ℕ} (hK : 1 ≤ K) (μ : PMF (Finset.Icc 1 K))
    {t : Fin K} (ht : 1 ≤ t.val) :
    (releaseTimePMF hK μ t).toReal =
      ltReleaseProb K (fun d => if h : d ∈ Finset.Icc 1 K then (μ ⟨d, h⟩).toReal else 0)
        (K - t.val) := by
  have hne (d : Finset.Icc 1 K) :
      ((Finset.univ : Finset (Fin K)).powersetCard d.val).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by
      simpa [Finset.card_univ, Fintype.card_fin] using (Finset.mem_Icc.mp d.property).2)
  rw [releaseTimePMF_eq_bind, Cslib.Probability.PMF.bind_apply_toReal]
  have hinner (d : Finset.Icc 1 K) :
      ((uniformOfFinset ((Finset.univ : Finset (Fin K)).powersetCard d.val) (hne d)).map
        (releaseStep hK) t).toReal =
        if 2 ≤ d.val then
          (((K - t.val : ℕ) : ℝ) * ((t.val - 1).choose (d.val - 2) : ℝ)) / (K.choose d.val : ℝ)
        else 0 := by
    have hset : ((uniformOfFinset ((Finset.univ : Finset (Fin K)).powersetCard d.val) (hne d)).map
        (releaseStep hK) t).toReal =
        ((uniformOfFinset ((Finset.univ : Finset (Fin K)).powersetCard d.val)
          (hne d)).toOuterMeasure {A | releaseStep hK A = t}).toReal := by
      rw [Cslib.Probability.PMF.map_apply_eq_toOuterMeasure]
    rw [hset, Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    change ((((Finset.univ : Finset (Fin K)).powersetCard d.val).filter
      fun A => releaseStep hK A = t).card : ℝ) / (K.choose d.val : ℝ) = _
    rw [card_powersetCard_releaseStep hK ht]
    split_ifs <;> push_cast <;> simp
  simp_rw [hinner]
  have hsum_cast : (∑ d : Finset.Icc 1 K, (μ d).toReal * (if 2 ≤ d.val then
      (((K - t.val : ℕ) : ℝ) * ((t.val - 1).choose (d.val - 2) : ℝ)) /
        (K.choose d.val : ℝ) else 0)) =
      ∑ d ∈ Finset.Icc 1 K, (if h : d ∈ Finset.Icc 1 K then (μ ⟨d, h⟩).toReal * (if 2 ≤ d then
        (((K - t.val : ℕ) : ℝ) * ((t.val - 1).choose (d - 2) : ℝ)) /
          (K.choose d : ℝ) else 0)
        else 0) := by
    rw [← Finset.sum_coe_sort (Finset.Icc 1 K)]
    exact Finset.sum_congr rfl fun d _ => by simp [d.property]
  rw [hsum_cast]
  unfold ltReleaseProb
  have hsub : Finset.Icc 2 (K - (K - t.val) + 1) ⊆ Finset.Icc 1 K := fun d hd => by
    have := Finset.mem_Icc.mp hd
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hd' := Finset.mem_Icc.mp hd
    simp only [hsub hd, ↓reduceDIte, hd'.1, ↓reduceIte,
      show K - (K - t.val) - 1 = t.val - 1 by omega]
  · intro d hd hnot
    simp only [hd, ↓reduceDIte]
    by_cases hd2 : 2 ≤ d
    · have hgt : t.val - 1 < d - 2 := by
        simp only [Finset.mem_Icc] at hnot
        omega
      simp [hd2, Nat.choose_eq_zero_of_lt hgt]
    · simp [hd2]

end Cslib.Code.LTCodes
