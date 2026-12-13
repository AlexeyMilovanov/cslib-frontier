/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Foundations.GroupTheory.Perm.Counting
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Ring

/-!
# Sampling splits under uniform arrival orders

In random-order online algorithms such as the threshold-price matroid secretary algorithm and the
price-sampling transversal secretary algorithm ([BabaioffImmorlicaKleinberg2007]), elements of a
finite ground set `α` arrive in uniformly random order `σ : Fin (Fintype.card α) ≃ α`. Observing
the first `s` arrivals defines the sample set `sampleSet σ s` and the remaining stream
`postSampleList σ s`, and `sampleMax w S` records the maximum weight observed in a sample `S`
(`0` when `S` is empty).

## Main definitions

* `Cslib.Probability.OptimalStopping.MatroidSecretary.sampleSet`,
  `.postSampleList`: the first `s` elements observed during sampling and the remaining arrival
  stream.
* `Cslib.Probability.OptimalStopping.MatroidSecretary.sampleMax`: maximum weight of a sample (`0`
  on empty samples).

## Main results

* `Cslib.Probability.OptimalStopping.MatroidSecretary.card_filter_mem_sample_not_mem_sample`:
  exact count `s * (n - s) * (n - 2)!` of arrival orders splitting any two distinct elements across
  the sample boundary.
* `Cslib.Probability.OptimalStopping.MatroidSecretary.one_fourth_le_prob_split`: for `n ≥ 2` and
  `s = (n + 1) / 2`, any chosen element `a` lands in the sample while a distinct `b` lands after
  it with probability at least `1 / 4`.
* `Cslib.Probability.OptimalStopping.MatroidSecretary.card_div_four_le_sum_sample`: for `a ∉ B`
  and `s = (n + 1) / 2`, the expected count of `B` after the sample while `a` is sampled is
  at least `|B| / 4`.
* `Cslib.Probability.OptimalStopping.MatroidSecretary.sampleMax_eq_of_mem_of_le`: uniqueness
  characterization of `sampleMax w S` when an element of `S` achieves the maximum weight.

## References

* [M. Babaioff, N. Immorlica, and R. Kleinberg, *Matroids, Secretary Problems, and Online
  Mechanisms*][BabaioffImmorlicaKleinberg2007], Sections 2–4
-/

public section

namespace Cslib.Probability.OptimalStopping.MatroidSecretary

open Cslib.Probability.PMF

/-- Every finite type admits an arrival order `Fin (Fintype.card α) ≃ α`. Scoped because both
`Nonempty` and `Equiv` are core/Mathlib declarations. -/
scoped instance instNonemptyPermCard (α : Type*) [Fintype α] :
    Nonempty (Fin (Fintype.card α) ≃ α) :=
  ⟨(Fintype.equivFin α).symm⟩

/-! ### Sampling splits under uniform arrival orders -/

section Sampling

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The sample set consisting of the first `s` elements in the arrival order `σ`. -/
@[expose] def sampleSet (σ : Fin (Fintype.card α) ≃ α) (s : ℕ) : Finset α :=
  (Finset.univ.filter fun t : Fin (Fintype.card α) => t.val < s).image σ

/-- The post-sample arrival sequence (elements arriving at times `s, …, n - 1` in order). -/
@[expose] def postSampleList (σ : Fin (Fintype.card α) ≃ α) (s : ℕ) : List α :=
  ((List.finRange (Fintype.card α)).drop s).map σ

@[simp]
theorem mem_sampleSet_iff (σ : Fin (Fintype.card α) ≃ α) (s : ℕ) (x : α) :
    x ∈ sampleSet σ s ↔ (σ.symm x).val < s := by
  simp only [sampleSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, fun h => ⟨σ.symm x, h, by simp⟩⟩
  rintro ⟨t, ht, rfl⟩
  simpa using ht

omit [DecidableEq α] in
@[simp]
theorem mem_postSampleList_iff (σ : Fin (Fintype.card α) ≃ α) (s : ℕ) (x : α) :
    x ∈ postSampleList σ s ↔ s ≤ (σ.symm x).val := by
  simp only [postSampleList, List.mem_map, List.mem_drop_iff_getElem, List.length_finRange,
    List.getElem_finRange]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    simp only [Equiv.symm_apply_apply, Fin.val_cast]
    omega
  · intro h
    refine ⟨σ.symm x, ⟨(σ.symm x).val - s, by omega, ?_⟩, by simp⟩
    ext
    simp only [Fin.val_cast]
    omega

theorem mem_postSampleList_iff_notMem_sampleSet (σ : Fin (Fintype.card α) ≃ α) (s : ℕ) (x : α) :
    x ∈ postSampleList σ s ↔ x ∉ sampleSet σ s := by
  rw [mem_postSampleList_iff, mem_sampleSet_iff, not_lt]

omit [DecidableEq α] in
theorem postSampleList_nodup (σ : Fin (Fintype.card α) ≃ α) (s : ℕ) :
    (postSampleList σ s).Nodup :=
  List.Nodup.map σ.injective ((List.nodup_finRange _).drop)

theorem sampleSet_nonempty {σ : Fin (Fintype.card α) ≃ α} {s : ℕ}
    (hs : 1 ≤ s) (hn : 1 ≤ Fintype.card α) : (sampleSet σ s).Nonempty :=
  ⟨σ ⟨0, hn⟩, (mem_sampleSet_iff σ s (σ ⟨0, hn⟩)).mpr (by simp; omega)⟩

/-- For any two distinct elements `a ≠ b` and sample size `s ≤ |α|`, exactly
`s * (|α| - s) * (|α| - 2)!` arrival orders place `a` in the sample and `b` after the sample. -/
theorem card_filter_mem_sample_not_mem_sample {a b : α} (hab : a ≠ b) {s : ℕ}
    (hs : s ≤ Fintype.card α) :
    (Finset.univ.filter fun σ : Fin (Fintype.card α) ≃ α =>
      a ∈ sampleSet σ s ∧ b ∉ sampleSet σ s).card =
      s * (Fintype.card α - s) * Nat.factorial (Fintype.card α - 2) := by
  set n := Fintype.card α
  let e : α ≃ Fin n := Fintype.equivFin α
  let conv : (Fin n ≃ α) ≃ Equiv.Perm (Fin n) :=
    { toFun := fun σ => e.symm.trans σ.symm
      invFun := fun τ => τ.symm.trans e.symm
      left_inv := fun σ => by
        ext x
        simp
      right_inv := fun τ => by
        ext x
        simp }
  have hbij : (Finset.univ.filter fun σ : Fin n ≃ α =>
      a ∈ sampleSet σ s ∧ b ∉ sampleSet σ s).card =
      (Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
        (τ (e a)).val < s ∧ s ≤ (τ (e b)).val).card :=
    Finset.card_equiv conv fun σ => by
      simp [conv, Equiv.trans_apply, mem_sampleSet_iff, not_lt]
  let P : Finset (Fin n) := Finset.univ.filter fun p : Fin n => p.val < s
  let Q : Finset (Fin n) := Finset.univ.filter fun q : Fin n => s ≤ q.val
  rw [hbij, Finset.card_eq_sum_card_fiberwise (t := P ×ˢ Q)
    (f := fun τ : Equiv.Perm (Fin n) => (τ (e a), τ (e b))) fun τ hτ => by
      simpa [P, Q] using hτ]
  have hfib : ∀ pq ∈ P ×ˢ Q,
      ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
        (τ (e a)).val < s ∧ s ≤ (τ (e b)).val).filter fun τ =>
        (τ (e a), τ (e b)) = pq).card = Nat.factorial (n - 2) := by
    rintro ⟨p, q⟩ hpq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, P, Q] at hpq
    have hfilt : ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
        (τ (e a)).val < s ∧ s ≤ (τ (e b)).val).filter fun τ =>
        (τ (e a), τ (e b)) = (p, q)) =
        Finset.univ.filter fun τ : Equiv.Perm (Fin n) => τ (e a) = p ∧ τ (e b) = q := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      exact ⟨fun h => h.2, fun ⟨h1, h2⟩ => ⟨⟨h1 ▸ hpq.1, h2 ▸ hpq.2⟩, h1, h2⟩⟩
    rw [hfilt, Equiv.Perm.card_filter_apply_eq_and_apply_eq (e.injective.ne hab),
      ite_eq_right (by rintro rfl; omega), Fintype.card_fin]
  have hP : P.card = s := by rw [Fin.card_filter_val_lt, min_eq_right hs]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_product, smul_eq_mul, hP,
    show Q.card = n - s from Cslib.ForMathlib.Fin.card_filter_le_val s]

/-- Under a uniformly random arrival order of `n ≥ 2` elements, observing `s = (n + 1) / 2`
elements puts any chosen `a` in the sample and any distinct `b` after the sample with probability
at least `1 / 4`. -/
theorem one_fourth_le_prob_split {a b : α} (hab : a ≠ b) (hn : 2 ≤ Fintype.card α) :
    (1 / 4 : ℝ) ≤
      ((uniformOfFintype (Fin (Fintype.card α) ≃ α)).toOuterMeasure
        {σ | a ∈ sampleSet σ ((Fintype.card α + 1) / 2) ∧
          b ∉ sampleSet σ ((Fintype.card α + 1) / 2)}).toReal := by
  classical
  set n := Fintype.card α
  set s := (n + 1) / 2
  rw [toOuterMeasure_uniformOfFintype_toReal]
  have hcard : Fintype.card (Fin n ≃ α) = Nat.factorial n := by
    rw [Fintype.card_equiv (Fintype.equivFin α).symm, Fintype.card_fin]
  have hfact : Nat.factorial n = n * (n - 1) * Nat.factorial (n - 2) := by
    obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [hm]
    simp [Nat.factorial_succ, mul_assoc]
  have hnum : n * (n - 1) ≤ 4 * (s * (n - s)) := by
    rcases Nat.even_or_odd' n with ⟨m, hm | hm⟩
    · rw [show s = m by omega, hm, show 2 * m - m = m by omega]
      exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_eq (by ring)
    · rw [show s = m + 1 by omega, hm, show 2 * m + 1 - (m + 1) = m by omega,
        show 2 * m + 1 - 1 = 2 * m by omega]
      calc (2 * m + 1) * (2 * m) = 4 * m * m + 2 * m := by ring
        _ ≤ 4 * m * m + 4 * m := by omega
        _ = 4 * ((m + 1) * m) := by ring
  have hle_nat : Fintype.card (Fin n ≃ α) ≤
      4 * (Finset.univ.filter fun σ : Fin n ≃ α =>
        a ∈ sampleSet σ s ∧ b ∉ sampleSet σ s).card := by
    rw [hcard, card_filter_mem_sample_not_mem_sample hab (by omega), hfact, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hnum
  have hden : (0 : ℝ) < (Fintype.card (Fin n ≃ α) : ℝ) := by
    rw [hcard]
    exact_mod_cast Nat.factorial_pos n
  simp only [Set.mem_ofPred_eq]
  rw [le_div_iff₀ hden]
  cast_linarith only [hle_nat]

/-- Under a uniformly random arrival order with sample size `s = (|α| + 1) / 2`, the expected
number of elements of `B` arriving after the sample, counted only when `a ∉ B` is sampled, is at
least `|B| / 4`. -/
theorem card_div_four_le_sum_sample {a : α} {B : Finset α} (ha : a ∉ B) :
    (B.card : ℝ) / 4 ≤ ∑ σ : Fin (Fintype.card α) ≃ α,
      (uniformOfFintype (Fin (Fintype.card α) ≃ α) σ).toReal *
        if a ∈ sampleSet σ ((Fintype.card α + 1) / 2) then
          ((B.filter fun b => b ∉ sampleSet σ ((Fintype.card α + 1) / 2)).card : ℝ)
        else 0 := by
  classical
  have hsplit (σ : Fin (Fintype.card α) ≃ α) :
      (if a ∈ sampleSet σ ((Fintype.card α + 1) / 2) then
          ((B.filter fun b => b ∉ sampleSet σ ((Fintype.card α + 1) / 2)).card : ℝ) else 0) =
        ∑ b ∈ B, if a ∈ sampleSet σ ((Fintype.card α + 1) / 2) ∧
          b ∉ sampleSet σ ((Fintype.card α + 1) / 2) then 1 else 0 := by
    split_ifs with haS <;> simp [haS, Finset.sum_boole]
  simp_rw [hsplit, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc (B.card : ℝ) / 4 = ∑ _b ∈ B, (1 / 4 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ _ := Finset.sum_le_sum fun b hb =>
      let hab : a ≠ b := fun h => ha (h ▸ hb)
      (one_fourth_le_prob_split hab
        ((Finset.card_pair hab).symm.trans_le (Finset.card_le_univ _))).trans_eq
        (toOuterMeasure_toReal_eq_sum_ite _ _)

end Sampling

/-! ### Sample maximum weight -/

section SampleMax

/-- Maximum weight of a sample `S`, or `0` when empty. -/
@[expose] def sampleMax {α : Type*} (w : α → ℝ) (S : Finset α) : ℝ :=
  if h : S.Nonempty then S.sup' h w else 0

theorem sampleMax_nonempty {α : Type*} {w : α → ℝ} {S : Finset α} (hS : S.Nonempty) :
    sampleMax w S = S.sup' hS w := by
  classical
  simp [sampleMax, hS]

theorem le_sampleMax_of_mem {α : Type*} {w : α → ℝ} {S : Finset α} {x : α} (hx : x ∈ S) :
    w x ≤ sampleMax w S := by
  have hS : S.Nonempty := ⟨x, hx⟩
  rw [sampleMax_nonempty hS]
  exact Finset.le_sup' w hx

theorem sampleMax_le {α : Type*} {w : α → ℝ} {S : Finset α} {b : ℝ} (hS : S.Nonempty)
    (hb : ∀ x ∈ S, w x ≤ b) : sampleMax w S ≤ b := by
  rw [sampleMax_nonempty hS]
  exact Finset.sup'_le hS w hb

theorem exists_mem_sampleMax {α : Type*} {w : α → ℝ} {S : Finset α} (hS : S.Nonempty) :
    ∃ x ∈ S, sampleMax w S = w x := by
  obtain ⟨x, hx, hmax⟩ := S.exists_max_image w hS
  refine ⟨x, hx, le_antisymm (sampleMax_le hS fun y hy => hmax y hy) (le_sampleMax_of_mem hx)⟩

/-- If `a ∈ S` attains the maximum weight on `S`, then `sampleMax w S = w a`. -/
theorem sampleMax_eq_of_mem_of_le {α : Type*} {w : α → ℝ} {S : Finset α} {a : α}
    (ha : a ∈ S) (hmax : ∀ y ∈ S, w y ≤ w a) : sampleMax w S = w a :=
  le_antisymm (sampleMax_le ⟨a, ha⟩ hmax) (le_sampleMax_of_mem ha)

end SampleMax

end Cslib.Probability.OptimalStopping.MatroidSecretary
