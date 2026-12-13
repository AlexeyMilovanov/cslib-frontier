/-
Copyright (c) 2026 Daniel M. Borkhus and Liyang1145. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus, Liyang1145
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import CslibFrontier.Foundations.Data.Finset.CardCover
import Mathlib.Data.Finset.Max

/-!
# Deterministic half-share designs

A family of `t` sets of size `m` on `n` points is a half-share design if for every nonempty
`A`, some set meets `A` in at least `|A| m / (2n)` points. For `0 < m ≤ n` such a design
exists exactly when `n ≤ t * m`. The first `⌈n/m⌉` consecutive blocks cover the universe, with
the last block shifted left if it would cross the endpoint. Averaging intersections over those
blocks proves the inequality. Singletons show that the coverage condition is necessary.

This gives a deterministic strengthening of the S5 half-share statement in CSLib Frontier
issue #13414; it does not prove the surrounding invariance lemma.

## Main definitions

* `HalfShareDesign n t m`: existence of a family of `t` blocks of size `m` on `n` points with
  the half-share property.

## Main results

* `halfShareDesign_iff`: the necessary and sufficient capacity bound for positive block size.
-/

public section

namespace Cslib.Combinatorics

open Finset

/-- The interval of length `m` starting at `i * m`, shifted left as needed to fit in `Fin n`. -/
private def halfShareBlock {n m : ℕ} (hm : m ≤ n) (i : ℕ) : Finset (Fin n) :=
  univ.map ⟨fun j : Fin m =>
    ⟨min (i * m) (n - m) + j.val, by
      have hj := j.isLt
      have hmin := min_le_right (i * m) (n - m)
      omega⟩, by
    intro j k h
    apply Fin.ext
    have hv := congrArg Fin.val h
    change min (i * m) (n - m) + j.val = min (i * m) (n - m) + k.val at hv
    omega⟩

private theorem card_halfShareBlock {n m : ℕ} (hm : m ≤ n) (i : ℕ) :
    (halfShareBlock hm i).card = m := by
  rw [halfShareBlock, card_map, card_univ, Fintype.card_fin]

private theorem mem_halfShareBlock_div {n m : ℕ} (hm : m ≤ n) (hmpos : 0 < m) (a : Fin n) :
    a ∈ halfShareBlock hm (a.val / m) := by
  let start := min (a.val / m * m) (n - m)
  have hstart : start ≤ a.val :=
    (min_le_left _ _).trans (Nat.div_mul_le_self _ _)
  have hstop : a.val < start + m := by
    dsimp only [start]
    by_cases hc : a.val / m * m ≤ n - m
    · rw [min_eq_left hc]
      exact Nat.lt_div_mul_add (a := a.val) (b := m) hmpos
    · rw [min_eq_right (le_of_lt (not_le.mp hc))]
      have ha := a.isLt
      omega
  let j : Fin m := ⟨a.val - start, by omega⟩
  apply mem_map.mpr
  refine ⟨j, mem_univ _, Fin.ext ?_⟩
  change start + (a.val - start) = a.val
  omega

/-- Existence of `t` blocks of size `m` on `n` points such that every nonempty set of points
has a half-share witness among the blocks. -/
@[expose] def HalfShareDesign (n t m : ℕ) : Prop :=
  ∃ M : Fin t → Finset (Fin n), (∀ i, (M i).card = m) ∧
    ∀ A : Finset (Fin n), A.Nonempty →
      ∃ i, A.card * m ≤ 2 * n * (M i ∩ A).card

/-- For positive block size at most `n`, total block capacity at least `n` is necessary and
sufficient for existence of a half-share design. -/
theorem halfShareDesign_iff {n t m : ℕ} (hmpos : 0 < m) (hm : m ≤ n) :
    HalfShareDesign n t m ↔ n ≤ t * m := by
  constructor
  · rintro ⟨M, hM, hshare⟩
    have hcover : ∀ a ∈ (univ : Finset (Fin n)), ∃ i ∈ (univ : Finset (Fin t)), a ∈ M i := by
      intro a _
      obtain ⟨i, hi⟩ := hshare {a} (singleton_nonempty a)
      refine ⟨i, mem_univ _, ?_⟩
      by_contra hnot
      rw [inter_singleton_of_notMem hnot, card_empty, Nat.mul_zero,
        card_singleton, Nat.one_mul] at hi
      omega
    have hcard := card_le_card_mul_of_forall_exists M hcover (fun i _ => (hM i).le)
    simpa only [card_univ, Fintype.card_fin] using hcard
  · intro hcap
    let k := (n - 1) / m + 1
    have hnpos : 0 < n := hmpos.trans_le hm
    have hkpos : 0 < k := Nat.succ_pos _
    have hkt : k ≤ t := Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hmpos).2 (by omega))
    have hnkm : n ≤ k * m := by
      have hd := Nat.lt_div_mul_add (a := n - 1) (b := m) hmpos
      dsimp only [k]
      rw [Nat.add_mul, one_mul]
      omega
    have hkm : k * m ≤ 2 * n := by
      have hle := Nat.div_mul_le_self (n - 1) m
      dsimp only [k]
      rw [Nat.add_mul, one_mul]
      omega
    refine ⟨fun i => halfShareBlock hm i.val, fun i => card_halfShareBlock hm i.val, ?_⟩
    intro A _
    have hku : (univ : Finset (Fin k)).Nonempty :=
      ⟨⟨0, hkpos⟩, mem_univ _⟩
    let f (i : Fin k) := halfShareBlock hm i.val ∩ A
    obtain ⟨i, _, hmax⟩ := exists_max_image univ (fun j : Fin k => (f j).card) hku
    have hcover : ∀ a ∈ A, ∃ j ∈ (univ : Finset (Fin k)), a ∈ f j := by
      intro a ha
      have hj : a.val / m < k := (Nat.div_lt_iff_lt_mul hmpos).2 (a.isLt.trans_le hnkm)
      exact ⟨⟨a.val / m, hj⟩, mem_univ _, mem_inter.2 ⟨mem_halfShareBlock_div hm hmpos a, ha⟩⟩
    have hcard : A.card ≤ k * (f i).card := by
      simpa only [card_univ, Fintype.card_fin] using
        card_le_card_mul_of_forall_exists f hcover hmax
    refine ⟨Fin.castLE hkt i, ?_⟩
    change A.card * m ≤ 2 * n * (f i).card
    calc
      A.card * m ≤ (k * (f i).card) * m := Nat.mul_le_mul_right _ hcard
      _ = (k * m) * (f i).card := by ac_rfl
      _ ≤ 2 * n * (f i).card := Nat.mul_le_mul_right _ hkm

-- The last interval is shifted to fit rather than shortened.
private example : halfShareBlock (n := 5) (m := 2) (by decide) 2 = {3, 4} := by decide

-- The strict size premise is necessary for the converse.
private example : HalfShareDesign 1 1 0 ∧ ¬ 1 ≤ 1 * 0 := by
  refine ⟨⟨fun _ => ∅, fun _ => rfl, ?_⟩, by decide⟩
  intro A _
  exact ⟨0, by simp⟩

-- Sufficient capacity alone does not allow oversized blocks.
private example : ¬ HalfShareDesign 1 1 2 := by
  rintro ⟨M, hM, _⟩
  have h := card_le_univ (M (0 : Fin 1))
  rw [hM 0, Fintype.card_fin] at h
  omega

end Cslib.Combinatorics
