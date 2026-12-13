/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD

/-!
# Sums over zipped lists

Rewrite `((la.zip lb).map f).sum` as a `Finset.range` or `Fin` sum using defaulted lookups
(`List.sum_map_zip_eq_sum_range`, `List.sum_map_zip_eq_sum_fin`), and simplify sums over zipped
`List.ofFn` arrays directly to `Fin` sums (`List.sum_map_zip_ofFn`).

## Main results

* `List.exists_of_mem_zipWith`: every member of `List.zipWith f l₁ l₂` comes from elements of
  `l₁` and `l₂`.
* `List.sum_map_zip_eq_sum_range`: `((la.zip lb).map f).sum` as a `Finset.range` sum over
  `min la.length lb.length`.
* `List.sum_map_zip_eq_sum_fin`: `((la.zip lb).map f).sum` as a `Fin k` sum when both lists have
  length `k`.
* `List.sum_map_zip_ofFn`: `(((List.ofFn fa).zip (List.ofFn fb)).map f).sum = ∑ i, f (fa i, fb i)`.
* `List.sum_zipWith_eq_sum_range`, `List.sum_zipWith_map_range_right`: `List.zipWith` sums over
  finite ranges using defaulted lookups.
-/

public section

namespace List

/-- Every element of `List.zipWith f l₁ l₂` is `f a b` for some `a ∈ l₁` and `b ∈ l₂`. -/
theorem exists_of_mem_zipWith {α β γ : Type*} {f : α → β → γ} {l₁ : List α} {l₂ : List β}
    {c : γ} (h : c ∈ List.zipWith f l₁ l₂) : ∃ a ∈ l₁, ∃ b ∈ l₂, f a b = c := by
  rw [← List.map_uncurry_zip_eq_zipWith, List.mem_map] at h
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := h
  exact ⟨a, (List.of_mem_zip hab).1, b, (List.of_mem_zip hab).2, rfl⟩

/-- A sum over `la.zip lb` is a `Finset.range` sum over `min la.length lb.length` using
defaulted lookups. -/
theorem sum_map_zip_eq_sum_range {α β M : Type*} [AddCommMonoid M] (da : α) (db : β)
    (la : List α) (lb : List β) (f : α × β → M) :
    ((la.zip lb).map f).sum =
      ∑ i ∈ Finset.range (min la.length lb.length), f (la.getD i da, lb.getD i db) := by
  rw [← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have ⟨ha, hb⟩ := Nat.lt_min.mp (by simpa using hi : i < min la.length lb.length)
  simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn,
    List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]

/-- A sum over `la.zip lb` for two lists of length `k` is a `Fin k` sum using defaulted lookups. -/
theorem sum_map_zip_eq_sum_fin {α β M : Type*} [AddCommMonoid M] {k : ℕ} (da : α) (db : β)
    {la : List α} {lb : List β} (ha : la.length = k) (hb : lb.length = k) (f : α × β → M) :
    ((la.zip lb).map f).sum =
      ∑ i : Fin k, f (la.getD i.val da, lb.getD i.val db) := by
  rw [sum_map_zip_eq_sum_range da db la lb f, ha, hb, min_self, ← Fin.sum_univ_eq_sum_range]

/-- A sum over `(List.ofFn fa).zip (List.ofFn fb)` is the `Fin n` sum of `f (fa i, fb i)`. -/
theorem sum_map_zip_ofFn {α β M : Type*} [AddCommMonoid M] {n : ℕ}
    (fa : Fin n → α) (fb : Fin n → β) (f : α × β → M) :
    (((List.ofFn fa).zip (List.ofFn fb)).map f).sum = ∑ i : Fin n, f (fa i, fb i) := by
  rw [← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]

/-- The sum of `List.zipWith f u w` equals the finite sum over `min u.length w.length` of
`f (u.getD i da) (w.getD i db)`. -/
theorem sum_zipWith_eq_sum_range {α β M : Type*} [AddCommMonoid M]
    (f : α → β → M) (da : α) (db : β) (u : List α) (w : List β) :
    (List.zipWith f u w).sum =
      ∑ i ∈ Finset.range (min u.length w.length), f (u.getD i da) (w.getD i db) := by
  rw [← List.map_uncurry_zip_eq_zipWith, List.sum_map_zip_eq_sum_range da db]
  rfl

/-- Summing `List.zipWith f row ((List.range k).map x)` when `row.length ≤ k` evaluates `x`
directly at each valid index `i < row.length`. -/
theorem sum_zipWith_map_range_right {α β M : Type*} [AddCommMonoid M]
    (f : α → β → M) (da : α) {row : List α} {k : ℕ} (hlen : row.length ≤ k)
    (x : ℕ → β) :
    (List.zipWith f row ((List.range k).map x)).sum =
      ∑ i ∈ Finset.range row.length, f (row.getD i da) (x i) := by
  rw [sum_zipWith_eq_sum_range f da (x 0), List.length_map, List.length_range,
    Nat.min_eq_left hlen]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [List.getD_eq_getElem ((List.range k).map x) (x 0)
      (by simpa using (Finset.mem_range.mp hi).trans_le hlen),
    List.getElem_map, List.getElem_range]

end List
