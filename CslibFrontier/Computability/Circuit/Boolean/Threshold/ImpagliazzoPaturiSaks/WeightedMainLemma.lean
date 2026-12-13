/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.MainLemma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The weighted main lemma of Impagliazzo, Paturi and Saks

This module proves a variant of Lemma 6.1 of
[Impagliazzo, Paturi and Saks][ImpagliazzoPaturiSaks1997] as a count. Besides making every
function depend on at most one free variable, as in Lemma 3.1 (`main_lemma`), the restriction
keeps the total weight `X` of the functions that stay nonconstant small: for weights `g i` with
total `W`,

`n ≤ 2 (4k² + 2) |F|` and `k n X ≤ (4k² + 2) W |F|`.

The original combines Markov's inequality with a Chernoff bound. Here a single averaging argument
over the weighted outcomes of the process `A(2k)` suffices: Lemma 5.2 (`lemma_5_2`) gives
`2k · E[X] ≤ W`, and together with `expected_finalFree` some outcome satisfies
`2k n X + n W ≤ 2 (4k² + 2) W |F|`. Only the ratio `X / |F|` matters later, and it is as small as
in the original up to constants. The original's bounds `X ≤ W / (8δ)` and `|F| ≥ n / (9δ)²` (under
`n / (9δ)² ≥ 4`) are not stated; neither form implies the other.

## Main results

* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.main_lemma_weighted`: a variant of Lemma 6.1.
* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.main_lemma_weighted_rel`: the variant relative to a
  subcube.

## References

* [R. Impagliazzo, R. Paturi, M. E. Saks, *Size--Depth Tradeoffs for Threshold Circuits*,
  Section 6, Lemma 6.1][ImpagliazzoPaturiSaks1997]
-/

public section

namespace Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks

open BitString Finset

variable {n m : ℕ}

section Weighted

variable (S : Fin m → Finset (Fin n)) (f : Fin m → BitString n → Bool) (β : Fin m → BitString n)
  (hf : ∀ i, Monotone fun x => f i (x + β i))
  (hS : ∀ i α α', (∀ x ∈ S i, α x = α' x) → f i α = f i α')

include hf hS

open scoped Classical in
/-- A variant of Lemma 6.1 of [Impagliazzo, Paturi and Saks][ImpagliazzoPaturiSaks1997], not the
cited statement: it bounds the ratio `X / |F|` that the proof of Theorem 3 uses instead of the
original's separate bounds on `X` and `|F|`. Under the hypotheses of
`main_lemma`, for weights `g`, some restriction leaves at least `n / (2 (4k² + 2))` variables free,
makes every function depend on at most one of them, and the functions that stay nonconstant have
total weight `X` with `k n X ≤ (4k² + 2) (Σ g) |F|`. -/
theorem main_lemma_weighted (k : ℕ) (hk : 1 ≤ k) (hsum : ∑ h, (S h).card ≤ n * k)
    (g : Fin m → ℕ) :
    ∃ ρ : BitString n, ∃ F : Finset (Fin n), n ≤ 2 * (4 * k * k + 2) * F.card ∧
      (∀ h, AtMostOneFree (f h) ρ F) ∧
      k * n * ∑ h ∈ univ.filter (fun h => ¬ ConstOn (f h) ρ F), g h
        ≤ (4 * k * k + 2) * (∑ h, g h) * F.card := by
  by_cases hW : ∑ h, g h = 0
  · obtain ⟨ρ, F, h1, h2⟩ := main_lemma S f β hf hS k hk hsum
    refine ⟨ρ, F, ?_, h2, ?_⟩
    · calc n ≤ (4 * k * k + 2) * F.card := h1
        _ ≤ 2 * (4 * k * k + 2) * F.card := by
          apply Nat.mul_le_mul_right
          omega
    · have : ∑ h ∈ univ.filter (fun h => ¬ ConstOn (f h) ρ F), g h = 0 := by
        apply sum_eq_zero
        intro h _
        exact (sum_eq_zero_iff.1 hW) h (mem_univ _)
      rw [this]
      simp
  have hWp : 0 < ∑ h, g h := Nat.pos_of_ne_zero hW
  set Wg := ∑ h, g h with hWg
  set c := 4 * k * k + 2 with hc
  let X : Outcome n m → ℕ := fun ω => ∑ h, (if NonConst f β ω h then 1 else 0) * g h
  have hE := expected_finalFree S f β hf hS k hk hsum
  -- Lemma 5.2 with `q = 1`: `2k · E[X] ≤ W`
  have hB : 2 * k * ∑ ω ∈ outcomes S, weight (2 * k) ω * X ω
      ≤ Wg * ∑ ω ∈ outcomes S, weight (2 * k) ω := by
    have e1 : ∑ ω ∈ outcomes S, weight (2 * k) ω * X ω =
        ∑ h, g h * ∑ ω ∈ outcomes S, weight (2 * k) ω *
          ((if NonConst f β ω h then 1 else 0) * 1) := by
      simp only [X, Finset.mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro h _
      apply sum_congr rfl
      intro ω _
      ring
    rw [e1, Finset.mul_sum, hWg, Finset.sum_mul]
    apply sum_le_sum
    intro h _
    have l := lemma_5_2 S (2 * k) f β hf hS h (fun _ => 1)
    calc 2 * k * (g h * ∑ ω ∈ outcomes S, weight (2 * k) ω *
          ((if NonConst f β ω h then 1 else 0) * 1))
        = g h * (2 * k * ∑ ω ∈ outcomes S, weight (2 * k) ω *
          ((if NonConst f β ω h then 1 else 0) * 1)) := by ring
      _ ≤ g h * ∑ ω ∈ outcomes S, weight (2 * k) ω * 1 := Nat.mul_le_mul_left _ l
      _ = g h * ∑ ω ∈ outcomes S, weight (2 * k) ω := by simp
  have eL : ∑ ω ∈ outcomes S, weight (2 * k) ω * (2 * k * n * X ω + n * Wg)
      = n * (2 * k * ∑ ω ∈ outcomes S, weight (2 * k) ω * X ω)
        + n * Wg * ∑ ω ∈ outcomes S, weight (2 * k) ω := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro ω _
    ring
  have eR : ∑ ω ∈ outcomes S, weight (2 * k) ω * (2 * c * Wg * (finalFree S f β ω).card)
      = 2 * Wg * (c * ∑ ω ∈ outcomes S, weight (2 * k) ω * (finalFree S f β ω).card) := by
    simp only [Finset.mul_sum]
    apply sum_congr rfl
    intro ω _
    ring
  -- the combined mean value statement
  have key : ∑ ω ∈ outcomes S, weight (2 * k) ω * (2 * k * n * X ω + n * Wg)
      ≤ ∑ ω ∈ outcomes S, weight (2 * k) ω * (2 * c * Wg * (finalFree S f β ω).card) := by
    rw [eL, eR]
    calc n * (2 * k * ∑ ω ∈ outcomes S, weight (2 * k) ω * X ω)
          + n * Wg * ∑ ω ∈ outcomes S, weight (2 * k) ω
        ≤ n * (Wg * ∑ ω ∈ outcomes S, weight (2 * k) ω)
          + n * Wg * ∑ ω ∈ outcomes S, weight (2 * k) ω :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hB) _
      _ = 2 * Wg * (n * ∑ ω ∈ outcomes S, weight (2 * k) ω) := by ring
      _ ≤ 2 * Wg * (c * ∑ ω ∈ outcomes S, weight (2 * k) ω * (finalFree S f β ω).card) :=
          Nat.mul_le_mul_left _ hE
  have hne : (outcomes S).Nonempty :=
    ⟨(fun _ => none, fun _ => choice0), by simp [outcomes, lotsOf]⟩
  obtain ⟨ω, _, hle⟩ := Finset.exists_le_of_sum_le hne key
  have hle' := Nat.le_of_mul_le_mul_left hle (weight_pos (by omega) ω)
  refine ⟨assignment β ω.1 ω.2, finalFree S f β ω, ?_,
    fun h => atMostOneFree_finalFree S f β hS ω h, ?_⟩
  · have : n * Wg ≤ 2 * c * (finalFree S f β ω).card * Wg := by
      calc n * Wg ≤ 2 * k * n * X ω + n * Wg := Nat.le_add_left _ _
        _ ≤ 2 * c * Wg * (finalFree S f β ω).card := hle'
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right this hWp
  · have hX : ∑ h ∈ univ.filter
        (fun h => ¬ ConstOn (f h) (assignment β ω.1 ω.2) (finalFree S f β ω)), g h ≤ X ω := by
      rw [sum_filter]
      apply sum_le_sum
      intro h _
      by_cases hk2 : ConstOn (f h) (assignment β ω.1 ω.2) (finalFree S f β ω)
      · simp [hk2]
      · have hch : NonConst f β ω h := fun hko =>
          hk2 (hko.refines ⟨finalFree_subset S f β ω, fun _ _ => rfl⟩)
        simp [hk2, hch]
    have h3 : k * n * ∑ h ∈ univ.filter
        (fun h => ¬ ConstOn (f h) (assignment β ω.1 ω.2) (finalFree S f β ω)), g h
          ≤ k * n * X ω :=
      Nat.mul_le_mul_left _ hX
    nlinarith [h3, hle']

end Weighted

section Relative

variable (z : BitString n) (F : Finset (Fin n))

open scoped Classical in
/-- The variant of Lemma 6.1 relative to a subcube, not the cited statement: only the support
variables inside `F` are counted. -/
theorem main_lemma_weighted_rel (f : Fin m → BitString n → Bool) (β : Fin m → BitString n)
    (hf : ∀ i, Monotone fun x => f i (x + β i)) (S : Fin m → Finset (Fin n))
    (hS : ∀ i x y, (∀ j ∈ S i, x j = y j) → f i x = f i y)
    (k : ℕ) (hk : 1 ≤ k) (hsum : ∑ i, (S i ∩ F).card ≤ F.card * k) (g : Fin m → ℕ) :
    ∃ z' F', Refines z F z' F' ∧ F.card ≤ 2 * (4 * k * k + 2) * F'.card ∧
      (∀ i, AtMostOneFree (f i) z' F') ∧
      k * F.card * ∑ i ∈ univ.filter (fun i => ¬ ConstOn (f i) z' F'), g i
        ≤ (4 * k * k + 2) * (∑ i, g i) * F'.card := by
  have hsum' : ∑ i, (liftSupport F S i).card ≤ F.card * k := by
    simpa only [card_liftSupport] using hsum
  obtain ⟨zk, Fk, hc, hk', hX⟩ := main_lemma_weighted (liftSupport F S) (liftGate z F f)
    (liftShift F β) (monotone_liftGate_add z F hf) (liftGate_congr z F hS) k hk hsum' g
  refine ⟨_, _, refines_lift z F zk Fk, ?_, fun i => AtMostOneFree.of_lift z F (hk' i), ?_⟩
  · rw [card_map]
    exact hc
  · rw [card_map]
    refine le_trans (Nat.mul_le_mul_left _ ?_) hX
    apply sum_le_sum_of_subset
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact fun hko => hi (ConstOn.of_lift z F hko)

end Relative

end Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks
