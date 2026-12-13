/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.SpecialFunctions.Softplus
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Expect
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Logistic averages on a midpoint grid

The biases of the one-bias-per-site argument of #8623 are uniform on the `n` midpoints of equal
subintervals of `[-M, M]` (`Cslib.midpointGrid`). For an even number `n = 2 p` of points with
`1 ≤ M` and `2 M ≤ p`, the average of the entropy `Real.softplusEntropy` over the grid is at least
`1 / (8 M)` (`Cslib.inv_eight_mul_le_expect_softplusEntropy`), and the average of the envelope
`Real.logisticEnvelope` is at most `64 (1 / p + 4 / M)` (`Cslib.expect_logisticEnvelope_le`).
Both follow from comparing the grid with its spacing `M / p`. The entropy is at least `1/4` on the
`≈ p / M` points of `[-1, 1]` on each side, and the envelope is at most `64 e^{-|t|/4}`, whose grid
sum is geometric.

## Main definitions

* `Cslib.midpointGrid`: the midpoints of `n` equal subintervals of `[-M, M]`.

## Main results

* `Cslib.sum_exp_neg_abs_midpointGrid_le` bounds the exponential mass for any grid size.
* `Cslib.le_card_abs_midpointGrid` counts points in a symmetric central interval.
* `Cslib.inv_eight_mul_le_expect_softplusEntropy`, `Cslib.expect_logisticEnvelope_le`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 11,
  Theorem 11.2, proof of the row budget bounds][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib

open Finset Real
open scoped BigOperators

/-- The midpoint of the `ℓ`-th of `n` equal subintervals of `[-M, M]`. -/
@[expose] noncomputable def midpointGrid (n : ℕ) (M : ℝ) (ℓ : Fin n) : ℝ :=
  -M + (2 * ℓ + 1) * M / n

/-- Express the midpoint as an integer displacement times the half-spacing. -/
theorem midpointGrid_eq_int {n : ℕ} (M : ℝ) (j : Fin n) :
    midpointGrid n M j = M * (((2 * (j : ℕ) + 1 : ℤ) - n : ℤ) : ℝ) / n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos j)
  rw [midpointGrid]
  push_cast
  field_simp
  ring

/-- The midpoints of `[-M, M]` lie in it. -/
theorem abs_midpointGrid_le {n : ℕ} {M : ℝ} (hM : 0 ≤ M) (ℓ : Fin n) :
    |midpointGrid n M ℓ| ≤ M := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (Fin.pos ℓ).ne'
  have h0 : 0 ≤ (2 * (ℓ : ℝ) + 1) * M / n := by positivity
  have h2 : (2 * (ℓ : ℝ) + 1) * M / n ≤ 2 * M := by
    rw [div_le_iff₀ hn]; cast_nlinarith only [ℓ.isLt, hM]
  rw [midpointGrid, abs_le]
  constructor <;> linarith

/-- `1 / (1 - e^{-x}) ≤ 1 + 1 / x` for `x > 0`. -/
private theorem inv_one_sub_exp_neg_le {x : ℝ} (hx : 0 < x) : (1 - exp (-x))⁻¹ ≤ 1 + 1 / x := by
  have hlt : exp (-x) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hle : exp (-x) ≤ 1 / (1 + x) := by real_log [add_one_le_exp x]
  rw [inv_le_iff_one_le_mul₀' (by linarith)]
  have h1 : x / (1 + x) ≤ 1 - exp (-x) := by
    have : 1 - 1 / (1 + x) = x / (1 + x) := by field_simp; ring
    linarith
  calc (1 : ℝ) = x / (1 + x) * (1 + 1 / x) := by field_simp; ring
    _ ≤ (1 - exp (-x)) * (1 + 1 / x) := by gcongr

/-- The grid sum of `e^{-c|t|}` is at most `2 + n / (c M)`, also for odd grid sizes. -/
theorem sum_exp_neg_abs_midpointGrid_le {n : ℕ} {M c : ℝ} (hM : 0 < M) (hc : 0 < c) :
    ∑ j, exp (-(c * |midpointGrid n M j|)) ≤ 2 + n / (c * M) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- The rank counts whole grid spacings from zero and is injective on each half.
  let rank (j : Fin n) := ((2 * (j : ℕ) + 1 : ℤ) - n).natAbs / 2
  let δ := 2 * c * M / n
  have hδ : 0 < δ := by unfold δ; positivity
  have hterm (j : Fin n) : exp (-(c * |midpointGrid n M j|)) ≤ exp (-δ) ^ rank j := by
    have hr : (rank j : ℝ) * 2 ≤ (((2 * (j : ℕ) + 1 : ℤ) - n).natAbs : ℝ) := by
      unfold rank
      exact_mod_cast Nat.div_mul_le_self ((2 * (j : ℕ) + 1 : ℤ) - n).natAbs 2
    rw [midpointGrid_eq_int, abs_div, abs_mul, abs_of_pos hM, abs_of_pos hn', ← exp_natCast_mul,
      exp_le_exp, ← Int.cast_abs, ← Nat.cast_natAbs]
    unfold δ
    field_simp
    linarith
  have hhalf (s : Finset (Fin n)) (hs : Set.InjOn rank s) :
      ∑ j ∈ s, exp (-(c * |midpointGrid n M j|)) ≤ 1 + 1 / δ := by
    refine (sum_le_sum (fun j _ => hterm j)).trans ?_
    rw [← sum_image (g := rank) (f := fun k => exp (-δ) ^ k) hs]
    refine le_trans (b := ∑ k ∈ Ico 0 n, exp (-δ) ^ k) ?_ ?_
    · refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => by positivity
      obtain ⟨j, -, rfl⟩ := mem_image.mp hk
      simp only [mem_Ico, rank]
      omega
    · have hgeo := geom_sum_Ico_le_of_lt_one (m := 0) (n := n)
        (exp_pos (-δ)).le (exp_lt_one_iff.mpr (neg_neg_of_pos hδ))
      exact (by simpa using hgeo : _ ≤ (1 - exp (-δ))⁻¹).trans (inv_one_sub_exp_neg_le hδ)
  rw [← sum_filter_add_sum_filter_not univ (fun j : Fin n => n ≤ 2 * (j : ℕ) + 1)]
  have hadd : (1 + 1 / δ) + (1 + 1 / δ) = 2 + n / (c * M) := by
    unfold δ
    field_simp
    ring
  refine (add_le_add (hhalf _ ?_) (hhalf _ ?_)).trans_eq hadd
  all_goals
    intro i hi j hj he
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hi hj
    exact Fin.ext (by unfold rank at he; omega)

/-- At least `n r / M - 1` of the midpoints of `[-M, M]` lie in `[-r, r]`. -/
theorem le_card_abs_midpointGrid {n : ℕ} {M r : ℝ} (hM : 0 < M) (hrM : r ≤ M) :
    n * r / M - 1 ≤ ((univ.filter fun j : Fin n => |midpointGrid n M j| ≤ r).card : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let K := n * r / M
  rcases le_or_gt K 1 with hK | hK
  · exact (sub_nonpos.mpr hK).trans (Nat.cast_nonneg _)
  have hKn : K ≤ n := (div_le_iff₀ hM).mpr (by gcongr)
  -- Round both endpoints in the same direction, losing at most one midpoint.
  let a := ⌊(n - K + 1) / 2⌋₊
  let b := ⌊(n + K + 1) / 2⌋₊
  have ha : (a : ℝ) ≤ (n - K + 1) / 2 := Nat.floor_le (by linarith)
  have ha' : (n - K + 1) / 2 < a + 1 := Nat.lt_floor_add_one _
  have hb : (b : ℝ) ≤ (n + K + 1) / 2 := Nat.floor_le (by linarith)
  have hb' : (n + K + 1) / 2 < b + 1 := Nat.lt_floor_add_one _
  let J := univ.filter fun j : Fin n => |midpointGrid n M j| ≤ r
  have hsub : Ico a b ⊆ J.image Fin.val := by
    intro i hi
    obtain ⟨hai, hib⟩ := mem_Ico.mp hi
    have hia : (a : ℝ) ≤ i := by exact_mod_cast hai
    have hib' : (i : ℝ) + 1 ≤ b := by exact_mod_cast hib
    have hin : i < n := by exact_mod_cast (show (i : ℝ) < n by linarith)
    refine mem_image.mpr ⟨⟨i, hin⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    have hl : -(n * r / M) ≤ 2 * (i : ℝ) + 1 - n := by change -K ≤ _; linarith
    have hu : 2 * (i : ℝ) + 1 - n ≤ n * r / M := by change _ ≤ K; linarith
    rw [midpointGrid, abs_le]
    change -r ≤ -M + (2 * (i : ℝ) + 1) * M / n ∧ -M + (2 * (i : ℝ) + 1) * M / n ≤ r
    field_simp at hl hu ⊢
    constructor <;> linarith
  have hcard := (card_le_card hsub).trans card_image_le
  rw [Nat.card_Ico] at hcard
  change K - 1 ≤ (J.card : ℝ)
  cast_linarith only [ha, hb', Nat.sub_le_iff_le_add.mp hcard]

/-- **The envelope on the grid.** The average of `ψ` over `2 p` midpoints of `[-M, M]` is at most
`64 (1 / p + 4 / M)`. -/
theorem expect_logisticEnvelope_le {p : ℕ} (hp : 0 < p) {M : ℝ} (hM : 0 < M) :
    𝔼 ℓ : Fin (2 * p), logisticEnvelope (midpointGrid (2 * p) M ℓ) ≤ 64 * (1 / p + 4 / M) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hsum := sum_exp_neg_abs_midpointGrid_le (n := 2 * p) hM (by norm_num : (0 : ℝ) < 1 / 4)
  push_cast at hsum
  rw [Finset.expect_eq_sum_div_card, card_univ, Fintype.card_fin, div_le_iff₀ (by positivity)]
  calc ∑ ℓ : Fin (2 * p), logisticEnvelope (midpointGrid (2 * p) M ℓ)
      ≤ ∑ ℓ : Fin (2 * p), 64 * exp (-(1 / 4 * |midpointGrid (2 * p) M ℓ|)) := by
        gcongr with ℓ
        refine (logisticEnvelope_le_exp _).trans ?_
        gcongr <;> linarith
    _ = 64 * ∑ ℓ : Fin (2 * p), exp (-(1 / 4 * |midpointGrid (2 * p) M ℓ|)) := by
        rw [mul_sum]
    _ ≤ 64 * (2 + 2 * p / (1 / 4 * M)) := by gcongr
    _ = 64 * (1 / p + 4 / M) * ((2 * p : ℕ) : ℝ) := by
        push_cast; field_simp

/-- **The entropy on the grid.** For `1 ≤ M` and `2 M ≤ p`, the average of the entropy over
`2 p` midpoints of `[-M, M]` is at least `1 / (8 M)`. -/
theorem inv_eight_mul_le_expect_softplusEntropy {p : ℕ} {M : ℝ} (hM : 1 ≤ M)
    (hp : 2 * M ≤ p) :
    1 / (8 * M) ≤ 𝔼 ℓ : Fin (2 * p), softplusEntropy (midpointGrid (2 * p) M ℓ) := by
  have hM0 : 0 < M := by linarith
  have hp' : (0 : ℝ) < p := by linarith
  have hpn : 0 < p := by exact_mod_cast hp'
  let J := univ.filter fun j : Fin (2 * p) => |midpointGrid (2 * p) M j| ≤ 1
  have hJ := le_card_abs_midpointGrid (n := 2 * p) hM0 hM
  change _ ≤ (J.card : ℝ) at hJ
  push_cast at hJ
  rw [Finset.expect_eq_sum_div_card, card_univ, Fintype.card_fin, le_div_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _j ∈ J, (1 / 4 : ℝ) := by
      rw [sum_const, nsmul_eq_mul]
      push_cast
      field_simp at hJ ⊢
      linarith
    _ ≤ ∑ j ∈ J, softplusEntropy (midpointGrid (2 * p) M j) :=
      sum_le_sum fun _ hj => quarter_le_softplusEntropy (mem_filter.mp hj).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => softplusEntropy_nonneg _

end Cslib
