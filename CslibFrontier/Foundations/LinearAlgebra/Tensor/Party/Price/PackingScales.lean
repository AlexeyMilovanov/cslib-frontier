/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.RowLetters
public import CslibFrontier.Probability.LogisticGrid
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Foundations.Data.Nat.CeilDiv

/-!
# Absolute constants for the packed row budget

At the scales of [OpenAI2026HamiltonianPermanent, Theorem 11.2], the entropy budget at
unit radius and its first two derivatives are controlled by the row width.

## Main definitions

* `packingSlots` rounds the width up to a whole number of slots.

## Main results

* `packing_budget_bounds` controls the row budget at a fixed admissible scale.
* `eventually_packing_budget_bounds` specializes to the rounded logarithmic scale.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 11][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.PartyTensor.RowLetters

open Finset Filter Topology

/-- The number of slots in one row, `⌈w/m²⌉` for positive `m`. -/
@[expose] def packingSlots (w m : ℕ) : ℕ := (w + (m ^ 2 - 1)) / m ^ 2

/-- The slots cover the width with less than one slot of excess capacity. -/
theorem packingSlots_bounds {w m : ℕ} (hm : 0 < m) :
    w ≤ m ^ 2 * packingSlots w m ∧ m ^ 2 * packingSlots w m < w + m ^ 2 := by
  have hm2 : 0 < m ^ 2 := by positivity
  unfold packingSlots
  rw [show w + (m ^ 2 - 1) = w + m ^ 2 - 1 by omega, ← Nat.ceilDiv_eq_add_pred_div,
    Nat.mul_comm (m ^ 2)]
  exact ⟨Nat.le_ceilDiv_mul hm2, Nat.ceilDiv_mul_lt hm2⟩

private theorem packing_scale_ratios {w m : ℕ} (hm : 0 < m) (hw : 1000 * m ^ 3 ≤ w) :
    let q := packingSlots w m
    let b := m ^ 3
    let M : ℝ := 500 * m
    1 ≤ M ∧ (b : ℝ) ≤ w / 1000 ∧
      w / 500 ≤ b * (q / M) ∧ b * (q / M) ≤ w / 250 := by
  intro q b M
  obtain ⟨hlo, hhi⟩ := packingSlots_bounds (w := w) hm
  change w ≤ m ^ 2 * q at hlo
  change m ^ 2 * q < w + m ^ 2 at hhi
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hw' : 1000 * (m : ℝ) ^ 3 ≤ w := by exact_mod_cast hw
  have hlo' : (w : ℝ) ≤ (m : ℝ) ^ 2 * q := by exact_mod_cast hlo
  have hhi' : (m : ℝ) ^ 2 * q < w + (m : ℝ) ^ 2 := by exact_mod_cast hhi
  have hm2 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by
    simpa only [pow_succ, mul_one] using mul_le_mul_of_nonneg_left hm' (sq_nonneg (m : ℝ))
  have hr : (b : ℝ) * (q / M) = (m : ℝ) ^ 2 * q / 500 := by
    dsimp [b, M]
    push_cast
    field_simp
  exact ⟨by dsimp [M]; linarith, by dsimp [b]; push_cast; linarith,
    by rw [hr]; linarith, by rw [hr]; linarith⟩

open Real in
private theorem budget_deriv {q : ℕ} (θ : Fin q → ℝ) (b : ℕ) {r : ℝ} (hr : r ≠ 0) :
    deriv (budget θ b) r = b * ∑ j, softplusEntropy (-|θ j| / r) := by
  have h := (HasDerivAt.sum fun j (_ : j ∈ univ) =>
    hasDerivAt_transportCost (-|θ j|) hr).const_mul (b : ℝ)
  simp only [Finset.sum_fn] at h
  exact h.deriv

open Real in
private theorem abs_budget_second_le {q : ℕ} (θ : Fin q → ℝ) (b : ℕ) {r : ℝ}
    (hr : 1 / 2 ≤ r) (hr2 : r ≤ 2) :
    |deriv (deriv (budget θ b)) r| ≤ b * (256 * ∑ j, exp (-|θ j| / 4)) := by
  have hr0 : 0 < r := by linarith
  have he : deriv (budget θ b) =ᶠ[𝓝 r] (fun s => b * ∑ j, softplusEntropy (-|θ j| / s)) := by
    filter_upwards [eventually_ne_nhds hr0.ne'] with s hs using budget_deriv θ b hs
  have h := (HasDerivAt.sum fun j (_ : j ∈ univ) =>
    hasDerivAt_softplusEntropy_div (-|θ j|) hr0.ne').const_mul (b : ℝ)
  rw [he.deriv_eq]
  simp only [Finset.sum_fn] at h
  rw [h.deriv, abs_mul, Nat.abs_cast, mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg b)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  have hn := mul_nonneg (sigmoid_nonneg (-|θ j| / r))
    (sub_nonneg.mpr (sigmoid_le_one (-|θ j| / r)))
  rw [abs_of_nonneg (mul_nonneg (by positivity) hn)]
  simpa only [abs_neg, abs_abs] using transportCost_second_le_exp (t := -|θ j|) hr hr2

open Real in
/-- Equation (11.6) at the paper's scales, with absolute constants. The same upper
bound applies to the budget at radius two used to discard low-weight letters. -/
theorem packing_budget_bounds {w m : ℕ} (hm : 0 < m) (hw : 1000 * m ^ 3 ≤ w) :
    let b := m ^ 3
    let θ := midpointGrid (packingSlots w m) (500 * m)
    let F := budget θ b
    F 1 ≤ w ∧ F 2 ≤ w ∧ (w : ℝ) / 8000 ≤ deriv F 1 ∧ deriv F 1 ≤ w ∧
      ∀ r : ℝ, 1 / 2 ≤ r → r ≤ 2 → |deriv (deriv F) r| ≤ 10 * w := by
  intro b θ F
  let q := packingSlots w m
  let M : ℝ := 500 * m
  obtain ⟨hM, hb, hmin, hmax⟩ := packing_scale_ratios hm hw
  let mass := ∑ j, Real.exp (-|θ j| / 4)
  have hM0 := zero_lt_one.trans_le hM
  have hmass : (b : ℝ) * mass ≤ 17 * w / 500 := by
    have hs : mass ≤ 2 + 4 * (q / M) := by
      convert sum_exp_neg_abs_midpointGrid_le (n := q) hM0 (by norm_num : (0 : ℝ) < 1 / 4)
        using 1
      · apply sum_congr rfl
        intro i _
        change exp (-|θ i| / 4) = exp (-(1 / 4 * |θ i|))
        congr 1
        ring
      · ring
    linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg b), hb, hmax,
      (Nat.cast_nonneg w : (0 : ℝ) ≤ w)]
  have hbnd {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2) : F r ≤ w := by
    have h := sum_le_sum (s := univ) fun j _ =>
      transportCost_neg_le_exp (abs_nonneg (θ j)) hr hr'
    rw [← mul_sum] at h
    change b * ∑ j, transportCost r (-|θ j|) ≤ w
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg b), hmass,
      (Nat.cast_nonneg w : (0 : ℝ) ≤ w)]
  refine ⟨hbnd one_pos one_le_two, hbnd two_pos le_rfl, ?_, ?_, ?_⟩
  · rw [budget_deriv θ b one_ne_zero]
    let J := univ.filter fun j => |θ j| ≤ 1
    have hJ := le_card_abs_midpointGrid (n := q) hM0 hM
    rw [mul_one] at hJ
    have hs : (J.card : ℝ) * (1 / 4) ≤ ∑ j, softplusEntropy (-|θ j| / 1) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum (s := J) fun j hj =>
        quarter_le_softplusEntropy (t := -|θ j| / 1) ?_).trans ?_
      · simpa using (mem_filter.mp hj).2
      · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => softplusEntropy_nonneg _
    linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg b),
      mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg b), hmin, hb,
      (Nat.cast_nonneg w : (0 : ℝ) ≤ w)]
  · rw [budget_deriv θ b one_ne_zero]
    have h := sum_le_sum (s := univ) fun j _ =>
      softplusEntropy_div_le_exp (t := -|θ j|) one_pos one_le_two
    simp only [abs_neg, abs_abs, ← mul_sum] at h
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg b), hmass,
      (Nat.cast_nonneg w : (0 : ℝ) ≤ w)]
  · intro r hr hr2
    refine (abs_budget_second_le θ b hr hr2).trans ?_
    linarith only [hmass, (Nat.cast_nonneg w : (0 : ℝ) ≤ w)]

/-- Eventually the row-budget constants hold simultaneously for every admissible width. -/
theorem eventually_packing_budget_bounds :
    ∀ᶠ d : ℕ in atTop, ∀ w : ℕ, d * Nat.clog 2 d ≤ w →
      let m := Nat.clog 2 d
      let F := budget (midpointGrid (packingSlots w m) (500 * m)) (m ^ 3)
      F 1 ≤ w ∧ F 2 ≤ w ∧ (w : ℝ) / 8000 ≤ deriv F 1 ∧ deriv F 1 ≤ w ∧
        ∀ r : ℝ, 1 / 2 ≤ r → r ≤ 2 → |deriv (deriv F) r| ≤ 10 * w := by
  filter_upwards [Nat.eventually_mul_pow_clog_le 1000 3 (by decide : 1 < 2),
    eventually_ge_atTop 2] with d hd hd2
  intro w hw
  have hm : 0 < Nat.clog 2 d := Nat.clog_pos (by decide) hd2
  exact packing_budget_bounds hm (hd.trans ((Nat.le_mul_of_pos_right d hm).trans hw))

end Cslib.PartyTensor.RowLetters
