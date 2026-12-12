/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Rounding dual wire widths with uniform energy slack

The nonnegative dual optimizer is proportional to the supply mass times the wire distance.
Rounding it upwards costs one additive constant independent of the requested price or energy.
This calculation applies both to shrinking six-party motifs and to the dense port demand.

## Main results

* `exists_integer_widths_of_price_sq_le` rounds dual prices to integral widths.
  The additive energy allowance is independent of the prices and the energy budget.
-/

public section

namespace Cslib.Circuits.Frontier

open Finset

private theorem ceil_sq_le {x η : ℝ} (hx : 0 ≤ x) (hη : 0 < η) :
    (⌈x⌉₊ : ℝ) ^ 2 ≤ (1 + η) * x ^ 2 + (1 + 1 / η) := by
  have h := Nat.ceil_lt_add_one hx
  have hceil : (⌈x⌉₊ : ℝ) ^ 2 ≤ (x + 1) ^ 2 :=
    by gcongr
  refine hceil.trans ?_
  apply (mul_le_mul_iff_of_pos_right hη).mp
  field_simp
  nlinarith [sq_nonneg (η * x - 1)]

/-- Every demand price satisfying the weighted quadratic dual inequality is
dominated by an integral supply width vector of energy at most `H * E + C`. -/
theorem exists_integer_widths_of_price_sq_le {ι : Type*} [Fintype ι] (q : ι → ℝ)
    (hq : ∀ e, 0 < q e) {h H : ℝ} (hh : 0 < h) (hH : h < H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ι → ℝ) (P E : ℝ), (∀ e, 0 ≤ d e) → 0 ≤ E →
      P ^ 2 ≤ E * (h * ∑ e, q e * d e ^ 2) →
      ∃ w : ι → ℕ, P ≤ ∑ e, (w e : ℝ) * d e ∧
        ∑ e, (w e : ℝ) ^ 2 / q e ≤ H * E + C := by
  let η := H / h - 1
  have hη : 0 < η := sub_pos.mpr ((one_lt_div hh).mpr hH)
  refine ⟨∑ e, (1 + 1 / η) / q e, sum_nonneg fun e _ => div_nonneg (by positivity) (hq e).le, ?_⟩
  intro d P E hd hE hPS
  let S := ∑ e, q e * d e ^ 2
  change P ^ 2 ≤ E * (h * S) at hPS
  have hS : 0 ≤ S := sum_nonneg fun e _ => mul_nonneg (hq e).le (sq_nonneg _)
  rcases le_or_gt P 0 with hP | hP
  · refine ⟨fun _ => 0, by simpa using hP, ?_⟩
    simpa using add_nonneg (mul_nonneg (hh.trans hH).le hE)
      (sum_nonneg (s := Finset.univ) (f := fun e => (1 + 1 / η) / q e)
        fun e _ => div_nonneg (by positivity) (hq e).le)
  have hpos : 0 < S := hS.lt_of_ne' fun hz => by
    rw [hz, mul_zero, mul_zero] at hPS
    exact (sq_pos_of_pos hP).not_ge hPS
  have hz := hpos.ne'
  let t := P / S
  let x (e : ι) := t * q e * d e
  have ht : 0 ≤ t := div_nonneg hP.le hS
  have hx (e : ι) : 0 ≤ x e := mul_nonneg (mul_nonneg ht (hq e).le) (hd e)
  refine ⟨fun e => ⌈x e⌉₊, ?_, ?_⟩
  · change P ≤ ∑ e, (⌈x e⌉₊ : ℝ) * d e
    calc
      P = t * S := (div_mul_cancel₀ P hz).symm
      _ = ∑ e, x e * d e := by
        simp only [S, x, mul_sum]; apply sum_congr rfl; intros; ring
      _ ≤ _ := sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (Nat.le_ceil _) (hd e)
  · have htS : t ^ 2 * S ≤ h * E := by
      have hmul : t * S = P := div_mul_cancel₀ P hz
      apply (mul_le_mul_iff_of_pos_right hpos).mp
      calc
        t ^ 2 * S * S = (t * S) ^ 2 := by ring
        _ = P ^ 2 := by rw [hmul]
        _ ≤ _ := by linarith only [hPS]
    change ∑ e, (⌈x e⌉₊ : ℝ) ^ 2 / q e ≤ H * E + _
    calc
      _ ≤ ∑ e, ((1 + η) * (x e) ^ 2 + (1 + 1 / η)) / q e :=
        sum_le_sum fun e _ => div_le_div_of_nonneg_right (ceil_sq_le (hx e) hη) (hq e).le
      _ = (1 + η) * (t ^ 2 * S) + ∑ e, (1 + 1 / η) / q e := by
        simp only [S, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro e _
        dsimp [x]
        field_simp [(hq e).ne']
      _ ≤ _ := by
        have hcoeff : (1 + η) * h = H := by dsimp [η]; field_simp; ring
        grw [htS]
        rw [← mul_assoc, hcoeff]

end Cslib.Circuits.Frontier
