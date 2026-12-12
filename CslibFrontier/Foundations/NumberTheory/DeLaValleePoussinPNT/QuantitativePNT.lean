/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.NumberTheory.Chebyshev
import CslibFrontier.Foundations.NumberTheory.DeLaValleePoussinPNT.PerronContour
import CslibFrontier.Tactic.SumRing

/-!
# Monotone Unsmoothing and Stretched-Exponential Quantitative PNT

This module unsmooths the `ψ₁` contour-shift estimate from
`CslibFrontier/Foundations/NumberTheory/DeLaValleePoussinPNT/PerronContour.lean` to recover
stretched-exponential error bounds `O(x * exp(-c * (log x) ^ (1 / 10)))` for `Chebyshev.psi` and
`Chebyshev.theta`, together with arbitrary inverse-power-of-log error bounds `O(x / (log x) ^ k)`
for every `k : ℕ` (an intermediate step toward the classical `O(x * exp(-c * √(log x)))` de la
Vallée Poussin error term; #13863).

## Main results

* `Cslib.NumberTheory.DeLaValleePoussinPNT.exists_chebyshevPsi_exp_log_tenth_bound`:
  `|Chebyshev.psi x - x| ≤ C * x * exp(-c * (log x) ^ (1 / 10))` for all sufficiently large `x`.
* `Cslib.NumberTheory.DeLaValleePoussinPNT.exists_chebyshevTheta_exp_log_tenth_bound`:
  `|Chebyshev.theta x - x| ≤ C * x * exp(-c * (log x) ^ (1 / 10))` for all sufficiently large `x`.
* `Cslib.NumberTheory.DeLaValleePoussinPNT.exists_chebyshevPsi_sub_le_div_log_pow`:
  `|Chebyshev.psi x - x| ≤ C * x / (log x) ^ k` for every `k : ℕ`.
* `Cslib.NumberTheory.DeLaValleePoussinPNT.exists_chebyshevTheta_sub_le_div_log_pow`:
  `|Chebyshev.theta x - x| ≤ C * x / (log x) ^ k` for every `k : ℕ`.

## Implementation notes

Because `Chebyshev.psi` is monotone and `chebyshevPsi1` is its discrete integral, forward and
backward difference quotients of step `h = x * exp(-(c / 4) * (log x) ^ (1 / 10))` sandwich
`Chebyshev.psi x` with error `O(h + x ^ 2 * δ ^ 2 / h) = O(x * δ)`. Passage from `ψ` to `θ`
absorbs Mathlib's `Chebyshev.psi_sub_theta_le` bound `2 * √x * log x` into the stretched
exponential, and `poly_mul_exp_neg_le` turns the stretched exponential into `O(1 / (log x) ^ k)`
for every `k : ℕ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Cslib.NumberTheory.DeLaValleePoussinPNT

open scoped BigOperators
open Finset

/-! ### Monotone Unsmoothing from `ψ₁` to `ψ` -/

section Unsmoothing

private lemma psi1_sub_bounds {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * Chebyshev.psi a ≤ chebyshevPsi1 b - chebyshevPsi1 a ∧
      chebyshevPsi1 b - chebyshevPsi1 a ≤ (b - a) * Chebyshev.psi b := by
  have hsub : Finset.Ioc 0 ⌊a⌋₊ ⊆ Finset.Ioc 0 ⌊b⌋₊ :=
    Finset.Ioc_subset_Ioc_right (Nat.floor_mono hab)
  have hdiff : chebyshevPsi1 b - chebyshevPsi1 a = (b - a) * Chebyshev.psi a +
      ∑ n ∈ Finset.Ioc 0 ⌊b⌋₊ \ Finset.Ioc 0 ⌊a⌋₊,
        (b - (n : ℝ)) * ArithmeticFunction.vonMangoldt n := by
    rw [chebyshevPsi1, chebyshevPsi1, Chebyshev.psi, ← Finset.sum_sdiff hsub]
    sum_ring
  have hpsi_split : Chebyshev.psi b = Chebyshev.psi a +
      ∑ n ∈ Finset.Ioc 0 ⌊b⌋₊ \ Finset.Ioc 0 ⌊a⌋₊, ArithmeticFunction.vonMangoldt n := by
    unfold Chebyshev.psi
    rw [← Finset.sum_sdiff hsub]
    ring
  constructor
  · rw [hdiff]
    have hnn : 0 ≤ ∑ n ∈ Finset.Ioc 0 ⌊b⌋₊ \ Finset.Ioc 0 ⌊a⌋₊,
        (b - (n : ℝ)) * ArithmeticFunction.vonMangoldt n := Finset.sum_nonneg fun n hn => by
      have hnb := (Nat.le_floor_iff (le_trans ha hab)).mp
        (Finset.mem_Ioc.mp (Finset.mem_sdiff.mp hn).left).right
      exact mul_nonneg (by linarith) ArithmeticFunction.vonMangoldt_nonneg
    linarith
  · rw [hdiff, hpsi_split, mul_add, Finset.mul_sum]
    have hle : ∑ n ∈ Finset.Ioc 0 ⌊b⌋₊ \ Finset.Ioc 0 ⌊a⌋₊,
          (b - (n : ℝ)) * ArithmeticFunction.vonMangoldt n ≤
        ∑ n ∈ Finset.Ioc 0 ⌊b⌋₊ \ Finset.Ioc 0 ⌊a⌋₊,
          (b - a) * ArithmeticFunction.vonMangoldt n := Finset.sum_le_sum fun n hn => by
      have hmem := Finset.mem_sdiff.mp hn
      have ha_lt : a < (n : ℝ) := (Nat.floor_lt ha).mp (Nat.lt_of_not_le fun h =>
        hmem.right (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hmem.left).left, h⟩))
      exact mul_le_mul_of_nonneg_right (by linarith) ArithmeticFunction.vonMangoldt_nonneg
    linarith

/-- Bundled `ψ₁` remainder bounds at `x`, `x + h`, and `x - h`. -/
private structure Psi1ShiftBounds (C c x h : ℝ) : Prop where
  at_x : |chebyshevPsi1 x - x ^ 2 / 2| ≤
    C * x ^ 2 * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10))
  at_add : |chebyshevPsi1 (x + h) - (x + h) ^ 2 / 2| ≤
    4 * C * x ^ 2 * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10))
  at_sub : |chebyshevPsi1 (x - h) - (x - h) ^ 2 / 2| ≤
    C * x ^ 2 * Real.exp (-(3 * c / 4) * (Real.log x) ^ ((1 : ℝ) / 10))

private lemma chebyshevPsi1_shift_bounds {C c x₀ x h : ℝ} (hC0 : 0 < C) (hc0 : 0 < c)
    (hx₀2 : 2 ≤ x₀) (hx_2x0 : 2 * x₀ ≤ x) (hlogx_ge4 : 4 ≤ Real.log x)
    (hh0 : 0 < h) (hh_le : h ≤ x / 2)
    (hpsi1 : ∀ y : ℝ, x₀ ≤ y → |chebyshevPsi1 y - y ^ 2 / 2| ≤
      C * y ^ 2 * Real.exp (-c * (Real.log y) ^ ((1 : ℝ) / 10))) :
    Psi1ShiftBounds C c x h := by
  have hx0 : 0 < x := by linarith
  have hlogx0 : 0 < Real.log x := by linarith
  set u : ℝ := (Real.log x) ^ ((1 : ℝ) / 10)
  have hu0 : 0 < u := Real.rpow_pos_of_pos hlogx0 _
  refine ⟨hpsi1 x (by linarith), ?_, ?_⟩
  · -- Upper shift `x + h`: use `(x + h) ^ 2 ≤ 4 * x ^ 2` and monotonicity of `log`.
    have hlog_ge := Real.rpow_le_rpow (le_of_lt hlogx0)
      (Real.log_le_log hx0 (by linarith : x ≤ x + h)) (by norm_num : (0 : ℝ) ≤ 1 / 10)
    have h1 := le_trans (hpsi1 (x + h) (by linarith))
      (mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith : (x + h) ^ 2 ≤ 4 * x ^ 2)
        (le_of_lt hC0))
        (Real.exp_le_exp.mpr (show -c * Real.log (x + h) ^ (1 / 10 : ℝ) ≤ -c * u by nlinarith))
        (le_of_lt (Real.exp_pos _)) (by positivity))
    linarith
  · -- Lower shift `x - h`: bound `log (x - h) ≥ (3 / 4) * log x` using `x - h ≥ x / 2`.
    have hlog2 : Real.log 2 ≤ 1 :=
      Real.log_exp 1 ▸ Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hlog_mh : (3 / 4 : ℝ) * Real.log x ≤ Real.log (x - h) := by
      have h1 := Real.log_le_log (half_pos hx0) (by linarith : x / 2 ≤ x - h)
      rw [Real.log_div (ne_of_gt hx0) (by norm_num)] at h1
      linarith
    have hu_mh : (3 / 4 : ℝ) * u ≤ (Real.log (x - h)) ^ ((1 : ℝ) / 10) := by
      have h34 := Real.rpow_le_rpow_of_exponent_ge (x := (3 / 4 : ℝ))
        (by norm_num) (by norm_num) (by norm_num : (1 : ℝ) / 10 ≤ 1)
      rw [Real.rpow_one] at h34
      refine le_trans (mul_le_mul_of_nonneg_right h34 (le_of_lt hu0)) ?_
      rw [← Real.mul_rpow (by norm_num) (le_of_lt hlogx0)]
      exact Real.rpow_le_rpow (by positivity) hlog_mh (by norm_num)
    exact le_trans (hpsi1 (x - h) (by linarith))
      (mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith : (x - h) ^ 2 ≤ x ^ 2) (le_of_lt hC0))
        (Real.exp_le_exp.mpr (by nlinarith)) (le_of_lt (Real.exp_pos _)) (by positivity))

private lemma abs_chebyshevPsi_sub_le_of_psi1_shifts {x h C δ : ℝ} (hx0 : 0 < x)
    (hh0 : 0 < h) (hh_le : h ≤ x / 2) (hC0 : 0 < C) (hδ0 : 0 < δ) (hh_eq : h = δ * x)
    (hEx : |chebyshevPsi1 x - x ^ 2 / 2| ≤ C * x ^ 2 * δ ^ 2)
    (hEx_plus : |chebyshevPsi1 (x + h) - (x + h) ^ 2 / 2| ≤ 4 * C * x ^ 2 * δ ^ 2)
    (hEx_minus : |chebyshevPsi1 (x - h) - (x - h) ^ 2 / 2| ≤ C * x ^ 2 * δ ^ 2) :
    |Chebyshev.psi x - x| ≤ (1 / 2 + 5 * C) * x * δ := by
  have htarget : h * ((1 / 2 + 5 * C) * x * δ) = h ^ 2 / 2 + 5 * C * x ^ 2 * δ ^ 2 := by
    rw [hh_eq]
    ring
  have hlo := (psi1_sub_bounds (by linarith : 0 ≤ x - h) (by linarith : x - h ≤ x)).right
  rw [sub_sub_cancel] at hlo
  have hhi := (psi1_sub_bounds (le_of_lt hx0) (by linarith : x ≤ x + h)).left
  rw [add_sub_cancel_left] at hhi
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hmul : h * (x - Chebyshev.psi x) ≤ h * ((1 / 2 + 5 * C) * x * δ) := by
      have h1 : (chebyshevPsi1 x - chebyshevPsi1 (x - h)) - (h * x - h ^ 2 / 2) =
          (chebyshevPsi1 x - x ^ 2 / 2) - (chebyshevPsi1 (x - h) - (x - h) ^ 2 / 2) := by ring
      linarith [neg_le_abs (chebyshevPsi1 x - x ^ 2 / 2),
        le_abs_self (chebyshevPsi1 (x - h) - (x - h) ^ 2 / 2),
        show (0 : ℝ) ≤ 3 * C * x ^ 2 * δ ^ 2 by positivity]
    linarith [le_of_mul_le_mul_left hmul hh0]
  · have hmul : h * (Chebyshev.psi x - x) ≤ h * ((1 / 2 + 5 * C) * x * δ) := by
      have h2 : (chebyshevPsi1 (x + h) - chebyshevPsi1 x) - (h * x + h ^ 2 / 2) =
          (chebyshevPsi1 (x + h) - (x + h) ^ 2 / 2) - (chebyshevPsi1 x - x ^ 2 / 2) := by ring
      linarith [le_abs_self (chebyshevPsi1 (x + h) - (x + h) ^ 2 / 2),
        neg_le_abs (chebyshevPsi1 x - x ^ 2 / 2)]
    exact le_of_mul_le_mul_left hmul hh0

end Unsmoothing

/-! ### Quantitative Prime Number Theorem Error Bounds -/

section QuantitativePNT

/-- Step toward the classical de la Vallée Poussin Prime Number Theorem for `Chebyshev.psi`
(proving the weaker stretched-exponential error `exp(-c * (log x) ^ (1 / 10))`, not the classical
`exp(-c * √(log x))` bound; #13863): there exist `C, c > 0` and `x₀ ≥ 2` such that for all
`x ≥ x₀`, `|Chebyshev.psi x - x| ≤ C * x * exp(-c * (log x) ^ (1 / 10))`. -/
public theorem exists_chebyshevPsi_exp_log_tenth_bound :
    ∃ C c x₀ : ℝ, 0 < C ∧ 0 < c ∧ 2 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        |Chebyshev.psi x - x| ≤
          C * x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10)) := by
  obtain ⟨C, c, x₀, hC0, hc0, hx₀2, hpsi1⟩ := exists_chebyshevPsi1_exp_log_tenth_bound
  set α : ℝ := c / 4 with hα_def
  have hα0 : 0 < α := by positivity
  set x₁ : ℝ := max (max (2 * x₀) (Real.exp 4)) (Real.exp ((4 / c) ^ 10))
  refine ⟨1 / 2 + 5 * C, α, x₁, by positivity, hα0,
    le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _)), fun x hx => ?_⟩
  -- 1. Extract lower bounds on `x` and `u = (log x) ^ (1 / 10)` from `x ≥ x₁`.
  have hx_2x0 : 2 * x₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx_exp4 : Real.exp 4 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx_expα : Real.exp ((4 / c) ^ 10) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hlogx_ge4 : 4 ≤ Real.log x :=
    Real.log_exp 4 ▸ Real.log_le_log (Real.exp_pos 4) hx_exp4
  have hlogx_geα : (4 / c) ^ 10 ≤ Real.log x :=
    Real.log_exp ((4 / c) ^ 10) ▸ Real.log_le_log (Real.exp_pos _) hx_expα
  set u : ℝ := (Real.log x) ^ ((1 : ℝ) / 10)
  have hu0 : 0 < u := Real.rpow_pos_of_pos (by linarith) _
  have hu_ge : 4 / c ≤ u := by
    have h1 := Real.rpow_le_rpow (by positivity) hlogx_geα (by norm_num : (0 : ℝ) ≤ 1 / 10)
    have hexp : ((10 : ℕ) : ℝ) * (1 / 10 : ℝ) = 1 := by norm_num
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 4 / c),
      hexp, Real.rpow_one] at h1
  -- 2. Choose step size `h = δ * x` with `δ = exp(-α * u) ≤ 1 / 2` and unsmooth `ψ₁`.
  set δ : ℝ := Real.exp (-α * u)
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ_half : δ ≤ 1 / 2 := by
    have hαu : 1 ≤ α * u := by
      have hprod : α * (4 / c) = 1 := by
        dsimp only [α]
        field_simp [ne_of_gt hc0]
      nlinarith
    have h1 : δ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg] at h1
    exact le_trans h1 (le_trans (inv_anti₀ (by norm_num : (0 : ℝ) < 2)
      (by linarith [Real.add_one_le_exp (1 : ℝ)])) (by norm_num))
  set h : ℝ := δ * x
  have hh0 : 0 < h := mul_pos hδ0 hx0
  have hh_le : h ≤ x / 2 := by nlinarith
  have hSh := chebyshevPsi1_shift_bounds hC0 hc0 hx₀2 hx_2x0 hlogx_ge4 hh0 hh_le hpsi1
  have hexp_sq : ∀ {b : ℝ}, 2 * α ≤ b → Real.exp (-b * u) ≤ δ ^ 2 := fun {b} hb => by
    dsimp only [δ]
    rw [sq, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hδc := hexp_sq (by linarith [hα_def] : 2 * α ≤ c)
  have hδ34 := hexp_sq (by linarith [hα_def] : 2 * α ≤ 3 * c / 4)
  exact abs_chebyshevPsi_sub_le_of_psi1_shifts hx0 hh0 hh_le hC0 hδ0 rfl
    (le_trans hSh.at_x (mul_le_mul_of_nonneg_left hδc (by positivity)))
    (le_trans hSh.at_add (mul_le_mul_of_nonneg_left hδc (by positivity)))
    (le_trans hSh.at_sub (mul_le_mul_of_nonneg_left hδ34 (by positivity)))

/-- Step toward the classical de la Vallée Poussin Prime Number Theorem for `Chebyshev.theta`
(proving the weaker stretched-exponential error `exp(-c * (log x) ^ (1 / 10))`, not the classical
`exp(-c * √(log x))` bound; #13863): there exist `C, c > 0` and `x₀ ≥ 2` such that for all
`x ≥ x₀`, `|Chebyshev.theta x - x| ≤ C * x * exp(-c * (log x) ^ (1 / 10))`. -/
public theorem exists_chebyshevTheta_exp_log_tenth_bound :
    ∃ C c x₀ : ℝ, 0 < C ∧ 0 < c ∧ 2 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        |Chebyshev.theta x - x| ≤
          C * x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10)) := by
  obtain ⟨C, c, x₀, hC0, hc0, hx₀2, hpsi⟩ := exists_chebyshevPsi_exp_log_tenth_bound
  set c' : ℝ := min c (1 / 4)
  have hc'0 : 0 < c' := lt_min hc0 (by norm_num)
  refine ⟨C + 8, c', max x₀ (Real.exp 1), by positivity, hc'0,
    le_trans hx₀2 (le_max_left _ _), fun x hx => ?_⟩
  have hx_x0 : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx_e : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx_e
  have hlog1 : 1 ≤ Real.log x := Real.log_exp 1 ▸ Real.log_le_log (Real.exp_pos 1) hx_e
  set u : ℝ := (Real.log x) ^ ((1 : ℝ) / 10)
  have hu1 : 1 ≤ u := Real.one_le_rpow hlog1 (by norm_num)
  have hu_le_log : u ≤ Real.log x := by
    have hu10 : u ^ 10 = Real.log x := by
      dsimp only [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    rw [← hu10]
    simpa only [pow_one] using pow_le_pow_right₀ hu1 (by norm_num : 1 ≤ 10)
  -- 1. Absorb `ψ x - θ x ≤ 2 * √x * log x` into the stretched-exponential error term.
  have hdiff : |Chebyshev.theta x - Chebyshev.psi x| ≤ 8 * x * Real.exp (-c' * u) := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))]
    have hsqrt : Real.sqrt x = x * Real.exp (-(1 / 4 : ℝ) * Real.log x) *
        Real.exp (-(1 / 4 : ℝ) * Real.log x) := by
      have hhalf : -(1 / 4 : ℝ) * Real.log x + -(1 / 4) * Real.log x =
          -(1 / 2) * Real.log x := by ring
      calc Real.sqrt x
          = x ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow x
        _ = x ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := by norm_num
        _ = x ^ (1 : ℝ) * x ^ (-(1 / 2 : ℝ)) := Real.rpow_add hx0 _ _
        _ = x * Real.exp (-(1 / 2 : ℝ) * Real.log x) := by
            rw [Real.rpow_one, Real.rpow_def_of_pos hx0]
            ring_nf
        _ = x * Real.exp (-(1 / 4 : ℝ) * Real.log x) *
              Real.exp (-(1 / 4 : ℝ) * Real.log x) := by
            rw [mul_assoc, ← Real.exp_add, hhalf]
    have hp := poly_mul_exp_neg_le (k := 1) (a := 1 / 4) (by norm_num)
      (by linarith : 0 ≤ Real.log x)
    have hratio : ((1 : ℕ) : ℝ) / (1 / 4 : ℝ) = 4 := by norm_num
    rw [pow_one, pow_one, hratio] at hp
    have he2 : Real.exp (-(1 / 4 : ℝ) * Real.log x) ≤ Real.exp (-c' * u) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right c (1 / 4 : ℝ)])
    calc Chebyshev.psi x - Chebyshev.theta x
        ≤ 2 * Real.sqrt x * Real.log x :=
          Chebyshev.psi_sub_theta_le (le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hx_e)
      _ = 2 * x * ((Real.log x * Real.exp (-(1 / 4 : ℝ) * Real.log x)) *
            Real.exp (-(1 / 4 : ℝ) * Real.log x)) := by
          rw [hsqrt]
          ring
      _ ≤ 2 * x * (4 * Real.exp (-c' * u)) := mul_le_mul_of_nonneg_left
            (mul_le_mul hp he2 (le_of_lt (Real.exp_pos _)) (by norm_num)) (by positivity)
      _ = 8 * x * Real.exp (-c' * u) := by ring
  -- 2. Combine with `|ψ x - x|` via the triangle inequality.
  have hpsi_bd : |Chebyshev.psi x - x| ≤ C * x * Real.exp (-c' * u) :=
    le_trans (hpsi x hx_x0) (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [min_le_left c (1 / 4 : ℝ)])) (by positivity))
  have htri := abs_add_le (Chebyshev.theta x - Chebyshev.psi x) (Chebyshev.psi x - x)
  rw [sub_add_sub_cancel] at htri
  linarith

private lemma exp_neg_rpow_tenth_le_div_log_pow {c x : ℝ} (hc : 0 < c) (hx : 2 ≤ x) (k : ℕ) :
    Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10)) ≤
      (max 1 ((((10 * k : ℕ) : ℝ) / c) ^ (10 * k))) / (Real.log x) ^ k := by
  have hlog0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hp := poly_mul_exp_neg_le (k := 10 * k) hc
    (Real.rpow_nonneg (le_of_lt hlog0) ((1 : ℝ) / 10))
  have hexp : ((1 : ℝ) / 10) * ((10 * k : ℕ) : ℝ) = (k : ℝ) := by
    push_cast
    ring
  rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hlog0), hexp, Real.rpow_natCast] at hp
  rw [le_div_iff₀' (pow_pos hlog0 k)]
  exact le_trans hp (le_max_right _ _)

private lemma exists_sub_le_div_log_pow_of_exp_log_tenth {f : ℝ → ℝ}
    (hf : ∃ C c x₀ : ℝ, 0 < C ∧ 0 < c ∧ 2 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        |f x - x| ≤ C * x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10))) (k : ℕ) :
    ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → |f x - x| ≤ C * x / (Real.log x) ^ k := by
  obtain ⟨C, c, x₀, hC0, hc0, hx₀2, hbd⟩ := hf
  set M : ℝ := max 1 ((((10 * k : ℕ) : ℝ) / c) ^ (10 * k))
  refine ⟨C * M, x₀, mul_pos hC0 (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), hx₀2,
    fun x hx => ?_⟩
  calc |f x - x|
      ≤ C * x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10)) := hbd x hx
    _ ≤ C * x * (M / (Real.log x) ^ k) :=
        mul_le_mul_of_nonneg_left (exp_neg_rpow_tenth_le_div_log_pow hc0 (by linarith) k)
          (mul_nonneg (le_of_lt hC0) (by linarith))
    _ = C * M * x / (Real.log x) ^ k := by ring

/-- **Quantitative PNT for `Chebyshev.psi` with Arbitrary Inverse-Power-of-Log Error**:
for every `k : ℕ`, there exist `C > 0` and `x₀ ≥ 2` such that for all `x ≥ x₀`,
`|Chebyshev.psi x - x| ≤ C * x / (Real.log x) ^ k`. -/
public theorem exists_chebyshevPsi_sub_le_div_log_pow (k : ℕ) :
    ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → |Chebyshev.psi x - x| ≤ C * x / (Real.log x) ^ k :=
  exists_sub_le_div_log_pow_of_exp_log_tenth exists_chebyshevPsi_exp_log_tenth_bound k

/-- **Quantitative PNT for `Chebyshev.theta` with Arbitrary Inverse-Power-of-Log Error**:
for every `k : ℕ`, there exist `C > 0` and `x₀ ≥ 2` such that for all `x ≥ x₀`,
`|Chebyshev.theta x - x| ≤ C * x / (Real.log x) ^ k`. -/
public theorem exists_chebyshevTheta_sub_le_div_log_pow (k : ℕ) :
    ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → |Chebyshev.theta x - x| ≤ C * x / (Real.log x) ^ k :=
  exists_sub_le_div_log_pow_of_exp_log_tenth exists_chebyshevTheta_exp_log_tenth_bound k

end QuantitativePNT

end Cslib.NumberTheory.DeLaValleePoussinPNT
