/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogDivLogLog
import CslibFrontier.Foundations.NumberTheory.DeLaValleePoussinPNT.EulerMaclaurin
import CslibFrontier.Foundations.NumberTheory.DeLaValleePoussinPNT.ZeroFreeRegion
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.MellinInversion

/-!
# Smoothed Perron Formula and Contour Shift for `ψ₁(x)`

This module defines the integrated (smoothed) Chebyshev function
`chebyshevPsi1 x = ∑_{1 ≤ n ≤ ⌊x⌋₊} (x - n) Λ(n)`, establishes its exact vertical-line
Perron/Mellin representation, and shifts the contour into the power-log zero-free region from
`CslibFrontier/Foundations/NumberTheory/DeLaValleePoussinPNT/ZeroFreeRegion.lean` to obtain a
stretched-exponential error term `O(x ^ 2 * exp(-c * (log x) ^ (1 / 10)))` (an intermediate step
toward the classical `O(x ^ 2 * exp(-c * √(log x)))` de la Vallée Poussin bound; #13863).

## Main definitions

* `Cslib.NumberTheory.DeLaValleePoussinPNT.chebyshevPsi1`: the integrated Chebyshev function
  `ψ₁(x) = ∑_{1 ≤ n ≤ ⌊x⌋₊} (x - n) Λ(n)`.

## Main results

* `Cslib.NumberTheory.DeLaValleePoussinPNT.chebyshevPsi1_sub_eq_vertical_integral`: exact
  Perron/Mellin representation of `chebyshevPsi1 x - (x - 1) ^ 2 / 2` as a vertical integral on
  `Re(s) = c > 1`.
* `Cslib.NumberTheory.DeLaValleePoussinPNT.poly_mul_exp_neg_le`: elementary decay bound
  `u ^ k * exp(-a * u) ≤ (k / a) ^ k` for `k : ℕ`, `a > 0`, `u ≥ 0`.
* `Cslib.NumberTheory.DeLaValleePoussinPNT.exists_chebyshevPsi1_exp_log_tenth_bound`: contour-shift
  estimate `|chebyshevPsi1 x - x ^ 2 / 2| ≤ C * x ^ 2 * exp(-c * (log x) ^ (1 / 10))`.

## Implementation notes

We obtain the smoothed Perron formula directly from Mathlib's `mellinInv_mellin_eq` applied to the
compactly supported kernels `max (1 - u) 0` and `max (1 - u) 0 ^ 2 / (2 * u)`, swapping the
von Mangoldt series with the vertical integral via `integral_tsum_of_summable_integral_norm`.
Expressing the subtracted pole via `LFunctionTrivChar₁ 1` yields an integrand holomorphic on the
rectangle `[σ, c] × [-T, T]`, allowing a direct application of Cauchy's theorem
(`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`) with `T = exp((log x) ^ (1 / 10))`,
`c = 1 + 1 / log x`, and `σ = 1 - η / (log T) ^ 9`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Cslib.NumberTheory.DeLaValleePoussinPNT

open scoped BigOperators ArithmeticFunction
open Complex MeasureTheory Filter Topology Set Finset
open DirichletCharacter (LFunctionTrivChar₁)

/-! ### Smoothed Chebyshev Function `ψ₁` -/

/-- The integrated (smoothed) Chebyshev function `ψ₁(x) = ∑_{1 ≤ n ≤ ⌊x⌋₊} (x - n) Λ(n)`. -/
@[expose] public noncomputable def chebyshevPsi1 (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (x - (n : ℝ)) * ArithmeticFunction.vonMangoldt n

/-! ### Exact Smoothed Perron/Mellin Representation for `ψ₁(x)` -/

section PerronFormula

private noncomputable def perronKernel1 (u : ℝ) : ℂ := ((max (1 - u) 0 : ℝ) : ℂ)

private noncomputable def perronKernel2 (u : ℝ) : ℂ := ((max (1 - u) 0 ^ 2 / (2 * u) : ℝ) : ℂ)

private noncomputable def perronIntegrand (x : ℝ) (s : ℂ) : ℂ :=
  (-deriv (LFunctionTrivChar₁ 1) s / LFunctionTrivChar₁ 1 s) *
    ((x : ℂ) ^ (s + 1) / (s * (s + 1)))

private lemma add_mul_I_re (a b : ℝ) : ((a : ℂ) + (b : ℂ) * I).re = a := by
  simp

private lemma add_mul_I_im (a b : ℝ) : ((a : ℂ) + (b : ℂ) * I).im = b := by
  simp

private lemma norm_s_mul_s_add_one_ge {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) :
    (1 / 2 : ℝ) * (1 + s.im ^ 2) ≤ ‖s * (s + 1)‖ := by
  rw [norm_mul]
  have h1 : (1 / 4 : ℝ) + s.im ^ 2 ≤ ‖s‖ ^ 2 :=
    (Complex.sq_norm s).symm ▸ (Complex.normSq_apply s).symm ▸ by nlinarith
  have h2 : (9 / 4 : ℝ) + s.im ^ 2 ≤ ‖s + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re,
      Complex.add_im, Complex.one_im, add_zero]
    nlinarith
  have hsq : ((1 / 2 : ℝ) * (1 + s.im ^ 2)) ^ 2 ≤ (‖s‖ * ‖s + 1‖) ^ 2 :=
    (mul_pow ‖s‖ ‖s + 1‖ 2).symm ▸ by nlinarith
  nlinarith [mul_nonneg (norm_nonneg s) (norm_nonneg (s + 1)), sq_nonneg s.im]

private lemma inv_norm_s_mul_s_add_one_le {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) :
    1 / ‖s * (s + 1)‖ ≤ 2 * (1 + s.im ^ 2)⁻¹ := by
  calc 1 / ‖s * (s + 1)‖
      ≤ 1 / ((1 / 2 : ℝ) * (1 + s.im ^ 2)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (norm_s_mul_s_add_one_ge hs)
    _ = 2 * (1 + s.im ^ 2)⁻¹ := by field_simp [show (1 : ℝ) + s.im ^ 2 ≠ 0 by positivity]

private lemma ofReal_div_cpow_neg_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℂ) :
    (((a / b : ℝ) : ℂ) ^ (-s)) * (b : ℂ) = (b : ℂ) ^ (s + 1) / (a : ℂ) ^ s := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha)
  have hb0 : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hb)
  have hab0 : ((a / b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (div_pos ha hb))
  rw [Complex.cpow_def_of_ne_zero hab0, Complex.cpow_def_of_ne_zero hb0,
    Complex.cpow_def_of_ne_zero ha0]
  conv_lhs =>
    rhs
    rw [← Complex.exp_log hb0]
  rw [← Complex.exp_add, ← Complex.exp_sub]
  congr 1
  rw [← Complex.ofReal_log (le_of_lt (div_pos ha hb)), Real.log_div (ne_of_gt ha) (ne_of_gt hb),
    Complex.ofReal_sub, Complex.ofReal_log (le_of_lt ha), Complex.ofReal_log (le_of_lt hb)]
  ring

private lemma integral_Ioc_zero_one_cpow {r : ℂ} (hr : -1 < r.re) :
    ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ r = 1 / (r + 1) := by
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_cpow (Or.inl hr)]
  have hr1 : r + 1 ≠ 0 := fun h => by
    have hre := congrArg Complex.re h
    rw [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  rw [Complex.ofReal_one, Complex.ofReal_zero, Complex.one_cpow, Complex.zero_cpow hr1, sub_zero]

private lemma integrableOn_Ioc_zero_one_cpow {r : ℂ} (hr : -1 < r.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ r) (Ioc 0 1) volume :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_cpow' hr)

private lemma continuous_add_mul_I (c : ℝ) :
    Continuous fun t : ℝ => (c : ℂ) + (t : ℂ) * I :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

private lemma sub_one_le_norm_add_mul_I_sub_one {c : ℝ} (hc : 1 < c) (t : ℝ) :
    c - 1 ≤ ‖(c : ℂ) + (t : ℂ) * I - 1‖ := by
  have h := Complex.abs_re_le_norm ((c : ℂ) + (t : ℂ) * I - 1)
  rwa [Complex.sub_re, add_mul_I_re, Complex.one_re, abs_of_pos (sub_pos.mpr hc)] at h

private lemma cpow_sub_one_mul {z s : ℂ} (hz : z ≠ 0) : z ^ (s - 1) * z = z ^ s := by
  conv_lhs =>
    rhs
    rw [← Complex.cpow_one z]
  rw [← Complex.cpow_add _ _ hz, sub_add_cancel]

private lemma mellin_eq_setIntegral_Ioc_of_eqOn_Ioi_zero {f g : ℝ → ℂ} {s : ℂ}
    (hzero : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • f t) (fun _ => 0) (Ioi 1))
    (hIoc : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • f t) g (Ioc 0 1))
    (hg : IntegrableOn g (Ioc 0 1) volume) :
    MellinConvergent f s ∧ mellin f s = ∫ t in Ioc 0 1, g t := by
  have hIoc_int := hg.congr_fun hIoc.symm measurableSet_Ioc
  have hIoi1_int : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • f t) (Ioi 1) volume :=
    integrableOn_zero.congr_fun hzero.symm measurableSet_Ioi
  refine ⟨?_, ?_⟩
  · unfold MellinConvergent
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hIoc_int.union hIoi1_int
  · unfold mellin
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
      MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hIoc_int
        hIoi1_int,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hzero,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hIoc,
      MeasureTheory.integral_zero, add_zero]

private lemma mellin_perronKernel1 {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent perronKernel1 s ∧ mellin perronKernel1 s = 1 / (s * (s + 1)) := by
  have hzero : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • perronKernel1 t) (fun _ => 0) (Ioi 1) :=
    fun t ht => by
      simp only [perronKernel1, max_eq_right (show 1 - t ≤ 0 by linarith [Set.mem_Ioi.mp ht]),
        Complex.ofReal_zero, smul_zero]
  have hIoc : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • perronKernel1 t)
      (fun t : ℝ => (t : ℂ) ^ (s - 1) - (t : ℂ) ^ s) (Ioc 0 1) := fun t ht => by
    simp only [perronKernel1, smul_eq_mul, max_eq_left (show 0 ≤ 1 - t by linarith [ht.right]),
      Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination -cpow_sub_one_mul (s := s) (Complex.ofReal_ne_zero.mpr (ne_of_gt ht.left))
  have hs1_re : -1 < (s - 1).re := by linarith [Complex.sub_re s 1, Complex.one_re]
  have hi1 := integrableOn_Ioc_zero_one_cpow hs1_re
  have hi2 := integrableOn_Ioc_zero_one_cpow (r := s) (by linarith)
  obtain ⟨hconv, hval⟩ := mellin_eq_setIntegral_Ioc_of_eqOn_Ioi_zero hzero hIoc (hi1.sub hi2)
  refine ⟨hconv, ?_⟩
  rw [hval, MeasureTheory.integral_sub hi1 hi2, integral_Ioc_zero_one_cpow hs1_re,
    integral_Ioc_zero_one_cpow (by linarith), sub_add_cancel]
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  have hs1 : s + 1 ≠ 0 :=
    Complex.ne_zero_of_re_pos (by linarith [Complex.add_re s 1, Complex.one_re])
  field_simp [hs0, hs1]
  ring

private lemma mellin_perronKernel2 {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent perronKernel2 s ∧ mellin perronKernel2 s = 1 / ((s - 1) * s * (s + 1)) := by
  have hzero : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • perronKernel2 t) (fun _ => 0) (Ioi 1) :=
    fun t ht => by
      simp only [perronKernel2, max_eq_right (show 1 - t ≤ 0 by linarith [Set.mem_Ioi.mp ht]),
        zero_pow (by norm_num : 2 ≠ 0), zero_div, Complex.ofReal_zero, smul_zero]
  have hIoc : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • perronKernel2 t)
      (fun t : ℝ => (1 / 2 : ℂ) * ((t : ℂ) ^ (s - 2) - 2 * (t : ℂ) ^ (s - 1) + (t : ℂ) ^ s))
      (Ioc 0 1) := fun t ht => by
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht.left)
    simp only [perronKernel2, smul_eq_mul, max_eq_left (show 0 ≤ 1 - t by linarith [ht.right]),
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hmul2 : (t : ℂ) ^ (s - 1) / (t : ℂ) = (t : ℂ) ^ (s - 2) := by
      rw [div_eq_mul_inv, ← Complex.cpow_neg_one (t : ℂ), ← Complex.cpow_add _ _ htc]
      congr 1
      ring
    rw [← cpow_sub_one_mul (s := s) htc, ← hmul2]
    field_simp [htc]
    ring
  have hs2_re : -1 < (s - 2).re := by linarith [Complex.sub_re s 2, Complex.re_ofNat 2]
  have hs1_re : -1 < (s - 1).re := by linarith [Complex.sub_re s 1, Complex.one_re]
  have hi0 := integrableOn_Ioc_zero_one_cpow hs2_re
  have hi1 := integrableOn_Ioc_zero_one_cpow hs1_re
  have hi2 := integrableOn_Ioc_zero_one_cpow (r := s) (by linarith)
  have hi01 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 2) - 2 * (t : ℂ) ^ (s - 1))
      (Ioc 0 1) volume := hi0.sub (hi1.const_mul 2)
  obtain ⟨hconv, hval⟩ := mellin_eq_setIntegral_Ioc_of_eqOn_Ioi_zero hzero hIoc
    ((hi01.add hi2).const_mul (1 / 2 : ℂ))
  refine ⟨hconv, ?_⟩
  have hs2_add : s - 2 + 1 = s - 1 := by ring
  rw [hval, MeasureTheory.integral_const_mul, MeasureTheory.integral_add hi01 hi2,
    MeasureTheory.integral_sub hi0 (hi1.const_mul 2), MeasureTheory.integral_const_mul,
    integral_Ioc_zero_one_cpow hs2_re, integral_Ioc_zero_one_cpow hs1_re,
    integral_Ioc_zero_one_cpow (by linarith), hs2_add, sub_add_cancel]
  have hs_sub1 : s - 1 ≠ 0 :=
    Complex.ne_zero_of_re_pos (by linarith [Complex.sub_re s 1, Complex.one_re])
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
  have hs1 : s + 1 ≠ 0 :=
    Complex.ne_zero_of_re_pos (by linarith [Complex.add_re s 1, Complex.one_re])
  field_simp [hs_sub1, hs0, hs1]
  ring

private lemma mul_eq_vertical_integral_of_mellinInv {f : ℝ → ℂ} {x y c : ℝ} (hy : 0 < y)
    (hconv : MellinConvergent f (c : ℂ)) (hvint : Complex.VerticalIntegrable (mellin f) c volume)
    (hcont : ContinuousAt f y) :
    (x : ℂ) * f y = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, (x : ℂ) * ((y : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) *
        mellin f ((c : ℂ) + (t : ℂ) * I)) := by
  have hinv := mellinInv_mellin_eq c f hy hconv hvint hcont
  rw [← hinv]
  unfold mellinInv
  rw [Complex.real_smul, ← mul_assoc, mul_comm (x : ℂ) _, mul_assoc,
    ← MeasureTheory.integral_const_mul (x : ℂ)]
  refine congrArg _ (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
  simp only [smul_eq_mul]

variable {x c : ℝ}

private lemma perronKernel1_eq_vertical_integral (hx : 1 ≤ x) (hc : 1 < c) {n : ℕ}
    (hn : 1 ≤ n) :
    (x : ℂ) * perronKernel1 ((n : ℝ) / x) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
          ((n : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) *
            (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hvint : Complex.VerticalIntegrable (mellin perronKernel1) c volume := by
    unfold Complex.VerticalIntegrable
    have hfun : (fun t : ℝ => mellin perronKernel1 ((c : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ => 1 / (((c : ℂ) + (t : ℂ) * I) * (((c : ℂ) + (t : ℂ) * I) + 1)) :=
      funext fun t => (mellin_perronKernel1 (by linarith [add_mul_I_re c t])).right
    rw [hfun]
    refine (integrable_inv_one_add_sq.const_mul 2).mono'
      (continuous_const.div ((continuous_add_mul_I c).mul
        ((continuous_add_mul_I c).add continuous_const)) fun t => norm_ne_zero_iff.mp
        (ne_of_gt (lt_of_lt_of_le (by positivity)
          (norm_s_mul_s_add_one_ge (by linarith [add_mul_I_re c t]))))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => by
        rw [norm_div, norm_one]
        simpa only [add_mul_I_im] using inv_norm_s_mul_s_add_one_le (s := (c : ℂ) + (t : ℂ) * I)
          (by linarith [add_mul_I_re c t]))
  rw [mul_eq_vertical_integral_of_mellinInv (div_pos hn0 hx0)
    (mellin_perronKernel1 (by linarith [Complex.ofReal_re c])).left hvint
    (Complex.continuous_ofReal.comp
      ((continuous_const.sub continuous_id).max continuous_const)).continuousAt]
  refine congrArg _ (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
  have hpow := ofReal_div_cpow_neg_mul hn0 hx0 ((c : ℂ) + (t : ℂ) * I)
  simp only [Complex.ofReal_natCast] at hpow
  dsimp only
  rw [(mellin_perronKernel1 (by linarith [add_mul_I_re c t])).right, ← mul_assoc,
    mul_comm (x : ℂ), hpow, div_mul_div_comm, mul_one]

private lemma sq_sub_one_div_two_eq_vertical_integral (hx : 1 ≤ x) (hc : 1 < c) :
    (((x - 1) ^ 2 / 2 : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, (1 / (((c : ℂ) + (t : ℂ) * I) - 1)) *
          ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
            (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hvint : Complex.VerticalIntegrable (mellin perronKernel2) c volume := by
    unfold Complex.VerticalIntegrable
    have hfun : (fun t : ℝ => mellin perronKernel2 ((c : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ => 1 / ((((c : ℂ) + (t : ℂ) * I) - 1) * ((c : ℂ) + (t : ℂ) * I) *
          (((c : ℂ) + (t : ℂ) * I) + 1)) :=
      funext fun t => (mellin_perronKernel2 ((add_mul_I_re c t).symm ▸ hc)).right
    rw [hfun]
    refine (integrable_inv_one_add_sq.const_mul (2 / (c - 1))).mono' ?_
      (Filter.Eventually.of_forall fun t => ?_)
    · refine (continuous_const.div ((((continuous_add_mul_I c).sub continuous_const).mul
        (continuous_add_mul_I c)).mul ((continuous_add_mul_I c).add continuous_const))
        fun t => ?_).aestronglyMeasurable
      have hne1 : (c : ℂ) + (t : ℂ) * I - 1 ≠ 0 := Complex.ne_zero_of_re_pos
        (by linarith [Complex.sub_re ((c : ℂ) + (t : ℂ) * I) 1, add_mul_I_re c t, Complex.one_re])
      rw [mul_assoc]
      exact mul_ne_zero hne1 (norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (by positivity)
        (norm_s_mul_s_add_one_ge (by linarith [add_mul_I_re c t])))))
    · rw [norm_div, norm_one, mul_assoc, norm_mul]
      have h1 : c - 1 ≤ ‖(c : ℂ) + (t : ℂ) * I - 1‖ :=
        sub_one_le_norm_add_mul_I_sub_one hc t
      have h2 := norm_s_mul_s_add_one_ge (s := (c : ℂ) + (t : ℂ) * I)
        (by linarith [add_mul_I_re c t])
      rw [add_mul_I_im] at h2
      calc 1 / (‖(c : ℂ) + (t : ℂ) * I - 1‖ * ‖((c : ℂ) + (t : ℂ) * I) *
              ((c : ℂ) + (t : ℂ) * I + 1)‖)
          ≤ 1 / ((c - 1) * ((1 / 2 : ℝ) * (1 + t ^ 2))) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity)
              (mul_le_mul h1 h2 (by positivity) (norm_nonneg _))
        _ = 2 / (c - 1) * (1 + t ^ 2)⁻¹ := by
            field_simp [ne_of_gt (sub_pos.mpr hc), show (1 : ℝ) + t ^ 2 ≠ 0 by positivity]
  have hcont : ContinuousAt perronKernel2 (1 / x) :=
    Complex.continuous_ofReal.continuousAt.comp
      ((((continuous_const.sub continuous_id).max continuous_const).pow 2).continuousAt.div
        (continuous_const.mul continuous_id).continuousAt
        (ne_of_gt (mul_pos two_pos (div_pos zero_lt_one hx0))))
  have hlhs : (x : ℂ) * perronKernel2 (1 / x) = (((x - 1) ^ 2 / 2 : ℝ) : ℂ) := by
    unfold perronKernel2
    have hnn : 0 ≤ 1 - 1 / x := by linarith [div_le_one_of_le₀ hx (le_of_lt hx0)]
    rw [max_eq_left hnn, ← Complex.ofReal_mul]
    congr 1
    field_simp [ne_of_gt hx0]
  rw [← hlhs, mul_eq_vertical_integral_of_mellinInv (div_pos zero_lt_one hx0)
    (mellin_perronKernel2 ((Complex.ofReal_re c).symm ▸ hc)).left hvint hcont]
  refine congrArg _ (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
  have hpow := ofReal_div_cpow_neg_mul zero_lt_one hx0 ((c : ℂ) + (t : ℂ) * I)
  rw [Complex.ofReal_one, Complex.one_cpow, div_one] at hpow
  dsimp only
  rw [(mellin_perronKernel2 ((add_mul_I_re c t).symm ▸ hc)).right, ← mul_assoc,
    mul_comm (x : ℂ), hpow, mul_assoc, div_mul_div_comm, one_mul, mul_one_div]

private lemma norm_perronKernel_vertical_le (hx0 : 0 < x) (hc : (1 / 2 : ℝ) ≤ c) (t : ℝ) :
    ‖(x : ℂ) ^ (((c : ℂ) + (t : ℂ) * I) + 1) /
        (((c : ℂ) + (t : ℂ) * I) * (((c : ℂ) + (t : ℂ) * I) + 1))‖ ≤
      2 * x ^ (c + 1) * (1 + t ^ 2)⁻¹ := by
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.add_re, add_mul_I_re,
    Complex.one_re, div_eq_mul_one_div]
  have hinv := inv_norm_s_mul_s_add_one_le (s := (c : ℂ) + (t : ℂ) * I)
    ((add_mul_I_re c t).symm ▸ hc)
  rw [add_mul_I_im] at hinv
  simpa only [mul_left_comm, mul_assoc] using
    mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg (le_of_lt hx0) (c + 1))

private lemma continuous_perronKernel_vertical (hx0 : 0 < x) (hc : (1 / 2 : ℝ) ≤ c) :
    Continuous fun t : ℝ => (x : ℂ) ^ (((c : ℂ) + (t : ℂ) * I) + 1) /
      (((c : ℂ) + (t : ℂ) * I) * (((c : ℂ) + (t : ℂ) * I) + 1)) := by
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx0)
  have hlin := continuous_add_mul_I c
  have hnum : Continuous fun t : ℝ => (x : ℂ) ^ (((c : ℂ) + (t : ℂ) * I) + 1) :=
    (Complex.continuous_exp.comp (continuous_const.mul (hlin.add continuous_const))).congr
      fun t => (Complex.cpow_def_of_ne_zero hxc _).symm
  exact hnum.div (hlin.mul (hlin.add continuous_const)) fun t => norm_ne_zero_iff.mp (ne_of_gt
    (lt_of_lt_of_le (by positivity)
      (norm_s_mul_s_add_one_ge ((add_mul_I_re c t).symm ▸ hc))))

private lemma continuous_neg_logDeriv_zetaOne_vertical (hc : 1 ≤ c) :
    Continuous fun t : ℝ =>
      -deriv (LFunctionTrivChar₁ 1) ((c : ℂ) + (t : ℂ) * I) /
        LFunctionTrivChar₁ 1 ((c : ℂ) + (t : ℂ) * I) :=
  (DirichletCharacter.continuousOn_neg_logDeriv_LFunctionTrivChar₁ 1).comp_continuous
    (continuous_add_mul_I c) fun t => Or.inr (by
      simpa only [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
        using riemannZeta_ne_zero_of_one_le_re ((add_mul_I_re c t).symm ▸ hc))

private lemma norm_vonMangoldt_term_vertical_eq (c : ℝ) (n : ℕ) (t : ℝ) :
    ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((c : ℂ) + (t : ℂ) * I) n‖ =
      ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (c : ℂ) n‖ := by
  by_cases hn : n = 0
  · simp only [hn, LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      add_mul_I_re, Complex.ofReal_re]

private lemma integrable_vonMangoldt_term_mul_perronKernel (hx0 : 0 < x) (hc : 1 < c) (n : ℕ) :
    Integrable (fun t : ℝ => LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
      ((c : ℂ) + (t : ℂ) * I) n * ((x : ℂ) ^ (((c : ℂ) + (t : ℂ) * I) + 1) /
        (((c : ℂ) + (t : ℂ) * I) * (((c : ℂ) + (t : ℂ) * I) + 1)))) volume := by
  let s : ℝ → ℂ := fun t => (c : ℂ) + (t : ℂ) * I
  let K : ℝ → ℂ := fun t => (x : ℂ) ^ (s t + 1) / (s t * (s t + 1))
  let Λc : ℕ → ℂ := fun k => (ArithmeticFunction.vonMangoldt k : ℂ)
  refine ((integrable_inv_one_add_sq.const_mul (2 * x ^ (c + 1))).const_mul
    ‖LSeries.term Λc (c : ℂ) n‖).mono' ?_ (Filter.Eventually.of_forall fun t => by
      rw [norm_mul, norm_vonMangoldt_term_vertical_eq]
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left (norm_perronKernel_vertical_le hx0 (by linarith) t)
          (norm_nonneg _))
  by_cases hn : n = 0
  · have h0 : (fun t : ℝ => LSeries.term Λc (s t) n * K t) = fun _ => 0 :=
      funext fun _ => by simp only [hn, LSeries.term_zero, zero_mul]
    rw [h0]
    exact aestronglyMeasurable_const
  · have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hpow : Continuous fun t : ℝ => (n : ℂ) ^ s t :=
      (Complex.continuous_exp.comp (continuous_const.mul (continuous_add_mul_I c))).congr
        fun t => (Complex.cpow_def_of_ne_zero hnc _).symm
    have heq : (fun t : ℝ => LSeries.term Λc (s t) n * K t) =
        fun t => (Λc n / (n : ℂ) ^ s t) * K t :=
      funext fun t => by rw [LSeries.term_of_ne_zero hn]
    rw [heq]
    exact ((continuous_const.div hpow fun t => by
      rw [Complex.cpow_def_of_ne_zero hnc]
      exact Complex.exp_ne_zero _).mul
      (continuous_perronKernel_vertical hx0 (by linarith))).aestronglyMeasurable

private lemma chebyshevPsi1_eq_vertical_integral (hx : 1 ≤ x) (hc : 1 < c) :
    (chebyshevPsi1 x : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, (-deriv riemannZeta ((c : ℂ) + (t : ℂ) * I) /
          riemannZeta ((c : ℂ) + (t : ℂ) * I)) *
        ((x : ℂ) ^ (((c : ℂ) + (t : ℂ) * I) + 1) /
          (((c : ℂ) + (t : ℂ) * I) * (((c : ℂ) + (t : ℂ) * I) + 1))) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  let s : ℝ → ℂ := fun t => (c : ℂ) + (t : ℂ) * I
  let K : ℝ → ℂ := fun t => (x : ℂ) ^ (s t + 1) / (s t * (s t + 1))
  let Λc : ℕ → ℂ := fun k => (ArithmeticFunction.vonMangoldt k : ℂ)
  let F : ℕ → ℝ → ℂ := fun n t => LSeries.term Λc (s t) n * K t
  have hF_int : ∀ n, Integrable (F n) volume :=
    integrable_vonMangoldt_term_mul_perronKernel hx0 hc
  -- 1. Check dominated summability so `∑' n` commutes with `∫ t`.
  have hF_summable : Summable fun n => ∫ t : ℝ, ‖F n t‖ := by
    have hbase := (ArithmeticFunction.LSeriesSummable_vonMangoldt
      ((Complex.ofReal_re c).symm ▸ hc)).norm.mul_right
      (∫ t : ℝ, 2 * x ^ (c + 1) * (1 + t ^ 2)⁻¹)
    refine Summable.of_nonneg_of_le (fun _ => MeasureTheory.integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) hbase
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_mono (hF_int n).norm
      ((integrable_inv_one_add_sq.const_mul (2 * x ^ (c + 1))).const_mul _) fun t => ?_
    dsimp only [F]
    rw [norm_mul, norm_vonMangoldt_term_vertical_eq]
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (norm_perronKernel_vertical_le hx0 (by linarith) t) (norm_nonneg _)
  -- 2. Evaluate each `n`-th term by `perronKernel1_eq_vertical_integral` and sum over `n`.
  have hterm_val : ∀ n, ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F n t =
      Λc n * ((x : ℂ) * perronKernel1 ((n : ℝ) / x)) := fun n => by
    by_cases hn : n = 0
    · simp [hn, F, Λc]
    · rw [perronKernel1_eq_vertical_integral hx hc (Nat.pos_of_ne_zero hn)]
      have hF_eq : F n = fun t => Λc n * ((x : ℂ) ^ (s t + 1) /
          ((n : ℂ) ^ s t * (s t * (s t + 1)))) := funext fun t => by
        dsimp only [F, K]
        rw [LSeries.term_of_ne_zero hn, div_mul_div_comm, mul_div_assoc]
      rw [hF_eq, MeasureTheory.integral_const_mul]
      ring
  have hsum_lhs : ∑' n, ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F n t =
      (chebyshevPsi1 x : ℂ) := by
    have hfun : (fun n => ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F n t) =
        fun n => Λc n * ((x : ℂ) * perronKernel1 ((n : ℝ) / x)) := funext hterm_val
    rw [hfun, tsum_eq_sum (s := Finset.Ioc 0 ⌊x⌋₊)]
    · unfold chebyshevPsi1
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn_le : (n : ℝ) ≤ x :=
        (Nat.le_floor_iff (le_of_lt hx0)).mp (Finset.mem_Ioc.mp hn).right
      have hnn : 0 ≤ 1 - (n : ℝ) / x := by linarith [(div_le_one hx0).mpr hn_le]
      unfold perronKernel1
      rw [max_eq_left hnn, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      field_simp [ne_of_gt hx0]
    · intro n hn
      simp only [Finset.mem_Ioc, not_and_or, not_le] at hn
      rcases hn with hn0 | hngt
      · have hn_eq : n = 0 := by omega
        simp only [hn_eq, Λc, ArithmeticFunction.map_zero, Complex.ofReal_zero, zero_mul]
      · have hxlt : x < (n : ℝ) := (Nat.floor_lt (le_of_lt hx0)).mp hngt
        have hnp : 1 - (n : ℝ) / x ≤ 0 := by linarith [(one_lt_div hx0).mpr hxlt]
        simp only [perronKernel1, max_eq_right hnp, Complex.ofReal_zero, mul_zero]
  -- 3. Swap `∑'` and `∫` and identify `∑' n, Λ(n) / n ^ s = -ζ'(s) / ζ(s)`.
  rw [← hsum_lhs, tsum_mul_left,
    MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_summable]
  refine congrArg _ (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
  dsimp only [F]
  rw [tsum_mul_right]
  exact congrArg (· * K t)
    (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
      ((add_mul_I_re c t).symm ▸ hc))

private lemma chebyshevPsi1_sub_eq_vertical_integral_zetaOne (hx : 1 ≤ x) (hc : 1 < c) :
    ((chebyshevPsi1 x - (x - 1) ^ 2 / 2 : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, perronIntegrand x ((c : ℂ) + (t : ℂ) * I) := by
  let s : ℝ → ℂ := fun t => (c : ℂ) + (t : ℂ) * I
  have hs_ne1 : ∀ t, s t ≠ 1 := fun t =>
    ne_of_apply_ne Complex.re (by linarith [add_mul_I_re c t, Complex.one_re])
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  let K : ℝ → ℂ := fun t => (x : ℂ) ^ (s t + 1) / (s t * (s t + 1))
  have hinv_cont : Continuous fun t => (1 : ℂ) / (s t - 1) :=
    continuous_const.div ((continuous_add_mul_I c).sub continuous_const) fun t =>
      sub_ne_zero.mpr (hs_ne1 t)
  -- 1. Check integrability of the `-ζ'/ζ * K` vertical integrand.
  have hint_main : Integrable (fun t =>
      (-deriv riemannZeta (s t) / riemannZeta (s t)) * K t) volume := by
    let Λc : ℕ → ℂ := fun k => (ArithmeticFunction.vonMangoldt k : ℂ)
    let M : ℝ := ∑' n, ‖LSeries.term Λc (c : ℂ) n‖
    refine (integrable_inv_one_add_sq.const_mul (M * (2 * x ^ (c + 1)))).mono' ?_
      (Filter.Eventually.of_forall fun t => ?_)
    · have hEq : (fun t => (-deriv riemannZeta (s t) / riemannZeta (s t)) * K t) =
          fun t => (-deriv (LFunctionTrivChar₁ 1) (s t) / LFunctionTrivChar₁ 1 (s t) +
            1 / (s t - 1)) * K t :=
        funext fun t => by
          have h := neg_logDeriv_LFunctionTrivChar₁_eq (hs_ne1 t)
            (riemannZeta_ne_zero_of_one_le_re (by linarith [add_mul_I_re c t]))
          exact congrArg (· * K t) (by linear_combination -h)
      rw [hEq]
      exact (((continuous_neg_logDeriv_zetaOne_vertical (le_of_lt hc)).add hinv_cont).mul
        (continuous_perronKernel_vertical hx0 (by linarith))).aestronglyMeasurable
    · rw [norm_mul, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
        ((add_mul_I_re c t).symm ▸ hc)]
      have hL_le : ‖LSeries Λc (s t)‖ ≤ M :=
        le_trans (norm_tsum_le_tsum_norm (ArithmeticFunction.LSeriesSummable_vonMangoldt
          ((add_mul_I_re c t).symm ▸ hc)).norm)
          (le_of_eq (tsum_congr fun n => norm_vonMangoldt_term_vertical_eq c n t))
      simpa only [mul_assoc] using mul_le_mul hL_le
        (norm_perronKernel_vertical_le hx0 (by linarith) t) (norm_nonneg _)
        (tsum_nonneg fun _ => norm_nonneg _)
  -- 2. Check integrability of the subtracted pole term `(1 / (s - 1)) * K` and combine.
  have hint_pole : Integrable (fun t => (1 / (s t - 1)) * K t) volume := by
    refine (integrable_inv_one_add_sq.const_mul ((1 / (c - 1)) * (2 * x ^ (c + 1)))).mono'
      (hinv_cont.mul (continuous_perronKernel_vertical hx0 (by linarith))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul, norm_div, norm_one]
    have h1 : c - 1 ≤ ‖s t - 1‖ := sub_one_le_norm_add_mul_I_sub_one hc t
    simpa only [mul_assoc] using mul_le_mul (div_le_div_of_nonneg_left zero_le_one
      (sub_pos.mpr hc) h1) (norm_perronKernel_vertical_le hx0 (by linarith) t) (norm_nonneg _)
      (by positivity)
  rw [Complex.ofReal_sub, chebyshevPsi1_eq_vertical_integral hx hc,
    sq_sub_one_div_two_eq_vertical_integral hx hc, ← mul_sub,
    ← MeasureTheory.integral_sub hint_main hint_pole]
  refine congrArg _ (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
  dsimp only [perronIntegrand, K]
  rw [neg_logDeriv_LFunctionTrivChar₁_eq (hs_ne1 t)
    (riemannZeta_ne_zero_of_one_le_re (by linarith [add_mul_I_re c t]))]
  ring

/-- **Exact Smoothed Perron/Mellin Representation for `ψ₁(x)`**: for all `x ≥ 1` and `c > 1`,
`chebyshevPsi1 x - (x - 1) ^ 2 / 2` equals the vertical line integral of
`(-ζ'/ζ(s) - 1/(s - 1)) * x^(s + 1) / (s * (s + 1))` on `Re(s) = c`. -/
public theorem chebyshevPsi1_sub_eq_vertical_integral (hx : 1 ≤ x) (hc : 1 < c) :
    ((chebyshevPsi1 x - (x - 1) ^ 2 / 2 : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, (-deriv riemannZeta ((c : ℂ) + (t : ℂ) * I) /
            riemannZeta ((c : ℂ) + (t : ℂ) * I) - 1 / (((c : ℂ) + (t : ℂ) * I) - 1)) *
          ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
            (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))) := by
  rw [chebyshevPsi1_sub_eq_vertical_integral_zetaOne hx hc]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have hsne : (c : ℂ) + (t : ℂ) * I ≠ 1 :=
    ne_of_apply_ne Complex.re (by linarith [add_mul_I_re c t, Complex.one_re])
  dsimp only [perronIntegrand]
  rw [neg_logDeriv_LFunctionTrivChar₁_eq hsne
    (riemannZeta_ne_zero_of_one_le_re (by linarith [add_mul_I_re c t]))]

end PerronFormula

/-! ### Rectangle Contour Shift for `ψ₁(x)` -/

section ContourShift

/-- Elementary polynomial-versus-exponential bound: for `k : ℕ`, `a > 0`, and `u ≥ 0`,
`u ^ k * exp(-a * u) ≤ (k / a) ^ k`. -/
public theorem poly_mul_exp_neg_le {k : ℕ} {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    u ^ k * Real.exp (-a * u) ≤ ((k : ℝ) / a) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, one_mul, pow_zero]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set y : ℝ := a * u / (k : ℝ)
  have hy0 : 0 ≤ y := div_nonneg (mul_nonneg (le_of_lt ha) hu) (le_of_lt hk0)
  have hy_exp : y ≤ Real.exp y := le_trans (by linarith) (Real.add_one_le_exp y)
  have hpow : y ^ k ≤ Real.exp (a * u) := by
    calc y ^ k
        ≤ (Real.exp y) ^ k := pow_le_pow_left₀ hy0 hy_exp k
      _ = Real.exp ((k : ℝ) * y) := (Real.exp_natCast_mul k y).symm
      _ = Real.exp (a * u) := by
          congr 1
          dsimp only [y]
          field_simp [ne_of_gt hk0]
  have hu_eq : u ^ k = ((k : ℝ) / a) ^ k * y ^ k := by
    rw [← mul_pow]
    congr 1
    dsimp only [y]
    field_simp [ne_of_gt ha, ne_of_gt hk0]
  have hcancel : a * u + -a * u = 0 := by ring
  calc u ^ k * Real.exp (-a * u)
      = ((k : ℝ) / a) ^ k * (y ^ k * Real.exp (-a * u)) := by
        rw [hu_eq]
        ring
    _ ≤ ((k : ℝ) / a) ^ k * (Real.exp (a * u) * Real.exp (-a * u)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow (le_of_lt (Real.exp_pos _))) (by positivity)
    _ = ((k : ℝ) / a) ^ k := by
        rw [← Real.exp_add, hcancel, Real.exp_zero, mul_one]

private lemma integral_compl_Ioc_inv_one_add_sq_le {T : ℝ} (hT : 0 < T) :
    ∫ t in (Ioc (-T) T)ᶜ, (1 + t ^ 2)⁻¹ ≤ 2 / T := by
  have hcompl : (Ioc (-T) T)ᶜ = Iic (-T) ∪ Ioi T := by
    ext t
    simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi, not_and_or,
      not_lt, not_le]
  have hdisj : Disjoint (Iic (-T)) (Ioi T) :=
    disjoint_left.mpr fun t h1 h2 => by
      simp only [Set.mem_Iic, Set.mem_Ioi] at h1 h2
      linarith
  have hioi : ∫ t in Ioi T, (1 + t ^ 2)⁻¹ ≤ 1 / T := by
    have hle : ∫ t in Ioi T, (1 + t ^ 2)⁻¹ ≤ ∫ t in Ioi T, t ^ (-2 : ℝ) := by
      refine MeasureTheory.setIntegral_mono_on integrable_inv_one_add_sq.integrableOn
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT) measurableSet_Ioi
        fun t ht => ?_
      have ht0 : 0 < t := lt_trans hT ht
      have hneg2 : (-2 : ℝ) = -((2 : ℕ) : ℝ) := by norm_num
      rw [hneg2, Real.rpow_neg (le_of_lt ht0), Real.rpow_natCast]
      exact inv_anti₀ (pow_pos ht0 2) (by linarith)
    have hexp : (-2 : ℝ) + 1 = -1 := by norm_num
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT, hexp, Real.rpow_neg_one] at hle
    linarith [show -T⁻¹ / -1 = 1 / T by ring]
  have hiic : ∫ t in Iic (-T), (1 + t ^ 2)⁻¹ = ∫ t in Ioi T, (1 + t ^ 2)⁻¹ := by
    rw [MeasureTheory.integral_Iic_eq_integral_Iio]
    have hpre : (fun x : ℝ => -x) ⁻¹' Ioi T = Iio (-T) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
      exact lt_neg
    have hmp := (MeasureTheory.Measure.measurePreserving_neg
      (volume : Measure ℝ)).setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun t : ℝ => (1 + t ^ 2)⁻¹) (Ioi T)
    change ∫ t in (fun x : ℝ => -x) ⁻¹' Ioi T, (1 + (-t) ^ 2)⁻¹ = _ at hmp
    rw [hpre] at hmp
    simpa only [neg_sq] using hmp
  rw [hcompl, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
    integrable_inv_one_add_sq.integrableOn integrable_inv_one_add_sq.integrableOn, hiic]
  linarith [show 1 / T + 1 / T = 2 / T by ring]

private lemma log_max_three_pow_le {y T η : ℝ} (hη0 : 0 < η) (hT : 3 ≤ T) (hy : |y| ≤ T) :
    (Real.log (max 3 |y|)) ^ 9 ≤ (Real.log T) ^ 9 ∧
      η / (Real.log T) ^ 9 ≤ η / (Real.log (max 3 |y|)) ^ 9 := by
  have hlog_pos : 0 < Real.log (max 3 |y|) :=
    lt_trans zero_lt_one (Cslib.ForMathlib.Real.one_lt_log_of_three_le (le_max_left 3 |y|))
  have hpow_le : (Real.log (max 3 |y|)) ^ 9 ≤ (Real.log T) ^ 9 :=
    pow_le_pow_left₀ (le_of_lt hlog_pos)
      (Real.log_le_log (by positivity) (max_le hT hy)) 9
  exact ⟨hpow_le, div_le_div_of_nonneg_left (le_of_lt hη0) (pow_pos hlog_pos 9) hpow_le⟩

private lemma poly_mul_exp_neg_split_le {k : ℕ} {a b η u : ℝ} (ha : 0 < a)
    (hb : η / 2 ≤ b) (hu : 0 ≤ u) :
    u ^ k * Real.exp (-(a + b) * u) ≤ ((k : ℝ) / a) ^ k * Real.exp (-(η / 2) * u) := by
  have hsplit : -(a + b) * u = -a * u + -b * u := by ring
  rw [hsplit, Real.exp_add, ← mul_assoc]
  exact mul_le_mul (poly_mul_exp_neg_le ha hu)
    (Real.exp_le_exp.mpr (by nlinarith)) (le_of_lt (Real.exp_pos _)) (by positivity)

private lemma norm_setIntegral_le_mul_integral_inv_one_add_sq {g : ℝ → ℂ} {s : Set ℝ} {M : ℝ}
    (hs : MeasurableSet s) (hg : IntegrableOn g s volume)
    (hdom : ∀ t ∈ s, ‖g t‖ ≤ M * (1 + t ^ 2)⁻¹) :
    ‖∫ t in s, g t‖ ≤ M * ∫ t in s, (1 + t ^ 2)⁻¹ := by
  rw [← MeasureTheory.integral_const_mul]
  exact le_trans (MeasureTheory.norm_integral_le_integral_norm _)
    (MeasureTheory.setIntegral_mono_on hg.norm
      (integrable_inv_one_add_sq.const_mul M).integrableOn hs hdom)

private lemma norm_perronIntegrand_le {x w : ℝ} (hx0 : 0 < x) (hw : (1 / 2 : ℝ) ≤ w) (t : ℝ) :
    ‖perronIntegrand x ((w : ℂ) + (t : ℂ) * I)‖ ≤
      ‖-deriv (LFunctionTrivChar₁ 1) ((w : ℂ) + (t : ℂ) * I) /
          LFunctionTrivChar₁ 1 ((w : ℂ) + (t : ℂ) * I)‖ *
        (2 * x ^ (w + 1) * (1 + t ^ 2)⁻¹) := by
  unfold perronIntegrand
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_perronKernel_vertical_le hx0 hw t) (norm_nonneg _)

section WithStripBound

variable {η C : ℝ} (hB : ZetaOneLogDerivBound η C)
include hB

private lemma norm_perronIntegrand_vertical_le_dom {x c : ℝ} (hx0 : 0 < x)
    (hc1 : 1 < c) (hc2 : c ≤ 2) (t : ℝ) :
    ‖perronIntegrand x ((c : ℂ) + (t : ℂ) * I)‖ ≤
      ((2 / (c - 1) + C) * (2 * x ^ (c + 1))) * (1 + t ^ 2)⁻¹ := by
  have hz_le := hB.norm_le_right ((c : ℂ) + (t : ℂ) * I)
    ((add_mul_I_re c t).symm ▸ hc1) ((add_mul_I_re c t).symm ▸ hc2)
  rw [add_mul_I_re] at hz_le
  calc ‖perronIntegrand x ((c : ℂ) + (t : ℂ) * I)‖
      ≤ (2 / (c - 1) + C) * (2 * x ^ (c + 1) * (1 + t ^ 2)⁻¹) :=
        le_trans (norm_perronIntegrand_le hx0 (by linarith) t)
          (mul_le_mul_of_nonneg_right hz_le (by positivity))
    _ = ((2 / (c - 1) + C) * (2 * x ^ (c + 1))) * (1 + t ^ 2)⁻¹ := by ring

private lemma integrable_perronIntegrand_vertical {x c : ℝ} (hx0 : 0 < x)
    (hc1 : 1 < c) (hc2 : c ≤ 2) :
    Integrable (fun t : ℝ => perronIntegrand x ((c : ℂ) + (t : ℂ) * I)) volume :=
  (integrable_inv_one_add_sq.const_mul _).mono'
    ((continuous_neg_logDeriv_zetaOne_vertical (le_of_lt hc1)).mul
      (continuous_perronKernel_vertical hx0 (by linarith))).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_perronIntegrand_vertical_le_dom hB hx0 hc1 hc2))

private lemma differentiableOn_perronIntegrand {x σ c T : ℝ} (hx : 0 < x)
    (hT : 3 ≤ T) (hσ : σ = 1 - η / (Real.log T) ^ 9) (hσc : σ ≤ c) (hc : c ≤ 2) :
    DifferentiableOn ℂ (perronIntegrand x) (Set.uIcc σ c ×ℂ Set.uIcc (-T) T) := by
  have hη0 := hB.eta_pos
  have hη_half := hB.eta_le_half
  have hlogT_pow : 1 ≤ (Real.log T) ^ 9 :=
    one_le_pow₀ (le_of_lt (Cslib.ForMathlib.Real.one_lt_log_of_three_le hT))
  have hσ_ge_half : (1 / 2 : ℝ) ≤ σ :=
    hσ.symm ▸ by linarith [div_le_self (le_of_lt hη0) hlogT_pow]
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  intro s hs
  have h1 := hs.left
  rw [Set.uIcc_of_le hσc] at h1
  have h2 := hs.right
  rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at h2
  have hdiv_le := (log_max_three_pow_le hη0 hT (abs_le.mpr h2)).right
  have hzs : LFunctionTrivChar₁ 1 s ≠ 0 :=
    hB.ne_zero s (by linarith [h1.left]) (by linarith [h1.right])
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos (by linarith [h1.left])
  have hs1 : s + 1 ≠ 0 :=
    Complex.ne_zero_of_re_pos (by linarith [Complex.add_re s 1, Complex.one_re, h1.left])
  have hd_pow : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ (z + 1)) s := by
    have hfun : (fun z : ℂ => (x : ℂ) ^ (z + 1)) =
        fun z : ℂ => Complex.exp (Complex.log (x : ℂ) * (z + 1)) :=
      funext fun z => Complex.cpow_def_of_ne_zero hxc (z + 1)
    rw [hfun]
    exact Complex.differentiableAt_exp.comp s
      ((differentiableAt_const _).mul (differentiableAt_id.add (differentiableAt_const _)))
  exact ((((DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).deriv.differentiableAt.neg.div
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).differentiableAt hzs).mul
    (hd_pow.div (differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const _)))
      (mul_ne_zero hs0 hs1)))).differentiableWithinAt

private lemma norm_perronIntegrand_tail_le {x c u : ℝ} (hx0 : 0 < x)
    (hu_ge2 : 2 ≤ u) (hu10 : u ^ 10 = Real.log x)
    (hc_eq : c = 1 + 1 / Real.log x) (hx_c1 : x ^ (c + 1) = Real.exp 1 * x ^ 2)
    (hc1 : 1 < c) (hc2 : c ≤ 2) :
    ‖∫ t in (Ioc (-Real.exp u) (Real.exp u))ᶜ, perronIntegrand x ((c : ℂ) + (t : ℂ) * I)‖ ≤
      (4 * Real.exp 1 * (2 + C) * (20 : ℝ) ^ 10) * x ^ 2 * Real.exp (-(η / 2) * u) := by
  have hη_half := hB.eta_le_half
  have hC0 := hB.const_pos
  have hlogx0 : 0 < Real.log x := hu10 ▸ by positivity
  have hcoeff : 2 / (c - 1) + C ≤ (2 + C) * u ^ 10 := by
    have h1 : 2 / (c - 1) = 2 * Real.log x := by
      rw [hc_eq]
      field_simp [ne_of_gt hlogx0]
      ring
    rw [h1, ← hu10]
    nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ u) (n := 10)]
  have h1 := norm_setIntegral_le_mul_integral_inv_one_add_sq
    (s := (Ioc (-Real.exp u) (Real.exp u))ᶜ) measurableSet_Ioc.compl
    (integrable_perronIntegrand_vertical hB hx0 hc1 hc2).integrableOn
    (fun t _ => norm_perronIntegrand_vertical_le_dom hB hx0 hc1 hc2 t)
  have h2 : ∫ t in (Ioc (-Real.exp u) (Real.exp u))ᶜ, (1 + t ^ 2)⁻¹ ≤ 2 * Real.exp (-u) :=
    (Real.exp_neg u ▸ div_eq_mul_inv 2 (Real.exp u) ▸
      integral_compl_Ioc_inv_one_add_sq_le (Real.exp_pos u))
  have hu10_exp : u ^ 10 * Real.exp (-u) ≤ (20 : ℝ) ^ 10 * Real.exp (-(η / 2) * u) := by
    have hsplit := poly_mul_exp_neg_split_le (k := 10) (a := 1 / 2) (b := 1 / 2) (η := η) (u := u)
      (by norm_num) (by linarith) (by linarith)
    have harg : -(1 / 2 + 1 / 2 : ℝ) * u = -u := by ring
    have hratio : ((10 : ℕ) : ℝ) / (1 / 2 : ℝ) = 20 := by norm_num
    rwa [harg, hratio] at hsplit
  calc ‖∫ t in (Ioc (-Real.exp u) (Real.exp u))ᶜ, perronIntegrand x ((c : ℂ) + (t : ℂ) * I)‖
      ≤ ((2 + C) * u ^ 10 * (2 * (Real.exp 1 * x ^ 2))) * (2 * Real.exp (-u)) := by
        refine le_trans h1 (mul_le_mul ?_ h2
          (MeasureTheory.integral_nonneg fun _ => by positivity) (by positivity))
        rw [hx_c1]
        exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = 4 * Real.exp 1 * (2 + C) * x ^ 2 * (u ^ 10 * Real.exp (-u)) := by ring
    _ ≤ 4 * Real.exp 1 * (2 + C) * x ^ 2 * ((20 : ℝ) ^ 10 * Real.exp (-(η / 2) * u)) :=
        mul_le_mul_of_nonneg_left hu10_exp (by positivity)
    _ = (4 * Real.exp 1 * (2 + C) * (20 : ℝ) ^ 10) * x ^ 2 * Real.exp (-(η / 2) * u) := by ring

private lemma norm_perronIntegrand_horiz_le {x σ c u sgn : ℝ} (hx1 : 1 ≤ x)
    (hu_ge2 : 2 ≤ u) (hσ_half : (1 / 2 : ℝ) ≤ σ) (hσ_eq : σ = 1 - η / u ^ 9)
    (hσc : σ < c) (hc2 : c ≤ 2) (hx_c1 : x ^ (c + 1) = Real.exp 1 * x ^ 2)
    (hsgn : |sgn| = Real.exp u) :
    ‖∫ w in σ..c, perronIntegrand x ((w : ℂ) + (sgn : ℂ) * I)‖ ≤
      (4 * Real.exp 1 * C * (9 : ℝ) ^ 9) * x ^ 2 * Real.exp (-(η / 2) * u) := by
  have hη_half := hB.eta_le_half
  have hC0 := hB.const_pos
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hT_ge3 : 3 ≤ Real.exp u :=
    le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_le_exp.mpr hu_ge2)
  have hbound : ∀ w ∈ Set.uIoc σ c, ‖perronIntegrand x ((w : ℂ) + (sgn : ℂ) * I)‖ ≤
      2 * Real.exp 1 * C * x ^ 2 * (u ^ 9 * Real.exp (-2 * u)) := fun w hw => by
    rw [Set.uIoc_of_le (le_of_lt hσc)] at hw
    have hmax : max (3 : ℝ) |((w : ℂ) + (sgn : ℂ) * I).im| = Real.exp u := by
      rw [add_mul_I_im, hsgn]
      exact max_eq_right hT_ge3
    have hz := hB.norm_le_region ((w : ℂ) + (sgn : ℂ) * I)
      (by
        rw [add_mul_I_re, hmax, Real.log_exp]
        rw [hσ_eq] at hw
        exact le_of_lt hw.left)
      (by
        rw [add_mul_I_re]
        linarith [hw.right])
    rw [hmax, Real.log_exp] at hz
    have hxw : x ^ (w + 1) ≤ Real.exp 1 * x ^ 2 :=
      hx_c1 ▸ Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hw.right])
    have hinv_t : (1 + sgn ^ 2)⁻¹ ≤ Real.exp (-2 * u) := by
      have hsq : sgn ^ 2 = Real.exp (2 * u) := by
        rw [← sq_abs, hsgn, ← Real.exp_natCast_mul, Nat.cast_ofNat]
      have hneg : (-2 : ℝ) * u = -(2 * u) := by ring
      rw [hsq, hneg, Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) (by linarith)
    calc ‖perronIntegrand x ((w : ℂ) + (sgn : ℂ) * I)‖
        ≤ (C * u ^ 9) * (2 * x ^ (w + 1) * (1 + sgn ^ 2)⁻¹) :=
          le_trans (norm_perronIntegrand_le hx0 (by linarith [hw.left]) sgn)
            (mul_le_mul_of_nonneg_right hz (by positivity))
      _ ≤ (C * u ^ 9) * (2 * (Real.exp 1 * x ^ 2) * Real.exp (-2 * u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hxw (by norm_num))
            hinv_t (by positivity) (by positivity)) (by positivity)
      _ = 2 * Real.exp 1 * C * x ^ 2 * (u ^ 9 * Real.exp (-2 * u)) := by ring
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hlen : |c - σ| ≤ 2 := (abs_of_pos (sub_pos.mpr hσc)).symm ▸ by linarith
  have hu9_exp : u ^ 9 * Real.exp (-2 * u) ≤ (9 : ℝ) ^ 9 * Real.exp (-(η / 2) * u) := by
    have hsplit := poly_mul_exp_neg_split_le (k := 9) (a := 1) (b := 1) (η := η) (u := u)
      zero_lt_one (by linarith) (by linarith)
    have harg : -(1 + 1 : ℝ) * u = -2 * u := by ring
    have hratio : ((9 : ℕ) : ℝ) / 1 = 9 := by norm_num
    rwa [harg, hratio] at hsplit
  calc ‖∫ w in σ..c, perronIntegrand x ((w : ℂ) + (sgn : ℂ) * I)‖
      ≤ 2 * Real.exp 1 * C * x ^ 2 * (u ^ 9 * Real.exp (-2 * u)) * 2 :=
        le_trans hint_le (mul_le_mul_of_nonneg_left hlen (by positivity))
    _ = 4 * Real.exp 1 * C * x ^ 2 * (u ^ 9 * Real.exp (-2 * u)) := by ring
    _ ≤ 4 * Real.exp 1 * C * x ^ 2 * ((9 : ℝ) ^ 9 * Real.exp (-(η / 2) * u)) :=
        mul_le_mul_of_nonneg_left hu9_exp (by positivity)
    _ = (4 * Real.exp 1 * C * (9 : ℝ) ^ 9) * x ^ 2 * Real.exp (-(η / 2) * u) := by ring

private lemma norm_perronIntegrand_left_le {x σ c u : ℝ} (hx0 : 0 < x)
    (hu_ge2 : 2 ≤ u) (hσ_half : (1 / 2 : ℝ) ≤ σ) (hσ_eq : σ = 1 - η / u ^ 9)
    (hσc : σ < c) (hc2 : c ≤ 2) (hx_s1 : x ^ (σ + 1) = x ^ 2 * Real.exp (-η * u))
    (hdiff : DifferentiableOn ℂ (perronIntegrand x)
      (Set.uIcc σ c ×ℂ Set.uIcc (-Real.exp u) (Real.exp u))) :
    ‖∫ t in (-Real.exp u)..(Real.exp u), perronIntegrand x ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      (2 * Real.pi * C * (18 / η) ^ 9) * x ^ 2 * Real.exp (-(η / 2) * u) := by
  have hη0 := hB.eta_pos
  have hC0 := hB.const_pos
  set T : ℝ := Real.exp u
  have hT_ge3 : 3 ≤ T :=
    le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_le_exp.mpr hu_ge2)
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  have hcont_l : ContinuousOn (fun t : ℝ => perronIntegrand x ((σ : ℂ) + (t : ℂ) * I))
      (Icc (-T) T) :=
    hdiff.continuousOn.comp (continuous_add_mul_I σ).continuousOn fun t ht =>
      ⟨by
          simp only [Set.mem_preimage, Set.uIcc_of_le (le_of_lt hσc), add_mul_I_re, Set.mem_Icc]
          exact ⟨le_refl σ, le_of_lt hσc⟩,
       by
          simp only [Set.mem_preimage, Set.uIcc_of_le (by linarith : -T ≤ T), add_mul_I_im]
          exact ht⟩
  have hdom_l : ∀ t ∈ Ioc (-T) T, ‖perronIntegrand x ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      (2 * C * u ^ 9 * (x ^ 2 * Real.exp (-η * u))) * (1 + t ^ 2)⁻¹ := fun t ht => by
    obtain ⟨hpow_le, hdiv_le⟩ := log_max_three_pow_le hη0 hT_ge3
      (abs_le.mpr ⟨le_of_lt ht.left, ht.right⟩)
    have hlogT : Real.log T = u := Real.log_exp u
    rw [hlogT] at hpow_le hdiv_le
    have hz' : ‖-deriv (LFunctionTrivChar₁ 1) ((σ : ℂ) + (t : ℂ) * I) /
        LFunctionTrivChar₁ 1 ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * u ^ 9 := by
      refine le_trans (hB.norm_le_region ((σ : ℂ) + (t : ℂ) * I) ?_
        (by linarith [add_mul_I_re σ t]))
        (by
          rw [add_mul_I_im]
          exact mul_le_mul_of_nonneg_left hpow_le (le_of_lt hC0))
      rw [add_mul_I_re, add_mul_I_im, hσ_eq]
      linarith
    calc ‖perronIntegrand x ((σ : ℂ) + (t : ℂ) * I)‖
        ≤ (C * u ^ 9) * (2 * x ^ (σ + 1) * (1 + t ^ 2)⁻¹) :=
          le_trans (norm_perronIntegrand_le hx0 hσ_half t)
            (mul_le_mul_of_nonneg_right hz' (by positivity))
      _ = (2 * C * u ^ 9 * (x ^ 2 * Real.exp (-η * u))) * (1 + t ^ 2)⁻¹ := by
          rw [hx_s1]
          ring
  have h1 := norm_setIntegral_le_mul_integral_inv_one_add_sq measurableSet_Ioc
    (hcont_l.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) hdom_l
  have hpi : ∫ t in Ioc (-T) T, (1 + t ^ 2)⁻¹ ≤ Real.pi := by
    rw [← integral_univ_inv_one_add_sq]
    exact MeasureTheory.setIntegral_le_integral integrable_inv_one_add_sq
      (Filter.Eventually.of_forall fun _ => by positivity)
  have hu9_exp : u ^ 9 * Real.exp (-η * u) ≤ (18 / η) ^ 9 * Real.exp (-(η / 2) * u) := by
    have hsplit := poly_mul_exp_neg_split_le (k := 9) (a := η / 2) (b := η / 2) (η := η) (u := u)
      (half_pos hη0) le_rfl (by linarith)
    have harg : -(η / 2 + η / 2) * u = -η * u := by ring
    have hratio : ((9 : ℕ) : ℝ) / (η / 2) = 18 / η := by
      push_cast
      field_simp [ne_of_gt hη0]
      ring
    rwa [harg, hratio] at hsplit
  calc ‖∫ t in Ioc (-T) T, perronIntegrand x ((σ : ℂ) + (t : ℂ) * I)‖
      ≤ (2 * C * u ^ 9 * (x ^ 2 * Real.exp (-η * u))) * Real.pi :=
        le_trans h1 (mul_le_mul_of_nonneg_left hpi (by positivity))
    _ = 2 * Real.pi * C * x ^ 2 * (u ^ 9 * Real.exp (-η * u)) := by ring
    _ ≤ 2 * Real.pi * C * x ^ 2 * ((18 / η) ^ 9 * Real.exp (-(η / 2) * u)) :=
        mul_le_mul_of_nonneg_left hu9_exp (by positivity)
    _ = (2 * Real.pi * C * (18 / η) ^ 9) * x ^ 2 * Real.exp (-(η / 2) * u) := by ring

private lemma norm_perronIntegrand_rect_le {x σ c u : ℝ} (hx1 : 1 ≤ x)
    (hu_ge2 : 2 ≤ u) (hσ_half : (1 / 2 : ℝ) ≤ σ) (hσ_eq : σ = 1 - η / u ^ 9)
    (hσc : σ < c) (hc2 : c ≤ 2) (hx_c1 : x ^ (c + 1) = Real.exp 1 * x ^ 2)
    (hx_s1 : x ^ (σ + 1) = x ^ 2 * Real.exp (-η * u)) :
    ‖∫ t in (-Real.exp u)..(Real.exp u), perronIntegrand x ((c : ℂ) + (t : ℂ) * I)‖ ≤
      (2 * Real.pi * C * (18 / η) ^ 9 + 8 * Real.exp 1 * C * (9 : ℝ) ^ 9) *
        x ^ 2 * Real.exp (-(η / 2) * u) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  set T : ℝ := Real.exp u
  have hT_ge3 : 3 ≤ T :=
    le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_le_exp.mpr hu_ge2)
  -- 1. Apply Cauchy's theorem on the rectangle `[σ, c] × [-T, T]`.
  have hdiff := differentiableOn_perronIntegrand hB hx0 hT_ge3
    ((Real.log_exp u).symm ▸ hσ_eq) (le_of_lt hσc) hc2
  let z (w t : ℝ) : ℂ := (w : ℂ) + (t : ℂ) * I
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (perronIntegrand x) (z σ (-T)) (z c T)
    (by simpa only [z, add_mul_I_re, add_mul_I_im] using hdiff)
  simp only [z, add_mul_I_re, add_mul_I_im, smul_eq_mul] at hcauchy
  have hrect_eq : (∫ t in (-T)..T, perronIntegrand x (z c t)) =
      (∫ t in (-T)..T, perronIntegrand x (z σ t)) +
      (-I) * (∫ w in σ..c, perronIntegrand x (z w T)) +
      I * (∫ w in σ..c, perronIntegrand x (z w (-T))) := by
    have hmul := congrArg (fun q : ℂ => (-I) * q) hcauchy
    simp only [mul_zero, mul_sub, mul_add] at hmul
    have hI (q : ℂ) : (-I) * (I * q) = q := by
      rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    rw [hI, hI] at hmul
    linear_combination hmul
  -- 2. Sum the bounds along the left vertical edge and both horizontal edges.
  have hleft := norm_perronIntegrand_left_le hB hx0 hu_ge2 hσ_half hσ_eq hσc hc2 hx_s1 hdiff
  have ht1 := norm_perronIntegrand_horiz_le hB hx1 hu_ge2 hσ_half hσ_eq hσc hc2 hx_c1
    (abs_of_pos (Real.exp_pos u))
  have ht2 := norm_perronIntegrand_horiz_le hB hx1 hu_ge2 hσ_half hσ_eq hσc hc2 hx_c1
    (by rw [abs_neg, abs_of_pos (Real.exp_pos u)])
  rw [hrect_eq]
  refine le_trans (norm_add_le _ _) (le_trans (add_le_add (norm_add_le _ _) le_rfl) ?_)
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul, Complex.norm_I, one_mul]
  linarith

end WithStripBound

private lemma abs_sq_sub_one_div_two_err_le {x u η : ℝ} (hx1 : 1 ≤ x) (hη_half : η ≤ 1 / 2)
    (hu_ge2 : 2 ≤ u) (hu10 : u ^ 10 = Real.log x) :
    |(x - 1) ^ 2 / 2 - x ^ 2 / 2| ≤ x ^ 2 * Real.exp (-(η / 2) * u) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have h1 : |(x - 1) ^ 2 / 2 - x ^ 2 / 2| ≤ x := by
    have hdiff : (x - 1) ^ 2 / 2 - x ^ 2 / 2 = -(x - 1 / 2) := by ring
    rw [hdiff, abs_neg, abs_of_nonneg (by linarith)]
    linarith
  have h2 : x = x ^ 2 * Real.exp (-Real.log x) := by
    rw [Real.exp_neg, Real.exp_log hx0]
    field_simp [ne_of_gt hx0]
  have hu_le : u ≤ u ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
  have hηu : (η / 2) * u ≤ u := by nlinarith only [hη_half, hu_ge2]
  have hexp : -Real.log x ≤ -(η / 2) * u := hu10 ▸ by linarith only [hu_le, hηu]
  exact le_trans (h2 ▸ h1)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (sq_nonneg x))

private lemma contour_rpow_identities {x u η : ℝ} (hx0 : 0 < x) (hu0 : 0 < u)
    (hu10 : u ^ 10 = Real.log x) :
    x ^ (1 + 1 / Real.log x + 1) = Real.exp 1 * x ^ 2 ∧
      x ^ (1 - η / u ^ 9 + 1) = x ^ 2 * Real.exp (-η * u) := by
  have hlogx0 : 0 < Real.log x := hu10 ▸ by positivity
  have hx2 : x ^ (2 : ℝ) = x ^ 2 := by
    have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2, Real.rpow_natCast]
  refine ⟨?_, ?_⟩
  · have hexp : (1 + 1 / Real.log x + 1 : ℝ) = (2 : ℝ) + 1 / Real.log x := by ring
    have hprod : Real.log x * (1 / Real.log x) = 1 := by field_simp [ne_of_gt hlogx0]
    rw [hexp, Real.rpow_add hx0, hx2, Real.rpow_def_of_pos hx0, hprod]
    ring
  · have hexp : (1 - η / u ^ 9 + 1 : ℝ) = (2 : ℝ) + -(η / u ^ 9) := by ring
    have hprod : u ^ 10 * -(η / u ^ 9) = -η * u := by field_simp [ne_of_gt hu0]
    rw [hexp, Real.rpow_add hx0, hx2, Real.rpow_def_of_pos hx0, ← hu10, hprod]

/-- Step toward the classical de la Vallée Poussin bound for `ψ₁(x)` (proving the weaker
stretched-exponential error `exp(-c * (log x) ^ (1 / 10))`, not the classical
`exp(-c * √(log x))` bound; #13863): there exist `C, c > 0` and `x₀ ≥ 2` such that for all
`x ≥ x₀`, `|chebyshevPsi1 x - x ^ 2 / 2| ≤ C * x ^ 2 * exp(-c * (log x) ^ (1 / 10))`. -/
public theorem exists_chebyshevPsi1_exp_log_tenth_bound :
    ∃ C c x₀ : ℝ, 0 < C ∧ 0 < c ∧ 2 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        |chebyshevPsi1 x - x ^ 2 / 2| ≤
          C * x ^ 2 * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10)) := by
  obtain ⟨η, C, hB⟩ := exists_zetaOneLogDerivBound
  have hη0 := hB.eta_pos
  have hη_half := hB.eta_le_half
  have hC0 := hB.const_pos
  set B_tail : ℝ := 4 * Real.exp 1 * (2 + C) * (20 : ℝ) ^ 10
  set B_hor : ℝ := 8 * Real.exp 1 * C * (9 : ℝ) ^ 9
  set B_left : ℝ := 2 * Real.pi * C * (18 / η) ^ 9
  set B : ℝ := (B_tail + B_hor + B_left) / (2 * Real.pi) + 1
  refine ⟨B, η / 2, Real.exp 1024, by positivity, half_pos hη0,
    by linarith [Real.add_one_le_exp (1024 : ℝ)], fun x hx => ?_⟩
  -- 1. Set up the contour parameters `u = (log x) ^ (1 / 10)`, `T = exp u`, `c`, and `σ`.
  have hx1 : 1 ≤ x := by linarith [Real.add_one_le_exp (1024 : ℝ)]
  have hx0 : 0 < x := by linarith
  have hlogx_ge : (1024 : ℝ) ≤ Real.log x :=
    Real.log_exp 1024 ▸ Real.log_le_log (Real.exp_pos 1024) hx
  have hlogx0 : 0 < Real.log x := by linarith
  set u : ℝ := (Real.log x) ^ ((1 : ℝ) / 10)
  have hu10 : u ^ 10 = Real.log x := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hlogx0)]
    norm_num
  have hu_ge2 : (2 : ℝ) ≤ u := by
    by_contra hlt
    push Not at hlt
    have hpow := pow_lt_pow_left₀ hlt (Real.rpow_nonneg (le_of_lt hlogx0) _) (by norm_num : 10 ≠ 0)
    rw [hu10] at hpow
    norm_num at hpow
    linarith
  set T : ℝ := Real.exp u
  set c : ℝ := 1 + 1 / Real.log x
  have hc1 : 1 < c := by linarith [div_pos zero_lt_one hlogx0]
  have hc2 : c ≤ 2 := by
    linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ Real.log x) (le_of_lt hlogx0)]
  set σ : ℝ := 1 - η / u ^ 9
  have hσ_ge_half : (1 / 2 : ℝ) ≤ σ := by
    linarith [div_le_self (le_of_lt hη0) (one_le_pow₀ (by linarith : (1 : ℝ) ≤ u) (n := 9))]
  have hσ_lt_c : σ < c := by linarith [div_pos hη0 (pow_pos (by linarith : 0 < u) 9)]
  obtain ⟨hx_c1, hx_s1⟩ := contour_rpow_identities (η := η) hx0 (by linarith) hu10
  -- 2. Split the vertical Perron integral into `[-T, T]` and its tail, then bound both pieces.
  have hsplit : ∫ t : ℝ, perronIntegrand x ((c : ℂ) + (t : ℂ) * I) =
      (∫ t in (-T)..T, perronIntegrand x ((c : ℂ) + (t : ℂ) * I)) +
        ∫ t in (Ioc (-T) T)ᶜ, perronIntegrand x ((c : ℂ) + (t : ℂ) * I) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.exp_pos u] : -T ≤ T),
      MeasureTheory.integral_add_compl measurableSet_Ioc
        (integrable_perronIntegrand_vertical hB hx0 hc1 hc2)]
  have htail_le := norm_perronIntegrand_tail_le hB hx0 hu_ge2 hu10 rfl hx_c1 hc1 hc2
  have hrect_norm := norm_perronIntegrand_rect_le hB hx1 hu_ge2 hσ_ge_half rfl hσ_lt_c hc2
    hx_c1 hx_s1
  have hpsi1_sub : |chebyshevPsi1 x - (x - 1) ^ 2 / 2| ≤
      ((B_tail + B_hor + B_left) / (2 * Real.pi)) * x ^ 2 * Real.exp (-(η / 2) * u) := by
    have habs_eq : |chebyshevPsi1 x - (x - 1) ^ 2 / 2| =
        ‖((chebyshevPsi1 x - (x - 1) ^ 2 / 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [habs_eq, chebyshevPsi1_sub_eq_vertical_integral_zetaOne hx1 hc1, hsplit, norm_mul,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
    have hsum := le_trans (norm_add_le _ _) (add_le_add hrect_norm htail_le)
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
    linarith [show (1 / (2 * Real.pi)) * ((B_hor + B_left) * x ^ 2 * Real.exp (-(η / 2) * u) +
        B_tail * x ^ 2 * Real.exp (-(η / 2) * u)) =
      ((B_tail + B_hor + B_left) / (2 * Real.pi)) * x ^ 2 * Real.exp (-(η / 2) * u) by ring]
  -- 3. Absorb `(x - 1) ^ 2 / 2 - x ^ 2 / 2` into the stretched-exponential error term.
  have hlin_err := abs_sq_sub_one_div_two_err_le hx1 hη_half hu_ge2 hu10
  have htri := abs_add_le (chebyshevPsi1 x - (x - 1) ^ 2 / 2) ((x - 1) ^ 2 / 2 - x ^ 2 / 2)
  have hcancel : (chebyshevPsi1 x - (x - 1) ^ 2 / 2) + ((x - 1) ^ 2 / 2 - x ^ 2 / 2) =
      chebyshevPsi1 x - x ^ 2 / 2 := by ring
  rw [hcancel] at htri
  dsimp only [B]
  linarith

end ContourShift

end Cslib.NumberTheory.DeLaValleePoussinPNT
