/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogDivLogLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# First-Order Euler–Maclaurin Continuation and Strip Bounds for `ζ(s)` and `ζ'(s)`

This module establishes the first-order Euler–Maclaurin analytic continuation of `riemannZeta` and
`deriv riemannZeta` to the half-plane `{s : ℂ | 0 < s.re}` and derives explicit polynomial-in-`log`
upper bounds in the vertical strip `1 - 1 / (2 * log |t|) ≤ σ ≤ 2`, `|t| ≥ 3`.

## Main results

* `Cslib.NumberTheory.DeLaValleePoussinPNT.riemannZeta_eq_eulerMaclaurin`: exact first-order
  Euler–Maclaurin identity for `riemannZeta s` on `{s | 0 < s.re}` (`s ≠ 1`) with cutoff `N ≥ 1`.
* `Cslib.NumberTheory.DeLaValleePoussinPNT.deriv_riemannZeta_eq_eulerMaclaurin`: exact first-order
  Euler–Maclaurin identity for `deriv riemannZeta s` on `{s | 0 < s.re}` (`s ≠ 1`).
* `Cslib.NumberTheory.DeLaValleePoussinPNT.norm_riemannZeta_le_of_re_ge`: explicit bound
  `‖riemannZeta s‖ ≤ 15 * Real.log |s.im|` for `|s.im| ≥ 3` and
  `1 - 1 / (2 * Real.log |s.im|) ≤ s.re ≤ 2`.
* `Cslib.NumberTheory.DeLaValleePoussinPNT.norm_deriv_riemannZeta_le_of_re_ge`: explicit bound
  `‖deriv riemannZeta s‖ ≤ 68 * (Real.log |s.im|) ^ 2` on the same strip.
* `Cslib.NumberTheory.DeLaValleePoussinPNT.norm_riemannZeta_one_add_le`: real-axis pole bound
  `‖riemannZeta (1 + δ)‖ ≤ 3 / δ` for `0 < δ ≤ 1`.

## Implementation notes

We prove the Euler–Maclaurin identity for `1 < s.re` by summing `eulerMaclaurin_step` from `N` to
`M` and passing to the limit `M → ∞`, then extend to `0 < s.re` via the identity theorem on the
entire normalization `ζ₁(s) = (s - 1) ζ(s)` (`DirichletCharacter.LFunctionTrivChar₁ 1`). The
derivative formula follows by differentiating the tail integral under the integral sign via
`hasDerivAt_integral_of_dominated_loc_of_deriv_le`. Choosing `N = ⌊|s.im|⌋₊` balances the finite
Dirichlet polynomial against the fractional-part tail integral, while `N = 1` yields the real-axis
pole bound `3 / δ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Cslib.NumberTheory.DeLaValleePoussinPNT

open scoped BigOperators
open Complex MeasureTheory Filter Topology Set Finset
open DirichletCharacter (LFunctionTrivChar₁)

/-! ### Entire Normalization `ζ₁(s) = (s - 1) ζ(s)` -/

section ZetaOne

/-- Away from `s = 1`, `LFunctionTrivChar₁ 1 s = (s - 1) * riemannZeta s`. -/
public theorem LFunctionTrivChar₁_apply_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    LFunctionTrivChar₁ 1 s = (s - 1) * riemannZeta s := by
  simp [DirichletCharacter.LFunctionTrivChar₁, DirichletCharacter.LFunctionTrivChar,
    DirichletCharacter.LFunction_modOne_eq, Function.update_of_ne hs]

/-- Logarithmic derivative of `ζ₁(s) = (s - 1) ζ(s)` away from `s = 1` where `ζ(s) ≠ 0`. -/
public theorem neg_logDeriv_LFunctionTrivChar₁_eq {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    -deriv (LFunctionTrivChar₁ 1) s / LFunctionTrivChar₁ 1 s =
      -deriv riemannZeta s / riemannZeta s - 1 / (s - 1) := by
  have hderiv := DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hs
  simp only [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq] at hderiv
  rw [hderiv, LFunctionTrivChar₁_apply_of_ne_one hs]
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  field_simp [hs1, hz]
  ring

end ZetaOne

/-! ### Fractional-Part Tail Integrals -/

section FractionalIntegrals

private lemma aesm_ofReal_cpow {a : ℝ} (ha : 0 < a) (z : ℂ) {S : Set ℝ}
    (hS : MeasurableSet S) (hsub : S ⊆ Ioi a) :
    AEStronglyMeasurable (fun u : ℝ => (u : ℂ) ^ z) (volume.restrict S) := by
  refine ContinuousOn.aestronglyMeasurable ?_ hS
  intro u hu
  exact (Complex.continuousAt_ofReal_cpow_const u z
    (Or.inr (ne_of_gt (lt_trans ha (hsub hu))))).continuousWithinAt

private lemma norm_fract_cpow_le {u : ℝ} (hu : 0 < u) (s : ℂ) :
    ‖((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤ u ^ (-s.re - 1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg u),
    Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.sub_re, Complex.neg_re, Complex.one_re]
  calc Int.fract u * u ^ (-s.re - 1)
      ≤ 1 * u ^ (-s.re - 1) :=
        mul_le_mul_of_nonneg_right (le_of_lt (Int.fract_lt_one u))
          (Real.rpow_nonneg (le_of_lt hu) _)
    _ = u ^ (-s.re - 1) := one_mul _

private lemma norm_fract_log_cpow_le {u : ℝ} (hu : 1 < u) (s : ℂ) :
    ‖((Int.fract u : ℝ) : ℂ) * (Real.log u : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤
      Real.log u * u ^ (-s.re - 1) := by
  have hu0 : 0 < u := lt_trans zero_lt_one hu
  have hlu : 0 ≤ Real.log u := Real.log_nonneg (le_of_lt hu)
  rw [mul_right_comm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlu, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_fract_cpow_le hu0 s) hlu

private lemma log_le_two_div_mul_rpow_half {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ) :
    Real.log u ≤ (2 / δ) * u ^ (δ / 2) := by
  have h1 : (δ / 2) * Real.log u ≤ u ^ (δ / 2) := by
    rw [Real.rpow_def_of_pos hu]
    calc (δ / 2) * Real.log u
        ≤ Real.log u * (δ / 2) + 1 := by linarith
      _ ≤ Real.exp (Real.log u * (δ / 2)) := Real.add_one_le_exp _
  calc Real.log u
      ≤ u ^ (δ / 2) / (δ / 2) := (le_div_iff₀' (half_pos hδ)).mpr h1
    _ = (2 / δ) * u ^ (δ / 2) := by ring

private lemma integrableOn_Ioi_log_mul_rpow {a δ : ℝ} (ha : 1 ≤ a) (hδ : 0 < δ) :
    IntegrableOn (fun u : ℝ => Real.log u * u ^ (-δ - 1)) (Ioi a) volume := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hdom : IntegrableOn (fun u : ℝ => (2 / δ) * u ^ (-(δ / 2) - 1)) (Ioi a) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) ha0).const_mul (2 / δ)
  refine hdom.mono' ?_ ?_
  · exact (Real.continuousOn_log.mono
      (fun u hu => ne_of_gt (lt_trans ha0 hu)) |>.aestronglyMeasurable
      measurableSet_Ioi).mul ((continuousOn_id.rpow_const fun u hu => Or.inl
        (ne_of_gt (lt_trans ha0 hu))).aestronglyMeasurable measurableSet_Ioi)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 < u := lt_of_le_of_lt ha hu
    have hu0 : 0 < u := lt_trans zero_lt_one hu1
    have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg (le_of_lt hu1)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hlog_nn (Real.rpow_nonneg (le_of_lt hu0) _))]
    calc Real.log u * u ^ (-δ - 1)
        ≤ ((2 / δ) * u ^ (δ / 2)) * u ^ (-δ - 1) :=
          mul_le_mul_of_nonneg_right (log_le_two_div_mul_rpow_half hu0 hδ)
            (Real.rpow_nonneg (le_of_lt hu0) _)
      _ = (2 / δ) * (u ^ (δ / 2) * u ^ (-δ - 1)) := by ring
      _ = (2 / δ) * u ^ (-(δ / 2) - 1) := by
          rw [← Real.rpow_add hu0]
          congr 2
          ring

private lemma integral_Ioi_log_mul_rpow {a σ : ℝ} (ha : 1 ≤ a) (hσ : 0 < σ) :
    ∫ u in Ioi a, Real.log u * u ^ (-σ - 1) = (σ * Real.log a + 1) / (σ ^ 2 * a ^ σ) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hσne : σ ≠ 0 := ne_of_gt hσ
  let F : ℝ → ℝ := fun u => -(σ * Real.log u + 1) / σ ^ 2 * u ^ (-σ)
  -- 1. Verify `F` is an antiderivative of `log u * u ^ (-σ - 1)` on `[a, ∞)`.
  have hderiv : ∀ u ∈ Ici a, HasDerivAt F (Real.log u * u ^ (-σ - 1)) u := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le ha0 hu
    have h1 : HasDerivAt (fun x => -(σ * Real.log x + 1) / σ ^ 2)
        (-(σ * u⁻¹) / σ ^ 2) u :=
      (((Real.hasDerivAt_log (ne_of_gt hu0)).const_mul σ).add_const 1).neg.div_const (σ ^ 2)
    have h2 : HasDerivAt (fun x => x ^ (-σ)) ((-σ) * u ^ (-σ - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hu0))
    refine (h1.mul h2).congr_deriv ?_
    have hpow : u⁻¹ * u ^ (-σ) = u ^ (-σ - 1) := by
      rw [← Real.rpow_neg_one u, ← Real.rpow_add hu0]
      congr 1
      ring
    calc -(σ * u⁻¹) / σ ^ 2 * u ^ (-σ) +
          -(σ * Real.log u + 1) / σ ^ 2 * (-σ * u ^ (-σ - 1))
        = -(u⁻¹ * u ^ (-σ)) / σ + (σ * Real.log u + 1) / σ * u ^ (-σ - 1) := by
          field_simp [hσne]
      _ = -(u ^ (-σ - 1)) / σ + (σ * Real.log u + 1) / σ * u ^ (-σ - 1) := by rw [hpow]
      _ = Real.log u * u ^ (-σ - 1) := by
          field_simp [hσne]
          ring
  -- 2. Show `F u → 0` as `u → ∞` and apply the improper FTC.
  have htend : Tendsto F atTop (nhds 0) := by
    have h0 : Tendsto (fun u : ℝ => u ^ (-σ)) atTop (nhds 0) := tendsto_rpow_neg_atTop hσ
    have h1 : Tendsto (fun u : ℝ => Real.log u * u ^ (-σ)) atTop (nhds 0) := by
      refine (isLittleO_log_rpow_atTop hσ).tendsto_div_nhds_zero.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      rw [Real.rpow_neg (le_of_lt hu), div_eq_mul_inv]
    have h2 := (h1.const_mul (-1 / σ)).add (h0.const_mul (-1 / σ ^ 2))
    simp only [mul_zero, add_zero] at h2
    refine h2.congr fun u => ?_
    dsimp only [F]
    field_simp [hσne]
    ring
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_Ioi_log_mul_rpow ha hσ) htend
  rw [hint, zero_sub]
  dsimp only [F]
  rw [Real.rpow_neg (le_of_lt ha0)]
  ring

variable {N : ℕ} {s : ℂ}

private lemma integrableOn_fract_cpow (hN : 1 ≤ N) (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ => ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1))
      (Ioi (N : ℝ)) volume := by
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  refine (integrableOn_Ioi_rpow_of_lt (a := -s.re - 1) (by linarith) hN0).mono' ?_ ?_
  · exact (Complex.continuous_ofReal.measurable.comp measurable_fract).aestronglyMeasurable.mul
      (aesm_ofReal_cpow hN0 (-s - 1) measurableSet_Ioi subset_rfl)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact norm_fract_cpow_le (lt_trans hN0 hu) s

private lemma integrableOn_fract_log_cpow (hN : 1 ≤ N) (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ => ((Int.fract u : ℝ) : ℂ) * (Real.log u : ℂ) * (u : ℂ) ^ (-s - 1))
      (Ioi (N : ℝ)) volume := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  refine (integrableOn_Ioi_log_mul_rpow hN1 hs).mono' ?_ ?_
  · have hm1 : AEStronglyMeasurable (fun u : ℝ => ((Int.fract u : ℝ) : ℂ))
        (volume.restrict (Ioi (N : ℝ))) :=
      (Complex.continuous_ofReal.measurable.comp measurable_fract).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun u : ℝ => (Real.log u : ℂ))
        (volume.restrict (Ioi (N : ℝ))) :=
      ContinuousOn.aestronglyMeasurable (fun u hu =>
        (Complex.continuous_ofReal.continuousAt.comp
          (Real.continuousAt_log (ne_of_gt (lt_trans hN0 hu)))).continuousWithinAt)
        measurableSet_Ioi
    exact (hm1.mul hm2).mul (aesm_ofReal_cpow hN0 (-s - 1) measurableSet_Ioi subset_rfl)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact norm_fract_log_cpow_le (lt_of_le_of_lt hN1 hu) s

private lemma norm_integral_fract_cpow_le (hN : 1 ≤ N) (hs : 0 < s.re) :
    ‖∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤
      1 / (s.re * (N : ℝ) ^ s.re) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  calc ‖∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)‖
      ≤ ∫ u in Ioi (N : ℝ), ‖((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioi (N : ℝ), u ^ (-s.re - 1) :=
        MeasureTheory.setIntegral_mono_on (integrableOn_fract_cpow hN hs).norm
          (integrableOn_Ioi_rpow_of_lt (by linarith) hN0) measurableSet_Ioi
          fun u hu => norm_fract_cpow_le (lt_trans hN0 hu) s
    _ = 1 / (s.re * (N : ℝ) ^ s.re) := by
        rw [integral_Ioi_rpow_of_lt (by linarith) hN0, sub_add_cancel,
          Real.rpow_neg (le_of_lt hN0)]
        field_simp [ne_of_gt hs, ne_of_gt (Real.rpow_pos_of_pos hN0 s.re)]

private lemma norm_integral_fract_log_cpow_le (hN : 1 ≤ N) (hs : 0 < s.re) :
    ‖∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (Real.log u : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤
      (s.re * Real.log (N : ℝ) + 1) / (s.re ^ 2 * (N : ℝ) ^ s.re) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  calc ‖∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (Real.log u : ℂ) * (u : ℂ) ^ (-s - 1)‖
      ≤ ∫ u in Ioi (N : ℝ), ‖((Int.fract u : ℝ) : ℂ) * (Real.log u : ℂ) * (u : ℂ) ^ (-s - 1)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioi (N : ℝ), Real.log u * u ^ (-s.re - 1) :=
        MeasureTheory.setIntegral_mono_on (integrableOn_fract_log_cpow hN hs).norm
          (integrableOn_Ioi_log_mul_rpow hN1 hs) measurableSet_Ioi
          fun u hu => norm_fract_log_cpow_le (lt_of_le_of_lt hN1 hu) s
    _ = (s.re * Real.log (N : ℝ) + 1) / (s.re ^ 2 * (N : ℝ) ^ s.re) :=
        integral_Ioi_log_mul_rpow hN1 hs

private lemma intervalIntegrable_fract_cpow {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (s : ℂ) :
    IntervalIntegrable (fun u : ℝ => ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)) volume a b := by
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr ?_
  have hdom : IntegrableOn (fun _ : ℝ => max (a ^ (-s.re - 1)) (b ^ (-s.re - 1)))
      (Ioc a b) volume :=
    continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  refine hdom.mono' ?_ ?_
  · exact (Complex.continuous_ofReal.measurable.comp measurable_fract).aestronglyMeasurable.mul
      (aesm_ofReal_cpow ha (-s - 1) measurableSet_Ioc fun _ hu => hu.left)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := lt_trans ha hu.left
    refine le_trans (norm_fract_cpow_le hu0 s) ?_
    by_cases hneg : -s.re - 1 ≤ 0
    · exact le_trans (Real.rpow_le_rpow_of_nonpos ha (le_of_lt hu.left) hneg) (le_max_left _ _)
    · exact le_trans (Real.rpow_le_rpow (le_of_lt hu0) hu.right (le_of_not_ge hneg))
        (le_max_right _ _)

end FractionalIntegrals

/-! ### Euler–Maclaurin Continuation for `ζ(s)` and `ζ'(s)` -/

section EulerMaclaurinContinuation

private lemma hasDerivAt_eulerMaclaurin_antideriv {n : ℕ} {s : ℂ} (hs : s ≠ 1) {u : ℝ}
    (hu0 : 0 < u) :
    HasDerivAt
      (fun x : ℝ => ((x : ℂ) - (n : ℂ)) * (x : ℂ) ^ (-s) + (x : ℂ) ^ (1 - s) / (s - 1))
      (-s * ((((u : ℝ) - (n : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1))) u := by
  have hslit : (u : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa only [Complex.ofReal_re] using hu0)
  have hsub : HasDerivAt (fun x : ℝ => (x : ℂ) - (n : ℂ)) 1 u :=
    Complex.ofRealCLM.hasDerivAt.sub_const (n : ℂ)
  have hcp1 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) ((-s) * (u : ℂ) ^ (-s - 1) * 1) u :=
    (HasDerivAt.cpow_const (hasDerivAt_id (u : ℂ)) hslit).comp_ofReal
  have hcp2 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (1 - s))
      ((1 - s) * (u : ℂ) ^ (1 - s - 1) * 1) u :=
    (HasDerivAt.cpow_const (hasDerivAt_id (u : ℂ)) hslit).comp_ofReal
  refine ((hsub.mul hcp1).add (hcp2.div_const (s - 1))).congr_deriv ?_
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have hexp : (1 : ℂ) - s - 1 = -s := by ring
  rw [hexp, mul_one, mul_one, one_mul, Complex.ofReal_sub, Complex.ofReal_natCast]
  have hcancel : (1 - s) * (u : ℂ) ^ (-s) / (s - 1) = -(u : ℂ) ^ (-s) := by
    field_simp [hs1]
    ring
  rw [hcancel]
  ring

private lemma eulerMaclaurin_step {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : s ≠ 1) :
    ((n + 1 : ℕ) : ℂ) ^ (-s) =
      (((n : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s)) / (s - 1)) -
        s * ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ),
          ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  -- 1. Replace `Int.fract u` by `u - n` on the open interval `(n, n + 1)`.
  have hIoo_eq : ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) =
      ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        (((u : ℝ) - (n : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) := by
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hfl : ⌊u⌋ = (n : ℤ) := by
      rw [Int.floor_eq_iff]
      refine ⟨le_of_lt (by simpa only [Int.cast_natCast] using hu.left), ?_⟩
      have h2 : u < (n : ℝ) + 1 := by simpa only [Nat.cast_add, Nat.cast_one] using hu.right
      simpa only [Int.cast_natCast] using h2
    simp only [Int.fract, hfl, Int.cast_natCast]
  rw [hIoo_eq]
  -- 2. Apply the fundamental theorem of calculus to the explicit antiderivative.
  let F : ℝ → ℂ := fun u => ((u : ℂ) - (n : ℂ)) * (u : ℂ) ^ (-s) + (u : ℂ) ^ (1 - s) / (s - 1)
  have hderiv : ∀ u ∈ uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt F (-s * ((((u : ℝ) - (n : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1))) u := fun u hu =>
    hasDerivAt_eulerMaclaurin_antideriv hs (lt_of_lt_of_le hn0 ((Set.uIcc_of_le hle ▸ hu).left))
  have hcont : ContinuousOn
      (fun u : ℝ => -s * ((((u : ℝ) - (n : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)))
      (uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    intro u hu
    rw [Set.uIcc_of_le hle] at hu
    have h1 : ContinuousAt (fun x : ℝ => (((x - (n : ℝ)) : ℝ) : ℂ)) u :=
      Complex.continuous_ofReal.continuousAt.comp (continuousAt_id.sub continuousAt_const)
    have h2 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (-s - 1)) u :=
      Complex.continuousAt_ofReal_cpow_const u (-s - 1)
        (Or.inr (ne_of_gt (lt_of_lt_of_le hn0 hu.left)))
    exact (continuousAt_const.mul (h1.mul h2)).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hftc
  dsimp only [F] at hftc
  simp only [Complex.ofReal_natCast] at hftc
  have hdiff : (((n + 1 : ℕ) : ℂ) - (n : ℂ)) = 1 := by
    push_cast
    ring
  rw [hdiff, one_mul, sub_self, zero_mul, zero_add] at hftc
  have hstep : -s * ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        (((u : ℝ) - (n : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) =
      ((n + 1 : ℕ) : ℂ) ^ (-s) +
        (((n + 1 : ℕ) : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (s - 1) := by
    rw [hftc]
    ring
  linear_combination -hstep

private lemma eulerMaclaurin_partial_sum {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M)
    {s : ℂ} (hs : s ≠ 1) :
    ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s) =
      ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) +
        ((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1) -
        s * ∫ u in (N : ℝ)..(M : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) := by
  induction M, hNM using Nat.le_induction with
  | base =>
    simp only [sub_self, zero_div, add_zero, intervalIntegral.integral_same, mul_zero, sub_zero]
  | succ k hk ih =>
    have hk1 : 1 ≤ k := le_trans hN hk
    rw [Finset.sum_Icc_succ_top (by omega), ih, eulerMaclaurin_step hk1 hs]
    have hint1 := intervalIntegrable_fract_cpow
      (Nat.cast_pos.mpr (by omega : 0 < N)) (by exact_mod_cast hk : (N : ℝ) ≤ (k : ℝ)) s
    have hint2 := intervalIntegrable_fract_cpow
      (Nat.cast_pos.mpr (by omega : 0 < k))
      (by exact_mod_cast Nat.le_succ k : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) s
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    ring

private lemma eulerMaclaurin_zeta_of_one_lt_re {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s =
      ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1) -
        s * ∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) := by
  have hsne : s ≠ 1 := ne_of_apply_ne Complex.re (ne_of_gt hs)
  have hspos : 0 < s.re := lt_trans zero_lt_one hs
  have hszero : s ≠ 0 := Complex.ne_zero_of_re_pos hspos
  -- 1. Show the Dirichlet partial sums converge to `riemannZeta s`.
  have hsum : HasSum (fun n : ℕ => 1 / (n : ℂ) ^ s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs]
    refine (Summable.of_norm ?_).hasSum
    refine (Real.summable_one_div_nat_rpow.mpr hs).congr fun n => ?_
    by_cases hn : n = 0
    · simp only [hn, Nat.cast_zero, Real.zero_rpow (ne_of_gt hspos),
        Complex.zero_cpow hszero, div_zero, norm_zero]
    · rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn) s]
  have hlhs : Tendsto (fun M : ℕ => ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s))
      atTop (nhds (riemannZeta s)) := by
    refine (hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun M => ?_
    have h0 : (1 : ℂ) / ((0 : ℕ) : ℂ) ^ s = 0 := by
      rw [Nat.cast_zero, Complex.zero_cpow hszero, div_zero]
    dsimp only [Function.comp_apply]
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_le_succ (Nat.zero_le M)), h0, zero_add]
    have hset : Finset.Ico 1 (M + 1) = Finset.Icc 1 M := by
      ext n
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [hset]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [one_div, Complex.cpow_neg]
  -- 2. Show `(M : ℂ) ^ (1 - s) → 0` and pass to the limit in the partial-sum identity.
  have hpow : Tendsto (fun M : ℕ => (M : ℂ) ^ (1 - s)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hreal : Tendsto (fun M : ℕ => (M : ℝ) ^ (1 - s.re)) atTop (nhds 0) := by
      refine ((tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp tendsto_natCast_atTop_atTop).congr
        fun M => ?_
      dsimp only [Function.comp_apply]
      congr 1
      ring
    refine hreal.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < M) (1 - s),
      Complex.sub_re, Complex.one_re]
  have hint := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (N : ℝ)
    (integrableOn_fract_cpow hN hspos) tendsto_natCast_atTop_atTop
  have hrhs : Tendsto
      (fun M : ℕ => ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) +
        ((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1) -
        s * ∫ u in (N : ℝ)..(M : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1))
      atTop
      (nhds (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) + ((N : ℂ) ^ (1 - s) - 0) / (s - 1) -
        s * ∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1))) :=
    (tendsto_const_nhds.add ((tendsto_const_nhds.sub hpow).div_const (s - 1))).sub
      (hint.const_mul s)
  rw [sub_zero] at hrhs
  have heq : (fun M : ℕ => ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)) =ᶠ[atTop]
      (fun M : ℕ => ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) +
        ((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1) -
        s * ∫ u in (N : ℝ)..(M : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)) := by
    filter_upwards [eventually_ge_atTop N] with M hM
    exact eulerMaclaurin_partial_sum hN hM hsne
  exact tendsto_nhds_unique (hlhs.congr' heq) hrhs

private lemma hasDerivAt_fract_integral {N : ℕ} (hN : 1 ≤ N) {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    HasDerivAt
      (fun s : ℂ => ∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1))
      (-∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (Real.log u : ℂ) * (u : ℂ) ^ (-s₀ - 1))
      s₀ := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  set δ : ℝ := s₀.re / 2 with hδ_def
  have hδ : 0 < δ := half_pos hs₀
  let F : ℂ → ℝ → ℂ := fun s u => ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)
  let F' : ℂ → ℝ → ℂ := fun s u =>
    -(((Int.fract u : ℝ) : ℂ) * (Real.log u : ℂ) * (u : ℂ) ^ (-s - 1))
  have hball : Metric.ball s₀ δ ∈ nhds s₀ := Metric.ball_mem_nhds s₀ hδ
  have hre_ball : ∀ s ∈ Metric.ball s₀ δ, δ < s.re := fun s hs => by
    rw [Metric.mem_ball, dist_eq_norm] at hs
    have habs : |s.re - s₀.re| ≤ ‖s - s₀‖ :=
      Complex.sub_re s s₀ ▸ Complex.abs_re_le_norm (s - s₀)
    linarith [(abs_sub_le_iff.mp habs).right, hδ_def]
  -- 1. Check measurability and uniform domination of the derivative on `Metric.ball s₀ δ`.
  have hmeasF : ∀ᶠ s in nhds s₀, AEStronglyMeasurable (F s) (volume.restrict (Ioi (N : ℝ))) :=
    Filter.Eventually.mono hball fun s hs =>
      (integrableOn_fract_cpow hN (lt_trans hδ (hre_ball s hs))).aestronglyMeasurable
  have hmeasF' : AEStronglyMeasurable (F' s₀) (volume.restrict (Ioi (N : ℝ))) :=
    (integrableOn_fract_log_cpow hN hs₀).aestronglyMeasurable.neg
  have hbound : ∀ᵐ u ∂volume.restrict (Ioi (N : ℝ)),
      ∀ s ∈ Metric.ball s₀ δ, ‖F' s u‖ ≤ Real.log u * u ^ (-δ - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s hs
    have hu1 : 1 < u := lt_of_le_of_lt hN1 hu
    have hre_s : δ < s.re := hre_ball s hs
    dsimp only [F']
    rw [norm_neg]
    exact le_trans (norm_fract_log_cpow_le hu1 s)
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (le_of_lt hu1) (by linarith))
        (Real.log_nonneg (le_of_lt hu1)))
  -- 2. Verify pointwise complex differentiability in `s` and apply dominated differentiation.
  have hdiff : ∀ᵐ u ∂volume.restrict (Ioi (N : ℝ)),
      ∀ s ∈ Metric.ball s₀ δ, HasDerivAt (fun z => F z u) (F' s u) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s _
    have hu0 : 0 < u := lt_trans hN0 hu
    have huc0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hu0)
    have hcp := ((hasDerivAt_id s).neg.sub_const 1).const_cpow (Or.inl huc0)
    refine (hcp.const_mul ((Int.fract u : ℝ) : ℂ)).congr_deriv ?_
    dsimp only [F', Pi.neg_apply, id_eq]
    rw [← Complex.ofReal_log (le_of_lt hu0)]
    ring
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hmeasF
    (integrableOn_fract_cpow hN hs₀) hmeasF' hbound (integrableOn_Ioi_log_mul_rpow hN1 hδ) hdiff
  have hneg : ∫ u in Ioi (N : ℝ), F' s₀ u =
      -∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (Real.log u : ℂ) * (u : ℂ) ^ (-s₀ - 1) :=
    MeasureTheory.integral_neg _
  rw [hneg] at hres
  exact hres.right

/-- **1st-Order Euler–Maclaurin Continuation of `ζ(s)`**: exact identity on `{s | 0 < s.re}`
with `s ≠ 1` for every cutoff `N ≥ 1`. -/
public theorem riemannZeta_eq_eulerMaclaurin {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1) -
        s * ∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let G : ℂ → ℂ := fun z =>
    (z - 1) * ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z) + (N : ℂ) ^ (1 - z) -
      z * (z - 1) * ∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-z - 1)
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- 1. Show the cleared-denominator Euler–Maclaurin formula `G` is holomorphic on `{Re(z) > 0}`.
  have hG_diff : DifferentiableOn ℂ G U := fun z hz => by
    have hsum : DifferentiableAt ℂ (fun w : ℂ => ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) z :=
      DifferentiableAt.fun_sum fun n hn =>
        ((hasDerivAt_id z).neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr
          (Nat.ne_of_gt (Finset.mem_Icc.mp hn).left)))).differentiableAt
    have h1 : DifferentiableAt ℂ (fun w : ℂ => w - 1) z :=
      differentiableAt_id.sub (differentiableAt_const 1)
    exact ((h1.mul hsum).add (((hasDerivAt_id z).const_sub 1).const_cpow
      (Or.inl hN0)).differentiableAt |>.sub ((differentiableAt_id.mul h1).mul
      (hasDerivAt_fract_integral hN hz).differentiableAt)).differentiableWithinAt
  -- 2. Match `G` with `ζ₁` on a neighborhood of `2`, then apply the identity theorem.
  have hev : G =ᶠ[nhds (2 : ℂ)] LFunctionTrivChar₁ 1 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    have hz1 : z ≠ 1 := ne_of_apply_ne Complex.re (ne_of_gt hz)
    rw [LFunctionTrivChar₁_apply_of_ne_one hz1, eulerMaclaurin_zeta_of_one_lt_re hN hz]
    dsimp only [G]
    field_simp [sub_ne_zero.mpr hz1]
  have hEq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (hG_diff.analyticOnNhd hU_open)
    ((DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).differentiableOn.analyticOnNhd
      hU_open)
    (convex_halfSpace_gt Complex.reCLM.isLinear 0).isPreconnected
    (show (0 : ℝ) < (2 : ℂ).re by norm_num) hev hs
  change G s = LFunctionTrivChar₁ 1 s at hEq
  rw [LFunctionTrivChar₁_apply_of_ne_one hs1] at hEq
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  apply mul_left_cancel₀ hsub
  rw [← hEq]
  dsimp only [G]
  field_simp [hsub]

/-- **1st-Order Euler–Maclaurin Formula for `ζ'(s)`**: exact derivative identity on
`{s | 0 < s.re}` with `s ≠ 1` for every cutoff `N ≥ 1`. -/
public theorem deriv_riemannZeta_eq_eulerMaclaurin {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    deriv riemannZeta s =
      -(∑ n ∈ Finset.Icc 1 N, (Real.log n : ℂ) * (n : ℂ) ^ (-s)) -
        (N : ℂ) ^ (1 - s) * (Real.log N : ℂ) / (s - 1) -
        (N : ℂ) ^ (1 - s) / (s - 1) ^ 2 -
        (∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)) +
        s * ∫ u in Ioi (N : ℝ),
          ((Int.fract u : ℝ) : ℂ) * (Real.log u : ℂ) * (u : ℂ) ^ (-s - 1) := by
  let R : ℂ → ℂ := fun z =>
    ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z) + (N : ℂ) ^ (1 - z) / (z - 1) -
      z * ∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-z - 1)
  have hev : riemannZeta =ᶠ[nhds s] R := by
    filter_upwards [((isOpen_lt continuous_const Complex.continuous_re).inter
      isOpen_compl_singleton).mem_nhds ⟨hs, hs1⟩] with z hz
    exact riemannZeta_eq_eulerMaclaurin hN hz.left hz.right
  rw [hev.deriv_eq]
  -- 1. Differentiate the finite Dirichlet polynomial term-by-term.
  have hsum : HasDerivAt (fun z : ℂ => ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z))
      (-(∑ n ∈ Finset.Icc 1 N, (Real.log n : ℂ) * (n : ℂ) ^ (-s))) s := by
    rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).left
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ((hasDerivAt_id s).neg.const_cpow (Or.inl hn_ne)).congr_deriv ?_
    dsimp only [Pi.neg_apply, id_eq]
    rw [← Complex.natCast_log]
    ring
  -- 2. Differentiate the pole term `N ^ (1 - z) / (z - 1)` and combine with the tail integral.
  have hdiv : HasDerivAt (fun z : ℂ => (N : ℂ) ^ (1 - z) / (z - 1))
      (-(N : ℂ) ^ (1 - s) * (Real.log N : ℂ) / (s - 1) - (N : ℂ) ^ (1 - s) / (s - 1) ^ 2) s := by
    refine ((((hasDerivAt_id s).const_sub 1).const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr (by omega)))).div
      ((hasDerivAt_id s).sub_const 1) (sub_ne_zero.mpr hs1)).congr_deriv ?_
    dsimp only [id_eq]
    rw [← Complex.natCast_log]
    field_simp [sub_ne_zero.mpr hs1]
  refine (((hsum.add hdiv).sub
    ((hasDerivAt_id s).mul (hasDerivAt_fract_integral hN hs))).congr_deriv ?_).deriv
  dsimp only [id_eq]
  ring

end EulerMaclaurinContinuation

/-! ### Explicit Strip Bounds for `ζ(s)` and `ζ'(s)` -/

section StripBounds

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
    rw [← Real.exp_natCast_mul]
    norm_num
    exact le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma rpow_one_sub_re_le_two {N : ℕ} (hN : 1 ≤ N) {t σ : ℝ}
    (ht : 3 ≤ |t|) (hN_le : (N : ℝ) ≤ |t|) (hσ_lo : 1 - 1 / (2 * Real.log |t|) ≤ σ) :
    (N : ℝ) ^ (1 - σ) ≤ 2 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hlogt : 1 < Real.log |t| := Cslib.ForMathlib.Real.one_lt_log_of_three_le ht
  rw [Real.rpow_def_of_pos hN0]
  refine le_trans (Real.exp_le_exp.mpr ?_) exp_half_le_two
  by_cases h1 : σ ≤ 1
  · exact le_trans (mul_le_mul (Real.log_le_log hN0 hN_le)
      (show 1 - σ ≤ 1 / (2 * Real.log |t|) by linarith) (by linarith) (by linarith))
      (le_of_eq (by field_simp [ne_of_gt (lt_trans zero_lt_one hlogt)]))
  · linarith [mul_nonpos_of_nonneg_of_nonpos (Real.log_nonneg hN1) (show 1 - σ ≤ 0 by linarith)]

/-- Elementary geometric inequalities for a point `s` in the strip `|s.im| ≥ 3`,
`1 - 1 / (2 * log |s.im|) ≤ s.re ≤ 2`. -/
private structure StripGeomBounds (s : ℂ) : Prop where
  log_gt_one : 1 < Real.log |s.im|
  re_gt_half : (1 / 2 : ℝ) < s.re
  ne_one : s ≠ 1
  im_le_norm_sub_one : |s.im| ≤ ‖s - 1‖
  norm_le : ‖s‖ ≤ (5 / 3 : ℝ) * |s.im|

private lemma strip_geom_bounds {s : ℂ} (ht : 3 ≤ |s.im|)
    (hlo : 1 - 1 / (2 * Real.log |s.im|) ≤ s.re) (hhi : s.re ≤ 2) :
    StripGeomBounds s := by
  have hlogt : 1 < Real.log |s.im| := Cslib.ForMathlib.Real.one_lt_log_of_three_le ht
  have hdiv : 1 / (2 * Real.log |s.im|) < 1 / 2 :=
    (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  have hσ_half : (1 / 2 : ℝ) < s.re := by linarith
  refine ⟨hlogt, hσ_half, ?_, ?_, ?_⟩
  · intro h
    rw [h, Complex.one_im, abs_zero] at ht
    linarith
  · simpa only [Complex.sub_im, Complex.one_im, sub_zero] using Complex.abs_im_le_norm (s - 1)
  · have h1 := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos (by linarith)] at h1
    linarith

private lemma rpow_neg_re_le_two_div {N n : ℕ} {σ : ℝ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (hNpow : (N : ℝ) ^ (1 - σ) ≤ 2) : (n : ℝ) ^ (-σ) ≤ 2 * (1 / (n : ℝ)) := by
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1_r
  have hfactor : (n : ℝ) ^ (-σ) = (n : ℝ) ^ (1 - σ) * (1 / (n : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn0]
    congr 1
    ring
  rw [hfactor]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  by_cases h1 : σ ≤ 1
  · exact le_trans (Real.rpow_le_rpow (le_of_lt hn0) (by exact_mod_cast hnN) (by linarith)) hNpow
  · exact le_trans (Real.rpow_le_one_of_one_le_of_nonpos hn1_r (by linarith)) (by norm_num)

/-- Bounds for the Euler–Maclaurin cutoff `N = ⌊|s.im|⌋₊` in the strip `|s.im| ≥ 3`,
`1 - 1 / (2 * log |s.im|) ≤ s.re`. -/
private structure StripCutoffBounds (s : ℂ) : Prop where
  one_le : 1 ≤ ⌊|s.im|⌋₊
  pos : (0 : ℝ) < (⌊|s.im|⌋₊ : ℝ)
  two_thirds_le : (2 / 3 : ℝ) * |s.im| ≤ (⌊|s.im|⌋₊ : ℝ)
  le_abs_im : (⌊|s.im|⌋₊ : ℝ) ≤ |s.im|
  rpow_le_two : (⌊|s.im|⌋₊ : ℝ) ^ (1 - s.re) ≤ 2

private lemma strip_cutoff_bounds {s : ℂ} (ht : 3 ≤ |s.im|)
    (hlo : 1 - 1 / (2 * Real.log |s.im|) ≤ s.re) :
    StripCutoffBounds s := by
  have hN3 : 3 ≤ ⌊|s.im|⌋₊ := Nat.le_floor (by exact_mod_cast ht)
  have hN1 : 1 ≤ ⌊|s.im|⌋₊ := by omega
  have hN_ge : (2 / 3 : ℝ) * |s.im| ≤ (⌊|s.im|⌋₊ : ℝ) := by linarith [Nat.sub_one_lt_floor |s.im|]
  have hN_le : (⌊|s.im|⌋₊ : ℝ) ≤ |s.im| := Nat.floor_le (abs_nonneg s.im)
  exact ⟨hN1, Nat.cast_pos.mpr (by omega), hN_ge, hN_le,
    rpow_one_sub_re_le_two hN1 ht hN_le hlo⟩

/-- **Explicit Euler–Maclaurin Bound for `ζ(s)`**:
`‖riemannZeta s‖ ≤ 15 * Real.log |s.im|` for `|s.im| ≥ 3` and
`1 - 1 / (2 * Real.log |s.im|) ≤ s.re ≤ 2`. -/
public theorem norm_riemannZeta_le_of_re_ge {s : ℂ} (ht : 3 ≤ |s.im|)
    (hlo : 1 - 1 / (2 * Real.log |s.im|) ≤ s.re) (hhi : s.re ≤ 2) :
    ‖riemannZeta s‖ ≤ 15 * Real.log |s.im| := by
  have hg := strip_geom_bounds ht hlo hhi
  have hs_pos : 0 < s.re := by linarith [hg.re_gt_half]
  have hc := strip_cutoff_bounds ht hlo
  set N : ℕ := ⌊|s.im|⌋₊
  rw [riemannZeta_eq_eulerMaclaurin hc.one_le hs_pos hg.ne_one]
  -- 1. Bound the finite Dirichlet polynomial by `4 * log |s.im|`.
  have hsum_bd : ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤ 4 * Real.log |s.im| := by
    have hle : ∑ n ∈ Finset.Icc 1 N, ‖(n : ℂ) ^ (-s)‖ ≤
        2 * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hmem := Finset.mem_Icc.mp hn
      rw [Complex.norm_natCast_cpow_of_pos (by omega) (-s), Complex.neg_re]
      exact rpow_neg_re_le_two_div hmem.left hmem.right hc.rpow_le_two
    have hharm : ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
        using harmonic_le_one_add_log N
    linarith [norm_sum_le (Finset.Icc 1 N) (fun n : ℕ => (n : ℂ) ^ (-s)),
      hharm, Real.log_le_log hc.pos hc.le_abs_im, hg.log_gt_one]
  -- 2. Bound the boundary pole term `N ^ (1 - s) / (s - 1)` by `log |s.im|`.
  have hmid_bd : ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 1 * Real.log |s.im| := by
    have hN1 := hc.one_le
    rw [norm_div, Complex.norm_natCast_cpow_of_pos (by omega) (1 - s),
      Complex.sub_re, Complex.one_re]
    have hdiv := le_trans
      (div_le_div₀ (by norm_num) hc.rpow_le_two (by linarith) hg.im_le_norm_sub_one)
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht)
    linarith [hg.log_gt_one]
  -- 3. Bound the fractional-part tail integral by `10 * log |s.im|`.
  have hint_bd :
      ‖s * ∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤
        10 * Real.log |s.im| := by
    rw [norm_mul]
    have hN0 : (0 : ℝ) < (N : ℝ) := hc.pos
    have hprod_eq : (N : ℝ) ^ (1 - s.re) / (s.re * (N : ℝ)) = 1 / (s.re * (N : ℝ) ^ s.re) := by
      rw [sub_eq_add_neg, Real.rpow_add hN0, Real.rpow_one, Real.rpow_neg (le_of_lt hN0)]
      field_simp [ne_of_gt hs_pos, ne_of_gt hN0, ne_of_gt (Real.rpow_pos_of_pos hN0 s.re)]
    have hden_lo : (1 / 3 : ℝ) * |s.im| ≤ s.re * (N : ℝ) := by
      linarith [mul_le_mul (le_of_lt hg.re_gt_half) hc.two_thirds_le (by linarith)
        (le_of_lt hs_pos)]
    calc ‖s‖ * ‖∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)‖
        ≤ ((5 / 3 : ℝ) * |s.im|) * (1 / (s.re * (N : ℝ) ^ s.re)) :=
          mul_le_mul hg.norm_le (norm_integral_fract_cpow_le hc.one_le hs_pos)
            (norm_nonneg _) (by linarith)
      _ = ((5 / 3 : ℝ) * |s.im| * (N : ℝ) ^ (1 - s.re)) / (s.re * (N : ℝ)) := by
          rw [← hprod_eq]
          ring
      _ ≤ ((5 / 3 : ℝ) * |s.im| * 2) / ((1 / 3 : ℝ) * |s.im|) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hc.rpow_le_two (by linarith))
            (by linarith) hden_lo
      _ = 10 := by
          field_simp [show |s.im| ≠ 0 by linarith]
          norm_num
      _ ≤ 10 * Real.log |s.im| := by linarith [hg.log_gt_one]
  linarith [norm_sub_le (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1))
    (s * ∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)),
    norm_add_le (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) ((N : ℂ) ^ (1 - s) / (s - 1))]

private lemma norm_s_mul_integral_fract_log_cpow_le {s : ℂ} (ht : 3 ≤ |s.im|) (hhi : s.re ≤ 2)
    (hg : StripGeomBounds s) (hc : StripCutoffBounds s) :
    ‖s * ∫ u in Ioi (⌊|s.im|⌋₊ : ℝ),
        ((Int.fract u : ℝ) : ℂ) * (Real.log u : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤
      60 * (Real.log |s.im|) ^ 2 := by
  set N : ℕ := ⌊|s.im|⌋₊
  have hs_pos : 0 < s.re := by linarith [hg.re_gt_half]
  have hlogt0 : 0 < Real.log |s.im| := lt_trans zero_lt_one hg.log_gt_one
  have hN0 : (0 : ℝ) < (N : ℝ) := hc.pos
  have hlogN_le : Real.log (N : ℝ) ≤ Real.log |s.im| := Real.log_le_log hN0 hc.le_abs_im
  rw [norm_mul]
  have hprod_eq : (N : ℝ) ^ (1 - s.re) * (s.re * Real.log (N : ℝ) + 1) / (s.re ^ 2 * (N : ℝ)) =
      (s.re * Real.log (N : ℝ) + 1) / (s.re ^ 2 * (N : ℝ) ^ s.re) := by
    rw [sub_eq_add_neg, Real.rpow_add hN0, Real.rpow_one, Real.rpow_neg (le_of_lt hN0)]
    field_simp [ne_of_gt hs_pos, ne_of_gt hN0, ne_of_gt (Real.rpow_pos_of_pos hN0 s.re)]
  have hden_lo : (1 / 6 : ℝ) * |s.im| ≤ s.re ^ 2 * (N : ℝ) :=
    le_trans (by linarith) (mul_le_mul (show (1 / 4 : ℝ) ≤ s.re ^ 2 by nlinarith [hg.re_gt_half])
      hc.two_thirds_le (by linarith) (by positivity))
  calc ‖s‖ * ‖∫ u in Ioi (N : ℝ),
        ((Int.fract u : ℝ) : ℂ) * (Real.log u : ℂ) * (u : ℂ) ^ (-s - 1)‖
      ≤ ((5 / 3 : ℝ) * |s.im|) *
          ((s.re * Real.log (N : ℝ) + 1) / (s.re ^ 2 * (N : ℝ) ^ s.re)) :=
        mul_le_mul hg.norm_le (norm_integral_fract_log_cpow_le hc.one_le hs_pos)
          (norm_nonneg _) (by linarith)
    _ = ((5 / 3 : ℝ) * |s.im| * (N : ℝ) ^ (1 - s.re) * (s.re * Real.log (N : ℝ) + 1)) /
          (s.re ^ 2 * (N : ℝ)) := by
        rw [← hprod_eq]
        ring
    _ ≤ ((5 / 3 : ℝ) * |s.im| * 2 * (3 * Real.log |s.im|)) / ((1 / 6 : ℝ) * |s.im|) :=
        div_le_div₀ (by positivity)
          (mul_le_mul (mul_le_mul_of_nonneg_left hc.rpow_le_two (by linarith))
            (by nlinarith [hg.log_gt_one]) (by positivity) (by positivity))
          (by linarith) hden_lo
    _ = 60 * Real.log |s.im| := by
        field_simp [show |s.im| ≠ 0 by linarith]
        ring
    _ ≤ 60 * (Real.log |s.im|) ^ 2 := by nlinarith [hg.log_gt_one]

/-- **Explicit Euler–Maclaurin Bound for `ζ'(s)`**:
`‖deriv riemannZeta s‖ ≤ 68 * (Real.log |s.im|) ^ 2` for `|s.im| ≥ 3` and
`1 - 1 / (2 * Real.log |s.im|) ≤ s.re ≤ 2`. -/
public theorem norm_deriv_riemannZeta_le_of_re_ge {s : ℂ} (ht : 3 ≤ |s.im|)
    (hlo : 1 - 1 / (2 * Real.log |s.im|) ≤ s.re) (hhi : s.re ≤ 2) :
    ‖deriv riemannZeta s‖ ≤ 68 * (Real.log |s.im|) ^ 2 := by
  have hg := strip_geom_bounds ht hlo hhi
  have hlogt0 : 0 < Real.log |s.im| := lt_trans zero_lt_one hg.log_gt_one
  have hc := strip_cutoff_bounds ht hlo
  set N : ℕ := ⌊|s.im|⌋₊
  have hs_pos : 0 < s.re := by linarith [hg.re_gt_half]
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hc.one_le
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1_r
  have hlogN_le : Real.log (N : ℝ) ≤ Real.log |s.im| := Real.log_le_log hc.pos hc.le_abs_im
  have hN_cpow : ‖(N : ℂ) ^ (1 - s)‖ ≤ 2 := by
    have hN1 := hc.one_le
    rw [Complex.norm_natCast_cpow_of_pos (by omega) (1 - s), Complex.sub_re, Complex.one_re]
    exact hc.rpow_le_two
  rw [deriv_riemannZeta_eq_eulerMaclaurin hc.one_le hs_pos hg.ne_one]
  -- 1. Bound the differentiated Dirichlet polynomial by `4 * (log |s.im|) ^ 2`.
  have hb1 : ‖-(∑ n ∈ Finset.Icc 1 N, (Real.log n : ℂ) * (n : ℂ) ^ (-s))‖ ≤
      4 * (Real.log |s.im|) ^ 2 := by
    rw [norm_neg]
    have hle : ∑ n ∈ Finset.Icc 1 N, ‖(Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ ≤
        Real.log |s.im| * (2 * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hmem := Finset.mem_Icc.mp hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmem.left
      have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hn1),
        Complex.norm_natCast_cpow_of_pos (by omega) (-s), Complex.neg_re]
      exact mul_le_mul (le_trans (Real.log_le_log hn0 (by exact_mod_cast hmem.right)) hlogN_le)
        (rpow_neg_re_le_two_div hmem.left hmem.right hc.rpow_le_two)
        (Real.rpow_nonneg (le_of_lt hn0) _) (le_of_lt hlogt0)
    have hharm : ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
        using harmonic_le_one_add_log N
    nlinarith [norm_sum_le (Finset.Icc 1 N) (fun n : ℕ => (Real.log n : ℂ) * (n : ℂ) ^ (-s)),
      hharm, hg.log_gt_one]
  -- 2. Bound the two differentiated pole terms and the undifferentiated tail integral.
  have hb2 : ‖(N : ℂ) ^ (1 - s) * (Real.log N : ℂ) / (s - 1)‖ ≤ (Real.log |s.im|) ^ 2 := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogN_nn]
    have hdiv := le_trans (div_le_div₀ (by positivity)
      (mul_le_mul hN_cpow hlogN_le hlogN_nn (by norm_num)) (by linarith) hg.im_le_norm_sub_one)
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) ht)
    nlinarith [hg.log_gt_one]
  have hb3 : ‖(N : ℂ) ^ (1 - s) / (s - 1) ^ 2‖ ≤ (Real.log |s.im|) ^ 2 := by
    rw [norm_div, norm_pow]
    have hdiv := div_le_div₀ (by norm_num) hN_cpow (by norm_num)
      (show (9 : ℝ) ≤ ‖s - 1‖ ^ 2 by nlinarith [hg.im_le_norm_sub_one])
    nlinarith [hg.log_gt_one]
  have hb4 : ‖∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤
      2 * (Real.log |s.im|) ^ 2 := by
    have hprod_ge : (1 / 2 : ℝ) ≤ s.re * (N : ℝ) ^ s.re := by
      nlinarith [Real.one_le_rpow hN1_r (le_of_lt hs_pos), hg.re_gt_half]
    have hdiv := le_trans (norm_integral_fract_cpow_le hc.one_le hs_pos)
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hprod_ge)
    nlinarith [hg.log_gt_one]
  -- 3. Combine with the `60 * (log |s.im|) ^ 2` bound on the differentiated tail integral.
  have hb5 := norm_s_mul_integral_fract_log_cpow_le ht hhi hg hc
  have htri : ∀ a b c d e : ℂ, ‖a - b - c - d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ :=
    fun a b c d e => by
      linarith [norm_add_le (a - b - c - d) e, norm_sub_le (a - b - c) d,
        norm_sub_le (a - b) c, norm_sub_le a b]
  exact le_trans (htri _ _ _ _ _) (by linarith)

/-- Explicit real-axis pole bound `‖riemannZeta (1 + δ)‖ ≤ 3 / δ` for `0 < δ ≤ 1`, obtained from
the `N = 1` Euler–Maclaurin formula. -/
public theorem norm_riemannZeta_one_add_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ‖riemannZeta (1 + δ)‖ ≤ 3 / δ := by
  have hre_eq : (1 + (δ : ℂ)).re = 1 + δ := by
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re]
  have hre : 0 < (1 + (δ : ℂ)).re := by linarith
  have hne : (1 + (δ : ℂ)) ≠ 1 := fun h =>
    (ne_of_gt hδ) (Complex.ofReal_eq_zero.mp (by linear_combination h))
  rw [riemannZeta_eq_eulerMaclaurin (N := 1) le_rfl hre hne]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Complex.one_cpow,
    add_sub_cancel_left]
  set I₁ : ℂ := ∫ u in Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(1 + (δ : ℂ)) - 1)
  have hint_le : ‖(1 + (δ : ℂ)) * I₁‖ ≤ 1 := by
    have hcast : (1 : ℂ) + (δ : ℂ) = ((1 + δ : ℝ) : ℂ) := by
      rw [Complex.ofReal_add, Complex.ofReal_one]
    rw [norm_mul, hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hint := norm_integral_fract_cpow_le (N := 1) le_rfl hre
    simp only [Nat.cast_one, Real.one_rpow, mul_one, hre_eq] at hint
    calc (1 + δ) * ‖I₁‖
        ≤ (1 + δ) * (1 / (1 + δ)) := mul_le_mul_of_nonneg_left hint (by linarith)
      _ = 1 := by field_simp [ne_of_gt (show 0 < 1 + δ by linarith)]
  have h1div : ‖(1 : ℂ) / (δ : ℂ)‖ = 1 / δ := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  calc ‖(1 : ℂ) + 1 / (δ : ℂ) - (1 + (δ : ℂ)) * I₁‖
      ≤ 1 + 1 / δ + 1 := by
        linarith [norm_sub_le ((1 : ℂ) + 1 / (δ : ℂ)) ((1 + (δ : ℂ)) * I₁),
          norm_add_le (1 : ℂ) (1 / (δ : ℂ)), norm_one (α := ℂ), h1div, hint_le]
    _ = (2 * δ + 1) / δ := by
        field_simp [ne_of_gt hδ]
        ring
    _ ≤ 3 / δ := div_le_div_of_nonneg_right (by linarith) (le_of_lt hδ)

end StripBounds

end Cslib.NumberTheory.DeLaValleePoussinPNT
