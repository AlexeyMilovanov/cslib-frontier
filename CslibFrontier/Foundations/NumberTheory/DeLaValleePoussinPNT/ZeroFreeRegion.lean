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
import CslibFrontier.Foundations.NumberTheory.DeLaValleePoussinPNT.EulerMaclaurin
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Power-Log Zero-Free Region and Logarithmic-Derivative Bounds for `ζ(s)`

This module establishes the 3-4-1 trigonometric inequality for `riemannZeta` and combines it with
the Euler–Maclaurin strip bounds from
`CslibFrontier/Foundations/NumberTheory/DeLaValleePoussinPNT/EulerMaclaurin.lean` to obtain a
power-log zero-free region `σ ≥ 1 - logPowNineZeroFreeConst / (log |t|) ^ 9` and polynomial-in-`log`
bounds on `-ζ'(s) / ζ(s)` and `-ζ₁'(s) / ζ₁(s)` (an intermediate step toward the classical
`1 - c / log |t|` zero-free region; #13863).

## Main definitions

* `Cslib.NumberTheory.DeLaValleePoussinPNT.logPowNineZeroFreeConst`: explicit width constant
  `c₂ > 0` for the `(log |t|) ^ (-9)` zero-free strip.
* `Cslib.NumberTheory.DeLaValleePoussinPNT.ZetaOneLogDerivBound`: bundled non-vanishing and
  logarithmic-derivative growth estimates for `ζ₁(s) = (s - 1) ζ(s)` across both the zero-free
  region and `{s | 1 < s.re ≤ 2}`.

## Main results

* `Cslib.NumberTheory.DeLaValleePoussinPNT.norm_riemannZeta_three_four_one`: classical 3-4-1
  inequality `1 ≤ ‖ζ(1 + δ)‖ ^ 3 * ‖ζ(1 + δ + i t)‖ ^ 4 * ‖ζ(1 + δ + 2 i t)‖`.
* `Cslib.NumberTheory.DeLaValleePoussinPNT.riemannZeta_ne_zero_of_log_pow_nine_region`:
  non-vanishing and explicit lower bound `‖ζ(s)‖ ≥ c₃ / (log |t|) ^ 7` in the power-log strip.
* `Cslib.NumberTheory.DeLaValleePoussinPNT.norm_neg_logDeriv_riemannZeta_le_of_log_pow_nine`:
  upper bound `‖-ζ'(s) / ζ(s)‖ ≤ C * (log |t|) ^ 9` in the zero-free strip up to `Re(s) ≤ 2`.
* `Cslib.NumberTheory.DeLaValleePoussinPNT.exists_zetaOneLogDerivBound`: existence of uniform
  parameters `(η, C)` satisfying `ZetaOneLogDerivBound η C`.

## Implementation notes

For `|t| ≥ 3`, combining `‖ζ(1 + δ)‖ ≤ 3 / δ` and `‖ζ(1 + δ + 2 i t)‖ ≤ 30 * log |t|` with the
3-4-1 inequality yields a lower bound on `‖ζ(1 + δ + i t)‖`, and applying the mean value theorem
along the horizontal segment `[s, 1 + δ + i t]` with `‖ζ'‖ ≤ 68 * (log |t|) ^ 2` extends this lower
bound left of `Re(s) = 1` by width `δ = logPowNineZeroFreeConst / (log |t|) ^ 9`. Compactness of
`[1, 2] × [-3, 3]` supplies the low-height (`|t| ≤ 3`) non-vanishing and bound on `-ζ₁'/ζ₁`, and
`ZetaOneLogDerivBound` packages the unified strip and half-plane estimates cleanly for the contour
shift.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Cslib.NumberTheory.DeLaValleePoussinPNT

open scoped BigOperators
open Complex Filter Topology Set
open DirichletCharacter (LFunctionTrivChar₁)

/-! ### 3-4-1 Inequality and Power-Log Zero-Free Strip -/

section ZeroFreeStrip

/-- **Classical 3-4-1 Trigonometric Inequality for `ζ(s)`**:
for all `δ > 0` and `t : ℝ`, `1 ≤ ‖ζ(1 + δ)‖ ^ 3 * ‖ζ(1 + δ + i t)‖ ^ 4 * ‖ζ(1 + δ + 2 i t)‖`. -/
public theorem norm_riemannZeta_three_four_one {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    1 ≤ ‖riemannZeta (1 + δ)‖ ^ 3 * ‖riemannZeta (1 + δ + t * I)‖ ^ 4 *
      ‖riemannZeta (1 + δ + (2 * t) * I)‖ := by
  have h := DirichletCharacter.norm_LFunction_product_ge_one (1 : DirichletCharacter ℂ 1) hδ t
  simp only [one_pow, DirichletCharacter.LFunction_modOne_eq, DirichletCharacter.LFunctionTrivChar,
    norm_mul, norm_pow] at h
  have h1 : (1 : ℂ) + (δ : ℂ) + I * (t : ℂ) = 1 + (δ : ℂ) + (t : ℂ) * I := by ring
  have h2 : (1 : ℂ) + (δ : ℂ) + 2 * I * (t : ℂ) = 1 + (δ : ℂ) + (2 * (t : ℂ)) * I := by ring
  rw [h1, h2] at h
  exact h

/-- Explicit width constant `c₂ > 0` for the `(log |t|) ^ (-9)` zero-free region (a weaker
power-log step toward the classical `1 - c / log |t|` de la Vallée Poussin zero-free region;
#13863). -/
@[expose] public noncomputable def logPowNineZeroFreeConst : ℝ :=
  min (1 / 2) (((810 : ℝ) ^ (-(1 / 4 : ℝ)) / (4 * 68)) ^ 4)

/-- `logPowNineZeroFreeConst` is strictly positive. -/
public theorem logPowNineZeroFreeConst_pos : 0 < logPowNineZeroFreeConst :=
  lt_min (by norm_num)
    (pow_pos (div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)) 4)

private lemma logPowNineZeroFreeConst_rpow_quarter_le :
    logPowNineZeroFreeConst ^ ((1 : ℝ) / 4) ≤ (810 : ℝ) ^ (-(1 / 4 : ℝ)) / (4 * 68) := by
  have h2 := Real.rpow_le_rpow (le_of_lt logPowNineZeroFreeConst_pos) (min_le_right _ _)
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
  norm_num at h2 ⊢
  exact h2

private lemma logPowNine_delta_le_half_inv_log {L : ℝ} (hL1 : 1 < L) :
    logPowNineZeroFreeConst / L ^ 9 ≤ 1 / (2 * L) := by
  have hL9 : L ≤ L ^ 9 := le_self_pow₀ (le_of_lt hL1) (by norm_num)
  calc logPowNineZeroFreeConst / L ^ 9
      ≤ (1 / 2) / L := div_le_div₀ (by norm_num) (min_le_left _ _) (lt_trans zero_lt_one hL1) hL9
    _ = 1 / (2 * L) := by ring

private lemma norm_riemannZeta_add_delta_ge {s : ℂ} (ht : 3 ≤ |s.im|) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ_half : δ ≤ 1 / 2) :
    (810 : ℝ) ^ (-(1 / 4 : ℝ)) * δ ^ ((3 : ℝ) / 4) * (Real.log |s.im|) ^ (-(1 : ℝ) / 4) ≤
      ‖riemannZeta (1 + (δ : ℂ) + (s.im : ℂ) * I)‖ := by
  set L : ℝ := Real.log |s.im|
  have hL0 : 0 < L := lt_trans zero_lt_one (Cslib.ForMathlib.Real.one_lt_log_of_three_le ht)
  set s₁ : ℂ := 1 + (δ : ℂ) + (s.im : ℂ) * I
  have h341 := norm_riemannZeta_three_four_one hδ0 s.im
  have hbd1 : ‖riemannZeta (1 + δ)‖ ≤ 3 / δ := norm_riemannZeta_one_add_le hδ0 (by linarith)
  have hbd2 : ‖riemannZeta (1 + (δ : ℂ) + (2 * (s.im : ℂ)) * I)‖ ≤ 30 * L := by
    let w : ℂ := ⟨1 + δ, 2 * s.im⟩
    have hw_eq : (1 : ℂ) + (δ : ℂ) + (2 * (s.im : ℂ)) * I = w := by
      refine Complex.ext ?_ ?_
      · simp [w]
      · simp [w]
    have hw_im : |w.im| = 2 * |s.im| := by
      change |2 * s.im| = 2 * |s.im|
      rw [abs_mul, abs_of_pos two_pos]
    have hwt : 3 ≤ |w.im| := hw_im.symm ▸ (by linarith)
    have hlogw : 1 < Real.log |w.im| := Cslib.ForMathlib.Real.one_lt_log_of_three_le hwt
    have hzeta := norm_riemannZeta_le_of_re_ge hwt
      (by
        change 1 - 1 / (2 * Real.log |w.im|) ≤ 1 + δ
        linarith [show 0 < 1 / (2 * Real.log |w.im|) by positivity])
      (by
        change 1 + δ ≤ 2
        linarith)
    have hlog2 : Real.log |w.im| ≤ 2 * L := by
      rw [hw_im, Real.log_mul (by norm_num) (by linarith)]
      linarith [Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ |s.im| by linarith)]
    rw [hw_eq]
    linarith
  -- Rearrange the 3-4-1 product bound and extract the fourth root.
  have hprod := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hbd1 3) hbd2
    (norm_nonneg _) (by positivity)
  have hdiv : 1 / ((3 / δ) ^ 3 * (30 * L)) ≤ ‖riemannZeta s₁‖ ^ 4 :=
    (div_le_iff₀' (by positivity)).mpr (le_trans (by linarith)
      (mul_le_mul_of_nonneg_right hprod (by positivity)))
  have heq_lhs : ((810 : ℝ) ^ (-(1 / 4 : ℝ)) * δ ^ ((3 : ℝ) / 4) * L ^ (-(1 : ℝ) / 4)) ^ 4 =
      1 / ((3 / δ) ^ 3 * (30 * L)) := by
    rw [mul_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hδ0),
      ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hL0)]
    norm_num
    rw [Real.rpow_neg_one]
    field_simp [ne_of_gt hδ0, ne_of_gt hL0]
    ring
  by_contra hlt
  push Not at hlt
  linarith [pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num : 4 ≠ 0)]

private lemma norm_riemannZeta_sub_add_delta_le {s : ℂ} (ht : 3 ≤ |s.im|) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ_halfL : δ ≤ 1 / (2 * Real.log |s.im|)) (hδ_half : δ ≤ 1 / 2)
    (hlo : 1 - δ ≤ s.re) (hhi : s.re ≤ 1 + δ) :
    ‖riemannZeta (1 + (δ : ℂ) + (s.im : ℂ) * I) - riemannZeta s‖ ≤
      68 * (Real.log |s.im|) ^ 2 * (2 * δ) := by
  set L : ℝ := Real.log |s.im|
  set s₁ : ℂ := 1 + (δ : ℂ) + (s.im : ℂ) * I with hs1_def
  -- 1. Check `riemannZeta` is differentiable with bounded derivative on `[s, s₁]`.
  have hseg_im : ∀ a b : ℝ, a + b = 1 → (a • s + b • s₁).im = s.im := fun a b hab => by
    simp [hs1_def, Complex.real_smul, ← add_mul, hab]
  have hseg_diff : ∀ w ∈ segment ℝ s s₁, DifferentiableAt ℂ riemannZeta w := by
    rintro w ⟨a, b, _, _, hab, rfl⟩
    refine differentiableAt_riemannZeta fun h => ?_
    have him := hseg_im a b hab
    rw [h, Complex.one_im] at him
    rw [← him, abs_zero] at ht
    linarith
  have hseg_deriv : ∀ w ∈ segment ℝ s s₁, ‖deriv riemannZeta w‖ ≤ 68 * L ^ 2 := by
    rintro w ⟨a, b, ha, hb, hab, rfl⟩
    have hw_im := hseg_im a b hab
    have hw_re : (a • s + b • s₁).re = a * s.re + b * (1 + δ) := by
      simp [hs1_def, Complex.real_smul]
      ring
    have hres := norm_deriv_riemannZeta_le_of_re_ge (by rwa [hw_im])
      (by
        rw [hw_im, hw_re]
        nlinarith)
      (by
        rw [hw_re]
        nlinarith)
    rwa [hw_im] at hres
  -- 2. Apply the mean value theorem along the horizontal segment of length `≤ 2 * δ`.
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hseg_diff hseg_deriv
    (convex_segment s s₁) (left_mem_segment ℝ s s₁) (right_mem_segment ℝ s s₁)
  have hdist : ‖s₁ - s‖ ≤ 2 * δ := by
    have hsub : s₁ - s = ((1 + δ - s.re : ℝ) : ℂ) := by
      refine Complex.ext ?_ ?_
      · simp [hs1_def]
      · simp [hs1_def]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  exact le_trans hmvt (mul_le_mul_of_nonneg_left hdist (by positivity))

/-- Step toward the classical de la Vallée Poussin zero-free region (proving a weaker
`(log |s.im|) ^ (-9)` zero-free strip rather than the classical `1 - c / log |s.im|` bound;
#13863): for `|s.im| ≥ 3` and `|s.re - 1| ≤ logPowNineZeroFreeConst / (log |s.im|) ^ 9`,
`‖riemannZeta s‖ ≥ (1 / 2) * 810 ^ (-1 / 4) * logPowNineZeroFreeConst ^ (3 / 4) / (log |s.im|) ^ 7`,
and `riemannZeta s ≠ 0` on `1 - logPowNineZeroFreeConst / (log |s.im|) ^ 9 ≤ s.re`. -/
public theorem riemannZeta_ne_zero_of_log_pow_nine_region {s : ℂ} (ht : 3 ≤ |s.im|)
    (hlo : 1 - logPowNineZeroFreeConst / (Real.log |s.im|) ^ 9 ≤ s.re) :
    riemannZeta s ≠ 0 ∧
      (s.re ≤ 1 + logPowNineZeroFreeConst / (Real.log |s.im|) ^ 9 →
        (1 / 2) * (810 : ℝ) ^ (-(1 / 4 : ℝ)) * logPowNineZeroFreeConst ^ ((3 : ℝ) / 4) /
          (Real.log |s.im|) ^ 7 ≤ ‖riemannZeta s‖) := by
  set L : ℝ := Real.log |s.im|
  have hL1 : 1 < L := Cslib.ForMathlib.Real.one_lt_log_of_three_le ht
  have hL0 : 0 < L := lt_trans zero_lt_one hL1
  set c₁ : ℝ := (810 : ℝ) ^ (-(1 / 4 : ℝ))
  set δ : ℝ := logPowNineZeroFreeConst / L ^ 9
  have hδ0 : 0 < δ := div_pos logPowNineZeroFreeConst_pos (pow_pos hL0 9)
  have hδ_halfL : δ ≤ 1 / (2 * L) := logPowNine_delta_le_half_inv_log hL1
  have hδ_half : δ ≤ 1 / 2 :=
    le_trans hδ_halfL ((div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith))
  -- 1. Prove the explicit lower bound inside the narrow strip `1 - δ ≤ Re(s) ≤ 1 + δ`.
  have hlb_strip : s.re ≤ 1 + δ →
      (1 / 2) * c₁ * logPowNineZeroFreeConst ^ ((3 : ℝ) / 4) / L ^ 7 ≤ ‖riemannZeta s‖ := by
    intro hhi
    set s₁ : ℂ := 1 + (δ : ℂ) + (s.im : ℂ) * I
    have hs1_lb := norm_riemannZeta_add_delta_ge ht hδ0 hδ_half
    have hdiff_le := norm_riemannZeta_sub_add_delta_le ht hδ0 hδ_halfL hδ_half hlo hhi
    have hpow_eq : c₁ * δ ^ ((3 : ℝ) / 4) * L ^ (-(1 : ℝ) / 4) =
        c₁ * logPowNineZeroFreeConst ^ ((3 : ℝ) / 4) / L ^ 7 := by
      have hneg_quarter : -(1 : ℝ) / 4 = -((1 : ℝ) / 4) := by ring
      have hLpow : (L ^ 9) ^ ((3 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) = L ^ 7 := by
        rw [← Real.rpow_natCast L 9, ← Real.rpow_mul (le_of_lt hL0), ← Real.rpow_add hL0]
        norm_num
      rw [Real.div_rpow (le_of_lt logPowNineZeroFreeConst_pos) (le_of_lt (pow_pos hL0 9)),
        hneg_quarter, Real.rpow_neg (le_of_lt hL0), ← hLpow]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos (pow_pos hL0 9) _),
        ne_of_gt (Real.rpow_pos_of_pos hL0 _)]
    have hhalf_le : 68 * L ^ 2 * (2 * δ) ≤
        (1 / 2) * c₁ * logPowNineZeroFreeConst ^ ((3 : ℝ) / 4) / L ^ 7 := by
      have hc2_split : logPowNineZeroFreeConst =
          logPowNineZeroFreeConst ^ ((1 : ℝ) / 4) * logPowNineZeroFreeConst ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add logPowNineZeroFreeConst_pos]
        norm_num
      have hc2_bd : 136 * logPowNineZeroFreeConst ≤
          (1 / 2) * c₁ * logPowNineZeroFreeConst ^ ((3 : ℝ) / 4) := by
        conv_lhs => rw [hc2_split]
        linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          logPowNineZeroFreeConst_rpow_quarter_le (by norm_num : (0 : ℝ) ≤ 136))
          (Real.rpow_nonneg (le_of_lt logPowNineZeroFreeConst_pos) ((3 : ℝ) / 4))]
      calc 68 * L ^ 2 * (2 * δ)
          = (136 * logPowNineZeroFreeConst) / L ^ 7 := by
            dsimp only [δ]
            field_simp [ne_of_gt hL0]
            ring
        _ ≤ ((1 / 2) * c₁ * logPowNineZeroFreeConst ^ ((3 : ℝ) / 4)) / L ^ 7 :=
            div_le_div_of_nonneg_right hc2_bd (by positivity)
    have htri := norm_add_le (riemannZeta s) (riemannZeta s₁ - riemannZeta s)
    rw [add_sub_cancel] at htri
    linarith [show (1 / 2) * c₁ * logPowNineZeroFreeConst ^ ((3 : ℝ) / 4) / L ^ 7 =
      (1 / 2) * (c₁ * logPowNineZeroFreeConst ^ ((3 : ℝ) / 4) / L ^ 7) by ring]
  -- 2. Deduce non-vanishing for all `Re(s) ≥ 1 - δ` by splitting at `Re(s) = 1 + δ`.
  refine ⟨?_, hlb_strip⟩
  by_cases hhi : s.re ≤ 1 + δ
  · intro hz
    have hle := hlb_strip hhi
    rw [hz, norm_zero] at hle
    have hpos : 0 < (1 / 2) * c₁ * logPowNineZeroFreeConst ^ ((3 : ℝ) / 4) / L ^ 7 :=
      div_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _))
        (Real.rpow_pos_of_pos logPowNineZeroFreeConst_pos _)) (pow_pos hL0 7)
    linarith
  · exact riemannZeta_ne_zero_of_one_le_re (by linarith)

end ZeroFreeStrip

/-! ### Logarithmic-Derivative Bounds for `ζ(s)` and `ζ₁(s)` -/

section LogDerivBounds

/-- Compact-box non-vanishing and bound on `-deriv (LFunctionTrivChar₁ 1) s /
LFunctionTrivChar₁ 1 s` for `1 - η ≤ s.re ≤ 2` and `|s.im| ≤ 3`. -/
private structure CompactBoxLogDerivBound (η M₀ : ℝ) : Prop where
  eta_pos : 0 < η
  eta_le : η ≤ min (1 / 2) (logPowNineZeroFreeConst / (Real.log 3) ^ 9)
  const_nonneg : 0 ≤ M₀
  ne_zero : ∀ s : ℂ, 1 - η ≤ s.re → s.re ≤ 2 → |s.im| ≤ 3 → LFunctionTrivChar₁ 1 s ≠ 0
  norm_le : ∀ s : ℂ, 1 - η ≤ s.re → s.re ≤ 2 → |s.im| ≤ 3 →
    ‖-deriv (LFunctionTrivChar₁ 1) s / LFunctionTrivChar₁ 1 s‖ ≤ M₀

private lemma CompactBoxLogDerivBound.norm_real_le {η M₀ : ℝ}
    (hB : CompactBoxLogDerivBound η M₀) :
    ∀ σ : ℝ, 1 ≤ σ → σ ≤ 2 →
      ‖-deriv (LFunctionTrivChar₁ 1) (σ : ℂ) / LFunctionTrivChar₁ 1 (σ : ℂ)‖ ≤ M₀ :=
  fun σ hσ1 hσ2 => hB.norm_le (σ : ℂ)
    (by
      have := hB.eta_pos
      simp only [Complex.ofReal_re]
      linarith)
    (by
      simp only [Complex.ofReal_re]
      exact hσ2)
    (by
      simp only [Complex.ofReal_im, abs_zero]
      norm_num)

private lemma LFunctionTrivChar₁_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    LFunctionTrivChar₁ 1 s ≠ 0 := by
  by_cases h1 : s = 1
  · simp [h1, DirichletCharacter.LFunctionTrivChar₁]
  · rw [LFunctionTrivChar₁_apply_of_ne_one h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_one_le_re hs)

/-- Uniform compact-box bound on `‖-deriv (LFunctionTrivChar₁ 1) s / LFunctionTrivChar₁ 1 s‖`
near the line `Re(s) = 1`, `|Im(s)| ≤ 3`. -/
private lemma exists_compact_box_logDeriv_zetaOne_bound :
    ∃ η M₀ : ℝ, CompactBoxLogDerivBound η M₀ := by
  let K : Set ℂ := Set.Icc (1 : ℝ) 2 ×ℂ Set.Icc (-3 : ℝ) 3
  have hU_open : IsOpen {s : ℂ | LFunctionTrivChar₁ 1 s ≠ 0} :=
    isOpen_ne.preimage (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).continuous
  -- 1. Thicken the compact rectangle `[1, 2] × [-3, 3]` inside the non-vanishing open set.
  obtain ⟨r, hr0, hr_sub⟩ :=
    (isCompact_Icc.reProdIm isCompact_Icc : IsCompact K).exists_thickening_subset_open hU_open
      (fun s hs => LFunctionTrivChar₁_ne_zero_of_one_le_re hs.left.left)
  set η : ℝ := min (r / 2) (min (1 / 2) (logPowNineZeroFreeConst / (Real.log 3) ^ 9))
  have hη0 : 0 < η := lt_min (half_pos hr0) (lt_min (by norm_num)
    (div_pos logPowNineZeroFreeConst_pos
      (pow_pos (lt_trans zero_lt_one (Cslib.ForMathlib.Real.one_lt_log_of_three_le le_rfl)) 9)))
  have hnz : ∀ s : ℂ, 1 - η ≤ s.re → s.re ≤ 2 → |s.im| ≤ 3 → LFunctionTrivChar₁ 1 s ≠ 0 := by
    intro s hlo _ him
    by_cases h1 : 1 ≤ s.re
    · exact LFunctionTrivChar₁_ne_zero_of_one_le_re h1
    · let z : ℂ := ⟨1, s.im⟩
      have hzK : z ∈ K := ⟨⟨le_rfl, by norm_num⟩, abs_le.mp him⟩
      have hsub : s - z = ((s.re - 1 : ℝ) : ℂ) := by
        refine Complex.ext ?_ ?_
        · simp [z]
        · simp [z]
      have hdist : dist s z < r := by
        rw [dist_eq_norm, hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith [lt_of_le_of_lt (min_le_left _ _ : η ≤ r / 2) (half_lt_self hr0)]
      exact hr_sub (Metric.mem_thickening_iff.mpr ⟨z, hzK, hdist⟩)
  -- 2. Apply continuity of `‖-ζ₁'/ζ₁‖` on the thickened compact box `[1 - η, 2] × [-3, 3]`.
  let Kη : Set ℂ := Set.Icc (1 - η) 2 ×ℂ Set.Icc (-3 : ℝ) 3
  have hcont : ContinuousOn (fun s : ℂ => ‖-deriv (LFunctionTrivChar₁ 1) s /
      LFunctionTrivChar₁ 1 s‖) Kη := by
    refine ((DirichletCharacter.continuousOn_neg_logDeriv_LFunctionTrivChar₁ 1).mono ?_).norm
    intro s hs
    by_cases h1 : s = 1
    · exact Or.inl h1
    · right
      have hzs := hnz s hs.left.left hs.left.right (abs_le.mpr hs.right)
      rw [LFunctionTrivChar₁_apply_of_ne_one h1] at hzs
      simpa only [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
        using right_ne_zero_of_mul hzs
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn hcont
  refine ⟨η, max M₀ 0, ⟨hη0, min_le_right _ _, le_max_right _ _, hnz, fun s hlo hhi him => ?_⟩⟩
  have hbd := hM₀ s ⟨⟨hlo, hhi⟩, abs_le.mp him⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hbd
  exact le_trans hbd (le_max_left _ _)

private lemma norm_neg_logDeriv_riemannZeta_le_of_re_gt_one {M₀ : ℝ}
    (hM₀ : ∀ σ : ℝ, 1 ≤ σ → σ ≤ 2 →
      ‖-deriv (LFunctionTrivChar₁ 1) (σ : ℂ) / LFunctionTrivChar₁ 1 (σ : ℂ)‖ ≤ M₀)
    {s : ℂ} (h1 : 1 < s.re) (h2 : s.re ≤ 2) :
    ‖-deriv riemannZeta s / riemannZeta s‖ ≤ 1 / (s.re - 1) + M₀ := by
  have hre : 1 < ((s.re : ℝ) : ℂ).re := by simpa only [Complex.ofReal_re] using h1
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h1]
  -- 1. Majorize `‖L(Λ, s)‖` termwise by the real-axis series `L(Λ, Re(s)) = -ζ'/ζ(Re(s))`.
  have hle_tsum : ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s‖ ≤
      ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
    refine le_trans (norm_tsum_le_tsum_norm
      (ArithmeticFunction.LSeriesSummable_vonMangoldt h1).norm)
      (le_of_eq (tsum_congr fun n => ?_))
    by_cases hn : n = 0
    · simp only [hn, LSeries.term_zero, norm_zero, ArithmeticFunction.map_zero, zero_div]
    · rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn) s]
  have hreal_eq : ((∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re : ℝ) : ℂ) =
      -deriv riemannZeta (s.re : ℂ) / riemannZeta (s.re : ℂ) := by
    rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre]
    unfold LSeries
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · simp only [hn, LSeries.term_zero, ArithmeticFunction.map_zero, zero_div, Complex.ofReal_zero]
    · rw [LSeries.term_of_ne_zero hn, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg n),
        Complex.ofReal_natCast]
  have hnorm_re : ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re =
      ‖-deriv riemannZeta (s.re : ℂ) / riemannZeta (s.re : ℂ)‖ := by
    rw [← hreal_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun n =>
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _))]
  -- 2. Split off the pole `1 / (Re(s) - 1)` using `LFunctionTrivChar₁ 1`.
  have hdecomp : -deriv riemannZeta (s.re : ℂ) / riemannZeta (s.re : ℂ) =
      1 / ((s.re : ℂ) - 1) +
        (-deriv (LFunctionTrivChar₁ 1) (s.re : ℂ) / LFunctionTrivChar₁ 1 (s.re : ℂ)) := by
    have hne : (s.re : ℂ) ≠ 1 := fun h => by
      have : s.re = 1 := by exact_mod_cast h
      linarith
    have h := neg_logDeriv_LFunctionTrivChar₁_eq hne
      (riemannZeta_ne_zero_of_one_le_re (le_of_lt hre))
    linear_combination -h
  have h1d : ‖(1 : ℂ) / ((s.re : ℂ) - 1)‖ = 1 / (s.re - 1) := by
    have hcast : (s.re : ℂ) - 1 = ((s.re - 1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one]
    rw [norm_div, norm_one, hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  calc ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s‖
      ≤ ‖-deriv riemannZeta (s.re : ℂ) / riemannZeta (s.re : ℂ)‖ := hnorm_re ▸ hle_tsum
    _ ≤ ‖(1 : ℂ) / ((s.re : ℂ) - 1)‖ +
          ‖-deriv (LFunctionTrivChar₁ 1) (s.re : ℂ) / LFunctionTrivChar₁ 1 (s.re : ℂ)‖ := by
        rw [hdecomp]
        exact norm_add_le _ _
    _ ≤ 1 / (s.re - 1) + M₀ := by
        rw [h1d]
        linarith [hM₀ s.re (le_of_lt h1) h2]

/-- Step toward the classical logarithmic-derivative bound (in the weaker `(log |s.im|) ^ (-9)`
zero-free region rather than `1 - c / log |s.im|`; #13863): there exists `C > 0` such that for all
`s : ℂ` with `|s.im| ≥ 3` and `1 - logPowNineZeroFreeConst / (log |s.im|) ^ 9 ≤ s.re ≤ 2`,
`‖-deriv riemannZeta s / riemannZeta s‖ ≤ C * (log |s.im|) ^ 9`. -/
public theorem norm_neg_logDeriv_riemannZeta_le_of_log_pow_nine :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 3 ≤ |s.im| →
      1 - logPowNineZeroFreeConst / (Real.log |s.im|) ^ 9 ≤ s.re → s.re ≤ 2 →
      ‖-deriv riemannZeta s / riemannZeta s‖ ≤ C * (Real.log |s.im|) ^ 9 := by
  obtain ⟨η, M₀, hBox⟩ := exists_compact_box_logDeriv_zetaOne_bound
  set c₃ : ℝ := (1 / 2) * (810 : ℝ) ^ (-(1 / 4 : ℝ)) * logPowNineZeroFreeConst ^ ((3 : ℝ) / 4)
  have hc₃ : 0 < c₃ := mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _))
    (Real.rpow_pos_of_pos logPowNineZeroFreeConst_pos _)
  set C : ℝ := max (68 / c₃) (1 / logPowNineZeroFreeConst + M₀)
  refine ⟨C, lt_of_lt_of_le (div_pos (by norm_num) hc₃) (le_max_left _ _), fun s ht hlo hhi => ?_⟩
  set L : ℝ := Real.log |s.im|
  have hL1 : 1 < L := Cslib.ForMathlib.Real.one_lt_log_of_three_le ht
  have hL0 : 0 < L := lt_trans zero_lt_one hL1
  set δ : ℝ := logPowNineZeroFreeConst / L ^ 9
  by_cases hstrip : s.re ≤ 1 + δ
  · -- Inside `1 - δ ≤ Re(s) ≤ 1 + δ`: divide the `ζ'` upper bound by the `ζ` lower bound.
    have hδ_halfL : δ ≤ 1 / (2 * L) := logPowNine_delta_le_half_inv_log hL1
    have hnum := norm_deriv_riemannZeta_le_of_re_ge ht (by linarith) hhi
    have hden := (riemannZeta_ne_zero_of_log_pow_nine_region ht hlo).right hstrip
    rw [norm_div, norm_neg]
    calc ‖deriv riemannZeta s‖ / ‖riemannZeta s‖
        ≤ (68 * L ^ 2) / (c₃ / L ^ 7) :=
          div_le_div₀ (by positivity) hnum (div_pos hc₃ (pow_pos hL0 7)) hden
      _ = (68 / c₃) * L ^ 9 := by field_simp [ne_of_gt hc₃, ne_of_gt hL0]
      _ ≤ C * L ^ 9 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · -- Right of `1 + δ`: dominate via the von Mangoldt Dirichlet series.
    push Not at hstrip
    have hbd := norm_neg_logDeriv_riemannZeta_le_of_re_gt_one hBox.norm_real_le (by linarith) hhi
    have h1 : 1 / (s.re - 1) ≤ (1 / logPowNineZeroFreeConst) * L ^ 9 := by
      calc 1 / (s.re - 1)
          ≤ 1 / δ :=
            div_le_div_of_nonneg_left zero_le_one
              (div_pos logPowNineZeroFreeConst_pos (pow_pos hL0 9)) (by linarith)
        _ = (1 / logPowNineZeroFreeConst) * L ^ 9 := by
            dsimp only [δ]
            field_simp [ne_of_gt logPowNineZeroFreeConst_pos, ne_of_gt hL0]
    have hM_le : M₀ ≤ M₀ * L ^ 9 :=
      le_mul_of_one_le_right hBox.const_nonneg (one_le_pow₀ (le_of_lt hL1))
    exact le_trans (by linarith : ‖-deriv riemannZeta s / riemannZeta s‖ ≤
      (1 / logPowNineZeroFreeConst + M₀) * L ^ 9)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private lemma norm_neg_logDeriv_zetaOne_le_of_re_gt_one {η M₀ : ℝ}
    (hBox : CompactBoxLogDerivBound η M₀) {s : ℂ} (h1 : 1 < s.re) (h2 : s.re ≤ 2) :
    ‖-deriv (LFunctionTrivChar₁ 1) s / LFunctionTrivChar₁ 1 s‖ ≤ 2 / (s.re - 1) + M₀ := by
  have hne1 : s ≠ 1 := ne_of_apply_ne Complex.re (ne_of_gt h1)
  rw [neg_logDeriv_LFunctionTrivChar₁_eq hne1 (riemannZeta_ne_zero_of_one_le_re (le_of_lt h1))]
  have hsub_le : s.re - 1 ≤ ‖s - 1‖ := by
    have h := Complex.abs_re_le_norm (s - 1)
    rwa [Complex.sub_re, Complex.one_re, abs_of_pos (sub_pos.mpr h1)] at h
  have h1_le : ‖(1 : ℂ) / (s - 1)‖ ≤ 1 / (s.re - 1) :=
    (norm_div (1 : ℂ) (s - 1)).trans_le <| (norm_one (α := ℂ)).symm ▸
      div_le_div_of_nonneg_left zero_le_one (sub_pos.mpr h1) hsub_le
  have hbd := norm_neg_logDeriv_riemannZeta_le_of_re_gt_one hBox.norm_real_le h1 h2
  have htri := norm_sub_le (-deriv riemannZeta s / riemannZeta s) (1 / (s - 1))
  linarith [show 1 / (s.re - 1) + 1 / (s.re - 1) = 2 / (s.re - 1) by ring]

/-- Uniform non-vanishing and logarithmic-derivative bounds for the entire normalization
`ζ₁(s) = (s - 1) ζ(s)` (`DirichletCharacter.LFunctionTrivChar₁ 1`) across both the power-log
zero-free region `{s | 1 - η / (log (max 3 |s.im|)) ^ 9 ≤ s.re ≤ 2}` and the vertical strip
`{s | 1 < s.re ≤ 2}`. -/
public structure ZetaOneLogDerivBound (η C : ℝ) : Prop where
  /-- Width parameter `η` is strictly positive. -/
  eta_pos : 0 < η
  /-- Width parameter `η` is at most `1 / 2`. -/
  eta_le_half : η ≤ 1 / 2
  /-- Growth constant `C` is strictly positive. -/
  const_pos : 0 < C
  /-- `ζ₁(s) ≠ 0` throughout the zero-free region up to `Re(s) ≤ 2`. -/
  ne_zero : ∀ s : ℂ, 1 - η / (Real.log (max 3 |s.im|)) ^ 9 ≤ s.re → s.re ≤ 2 →
    DirichletCharacter.LFunctionTrivChar₁ 1 s ≠ 0
  /-- Polynomial-in-`log` bound on `-ζ₁'/ζ₁` throughout the zero-free region up to `Re(s) ≤ 2`. -/
  norm_le_region : ∀ s : ℂ, 1 - η / (Real.log (max 3 |s.im|)) ^ 9 ≤ s.re → s.re ≤ 2 →
    ‖-deriv (DirichletCharacter.LFunctionTrivChar₁ 1) s /
      DirichletCharacter.LFunctionTrivChar₁ 1 s‖ ≤ C * (Real.log (max 3 |s.im|)) ^ 9
  /-- Pole-plus-constant bound on `-ζ₁'/ζ₁` to the right of `Re(s) = 1`. -/
  norm_le_right : ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
    ‖-deriv (DirichletCharacter.LFunctionTrivChar₁ 1) s /
      DirichletCharacter.LFunctionTrivChar₁ 1 s‖ ≤ 2 / (s.re - 1) + C

/-- Existence of uniform parameters `(η, C)` satisfying `ZetaOneLogDerivBound η C`. -/
public theorem exists_zetaOneLogDerivBound : ∃ η C : ℝ, ZetaOneLogDerivBound η C := by
  obtain ⟨η, M₀, hBox⟩ := exists_compact_box_logDeriv_zetaOne_bound
  obtain ⟨C₁, _, hbd₁⟩ := norm_neg_logDeriv_riemannZeta_le_of_log_pow_nine
  have hlog3_pow : (1 : ℝ) ≤ (Real.log 3) ^ 9 :=
    one_le_pow₀ (le_of_lt (Cslib.ForMathlib.Real.one_lt_log_of_three_le le_rfl))
  have hη_zf : η ≤ logPowNineZeroFreeConst :=
    le_trans (le_trans hBox.eta_le (min_le_right _ _))
      (div_le_self (le_of_lt logPowNineZeroFreeConst_pos) hlog3_pow)
  have hη_div3 : η / (Real.log 3) ^ 9 ≤ η := div_le_self (le_of_lt hBox.eta_pos) hlog3_pow
  set C : ℝ := max (M₀ + 1) (C₁ + 1)
  have hC0 : 0 < C := lt_of_lt_of_le (by linarith [hBox.const_nonneg]) (le_max_left _ _)
  have hgt3 : ∀ {s : ℂ}, 3 < |s.im| → 1 - η / (Real.log (max 3 |s.im|)) ^ 9 ≤ s.re →
      s ≠ 1 ∧ 1 - logPowNineZeroFreeConst / (Real.log |s.im|) ^ 9 ≤ s.re ∧ 1 < Real.log |s.im| := by
    intro s him hlo
    rw [max_eq_right (le_of_lt him)] at hlo
    have hL1 : 1 < Real.log |s.im| := Cslib.ForMathlib.Real.one_lt_log_of_three_le (le_of_lt him)
    refine ⟨?_, ?_, hL1⟩
    · intro h
      rw [h, Complex.one_im, abs_zero] at him
      linarith
    · have hdiv := div_le_div_of_nonneg_right hη_zf
        (le_of_lt (pow_pos (lt_trans zero_lt_one hL1) 9))
      linarith
  refine ⟨η, C, ⟨hBox.eta_pos, le_trans hBox.eta_le (min_le_left _ _), hC0, ?_, ?_, ?_⟩⟩
  -- 1. Non-vanishing of `ζ₁` across the full zero-free region.
  · intro s hlo hhi
    by_cases him : |s.im| ≤ 3
    · rw [max_eq_left him] at hlo
      exact hBox.ne_zero s (by linarith) hhi him
    · push Not at him
      obtain ⟨hne1, hlo', _⟩ := hgt3 him hlo
      rw [LFunctionTrivChar₁_apply_of_ne_one hne1]
      exact mul_ne_zero (sub_ne_zero.mpr hne1)
        (riemannZeta_ne_zero_of_log_pow_nine_region (le_of_lt him) hlo').left
  -- 2. Logarithmic-derivative bound in the zero-free region (split at `|s.im| = 3`).
  · intro s hlo hhi
    by_cases him : |s.im| ≤ 3
    · rw [max_eq_left him] at hlo ⊢
      exact le_trans (le_trans (hBox.norm_le s (by linarith) hhi him)
        (le_trans (by linarith) (le_max_left _ _)))
        (le_mul_of_one_le_right (le_of_lt hC0) hlog3_pow)
    · push Not at him
      obtain ⟨hne1, hlo', hL1⟩ := hgt3 him hlo
      rw [max_eq_right (le_of_lt him),
        neg_logDeriv_LFunctionTrivChar₁_eq hne1
          (riemannZeta_ne_zero_of_log_pow_nine_region (le_of_lt him) hlo').left]
      have h1_le : ‖(1 : ℂ) / (s - 1)‖ ≤ 1 := by
        rw [norm_div, norm_one]
        have him_le := Complex.abs_im_le_norm (s - 1)
        rw [Complex.sub_im, Complex.one_im, sub_zero] at him_le
        exact div_le_one_of_le₀ (by linarith) (norm_nonneg _)
      have hbd := hbd₁ s (le_of_lt him) hlo' hhi
      have hpow1 : 1 ≤ (Real.log |s.im|) ^ 9 := one_le_pow₀ (le_of_lt hL1)
      have htri := norm_sub_le (-deriv riemannZeta s / riemannZeta s) (1 / (s - 1))
      have hC1 : C₁ + 1 ≤ C := le_max_right _ _
      nlinarith
  -- 3. Bound in `{1 < Re(s) ≤ 2}`.
  · intro s h1 h2
    have hbd := norm_neg_logDeriv_zetaOne_le_of_re_gt_one hBox h1 h2
    have hM0C : M₀ ≤ C := le_trans (by linarith) (le_max_left _ _)
    linarith

end LogDerivBounds

end Cslib.NumberTheory.DeLaValleePoussinPNT
