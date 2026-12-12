/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.GaussianRational
public import CslibFrontier.Foundations.Data.Rat.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Trigonometric.Bounds
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Certified rational enclosures of magnitude/angle and dB/angle values

Touchstone files list each complex entry either as real and imaginary parts (`RI`, exact decimal
rationals), as magnitude and angle in degrees (`MA`), or as `20 log₁₀` of the magnitude and angle
(`DB`). The exact values of the last two,

* `MA`: `a e^{i b π / 180}`,
* `DB`: `10^{a / 20} e^{i b π / 180}`,

are irrational for almost all rational `a` and `b`. This file computes, in the kernel, a disk in
the Gaussian rationals `ℚ(i)` (Mathlib's `QuadraticAlgebra ℚ (-1) 0`) that provably contains
the exact value: a center `c` and a rational radius `r` with `‖z - c‖ ≤ r`
(`Cslib.Electrical.RatDisk.Contains`).

## The enclosures

* **Angle.** `b` degrees is reduced exactly to `b = r + 90 k` with `|r| ≤ 45`, so that
  `e^{i b π/180} = i^(k mod 4) e^{i r π/180}`. The angle `r π / 180` is replaced by the rational
  `t = r π₀ / 180` (rounded), where `π₀` is Mathlib's 20-decimal lower bound on `π`
  (`Real.pi_gt_d20`, `Real.pi_lt_d20`); the change costs at most `|r π/180 - t|`, since
  `|e^{ix} - e^{iy}| ≤ |x - y|` (`Complex.norm_exp_ofReal_mul_I_sub_le`). Since `|r| ≤ 45`, the
  rounded `t` always has `|t| ≤ 1`, the range of the remainder bound. Then `e^{it}` is the Taylor
  sum of `terms` terms, with Mathlib's remainder bound `Complex.exp_bound`
  (`Cslib.Electrical.angleDisk`, `Cslib.Electrical.angleDisk_contains`). Its real and imaginary
  parts give `cos` and `sin` of `b` degrees (`Cslib.Electrical.abs_cos_sub_le`,
  `Cslib.Electrical.abs_sin_sub_le`).
* **`log 10`** from the identity `10 = (16/15)^23 (25/24)^17 (81/80)^10` and the series
  `-log (1 - x) = Σ x^(i+1)/(i+1)` with Mathlib's remainder `Real.abs_log_sub_add_sum_range_le`
  (`Cslib.Electrical.abs_log_ten_sub_le`).
* **`10^{a/20}`.** `a / 20 = n + f` with `n = ⌊a / 20⌋` and `0 ≤ f < 1`, so
  `10^{a/20} = 10^n (e^{u})^4` with `u = f log 10 / 4 ∈ [0, 0.58]`. The Taylor sum of `N` terms
  is a lower bound for `e^u` and, for `N > 0` and `u ≤ 1`, `Cslib.Electrical.expUpper` is an upper
  bound by `Real.exp_bound'` (`Cslib.Electrical.dbMagnitude`,
  `Cslib.Electrical.dbMagnitude_mem`; `Cslib.Electrical.Precision` has at least one term).
* **Entries.** `Cslib.Electrical.maDisk` and `Cslib.Electrical.dbDisk` combine them
  (`Cslib.Electrical.maDisk_contains`, `Cslib.Electrical.dbDisk_contains`).

Every intermediate result is rounded outward to the grid `1 / scale` (`Rat.roundDown`,
`Rat.roundUp`) to keep the rationals small. Every result is sound at every precision.

**Accuracy.** At the default precision (`20` terms, grid `10⁻²⁴`) the angle disk has radius about
`10⁻²⁰`, set by the 20 decimals of `π`, so an `MA` disk has radius about `|a| 10⁻²⁰`. The rounding
also costs up to `10⁻²⁴` in absolute terms, so the `DB` magnitude `10^{a/20}` is enclosed within
about `10⁻²⁰` times itself only while it is well above `10⁻²⁴`: for `a = -1000` the magnitude is
`10⁻⁵⁰` and its enclosure is `[0, 10⁻²⁴]`. These are observations about the default precision, not
theorems.

`dbMagnitude` keeps one guard: the Taylor upper bound needs `u ≤ 1`, and if the rounded upper bound
on `u` exceeds `1` it uses `10^n ≤ 10^{a/20} ≤ 10^{n+1}` instead. Since `u < 0.58`, only very
coarse precisions can reach it; it keeps `dbMagnitude_mem` free of a precision hypothesis.

## Main definitions

* `Cslib.Electrical.Precision`: Taylor terms and rounding grid.
* `Cslib.Electrical.RatDisk`: a disk with Gaussian-rational center and rational radius.
* `Cslib.Electrical.angleDisk`, `Cslib.Electrical.dbMagnitude` (a
  `Cslib.Electrical.RatInterval`), `Cslib.Electrical.maDisk`, `Cslib.Electrical.dbDisk`.

## Main results

* `Cslib.Electrical.angleDisk_contains`, with `Cslib.Electrical.abs_cos_sub_le` and
  `Cslib.Electrical.abs_sin_sub_le`.
* `Cslib.Electrical.abs_log_ten_sub_le`.
* `Cslib.Electrical.dbMagnitude_mem`.
* `Cslib.Electrical.maDisk_contains`, `Cslib.Electrical.dbDisk_contains`.

## References

The data formats are those of [IBIS Open Forum, *Touchstone File Format Specification*, Version
2.0, 2009][IBIS2009], which defines version 1.0 too: all angles are in degrees (p. 4, rule 5, and
p. 6), the option-line format `DB` is decibel-angle with decibel `= 20 log₁₀ |magnitude|` and `MA`
is magnitude-angle (p. 6), and the network data are pairs in that format (p. 14). The meanings
above are the ones `Cslib.Electrical.Touchstone.Format.value` gives these formats. The
enclosures are original; the analytic inputs are Mathlib's `Complex.exp_bound`,
`Real.exp_bound'`, `Real.sum_le_exp_of_nonneg`, `Real.abs_log_sub_add_sum_range_le` and
`Real.pi_gt_d20` / `Real.pi_lt_d20`.
-/

public section

open Complex Finset
open Cslib.LinearAlgebra (toComplex toComplex_apply)

namespace Cslib.Electrical

local notation "ℚi" => QuadraticAlgebra ℚ (-1) 0

/-! ### Precision and rounding -/

/-- The precision of an enclosure: the number of Taylor (and logarithm-series) terms, and the
grid `1 / scale` to which intermediate results are rounded outward. -/
structure Precision where
  /-- Number of series terms. -/
  terms : ℕ
  /-- Intermediate results are rounded to multiples of `1 / scale`. -/
  scale : ℕ
  terms_pos : 0 < terms := by decide
  scale_pos : 0 < scale := by decide

/-- The default precision: 20 terms and the grid `10⁻²⁴`. Its angle disks have radius about
`10⁻²⁰`, set by the 20 decimals of `π` in Mathlib; see the module docstring for magnitudes near the
grid. -/
@[expose] def Precision.default : Precision := ⟨20, 10 ^ 24, by decide, by decide⟩

private theorem scale_pos' (p : Precision) : (0 : ℚ) < p.scale := Nat.cast_pos.mpr p.scale_pos

private theorem sub_roundDown_le {d : ℕ} (hd : 0 < d) (q : ℚ) :
    q - Rat.roundDown d q ≤ 1 / d := by
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have h := Int.lt_floor_add_one (q * d)
  rw [Rat.roundDown, show q - (⌊q * d⌋ : ℚ) / d = (q * d - ⌊q * d⌋) / d by field_simp]
  exact div_le_div_of_nonneg_right (by linarith) hd'.le

private theorem roundDown_nonneg {d : ℕ} {q : ℚ} (hq : 0 ≤ q) : 0 ≤ Rat.roundDown d q := by
  unfold Rat.roundDown
  have : (0 : ℤ) ≤ ⌊q * d⌋ := Int.floor_nonneg.2 (mul_nonneg hq (Nat.cast_nonneg _))
  positivity

/-! ### Disks -/

/-- A disk in `ℂ` with a Gaussian-rational center and a rational radius. -/
structure RatDisk where
  /-- The center. -/
  center : ℚi
  /-- The radius. -/
  radius : ℚ

@[expose] section

deriving instance DecidableEq for RatDisk

end

/-- `E` contains `z`: `‖z - c‖ ≤ r`. -/
def RatDisk.Contains (E : RatDisk) (z : ℂ) : Prop :=
  ‖z - toComplex E.center‖ ≤ E.radius

/-- Characterization of `RatDisk.Contains`. -/
theorem RatDisk.contains_iff {E : RatDisk} {z : ℂ} :
    E.Contains z ↔ ‖z - toComplex E.center‖ ≤ E.radius :=
  Iff.rfl

/-- A disk is a nonnegative radius once it contains a point. -/
theorem RatDisk.Contains.radius_nonneg {E : RatDisk} {z : ℂ} (h : E.Contains z) :
    (0 : ℝ) ≤ E.radius :=
  (norm_nonneg _).trans h

/-- Both parts of `z` rounded down to the grid `1 / d`. -/
@[expose] def roundGauss (d : ℕ) (z : ℚi) : ℚi := ⟨Rat.roundDown d z.re, Rat.roundDown d z.im⟩

private theorem norm_sub_roundGauss_le {d : ℕ} (hd : 0 < d) (z : ℚi) :
    ‖toComplex z - toComplex (roundGauss d z)‖ ≤ ((2 / d : ℚ) : ℝ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := Rat.roundDown_le (Nat.cast_pos.mpr hd) z.re
  have h2 := sub_roundDown_le hd z.re
  have h3 := Rat.roundDown_le (Nat.cast_pos.mpr hd) z.im
  have h4 := sub_roundDown_le hd z.im
  simp only [toComplex_apply, roundGauss, sub_re, sub_im, add_re, add_im, mul_re, mul_im,
    ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  rw [abs_of_nonneg (by cast_linarith only [h1]), abs_of_nonneg (by cast_linarith only [h3])]
  have e : ((2 / d : ℚ) : ℝ) = 1 / d + 1 / d := by push_cast; ring
  cast_linarith only [h2, h4, e]

/-! ### Exponential partial sums -/

/-- The Taylor sum `Σ_{m < n} z^m / m!`, in any `ℚ`-algebra. -/
@[expose] def expSum {A : Type*} [Ring A] [Algebra ℚ A] (z : A) : ℕ → A
  | 0 => 0
  | m + 1 => expSum z m + ((m.factorial : ℚ)⁻¹) • z ^ m

private theorem map_expSum {A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (z : A) (n : ℕ) : f (expSum z n) = expSum (f z) n := by
  induction n with
  | zero => simp [expSum]
  | succ m ih => simp [expSum, ih, map_add, map_smul, map_pow]

private theorem expSum_eq {K : Type*} [Field K] [CharZero K] (z : K) (n : ℕ) :
    expSum z n = ∑ m ∈ range n, z ^ m / m.factorial := by
  induction n with
  | zero => simp [expSum]
  | succ m ih =>
    rw [expSum, ih, sum_range_succ, Rat.smul_def]
    push_cast
    ring

private theorem cast_expSum (q : ℚ) (n : ℕ) :
    ((expSum q n : ℚ) : ℝ) = ∑ m ∈ range n, (q : ℝ) ^ m / m.factorial := by
  rw [← expSum_eq]
  have h := map_expSum (Algebra.ofId ℚ ℝ) q n
  simpa using h

/-! ### `π` -/

/-- Mathlib's 20-decimal lower bound on `π`. -/
@[expose] def piLo : ℚ := 314159265358979323846 / 10 ^ 20

private theorem piLo_lt_pi : (piLo : ℝ) < Real.pi := by
  have h := Real.pi_gt_d20
  rw [piLo]
  push_cast
  norm_num at h ⊢
  linarith

private theorem pi_lt_piLo_add : Real.pi < piLo + 1 / 10 ^ 20 := by
  have h := Real.pi_lt_d20
  rw [piLo]
  push_cast
  norm_num at h ⊢
  linarith

/-! ### The angle -/

private theorem toComplex_unit : toComplex (⟨0, 1⟩ : ℚi) = I := by
  simp [toComplex_apply]

/-- The radius of `angleDisk` before outward rounding: the Taylor remainder at `t`, the error of
`π₀` scaled by the reduced angle `r`, and the rounding of `t`. -/
@[expose] def angleRadius (p : Precision) (r t : ℚ) : ℚ :=
  |t| ^ p.terms * (p.terms + 1) / (p.terms.factorial * p.terms) + |r| / (180 * 10 ^ 20) +
    1 / p.scale

/-- **The angle disk** of `b` degrees: a disk containing `e^{i b π / 180}`. With `b = r + 90 k`
and `|r| ≤ 45`, its center is `i^(k mod 4)` times the Taylor sum at `t`, the angle `r π₀ / 180`
rounded down, and the center is rounded down too. -/
@[expose] def angleDisk (p : Precision) (b : ℚ) : RatDisk :=
  let k : ℤ := round (b / 90)
  let r : ℚ := b - 90 * k
  let t : ℚ := Rat.roundDown p.scale (r * piLo / 180)
  ⟨roundGauss p.scale ((⟨0, 1⟩ : ℚi) ^ (k % 4).toNat * expSum (⟨0, t⟩ : ℚi) p.terms),
    Rat.roundUp p.scale (angleRadius p r t) + 2 / p.scale⟩

/-- `e^{iθ} = e^{iθ_r} i^(k mod 4)` for `θ = (r + 90 k) π / 180`. -/
private theorem exp_angle_eq (b : ℚ) (k : ℤ) :
    cexp ((((b : ℝ) * Real.pi / 180 : ℝ)) * I) =
      cexp (((((b - 90 * k : ℚ) : ℝ) * Real.pi / 180 : ℝ)) * I) * I ^ (k % 4).toNat := by
  have e : ((((b : ℝ) * Real.pi / 180 : ℝ)) : ℂ) * I =
      (((((b - 90 * k : ℚ) : ℝ) * Real.pi / 180 : ℝ)) : ℂ) * I +
        (k : ℂ) * ((Real.pi : ℂ) / 2 * I) := by
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_intCast_mul, Complex.exp_pi_div_two_mul_I]
  congr 1
  rw [Complex.I_zpow_eq_zpow_mod, ← zpow_natCast,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]

/-- **The reduced angle stays in the Taylor range**: `|r| ≤ 45` for `r = b - 90 round (b / 90)`
(`abs_sub_round`), so `|r π₀ / 180| < 1`, and rounding down keeps it in `[-1, 1]`. -/
private theorem abs_angleArg_le_one (p : Precision) (b : ℚ) :
    |Rat.roundDown p.scale ((b - 90 * round (b / 90)) * piLo / 180)| ≤ 1 := by
  have hd := scale_pos' p
  set r : ℚ := b - 90 * round (b / 90) with hr_def
  have hr : |r| ≤ 45 := by
    have h := abs_sub_round (b / 90)
    have e : r = 90 * (b / 90 - round (b / 90)) := by rw [hr_def]; ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 90)]
    linarith
  have hq : |r * piLo / 180| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num [piLo] : (0 : ℚ) < piLo),
      abs_of_pos (by norm_num : (0 : ℚ) < 180), div_le_one (by norm_num)]
    have : piLo ≤ 4 := by norm_num [piLo]
    nlinarith [abs_nonneg r]
  rw [abs_le] at hq ⊢
  refine ⟨?_, (Rat.roundDown_le hd _).trans hq.2⟩
  have hf : ((-(p.scale : ℤ) : ℤ) : ℚ) ≤ r * piLo / 180 * p.scale := by
    cast_linarith only [mul_le_mul_of_nonneg_right hq.1 hd.le]
  rw [Rat.roundDown, le_div_iff₀ hd]
  cast_linarith only [Int.le_floor.2 hf]

/-- The Taylor remainder of `e^{it}` for `|t| ≤ 1` (Mathlib's `Complex.exp_bound`). -/
private theorem norm_exp_sub_sum_le {t : ℝ} (ht : |t| ≤ 1) {N : ℕ} (hN : 0 < N) :
    ‖cexp ((t : ℂ) * I) - ∑ m ∈ range N, ((t : ℂ) * I) ^ m / m.factorial‖ ≤
      |t| ^ N * ((N.succ : ℝ) * (N.factorial * N : ℝ)⁻¹) := by
  have hx : ‖(t : ℂ) * I‖ = |t| := by simp
  have := Complex.exp_bound (by rw [hx]; exact ht : ‖(t : ℂ) * I‖ ≤ 1) hN
  rwa [hx] at this

/-- Replacing `π` by `π₀` and rounding down to the grid `1 / d`:
`|r π / 180 - t| ≤ |r| / (180 · 10²⁰) + 1 / d`. -/
private theorem abs_angle_sub_le {d : ℕ} (hd : 0 < d) (r : ℚ) :
    |(r : ℝ) * Real.pi / 180 - (Rat.roundDown d (r * piLo / 180) : ℚ)| ≤
      |(r : ℝ)| / (180 * 10 ^ 20) + 1 / d := by
  set t := Rat.roundDown d (r * piLo / 180)
  have hpi1 := piLo_lt_pi
  have hpi2 := pi_lt_piLo_add
  have h1 : (t : ℝ) ≤ (r : ℝ) * piLo / 180 := by
    exact_mod_cast Rat.roundDown_le (Nat.cast_pos.mpr hd) _
  have h2 : (r : ℝ) * piLo / 180 - t ≤ 1 / d := by
    cast_linarith only [sub_roundDown_le hd (r * piLo / 180)]
  have e : (r : ℝ) * Real.pi / 180 - t =
      (r : ℝ) * (Real.pi - piLo) / 180 + ((r : ℝ) * piLo / 180 - t) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h3 : |(r : ℝ) * (Real.pi - piLo) / 180| ≤ |(r : ℝ)| / (180 * 10 ^ 20) := by
    rw [abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < Real.pi - piLo),
      abs_of_pos (by norm_num : (0 : ℝ) < 180), div_le_div_iff₀ (by norm_num) (by norm_num)]
    have : |(r : ℝ)| * (Real.pi - piLo) ≤ |(r : ℝ)| * (1 / 10 ^ 20) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    nlinarith [abs_nonneg (r : ℝ)]
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (r : ℝ) * piLo / 180 - t)]
  linarith

/-- **The angle disk contains `e^{i b π / 180}`.** -/
theorem angleDisk_contains (p : Precision) (b : ℚ) :
    (angleDisk p b).Contains (cexp ((((b : ℝ) * Real.pi / 180 : ℝ)) * I)) := by
  have ht := abs_angleArg_le_one p b
  unfold angleDisk RatDisk.Contains
  dsimp only
  rw [exp_angle_eq b (round (b / 90))]
  set k : ℤ := round (b / 90)
  set r : ℚ := b - 90 * k
  set t : ℚ := Rat.roundDown p.scale (r * piLo / 180)
  have hd := p.scale_pos
  set θ : ℝ := (r : ℝ) * Real.pi / 180
  set q := (k % 4).toNat
  set c : ℚi := (⟨0, 1⟩ : ℚi) ^ q * expSum (⟨0, t⟩ : ℚi) p.terms with hc
  have hcC : toComplex c = I ^ q * ∑ m ∈ range p.terms, (((t : ℝ) : ℂ) * I) ^ m / m.factorial := by
    rw [hc, map_mul, map_pow, toComplex_unit, map_expSum, expSum_eq]
    congr 3
    simp [toComplex_apply]
  have hT := norm_exp_sub_sum_le (t := (t : ℝ)) (by exact_mod_cast ht) p.terms_pos
  have hshift := (Complex.norm_exp_ofReal_mul_I_sub_le θ t).trans (abs_angle_sub_le hd r)
  have hmain : ‖cexp ((θ : ℂ) * I) * I ^ q - toComplex c‖ ≤ (angleRadius p r t : ℝ) := by
    rw [hcC, mul_comm (I ^ q), ← sub_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (cexp (((t : ℝ) : ℂ) * I)) _).trans
      ((add_le_add hshift hT).trans (le_of_eq ?_))
    simp only [angleRadius, Nat.succ_eq_add_one]
    push_cast
    field_simp
    ring
  have hround := norm_sub_roundGauss_le hd c
  calc ‖cexp ((θ : ℂ) * I) * I ^ q - toComplex (roundGauss p.scale c)‖
      ≤ ‖cexp ((θ : ℂ) * I) * I ^ q - toComplex c‖ +
        ‖toComplex c - toComplex (roundGauss p.scale c)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ((Rat.roundUp p.scale (angleRadius p r t) + 2 / p.scale : ℚ) : ℝ) := by
      cast_linarith only [hmain, hround, Rat.le_roundUp (scale_pos' p) (angleRadius p r t)]

/-- **Cosine of `b` degrees**: within the radius of the real part of the angle disk's center. -/
theorem abs_cos_sub_le (p : Precision) (b : ℚ) :
    |Real.cos (b * Real.pi / 180) - (angleDisk p b).center.re| ≤ (angleDisk p b).radius := by
  have h := angleDisk_contains p b
  refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans h)
  rw [sub_re, Complex.exp_ofReal_mul_I_re]
  simp [toComplex_apply]

/-- **Sine of `b` degrees**: within the radius of the imaginary part of the angle disk's
center. -/
theorem abs_sin_sub_le (p : Precision) (b : ℚ) :
    |Real.sin (b * Real.pi / 180) - (angleDisk p b).center.im| ≤ (angleDisk p b).radius := by
  have h := angleDisk_contains p b
  refine le_trans (le_of_eq ?_) ((Complex.abs_im_le_norm _).trans h)
  rw [sub_im, Complex.exp_ofReal_mul_I_im]
  simp [toComplex_apply]

/-! ### `log 10` -/

/-- The series `Σ_{i < n} x^(i+1) / (i+1)`, which approximates `-log (1 - x)` for `|x| < 1`. -/
@[expose] def logSeries (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => logSeries x n + x ^ (n + 1) / (n + 1)

private theorem cast_logSeries (x : ℚ) (n : ℕ) :
    ((logSeries x n : ℚ) : ℝ) = ∑ i ∈ range n, (x : ℝ) ^ (i + 1) / (i + 1) := by
  induction n with
  | zero => simp [logSeries]
  | succ m ih =>
    rw [logSeries, sum_range_succ, ← ih]
    push_cast
    ring

/-- `|-log (1 - x) - logSeries x n| ≤ x^(n+1) / (1 - x)` for `0 ≤ x < 1`. -/
private theorem abs_neg_log_sub_logSeries {x : ℚ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    |-Real.log (1 - x) - logSeries x n| ≤ (x : ℝ) ^ (n + 1) / (1 - x) := by
  have hx : |(x : ℝ)| < 1 := by
    rw [abs_of_nonneg (by exact_mod_cast h0)]
    exact_mod_cast h1
  have h := Real.abs_log_sub_add_sum_range_le hx n
  rw [abs_of_nonneg (by exact_mod_cast h0 : (0 : ℝ) ≤ x)] at h
  rw [cast_logSeries, ← abs_neg]
  convert h using 2
  ring

/-- The approximation `23 s(1/16) + 17 s(1/25) + 10 s(1/81)` of `log 10`, where
`s(x) = logSeries x n` approximates `-log (1 - x)`. -/
@[expose] def log10Mid (n : ℕ) : ℚ :=
  23 * logSeries (1 / 16) n + 17 * logSeries (1 / 25) n + 10 * logSeries (1 / 81) n

/-- The error bound of `log10Mid n`. -/
@[expose] def log10Err (n : ℕ) : ℚ :=
  23 * (1 / 16) ^ (n + 1) / (15 / 16) + 17 * (1 / 25) ^ (n + 1) / (24 / 25) +
    10 * (1 / 81) ^ (n + 1) / (80 / 81)

/-- **`log 10` enclosure**: `|log 10 - log10Mid n| ≤ log10Err n`, from
`10 = (16/15)^23 (25/24)^17 (81/80)^10`. -/
theorem abs_log_ten_sub_le (n : ℕ) : |Real.log 10 - log10Mid n| ≤ log10Err n := by
  have hid : Real.log 10 = 23 * -Real.log (1 - (1 / 16 : ℚ)) + 17 * -Real.log (1 - (1 / 25 : ℚ)) +
      10 * -Real.log (1 - (1 / 81 : ℚ)) := by
    have e : (10 : ℝ) = ((((1 - (1 / 16 : ℚ) : ℚ) : ℝ) ^ 23)⁻¹ *
        (((1 - (1 / 25 : ℚ) : ℚ) : ℝ) ^ 17)⁻¹) * (((1 - (1 / 81 : ℚ) : ℚ) : ℝ) ^ 10)⁻¹ := by
      norm_num
    real_log [e]
  have h1 := abs_neg_log_sub_logSeries (x := 1 / 16) (by norm_num) (by norm_num) n
  have h2 := abs_neg_log_sub_logSeries (x := 1 / 25) (by norm_num) (by norm_num) n
  have h3 := abs_neg_log_sub_logSeries (x := 1 / 81) (by norm_num) (by norm_num) n
  rw [hid, log10Mid, log10Err]
  push_cast at h1 h2 h3 ⊢
  have e1 : (1 : ℝ) - 1 / 16 = 15 / 16 := by norm_num
  have e2 : (1 : ℝ) - 1 / 25 = 24 / 25 := by norm_num
  have e3 : (1 : ℝ) - 1 / 81 = 80 / 81 := by norm_num
  simp only [e1, e2, e3] at h1 h2 h3 ⊢
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-! ### `10^{a/20}` -/

/-- The upper Taylor bound `Σ_{m < N} u^m/m! + u^N (N+1)/(N! N)` on `e^u`, valid for `0 < N` and
`0 ≤ u ≤ 1` (Mathlib's `Real.exp_bound'`). -/
@[expose] def expUpper (N : ℕ) (u : ℚ) : ℚ :=
  expSum u N + u ^ N * (N + 1) / (N.factorial * N)

/-- A closed interval `[lo, hi]` with rational ends. -/
structure RatInterval where
  /-- The lower end. -/
  lo : ℚ
  /-- The upper end. -/
  hi : ℚ

@[expose] section

deriving instance DecidableEq for RatInterval

end

/-- **The magnitude enclosure** of `10^{a/20}`. -/
@[expose] def dbMagnitude (p : Precision) (a : ℚ) : RatInterval :=
  let n : ℤ := ⌊a / 20⌋
  let f : ℚ := a / 20 - n
  let ul : ℚ := max 0 (Rat.roundDown p.scale (f * (log10Mid p.terms - log10Err p.terms) / 4))
  let uh : ℚ := Rat.roundUp p.scale (f * (log10Mid p.terms + log10Err p.terms) / 4)
  if uh ≤ 1 then
    ⟨Rat.roundDown p.scale ((10 : ℚ) ^ n * Rat.roundDown p.scale (expSum ul p.terms) ^ 4),
      Rat.roundUp p.scale ((10 : ℚ) ^ n * Rat.roundUp p.scale (expUpper p.terms uh) ^ 4)⟩
  else ⟨(10 : ℚ) ^ n, (10 : ℚ) ^ (n + 1)⟩

/-- The rounded bounds on `u = f log 10 / 4` used by `dbMagnitude`. -/
private theorem log_ten_quarter_mem {d N : ℕ} (hd : 0 < d) {f : ℚ} (hf0 : 0 ≤ f) :
    ((max 0 (Rat.roundDown d (f * (log10Mid N - log10Err N) / 4)) : ℚ) : ℝ) ≤
        f * Real.log 10 / 4 ∧
      (f : ℝ) * Real.log 10 / 4 ≤ (Rat.roundUp d (f * (log10Mid N + log10Err N) / 4) : ℚ) := by
  have hd' : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  have hL := abs_log_ten_sub_le N
  rw [abs_le] at hL
  have hf0' : (0 : ℝ) ≤ f := by exact_mod_cast hf0
  have hlog : 0 < Real.log 10 := Real.log_pos (by norm_num)
  constructor
  · push_cast
    refine max_le (by positivity) ?_
    cast_linarith only [Rat.roundDown_le hd' (f * (log10Mid N - log10Err N) / 4),
      mul_le_mul_of_nonneg_left (show (log10Mid N : ℝ) - log10Err N ≤ Real.log 10 by linarith) hf0']
  · cast_linarith only [Rat.le_roundUp hd' (f * (log10Mid N + log10Err N) / 4),
      mul_le_mul_of_nonneg_left (show Real.log 10 ≤ (log10Mid N : ℝ) + log10Err N by linarith) hf0']

/-- The lower end of `dbMagnitude`: the Taylor sum at `ul ≤ u` is below `e^u`, and rounding
down, the fourth power and the factor `10^n` keep the order. -/
private theorem lower_le_exp {d N : ℕ} (hd : 0 < d) {n : ℤ} {ul : ℚ} {u : ℝ} (hul0 : 0 ≤ ul)
    (hul : (ul : ℝ) ≤ u) :
    ((Rat.roundDown d ((10 : ℚ) ^ n * Rat.roundDown d (expSum ul N) ^ 4) : ℚ) : ℝ) ≤
      (10 : ℝ) ^ n * Real.exp u ^ 4 := by
  have hd' : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  have hsum0 : (0 : ℚ) ≤ expSum ul N := by
    have h : (0 : ℝ) ≤ ((expSum ul N : ℚ) : ℝ) := by
      rw [cast_expSum]
      have : (0 : ℝ) ≤ ul := by exact_mod_cast hul0
      positivity
    exact_mod_cast h
  have hlo : ((Rat.roundDown d (expSum ul N) : ℚ) : ℝ) ≤ Real.exp u := by
    refine (show ((Rat.roundDown d (expSum ul N) : ℚ) : ℝ) ≤ ((expSum ul N : ℚ) : ℝ) by
      exact_mod_cast Rat.roundDown_le hd' _).trans ?_
    rw [cast_expSum]
    exact (Real.sum_le_exp_of_nonneg (by exact_mod_cast hul0) _).trans (Real.exp_le_exp.2 hul)
  have h4 := pow_le_pow_left₀ (by exact_mod_cast roundDown_nonneg (d := d) hsum0) hlo 4
  have h2 : ((Rat.roundDown d ((10 : ℚ) ^ n * Rat.roundDown d (expSum ul N) ^ 4) : ℚ) : ℝ) ≤
      (10 : ℝ) ^ n * ((Rat.roundDown d (expSum ul N) : ℚ) : ℝ) ^ 4 := by
    have := (Rat.cast_le (K := ℝ)).2
      (Rat.roundDown_le hd' ((10 : ℚ) ^ n * Rat.roundDown d (expSum ul N) ^ 4))
    push_cast at this ⊢
    exact this
  exact h2.trans (mul_le_mul_of_nonneg_left h4 (zpow_pos (by norm_num) _).le)

/-- The upper end of `dbMagnitude`: `e^u ≤ e^{uh} ≤ expUpper N uh` for `u ≤ uh ≤ 1` and `N > 0`,
and rounding up, the fourth power and the factor `10^n` keep the order. -/
private theorem exp_le_upper {d N : ℕ} (hd : 0 < d) (hN : 0 < N) {n : ℤ} {uh : ℚ} {u : ℝ}
    (hu0 : 0 ≤ u) (huh : u ≤ uh) (hu1 : uh ≤ 1) :
    (10 : ℝ) ^ n * Real.exp u ^ 4 ≤
      ((Rat.roundUp d ((10 : ℚ) ^ n * Rat.roundUp d (expUpper N uh) ^ 4) : ℚ) : ℝ) := by
  have hd' : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  have hup : Real.exp u ≤ ((Rat.roundUp d (expUpper N uh) : ℚ) : ℝ) := by
    refine (Real.exp_le_exp.2 huh).trans (le_trans ?_ (show ((expUpper N uh : ℚ) : ℝ) ≤
      ((Rat.roundUp d (expUpper N uh) : ℚ) : ℝ) by exact_mod_cast Rat.le_roundUp hd' _))
    refine (Real.exp_bound' (hu0.trans huh) (by exact_mod_cast hu1) hN).trans (le_of_eq ?_)
    rw [expUpper]
    push_cast
    rw [cast_expSum]
  have h4 := pow_le_pow_left₀ (Real.exp_pos u).le hup 4
  have h2 : (10 : ℝ) ^ n * ((Rat.roundUp d (expUpper N uh) : ℚ) : ℝ) ^ 4 ≤
      ((Rat.roundUp d ((10 : ℚ) ^ n * Rat.roundUp d (expUpper N uh) ^ 4) : ℚ) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2
      (Rat.le_roundUp hd' ((10 : ℚ) ^ n * Rat.roundUp d (expUpper N uh) ^ 4))
    push_cast at this ⊢
    exact this
  exact (mul_le_mul_of_nonneg_left h4 (zpow_pos (by norm_num) _).le).trans h2

/-- **`10^{a/20}` lies in its magnitude enclosure.** With `a / 20 = n + f`,
`10^{a/20} = 10^n (e^u)^4` for `u = f log 10 / 4`; the ends are `lower_le_exp` and
`exp_le_upper`, or `10^n ≤ 10^{a/20} ≤ 10^{n+1}` under the guard. -/
theorem dbMagnitude_mem (p : Precision) (a : ℚ) :
    ((dbMagnitude p a).lo : ℝ) ≤ (10 : ℝ) ^ ((a : ℝ) / 20) ∧
      (10 : ℝ) ^ ((a : ℝ) / 20) ≤ (dbMagnitude p a).hi := by
  unfold dbMagnitude
  dsimp only
  set n : ℤ := ⌊a / 20⌋
  set f : ℚ := a / 20 - n with hf_def
  have hf0 : (0 : ℚ) ≤ f := sub_nonneg.2 (Int.floor_le _)
  have hf1 : f < 1 := by
    have := Int.lt_floor_add_one (a / 20)
    rw [hf_def]
    linarith
  have hsplit : (10 : ℝ) ^ ((a : ℝ) / 20) = (10 : ℝ) ^ n * (10 : ℝ) ^ (f : ℝ) := by
    rw [hf_def]; real_log
  have h10n : (0 : ℝ) < (10 : ℝ) ^ n := zpow_pos (by norm_num) _
  have hf0' : (0 : ℝ) ≤ f := by exact_mod_cast hf0
  rw [hsplit]
  split_ifs with hu
  · dsimp only
    have hexp : (10 : ℝ) ^ (f : ℝ) = Real.exp (f * Real.log 10 / 4) ^ 4 := by real_log
    obtain ⟨hul, huh⟩ := log_ten_quarter_mem (N := p.terms) p.scale_pos hf0
    have hu0 : (0 : ℝ) ≤ f * Real.log 10 / 4 := by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 10)
      positivity
    rw [hexp]
    exact ⟨lower_le_exp p.scale_pos (le_max_left _ _) hul,
      exp_le_upper p.scale_pos p.terms_pos hu0 huh hu⟩
  · -- the guard: `1 ≤ 10^f ≤ 10`
    dsimp only
    have hf1' : (f : ℝ) ≤ 1 := by exact_mod_cast hf1.le
    have hlo : (1 : ℝ) ≤ (10 : ℝ) ^ (f : ℝ) := Real.one_le_rpow (by norm_num) hf0'
    have hhi : (10 : ℝ) ^ (f : ℝ) ≤ 10 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10) hf1'
    push_cast
    constructor
    · nlinarith
    · rw [zpow_add_one₀ (by norm_num)]
      nlinarith

/-! ### Entries -/

/-- **The `MA` disk** of magnitude `a` and angle `b` degrees. -/
@[expose] def maDisk (p : Precision) (a b : ℚ) : RatDisk :=
  ⟨a • (angleDisk p b).center, |a| * (angleDisk p b).radius⟩

/-- **The `MA` disk contains `a e^{i b π / 180}`.** -/
theorem maDisk_contains (p : Precision) (a b : ℚ) :
    (maDisk p a b).Contains ((a : ℂ) * cexp ((((b : ℝ) * Real.pi / 180 : ℝ)) * I)) := by
  have h := angleDisk_contains p b
  unfold RatDisk.Contains at h ⊢
  rw [maDisk, map_smul, Rat.smul_def, ← mul_sub, norm_mul, Complex.norm_ratCast, Rat.cast_mul,
    Rat.cast_abs]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- **The `DB` disk** of `a` dB and angle `b` degrees. -/
@[expose] def dbDisk (p : Precision) (a b : ℚ) : RatDisk :=
  let m := dbMagnitude p a
  ⟨((m.lo + m.hi) / 2) • (angleDisk p b).center,
    (m.hi - m.lo) / 2 + |(m.lo + m.hi) / 2| * (angleDisk p b).radius⟩

/-- **The `DB` disk contains `10^{a/20} e^{i b π / 180}`.** -/
theorem dbDisk_contains (p : Precision) (a b : ℚ) :
    (dbDisk p a b).Contains
      ((((10 : ℝ) ^ ((a : ℝ) / 20) : ℝ) : ℂ) * cexp ((((b : ℝ) * Real.pi / 180 : ℝ)) * I)) := by
  have h := angleDisk_contains p b
  have hm := dbMagnitude_mem p a
  unfold RatDisk.Contains at h ⊢
  set e := cexp ((((b : ℝ) * Real.pi / 180 : ℝ)) * I)
  set c := toComplex (angleDisk p b).center
  set lo := (dbMagnitude p a).lo
  set hi := (dbMagnitude p a).hi
  set M : ℝ := (10 : ℝ) ^ ((a : ℝ) / 20)
  have he : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  simp only [dbDisk]
  rw [map_smul, Rat.smul_def]
  have e1 : (M : ℂ) * e - (((lo + hi) / 2 : ℚ) : ℂ) * c =
      ((M - ((lo + hi) / 2 : ℚ) : ℝ) : ℂ) * e + (((lo + hi) / 2 : ℚ) : ℂ) * (e - c) := by
    push_cast
    ring
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ratCast]
  have h1 : |M - ((lo + hi) / 2 : ℚ)| ≤ (((hi - lo) / 2 : ℚ) : ℝ) := by
    rw [abs_le]
    constructor <;> cast_linarith only [hm.1, hm.2]
  have h2 : (|((lo + hi) / 2 : ℚ)| : ℝ) * ‖e - c‖ ≤
      (|((lo + hi) / 2 : ℚ)| : ℝ) * (angleDisk p b).radius :=
    mul_le_mul_of_nonneg_left h (abs_nonneg _)
  cast_linarith only [h1, h2]

end Cslib.Electrical
