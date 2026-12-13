/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.EReal.Operations

/-!
# Standard Csiszár `f`-divergence boundary limits and perspective duality

Defines standard Csiszár `f`-divergence generators (`IsStdFDivGen`: convex on `(0, ∞)` with
`f 1 = 0`) and their canonical `EReal`-valued boundary limits `fDivZeroLim f = lim_{t → 0⁺} f(t)`
and `fDivRecSlope f = lim_{t → ∞} f(t) / t`, establishing affine-shift formulas, non-bottom
bounds, and perspective duality `f*(t) = t · f(1 / t)` [PolyanskiyWu2025, §7.1;
SasonVerdu2016, §II-B].

## Main definitions

* `Cslib.Probability.PMF.fDivZeroLim`: canonical right limit `f(0⁺) = lim_{t → 0⁺} f(t)` in `EReal`.
* `Cslib.Probability.PMF.fDivRecSlope`: canonical asymptotic slope `f'(∞) = lim_{t → ∞} f(t) / t`.
* `Cslib.Probability.PMF.IsStdFDivGen`: convex on `(0, ∞)` with `f 1 = 0`.

## Main results

* `Cslib.Probability.PMF.IsStdFDivGen.add_linear`, `Cslib.Probability.PMF.IsStdFDivGen.perspective`,
  `Cslib.Probability.PMF.fDivZeroLim_add_linear`, `Cslib.Probability.PMF.fDivRecSlope_add_linear`,
  `Cslib.Probability.PMF.fDivZeroLim_perspective`, `Cslib.Probability.PMF.fDivZeroLim_ne_bot`,
  `Cslib.Probability.PMF.fDivRecSlope_ne_bot`.
-/

public section

namespace Cslib.Probability.PMF

/-- Canonical right limit `f(0⁺) = lim_{t → 0⁺} f(t) ∈ (-∞, +∞]` of a convex generator `f` on
`(0, ∞)`, defined via the supremum of reversed secant slopes `(f t - f 1) / (1 - t)` on `(0, 1)`
[PolyanskiyWu2025, §7.1, Definition 7.1, Remark 7.1; SasonVerdu2016, §II-B, Definition 3,
eq. (33)]. -/
@[expose] noncomputable def fDivZeroLim (f : ℝ → ℝ) : EReal :=
  (f 1 : EReal) + ⨆ t : Set.Ioo (0 : ℝ) 1, (((f t - f 1) / (1 - t) : ℝ) : EReal)

/-- Canonical asymptotic slope `f'(∞) = lim_{t → ∞} f(t) / t ∈ (-∞, +∞]` of a convex generator
`f` on `(0, ∞)`, defined as the supremum of secant slopes `(f t - f 1) / (t - 1)` for `t > 1`
[PolyanskiyWu2025, §7.1, Definition 7.1, eq. (7.2), Remark 7.1;
SasonVerdu2016, §II-B, eq. (35)]. -/
@[expose] noncomputable def fDivRecSlope (f : ℝ → ℝ) : EReal :=
  ⨆ t : Set.Ioi (1 : ℝ), (((f t - f 1) / (t - 1) : ℝ) : EReal)

/-- Standard admissibility predicate for a Csiszár `f`-divergence generator on `(0, ∞)`
[PolyanskiyWu2025, §7.1, Definition 7.1; SasonVerdu2016, §II-B, Definition 3, Proposition 1]:
`f` is convex on `(0, ∞)` and normalized at `1` (`f 1 = 0`). Neither nonnegativity of `f` nor
finiteness of `f(0⁺)` is assumed. -/
structure IsStdFDivGen (f : ℝ → ℝ) : Prop where
  convexOn : ConvexOn ℝ (Set.Ioi 0) f
  map_one : f 1 = 0

private theorem ereal_iSup_add_coe {α : Type*} (g : α → ℝ) (c : ℝ) :
    (⨆ a : α, ((g a + c : ℝ) : EReal)) = (⨆ a : α, (g a : EReal)) + (c : EReal) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun a => ?_
    rw [EReal.coe_add]
    exact add_le_add_left (le_iSup (fun b => (g b : EReal)) a) (c : EReal)
  · have hle : (⨆ a : α, (g a : EReal)) ≤ (⨆ a : α, ((g a + c : ℝ) : EReal)) - (c : EReal) := by
      refine iSup_le fun a => ?_
      have ha : (g a : EReal) = ((g a + c : ℝ) : EReal) - (c : EReal) := by
        rw [EReal.coe_add, EReal.add_sub_cancel_right]
      rw [ha]
      exact EReal.sub_le_sub (le_iSup (fun b => ((g b + c : ℝ) : EReal)) a) le_rfl
    have hadd := add_le_add_left hle (c : EReal)
    rwa [EReal.sub_add_cancel] at hadd

/-- Affine-shift transformation of `IsStdFDivGen`: adding `c * (t - 1)` preserves convexity on
`(0, ∞)` and normalization at `1`. -/
theorem IsStdFDivGen.add_linear {f : ℝ → ℝ} (hf : IsStdFDivGen f) (c : ℝ) :
    IsStdFDivGen (fun t => f t + c * (t - 1)) where
  convexOn := by
    refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
    have hcv := hf.convexOn.2 hx hy ha hb hab
    simp only [smul_eq_mul] at hcv ⊢
    have hlin : a * (c * (x - 1)) + b * (c * (y - 1)) = c * (a * x + b * y - 1) := by
      linear_combination -c * hab
    linarith
  map_one := by simp [hf.map_one]

/-- Perspective-dual transformation of `IsStdFDivGen` [PolyanskiyWu2025, §7.1, Remark 7.3;
SasonVerdu2016, §II-B, eq. (34)]: `f*(t) = t * f(1 / t)` is convex on `(0, ∞)` with `f*(1) = 0`. -/
theorem IsStdFDivGen.perspective {f : ℝ → ℝ} (hf : IsStdFDivGen f) :
    IsStdFDivGen (fun t => t * f (1 / t)) where
  convexOn := by
    refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
    have hx0 : 0 < x := hx
    have hy0 : 0 < y := hy
    have hz : 0 < a * x + b * y := by
      rcases ha.eq_or_lt with rfl | ha'
      · simp only [zero_mul, zero_add] at hab ⊢
        rw [hab, one_mul]
        exact hy0
      · nlinarith [mul_nonneg hb hy0.le]
    have hcomb : (a * x / (a * x + b * y)) * (1 / x) + (b * y / (a * x + b * y)) * (1 / y) =
        1 / (a * x + b * y) := by
      have h1 : a * x / (a * x + b * y) * (1 / x) = a / (a * x + b * y) := by
        field_simp [hx0.ne', hz.ne']
      have h2 : b * y / (a * x + b * y) * (1 / y) = b / (a * x + b * y) := by
        field_simp [hy0.ne', hz.ne']
      rw [h1, h2, ← add_div, hab]
    have hcv := hf.convexOn.2 (Set.mem_Ioi.mpr (one_div_pos.mpr hx0))
      (Set.mem_Ioi.mpr (one_div_pos.mpr hy0))
      (div_nonneg (mul_nonneg ha hx0.le) hz.le)
      (div_nonneg (mul_nonneg hb hy0.le) hz.le)
      (by rw [← add_div, div_self hz.ne'])
    simp only [smul_eq_mul, hcomb] at hcv ⊢
    have hmul := mul_le_mul_of_nonneg_left hcv hz.le
    have hrhs : (a * x + b * y) *
        (a * x / (a * x + b * y) * f (1 / x) + b * y / (a * x + b * y) * f (1 / y)) =
        a * (x * f (1 / x)) + b * (y * f (1 / y)) := by
      field_simp [hz.ne']
    linarith
  map_one := by simp [hf.map_one]

/-- Right limit at `0⁺` under an affine shift `f(t) + c(t - 1)` shifts by `-c`. -/
theorem fDivZeroLim_add_linear (f : ℝ → ℝ) (c : ℝ) :
    fDivZeroLim (fun t => f t + c * (t - 1)) = fDivZeroLim f - (c : EReal) := by
  have hpt (t : Set.Ioo (0 : ℝ) 1) :
      (f t.val + c * (t.val - 1) - f 1) / (1 - t.val) = (f t.val - f 1) / (1 - t.val) + (-c) := by
    field_simp [(sub_pos.mpr t.property.2).ne']
    ring
  simp only [fDivZeroLim, sub_self, mul_zero, add_zero, hpt, ereal_iSup_add_coe]
  rw [← add_assoc, EReal.coe_neg, ← sub_eq_add_neg]

/-- Asymptotic slope under an affine shift `f(t) + c(t - 1)` shifts by `+c`. -/
theorem fDivRecSlope_add_linear (f : ℝ → ℝ) (c : ℝ) :
    fDivRecSlope (fun t => f t + c * (t - 1)) = fDivRecSlope f + (c : EReal) := by
  have hpt (t : Set.Ioi (1 : ℝ)) :
      (f t.val + c * (t.val - 1) - f 1) / (t.val - 1) = (f t.val - f 1) / (t.val - 1) + c := by
    field_simp [(sub_pos.mpr t.property).ne']
    ring
  simp only [fDivRecSlope, sub_self, mul_zero, add_zero, hpt, ereal_iSup_add_coe]

/-- The right limit at `0⁺` of the perspective dual `f*(t) = t * f(1 / t)` equals `fDivRecSlope f`
[SasonVerdu2016, §II-B, eq. (35)]. -/
theorem fDivZeroLim_perspective {f : ℝ → ℝ} (hf : IsStdFDivGen f) :
    fDivZeroLim (fun t => t * f (1 / t)) = fDivRecSlope f := by
  rw [fDivZeroLim, fDivRecSlope]
  simp only [div_one, one_mul, hf.map_one, EReal.coe_zero, zero_add, sub_zero]
  refine le_antisymm (iSup_le fun t => ?_) (iSup_le fun u => ?_)
  · have hu : 1 < 1 / t.val := one_lt_one_div t.property.1 t.property.2
    have heq : t.val * f (1 / t.val) / (1 - t.val) = f (1 / t.val) / (1 / t.val - 1) := by
      field_simp [t.property.1.ne', (sub_pos.mpr t.property.2).ne', (sub_pos.mpr hu).ne']
    rw [heq]
    exact le_iSup (fun v : Set.Ioi (1 : ℝ) => ((f v.val / (v.val - 1) : ℝ) : EReal))
      ⟨1 / t.val, hu⟩
  · have hu1 : 1 < u.val := u.property
    have ht0 : 0 < 1 / u.val := one_div_pos.mpr (zero_lt_one.trans hu1)
    have ht1 : 1 / u.val < 1 := (one_div_lt (zero_lt_one.trans hu1) zero_lt_one).mpr
      (by
        rw [div_one]
        exact hu1)
    have heq : f u.val / (u.val - 1) = (1 / u.val) * f (1 / (1 / u.val)) / (1 - 1 / u.val) := by
      rw [one_div_one_div]
      field_simp [(zero_lt_one.trans hu1).ne', (sub_pos.mpr hu1).ne', (sub_pos.mpr ht1).ne']
    rw [heq]
    exact le_iSup (fun v : Set.Ioo (0 : ℝ) 1 => ((v.val * f (1 / v.val) / (1 - v.val) : ℝ) : EReal))
      ⟨1 / u.val, ht0, ht1⟩

theorem fDivZeroLim_ne_bot (f : ℝ → ℝ) : fDivZeroLim f ≠ ⊥ := by
  have hle : ((f 1 + (f (1 / 2) - f 1) / (1 - 1 / 2) : ℝ) : EReal) ≤ fDivZeroLim f := by
    rw [EReal.coe_add, fDivZeroLim]
    exact add_le_add_right
      (le_iSup (fun t : Set.Ioo (0 : ℝ) 1 => (((f t.val - f 1) / (1 - t.val) : ℝ) : EReal))
        ⟨1 / 2, by norm_num, by norm_num⟩) (f 1 : EReal)
  intro hbot
  rw [hbot] at hle
  exact not_le.mpr (EReal.bot_lt_coe _) hle

theorem fDivRecSlope_ne_bot (f : ℝ → ℝ) : fDivRecSlope f ≠ ⊥ := by
  have hle : (((f 2 - f 1) / (2 - 1) : ℝ) : EReal) ≤ fDivRecSlope f :=
    le_iSup (fun t : Set.Ioi (1 : ℝ) => (((f t.val - f 1) / (t.val - 1) : ℝ) : EReal))
      ⟨2, one_lt_two⟩
  intro hbot
  rw [hbot] at hle
  exact not_le.mpr (EReal.bot_lt_coe _) hle

end Cslib.Probability.PMF
