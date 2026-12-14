/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.ENNReal.Real

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Bernoulli `VSTAT` Tolerance

Provides the shared Bernoulli-variance `VSTAT` tolerance `vstatTol` (valued in `ℝ≥0∞`, with `⊤`
for nonpositive sample budgets) and scalar algebra lemmas used across
`CslibFrontier.MachineLearning.StatisticalQuery.VStat.Defs`,
`CslibFrontier.MachineLearning.StatisticalQuery.VStat.BadSet`, and
`CslibFrontier.MachineLearning.StatisticalQuery.Distributional.MVStat`.

## Main definitions

* `Cslib.MachineLearning.StatisticalQuery.vstatTol`: Bernoulli-variance `VSTAT(t)` tolerance
  $\max\{1/t, \sqrt{p(1 - p)/t}\}$ in `ℝ≥0∞` for $t > 0$, and `⊤` for $t \le 0$.

## Main results

* `Cslib.MachineLearning.StatisticalQuery.vstatTol_of_pos`, `.vstatTol_of_nonpos`,
  `Cslib.MachineLearning.StatisticalQuery.ofReal_le_vstatTol_iff`: evaluation and inequality
  characterizations of `vstatTol`.
* `Cslib.MachineLearning.StatisticalQuery.vstatTol_anti`, `.vstatTol_one_sub`: antitonicity in `t`
  across all of `ℝ` and flip symmetry `p ↦ 1 - p`.
* `Cslib.MachineLearning.StatisticalQuery.lt_of_max_sqrt_div_lt`: unpacking strict exceedance of
  `max (1 / N) (√(v / N))`.
* `Cslib.MachineLearning.StatisticalQuery.abs_sub_le_vstatTol_of_le_sqrt_min`: conversion of a
  symmetric `δ √(min p (1 - p))` bound into a `vstatTol` bound at `1 / (12 δ²)`.
* `Cslib.MachineLearning.StatisticalQuery.sqrt_div_two_lt_of_vstatTol_lt`: transferring strict
  `vstatTol q N < ENNReal.ofReal (q - p)` exceedance to a lower bound
  `√(p(1 - p) / (2 N)) < q - p`.
-/

public section

namespace Cslib.MachineLearning.StatisticalQuery

open scoped ENNReal

/-- The `VSTAT(t)` / `MVSTAT(t, L)` tolerance
$\tau(p, t) = \max\{1 / t, \sqrt{p(1 - p) / t}\}$ for $t > 0$, valued in `ℝ≥0∞` so that
nonpositive sample budgets $t \le 0$ yield `⊤` (infinite tolerance) rather than collapsing to
zero-error queries via `1 / 0 = 0` and `Real.sqrt` of nonpositive values. -/
@[expose] noncomputable def vstatTol (p t : ℝ) : ℝ≥0∞ :=
  if 0 < t then ENNReal.ofReal (max (1 / t) (Real.sqrt (p * (1 - p) / t))) else ⊤

/-- Explicit formula for `vstatTol p t` when `0 < t`. -/
theorem vstatTol_of_pos {p t : ℝ} (ht : 0 < t) :
    vstatTol p t = ENNReal.ofReal (max (1 / t) (Real.sqrt (p * (1 - p) / t))) :=
  ite_eq_left ht

/-- For nonpositive sample budgets `t ≤ 0`, `vstatTol p t = ⊤` (infinite tolerance). -/
theorem vstatTol_of_nonpos {p t : ℝ} (ht : t ≤ 0) : vstatTol p t = ⊤ :=
  ite_eq_right (not_lt.mpr ht)

/-- Characterization of `ENNReal.ofReal x ≤ vstatTol p t`: vacuous when `t ≤ 0`, and equivalent
to `x ≤ max (1 / t) (√(p (1 - p) / t))` when `0 < t`. -/
theorem ofReal_le_vstatTol_iff {p t x : ℝ} :
    ENNReal.ofReal x ≤ vstatTol p t ↔
      (0 < t → x ≤ max (1 / t) (Real.sqrt (p * (1 - p) / t))) := by
  by_cases ht : 0 < t
  · rw [vstatTol_of_pos ht,
      ENNReal.ofReal_le_ofReal_iff (le_trans (by positivity) (le_max_left _ _))]
    exact ⟨fun h _ => h, fun h => h ht⟩
  · rw [vstatTol_of_nonpos (not_lt.mp ht)]
    exact ⟨fun _ hpos => absurd hpos ht, fun _ => le_top⟩

/-- Symmetry of `vstatTol` under flipping `p ↦ 1 - p`. -/
theorem vstatTol_one_sub (p t : ℝ) : vstatTol (1 - p) t = vstatTol p t := by
  unfold vstatTol
  split_ifs
  · congr 4
    ring
  · rfl

/-- Antitonicity of `max (1 / t) (√(v / t))` in positive `t` for `v ≥ 0`. -/
theorem max_one_div_sqrt_div_anti {v t₁ t₂ : ℝ} (hv : 0 ≤ v) (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) :
    max (1 / t₂) (Real.sqrt (v / t₂)) ≤ max (1 / t₁) (Real.sqrt (v / t₁)) := by
  have h1 : 1 / t₂ ≤ 1 / t₁ := one_div_le_one_div_of_le ht₁ hle
  have h2 : Real.sqrt (v / t₂) ≤ Real.sqrt (v / t₁) := by
    apply Real.sqrt_le_sqrt
    rw [div_eq_mul_inv, div_eq_mul_inv, ← one_div, ← one_div]
    exact mul_le_mul_of_nonneg_left h1 hv
  exact max_le_max h1 h2

/-- Antitonicity of `vstatTol` in the sample-size parameter `t` for `p ∈ [0, 1]`, across all
`t₁ ≤ t₂` in `ℝ` (including `t₁ ≤ 0` where `vstatTol p t₁ = ⊤`). -/
theorem vstatTol_anti {p t₁ t₂ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hle : t₁ ≤ t₂) :
    vstatTol p t₂ ≤ vstatTol p t₁ := by
  unfold vstatTol
  split_ifs with h2 h1 h1
  · exact ENNReal.ofReal_le_ofReal
      (max_one_div_sqrt_div_anti (mul_nonneg hp0 (sub_nonneg.mpr hp1)) h1 hle)
  · exact le_top
  · exact absurd (lt_of_lt_of_le h1 hle) h2
  · exact le_rfl

/-- Unpacking strict exceedance `max (1 / N) (√(v / N)) < d` for `N > 0`. -/
theorem lt_of_max_sqrt_div_lt {v N d : ℝ} (hN : 0 < N)
    (hlt : max (1 / N) (Real.sqrt (v / N)) < d) :
    1 / N < d ∧ v < N * d ^ 2 := by
  have h1 : 1 / N < d := lt_of_le_of_lt (le_max_left _ _) hlt
  have h2 : Real.sqrt (v / N) < d := lt_of_le_of_lt (le_max_right _ _) hlt
  have hd : 0 < d := lt_trans (one_div_pos.mpr hN) h1
  have hsq : v / N < d ^ 2 :=
    (le_total 0 (v / N)).elim
      (fun hnn => (Real.sq_sqrt hnn).symm.trans_lt
        (pow_lt_pow_left₀ h2 (Real.sqrt_nonneg _) two_ne_zero))
      (fun hnp => hnp.trans_lt (sq_pos_of_pos hd))
  exact ⟨h1, by rw [mul_comm]; exact (div_lt_iff₀ hN).mp hsq⟩

private theorem min_one_sub_div_two_le_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    min x (1 - x) / 2 ≤ x * (1 - x) := by
  set b := min x (1 - x)
  have hb0 : 0 ≤ b := le_min hx0 (sub_nonneg.mpr hx1)
  have hprod : x * (1 - x) = b * (1 - b) := by
    rcases le_total x (1 - x) with hle | hle
    · rw [show b = x from min_eq_left hle]
    · rw [show b = 1 - x from min_eq_right hle]; ring
  have h2b : b + b ≤ 1 := (add_le_add (min_le_left _ _) (min_le_right _ _)).trans_eq (by ring)
  have hb_half : 1 / 2 ≤ 1 - b :=
    (show (1 : ℝ) / 2 = 1 - 1 / 2 by norm_num).trans_le <| sub_le_sub_left
      ((le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by rw [mul_two]; exact h2b)) 1
  rw [hprod, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hb_half hb0

/-- If `|p - p'| ≤ δ √p` and `|p - p'| ≤ δ √(1 - p)` for `p, p' ∈ [0, 1]` and `δ > 0`, then
`ENNReal.ofReal |p - p'| ≤ vstatTol p' (1 / (12 δ²))`. -/
theorem abs_sub_le_vstatTol_of_le_sqrt_min {p p' δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) (hδ : 0 < δ)
    (hdiff_p : |p - p'| ≤ δ * Real.sqrt p) (hdiff_1p : |p - p'| ≤ δ * Real.sqrt (1 - p)) :
    ENNReal.ofReal |p - p'| ≤ vstatTol p' (1 / (12 * δ ^ 2)) := by
  set a : ℝ := min p (1 - p)
  have ha0 : 0 ≤ a := le_min hp0 (sub_nonneg.mpr hp1)
  have hdiff_a : |p - p'| ≤ δ * Real.sqrt a := by
    rcases le_total p (1 - p) with hle | hle
    · rwa [show a = p from min_eq_left hle]
    · rwa [show a = 1 - p from min_eq_right hle]
  rw [ofReal_le_vstatTol_iff]
  intro _
  by_cases ha_small : a ≤ 16 * δ ^ 2
  · refine le_trans ?_ (le_max_left _ _)
    rw [one_div_one_div]
    have hsq : Real.sqrt a ≤ 4 * δ :=
      (Real.sqrt_le_sqrt (ha_small.trans_eq (by ring))).trans_eq (Real.sqrt_sq (by positivity))
    exact (hdiff_a.trans (mul_le_mul_of_nonneg_left hsq hδ.le)).trans <|
      (show δ * (4 * δ) = 4 * δ ^ 2 by ring).trans_le
        (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg δ))
  · refine le_trans ?_ (le_max_right _ _)
    have hsqrt_gt : 4 * δ < Real.sqrt a := by
      simpa only [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * δ)] using
        Real.sqrt_lt_sqrt (sq_nonneg _)
          ((show (4 * δ) ^ 2 = 16 * δ ^ 2 by ring).trans_lt (lt_of_not_ge ha_small))
    have hdiff_lt : |p - p'| ≤ a / 4 := by
      have hδ4 : δ ≤ Real.sqrt a / 4 :=
        (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr (by rw [mul_comm]; exact hsqrt_gt.le)
      have h1 := mul_le_mul_of_nonneg_right hδ4 (Real.sqrt_nonneg a)
      exact hdiff_a.trans (h1.trans_eq (by rw [div_mul_eq_mul_div, Real.mul_self_sqrt ha0]))
    have h38 : 3 / 8 * a ≤ p' * (1 - p') := by
      have hab : a - min p' (1 - p') ≤ a / 4 :=
        (le_abs_self _).trans <|
          ((abs_min_sub_min_le_max p (1 - p) p' (1 - p')).trans_eq (by
            rw [show (1 - p) - (1 - p') = -(p - p') by ring, abs_neg, max_self])).trans hdiff_lt
      have hb_ge : 3 / 4 * a ≤ min p' (1 - p') :=
        (show 3 / 4 * a = a - a / 4 by ring).trans_le (sub_le_comm.mp hab)
      exact (show 3 / 8 * a = (3 / 4 * a) / 2 by ring).trans_le
        ((div_le_div_of_nonneg_right hb_ge (by norm_num)).trans
          (min_one_sub_div_two_le_mul hp'0 hp'1))
    have hvar_ge : |p - p'| ^ 2 ≤ p' * (1 - p') / (1 / (12 * δ ^ 2)) := by
      rw [div_eq_mul_inv, one_div, inv_inv]
      have h1 : |p - p'| ^ 2 ≤ δ ^ 2 * a := by
        simpa only [mul_pow, Real.sq_sqrt ha0] using pow_le_pow_left₀ (abs_nonneg _) hdiff_a 2
      have h2 : a ≤ 12 * (p' * (1 - p')) := by
        have h3 : (3 / 8) * a ≤ (9 / 2) * (p' * (1 - p')) :=
          h38.trans <| (one_mul _).symm.trans_le <|
            mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hp'0 (sub_nonneg.mpr hp'1))
        exact (show a = (8 / 3) * ((3 / 8) * a) by ring).trans_le
          ((mul_le_mul_of_nonneg_left h3 (by norm_num)).trans_eq (by ring))
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg δ)).trans_eq (by ring))
    exact (Real.sqrt_sq (abs_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hvar_ge)

/-- Transferring strict Bernoulli `vstatTol` exceedance `vstatTol q N < ENNReal.ofReal (q - p)`
to a strict lower bound `√(p(1 - p) / (2 N)) < q - p` in terms of `p`. Note that strict exceedance
automatically forces `0 < N`, since `vstatTol q N = ⊤` for `N ≤ 0`. -/
theorem sqrt_div_two_lt_of_vstatTol_lt {p q N : ℝ}
    (hp0 : 0 ≤ p) (hq1 : q ≤ 1)
    (hlt : vstatTol q N < ENNReal.ofReal (q - p)) :
    Real.sqrt (p * (1 - p) / (2 * N)) < q - p := by
  have hN : 0 < N := by
    by_contra hle
    rw [vstatTol_of_nonpos (not_lt.mp hle)] at hlt
    exact not_top_lt hlt
  have hlt' : max (1 / N) (Real.sqrt (q * (1 - q) / N)) < q - p := by
    rw [vstatTol_of_pos hN] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (le_trans (by positivity) (le_max_left _ _))).mp hlt
  have ⟨h1, h2⟩ := lt_of_max_sqrt_div_lt hN hlt'
  have hdiff_pos : 0 < q - p := lt_trans (one_div_pos.mpr hN) h1
  have hp1 : p ≤ 1 := (sub_pos.mp hdiff_pos).le.trans hq1
  have hvar_diff : p * (1 - p) - q * (1 - q) ≤ q - p := by
    have hsum : q + p - 1 ≤ 1 := by
      have : q + p ≤ 1 + 1 := add_le_add hq1 hp1
      exact sub_le_iff_le_add.mpr (this.trans_eq (by ring))
    calc p * (1 - p) - q * (1 - q) = (q - p) * (q + p - 1) := by ring
      _ ≤ (q - p) * 1 := mul_le_mul_of_nonneg_left hsum hdiff_pos.le
      _ = q - p := mul_one _
  have h1' : q - p < N * (q - p) ^ 2 := by
    have h1mul : 1 < N * (q - p) := by rw [mul_comm]; exact (div_lt_iff₀ hN).mp h1
    calc q - p = 1 * (q - p) := (one_mul _).symm
      _ < (N * (q - p)) * (q - p) := mul_lt_mul_of_pos_right h1mul hdiff_pos
      _ = N * (q - p) ^ 2 := by ring
  have hdiv_lt : p * (1 - p) / (2 * N) < (q - p) ^ 2 := by
    rw [div_lt_iff₀ (by positivity : 0 < 2 * N)]
    calc p * (1 - p) = q * (1 - q) + (p * (1 - p) - q * (1 - q)) := by ring
      _ ≤ q * (1 - q) + (q - p) := add_le_add le_rfl hvar_diff
      _ < N * (q - p) ^ 2 + N * (q - p) ^ 2 := add_lt_add h2 h1'
      _ = (q - p) ^ 2 * (2 * N) := by ring
  calc Real.sqrt (p * (1 - p) / (2 * N))
      < Real.sqrt ((q - p) ^ 2) :=
        Real.sqrt_lt_sqrt (div_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hp1)) (by positivity)) hdiv_lt
    _ = q - p := Real.sqrt_sq hdiff_pos.le

end Cslib.MachineLearning.StatisticalQuery
