/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Analysis.Convex.Deriv

/-!
# Two-boundary nonnegative perspective engine for discrete `f`-divergences

Internal perspective-function engine shared by the generalized nonnegative divergence layer
(`CslibFrontier.Probability.FDivergence.Basic`) and the standard signed Csiszár `f`-divergence
layer (`CslibFrontier.Probability.FDivergence`). This module is plain-imported by those layers so
its two-boundary internals remain hidden from public `FDivergence` callers.

## Main definitions

* `Cslib.Probability.PMF.IsNonnegOpenFDivGen`: two-boundary nonnegative admissibility on `(0, ∞)`
  allowing `zeroVal = ⊤` and `recTop = ⊤`.
* `Cslib.Probability.PMF.efDivTerm₂`: two-boundary nonnegative perspective term allowing
  `zeroVal = ⊤` at `u = 0, v > 0`.

## Main results

* `Cslib.Probability.PMF.subgradient_Ioi`: right-derivative supporting affine minorant on `(0, ∞)`.
* `Cslib.Probability.PMF.efDivTerm₂_tsum_le`: countable joint subadditivity of `efDivTerm₂`.
* `Cslib.Probability.PMF.efDiv₂_bind_mixture_le`, `Cslib.Probability.PMF.efDiv₂_bind_le`,
  `Cslib.Probability.PMF.efDiv₂_mono_gen`: mixture convexity, Markov-kernel data processing, and
  pointwise generator monotonicity for the two-boundary engine.
-/

public section

open scoped ENNReal

namespace Cslib.Probability.PMF

variable {X Y ι : Type*}

/-- Two-boundary nonnegative admissibility on `(0, ∞)` allowing `zeroVal = ⊤` and `recTop = ⊤`.
Unifies the countable perspective subadditivity engine for both `efDiv` (on `[0, ∞)` with finite
`f 0`) and shifted standard generators `stdFDiv` (on `(0, ∞)` with possibly infinite `f(0⁺)`). -/
structure IsNonnegOpenFDivGen (g : ℝ → ℝ) (zeroVal recTop : ℝ≥0∞) : Prop where
  convexOn : ConvexOn ℝ (Set.Ioi 0) g
  nonneg : ∀ t, 0 < t → 0 ≤ g t
  zeroVal_ge : ∀ r m, 0 < r → (∀ t, 0 < t → g r + m * (t - r) ≤ g t) →
    ENNReal.ofReal (g r + max (-m) 0 * r) ≤ zeroVal + ENNReal.ofReal (max m 0 * r)
  recTop_le : ∀ t h, 0 < t → 0 ≤ h →
    ENNReal.ofReal (g (t + h)) ≤ ENNReal.ofReal (g t) + recTop * ENNReal.ofReal h

/-- Two-boundary nonnegative perspective term allowing `zeroVal = ⊤` at `u = 0, v > 0`. -/
noncomputable def efDivTerm₂ (g : ℝ → ℝ) (zeroVal recTop u v : ℝ≥0∞) : ℝ≥0∞ :=
  open Classical in
  if v = 0 then recTop * u
  else if u = 0 then zeroVal * v
  else v * ENNReal.ofReal (g (u.toReal / v.toReal))

theorem efDivTerm₂_zero_right (g : ℝ → ℝ) (zeroVal recTop u : ℝ≥0∞) :
    efDivTerm₂ g zeroVal recTop u 0 = recTop * u := by
  classical
  simp [efDivTerm₂]

theorem efDivTerm₂_zero_left (g : ℝ → ℝ) (zeroVal recTop : ℝ≥0∞) {v : ℝ≥0∞}
    (hv : v ≠ 0) : efDivTerm₂ g zeroVal recTop 0 v = zeroVal * v := by
  classical
  simp [efDivTerm₂, hv]

theorem efDivTerm₂_of_ne_zero (g : ℝ → ℝ) (zeroVal recTop : ℝ≥0∞) {u v : ℝ≥0∞}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    efDivTerm₂ g zeroVal recTop u v = v * ENNReal.ofReal (g (u.toReal / v.toReal)) := by
  classical
  simp [efDivTerm₂, hu, hv]

private theorem efDivTerm₂_mul_right (g : ℝ → ℝ) (zeroVal recTop u v : ℝ≥0∞) {c : ℝ≥0∞}
    (hc : c ≠ ⊤) :
    efDivTerm₂ g zeroVal recTop (u * c) (v * c) = c * efDivTerm₂ g zeroVal recTop u v := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp [efDivTerm₂_zero_right]
  rcases eq_or_ne v 0 with rfl | hv0
  · simp only [zero_mul, efDivTerm₂_zero_right]
    ring
  rcases eq_or_ne u 0 with rfl | hu0
  · simp only [zero_mul, efDivTerm₂_zero_left _ _ _ (mul_ne_zero hv0 hc0),
      efDivTerm₂_zero_left _ _ _ hv0]
    ring
  rw [efDivTerm₂_of_ne_zero _ _ _ (mul_ne_zero hu0 hc0) (mul_ne_zero hv0 hc0),
    efDivTerm₂_of_ne_zero _ _ _ hu0 hv0, ENNReal.toReal_mul, ENNReal.toReal_mul,
    mul_div_mul_right _ _ (ENNReal.toReal_pos hc0 hc).ne']
  ring

/-- A convex function on `(0, ∞)` admits a supporting affine minorant at every point `r > 0`,
given explicitly by its right derivative `derivWithin f (Set.Ioi r) r`. -/
theorem subgradient_Ioi {f : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ioi 0) f)
    {r : ℝ} (hr : 0 < r) :
    ∀ t, 0 < t → f r + derivWithin f (Set.Ioi r) r * (t - r) ≤ f t := by
  have hr_int : r ∈ interior (Set.Ioi (0 : ℝ)) := by simpa [interior_Ioi] using hr
  intro t ht
  rcases lt_trichotomy t r with hlt | rfl | hgt
  · have hm := (hconv.slope_le_leftDeriv_of_mem_interior ht hr_int hlt).trans
      (hconv.leftDeriv_le_rightDeriv_of_mem_interior hr_int)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hm
    linarith
  · simp
  · have hm := hconv.rightDeriv_le_slope_of_mem_interior hr_int ht hgt
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt)] at hm
    linarith

/-- Pointwise supporting-line inequality underlying countable subadditivity of `efDivTerm₂`. -/
private theorem efDivTerm₂_subgradient_pt {g : ℝ → ℝ} {zeroVal recTop : ℝ≥0∞}
    (hg : IsNonnegOpenFDivGen g zeroVal recTop) {r m : ℝ} (hr : 0 < r)
    (hm : ∀ t, 0 < t → g r + m * (t - r) ≤ g t)
    (hmp_rec : ENNReal.ofReal (max m 0) ≤ recTop)
    {u v : ℝ≥0∞} (hu_top : u ≠ ⊤) (hv_top : v ≠ ⊤) :
    v * ENNReal.ofReal (g r) +
        (ENNReal.ofReal (max m 0) * u + ENNReal.ofReal (max (-m) 0 * r) * v) ≤
      efDivTerm₂ g zeroVal recTop u v +
        (ENNReal.ofReal (max m 0 * r) * v + ENNReal.ofReal (max (-m) 0) * u) := by
  set mp : ℝ := max m 0
  set mn : ℝ := max (-m) 0
  have hmp : 0 ≤ mp := le_max_right m 0
  have hmn : 0 ≤ mn := le_max_right (-m) 0
  rcases eq_or_ne v 0 with rfl | hvx
  · simp only [zero_mul, mul_zero, zero_add, add_zero, efDivTerm₂_zero_right]
    exact (mul_le_mul_left hmp_rec u).trans le_self_add
  · rcases eq_or_ne u 0 with rfl | hux
    · simp only [mul_zero, zero_add, add_zero, efDivTerm₂_zero_left _ _ _ hvx]
      have hmul := mul_le_mul_right (hg.zeroVal_ge r m hr hm) v
      rw [ENNReal.ofReal_add (hg.nonneg r hr) (mul_nonneg hmn hr.le), mul_add, mul_add] at hmul
      simpa only [mul_comm v] using hmul
    · rw [efDivTerm₂_of_ne_zero g zeroVal recTop hux hvx]
      have hux_pos : 0 < u.toReal := ENNReal.toReal_pos hux hu_top
      have hvx_pos : 0 < v.toReal := ENNReal.toReal_pos hvx hv_top
      have ht : 0 < u.toReal / v.toReal := div_pos hux_pos hvx_pos
      have hmul := mul_le_mul_of_nonneg_left (hm _ ht) hvx_pos.le
      have hdiv : v.toReal * (u.toReal / v.toReal) = u.toReal := mul_div_cancel₀ _ hvx_pos.ne'
      have hreal : v.toReal * g r + (mp * u.toReal + mn * r * v.toReal) ≤
          v.toReal * g (u.toReal / v.toReal) + (mp * r * v.toReal + mn * u.toReal) := by
        have heq : v.toReal * (g r + m * (u.toReal / v.toReal - r)) +
            (mp * r * v.toReal + mn * u.toReal) =
            v.toReal * g r + (mp * u.toReal + mn * r * v.toReal) := by
          linear_combination m * hdiv + (u.toReal - r * v.toReal) * (max_zero_sub_eq_self m).symm
        linarith
      have hgr : 0 ≤ g r := hg.nonneg r hr
      have hgt : 0 ≤ g (u.toReal / v.toReal) := hg.nonneg _ ht
      have hmpr : 0 ≤ mp * r := mul_nonneg hmp hr.le
      have hmnr : 0 ≤ mn * r := mul_nonneg hmn hr.le
      ennreal_to_real using hreal

/-- Unified countable joint subadditivity of the two-boundary nonnegative perspective function. -/
theorem efDivTerm₂_tsum_le {g : ℝ → ℝ} {zeroVal recTop : ℝ≥0∞}
    (hg : IsNonnegOpenFDivGen g zeroVal recTop) {u v : X → ℝ≥0∞}
    (hU : ∑' x, u x ≠ ⊤) (hV : ∑' x, v x ≠ ⊤) :
    efDivTerm₂ g zeroVal recTop (∑' x, u x) (∑' x, v x) ≤
      ∑' x, efDivTerm₂ g zeroVal recTop (u x) (v x) := by
  set U : ℝ≥0∞ := ∑' x, u x
  set V : ℝ≥0∞ := ∑' x, v x
  rcases eq_or_ne V 0 with hV0 | hV0
  · have hv0 : ∀ x, v x = 0 := tsum_eq_zero_iff.mp hV0
    simp only [hV0, hv0, efDivTerm₂_zero_right, ENNReal.tsum_mul_left]
    exact le_rfl
  rcases eq_or_ne U 0 with hU0 | hU0
  · have hu0 : ∀ x, u x = 0 := tsum_eq_zero_iff.mp hU0
    rw [hU0, efDivTerm₂_zero_left g zeroVal recTop hV0, ← ENNReal.tsum_mul_left]
    refine le_of_eq (tsum_congr fun x => ?_)
    rcases eq_or_ne (v x) 0 with hvx | hvx
    · simp [hu0 x, hvx, efDivTerm₂_zero_right]
    · simp [efDivTerm₂_zero_left g zeroVal recTop hvx, hu0 x]
  set r : ℝ := U.toReal / V.toReal
  have hUpos : 0 < U.toReal := ENNReal.toReal_pos hU0 hU
  have hVpos : 0 < V.toReal := ENNReal.toReal_pos hV0 hV
  have hr : 0 < r := div_pos hUpos hVpos
  set m : ℝ := derivWithin g (Set.Ioi r) r
  have hm : ∀ t, 0 < t → g r + m * (t - r) ≤ g t := subgradient_Ioi hg.convexOn hr
  set mp : ℝ := max m 0
  set mn : ℝ := max (-m) 0
  have hmp : 0 ≤ mp := le_max_right m 0
  have hmn : 0 ≤ mn := le_max_right (-m) 0
  have hmp_rec : ENNReal.ofReal mp ≤ recTop := by
    rcases le_or_gt m 0 with h | h
    · simp [mp, max_eq_right h]
    · have h1 := hm (r + 1) (by linarith)
      have hrec := hg.recTop_le r 1 hr zero_le_one
      rw [ENNReal.ofReal_one, mul_one] at hrec
      have hmp_eq : mp = m := max_eq_left h.le
      have hle : ENNReal.ofReal (g r) + ENNReal.ofReal mp ≤ ENNReal.ofReal (g r) + recTop := by
        rw [← ENNReal.ofReal_add (hg.nonneg r hr) hmp]
        exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hrec
      exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hle
  have hcancel (c : ℝ) (hc : 0 ≤ c) : ENNReal.ofReal (c * r) * V = ENNReal.ofReal c * U := by
    ennreal_to_real
    dsimp only [r]
    field_simp [hVpos.ne']
  set A : X → ℝ≥0∞ := fun x => ENNReal.ofReal mp * u x + ENNReal.ofReal (mn * r) * v x
  set B : X → ℝ≥0∞ := fun x => ENNReal.ofReal (mp * r) * v x + ENNReal.ofReal mn * u x
  have hAB : ∑' x, A x = ∑' x, B x := by
    simp only [A, B, tsum_add, ENNReal.tsum_mul_left]
    change ENNReal.ofReal mp * U + ENNReal.ofReal (mn * r) * V =
      ENNReal.ofReal (mp * r) * V + ENNReal.ofReal mn * U
    rw [hcancel mp hmp, hcancel mn hmn]
  have hB_top : ∑' x, B x ≠ ⊤ := by
    simp only [B, tsum_add, ENNReal.tsum_mul_left]
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU⟩
  rw [efDivTerm₂_of_ne_zero g zeroVal recTop hU0 hV0]
  have hsum : V * ENNReal.ofReal (g r) + ∑' x, A x ≤
      (∑' x, efDivTerm₂ g zeroVal recTop (u x) (v x)) + ∑' x, B x := by
    rw [← ENNReal.tsum_mul_right, ← tsum_add, ← tsum_add]
    exact tsum_le_tsum fun x =>
      efDivTerm₂_subgradient_pt hg hr hm hmp_rec
        (ne_top_of_le_ne_top hU (le_tsum u x)) (ne_top_of_le_ne_top hV (le_tsum v x))
  rw [hAB] at hsum
  exact (ENNReal.add_le_add_iff_right hB_top).mp hsum

/-- Joint convexity under mixtures for the two-boundary nonnegative perspective engine. -/
theorem efDiv₂_bind_mixture_le {g : ℝ → ℝ} {zeroVal recTop : ℝ≥0∞}
    (hg : IsNonnegOpenFDivGen g zeroVal recTop) (μ : PMF ι) (p q : ι → PMF X) :
    ∑' x, efDivTerm₂ g zeroVal recTop ((μ.bind p) x) ((μ.bind q) x) ≤
      ∑' i, μ i * ∑' x, efDivTerm₂ g zeroVal recTop (p i x) (q i x) := by
  have hpt (x : X) :
      efDivTerm₂ g zeroVal recTop ((μ.bind p) x) ((μ.bind q) x) ≤
        ∑' i, μ i * efDivTerm₂ g zeroVal recTop (p i x) (q i x) := by
    have hp_ne : ∑' i, μ i * p i x ≠ ⊤ := _root_.PMF.bind_apply μ p x ▸ (μ.bind p).apply_ne_top x
    have hq_ne : ∑' i, μ i * q i x ≠ ⊤ := _root_.PMF.bind_apply μ q x ▸ (μ.bind q).apply_ne_top x
    calc efDivTerm₂ g zeroVal recTop ((μ.bind p) x) ((μ.bind q) x)
        = efDivTerm₂ g zeroVal recTop (∑' i, μ i * p i x) (∑' i, μ i * q i x) := by
          simp only [_root_.PMF.bind_apply]
      _ ≤ ∑' i, efDivTerm₂ g zeroVal recTop (μ i * p i x) (μ i * q i x) :=
          efDivTerm₂_tsum_le hg hp_ne hq_ne
      _ = ∑' i, μ i * efDivTerm₂ g zeroVal recTop (p i x) (q i x) := tsum_congr fun i => by
          rw [mul_comm (μ i) (p i x), mul_comm (μ i) (q i x),
            efDivTerm₂_mul_right g zeroVal recTop (p i x) (q i x) (μ.apply_ne_top i)]
  calc ∑' x, efDivTerm₂ g zeroVal recTop ((μ.bind p) x) ((μ.bind q) x)
      ≤ ∑' x, ∑' i, μ i * efDivTerm₂ g zeroVal recTop (p i x) (q i x) := tsum_le_tsum hpt
    _ = ∑' i, ∑' x, μ i * efDivTerm₂ g zeroVal recTop (p i x) (q i x) := tsum_comm
    _ = ∑' i, μ i * ∑' x, efDivTerm₂ g zeroVal recTop (p i x) (q i x) :=
        tsum_congr fun i => ENNReal.tsum_mul_left

/-- Markov-kernel data processing inequality for the two-boundary nonnegative perspective engine. -/
theorem efDiv₂_bind_le {g : ℝ → ℝ} {zeroVal recTop : ℝ≥0∞}
    (hg : IsNonnegOpenFDivGen g zeroVal recTop) (p q : PMF X) (K : X → PMF Y) :
    ∑' y, efDivTerm₂ g zeroVal recTop ((p.bind K) y) ((q.bind K) y) ≤
      ∑' x, efDivTerm₂ g zeroVal recTop (p x) (q x) := by
  have hpt (y : Y) :
      efDivTerm₂ g zeroVal recTop ((p.bind K) y) ((q.bind K) y) ≤
        ∑' x, K x y * efDivTerm₂ g zeroVal recTop (p x) (q x) := by
    have hp_ne : ∑' x, p x * K x y ≠ ⊤ := _root_.PMF.bind_apply p K y ▸ (p.bind K).apply_ne_top y
    have hq_ne : ∑' x, q x * K x y ≠ ⊤ := _root_.PMF.bind_apply q K y ▸ (q.bind K).apply_ne_top y
    calc efDivTerm₂ g zeroVal recTop ((p.bind K) y) ((q.bind K) y)
        = efDivTerm₂ g zeroVal recTop (∑' x, p x * K x y) (∑' x, q x * K x y) := by
          simp only [_root_.PMF.bind_apply]
      _ ≤ ∑' x, efDivTerm₂ g zeroVal recTop (p x * K x y) (q x * K x y) :=
          efDivTerm₂_tsum_le hg hp_ne hq_ne
      _ = ∑' x, K x y * efDivTerm₂ g zeroVal recTop (p x) (q x) := tsum_congr fun x =>
          efDivTerm₂_mul_right g zeroVal recTop (p x) (q x) ((K x).apply_ne_top y)
  calc ∑' y, efDivTerm₂ g zeroVal recTop ((p.bind K) y) ((q.bind K) y)
      ≤ ∑' y, ∑' x, K x y * efDivTerm₂ g zeroVal recTop (p x) (q x) := tsum_le_tsum hpt
    _ = ∑' x, ∑' y, K x y * efDivTerm₂ g zeroVal recTop (p x) (q x) := tsum_comm
    _ = ∑' x, efDivTerm₂ g zeroVal recTop (p x) (q x) :=
        tsum_congr fun x => by rw [ENNReal.tsum_mul_right, (K x).tsum_coe, one_mul]

/-- Pointwise generator monotonicity for the two-boundary nonnegative perspective engine. -/
theorem efDiv₂_mono_gen {f g : ℝ → ℝ} {zeroF zeroG recF recG : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (hfg : ∀ t, 0 < t → f t ≤ c * g t) (hzero : zeroF ≤ ENNReal.ofReal c * zeroG)
    (hrec : recF ≤ ENNReal.ofReal c * recG) (p q : PMF X) :
    ∑' x, efDivTerm₂ f zeroF recF (p x) (q x) ≤
      ENNReal.ofReal c * ∑' x, efDivTerm₂ g zeroG recG (p x) (q x) := by
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun x => ?_
  rcases eq_or_ne (q x) 0 with hqx | hqx
  · simp only [hqx, efDivTerm₂_zero_right, ← mul_assoc]
    gcongr
  · rcases eq_or_ne (p x) 0 with hpx | hpx
    · simp only [hpx, efDivTerm₂_zero_left _ _ _ hqx, ← mul_assoc]
      gcongr
    · rw [efDivTerm₂_of_ne_zero _ _ _ hpx hqx, efDivTerm₂_of_ne_zero _ _ _ hpx hqx]
      have ht : 0 < (p x).toReal / (q x).toReal :=
        div_pos (ENNReal.toReal_pos hpx (p.apply_ne_top x))
          (ENNReal.toReal_pos hqx (q.apply_ne_top x))
      calc q x * ENNReal.ofReal (f ((p x).toReal / (q x).toReal))
          ≤ q x * ENNReal.ofReal (c * g ((p x).toReal / (q x).toReal)) :=
            mul_le_mul_right (ENNReal.ofReal_le_ofReal (hfg _ ht)) _
        _ = ENNReal.ofReal c * (q x * ENNReal.ofReal (g ((p x).toReal / (q x).toReal))) := by
            rw [ENNReal.ofReal_mul hc, mul_left_comm]

end Cslib.Probability.PMF
