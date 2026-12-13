/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import Mathlib.Analysis.Convex.Function
import CslibFrontier.Probability.FDivergence.Perspective
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Generalized nonnegative `f`-divergence engine

Provides the generalized nonnegative `ℝ≥0∞`-valued `f`-divergence engine (`IsFDivGen`, `efDivTerm`,
`efDiv`) over discrete probability distributions `p, q : PMF X` on arbitrary types `X`. Omitting
normalization `f 1 = 0`, right-continuity at `0`, and tightness of `recTop` lets callers share one
countable perspective subadditivity (`efDivTerm_tsum_le`) and data-processing engine across both
standard divergences and unnormalized or degenerate ones (`hockeyStickGen c`, `t ↦ t ^ α`).

## Main definitions

* `Cslib.Probability.PMF.IsFDivGen`: generalized admissibility predicate (convexity, nonnegativity
  on `[0, ∞)`, and recession slope upper bound `f (t + h) ≤ f t + recTop * h`).
* `Cslib.Probability.PMF.efDivTerm`: perspective function `(u, v) ↦ v · f(u / v)` extended by
  `recTop · u` at `v = 0`.
* `Cslib.Probability.PMF.efDiv`: generalized extended `ℝ≥0∞`-valued `f`-divergence on `PMF X`.

## Main results

* `Cslib.Probability.PMF.efDivTerm_tsum_le`: countable joint subadditivity of the perspective
  function.
* `Cslib.Probability.PMF.efDiv_self`, `Cslib.Probability.PMF.efDiv_ge_ofReal_one`,
  `Cslib.Probability.PMF.efDiv_eq_zero_iff`,
  `Cslib.Probability.PMF.efDiv_eq_zero_iff_of_strictConvexOn`,
  `Cslib.Probability.PMF.efDiv_mono_gen`, `Cslib.Probability.PMF.efDiv_bind_mixture_le`,
  `Cslib.Probability.PMF.efDiv_bind_le`, `Cslib.Probability.PMF.efDiv_map_of_injective`.
-/

public section

open scoped ENNReal

namespace Cslib.Probability.PMF

variable {X Y ι : Type*}

/-! ### Generalized nonnegative generators and perspective term -/

/-- Admissibility conditions on a generator `(f, recTop)` for Csiszár `f`-divergences:
`f` is convex and nonnegative on `[0, ∞)` with recession slope bounded by `recTop`
(`f (t + h) ≤ f t + recTop * h` for all `t, h ≥ 0`). Note that `f 1 = 0` is not required here,
so that unnormalized convex generators such as hockey-stick at `c < 1` and Rényi power moments
`t ↦ t ^ α` (`1 ≤ α`) share the same subadditivity and data-processing engine. -/
structure IsFDivGen (f : ℝ → ℝ) (recTop : ℝ≥0∞) : Prop where
  convexOn : ConvexOn ℝ (Set.Ici 0) f
  nonneg : ∀ t, 0 ≤ t → 0 ≤ f t
  recTop_le : ∀ t h, 0 ≤ t → 0 ≤ h →
    ENNReal.ofReal (f (t + h)) ≤ ENNReal.ofReal (f t) + recTop * ENNReal.ofReal h

/-- Any nonnegative convex function on `[0, ∞)` is admissible with infinite recession slope `⊤`. -/
theorem IsFDivGen.of_recTop_eq_top {f : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ici 0) f)
    (hnn : ∀ t, 0 ≤ t → 0 ≤ f t) : IsFDivGen f ⊤ where
  convexOn := hconv
  nonneg := hnn
  recTop_le := fun t h _ hh => by
    rcases hh.eq_or_lt with rfl | hpos
    · simp
    · rw [ENNReal.top_mul (ENNReal.ofReal_pos.mpr hpos).ne', add_top]
      exact le_top

/-- A nonnegative convex function on `[0, ∞)` with linear growth bound `f (t + h) ≤ f t + c * h`
(`0 ≤ c`) is admissible with recession slope `ENNReal.ofReal c`. -/
theorem IsFDivGen.of_sub_le {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hconv : ConvexOn ℝ (Set.Ici 0) f)
    (hnn : ∀ t, 0 ≤ t → 0 ≤ f t) (hsub : ∀ t h, 0 ≤ t → 0 ≤ h → f (t + h) ≤ f t + c * h) :
    IsFDivGen f (ENNReal.ofReal c) where
  convexOn := hconv
  nonneg := hnn
  recTop_le := fun t h ht hh => by
    rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add (hnn t ht) (mul_nonneg hc hh)]
    exact ENNReal.ofReal_le_ofReal (hsub t h ht hh)

/-- The perspective term `v * f (u / v)` extended by `recTop * u` when `v = 0`. -/
noncomputable def efDivTerm (f : ℝ → ℝ) (recTop : ℝ≥0∞) (u v : ℝ≥0∞) : ℝ≥0∞ :=
  open Classical in
  if v = 0 then recTop * u else v * ENNReal.ofReal (f (u.toReal / v.toReal))

@[simp]
theorem efDivTerm_zero_right (f : ℝ → ℝ) (recTop : ℝ≥0∞) (u : ℝ≥0∞) :
    efDivTerm f recTop u 0 = recTop * u := by
  classical
  simp [efDivTerm]

theorem efDivTerm_of_ne_zero (f : ℝ → ℝ) (recTop : ℝ≥0∞) {u v : ℝ≥0∞} (hv : v ≠ 0) :
    efDivTerm f recTop u v = v * ENNReal.ofReal (f (u.toReal / v.toReal)) := by
  classical
  simp [efDivTerm, hv]

private theorem efDivTerm_eq_efDivTerm₂ (f : ℝ → ℝ) (recTop u v : ℝ≥0∞) :
    efDivTerm f recTop u v = efDivTerm₂ f (ENNReal.ofReal (f 0)) recTop u v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [efDivTerm₂_zero_right]
  · rcases eq_or_ne u 0 with rfl | hu
    · simp [efDivTerm_of_ne_zero _ _ hv, efDivTerm₂_zero_left _ _ _ hv, mul_comm]
    · rw [efDivTerm_of_ne_zero _ _ hv, efDivTerm₂_of_ne_zero _ _ _ hu hv]

private theorem IsFDivGen.toOpen {f : ℝ → ℝ} {recTop : ℝ≥0∞} (hg : IsFDivGen f recTop) :
    IsNonnegOpenFDivGen f (ENNReal.ofReal (f 0)) recTop where
  convexOn := hg.convexOn.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  nonneg := fun t ht => hg.nonneg t ht.le
  zeroVal_ge := fun r m hr hm => by
    have hlim_le : f r - m * r ≤ f 0 := by
      have h1 : Filter.Tendsto (fun t : ℝ => f r + m * (t - r))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (f r + m * (0 - r))) :=
        (((continuous_id.sub continuous_const).const_mul m).const_add
          (f r)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Filter.Tendsto (fun t : ℝ => (1 - t) * f 0 + t * f 1)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 - 0) * f 0 + 0 * f 1)) :=
        (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
          f r + m * (t - r) ≤ (1 - t) * f 0 + t * f 1 := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        have hcv := hg.convexOn.2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one)
          (show 0 ≤ 1 - t by linarith [ht.2]) ht.1.le (by ring)
        simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hcv
        exact (hm t ht.1).trans hcv
      have hle := le_of_tendsto_of_tendsto h1 h2 hev
      linarith
    have hm_eq := (max_zero_sub_eq_self m).symm
    rw [← ENNReal.ofReal_add (hg.nonneg 0 le_rfl) (mul_nonneg (le_max_right m 0) hr.le)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  recTop_le := fun t h ht hh => hg.recTop_le t h ht.le hh

/-- **Countable joint subadditivity of the perspective function**: for any admissible generator
`(f, recTop)` and finite-sum nonnegative weight functions `u, v : X → ℝ≥0∞`,
`efDivTerm f recTop (∑' x, u x) (∑' x, v x) ≤ ∑' x, efDivTerm f recTop (u x) (v x)`. -/
theorem efDivTerm_tsum_le {f : ℝ → ℝ} {recTop : ℝ≥0∞} (hg : IsFDivGen f recTop)
    {u v : X → ℝ≥0∞} (hU : ∑' x, u x ≠ ⊤) (hV : ∑' x, v x ≠ ⊤) :
    efDivTerm f recTop (∑' x, u x) (∑' x, v x) ≤ ∑' x, efDivTerm f recTop (u x) (v x) := by
  simp_rw [efDivTerm_eq_efDivTerm₂]
  exact efDivTerm₂_tsum_le hg.toOpen hU hV

/-! ### Generalized extended `f`-divergence engine -/

/-- Generalized extended `f`-divergence of discrete distributions `p, q : PMF X`, valued in
`ℝ≥0∞`, with caller-supplied singular-mass coefficient `recTop`. See `stdFDiv` for the standard
specialization over arbitrary convex generators on `(0, ∞)` with `f 1 = 0`. -/
noncomputable def efDiv (f : ℝ → ℝ) (recTop : ℝ≥0∞) (p q : PMF X) : ℝ≥0∞ :=
  ∑' x, efDivTerm f recTop (p x) (q x)

theorem efDiv_eq_tsum (f : ℝ → ℝ) (recTop : ℝ≥0∞) (p q : PMF X) :
    efDiv f recTop p q = ∑' x, efDivTerm f recTop (p x) (q x) := by
  unfold efDiv
  rfl

/-- Any generator satisfying `f 1 = 0` assigns divergence `0` to identical distributions. -/
theorem efDiv_self {f : ℝ → ℝ} (hf1 : f 1 = 0) (recTop : ℝ≥0∞) (p : PMF X) :
    efDiv f recTop p p = 0 := by
  rw [efDiv, tsum_eq_zero_iff]
  intro x
  rcases eq_or_ne (p x) 0 with hx | hx
  · simp [hx]
  · rw [efDivTerm_of_ne_zero f recTop hx,
      div_self (ENNReal.toReal_pos hx (p.apply_ne_top x)).ne', hf1, ENNReal.ofReal_zero, mul_zero]

/-- Lower bound `ENNReal.ofReal (f 1) ≤ efDiv f recTop p q` for any generalized nonnegative
convex generator `(f, recTop)` (allowing unnormalized `f 1 > 0`). -/
theorem efDiv_ge_ofReal_one {f : ℝ → ℝ} {recTop : ℝ≥0∞} (hg : IsFDivGen f recTop)
    (p q : PMF X) : ENNReal.ofReal (f 1) ≤ efDiv f recTop p q := by
  have h := efDivTerm_tsum_le hg (u := p) (v := q)
    (p.tsum_coe.trans_ne ENNReal.one_ne_top) (q.tsum_coe.trans_ne ENNReal.one_ne_top)
  simpa only [efDiv, p.tsum_coe, q.tsum_coe, efDivTerm_of_ne_zero f recTop one_ne_zero,
    ENNReal.toReal_one, div_one, one_mul] using h

/-- Definiteness for the generalized engine: if `f ≥ 0` on `[0, ∞)` vanishes only at `1`, then
`efDiv f recTop p q = 0 ↔ p = q`. -/
theorem efDiv_eq_zero_iff {f : ℝ → ℝ} {recTop : ℝ≥0∞} (hf_nn : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hf1 : f 1 = 0) (hf0 : ∀ t, 0 ≤ t → f t = 0 → t = 1) (p q : PMF X) :
    efDiv f recTop p q = 0 ↔ p = q := by
  refine ⟨fun h => ?_, fun h => h ▸ efDiv_self hf1 recTop p⟩
  have hterm : ∀ x, efDivTerm f recTop (p x) (q x) = 0 := tsum_eq_zero_iff.mp h
  have hsupp : ∀ x, q x ≠ 0 → p x = q x := fun x hqx => by
    have hx := hterm x
    rw [efDivTerm_of_ne_zero f recTop hqx, mul_eq_zero] at hx
    have hof : ENNReal.ofReal (f ((p x).toReal / (q x).toReal)) = 0 := hx.resolve_left hqx
    have ht_nn : 0 ≤ (p x).toReal / (q x).toReal :=
      div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hf_le : f ((p x).toReal / (q x).toReal) ≤ 0 := ENNReal.ofReal_eq_zero.mp hof
    have hdiv1 : (p x).toReal / (q x).toReal = 1 :=
      hf0 _ ht_nn (le_antisymm hf_le (hf_nn _ ht_nn))
    ennreal_to_real
    exact (div_eq_one_iff_eq (ENNReal.toReal_pos hqx (q.apply_ne_top x)).ne').mp hdiv1
  have hle : ∀ x, q x ≤ p x := fun x => by
    rcases eq_or_ne (q x) 0 with hq0 | hq0
    · simp [hq0]
    · exact (hsupp x hq0).ge
  exact (eq_of_le hle).symm

/-- Definiteness for the generalized engine under global strict convexity on `[0, ∞)` with
`f ≥ 0` and `f 1 = 0`. See `stdFDiv_eq_zero_iff` for strict convexity at `1` alone. -/
theorem efDiv_eq_zero_iff_of_strictConvexOn {f : ℝ → ℝ} {recTop : ℝ≥0∞}
    (hf : StrictConvexOn ℝ (Set.Ici 0) f) (hf_nn : ∀ t, 0 ≤ t → 0 ≤ f t) (hf1 : f 1 = 0)
    (p q : PMF X) : efDiv f recTop p q = 0 ↔ p = q := by
  refine efDiv_eq_zero_iff hf_nn hf1 (fun t ht hft => ?_) p q
  by_contra hne
  have hlt := hf.2 ht zero_le_one hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, hft, hf1, mul_zero, add_zero] at hlt
  exact (hf_nn _ (by linarith)).not_gt hlt

/-- Pointwise generator monotonicity for the generalized engine: if `f t ≤ c * g t` for all
`t ≥ 0` (with `0 ≤ c`) and `recF ≤ ENNReal.ofReal c * recG`, then
`efDiv f recF p q ≤ ENNReal.ofReal c * efDiv g recG p q`. -/
theorem efDiv_mono_gen {f g : ℝ → ℝ} {recF recG : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (hfg : ∀ t, 0 ≤ t → f t ≤ c * g t) (hrec : recF ≤ ENNReal.ofReal c * recG)
    (p q : PMF X) : efDiv f recF p q ≤ ENNReal.ofReal c * efDiv g recG p q := by
  simp only [efDiv, efDivTerm_eq_efDivTerm₂]
  refine efDiv₂_mono_gen hc (fun t ht => hfg t ht.le) ?_ hrec p q
  rw [← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal (hfg 0 le_rfl)

/-- Joint convexity under mixtures for the generalized engine: for any mixing distribution
`μ : PMF ι` and families `p, q : ι → PMF X`,
`efDiv f recTop (μ.bind p) (μ.bind q) ≤ ∑' i, μ i * efDiv f recTop (p i) (q i)`. -/
theorem efDiv_bind_mixture_le {f : ℝ → ℝ} {recTop : ℝ≥0∞} (hg : IsFDivGen f recTop)
    (μ : PMF ι) (p q : ι → PMF X) :
    efDiv f recTop (μ.bind p) (μ.bind q) ≤ ∑' i, μ i * efDiv f recTop (p i) (q i) := by
  simp only [efDiv, efDivTerm_eq_efDivTerm₂]
  exact efDiv₂_bind_mixture_le hg.toOpen μ p q

/-- Markov-kernel data processing inequality for the generalized engine: applying a shared
Markov kernel `K : X → PMF Y` cannot increase `efDiv f recTop`. -/
theorem efDiv_bind_le {f : ℝ → ℝ} {recTop : ℝ≥0∞} (hg : IsFDivGen f recTop)
    (p q : PMF X) (K : X → PMF Y) :
    efDiv f recTop (p.bind K) (q.bind K) ≤ efDiv f recTop p q := by
  simp only [efDiv, efDivTerm_eq_efDivTerm₂]
  exact efDiv₂_bind_le hg.toOpen p q K

/-- Injective relabeling preserves `efDiv f recTop` for any generator `(f, recTop)`. -/
theorem efDiv_map_of_injective (f : ℝ → ℝ) (recTop : ℝ≥0∞) (p q : PMF X)
    {g : X → Y} (hg : Function.Injective g) :
    efDiv f recTop (p.map g) (q.map g) = efDiv f recTop p q := by
  have hzero (r : PMF X) (y : Y) (hy : y ∉ Set.range g) : (r.map g) y = 0 := by
    rw [_root_.PMF.apply_eq_zero_iff, _root_.PMF.support_map]
    exact fun ⟨x, _, hx⟩ => hy ⟨x, hx⟩
  rw [efDiv, efDiv, ← hg.tsum_eq fun y hy => by_contra fun hnot => by
    exact hy (by
      dsimp only
      rw [hzero p y hnot, hzero q y hnot, efDivTerm_zero_right, mul_zero])]
  exact tsum_congr fun x => by rw [map_apply_of_injective p hg x, map_apply_of_injective q hg x]

end Cslib.Probability.PMF
