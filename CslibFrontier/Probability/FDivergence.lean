/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.FDivergence.Basic
public import CslibFrontier.Probability.FDivergence.Generators
public import CslibFrontier.Probability.FDivergence.Limits
import CslibFrontier.Probability.FDivergence.Perspective
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Csiszár `f`-divergences for discrete probability distributions

Provides two layers over discrete probability distributions `p, q : PMF X` on arbitrary types `X`
(with no `[Fintype X]` or `[MeasurableSpace X]` assumptions):

1. **Generalized nonnegative-generator engine** (`CslibFrontier.Probability.FDivergence.Basic`,
   `CslibFrontier.Probability.FDivergence.Generators`): re-exported via `public import`, providing
   `IsFDivGen`, `efDivTerm`, `efDiv`, canonical generators (`tvGen`, `hockeyStickGen`,
   `chiSquareGen`, `hellingerSqGen`, `jensenShannonGen`), pointwise generator comparisons, and
   identification of total variation distance.
2. **Standard Csiszár `f`-divergence specialization**
   (`CslibFrontier.Probability.FDivergence.Limits` and this module): for any convex generator
   `f : ℝ → ℝ` on `(0, ∞)` with `f 1 = 0` — allowing signed generators (such as `t ↦ t * log t` or
   `t ↦ -log t`) as well as infinite boundary limits `f(0⁺) = +∞` (such as reverse KL
   `t - 1 - log t`, reverse `χ²` `(t - 1)² / t`, and perspective duals `t · f(1/t)` whenever
   `f'(∞) = +∞`). Both boundary limits `fDivZeroLim f` and `fDivRecSlope f` are certified in
   `EReal`, and `stdFDiv f p q : EReal` sums the raw signed perspective terms directly, yielding
   Gibbs nonnegativity (`stdFDiv_nonneg`), affine-shift invariance (`stdFDiv_add_linear`),
   perspective duality (`stdFDiv_perspective`), disjoint-support evaluation (`stdFDiv_of_disjoint`),
   vanishing and strict-convexity-at-`1` definiteness (`stdFDiv_self`, `stdFDiv_eq_zero_iff`),
   joint convexity under mixtures (`stdFDiv_bind_mixture_le`), data processing (`stdFDiv_bind_le`,
   `stdFDiv_map_le`), and pointwise generator monotonicity (`stdFDiv_mono_gen`), matching
   [PolyanskiyWu2025, §7.1–§7.2] and [SasonVerdu2016, §II-B, §III] for discrete distributions.

## Main definitions

* `Cslib.Probability.PMF.stdFDivTerm`: signed `EReal`-valued perspective term with exact boundary
  conventions at `u = 0` (`fDivZeroLim f`) and `v = 0` (`fDivRecSlope f`).
* `Cslib.Probability.PMF.stdFDiv`: standard `EReal`-valued Csiszár `f`-divergence defined from
  the positive and negative parts of `stdFDivTerm f (p x) (q x)`.

## Main results

* `Cslib.Probability.PMF.tendsto_fDivZeroLim`, `Cslib.Probability.PMF.fDivZeroLim_eq_of_tendsto`,
  `Cslib.Probability.PMF.tendsto_fDivRecSlope`,
  `Cslib.Probability.PMF.fDivRecSlope_eq_of_tendsto`,
  `Cslib.Probability.PMF.fDivRecSlope_perspective`: checked boundary limits at `0⁺` and `∞`.
* `Cslib.Probability.PMF.stdFDiv_eq_sum`, `Cslib.Probability.PMF.stdFDiv_eq_coe_efDiv`,
  `Cslib.Probability.PMF.stdFDiv_of_disjoint`: finite-support evaluation, bridge to `efDiv`, and
  disjoint-support formula `stdFDiv f p q = fDivZeroLim f + fDivRecSlope f`.
* `Cslib.Probability.PMF.stdFDiv_nonneg`, `Cslib.Probability.PMF.stdFDiv_add_linear`,
  `Cslib.Probability.PMF.stdFDiv_perspective`, `Cslib.Probability.PMF.stdFDiv_self`,
  `Cslib.Probability.PMF.stdFDiv_eq_zero_iff`: Gibbs' nonnegativity, affine-shift invariance,
  perspective duality `D_{f*}(p ‖ q) = D_f(q ‖ p)`, vanishing, and definiteness under strict
  convexity at `1`.
* `Cslib.Probability.PMF.stdFDiv_bind_mixture_le`,
  `Cslib.Probability.PMF.stdFDiv_bind_mixture_fin_le`: joint convexity under mixtures.
* `Cslib.Probability.PMF.stdFDiv_bind_le`, `Cslib.Probability.PMF.stdFDiv_map_le`:
  Markov-kernel data processing and deterministic post-processing.
* `Cslib.Probability.PMF.stdFDiv_mono_gen`: standard pointwise generator monotonicity
  `f ≤ c · g` on `(0, ∞) ⇒ stdFDiv f ≤ c · stdFDiv g`.

## References

* [I. Csiszár, *Information-Type Measures of Difference of Probability Distributions and Indirect
  Observations*][Csiszar1967]
* [Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*][PolyanskiyWu2025]
* [I. Sason and S. Verdú, *$f$-Divergence Inequalities*][SasonVerdu2016]
-/

public section

open scoped ENNReal

namespace Cslib.Probability.PMF

variable {X Y ι : Type*}

/-! ### Checked boundary limits at `0⁺` and `∞` -/

private theorem ereal_iSup_eq_coe_of_bddAbove {α : Type*} [Nonempty α] {g : α → ℝ}
    (hbdd : BddAbove (Set.range g)) :
    (⨆ a : α, (g a : EReal)) = ((sSup (Set.range g) : ℝ) : EReal) := by
  refine le_antisymm (iSup_le fun a => EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨a, rfl⟩)) ?_
  match hS : (⨆ a : α, (g a : EReal)) with
  | ⊥ =>
      obtain ⟨a₀⟩ := ‹Nonempty α›
      exact absurd (hS ▸ le_iSup (fun a => (g a : EReal)) a₀) (not_le.mpr (EReal.bot_lt_coe _))
  | ⊤ => exact le_top
  | (r : ℝ) =>
      obtain ⟨a₀⟩ := ‹Nonempty α›
      refine EReal.coe_le_coe_iff.mpr (csSup_le ⟨g a₀, a₀, rfl⟩ fun _ ⟨a, ha⟩ => ?_)
      rw [← ha]
      have hle := le_iSup (fun b => (g b : EReal)) a
      rw [hS] at hle
      exact EReal.coe_le_coe_iff.mp hle

private theorem ereal_iSup_eq_top_of_not_bddAbove {α : Type*} [Nonempty α] {g : α → ℝ}
    (hnb : ¬ BddAbove (Set.range g)) : (⨆ a : α, (g a : EReal)) = ⊤ := by
  match hS : (⨆ a : α, (g a : EReal)) with
  | ⊥ =>
      obtain ⟨a₀⟩ := ‹Nonempty α›
      exact absurd (hS ▸ le_iSup (fun a => (g a : EReal)) a₀) (not_le.mpr (EReal.bot_lt_coe _))
  | ⊤ => rfl
  | (r : ℝ) =>
      obtain ⟨_, ⟨a, rfl⟩, hlt⟩ := not_bddAbove_iff.mp hnb r
      have hle := EReal.coe_le_coe_iff.mp (hS ▸ le_iSup (fun b => (g b : EReal)) a)
      linarith

private theorem rev_secant_anti_Ioo {f : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ioi 0) f)
    {x y : ℝ} (hx : 0 < x) (hy : y < 1) (hxy : x ≤ y) :
    (f y - f 1) / (1 - y) ≤ (f x - f 1) / (1 - x) := by
  have hsec := hconv.secant_mono (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr hx)
    (Set.mem_Ioi.mpr (hx.trans_le hxy)) (by linarith) (by linarith) hxy
  have hx' : (f x - f 1) / (1 - x) = -((f x - f 1) / (x - 1)) := by
    rw [← div_neg, neg_sub]
  have hy' : (f y - f 1) / (1 - y) = -((f y - f 1) / (y - 1)) := by
    rw [← div_neg, neg_sub]
  linarith

/-- **Right limit at `0⁺`** [PolyanskiyWu2025, §7.1, Definition 7.1, Remark 7.1;
SasonVerdu2016, §II-B, Definition 3, eq. (33)]: for any convex `f` on `(0, ∞)`,
`(f t : EReal) → fDivZeroLim f` as `t → 0⁺`. -/
theorem tendsto_fDivZeroLim {f : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ioi 0) f) :
    Filter.Tendsto (fun t : ℝ => (f t : EReal)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (fDivZeroLim f)) := by
  set q : Set.Ioo (0 : ℝ) 1 → ℝ := fun t => (f t.val - f 1) / (1 - t.val)
  have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  have hrel (t : ℝ) (ht : t < 1) : f t = f 1 + (1 - t) * ((f t - f 1) / (1 - t)) := by
    field_simp [show 1 - t ≠ 0 by linarith]
    ring
  by_cases hbdd : BddAbove (Set.range q)
  · set M : ℝ := sSup (Set.range q)
    have hq_tend : Filter.Tendsto (fun t : ℝ => (f t - f 1) / (1 - t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds M) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨_, ⟨t₀, rfl⟩, hlt⟩ :=
        exists_lt_of_lt_csSup (Set.range_nonempty q) (sub_lt_self M hε)
      filter_upwards [Ioo_mem_nhdsGT t₀.property.1] with t ht
      have ht1 : t < 1 := ht.2.trans t₀.property.2
      rw [Real.dist_eq, abs_lt]
      constructor
      · linarith [rev_secant_anti_Ioo hconv ht.1 t₀.property.2 ht.2.le]
      · linarith [le_csSup hbdd ⟨⟨t, ht.1, ht1⟩, rfl⟩]
    have hf_tend : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 1 + M)) := by
      have h1 : Filter.Tendsto (fun t : ℝ => 1 - t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - 0)) :=
        (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hcomb : Filter.Tendsto (fun t : ℝ => f 1 + (1 - t) * ((f t - f 1) / (1 - t)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 1 + (1 - 0) * M)) :=
        tendsto_const_nhds.add (h1.mul hq_tend)
      rw [sub_zero, one_mul] at hcomb
      exact hcomb.congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht => (hrel t ht.2).symm)
    have hlim_eq : fDivZeroLim f = ((f 1 + M : ℝ) : EReal) := by
      rw [fDivZeroLim, ereal_iSup_eq_coe_of_bddAbove hbdd, EReal.coe_add]
    rw [hlim_eq]
    exact EReal.tendsto_coe.mpr hf_tend
  · have hlim_top : fDivZeroLim f = ⊤ := by
      rw [fDivZeroLim, ereal_iSup_eq_top_of_not_bddAbove hbdd,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    rw [hlim_top, EReal.tendsto_nhds_top_iff_real]
    intro B
    set B' : ℝ := max 0 (2 * (B - f 1))
    obtain ⟨_, ⟨t₀, rfl⟩, hlt⟩ := not_bddAbove_iff.mp hbdd B'
    have hmin : 0 < min t₀.val (1 / 2) := lt_min t₀.property.1 (by norm_num)
    filter_upwards [Ioo_mem_nhdsGT hmin] with t ht
    have ht_t0 : t ≤ t₀.val := (ht.2.trans_le (min_le_left _ _)).le
    have ht_half : t ≤ 1 / 2 := (ht.2.trans_le (min_le_right _ _)).le
    have hqt : B' < (f t - f 1) / (1 - t) :=
      hlt.trans_le (rev_secant_anti_Ioo hconv ht.1 t₀.property.2 ht_t0)
    have hB'0 : 0 ≤ B' := le_max_left _ _
    have hB'1 : 2 * (B - f 1) ≤ B' := le_max_right _ _
    have hft : B < f t := by
      rw [hrel t (by linarith)]
      nlinarith
    exact EReal.coe_lt_coe_iff.mpr hft

/-- Uniqueness characterization of `fDivZeroLim`: if `(f t : EReal) → r` as `t → 0⁺`, then
`fDivZeroLim f = r`. -/
theorem fDivZeroLim_eq_of_tendsto {f : ℝ → ℝ} {r : EReal} (hconv : ConvexOn ℝ (Set.Ioi 0) f)
    (hr : Filter.Tendsto (fun t : ℝ => (f t : EReal)) (nhdsWithin 0 (Set.Ioi 0)) (nhds r)) :
    fDivZeroLim f = r :=
  tendsto_nhds_unique (tendsto_fDivZeroLim hconv) hr

/-- **Asymptotic slope limit** [PolyanskiyWu2025, §7.1, Definition 7.1, eq. (7.2), Remark 7.1;
SasonVerdu2016, §II-B, eq. (35)]: for any convex `f` on `(0, ∞)`,
`((f t / t : ℝ) : EReal) → fDivRecSlope f` as `t → ∞`. Derived from `tendsto_fDivZeroLim` via
perspective duality. -/
theorem tendsto_fDivRecSlope {f : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ioi 0) f) :
    Filter.Tendsto (fun t : ℝ => ((f t / t : ℝ) : EReal)) Filter.atTop
      (nhds (fDivRecSlope f)) := by
  let g : ℝ → ℝ := fun t => f t - f 1
  have hg : IsStdFDivGen g :=
    ⟨hconv.add (convexOn_const (-f 1) (convex_Ioi 0)) |>.congr fun _ _ => (sub_eq_add_neg _ _).symm,
      sub_self _⟩
  have hrec_eq : fDivRecSlope g = fDivRecSlope f := by
    simp only [fDivRecSlope, g, sub_self, sub_zero]
  have hlim_g : Filter.Tendsto (fun t : ℝ => ((t⁻¹ * g (1 / t⁻¹) : ℝ) : EReal))
      Filter.atTop (nhds (fDivRecSlope f)) := by
    have h0 := (tendsto_fDivZeroLim hg.perspective.convexOn).comp tendsto_inv_atTop_nhdsGT_zero
    rwa [fDivZeroLim_perspective hg, hrec_eq] at h0
  have hlim_c : Filter.Tendsto (fun t : ℝ => ((f 1 / t : ℝ) : EReal)) Filter.atTop (nhds 0) :=
    EReal.tendsto_coe.mpr (tendsto_const_nhds.div_atTop Filter.tendsto_id)
  have hcont : ContinuousAt (fun p : EReal × EReal => p.1 + p.2) (fDivRecSlope f, 0) :=
    EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot 0)) (Or.inr (EReal.coe_ne_top 0))
  have hsum := hcont.tendsto.comp (hlim_g.prodMk_nhds hlim_c)
  rw [add_zero] at hsum
  refine hsum.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun t ht => ?_)
  dsimp only [Function.comp_def, g]
  rw [← EReal.coe_add, one_div, inv_inv]
  congr 1
  field_simp [ht.ne']
  ring

/-- Uniqueness characterization of `fDivRecSlope`: if `((f t / t : ℝ) : EReal) → r` as `t → ∞`,
then `fDivRecSlope f = r`. -/
theorem fDivRecSlope_eq_of_tendsto {f : ℝ → ℝ} {r : EReal} (hconv : ConvexOn ℝ (Set.Ioi 0) f)
    (hr : Filter.Tendsto (fun t : ℝ => ((f t / t : ℝ) : EReal)) Filter.atTop (nhds r)) :
    fDivRecSlope f = r :=
  tendsto_nhds_unique (tendsto_fDivRecSlope hconv) hr

/-- The asymptotic slope of the perspective dual `f*(t) = t * f(1 / t)` equals `fDivZeroLim f`. -/
theorem fDivRecSlope_perspective {f : ℝ → ℝ} (hf : IsStdFDivGen f) :
    fDivRecSlope (fun t => t * f (1 / t)) = fDivZeroLim f := by
  have h1 := fDivZeroLim_perspective hf.perspective
  have h3 : fDivZeroLim (fun t => t * ((1 / t) * f (1 / (1 / t)))) = fDivZeroLim f := by
    refine fDivZeroLim_eq_of_tendsto hf.perspective.perspective.convexOn ?_
    refine (tendsto_fDivZeroLim hf.convexOn).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [one_div_one_div]
    congr 1
    field_simp [ht.ne']
  rw [← h3, h1]

private theorem fDivZeroLim_nonneg {g : ℝ → ℝ} (hg : IsStdFDivGen g)
    (hnn : ∀ t, 0 < t → 0 ≤ g t) : 0 ≤ fDivZeroLim g :=
  ge_of_tendsto (tendsto_fDivZeroLim hg.convexOn)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => EReal.coe_nonneg.mpr (hnn t ht))

private theorem fDivRecSlope_nonneg {g : ℝ → ℝ} (hg : IsStdFDivGen g)
    (hnn : ∀ t, 0 < t → 0 ≤ g t) : 0 ≤ fDivRecSlope g :=
  ge_of_tendsto (tendsto_fDivRecSlope hg.convexOn)
    ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun t ht =>
      EReal.coe_nonneg.mpr (div_nonneg (hnn t ht) ht.le))

/-! ### Nonnegative open-domain bridge -/

/-- Any nonnegative standard generator `g` on `(0, ∞)` is admissible for the internal two-boundary
nonnegative perspective engine with exact boundary limits `g(0⁺)` and `g'(∞)`. -/
private theorem isNonnegOpenFDivGen_of_nonneg {g : ℝ → ℝ} (hg : IsStdFDivGen g)
    (hnn : ∀ t, 0 < t → 0 ≤ g t) :
    IsNonnegOpenFDivGen g (fDivZeroLim g).toENNReal (fDivRecSlope g).toENNReal where
  convexOn := hg.convexOn
  nonneg := hnn
  zeroVal_ge := fun r m hr hm => by
    have hz_coe : (((fDivZeroLim g).toENNReal : ℝ≥0∞) : EReal) = fDivZeroLim g :=
      EReal.coe_toENNReal (fDivZeroLim_nonneg hg hnn)
    have hlim_le : ((g r - m * r : ℝ) : EReal) ≤ fDivZeroLim g := by
      have h1 : Filter.Tendsto (fun t : ℝ => ((g r + m * (t - r) : ℝ) : EReal))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((g r - m * r : ℝ) : EReal)) := by
        refine EReal.tendsto_coe.mpr ?_
        have h : Filter.Tendsto (fun t : ℝ => g r + m * (t - r))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (g r + m * (0 - r))) :=
          (((continuous_id.sub continuous_const).const_mul m).const_add
            (g r)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa [sub_eq_add_neg, mul_neg] using h
      exact le_of_tendsto_of_tendsto h1 (tendsto_fDivZeroLim hg.convexOn)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht =>
          EReal.coe_le_coe_iff.mpr (hm t ht))
    rcases eq_or_ne (fDivZeroLim g).toENNReal ⊤ with htop | hfin
    · rw [htop, top_add]
      exact le_top
    · set z : ℝ := ((fDivZeroLim g).toENNReal).toReal
      have hz_nn : 0 ≤ z := ENNReal.toReal_nonneg
      have hz_ofReal : ENNReal.ofReal z = (fDivZeroLim g).toENNReal := ENNReal.ofReal_toReal hfin
      have hz_ereal : (z : EReal) = fDivZeroLim g := by
        rw [← hz_coe, ← hz_ofReal, EReal.coe_ennreal_ofReal, max_eq_left hz_nn]
      have hleR : g r - m * r ≤ z := EReal.coe_le_coe_iff.mp (hz_ereal ▸ hlim_le)
      have hm_eq := (max_zero_sub_eq_self m).symm
      rw [← hz_ofReal, ← ENNReal.ofReal_add hz_nn (mul_nonneg (le_max_right m 0) hr.le)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
  recTop_le := fun t h ht hh => by
    rcases hh.eq_or_lt with rfl | hh_pos
    · simp
    rcases eq_or_ne (fDivRecSlope g).toENNReal ⊤ with htop | hfin
    · rw [htop, ENNReal.top_mul (ENNReal.ofReal_pos.mpr hh_pos).ne', add_top]
      exact le_top
    have hs_coe : (((fDivRecSlope g).toENNReal : ℝ≥0∞) : EReal) = fDivRecSlope g :=
      EReal.coe_toENNReal (fDivRecSlope_nonneg hg hnn)
    set L : ℝ := ((fDivRecSlope g).toENNReal).toReal
    have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
    have hL_ofReal : ENNReal.ofReal L = (fDivRecSlope g).toENNReal := ENNReal.ofReal_toReal hfin
    have hL_ereal : (L : EReal) = fDivRecSlope g := by
      rw [← hs_coe, ← hL_ofReal, EReal.coe_ennreal_ofReal, max_eq_left hL_nn]
    have hgt_tend : Filter.Tendsto (fun u : ℝ => g u / u) Filter.atTop (nhds L) := by
      have h1 := tendsto_fDivRecSlope hg.convexOn
      rw [← hL_ereal] at h1
      exact EReal.tendsto_coe.mp h1
    have hsec_tend : Filter.Tendsto (fun u : ℝ => (g u - g t) / (u - t)) Filter.atTop (nhds L) := by
      have hdiv_ut : Filter.Tendsto (fun u : ℝ => 1 - t / u) Filter.atTop (nhds (1 : ℝ)) := by
        simpa only [sub_zero, id_eq] using
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (a := t) Filter.tendsto_id)
      have hsub_atTop : Filter.Tendsto (fun u : ℝ => u - t) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right Filter.atTop (-t) Filter.tendsto_id
      have hcomb : Filter.Tendsto
          (fun u : ℝ => (g u / u) / (1 - t / u) - g t / (u - t)) Filter.atTop
          (nhds (L / 1 - 0)) :=
        (hgt_tend.div hdiv_ut one_ne_zero).sub (tendsto_const_nhds.div_atTop hsub_atTop)
      rw [div_one, sub_zero] at hcomb
      refine hcomb.congr' ((Filter.eventually_gt_atTop (t + 1)).mono fun u hu => ?_)
      have hu0 : u ≠ 0 := by linarith
      have hut : u - t ≠ 0 := by linarith
      field_simp [hu0, hut]
    have hle_L : (g (t + h) - g t) / h ≤ L := by
      refine ge_of_tendsto hsec_tend ((Filter.eventually_gt_atTop (t + h)).mono fun u hu => ?_)
      have hsec := hg.convexOn.secant_mono (Set.mem_Ioi.mpr ht)
        (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith))
        (by linarith) (by linarith) hu.le
      simpa only [add_sub_cancel_left] using hsec
    have hsub : g (t + h) ≤ g t + L * h := by linarith [(div_le_iff₀ hh_pos).mp hle_L]
    rw [← hL_ofReal, ← ENNReal.ofReal_mul hL_nn,
      ← ENNReal.ofReal_add (hnn t ht) (mul_nonneg hL_nn hh_pos.le)]
    exact ENNReal.ofReal_le_ofReal hsub

/-! ### Standard Csiszár `f`-divergence definitions and normal form -/

/-- Signed `EReal`-valued perspective term `v · f(u / v)` for a standard Csiszár `f`-divergence
generator `f`, using the exact boundary conventions [PolyanskiyWu2025, §7.1, Definition 7.1,
Remark 7.1; SasonVerdu2016, §II-B, Definition 3, eqs. (33)–(37)]:
* `0 · f(0 / 0) = 0`,
* `0 · f(u / 0) = u · f'(∞)` (`fDivRecSlope f`) when `u > 0`,
* `v · f(0 / v) = v · f(0⁺)` (`fDivZeroLim f`) when `v > 0`,
* `v · f(u / v)` when `u > 0` and `v > 0`. -/
noncomputable def stdFDivTerm (f : ℝ → ℝ) (u v : ℝ≥0∞) : EReal :=
  open Classical in
  if v = 0 then
    if u = 0 then 0 else (u : EReal) * fDivRecSlope f
  else if u = 0 then
    (v : EReal) * fDivZeroLim f
  else
    (v : EReal) * (f (u.toReal / v.toReal) : EReal)

@[simp]
theorem stdFDivTerm_zero_zero (f : ℝ → ℝ) : stdFDivTerm f 0 0 = 0 := by
  classical
  simp [stdFDivTerm]

theorem stdFDivTerm_zero_right (f : ℝ → ℝ) {u : ℝ≥0∞} (hu : u ≠ 0) :
    stdFDivTerm f u 0 = (u : EReal) * fDivRecSlope f := by
  classical
  simp [stdFDivTerm, hu]

theorem stdFDivTerm_zero_left (f : ℝ → ℝ) {v : ℝ≥0∞} (hv : v ≠ 0) :
    stdFDivTerm f 0 v = (v : EReal) * fDivZeroLim f := by
  classical
  simp [stdFDivTerm, hv]

theorem stdFDivTerm_of_ne_zero (f : ℝ → ℝ) {u v : ℝ≥0∞} (hu : u ≠ 0) (hv : v ≠ 0) :
    stdFDivTerm f u v = (v : EReal) * (f (u.toReal / v.toReal) : EReal) := by
  classical
  simp [stdFDivTerm, hu, hv]

/-- Standard Csiszár `f`-divergence `D_f(p ‖ q) ∈ EReal` of discrete distributions `p, q : PMF X`
for any convex generator `f : ℝ → ℝ` on `(0, ∞)` with `f 1 = 0` [PolyanskiyWu2025, §7.1,
Definition 7.1, eq. (7.2), Remark 7.1; SasonVerdu2016, §II-B, Definition 3, eqs. (33)–(37)].
Defined directly as the positive-part minus negative-part sum of the raw signed perspective terms
`stdFDivTerm f (p x) (q x)`, supporting both signed generators (e.g. `t ↦ t * log t`) and
infinite right limits `f(0⁺) = +∞` (e.g. `t ↦ -log t` or `t ↦ (t - 1)² / t`). -/
noncomputable def stdFDiv (f : ℝ → ℝ) (p q : PMF X) : EReal :=
  ((∑' x, (stdFDivTerm f (p x) (q x)).toENNReal : ℝ≥0∞) : EReal) -
    ((∑' x, (-stdFDivTerm f (p x) (q x)).toENNReal : ℝ≥0∞) : EReal)

private theorem ereal_coe_mul_add_pos {a : ℝ} (ha : 0 < a) (y : ℝ≥0∞) (c : ℝ) :
    ((a : ℝ) : EReal) * ((y : EReal) + (c : EReal)) =
      ((ENNReal.ofReal a * y : ℝ≥0∞) : EReal) + ((a * c : ℝ) : EReal) := by
  rcases eq_or_ne y ⊤ with rfl | hy
  · rw [EReal.coe_ennreal_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
      EReal.mul_top_of_pos (EReal.coe_pos.mpr ha),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne', EReal.coe_ennreal_top,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  · rw [← ENNReal.ofReal_toReal hy, ← ENNReal.ofReal_mul ha.le, EReal.coe_ennreal_ofReal,
      EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg,
      max_eq_left (mul_nonneg ha.le ENNReal.toReal_nonneg), ← EReal.coe_add, ← EReal.coe_mul,
      ← EReal.coe_add]
    congr 1
    ring

private theorem ereal_coe_finset_sum {α : Type*} (s : Finset α) (g : α → ℝ) :
    ((∑ x ∈ s, g x : ℝ) : EReal) = ∑ x ∈ s, (g x : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private theorem ereal_coe_ennreal_finset_sum {α : Type*} (s : Finset α) (g : α → ℝ≥0∞) :
    ((∑ x ∈ s, g x : ℝ≥0∞) : EReal) = ∑ x ∈ s, (g x : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_ennreal_add, ih]

private theorem ereal_coe_sub_add_coe_add (a b : ℝ≥0∞) (c : ℝ) :
    ((a : EReal) - (c : EReal)) + ((b : EReal) + (c : EReal)) = ((a + b : ℝ≥0∞) : EReal) := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · have hne : (b : EReal) + (c : EReal) ≠ ⊥ := by
      rcases eq_or_ne b ⊤ with rfl | hb
      · rw [EReal.coe_ennreal_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        exact top_ne_bot
      · rw [← EReal.coe_ennreal_toReal hb, ← EReal.coe_add]
        exact EReal.coe_ne_bot _
    rw [EReal.coe_ennreal_top, top_add, EReal.coe_ennreal_top,
      EReal.top_sub_coe, EReal.top_add_of_ne_bot hne]
  · rcases eq_or_ne b ⊤ with rfl | hb
    · rw [← EReal.coe_ennreal_toReal ha, ← EReal.coe_sub, EReal.coe_ennreal_top,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        add_top, EReal.coe_ennreal_top]
    · rw [← EReal.coe_ennreal_toReal ha, ← EReal.coe_ennreal_toReal hb,
        ← EReal.coe_ennreal_toReal (ENNReal.add_ne_top.mpr ⟨ha, hb⟩), ENNReal.toReal_add ha hb,
        ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add]
      congr 1
      ring

private theorem ereal_toENNReal_add_ofReal_neg (y : ℝ≥0∞) (d : ℝ) :
    ((y : EReal) + (d : EReal)).toENNReal + ENNReal.ofReal (-d) =
      y + (-((y : EReal) + (d : EReal))).toENNReal + ENNReal.ofReal d ∧
    (-((y : EReal) + (d : EReal))).toENNReal ≤ ENNReal.ofReal (-d) := by
  rcases eq_or_ne y ⊤ with rfl | hy
  · simp [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  · set r : ℝ := y.toReal
    have hr : 0 ≤ r := ENNReal.toReal_nonneg
    rw [← EReal.coe_ennreal_toReal hy, ← EReal.coe_add, ← EReal.coe_neg, EReal.real_coe_toENNReal,
      EReal.real_coe_toENNReal, show y = ENNReal.ofReal r from (ENNReal.ofReal_toReal hy).symm,
      ENNReal.toReal_ofReal hr]
    refine ⟨?_, ENNReal.ofReal_le_ofReal (by linarith)⟩
    rcases le_or_gt 0 (r + d) with h1 | h1 <;> rcases le_or_gt 0 d with h2 | h2
    · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h2),
        ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h1), add_zero, add_zero,
        ← ENNReal.ofReal_add hr h2]
    · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h1), ENNReal.ofReal_of_nonpos h2.le,
        add_zero, add_zero, ← ENNReal.ofReal_add h1 (neg_nonneg.mpr h2.le), add_neg_cancel_right]
    · linarith
    · rw [ENNReal.ofReal_of_nonpos h1.le, ENNReal.ofReal_of_nonpos h2.le,
        zero_add, add_zero, ← ENNReal.ofReal_add hr (neg_nonneg.mpr h1.le)]
      congr 1
      ring

private theorem tsum_ofReal_mul_sub_eq (c : ℝ) (p q : PMF X) :
    (∑' x, ENNReal.ofReal (c * ((p x).toReal - (q x).toReal))) =
      (∑' x, ENNReal.ofReal (-(c * ((p x).toReal - (q x).toReal)))) ∧
    (∑' x, ENNReal.ofReal (-(c * ((p x).toReal - (q x).toReal)))) ≠ ⊤ := by
  have hnonneg (k : ℝ) (hk : 0 ≤ k) (r s : PMF X) :
      (∑' x, ENNReal.ofReal (k * ((r x).toReal - (s x).toReal))) =
        (∑' x, ENNReal.ofReal (k * ((s x).toReal - (r x).toReal))) ∧
      (∑' x, ENNReal.ofReal (k * ((s x).toReal - (r x).toReal))) ≠ ⊤ := by
    have hterm (u v : PMF X) (x : X) :
        ENNReal.ofReal (k * ((u x).toReal - (v x).toReal)) = ENNReal.ofReal k * (u x - v x) := by
      rw [ENNReal.ofReal_mul hk]
      congr 1
      rcases le_or_gt (u x) (v x) with h | h
      · rw [tsub_eq_zero_of_le h, ENNReal.ofReal_eq_zero, sub_nonpos]
        ennreal_to_real using h
      · rw [← ENNReal.toReal_sub_of_le h.le (u.apply_ne_top x),
          ENNReal.ofReal_toReal (ENNReal.sub_ne_top (u.apply_ne_top x))]
    simp_rw [hterm, ENNReal.tsum_mul_left]
    have hfin : ∑' x, (s x - r x) ≠ ⊤ :=
      ne_top_of_le_ne_top (s.tsum_coe.trans_ne ENNReal.one_ne_top)
        (tsum_le_tsum fun x => tsub_le_self)
    exact ⟨by rw [tsum_tsub_comm r s], ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin⟩
  rcases le_or_gt 0 c with hc | hc
  · simpa only [← mul_neg, neg_sub] using hnonneg c hc p q
  · simpa only [neg_mul, neg_neg, ← mul_neg, neg_sub] using hnonneg (-c) (by linarith) q p

/-- Supporting-line normal-form identity: for any standard generator `f` and any subgradient `c`
at `1` (`∀ t > 0, c * (t - 1) ≤ f t`), `stdFDiv f p q` equals the `EReal`-coerced nonnegative
two-boundary perspective sum of `g(t) = f(t) - c * (t - 1)`. -/
private theorem stdFDiv_eq_efDiv₂_of_subgradient {f : ℝ → ℝ} (hf : IsStdFDivGen f) {c : ℝ}
    (hc : ∀ t, 0 < t → c * (t - 1) ≤ f t) (p q : PMF X) :
    let g : ℝ → ℝ := fun t => f t - c * (t - 1)
    stdFDiv f p q =
      ((∑' x, efDivTerm₂ g (fDivZeroLim g).toENNReal (fDivRecSlope g).toENNReal (p x) (q x) :
        ℝ≥0∞) : EReal) := by
  intro g
  have hg_eq : g = fun t => f t + (-c) * (t - 1) :=
    funext fun t => by simp only [g, neg_mul, ← sub_eq_add_neg]
  have hg_std : IsStdFDivGen g := hg_eq ▸ hf.add_linear (-c)
  have hg_nn : ∀ t, 0 < t → 0 ≤ g t := fun t ht => sub_nonneg.mpr (hc t ht)
  set g0 : ℝ≥0∞ := (fDivZeroLim g).toENNReal
  set gInf : ℝ≥0∞ := (fDivRecSlope g).toENNReal
  have hg0_coe : (g0 : EReal) = fDivZeroLim g :=
    EReal.coe_toENNReal (fDivZeroLim_nonneg hg_std hg_nn)
  have hgInf_coe : (gInf : EReal) = fDivRecSlope g :=
    EReal.coe_toENNReal (fDivRecSlope_nonneg hg_std hg_nn)
  have hf0_eq : fDivZeroLim f = (g0 : EReal) + ((-c : ℝ) : EReal) := by
    have h := fDivZeroLim_add_linear f (-c)
    rw [← hg_eq, ← hg0_coe, EReal.coe_neg, sub_eq_add_neg, neg_neg] at h
    rw [h, EReal.coe_neg, ← sub_eq_add_neg, EReal.add_sub_cancel_right]
  have hfInf_eq : fDivRecSlope f = (gInf : EReal) + (c : EReal) := by
    have h := fDivRecSlope_add_linear f (-c)
    rw [← hg_eq, ← hgInf_coe, EReal.coe_neg] at h
    rw [h, ← sub_eq_add_neg, EReal.sub_add_cancel]
  set d : X → ℝ := fun x => c * ((p x).toReal - (q x).toReal)
  have hterm (x : X) :
      stdFDivTerm f (p x) (q x) = (efDivTerm₂ g g0 gInf (p x) (q x) : EReal) + (d x : EReal) := by
    rcases eq_or_ne (q x) 0 with hqx | hqx
    · rcases eq_or_ne (p x) 0 with hpx | hpx
      · simp [hqx, hpx, d, efDivTerm₂_zero_right]
      · have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
        rw [hqx, stdFDivTerm_zero_right f hpx, efDivTerm₂_zero_right, hfInf_eq,
          ← EReal.coe_ennreal_toReal (p.apply_ne_top x), ereal_coe_mul_add_pos hp_pos gInf c,
          ENNReal.ofReal_toReal (p.apply_ne_top x), mul_comm (p x) gInf]
        simp only [d, hqx, ENNReal.toReal_zero, sub_zero, mul_comm]
    · rcases eq_or_ne (p x) 0 with hpx | hpx
      · have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
        rw [hpx, stdFDivTerm_zero_left f hqx, efDivTerm₂_zero_left _ _ _ hqx, hf0_eq,
          ← EReal.coe_ennreal_toReal (q.apply_ne_top x), ereal_coe_mul_add_pos hq_pos g0 (-c),
          ENNReal.ofReal_toReal (q.apply_ne_top x), mul_comm (q x) g0]
        simp only [d, hpx, ENNReal.toReal_zero, zero_sub, mul_neg, neg_mul, mul_comm]
      · have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
        have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
        rw [stdFDivTerm_of_ne_zero f hpx hqx, efDivTerm₂_of_ne_zero g g0 gInf hpx hqx,
          EReal.coe_ennreal_mul, ← EReal.coe_ennreal_toReal (q.apply_ne_top x),
          EReal.coe_ennreal_ofReal, max_eq_left (hg_nn _ (div_pos hp_pos hq_pos)),
          ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
        congr 1
        dsimp only [g, d]
        field_simp [hq_pos.ne']
        ring
  obtain ⟨hd_eq, hd_fin⟩ := tsum_ofReal_mul_sub_eq c p q
  have hpos_eq : (∑' x, (stdFDivTerm f (p x) (q x)).toENNReal) =
      (∑' x, efDivTerm₂ g g0 gInf (p x) (q x)) +
        (∑' x, (-stdFDivTerm f (p x) (q x)).toENNReal) := by
    refine (ENNReal.add_left_inj hd_fin).mp ?_
    change (∑' x, (stdFDivTerm f (p x) (q x)).toENNReal) + (∑' x, ENNReal.ofReal (-d x)) = _
    conv_rhs => rw [← hd_eq]
    rw [← tsum_add, ← tsum_add, ← tsum_add]
    exact tsum_congr fun x => by
      rw [hterm x]
      exact (ereal_toENNReal_add_ofReal_neg _ _).1
  have hneg_fin : (∑' x, (-stdFDivTerm f (p x) (q x)).toENNReal) ≠ ⊤ :=
    ne_top_of_le_ne_top hd_fin (tsum_le_tsum fun x => by
      rw [hterm x]
      exact (ereal_toENNReal_add_ofReal_neg _ _).2)
  rw [stdFDiv, hpos_eq, EReal.coe_ennreal_add, ← EReal.coe_ennreal_toReal hneg_fin,
    EReal.add_sub_cancel_right]

/-- Canonical nonnegative normal form `g(t) = f(t) - f'₊(1) * (t - 1)` of a standard generator
together with its boundary limits. -/
private structure NormGen (f : ℝ → ℝ) where
  m : ℝ
  g : ℝ → ℝ
  g0 : ℝ≥0∞
  gInf : ℝ≥0∞
  hf : IsStdFDivGen f
  hm : ∀ t, 0 < t → m * (t - 1) ≤ f t
  hg_def : g = fun t => f t - m * (t - 1)
  hg_add : g = fun t => f t + (-m) * (t - 1)
  hg_std : IsStdFDivGen g
  hg_nn : ∀ t, 0 < t → 0 ≤ g t
  hg0_def : g0 = (fDivZeroLim g).toENNReal
  hgInf_def : gInf = (fDivRecSlope g).toENNReal

private noncomputable def normGen {f : ℝ → ℝ} (hf : IsStdFDivGen f) : NormGen f :=
  let m : ℝ := derivWithin f (Set.Ioi 1) 1
  let g : ℝ → ℝ := fun t => f t - m * (t - 1)
  have hm : ∀ t, 0 < t → m * (t - 1) ≤ f t := fun t ht => by
    simpa [hf.map_one] using subgradient_Ioi hf.convexOn zero_lt_one t ht
  have hg_add : g = fun t => f t + (-m) * (t - 1) :=
    funext fun t => by simp only [g, neg_mul, ← sub_eq_add_neg]
  { m, g, g0 := (fDivZeroLim g).toENNReal, gInf := (fDivRecSlope g).toENNReal, hf, hm,
    hg_def := rfl, hg_add, hg_std := hg_add ▸ hf.add_linear (-m),
    hg_nn := fun t ht => sub_nonneg.mpr (hm t ht), hg0_def := rfl, hgInf_def := rfl }

private theorem NormGen.stdFDiv_eq {f : ℝ → ℝ} (N : NormGen f) (p q : PMF X) :
    stdFDiv f p q = ((∑' x, efDivTerm₂ N.g N.g0 N.gInf (p x) (q x) : ℝ≥0∞) : EReal) := by
  rw [N.hg0_def, N.hgInf_def, N.hg_def]
  exact stdFDiv_eq_efDiv₂_of_subgradient N.hf N.hm p q

/-! ### Standard Csiszár `f`-divergence theorems -/

/-- **Finite-support explicit evaluation**: on a finite type `X`, `stdFDiv f p q` equals the
literal `EReal` sum `∑ x : X, stdFDivTerm f (p x) (q x)` of the raw signed perspective terms. -/
theorem stdFDiv_eq_sum [Fintype X] (f : ℝ → ℝ) (p q : PMF X) :
    stdFDiv f p q = ∑ x : X, stdFDivTerm f (p x) (q x) := by
  classical
  have hmul_ne_bot {w : ℝ≥0∞} {z : EReal} (hw0 : w ≠ 0) (hw : w ≠ ⊤) (hz : z ≠ ⊥) :
      (w : EReal) * z ≠ ⊥ := by
    match z with
    | ⊥ => exact absurd rfl hz
    | ⊤ =>
        rw [EReal.mul_top_of_pos (EReal.coe_ennreal_pos.mpr (pos_iff_ne_zero.mpr hw0))]
        exact top_ne_bot
    | (r : ℝ) =>
        rw [← EReal.coe_ennreal_toReal hw, ← EReal.coe_mul]
        exact EReal.coe_ne_bot _
  have hne_bot (x : X) : stdFDivTerm f (p x) (q x) ≠ ⊥ := by
    rcases eq_or_ne (q x) 0 with hqx | hqx
    · rcases eq_or_ne (p x) 0 with hpx | hpx
      · simp [hqx, hpx]
      · rw [hqx, stdFDivTerm_zero_right f hpx]
        exact hmul_ne_bot hpx (p.apply_ne_top x) (fDivRecSlope_ne_bot f)
    · rcases eq_or_ne (p x) 0 with hpx | hpx
      · rw [hpx, stdFDivTerm_zero_left f hqx]
        exact hmul_ne_bot hqx (q.apply_ne_top x) (fDivZeroLim_ne_bot f)
      · rw [stdFDivTerm_of_ne_zero f hpx hqx]
        exact hmul_ne_bot hqx (q.apply_ne_top x) (EReal.coe_ne_bot _)
  rw [stdFDiv, tsum_fintype, tsum_fintype]
  by_cases htop : ∃ x : X, stdFDivTerm f (p x) (q x) = ⊤
  · rcases htop with ⟨x₀, hx₀⟩
    have hpos_top : (∑ x : X, (stdFDivTerm f (p x) (q x)).toENNReal) = ⊤ :=
      ENNReal.sum_eq_top.mpr ⟨x₀, Finset.mem_univ _, by rw [hx₀, EReal.toENNReal_top]⟩
    have hneg_fin : (∑ x : X, (-stdFDivTerm f (p x) (q x)).toENNReal) ≠ ⊤ := by
      refine (ENNReal.sum_lt_top.mpr fun x _ => ?_).ne
      match h : stdFDivTerm f (p x) (q x) with
      | ⊥ => exact absurd h (hne_bot x)
      | ⊤ =>
          rw [EReal.neg_top, EReal.toENNReal_of_nonpos bot_le]
          exact ENNReal.zero_lt_top
      | (r : ℝ) =>
          rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
          exact ENNReal.ofReal_lt_top
    have hne_sum : ∀ s : Finset X, (∑ x ∈ s, stdFDivTerm f (p x) (q x)) ≠ ⊥ := fun s =>
      Finset.induction_on s (by simp) fun a t ha ih => by
        rw [Finset.sum_insert ha]
        exact EReal.add_ne_bot_iff.mpr ⟨hne_bot a, ih⟩
    have hsum_top : (∑ x : X, stdFDivTerm f (p x) (q x)) = ⊤ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀), hx₀]
      exact EReal.top_add_of_ne_bot (hne_sum _)
    rw [hpos_top, hsum_top, EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hneg_fin,
      EReal.top_sub_coe]
  · push Not at htop
    have hreal (x : X) :
        stdFDivTerm f (p x) (q x) = ((stdFDivTerm f (p x) (q x)).toReal : EReal) :=
      (EReal.coe_toReal (htop x) (hne_bot x)).symm
    have hsum_pos (a : X → ℝ) :
        ((∑ x : X, ((a x : EReal)).toENNReal : ℝ≥0∞) : EReal) =
          ((∑ x : X, max (a x) 0 : ℝ) : EReal) := by
      have h1 : (∑ x : X, ((a x : EReal)).toENNReal) = ENNReal.ofReal (∑ x : X, max (a x) 0) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun x _ => le_max_right _ _]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [EReal.real_coe_toENNReal]
        rcases le_or_gt 0 (a x) with h | h
        · rw [max_eq_left h]
        · rw [max_eq_right h.le, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h.le]
      rw [h1, EReal.coe_ennreal_ofReal,
        max_eq_left (Finset.sum_nonneg fun x _ => le_max_right _ _)]
    have hpos_sum : ((∑ x : X, (stdFDivTerm f (p x) (q x)).toENNReal : ℝ≥0∞) : EReal) =
        ((∑ x : X, max (stdFDivTerm f (p x) (q x)).toReal 0 : ℝ) : EReal) := by
      simpa only [← hreal] using hsum_pos fun x => (stdFDivTerm f (p x) (q x)).toReal
    have hneg_sum : ((∑ x : X, (-stdFDivTerm f (p x) (q x)).toENNReal : ℝ≥0∞) : EReal) =
        ((∑ x : X, max (-(stdFDivTerm f (p x) (q x)).toReal) 0 : ℝ) : EReal) := by
      simpa only [EReal.coe_neg, ← hreal] using
        hsum_pos fun x => -(stdFDivTerm f (p x) (q x)).toReal
    rw [hpos_sum, hneg_sum, ← EReal.coe_sub, ← Finset.sum_sub_distrib, ereal_coe_finset_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    conv_rhs => rw [hreal x]
    congr 1
    exact max_zero_sub_eq_self _

/-- Bridge to the generalized nonnegative engine `efDiv`: when a standard generator `f` is
nonnegative on `[0, ∞)` and right-continuous at `0`, `stdFDiv f p q` agrees with
`(efDiv f (fDivRecSlope f).toENNReal p q : EReal)`. -/
theorem stdFDiv_eq_coe_efDiv {f : ℝ → ℝ} (hf : IsStdFDivGen f)
    (hnn : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hcont0 : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 0))) (p q : PMF X) :
    stdFDiv f p q = (efDiv f (fDivRecSlope f).toENNReal p q : EReal) := by
  have h0 : fDivZeroLim f = (f 0 : EReal) :=
    fDivZeroLim_eq_of_tendsto hf.convexOn (EReal.tendsto_coe.mpr hcont0)
  have h0_enn : (fDivZeroLim f).toENNReal = ENNReal.ofReal (f 0) := by
    rw [h0, EReal.real_coe_toENNReal]
  have hsub := stdFDiv_eq_efDiv₂_of_subgradient hf (c := 0) (fun t ht => by simpa using hnn t ht.le)
    p q
  dsimp only at hsub
  have hg : (fun t => f t - 0 * (t - 1)) = f := funext fun t => by ring
  rw [hg, h0_enn] at hsub
  rw [hsub, efDiv_eq_tsum]
  congr 1
  refine tsum_congr fun x => ?_
  rcases eq_or_ne (q x) 0 with hqx | hqx
  · simp [hqx, efDivTerm₂_zero_right]
  · rcases eq_or_ne (p x) 0 with hpx | hpx
    · simp [hpx, efDivTerm_of_ne_zero _ _ hqx, efDivTerm₂_zero_left _ _ _ hqx, mul_comm]
    · rw [efDivTerm_of_ne_zero _ _ hqx, efDivTerm₂_of_ne_zero _ _ _ hpx hqx]

/-- **Gibbs' inequality (nonnegativity)** [PolyanskiyWu2025, §7.2, Theorem 7.5(a);
SasonVerdu2016, §II-B, Proposition 1]: for every convex generator `f` on `(0, ∞)` with `f 1 = 0`
(including signed generators taking negative values, such as `t ↦ t * log t` or `t ↦ -log t`),
`0 ≤ stdFDiv f p q`. -/
theorem stdFDiv_nonneg {f : ℝ → ℝ} (hf : IsStdFDivGen f) (p q : PMF X) :
    0 ≤ stdFDiv f p q := by
  rw [(normGen hf).stdFDiv_eq p q]
  exact EReal.coe_ennreal_nonneg _

/-- **Affine-shift invariance** [PolyanskiyWu2025, §7.1, Proposition 7.2(6);
SasonVerdu2016, §II-B, Remark 1, eqs. (38)–(39)]: adding `c * (t - 1)` to a standard generator `f`
leaves `stdFDiv f p q` unchanged for all `p, q : PMF X`. -/
theorem stdFDiv_add_linear {f : ℝ → ℝ} (hf : IsStdFDivGen f) (c : ℝ) (p q : PMF X) :
    stdFDiv (fun t => f t + c * (t - 1)) p q = stdFDiv f p q := by
  let N := normGen hf
  have hm' : ∀ t, 0 < t → (N.m + c) * (t - 1) ≤ f t + c * (t - 1) := fun t ht => by
    linarith [N.hm t ht]
  have h1 := stdFDiv_eq_efDiv₂_of_subgradient hf N.hm p q
  have h2 := stdFDiv_eq_efDiv₂_of_subgradient (hf.add_linear c) hm' p q
  have hfun : (fun t => f t + c * (t - 1) - (N.m + c) * (t - 1)) = fun t => f t - N.m * (t - 1) :=
    funext fun t => by ring
  rw [h2, h1, hfun]

/-- **Perspective duality** [PolyanskiyWu2025, §7.1, Remark 7.3;
SasonVerdu2016, §II-B, eq. (34)]: for any standard generator `f`, the perspective dual
`f*(t) = t * f(1 / t)` satisfies `stdFDiv f* p q = stdFDiv f q p`. -/
theorem stdFDiv_perspective {f : ℝ → ℝ} (hf : IsStdFDivGen f) (p q : PMF X) :
    stdFDiv (fun t => t * f (1 / t)) p q = stdFDiv f q p := by
  have hpt (x : X) : stdFDivTerm (fun t => t * f (1 / t)) (p x) (q x) =
      stdFDivTerm f (q x) (p x) := by
    rcases eq_or_ne (q x) 0 with hqx | hqx
    · rcases eq_or_ne (p x) 0 with hpx | hpx
      · simp [hqx, hpx]
      · rw [hqx, stdFDivTerm_zero_right _ hpx, stdFDivTerm_zero_left _ hpx,
          fDivRecSlope_perspective hf]
    · rcases eq_or_ne (p x) 0 with hpx | hpx
      · rw [hpx, stdFDivTerm_zero_left _ hqx, stdFDivTerm_zero_right _ hqx,
          fDivZeroLim_perspective hf]
      · have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
        rw [stdFDivTerm_of_ne_zero _ hpx hqx, stdFDivTerm_of_ne_zero _ hqx hpx,
          ← EReal.coe_ennreal_toReal (p.apply_ne_top x),
          ← EReal.coe_ennreal_toReal (q.apply_ne_top x), ← EReal.coe_mul, ← EReal.coe_mul]
        congr 1
        rw [one_div_div]
        field_simp [hq_pos.ne']
  rw [stdFDiv, stdFDiv]
  simp_rw [hpt]

/-- **Disjoint-support evaluation** [PolyanskiyWu2025, §7.1, Proposition 7.2(3), eq. (7.12);
SasonVerdu2016, §II-B, eq. (37)]: when `p` and `q` have disjoint supports,
`stdFDiv f p q = fDivZeroLim f + fDivRecSlope f` for every standard generator `f` (including
signed generators and generators with `f(0⁺) = +∞` or `f'(∞) = +∞`). -/
theorem stdFDiv_of_disjoint {f : ℝ → ℝ} (hf : IsStdFDivGen f)
    {p q : PMF X} (hd : Disjoint p.support q.support) :
    stdFDiv f p q = fDivZeroLim f + fDivRecSlope f := by
  let N := normGen hf
  have hpt (x : X) : efDivTerm₂ N.g N.g0 N.gInf (p x) (q x) = N.g0 * q x + N.gInf * p x := by
    rcases eq_or_ne (q x) 0 with hqx | hqx
    · simp [hqx, efDivTerm₂_zero_right]
    · have hpx : p x = 0 :=
        (_root_.PMF.apply_eq_zero_iff p x).mpr fun hp =>
          Set.disjoint_left.mp hd hp ((_root_.PMF.mem_support_iff q x).mpr hqx)
      simp [efDivTerm₂_zero_left _ _ _ hqx, hpx]
  have hsum : (∑' x, efDivTerm₂ N.g N.g0 N.gInf (p x) (q x)) = N.g0 + N.gInf := by
    rw [tsum_congr hpt, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
      q.tsum_coe, p.tsum_coe, mul_one, mul_one]
  rw [N.stdFDiv_eq p q, hsum]
  have hf0 : fDivZeroLim f = (N.g0 : EReal) - (N.m : EReal) := by
    have h := fDivZeroLim_add_linear f (-N.m)
    rw [← N.hg_add, ← EReal.coe_toENNReal (fDivZeroLim_nonneg N.hg_std N.hg_nn),
      ← N.hg0_def] at h
    have hsub : fDivZeroLim f - ((-N.m : ℝ) : EReal) = fDivZeroLim f + (N.m : EReal) := by
      rw [EReal.coe_neg, sub_eq_add_neg, neg_neg]
    rw [hsub] at h
    rw [h, EReal.add_sub_cancel_right]
  have hfInf : fDivRecSlope f = (N.gInf : EReal) + (N.m : EReal) := by
    have h := fDivRecSlope_add_linear f (-N.m)
    rw [← N.hg_add, ← EReal.coe_toENNReal (fDivRecSlope_nonneg N.hg_std N.hg_nn),
      ← N.hgInf_def, EReal.coe_neg] at h
    rw [h, ← sub_eq_add_neg, EReal.sub_add_cancel]
  rw [hf0, hfInf, ereal_coe_sub_add_coe_add]

/-- Any standard generator assigns divergence `0` to identical distributions
[PolyanskiyWu2025, §7.1, Proposition 7.2(2); §7.2, Theorem 7.5(a)]. -/
theorem stdFDiv_self {f : ℝ → ℝ} (hf : IsStdFDivGen f) (p : PMF X) :
    stdFDiv f p p = 0 := by
  have hpt (x : X) : stdFDivTerm f (p x) (p x) = 0 := by
    rcases eq_or_ne (p x) 0 with hx | hx
    · simp [hx]
    · rw [stdFDivTerm_of_ne_zero f hx hx,
        div_self (ENNReal.toReal_pos hx (p.apply_ne_top x)).ne', hf.map_one, EReal.coe_zero,
        mul_zero]
  simp [stdFDiv, hpt]

/-- One-sided definiteness helper: a nonnegative standard generator strictly positive on `(0, 1)`
forces `p = q` whenever `stdFDiv g p q = 0`. Applied directly for the left-positive branch and via
perspective duality for the right-positive branch of `stdFDiv_eq_zero_iff`. -/
private theorem eq_of_stdFDiv_nonneg_eq_zero_of_pos_Ioo {g : ℝ → ℝ} (hg : IsStdFDivGen g)
    (hnn : ∀ t, 0 < t → 0 ≤ g t) (hleft : ∀ s, 0 < s → s < 1 → 0 < g s) {p q : PMF X}
    (h : stdFDiv g p q = 0) : p = q := by
  set g0 : ℝ≥0∞ := (fDivZeroLim g).toENNReal
  set gInf : ℝ≥0∞ := (fDivRecSlope g).toENNReal
  have hsub := stdFDiv_eq_efDiv₂_of_subgradient hg (c := 0) (fun t ht => by simpa using hnn t ht)
    p q
  dsimp only at hsub
  have hg_id : (fun t => g t - 0 * (t - 1)) = g := funext fun t => by ring
  rw [hg_id] at hsub
  rw [hsub, ← EReal.coe_ennreal_zero, EReal.coe_ennreal_eq_coe_ennreal_iff] at h
  have hterm : ∀ x, efDivTerm₂ g g0 gInf (p x) (q x) = 0 := tsum_eq_zero_iff.mp h
  have hg0_ne0 : g0 ≠ 0 := by
    have hpos : (0 : EReal) < ((2 * g (1 / 2) : ℝ) : EReal) :=
      EReal.coe_pos.mpr (mul_pos two_pos (hleft (1 / 2) (by norm_num) (by norm_num)))
    have hle : ((2 * g (1 / 2) : ℝ) : EReal) ≤ (g0 : EReal) := by
      rw [EReal.coe_toENNReal (fDivZeroLim_nonneg hg hnn), fDivZeroLim, hg.map_one,
        EReal.coe_zero, zero_add]
      have heq : 2 * g (1 / 2) = (g (1 / 2) - 0) / (1 - 1 / 2) := by ring
      rw [heq]
      exact le_iSup (fun t : Set.Ioo (0 : ℝ) 1 => (((g t.val - 0) / (1 - t.val) : ℝ) : EReal))
        ⟨1 / 2, by norm_num, by norm_num⟩
    exact (EReal.coe_ennreal_pos.mp (hpos.trans_le hle)).ne'
  refine (eq_of_le fun x => ?_).symm
  rcases eq_or_ne (q x) 0 with hqx | hqx
  · simp [hqx]
  · rcases eq_or_ne (p x) 0 with hpx | hpx
    · have hx := hterm x
      rw [hpx, efDivTerm₂_zero_left _ _ _ hqx, mul_eq_zero] at hx
      exact absurd (hx.resolve_left hg0_ne0) hqx
    · have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
      have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
      have hle_zero : g ((p x).toReal / (q x).toReal) ≤ 0 := by
        have hx := hterm x
        rw [efDivTerm₂_of_ne_zero _ _ _ hpx hqx, mul_eq_zero] at hx
        exact ENNReal.ofReal_eq_zero.mp (hx.resolve_left hqx)
      have hge1 : 1 ≤ (p x).toReal / (q x).toReal := by
        by_contra hlt
        exact (hleft _ (div_pos hp_pos hq_pos) (not_le.mp hlt)).not_ge hle_zero
      ennreal_to_real using (one_le_div hq_pos).mp hge1

/-- **Definiteness under strict convexity at `1`** [PolyanskiyWu2025, §7.2, Theorem 7.5(a),
p. 120 fn. 2; SasonVerdu2016, §II-B, Proposition 1]: if `f` is a standard generator (possibly
signed and possibly with `f(0⁺) = +∞`) that is strictly convex at `1` on `(0, ∞)`, then
`stdFDiv f p q = 0 ↔ p = q`. -/
theorem stdFDiv_eq_zero_iff {f : ℝ → ℝ} (hf : IsStdFDivGen f)
    (hstrict : ∀ s t a b : ℝ, 0 < s → 0 < t → s ≠ t → 0 < a → 0 < b → a + b = 1 →
      a * s + b * t = 1 → f 1 < a * f s + b * f t)
    (p q : PMF X) : stdFDiv f p q = 0 ↔ p = q := by
  refine ⟨fun h => ?_, fun h => h ▸ stdFDiv_self hf p⟩
  let N := normGen hf
  have hg_strict : ∀ s t a b : ℝ, 0 < s → 0 < t → s ≠ t → 0 < a → 0 < b → a + b = 1 →
      a * s + b * t = 1 → N.g 1 < a * N.g s + b * N.g t :=
    fun s t a b hs ht hne ha hb hab hcomb => by
      have hlt := hstrict s t a b hs ht hne ha hb hab hcomb
      rw [N.hg_def]
      dsimp only
      have hlin : a * (N.m * (s - 1)) + b * (N.m * (t - 1)) = 0 := by
        linear_combination N.m * hcomb - N.m * hab
      linarith
  have hside : (∀ s, 0 < s → s < 1 → 0 < N.g s) ∨ (∀ t, 1 < t → 0 < N.g t) := by
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨s₀, hs₀_pos, hs₀_lt, hgs₀⟩, ⟨t₀, ht₀_gt, hgt₀⟩⟩ := hnot
    have hgs₀_eq : N.g s₀ = 0 := le_antisymm hgs₀ (N.hg_nn s₀ hs₀_pos)
    have hgt₀_eq : N.g t₀ = 0 := le_antisymm hgt₀ (N.hg_nn t₀ (by linarith))
    have hden : 0 < t₀ - s₀ := by linarith
    have hlt := hg_strict s₀ t₀ ((t₀ - 1) / (t₀ - s₀)) ((1 - s₀) / (t₀ - s₀))
      hs₀_pos (by linarith) (by linarith)
      (div_pos (by linarith) hden) (div_pos (by linarith) hden)
      (by
        field_simp [hden.ne']
        ring)
      (by
        field_simp [hden.ne']
        ring)
    rw [N.hg_std.map_one, hgs₀_eq, hgt₀_eq, mul_zero, mul_zero, add_zero] at hlt
    exact lt_irrefl 0 hlt
  have h_g : stdFDiv N.g p q = 0 := by
    rwa [N.hg_add, stdFDiv_add_linear hf (-N.m)]
  rcases hside with hleft | hright
  · exact eq_of_stdFDiv_nonneg_eq_zero_of_pos_Ioo N.hg_std N.hg_nn hleft h_g
  · exact (eq_of_stdFDiv_nonneg_eq_zero_of_pos_Ioo N.hg_std.perspective
      (fun t ht => mul_nonneg ht.le (N.hg_nn _ (one_div_pos.mpr ht)))
      (fun s hs0 hs1 => mul_pos hs0 (hright _ (one_lt_one_div hs0 hs1)))
      (by rwa [stdFDiv_perspective N.hg_std])).symm

/-- **Joint convexity under mixtures** for standard Csiszár `f`-divergences
[PolyanskiyWu2025, §7.2, Theorem 7.5(b)–(c)]: for any mixing distribution `μ : PMF ι` and families
`p, q : ι → PMF X`,
`stdFDiv f (μ.bind p) (μ.bind q) ≤ ((∑' i, μ i * (stdFDiv f (p i) (q i)).toENNReal : ℝ≥0∞) : EReal)`
(see `stdFDiv_bind_mixture_fin_le` for the finite-mixture form
`∑ i, (μ i : EReal) * stdFDiv f (p i) (q i)`). -/
theorem stdFDiv_bind_mixture_le {f : ℝ → ℝ} (hf : IsStdFDivGen f) (μ : PMF ι)
    (p q : ι → PMF X) :
    stdFDiv f (μ.bind p) (μ.bind q) ≤
      ((∑' i, μ i * (stdFDiv f (p i) (q i)).toENNReal : ℝ≥0∞) : EReal) := by
  let N := normGen hf
  have hg_open : IsNonnegOpenFDivGen N.g N.g0 N.gInf :=
    N.hg0_def ▸ N.hgInf_def ▸ isNonnegOpenFDivGen_of_nonneg N.hg_std N.hg_nn
  rw [N.stdFDiv_eq (μ.bind p) (μ.bind q)]
  simp_rw [N.stdFDiv_eq (p _) (q _), EReal.toENNReal_coe]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (efDiv₂_bind_mixture_le hg_open μ p q)

/-- **Finite-mixture joint convexity** for standard Csiszár `f`-divergences
[PolyanskiyWu2025, §7.2, Theorem 7.5(b)–(c)]: on a finite index type `ι`,
`stdFDiv f (μ.bind p) (μ.bind q) ≤ ∑ i : ι, (μ i : EReal) * stdFDiv f (p i) (q i)`. -/
theorem stdFDiv_bind_mixture_fin_le [Fintype ι] {f : ℝ → ℝ} (hf : IsStdFDivGen f) (μ : PMF ι)
    (p q : ι → PMF X) :
    stdFDiv f (μ.bind p) (μ.bind q) ≤ ∑ i : ι, (μ i : EReal) * stdFDiv f (p i) (q i) := by
  have h := stdFDiv_bind_mixture_le hf μ p q
  rw [tsum_fintype] at h
  refine h.trans_eq ?_
  rw [ereal_coe_ennreal_finset_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [EReal.coe_ennreal_mul, EReal.coe_toENNReal (stdFDiv_nonneg hf (p i) (q i))]

/-- **Markov-kernel data processing inequality** for standard Csiszár `f`-divergences
[PolyanskiyWu2025, §7.2, Theorem 7.4; Csiszar1967]: applying a shared Markov kernel `K : X → PMF Y`
cannot increase `stdFDiv f`. -/
theorem stdFDiv_bind_le {f : ℝ → ℝ} (hf : IsStdFDivGen f) (p q : PMF X) (K : X → PMF Y) :
    stdFDiv f (p.bind K) (q.bind K) ≤ stdFDiv f p q := by
  let N := normGen hf
  have hg_open : IsNonnegOpenFDivGen N.g N.g0 N.gInf :=
    N.hg0_def ▸ N.hgInf_def ▸ isNonnegOpenFDivGen_of_nonneg N.hg_std N.hg_nn
  rw [N.stdFDiv_eq (p.bind K) (q.bind K), N.stdFDiv_eq p q]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (efDiv₂_bind_le hg_open p q K)

/-- **Deterministic post-processing** for standard Csiszár `f`-divergences [PolyanskiyWu2025,
§7.2, Theorem 7.4]: applying a deterministic map `g : X → Y` cannot increase `stdFDiv f`. -/
theorem stdFDiv_map_le {f : ℝ → ℝ} (hf : IsStdFDivGen f) (p q : PMF X) (g : X → Y) :
    stdFDiv f (p.map g) (q.map g) ≤ stdFDiv f p q := by
  simpa only [_root_.PMF.bind_pure_comp] using stdFDiv_bind_le hf p q (_root_.PMF.pure ∘ g)

private theorem ereal_iSup_le_mul_of_le {α : Type*} {f' g'' : α → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hfg'' : ∀ a, f' a ≤ c * g'' a) :
    (⨆ a : α, (f' a : EReal)) ≤ (c : EReal) * (⨆ a : α, (g'' a : EReal)) :=
  iSup_le fun a => calc (f' a : EReal)
    _ ≤ ((c * g'' a : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (hfg'' a)
    _ = (c : EReal) * (g'' a : EReal) := EReal.coe_mul c (g'' a)
    _ ≤ (c : EReal) * (⨆ b : α, (g'' b : EReal)) :=
        mul_le_mul_of_nonneg_left (le_iSup (fun b => (g'' b : EReal)) a) (EReal.coe_nonneg.mpr hc)

/-- **Pointwise generator monotonicity** for standard Csiszár `f`-divergences [SasonVerdu2016,
§III, eq. (84)]: if `0 ≤ c` and `f t ≤ c * g t` for all `t > 0`, then
`stdFDiv f p q ≤ (c : EReal) * stdFDiv g p q`. Holds for arbitrary signed convex generators with
possibly infinite `f(0⁺)` or `g(0⁺)`. -/
theorem stdFDiv_mono_gen {f g : ℝ → ℝ} (hf : IsStdFDivGen f) (hg : IsStdFDivGen g) {c : ℝ}
    (hc : 0 ≤ c) (hfg : ∀ t, 0 < t → f t ≤ c * g t) (p q : PMF X) :
    stdFDiv f p q ≤ (c : EReal) * stdFDiv g p q := by
  let N := normGen hf
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hm0 : N.m = 0 := by
      have h2 := (N.hm 2 (by norm_num)).trans (hfg 2 (by norm_num))
      have hhalf := (N.hm (1 / 2) (by norm_num)).trans (hfg (1 / 2) (by norm_num))
      linarith
    have hf0 : ∀ t, 0 < t → f t = 0 := fun t ht =>
      le_antisymm (by simpa using hfg t ht) (by simpa [hm0] using N.hm t ht)
    have hzero_lim : fDivZeroLim f = 0 :=
      fDivZeroLim_eq_of_tendsto hf.convexOn
        (tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => by
          simp [hf0 t ht]))
    have hrec_lim : fDivRecSlope f = 0 :=
      fDivRecSlope_eq_of_tendsto hf.convexOn
        (tendsto_const_nhds.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun t ht => by
          simp [hf0 t ht]))
    have hpt (x : X) : stdFDivTerm f (p x) (q x) = 0 := by
      rcases eq_or_ne (q x) 0 with hqx | hqx
      · rcases eq_or_ne (p x) 0 with hpx | hpx
        · simp [hqx, hpx]
        · simp [hqx, stdFDivTerm_zero_right f hpx, hrec_lim]
      · rcases eq_or_ne (p x) 0 with hpx | hpx
        · simp [hpx, stdFDivTerm_zero_left f hqx, hzero_lim]
        · rw [stdFDivTerm_of_ne_zero f hpx hqx,
            hf0 _ (div_pos (ENNReal.toReal_pos hpx (p.apply_ne_top x))
              (ENNReal.toReal_pos hqx (q.apply_ne_top x))),
            EReal.coe_zero, mul_zero]
    simp [stdFDiv, hpt]
  · have hmg : ∀ t, 0 < t → (N.m / c) * (t - 1) ≤ g t := fun t ht => by
      have h1 : N.m * (t - 1) ≤ c * g t := (N.hm t ht).trans (hfg t ht)
      rw [div_mul_eq_mul_div, div_le_iff₀ hc_pos]
      linarith
    set g' : ℝ → ℝ := fun t => g t - (N.m / c) * (t - 1)
    have hg'_eq : g' = fun t => g t + (-(N.m / c)) * (t - 1) :=
      funext fun t => by simp only [g', neg_mul, ← sub_eq_add_neg]
    have hg'_std : IsStdFDivGen g' := hg'_eq ▸ hg.add_linear (-(N.m / c))
    have hg'_nn : ∀ t, 0 < t → 0 ≤ g' t := fun t ht => sub_nonneg.mpr (hmg t ht)
    have hfg' : ∀ t, 0 < t → N.g t ≤ c * g' t := fun t ht => by
      rw [N.hg_def]
      dsimp only [g']
      have hmc : c * (N.m / c) = N.m := mul_div_cancel₀ N.m hc_pos.ne'
      have h := hfg t ht
      nlinarith
    have hc_coe : (c : EReal) = (ENNReal.ofReal c : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hc_pos.le]
    have h0_le : N.g0 ≤ ENNReal.ofReal c * (fDivZeroLim g').toENNReal := by
      rw [N.hg0_def, ← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_mul, ← hc_coe,
        EReal.coe_toENNReal (fDivZeroLim_nonneg N.hg_std N.hg_nn),
        EReal.coe_toENNReal (fDivZeroLim_nonneg hg'_std hg'_nn),
        fDivZeroLim, fDivZeroLim, N.hg_std.map_one, hg'_std.map_one, EReal.coe_zero, zero_add,
        zero_add]
      exact ereal_iSup_le_mul_of_le hc_pos.le fun t => by
        rw [sub_zero, sub_zero, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (hfg' t.val t.property.1) (sub_pos.mpr t.property.2).le
    have hinf_le : N.gInf ≤ ENNReal.ofReal c * (fDivRecSlope g').toENNReal := by
      rw [N.hgInf_def, ← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_mul, ← hc_coe,
        EReal.coe_toENNReal (fDivRecSlope_nonneg N.hg_std N.hg_nn),
        EReal.coe_toENNReal (fDivRecSlope_nonneg hg'_std hg'_nn), fDivRecSlope, fDivRecSlope]
      exact ereal_iSup_le_mul_of_le hc_pos.le fun t => by
        rw [N.hg_std.map_one, hg'_std.map_one, sub_zero, sub_zero, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (hfg' t.val (zero_lt_one.trans t.property))
          (sub_pos.mpr t.property).le
    rw [N.stdFDiv_eq p q, stdFDiv_eq_efDiv₂_of_subgradient hg hmg p q, hc_coe,
      ← EReal.coe_ennreal_mul, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact efDiv₂_mono_gen hc_pos.le hfg' h0_le hinf_le p q

end Cslib.Probability.PMF
