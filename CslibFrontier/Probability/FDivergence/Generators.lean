/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.FDivergence.Basic
public import Cslib.Probability.StatisticalDistance
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Canonical `f`-divergence generators and pointwise comparisons

Defines the standard Csiszár `f`-divergence generators (`tvGen`, `hockeyStickGen`, `chiSquareGen`,
`hellingerSqGen`, `jensenShannonGen`), proves their `IsFDivGen` admissibility (together with
`InformationTheory.klFun` and power moments `t ↦ t ^ α` for `1 ≤ α`), establishes pointwise
domination inequalities between them, and identifies total variation distance as an `f`-divergence.

## Main definitions

* `Cslib.Probability.PMF.tvGen`, `Cslib.Probability.PMF.hockeyStickGen`,
  `Cslib.Probability.PMF.chiSquareGen`, `Cslib.Probability.PMF.hellingerSqGen`,
  `Cslib.Probability.PMF.jensenShannonGen`: canonical `f`-divergence generators.

## Main results

* `Cslib.Probability.PMF.isFDivGen_tvGen`, `Cslib.Probability.PMF.isFDivGen_hockeyStickGen`,
  `Cslib.Probability.PMF.isFDivGen_zero_one`, `Cslib.Probability.PMF.isFDivGen_chiSquareGen`,
  `Cslib.Probability.PMF.isFDivGen_hellingerSqGen`, `Cslib.Probability.PMF.isFDivGen_klFun`,
  `Cslib.Probability.PMF.isFDivGen_jensenShannonGen`, `Cslib.Probability.PMF.isFDivGen_rpow`.
* `Cslib.Probability.PMF.hellingerSqGen_le_tvGen`,
  `Cslib.Probability.PMF.two_mul_hellingerSqGen_le_klFun`,
  `Cslib.Probability.PMF.klFun_le_chiSquareGen`,
  `Cslib.Probability.PMF.half_hellingerSqGen_le_jensenShannonGen`: pointwise generator comparisons.
* `Cslib.Probability.PMF.efDiv_tvGen_eq_tsum_tsub`,
  `Cslib.Probability.PMF.efDiv_tvGen_eq_ofReal_dist`: identification of total variation distance.
-/

public section

open scoped ENNReal

namespace Cslib.Probability.PMF

variable {X : Type*}

/-! ### Canonical generators -/

/-- Total variation generator `f(t) = |t - 1| / 2`, with recession slope `1 / 2`. -/
@[expose] noncomputable def tvGen (t : ℝ) : ℝ := |t - 1| / 2

/-- Hockey-stick generator `f_c(t) = max (t - c) 0`, with recession slope `1`. -/
@[expose] noncomputable def hockeyStickGen (c t : ℝ) : ℝ := max (t - c) 0

/-- Pearson `χ²` generator `f(t) = (t - 1) ^ 2`, with recession slope `⊤`. -/
@[expose] noncomputable def chiSquareGen (t : ℝ) : ℝ := (t - 1) ^ 2

/-- Squared Hellinger generator `f(t) = (√t - 1) ^ 2 / 2`, with recession slope `1 / 2`. -/
@[expose] noncomputable def hellingerSqGen (t : ℝ) : ℝ := (Real.sqrt t - 1) ^ 2 / 2

/-- Jensen–Shannon generator (in bits)
`f(t) = (t · log(2t / (t + 1)) + log(2 / (t + 1))) / (2 · log 2)`, with recession slope `1 / 2`. -/
@[expose] noncomputable def jensenShannonGen (t : ℝ) : ℝ :=
  (t * Real.log (2 * t / (t + 1)) + Real.log (2 / (t + 1))) / (2 * Real.log 2)

theorem isFDivGen_tvGen : IsFDivGen tvGen (1 / 2) := by
  have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by ennreal_to_real
  rw [h12]
  refine IsFDivGen.of_sub_le (by norm_num) ?_ (fun _ _ => by
      simp only [tvGen]
      positivity)
    (fun t h _ hh => ?_)
  · refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [tvGen, smul_eq_mul]
    have hlin : a * x + b * y - 1 = a * (x - 1) + b * (y - 1) := by nlinarith
    rw [hlin]
    have htri := abs_add_le (a * (x - 1)) (b * (y - 1))
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
    linarith
  · simp only [tvGen]
    have htri : |t + h - 1| ≤ |t - 1| + h := by
      simpa [add_sub_right_comm, abs_of_nonneg hh] using abs_add_le (t - 1) h
    linarith

theorem isFDivGen_hockeyStickGen (c : ℝ) : IsFDivGen (hockeyStickGen c) 1 := by
  rw [← ENNReal.ofReal_one]
  refine IsFDivGen.of_sub_le zero_le_one ?_ (fun _ _ => le_max_right _ _) (fun t h _ hh => ?_)
  · refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [hockeyStickGen, smul_eq_mul]
    have hlin : a * x + b * y - c = a * (x - c) + b * (y - c) := by linear_combination c * hab
    rw [hlin]
    exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
      (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
  · simp only [hockeyStickGen, one_mul]
    exact max_le (by linarith [le_max_left (t - c) 0]) (by linarith [le_max_right (t - c) 0])

theorem isFDivGen_zero_one : IsFDivGen (fun _ : ℝ => (0 : ℝ)) 1 := by
  rw [← ENNReal.ofReal_one]
  exact IsFDivGen.of_sub_le zero_le_one (convexOn_const 0 (convex_Ici 0))
    (fun _ _ => le_rfl) (fun _ _ _ hh => by linarith)

theorem isFDivGen_chiSquareGen : IsFDivGen chiSquareGen ⊤ :=
  IsFDivGen.of_recTop_eq_top
    (by
      refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
      simp only [chiSquareGen, smul_eq_mul]
      have hlin : a * x + b * y - 1 = a * (x - 1) + b * (y - 1) := by nlinarith
      rw [hlin]
      nlinarith [sq_nonneg ((x - 1) - (y - 1)), mul_nonneg ha hb])
    (fun _ _ => sq_nonneg _)

theorem isFDivGen_hellingerSqGen : IsFDivGen hellingerSqGen (1 / 2) := by
  have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by ennreal_to_real
  rw [h12]
  have hrewrite : ∀ t, 0 ≤ t → hellingerSqGen t = (t + 1) / 2 - Real.sqrt t := fun t ht => by
    simp only [hellingerSqGen]
    nlinarith [Real.sq_sqrt ht]
  refine IsFDivGen.of_sub_le (by norm_num) ?_
    (fun _ _ => by
      simp only [hellingerSqGen]
      positivity) (fun t h ht hh => ?_)
  · have hsqrt : ConcaveOn ℝ (Set.Ici 0) Real.sqrt := by
      have h := Real.concaveOn_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      have heq : (fun x : ℝ => x ^ (1 / 2 : ℝ)) = Real.sqrt :=
        funext fun x => (Real.sqrt_eq_rpow x).symm
      rwa [heq] at h
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    rw [hrewrite _ (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)), hrewrite x hx, hrewrite y hy]
    have hconc := hsqrt.2 hx hy ha hb hab
    simp only [smul_eq_mul] at hconc
    linarith
  · rw [hrewrite (t + h) (add_nonneg ht hh), hrewrite t ht]
    have hsq : Real.sqrt t ≤ Real.sqrt (t + h) := Real.sqrt_le_sqrt (by linarith)
    linarith

theorem isFDivGen_klFun : IsFDivGen InformationTheory.klFun ⊤ :=
  IsFDivGen.of_recTop_eq_top InformationTheory.convexOn_klFun
    (fun _ ht => InformationTheory.klFun_nonneg ht)

/-- Pointwise identity expressing `jensenShannonGen` in terms of `klFun` at the midpoint
`(t + 1) / 2`. -/
private theorem jensenShannonGen_eq_klFun {t : ℝ} (ht : 0 ≤ t) :
    jensenShannonGen t =
      ((t + 1) / 2 * (InformationTheory.klFun (2 * t / (t + 1)) +
        InformationTheory.klFun (2 / (t + 1)))) / (2 * Real.log 2) := by
  have ht1 : (0 : ℝ) < t + 1 := by linarith
  simp only [jensenShannonGen, InformationTheory.klFun]
  congr 1
  field_simp [ht1.ne']
  ring

private theorem jensenShannonGen_eq_alt {t : ℝ} (ht : 0 ≤ t) :
    jensenShannonGen t =
      (t * Real.log t - (t + 1) * Real.log ((t + 1) / 2)) / (2 * Real.log 2) := by
  have ht1 : (0 : ℝ) < t + 1 := by linarith
  simp only [jensenShannonGen]
  congr 1
  rcases ht.eq_or_lt with rfl | hpos
  · simp [Real.log_inv]
  · rw [Real.log_div (by positivity) ht1.ne', Real.log_mul two_ne_zero hpos.ne',
      Real.log_div two_ne_zero ht1.ne', Real.log_div ht1.ne' two_ne_zero]
    ring

private theorem hasDerivAt_jensenShannonGen {t : ℝ} (ht : 0 < t) :
    HasDerivAt jensenShannonGen (Real.log (2 * t / (t + 1)) / (2 * Real.log 2)) t := by
  have ht1 : (0 : ℝ) < t + 1 := by linarith
  have h1 : HasDerivAt (fun x => x * Real.log x) (Real.log t + 1) t :=
    Real.hasDerivAt_mul_log ht.ne'
  have hlin : HasDerivAt (fun x => (x + 1) / 2) (1 / 2) t := by
    simpa using ((hasDerivAt_id' t).add_const 1).div_const 2
  have h2 : HasDerivAt (fun x => ((x + 1) / 2) * Real.log ((x + 1) / 2))
      ((Real.log ((t + 1) / 2) + 1) * (1 / 2)) t :=
    HasDerivAt.comp (h := fun x => (x + 1) / 2) (h₂ := fun y => y * Real.log y) t
      (Real.hasDerivAt_mul_log (by positivity : (t + 1) / 2 ≠ 0)) hlin
  have h3 : HasDerivAt (fun x => (x * Real.log x - 2 * (((x + 1) / 2) * Real.log ((x + 1) / 2))) /
      (2 * Real.log 2))
      (((Real.log t + 1) - 2 * ((Real.log ((t + 1) / 2) + 1) * (1 / 2))) / (2 * Real.log 2)) t :=
    (h1.sub (h2.const_mul 2)).div_const (2 * Real.log 2)
  have heq : (fun x => (x * Real.log x - 2 * (((x + 1) / 2) * Real.log ((x + 1) / 2))) /
      (2 * Real.log 2)) =ᶠ[nhds t] jensenShannonGen := by
    filter_upwards [eventually_gt_nhds ht] with x hx
    rw [jensenShannonGen_eq_alt hx.le]
    ring
  refine (h3.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  rw [Real.log_div (by positivity) ht1.ne', Real.log_mul two_ne_zero ht.ne',
    Real.log_div ht1.ne' two_ne_zero]
  ring

private theorem continuousOn_jensenShannonGen :
    ContinuousOn jensenShannonGen (Set.Ici 0) := by
  have hcont : ContinuousOn (fun x => (x * Real.log x - (x + 1) * Real.log ((x + 1) / 2)) /
      (2 * Real.log 2)) (Set.Ici 0) := by
    refine (((Real.continuous_mul_log.continuousOn).sub ?_).div_const _)
    refine (continuousOn_id.add continuousOn_const).mul ?_
    exact ContinuousOn.log ((continuousOn_id.add continuousOn_const).div_const 2)
      fun x hx => by
        have : (0 : ℝ) ≤ x := hx
        positivity
  exact hcont.congr fun x hx => jensenShannonGen_eq_alt hx

theorem jensenShannonGen_one : jensenShannonGen 1 = 0 := by
  norm_num [jensenShannonGen]

theorem jensenShannonGen_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ jensenShannonGen t := by
  rw [jensenShannonGen_eq_klFun ht]
  have h1 : 0 ≤ InformationTheory.klFun (2 * t / (t + 1)) :=
    InformationTheory.klFun_nonneg (by positivity)
  have h2 : 0 ≤ InformationTheory.klFun (2 / (t + 1)) :=
    InformationTheory.klFun_nonneg (by positivity)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  positivity

theorem strictConvexOn_jensenShannonGen : StrictConvexOn ℝ (Set.Ici 0) jensenShannonGen := by
  refine strictConvexOn_of_deriv2_pos (convex_Ici 0) continuousOn_jensenShannonGen ?_
  intro t ht
  have ht0 : 0 < t := by simpa [interior_Ici] using ht
  have ht1 : 0 < t + 1 := by linarith
  have hlog2 : 0 < 2 * Real.log 2 := by positivity
  have hderiv_eq : deriv jensenShannonGen =ᶠ[nhds t]
      fun x => Real.log (2 * x / (x + 1)) / (2 * Real.log 2) := by
    filter_upwards [eventually_gt_nhds ht0] with x hx
    exact (hasDerivAt_jensenShannonGen hx).deriv
  have hnum : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
    simpa using (hasDerivAt_id' t).const_mul 2
  have hden : HasDerivAt (fun x : ℝ => x + 1) 1 t := (hasDerivAt_id' t).add_const 1
  have hquot : HasDerivAt (fun x => 2 * x / (x + 1)) (2 / (t + 1) ^ 2) t :=
    (hnum.div hden ht1.ne').congr_deriv (by ring)
  have hlog : HasDerivAt (fun x => Real.log (2 * x / (x + 1)) / (2 * Real.log 2))
      ((2 / (t + 1) ^ 2) / (2 * t / (t + 1)) / (2 * Real.log 2)) t :=
    (hquot.log (by positivity)).div_const (2 * Real.log 2)
  have hderiv2 : deriv (deriv jensenShannonGen) t =
      (2 / (t + 1) ^ 2) / (2 * t / (t + 1)) / (2 * Real.log 2) :=
    (hlog.congr_of_eventuallyEq hderiv_eq).deriv
  rw [Function.iterate_succ_apply', Function.iterate_one, hderiv2]
  positivity

theorem isFDivGen_jensenShannonGen : IsFDivGen jensenShannonGen (1 / 2) := by
  have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by ennreal_to_real
  rw [h12]
  refine IsFDivGen.of_sub_le (by norm_num) strictConvexOn_jensenShannonGen.convexOn
    (fun _ ht => jensenShannonGen_nonneg ht) fun t h ht hh => ?_
  have hmono : MonotoneOn (fun x => (1 / 2 : ℝ) * x - jensenShannonGen x) (Set.Ici 0) := by
    have hd (x : ℝ) (hx : x ∈ interior (Set.Ici (0 : ℝ))) :
        HasDerivAt (fun y => (1 / 2 : ℝ) * y - jensenShannonGen y)
          (1 / 2 - Real.log (2 * x / (x + 1)) / (2 * Real.log 2)) x := by
      have hx0 : 0 < x := by simpa [interior_Ici] using hx
      have hlin : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * y) (1 / 2) x := by
        simpa using (hasDerivAt_id' x).const_mul (1 / 2 : ℝ)
      exact hlin.sub (hasDerivAt_jensenShannonGen hx0)
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      ((continuousOn_const.mul continuousOn_id).sub continuousOn_jensenShannonGen)
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) fun x hx => ?_
    have hx0 : 0 < x := by simpa [interior_Ici] using hx
    rw [(hd x hx).deriv]
    have hlt2 : 2 * x / (x + 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hlog_le : Real.log (2 * x / (x + 1)) ≤ Real.log 2 :=
      Real.log_le_log (by positivity) hlt2
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith
  have hle := hmono ht (add_nonneg ht hh) (by linarith : t ≤ t + h)
  linarith

/-- Power generator `t ↦ t ^ α` (`1 ≤ α`), admissible with recession slope `⊤`. Used to route
order-`α > 1` Rényi moments through `efDiv`. -/
theorem isFDivGen_rpow {α : ℝ} (hα : 1 ≤ α) : IsFDivGen (fun t => t ^ α) ⊤ :=
  IsFDivGen.of_recTop_eq_top (convexOn_rpow hα) (fun _ ht => Real.rpow_nonneg ht α)

/-! ### Pointwise generator comparisons -/

/-- Pointwise Hellinger-to-TV bound: `(√t - 1)² / 2 ≤ |t - 1| / 2` for `t ≥ 0`. -/
theorem hellingerSqGen_le_tvGen {t : ℝ} (ht : 0 ≤ t) : hellingerSqGen t ≤ tvGen t := by
  simp only [hellingerSqGen, tvGen]
  have hdiff : t - 1 = (Real.sqrt t - 1) * (Real.sqrt t + 1) := by nlinarith [Real.sq_sqrt ht]
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt t + 1), ← sq_abs, sq]
  have hle : |Real.sqrt t - 1| ≤ Real.sqrt t + 1 := by
    rw [abs_le]
    constructor <;> linarith [Real.sqrt_nonneg t]
  nlinarith [abs_nonneg (Real.sqrt t - 1)]

/-- Pointwise Hellinger-to-KL bound: `2 * hellingerSqGen t ≤ klFun t` for `t ≥ 0`. -/
theorem two_mul_hellingerSqGen_le_klFun {t : ℝ} (ht : 0 ≤ t) :
    2 * hellingerSqGen t ≤ InformationTheory.klFun t := by
  simp only [hellingerSqGen, InformationTheory.klFun]
  rcases ht.eq_or_lt with rfl | hpos
  · simp
  · have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr hpos
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hsqrt_pos)
    rw [Real.log_inv, Real.log_sqrt hpos.le] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (by linarith : (0 : ℝ) ≤ 2 * t)
    have hinv : 2 * t * (Real.sqrt t)⁻¹ = 2 * Real.sqrt t := by
      rw [← div_eq_mul_inv, div_eq_iff hsqrt_pos.ne']
      nlinarith [Real.sq_sqrt hpos.le]
    nlinarith [Real.sq_sqrt hpos.le]

/-- Pointwise KL-to-`χ²` bound: `klFun t ≤ chiSquareGen t` for `t ≥ 0`. -/
theorem klFun_le_chiSquareGen {t : ℝ} (ht : 0 ≤ t) :
    InformationTheory.klFun t ≤ chiSquareGen t := by
  simp only [InformationTheory.klFun, chiSquareGen]
  rcases ht.eq_or_lt with rfl | hpos
  · simp
  · nlinarith [Real.log_le_sub_one_of_pos hpos]

/-- Pointwise Hellinger-to-Jensen–Shannon bound:
`hellingerSqGen t / 2 ≤ jensenShannonGen t` for `t ≥ 0`. -/
theorem half_hellingerSqGen_le_jensenShannonGen {t : ℝ} (ht : 0 ≤ t) :
    hellingerSqGen t / 2 ≤ jensenShannonGen t := by
  rw [jensenShannonGen_eq_klFun ht]
  have ht1 : 0 < t + 1 := by linarith
  have hm : 0 < (t + 1) / 2 := by positivity
  have h1 := two_mul_hellingerSqGen_le_klFun (by positivity : 0 ≤ 2 * t / (t + 1))
  have h2 := two_mul_hellingerSqGen_le_klFun (by positivity : 0 ≤ 2 / (t + 1))
  simp only [hellingerSqGen] at h1 h2 ⊢
  have hmul1 : (t + 1) / 2 * (Real.sqrt (2 * t / (t + 1)) - 1) ^ 2 =
      (Real.sqrt t - Real.sqrt ((t + 1) / 2)) ^ 2 := by
    have hs : Real.sqrt ((t + 1) / 2) * Real.sqrt (2 * t / (t + 1)) = Real.sqrt t := by
      rw [← Real.sqrt_mul hm.le]
      congr 1
      field_simp [ht1.ne']
    conv_lhs => rw [← Real.sq_sqrt hm.le]
    rw [← mul_pow, mul_sub, mul_one, hs]
  have hmul2 : (t + 1) / 2 * (Real.sqrt (2 / (t + 1)) - 1) ^ 2 =
      (1 - Real.sqrt ((t + 1) / 2)) ^ 2 := by
    have hs : Real.sqrt ((t + 1) / 2) * Real.sqrt (2 / (t + 1)) = 1 := by
      rw [← Real.sqrt_mul hm.le]
      have : (t + 1) / 2 * (2 / (t + 1)) = 1 := by field_simp [ht1.ne']
      rw [this, Real.sqrt_one]
    conv_lhs => rw [← Real.sq_sqrt hm.le]
    rw [← mul_pow, mul_sub, mul_one, hs]
  have hsum : (Real.sqrt t - 1) ^ 2 / 2 ≤
      (Real.sqrt t - Real.sqrt ((t + 1) / 2)) ^ 2 + (1 - Real.sqrt ((t + 1) / 2)) ^ 2 := by
    nlinarith [sq_nonneg ((Real.sqrt t - Real.sqrt ((t + 1) / 2)) +
      (1 - Real.sqrt ((t + 1) / 2)))]
  have hnum : (Real.sqrt t - 1) ^ 2 / 2 ≤
      (t + 1) / 2 * (InformationTheory.klFun (2 * t / (t + 1)) +
        InformationTheory.klFun (2 / (t + 1))) := by
    nlinarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)]
  nlinarith [sq_nonneg (Real.sqrt t - 1)]

/-! ### Identification of total variation distance -/

/-- Total variation `f`-divergence equals the positive-part sum `∑' x, (p x - q x)` on any
type `X`. -/
theorem efDiv_tvGen_eq_tsum_tsub (p q : PMF X) :
    efDiv tvGen (1 / 2) p q = ∑' x, (p x - q x) := by
  have hpt (x : X) :
      efDivTerm tvGen (1 / 2) (p x) (q x) = (1 / 2 : ℝ≥0∞) * ((p x - q x) + (q x - p x)) := by
    rcases eq_or_ne (q x) 0 with hqx | hqx
    · simp [hqx]
    · rw [efDivTerm_of_ne_zero tvGen (1 / 2) hqx]
      have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
      have habs : (q x).toReal * (|(p x).toReal / (q x).toReal - 1| / 2) =
          |(p x).toReal - (q x).toReal| / 2 := by
        rw [show (p x).toReal / (q x).toReal - 1 = ((p x).toReal - (q x).toReal) / (q x).toReal by
            field_simp [hq_pos.ne'], abs_div, abs_of_pos hq_pos]
        field_simp [hq_pos.ne']
      have hof : q x * ENNReal.ofReal (tvGen ((p x).toReal / (q x).toReal)) =
          (1 / 2 : ℝ≥0∞) * ENNReal.ofReal |(p x).toReal - (q x).toReal| := by
        rw [tvGen]
        conv_lhs =>
          arg 1
          rw [← ENNReal.ofReal_toReal (q.apply_ne_top x)]
        rw [← ENNReal.ofReal_mul hq_pos.le, habs, div_eq_inv_mul,
          ENNReal.ofReal_mul (by norm_num)]
        have h12 : ENNReal.ofReal (2⁻¹ : ℝ) = (1 / 2 : ℝ≥0∞) := by
          ennreal_to_real
          norm_num
        rw [h12]
      rw [hof, ofReal_abs_toReal_sub (p.apply_ne_top x) (q.apply_ne_top x)]
  rw [efDiv_eq_tsum, tsum_congr hpt, ENNReal.tsum_mul_left, tsum_add, ← tsum_tsub_comm p q,
    ← two_mul, ← mul_assoc]
  have h12 : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
    rw [one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  rw [h12, one_mul]

/-- On a finite type, `efDiv tvGen (1 / 2) p q` equals `ENNReal.ofReal (dist p q)`. -/
theorem efDiv_tvGen_eq_ofReal_dist [Fintype X] (p q : PMF X) :
    efDiv tvGen (1 / 2) p q = ENNReal.ofReal (dist p q) := by
  rw [efDiv_tvGen_eq_tsum_tsub, ofReal_dist]

end Cslib.Probability.PMF
