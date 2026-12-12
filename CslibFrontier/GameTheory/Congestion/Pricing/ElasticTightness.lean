/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Congestion.Pricing.ElasticOligopoly
import CslibFrontier.Foundations.MeasureTheory.Integral.DyadicThresholds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Asymptotic tightness of the `2 / 3` elastic-traffic oligopoly bound

On a single zero-latency link (`Fin 1`, `latency _ _ = 0`), smoothing `u'(X) = min(1, 2 - X)` over
`[1 - ε, 1]` (`ε = 1 / (n + 2)`) yields a `C^2` utility `elasticTightnessUtility n` satisfying
`SmoothConcaveMarginalUtility` whose unique elastic Oligopoly Equilibrium `(p = 1, x = 1)` achieves
surplus `1 + ε / 2 - ε^2 / 6` while the social optimum `xS = 2` achieves `3 / 2 + ε / 2 - ε^2 / 6`,
approaching `2 / 3` from above as `n → ∞` ([OzdaglarSrikant2007], Theorem 22.4, p. 585).

## Main definitions

* `Cslib.GameTheory.elasticTightnessUtilitySecondDeriv`, `elasticTightnessUtilityDeriv`,
  `elasticTightnessUtility`, `elasticZeroLatency`: smoothed `C^2` utility and single-link zero
  latency witnessing asymptotic tightness of `2 / 3`.

## Main results

* `Cslib.GameTheory.elasticTightness_smoothConcave`,
  `Cslib.GameTheory.elasticTightness_isElasticOligopolyEquilibrium`,
  `Cslib.GameTheory.elasticTightness_isElasticSocialOptimum`,
  `Cslib.GameTheory.elasticTightness_surplus_lt_two_thirds_add`: checked asymptotic `2 / 3`
  tightness family.

## References

* [Ozdaglar2008]
* [OzdaglarSrikant2007]
-/

public section

namespace Cslib.GameTheory

section ElasticTightnessFamily

/-- Second derivative `w_n(t)` of `elasticTightnessUtility n`: `0` on `(-∞, 1 - ε]`, linear ramp
`-(t - (1 - ε)) / ε` on `[1 - ε, 1]`, and `-1` on `[1, ∞)` where `ε = 1 / (n + 2)`. -/
@[expose] noncomputable def elasticTightnessUtilitySecondDeriv (n : ℕ) (t : ℝ) : ℝ :=
  max (-1) (min 0 (-(t - (1 - 1 / ((n : ℝ) + 2))) / (1 / ((n : ℝ) + 2))))

/-- First derivative `u'_n(x) = (1 + ε / 2) + ∫ t in 0..x, w_n(t)` of
`elasticTightnessUtility n`. -/
noncomputable def elasticTightnessUtilityDeriv (n : ℕ) (x : ℝ) : ℝ :=
  (1 + 1 / (2 * ((n : ℝ) + 2))) +
    ∫ t in (0 : ℝ)..x, elasticTightnessUtilitySecondDeriv n t

/-- Aggregate utility `u_n(x) = ∫ t in 0..x, u'_n(t)` for the `2 / 3` tightness family. -/
noncomputable def elasticTightnessUtility (n : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, elasticTightnessUtilityDeriv n t

private theorem continuous_elasticTightnessSecondDeriv (n : ℕ) :
    Continuous (elasticTightnessUtilitySecondDeriv n) := by
  unfold elasticTightnessUtilitySecondDeriv
  exact continuous_const.max
    (continuous_const.min (((continuous_id.sub continuous_const).neg).div_const _))

private theorem antitone_elasticTightnessSecondDeriv (n : ℕ) :
    Antitone (elasticTightnessUtilitySecondDeriv n) := by
  intro a b hab
  simp only [elasticTightnessUtilitySecondDeriv]
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have hdiv : -(b - (1 - 1 / ((n : ℝ) + 2))) / (1 / ((n : ℝ) + 2)) ≤
      -(a - (1 - 1 / ((n : ℝ) + 2))) / (1 / ((n : ℝ) + 2)) :=
    div_le_div_of_nonneg_right (by linarith) hε.le
  exact max_le_max le_rfl (min_le_min le_rfl hdiv)

private theorem hasDerivAt_elasticTightnessDeriv (n : ℕ) (x : ℝ) :
    HasDerivAt (elasticTightnessUtilityDeriv n) (elasticTightnessUtilitySecondDeriv n x) x := by
  have hc := continuous_elasticTightnessSecondDeriv n
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x)) hc.continuousAt
  unfold elasticTightnessUtilityDeriv
  exact hd.const_add (1 + 1 / (2 * ((n : ℝ) + 2)))

private theorem continuous_elasticTightnessDeriv (n : ℕ) :
    Continuous (elasticTightnessUtilityDeriv n) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_elasticTightnessDeriv n x).continuousAt

private theorem hasDerivAt_elasticTightnessUtility (n : ℕ) (x : ℝ) :
    HasDerivAt (elasticTightnessUtility n) (elasticTightnessUtilityDeriv n x) x := by
  have hc := continuous_elasticTightnessDeriv n
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x)) hc.continuousAt

private theorem concaveOn_of_hasDerivAt_antitone {f f' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hant : Antitone f') :
    ConcaveOn ℝ (Set.Ici 0) f := by
  have hdiff : Differentiable ℝ f := fun x => (hd x).differentiableAt
  have hderiv : deriv f = f' := funext fun x => (hd x).deriv
  exact AntitoneOn.concaveOn_of_deriv (convex_Ici 0) hdiff.continuous.continuousOn
    hdiff.differentiableOn (hderiv ▸ hant.antitoneOn _)

private theorem antitone_elasticTightnessDeriv (n : ℕ) :
    Antitone (elasticTightnessUtilityDeriv n) :=
  antitone_of_hasDerivAt_nonpos (hasDerivAt_elasticTightnessDeriv n) fun t => by
    simp only [elasticTightnessUtilitySecondDeriv]
    exact max_le (by norm_num) (min_le_left _ _)

theorem elasticTightness_smoothConcave (n : ℕ) :
    SmoothConcaveMarginalUtility (elasticTightnessUtility n)
      (elasticTightnessUtilityDeriv n) (elasticTightnessUtilitySecondDeriv n) where
  zero_at_zero := by simp [elasticTightnessUtility]
  concaveOn := concaveOn_of_hasDerivAt_antitone (hasDerivAt_elasticTightnessUtility n)
    (antitone_elasticTightnessDeriv n)
  concaveOn_deriv := concaveOn_of_hasDerivAt_antitone (hasDerivAt_elasticTightnessDeriv n)
    (antitone_elasticTightnessSecondDeriv n)
  hasDerivAt x _ := hasDerivAt_elasticTightnessUtility n x
  hasSecondDerivAt x _ := hasDerivAt_elasticTightnessDeriv n x

/-- Closed-form value of `elasticTightnessUtilityDeriv n x` on `[0, 1 - 1 / (n + 2)]`. -/
theorem elasticTightnessDeriv_eq_of_le (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ 1 - 1 / ((n : ℝ) + 2)) :
    elasticTightnessUtilityDeriv n x = 1 + 1 / (2 * ((n : ℝ) + 2)) := by
  simp only [elasticTightnessUtilityDeriv]
  have hcongr : ∫ t in (0 : ℝ)..x, elasticTightnessUtilitySecondDeriv n t =
      ∫ _t in (0 : ℝ)..x, (0 : ℝ) := intervalIntegral.integral_congr fun t ht => by
    rw [Set.uIcc_of_le hx0] at ht
    simp only [elasticTightnessUtilitySecondDeriv]
    have hnn : 0 ≤ -(t - (1 - 1 / ((n : ℝ) + 2))) / (1 / ((n : ℝ) + 2)) :=
      div_nonneg (by linarith [ht.2]) (by positivity)
    rw [min_eq_left hnn, max_eq_right (by norm_num)]
  simp [hcongr]

/-- Closed-form value of `elasticTightnessUtilityDeriv n x` on `[1 - 1 / (n + 2), 1]`. -/
theorem elasticTightnessDeriv_eq_mid (n : ℕ) {x : ℝ}
    (hx1 : 1 - 1 / ((n : ℝ) + 2) ≤ x) (hx2 : x ≤ 1) :
    elasticTightnessUtilityDeriv n x =
      1 + 1 / (2 * ((n : ℝ) + 2)) -
        (x - (1 - 1 / ((n : ℝ) + 2))) ^ 2 / (2 * (1 / ((n : ℝ) + 2))) := by
  let ε : ℝ := 1 / ((n : ℝ) + 2)
  have hε : 0 < ε := by positivity
  have h1mε : 0 ≤ 1 - ε := by
    have hle : ε ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one two_pos
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hc := continuous_elasticTightnessSecondDeriv n
  have hadj := (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 (1 - ε))
    (hc.intervalIntegrable (μ := MeasureTheory.volume) (1 - ε) x)).symm
  have hint1 : ∫ t in (0 : ℝ)..(1 - ε), elasticTightnessUtilitySecondDeriv n t = 0 := by
    have h0 := elasticTightnessDeriv_eq_of_le n h1mε le_rfl
    simp only [elasticTightnessUtilityDeriv] at h0
    linarith
  have hint2 : ∫ t in (1 - ε)..x, elasticTightnessUtilitySecondDeriv n t =
      -(x - (1 - ε)) ^ 2 / (2 * ε) := by
    have hcongr : ∫ t in (1 - ε)..x, elasticTightnessUtilitySecondDeriv n t =
        ∫ t in (1 - ε)..x, (-(t - (1 - ε)) / ε) := intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le hx1] at ht
      simp only [elasticTightnessUtilitySecondDeriv]
      change max (-1) (min 0 (-(t - (1 - ε)) / ε)) = -(t - (1 - ε)) / ε
      have hnp : -(t - (1 - ε)) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) hε.le
      have hge1 : -1 ≤ -(t - (1 - ε)) / ε := by
        rw [le_div_iff₀ hε]
        linarith [ht.2]
      rw [min_eq_right hnp, max_eq_right hge1]
    rw [hcongr, intervalIntegral.integral_div, intervalIntegral.integral_neg,
      intervalIntegral.integral_sub (continuous_id'.intervalIntegrable (1 - ε) x)
        intervalIntegrable_const, integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  simp only [elasticTightnessUtilityDeriv]
  change (1 + 1 / (2 * ((n : ℝ) + 2))) +
    ∫ t in (0 : ℝ)..x, elasticTightnessUtilitySecondDeriv n t =
    1 + 1 / (2 * ((n : ℝ) + 2)) - (x - (1 - ε)) ^ 2 / (2 * ε)
  rw [hadj, hint1, hint2]
  ring

/-- Closed-form value `2 - x` of `elasticTightnessUtilityDeriv n x` on `[1, ∞)`. -/
theorem elasticTightnessDeriv_eq_of_ge_one (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    elasticTightnessUtilityDeriv n x = 2 - x := by
  let ε : ℝ := 1 / ((n : ℝ) + 2)
  have hε : 0 < ε := by positivity
  have h_at1 : elasticTightnessUtilityDeriv n 1 = 1 := by
    have hm := elasticTightnessDeriv_eq_mid n (by linarith : 1 - ε ≤ 1) le_rfl
    have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    rw [hm]
    field_simp
    ring
  have hc := continuous_elasticTightnessSecondDeriv n
  have hadj := (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 1 x)).symm
  have hint2 : ∫ t in (1 : ℝ)..x, elasticTightnessUtilitySecondDeriv n t = -(x - 1) := by
    have hcongr : ∫ t in (1 : ℝ)..x, elasticTightnessUtilitySecondDeriv n t =
        ∫ _t in (1 : ℝ)..x, (-1 : ℝ) := intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le hx] at ht
      simp only [elasticTightnessUtilitySecondDeriv]
      change max (-1) (min 0 (-(t - (1 - ε)) / ε)) = -1
      have hle1 : -(t - (1 - ε)) / ε ≤ -1 := by
        rw [div_le_iff₀ hε]
        linarith [ht.1]
      rw [min_eq_right (hle1.trans (by norm_num)), max_eq_left hle1]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    ring
  simp only [elasticTightnessUtilityDeriv] at h_at1 ⊢
  linarith

private theorem elasticTightnessUtility_one_ge_one (n : ℕ) :
    1 ≤ elasticTightnessUtility n 1 := by
  have hm := (((antitone_elasticTightnessDeriv n).antitoneOn _).intervalIntegral_bounds
    zero_le_one).1
  have h1 := elasticTightnessDeriv_eq_of_ge_one n le_rfl
  simp only [elasticTightnessUtility]
  linarith

private theorem elasticTightnessUtility_one_le (n : ℕ) :
    elasticTightnessUtility n 1 ≤ 1 + 1 / (2 * ((n : ℝ) + 2)) := by
  have hm := (((antitone_elasticTightnessDeriv n).antitoneOn _).intervalIntegral_bounds
    zero_le_one).2
  have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
    div_le_div_of_nonneg_left zero_le_one two_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h0 := elasticTightnessDeriv_eq_of_le n le_rfl (by linarith)
  simp only [elasticTightnessUtility]
  linarith

/-- Closed-form step `elasticTightnessUtility n 2 = elasticTightnessUtility n 1 + 1 / 2`. -/
theorem elasticTightnessUtility_two_eq (n : ℕ) :
    elasticTightnessUtility n 2 = elasticTightnessUtility n 1 + 1 / 2 := by
  have hc := continuous_elasticTightnessDeriv n
  have hadj := (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 1 2)).symm
  have hint12 : ∫ t in (1 : ℝ)..2, elasticTightnessUtilityDeriv n t = 1 / 2 := by
    have hcongr : ∫ t in (1 : ℝ)..2, elasticTightnessUtilityDeriv n t =
        ∫ t in (1 : ℝ)..2, (2 - t) := intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
      exact elasticTightnessDeriv_eq_of_ge_one n ht.1
    rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_id'.intervalIntegrable 1 2), intervalIntegral.integral_const, integral_id]
    norm_num
  simp only [elasticTightnessUtility] at hadj ⊢
  linarith

/-- Zero latency on `Fin 1` for the elastic tightness family. -/
@[expose] def elasticZeroLatency (_ : Fin 1) (_ : ℝ) : ℝ := 0

theorem elasticZeroLatency_smoothConvex :
    SmoothConvexLatencies elasticZeroLatency elasticZeroLatency := by
  convert SmoothConvexLatencies.linear (Link := Fin 1) (a := fun _ => (0 : ℝ)) fun _ => le_rfl
  all_goals simp [elasticZeroLatency]

/-- `(p = 1, x = 1)` is a pure-strategy elastic Oligopoly Equilibrium for every `n : ℕ`. -/
theorem elasticTightness_isElasticOligopolyEquilibrium (n : ℕ) :
    IsElasticOligopolyEquilibrium (elasticTightnessUtilityDeriv n) elasticZeroLatency
      (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) := by
  have hu1 : elasticTightnessUtilityDeriv n 1 = 1 := by
    rw [elasticTightnessDeriv_eq_of_ge_one n le_rfl]
    norm_num
  refine ⟨fun _ => zero_le_one,
    ⟨fun _ => zero_le_one, fun _ _ => by simp [elasticZeroLatency, hu1],
      fun _ => by simp [elasticZeroLatency, hu1]⟩,
    fun i p' x' _ hw' => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim i 0
  simp only [one_mul]
  rcases (hw'.1 0).eq_or_lt with hx0_z | hx0_pos
  · rw [← hx0_z, mul_zero]
    exact zero_le_one
  have heff := hw'.2.1 0 hx0_pos
  simp only [elasticZeroLatency, zero_add, Function.update_self, Fin.sum_univ_one] at heff
  rw [heff]
  let ε : ℝ := 1 / ((n : ℝ) + 2)
  have hε : 0 < ε := by positivity
  have hhalf : 1 / (2 * ((n : ℝ) + 2)) = ε / 2 := by
    simp only [ε]
    field_simp
  rcases le_or_gt (x' 0) (1 - ε) with hle_left | hgt_left
  · rw [elasticTightnessDeriv_eq_of_le n hx0_pos.le hle_left, hhalf]
    nlinarith [mul_le_mul_of_nonneg_left hle_left (by positivity : (0 : ℝ) ≤ 1 + ε / 2),
      sq_nonneg ε]
  · rcases le_or_gt (x' 0) 1 with hle_one | hgt_one
    · rw [elasticTightnessDeriv_eq_mid n hgt_left.le hle_one, hhalf]
      let s : ℝ := 1 - x' 0
      have hx_s : x' 0 = 1 - s := by simp [s]
      rw [hx_s]
      have hid : 2 * ε * (1 - (1 + ε / 2 - (1 - s - (1 - ε)) ^ 2 / (2 * ε)) * (1 - s)) =
          s ^ 2 * (1 + 2 * ε - s) := by
        field_simp
        ring
      have hfac : 0 ≤ 1 + 2 * ε - s := by
        simp only [s]
        linarith
      nlinarith [mul_nonneg (sq_nonneg s) hfac]
    · rw [elasticTightnessDeriv_eq_of_ge_one n hgt_one.le]
      nlinarith [sq_nonneg (x' 0 - 1)]

/-- `xS = 2` is an elastic social optimum for `elasticTightnessUtility n`. -/
theorem elasticTightness_isElasticSocialOptimum (n : ℕ) :
    IsElasticSocialOptimum (elasticTightnessUtility n) elasticZeroLatency
      (fun _ : Fin 1 => 2) := by
  have hu2 : elasticTightnessUtilityDeriv n 2 = 0 := by
    rw [elasticTightnessDeriv_eq_of_ge_one n (by norm_num)]
    ring
  exact isElasticSocialOptimum_of_kkt (elasticTightness_smoothConcave n)
    elasticZeroLatency_smoothConvex (fun _ => by norm_num)
    (fun _ => by simp [elasticZeroLatency, hu2])
    (fun _ _ => by simp [elasticZeroLatency, hu2])

/-- **Asymptotic tightness of the `2 / 3` elastic-traffic bound** ([Ozdaglar and Srikant,
Theorem 22.4, p. 585][OzdaglarSrikant2007]): for every `δ > 0`, there exists `n : ℕ` whose checked
elastic Oligopoly Equilibrium `(p = 1, x = 1)` has elastic social surplus strictly below
`(2 / 3 + δ)` times the optimal elastic social surplus. -/
theorem elasticTightness_surplus_lt_two_thirds_add {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ,
      elasticSocialSurplus (elasticTightnessUtility n) elasticZeroLatency (fun _ : Fin 1 => 1) <
        (2 / 3 + δ) *
          elasticSocialSurplus (elasticTightnessUtility n) elasticZeroLatency
            (fun _ : Fin 1 => 2) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  refine ⟨n, ?_⟩
  simp only [elasticSocialSurplus, elasticZeroLatency, Fin.sum_univ_one, zero_mul, sub_zero,
    elasticTightnessUtility_two_eq]
  have hgt : 1 < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
  have hu1_ge : 1 ≤ elasticTightnessUtility n 1 := elasticTightnessUtility_one_ge_one n
  have hu1_le : elasticTightnessUtility n 1 ≤ 1 + 1 / (2 * ((n : ℝ) + 2)) :=
    elasticTightnessUtility_one_le n
  have h2 : 1 / (6 * ((n : ℝ) + 2)) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 : (1 / 3) * (1 / (2 * ((n : ℝ) + 2))) = 1 / (6 * ((n : ℝ) + 2)) := by
    have : ((n : ℝ) + 2) ≠ 0 := by positivity
    field_simp
    ring
  nlinarith

end ElasticTightnessFamily

end Cslib.GameTheory
