/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MartonTransportation
import CslibFrontier.Probability.BinaryKL
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-dimensional Marton–Samson–Dembo conditional $T_2$ inequalities

Develops the scalar calculus inequalities, the 1D conditional squared disagreement functional
`oneDimT2`, Marton–Samson and Dembo's sharp support-floor bounds against `klSum`, the sharp
uniform-Boolean sandwich, and the exact diagonal characterization of TV-optimal couplings.
Re-exported by `CslibFrontier.Probability.MartonConditionalTransport`.

## Main definitions

* `Cslib.Probability.PMF.oneDimT2`: 1D conditional squared disagreement functional `τ_X(μ, ν)`.

## Main results

* `Cslib.Probability.PMF.dist_sq_le_oneDimT2`, `Cslib.Probability.PMF.dist_sq_le_oneDimT2_swap`:
  Cauchy–Schwarz lower bounds `dist μ ν ^ 2 ≤ oneDimT2 μ ν`.
* `Cslib.Probability.PMF.oneDimT2_add_swap_le_two_mul_klSum`: 1D Marton–Samson joint $T_2$ bound.
* `Cslib.Probability.PMF.oneDimT2_le_dembo_klSum`,
  `Cslib.Probability.PMF.oneDimT2_swap_le_dembo_klSum`: Dembo's sharp `2 * (1 - θ)` 1D bounds.
* `Cslib.Probability.PMF.oneDimT2_uniformBool_sandwich`: sharp factor-1 sandwich on `Bool`.
* `Cslib.Probability.PMF.optimal_coupling_diag_eq_min`,
  `Cslib.Probability.PMF.optimal_coupling_condDisagree_left`,
  `Cslib.Probability.PMF.optimal_coupling_condDisagreeSq_left`,
  `Cslib.Probability.PMF.optimal_coupling_condDisagreeSq_right`: exact diagonal characterization
  of TV-optimal couplings.

## References

* [S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*,
  2013][BoucheronLugosiMassart2013]
* [A. Dembo, *Information Inequalities and Concentration of Measure*, 1997][Dembo1997]
* [K. Marton, *Bounding $\bar{d}$-Distance by Informational Divergence: A Method to Prove Measure
  Concentration*, 1996][Marton1996]
-/

public section

namespace Cslib.Probability.PMF

open Finset Set InformationTheory Cslib.Probability
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ### Scalar calculus lemmas -/

section ScalarInequalities

private theorem monotoneOn_Icc_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hnn : ∀ t ∈ Ioo a b, 0 ≤ f' t) : MonotoneOn f (Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hc
    (fun t ht => (hd t (by rwa [interior_Icc] at ht)).hasDerivWithinAt)
    (fun t ht => hnn t (by rwa [interior_Icc] at ht))

private theorem le_of_deriv_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hnp : ∀ t ∈ Ioo a b, f' t ≤ 0) : f b ≤ f a :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hc
    (fun t ht => (hd t (by rwa [interior_Icc] at ht)).hasDerivWithinAt)
    (fun t ht => hnp t (by rwa [interior_Icc] at ht)) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

private theorem hasDerivAt_two_mul_klFun {x : ℝ} (hx0 : 0 < x) :
    HasDerivAt (fun y => 2 * (y * Real.log y + 1 - y)) (2 * Real.log x) x := by
  have hd1 := (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0.ne')
  refine (((hd1.add_const 1).sub (hasDerivAt_id x)).const_mul 2).congr_deriv ?_
  simp only [id_eq]
  field_simp [hx0.ne']
  ring

private theorem one_sub_sq_le_two_mul_klFun {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) ^ 2 ≤ 2 * klFun t := by
  rcases ht0.eq_or_lt with rfl | htpos
  · simp [klFun_apply]
  let g : ℝ → ℝ := fun x => 2 * (x * Real.log x + 1 - x) - (1 - x) ^ 2
  have hc : ContinuousOn g (Icc t 1) := by
    refine ContinuousOn.sub ?_ (by fun_prop)
    refine ContinuousOn.const_mul (ContinuousOn.sub (ContinuousOn.add ?_ continuousOn_const)
      continuousOn_id) 2
    exact continuousOn_id.mul (Real.continuousOn_log.mono fun x hx => (htpos.trans_le hx.1).ne')
  have hd : ∀ x ∈ Ioo t 1, HasDerivAt g (2 * (Real.log x - (x - 1))) x := fun x hx => by
    have hd3 : HasDerivAt (fun y => (1 - y) ^ 2) (-2 * (1 - x)) x := by
      refine (((hasDerivAt_id x).const_sub 1).pow 2).congr_deriv ?_
      simp only [id_eq]
      ring
    exact ((hasDerivAt_two_mul_klFun (htpos.trans hx.1)).sub hd3).congr_deriv (by ring)
  have hle : g 1 ≤ g t := le_of_deriv_nonpos ht1 hc hd fun x hx => by
    linarith [Real.log_le_sub_one_of_pos (htpos.trans hx.1)]
  have hg1 : g 1 = 0 := by norm_num [g]
  rw [klFun_apply]
  linarith

private theorem sub_one_sq_div_le_two_mul_klFun {t : ℝ} (ht1 : 1 ≤ t) :
    (t - 1) ^ 2 / t ≤ 2 * klFun t := by
  let h : ℝ → ℝ := fun x => 2 * (x * Real.log x + 1 - x) - (x - 1) ^ 2 / x
  have hc : ContinuousOn h (Icc 1 t) := by
    have hne : ∀ x ∈ Icc (1 : ℝ) t, x ≠ 0 := fun x hx => (zero_lt_one.trans_le hx.1).ne'
    refine ContinuousOn.sub ?_ (ContinuousOn.div (by fun_prop) continuousOn_id hne)
    refine ContinuousOn.const_mul (ContinuousOn.sub (ContinuousOn.add ?_ continuousOn_const)
      continuousOn_id) 2
    exact continuousOn_id.mul (Real.continuousOn_log.mono hne)
  have hd : ∀ x ∈ Ioo 1 t, HasDerivAt h (2 * Real.log x - 1 + 1 / x ^ 2) x := fun x hx => by
    have hx0 : 0 < x := zero_lt_one.trans hx.1
    have hd3 : HasDerivAt (fun y => (y - 1) ^ 2 / y) (1 - 1 / x ^ 2) x := by
      refine ((((hasDerivAt_id x).sub_const 1).pow 2).div (hasDerivAt_id x) hx0.ne').congr_deriv ?_
      simp only [id_eq, Pi.pow_apply]
      field_simp [hx0.ne']
      ring
    exact ((hasDerivAt_two_mul_klFun hx0).sub hd3).congr_deriv (by ring)
  have hle : h 1 ≤ h t := monotoneOn_Icc_of_hasDerivAt_nonneg hc hd (fun x hx => by
    have hx0 : 0 < x := zero_lt_one.trans hx.1
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
    rw [Real.log_inv] at hlog
    have hsq : 0 ≤ (1 - x⁻¹) ^ 2 := sq_nonneg _
    have hdiv : 1 / x ^ 2 = x⁻¹ ^ 2 := by rw [one_div, inv_pow]
    rw [hdiv]
    nlinarith) ⟨le_rfl, ht1⟩ ⟨ht1, le_rfl⟩ ht1
  have hh1 : h 1 = 0 := by norm_num [h]
  rw [klFun_apply]
  linarith

private theorem dembo_binary_zero_le {q : ℝ} (hq0 : 0 < q) (hqhalf : q ≤ 1 / 2) :
    q / (2 * (1 - q)) ≤ -Real.log (1 - q) := by
  let φ : ℝ → ℝ := fun t => -Real.log (1 - t) - t / (2 * (1 - t))
  have h1sub : ∀ t ∈ Icc (0 : ℝ) q, 0 < 1 - t := fun t ht => by linarith [ht.2]
  have hc : ContinuousOn φ (Icc 0 q) := by
    refine ContinuousOn.sub ?_ ?_
    · exact (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
        fun t ht => (h1sub t ht).ne').neg
    · exact continuousOn_id.div (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        fun t ht => mul_ne_zero two_ne_zero (h1sub t ht).ne'
  have hd : ∀ t ∈ Ioo 0 q, HasDerivAt φ ((1 - 2 * t) / (2 * (1 - t) ^ 2)) t := fun t ht => by
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hd1 : HasDerivAt (fun y => -Real.log (1 - y)) (1 / (1 - t)) t := by
      refine ((((hasDerivAt_id t).const_sub 1).log h1t.ne').neg).congr_deriv ?_
      simp only [id_eq]
      field_simp [h1t.ne']
    have hd2 : HasDerivAt (fun y => y / (2 * (1 - y))) (1 / (2 * (1 - t) ^ 2)) t := by
      refine ((hasDerivAt_id t).div (((hasDerivAt_id t).const_sub 1).const_mul 2)
        (mul_ne_zero two_ne_zero h1t.ne')).congr_deriv ?_
      simp only [id_eq]
      field_simp [h1t.ne']
      ring
    refine (hd1.sub hd2).congr_deriv ?_
    field_simp [h1t.ne']
    ring
  have hle : φ 0 ≤ φ q := monotoneOn_Icc_of_hasDerivAt_nonneg hc hd
    (fun t ht => div_nonneg (by linarith [ht.2]) (by positivity))
    ⟨le_rfl, hq0.le⟩ ⟨hq0.le, le_rfl⟩ hq0.le
  have hφ0 : φ 0 = 0 := by norm_num [φ]
  linarith

private theorem dembo_binary_deriv_nonpos {t q : ℝ} (ht0 : 0 < t) (htq : t ≤ q)
    (hqhalf : q ≤ 1 / 2) :
    Real.log (t / q) - Real.log ((1 - t) / (1 - q)) + (q - t) / (q * (1 - q)) ≤ 0 := by
  have hq0 : 0 < q := ht0.trans_le htq
  have h1q : 0 < 1 - q := by linarith
  let F' : ℝ → ℝ := fun y =>
    Real.log (y / q) - Real.log ((1 - y) / (1 - q)) + (q - y) / (q * (1 - q))
  have hc' : ContinuousOn F' (Icc t q) := by
    refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) (by fun_prop)
    · exact Real.continuousOn_log.comp (continuousOn_id.div_const q)
        fun y hy => (div_pos (ht0.trans_le hy.1) hq0).ne'
    · exact Real.continuousOn_log.comp ((continuousOn_const.sub continuousOn_id).div_const (1 - q))
        fun y hy => (div_pos (by linarith [hy.2]) h1q).ne'
  have hd' : ∀ y ∈ Ioo t q, HasDerivAt F' (1 / y + 1 / (1 - y) - 1 / (q * (1 - q))) y :=
    fun y hy => by
      have hy0 : 0 < y := ht0.trans hy.1
      have h1y : 0 < 1 - y := by linarith [hy.2]
      have h1 := ((hasDerivAt_id y).div_const q).log (div_pos hy0 hq0).ne'
      have h2 := (((hasDerivAt_id y).const_sub 1).div_const (1 - q)).log (div_pos h1y h1q).ne'
      have h3 := ((hasDerivAt_id y).const_sub q).div_const (q * (1 - q))
      refine ((h1.sub h2).add h3).congr_deriv ?_
      simp only [id_eq]
      field_simp [hy0.ne', h1y.ne', hq0.ne', h1q.ne']
      ring
  have hmono : F' t ≤ F' q := monotoneOn_Icc_of_hasDerivAt_nonneg hc' hd' (fun y hy => by
    have hy0 : 0 < y := ht0.trans hy.1
    have h1y : 0 < 1 - y := by linarith [hy.2]
    have hdiff : 0 ≤ q * (1 - q) - y * (1 - y) := by
      have : q * (1 - q) - y * (1 - y) = (q - y) * (1 - q - y) := by ring
      rw [this]
      exact mul_nonneg (by linarith [hy.2]) (by linarith [hy.2])
    rw [show 1 / y + 1 / (1 - y) - 1 / (q * (1 - q)) =
      (q * (1 - q) - y * (1 - y)) / (y * (1 - y) * (q * (1 - q))) by
      field_simp [hy0.ne', h1y.ne', hq0.ne', h1q.ne']
      ring]
    exact div_nonneg hdiff (by positivity)) ⟨le_rfl, htq⟩ ⟨htq, le_rfl⟩ htq
  have hF'q : F' q = 0 := by simp [F', div_self hq0.ne', div_self h1q.ne']
  linarith

/-- Dembo's binary KL quadratic lower bound [Dembo1997]: for `0 ≤ p ≤ q ≤ 1 / 2` with `q > 0`,
`(q - p) ^ 2 / (2 * q * (1 - q)) ≤ binaryKL p q`. -/
private theorem dembo_binary_le_binaryKL {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q)
    (hq0 : 0 < q) (hqhalf : q ≤ 1 / 2) :
    (q - p) ^ 2 / (2 * q * (1 - q)) ≤ binaryKL p q := by
  have hq1 : q < 1 := by linarith
  rcases hp0.eq_or_lt with rfl | hppos
  · rw [binaryKL_eq_mul_log hq0 hq1]
    simp only [zero_mul, zero_add, sub_zero, one_mul, one_div, Real.log_inv]
    have hrew : q ^ 2 / (2 * q * (1 - q)) = q / (2 * (1 - q)) := by
      field_simp [hq0.ne', (sub_pos.mpr hq1).ne']
    rw [hrew]
    exact dembo_binary_zero_le hq0 hqhalf
  let F : ℝ → ℝ := fun t => binaryKL t q - (q - t) ^ 2 / (2 * q * (1 - q))
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hdF : ∀ t ∈ Ioo p q, HasDerivAt F
      (Real.log (t / q) - Real.log ((1 - t) / (1 - q)) + (q - t) / (q * (1 - q))) t := by
    intro t ht
    have hkl := hasDerivAt_binaryKL_left (hppos.trans ht.1) (ht.2.trans hq1) hq0 hq1
    have hquad : HasDerivAt (fun y => (q - y) ^ 2 / (2 * q * (1 - q)))
        (-(q - t) / (q * (1 - q))) t := by
      refine ((((hasDerivAt_id t).const_sub q).pow 2).div_const (2 * q * (1 - q))).congr_deriv ?_
      simp only [id_eq]
      field_simp [hq0.ne', h1q.ne']
      ring
    exact (hkl.sub hquad).congr_deriv (by ring)
  have hcF : ContinuousOn F (Icc p q) :=
    (continuous_binaryKL_left q).continuousOn.sub (by fun_prop)
  have hFq : F q = 0 := by simp [F]
  have hle := le_of_deriv_nonpos hpq hcF hdF fun t ht =>
    dembo_binary_deriv_nonpos (hppos.trans ht.1) ht.2.le hqhalf
  linarith

private noncomputable def klExcess (x t : ℝ) : ℝ :=
  x * klFun ((x + t) / x)

private theorem klExcess_eq {x t : ℝ} (hx : 0 < x) :
    klExcess x t = (x + t) * Real.log ((x + t) / x) - t := by
  unfold klExcess
  rw [klFun_apply]
  field_simp [hx.ne']
  ring

private theorem klExcess_zero (x : ℝ) : klExcess x 0 = 0 := by
  by_cases hx : x = 0 <;> simp [klExcess, hx, klFun_one]

private theorem klExcess_superadd {x a b : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    klExcess x a + klExcess x b ≤ klExcess x (a + b) := by
  let f : ℝ → ℝ := fun t => klExcess x (a + t) - klExcess x a - klExcess x t
  have hderiv : ∀ t ∈ Ioo 0 b,
      HasDerivAt f (Real.log ((x + a + t) / x) - Real.log ((x + t) / x)) t := fun t ht => by
    have hd (c : ℝ) (hc : 0 < x + c + t) :
        HasDerivAt (fun y => klExcess x (c + y)) (Real.log ((x + c + t) / x)) t := by
      have heq : (fun y => klExcess x (c + y)) =ᶠ[nhds t]
          fun y => (x + (c + y)) * Real.log ((x + (c + y)) / x) - (c + y) :=
        Filter.Eventually.of_forall fun _ => klExcess_eq hx
      have hlin : HasDerivAt (fun y => x + (c + y)) 1 t := by
        simpa using ((hasDerivAt_id t).const_add c).const_add x
      have hlog := (hlin.div_const x).log (div_pos (by linarith) hx).ne'
      have hsub := (hasDerivAt_id t).const_add c
      refine (((hlin.mul hlog).sub hsub).congr_deriv ?_).congr_of_eventuallyEq heq
      have hne : x + (c + t) ≠ 0 := by linarith
      rw [show x + c + t = x + (c + t) by ring]
      field_simp [hx.ne', hne]
      ring
    have ha' := hd a (by linarith [ht.1])
    have h0' := hd 0 (by linarith [ht.1])
    simp only [zero_add, add_zero] at h0'
    exact ((ha'.sub_const _).sub h0').congr_deriv (by ring)
  have hc : ContinuousOn f (Icc 0 b) := by
    have hce (c : ℝ) (hc0 : 0 ≤ c) : ContinuousOn (fun y => klExcess x (c + y)) (Icc 0 b) := by
      refine ContinuousOn.congr
        (f := fun y => (x + (c + y)) * Real.log ((x + (c + y)) / x) - (c + y))
        ?_ (fun _ _ => klExcess_eq hx)
      refine ContinuousOn.sub (ContinuousOn.mul (by fun_prop) ?_) (by fun_prop)
      exact Real.continuousOn_log.comp
        ((continuousOn_const.add (continuousOn_const.add continuousOn_id)).div_const x)
        fun y hy => (div_pos (by linarith [hy.1]) hx).ne'
    have h0 := hce 0 le_rfl
    simp only [zero_add] at h0
    exact ((hce a ha).sub continuousOn_const).sub h0
  have hle : f 0 ≤ f b := monotoneOn_Icc_of_hasDerivAt_nonneg hc hderiv (fun t ht => by
    have h1 : 0 < (x + t) / x := div_pos (by linarith [ht.1]) hx
    have h2 : (x + t) / x ≤ (x + a + t) / x := by
      gcongr
      linarith
    linarith [Real.log_le_log h1 h2]) ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩ hb
  have hf0 : f 0 = 0 := by simp [f, klExcess_zero]
  linarith

private theorem klExcess_antitone_left {x y t : ℝ} (hx : 0 < x) (hxy : x ≤ y) (ht : 0 ≤ t) :
    klExcess y t ≤ klExcess x t := by
  let g : ℝ → ℝ := fun u => (u + t) * Real.log ((u + t) / u) - t
  have hpos : ∀ u ∈ Icc x y, 0 < u := fun u hu => hx.trans_le hu.1
  have hc : ContinuousOn g (Icc x y) := by
    refine ContinuousOn.sub (ContinuousOn.mul (by fun_prop) ?_) continuousOn_const
    exact Real.continuousOn_log.comp
      ((continuousOn_id.add continuousOn_const).div continuousOn_id fun u hu => (hpos u hu).ne')
      fun u hu => (div_pos (by linarith [hpos u hu]) (hpos u hu)).ne'
  have hd : ∀ u ∈ Ioo x y, HasDerivAt g (Real.log ((u + t) / u) - t / u) u := fun u hu => by
    have hu0 : 0 < u := hx.trans hu.1
    have hut : 0 < u + t := by linarith
    have hlin : HasDerivAt (fun v => v + t) 1 u := (hasDerivAt_id u).add_const t
    have hdiv := hlin.div (hasDerivAt_id u) hu0.ne'
    have hlog := hdiv.log (div_pos hut hu0).ne'
    refine ((hlin.mul hlog).sub_const t).congr_deriv ?_
    simp only [id_eq, Pi.div_apply]
    field_simp [hu0.ne', hut.ne']
    ring
  have hle : g y ≤ g x := le_of_deriv_nonpos hxy hc hd fun u hu => by
    have hu0 : 0 < u := hx.trans hu.1
    have hlog := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < u + t) hu0)
    have hrew : (u + t) / u - 1 = t / u := by
      field_simp [hu0.ne']
      ring
    linarith
  rw [klExcess_eq hx, klExcess_eq (hx.trans_le hxy)]
  exact hle

private theorem klExcess_sum_le {ι : Type*} (s : Finset ι) {x : ℝ} (hx : 0 < x)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, klExcess x (f i) ≤ klExcess x (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [klExcess_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hfs
    exact (add_le_add le_rfl (ih hfs)).trans (klExcess_superadd hx hfa hsum_nn)

/-- Finite log-sum / perspective Jensen inequality for `klFun`: for nonnegative `a, b` on `s`
with `b i = 0 → a i = 0` and `0 < ∑ i ∈ s, b i`,
`(∑ i ∈ s, b i) * klFun ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) ≤ ∑ i ∈ s, b i * klFun (a i / b i)`. -/
private theorem sum_mul_klFun_div_ge {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (habs : ∀ i ∈ s, b i = 0 → a i = 0) (hB : 0 < ∑ i ∈ s, b i) :
    (∑ i ∈ s, b i) * klFun ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) ≤
      ∑ i ∈ s, b i * klFun (a i / b i) := by
  set B := ∑ i ∈ s, b i
  have h := InformationTheory.convexOn_klFun.map_sum_le (t := s) (w := fun i => b i / B)
    (p := fun i => a i / b i) (fun i hi => div_nonneg (hb i hi) hB.le)
    (by rw [← Finset.sum_div, div_self hB.ne']) (fun i hi => div_nonneg (ha i hi) (hb i hi))
  have hnum : ∑ i ∈ s, (b i / B) • (a i / b i) = (∑ i ∈ s, a i) / B := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    rcases (hb i hi).eq_or_lt with hb0 | hbpos
    · simp [← hb0, habs i hi hb0.symm]
    · simp only [smul_eq_mul]
      field_simp [hbpos.ne', hB.ne']
  rw [hnum] at h
  have hmul := mul_le_mul_of_nonneg_left h hB.le
  simpa only [smul_eq_mul, Finset.mul_sum, ← mul_assoc, mul_div_cancel₀ _ hB.ne'] using hmul

end ScalarInequalities

/-! ### 1D conditional $T_2$ bounds and TV-optimal coupling diagonal identities -/

section OneDimT2

variable {α : Type*} [Fintype α]

/-- 1D conditional squared disagreement functional
`τ_X(μ, ν) = ∑ a, μ(a) * max(0, 1 - ν(a) / μ(a))²`. Under any TV-optimal coupling of `(μ, ν)`,
this equals `E_{X ~ μ}[Pr[X ≠ Y | X]²]`. Swapping the arguments gives `τ_Y(μ, ν) = oneDimT2 ν μ`. -/
@[expose] noncomputable def oneDimT2 (μ ν : PMF α) : ℝ :=
  ∑ a, (μ a).toReal * max 0 (1 - (ν a).toReal / (μ a).toReal) ^ 2

theorem oneDimT2_nonneg (μ ν : PMF α) : 0 ≤ oneDimT2 μ ν :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

@[simp] theorem oneDimT2_self (μ : PMF α) : oneDimT2 μ μ = 0 := by
  unfold oneDimT2
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : (μ a).toReal = 0
  · simp [ha]
  · simp [div_self ha]

private theorem oneDimT2_term_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * max 0 (1 - y / x) ^ 2 = if y < x then (x - y) ^ 2 / x else 0 := by
  by_cases h : y < x
  · have hxpos : 0 < x := lt_of_le_of_lt hy h
    rw [ite_eq_left h]
    have hnn : 0 ≤ 1 - y / x := by
      rw [sub_nonneg, div_le_one hxpos]
      exact h.le
    rw [max_eq_right hnn]
    field_simp [hxpos.ne']
  · rw [ite_eq_right h]
    rcases hx.eq_or_lt with rfl | hxpos
    · simp
    · have hnp : 1 - y / x ≤ 0 := by
        rw [sub_nonpos, one_le_div hxpos]
        exact not_lt.mp h
      rw [max_eq_left hnp]
      ring

private theorem oneDimT2_eq_sum_filter (μ ν : PMF α) :
    oneDimT2 μ ν =
      ∑ a ∈ Finset.univ.filter (fun a => (ν a).toReal < (μ a).toReal),
        ((μ a).toReal - (ν a).toReal) ^ 2 / (μ a).toReal := by
  classical
  unfold oneDimT2
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ _ =>
    oneDimT2_term_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private theorem klSum_eq_sum_mul_klFun {μ ν : PMF α} (hsupp : μ.support ⊆ ν.support) :
    klSum μ ν = ∑ a, (ν a).toReal * klFun ((μ a).toReal / (ν a).toReal) := by
  unfold klSum
  have hterm (a : α) : (ν a).toReal * klFun ((μ a).toReal / (ν a).toReal) =
      (μ a).toReal * Real.log ((μ a).toReal / (ν a).toReal) + (ν a).toReal - (μ a).toReal := by
    by_cases hν : ν a = 0
    · have hμ : μ a = 0 :=
        (PMF.apply_eq_zero_iff μ a).mpr fun hma => (PMF.apply_eq_zero_iff ν a).mp hν (hsupp hma)
      simp [hν, hμ]
    · have hνpos : 0 < (ν a).toReal := ENNReal.toReal_pos hν (PMF.apply_ne_top _ _)
      rw [klFun_apply]
      field_simp [hνpos.ne']
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_toReal, add_sub_cancel_right]

private theorem exists_gt_of_exists_lt_pmf {μ ν : PMF α}
    (hne : (Finset.univ.filter (fun a : α => (μ a).toReal < (ν a).toReal)).Nonempty) :
    (Finset.univ.filter (fun a : α => (ν a).toReal < (μ a).toReal)).Nonempty := by
  classical
  by_contra h
  have hall : ∀ a, (μ a).toReal ≤ (ν a).toReal := fun a =>
    not_lt.mp fun hlt => h ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩⟩
  obtain ⟨b, hb⟩ := hne
  have hsum_lt : ∑ a, (μ a).toReal < ∑ a, (ν a).toReal :=
    Finset.sum_lt_sum (fun a _ => hall a) ⟨b, Finset.mem_univ b, (Finset.mem_filter.mp hb).2⟩
  rw [sum_toReal, sum_toReal] at hsum_lt
  exact lt_irrefl 1 hsum_lt

private theorem dist_sq_le_filter_mass_mul_oneDimT2 (μ ν : PMF α) :
    dist μ ν ^ 2 ≤
      (∑ a ∈ Finset.univ.filter (fun a : α => (ν a).toReal < (μ a).toReal), (μ a).toReal) *
        oneDimT2 μ ν := by
  classical
  let s := Finset.univ.filter (fun a : α => (ν a).toReal < (μ a).toReal)
  have hdist : dist μ ν = ∑ a ∈ s, ((μ a).toReal - (ν a).toReal) := dist_eq_sum_filter_lt μ ν
  have hrew : ∀ a ∈ s, (μ a).toReal - (ν a).toReal =
      Real.sqrt (μ a).toReal * (((μ a).toReal - (ν a).toReal) / Real.sqrt (μ a).toReal) := by
    intro a ha
    have hμpos : 0 < (μ a).toReal :=
      lt_of_le_of_lt ENNReal.toReal_nonneg (Finset.mem_filter.mp ha).2
    rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hμpos).ne']
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun a => Real.sqrt (μ a).toReal)
    (fun a => ((μ a).toReal - (ν a).toReal) / Real.sqrt (μ a).toReal)
  rw [← Finset.sum_congr rfl hrew, ← hdist] at hcs
  have hleft : ∑ a ∈ s, Real.sqrt (μ a).toReal ^ 2 = ∑ a ∈ s, (μ a).toReal := by
    simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg]
  have hright : ∑ a ∈ s, (((μ a).toReal - (ν a).toReal) / Real.sqrt (μ a).toReal) ^ 2 =
      oneDimT2 μ ν := by
    rw [oneDimT2_eq_sum_filter]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [div_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  rwa [hleft, hright] at hcs

/-- Cauchy–Schwarz lower bound: `dist μ ν ^ 2 ≤ oneDimT2 μ ν` for finite distributions `μ, ν`. -/
theorem dist_sq_le_oneDimT2 (μ ν : PMF α) : dist μ ν ^ 2 ≤ oneDimT2 μ ν := by
  classical
  have hmass :
      ∑ a ∈ Finset.univ.filter (fun a : α => (ν a).toReal < (μ a).toReal), (μ a).toReal ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg (f := fun a => (μ a).toReal)
      fun _ => ENNReal.toReal_nonneg).trans_eq (sum_toReal μ)
  exact (dist_sq_le_filter_mass_mul_oneDimT2 μ ν).trans
    (by nlinarith [oneDimT2_nonneg μ ν])

/-- Symmetric Cauchy–Schwarz lower bound: `dist μ ν ^ 2 ≤ oneDimT2 ν μ`. -/
theorem dist_sq_le_oneDimT2_swap (μ ν : PMF α) : dist μ ν ^ 2 ≤ oneDimT2 ν μ := by
  rw [dist_comm]
  exact dist_sq_le_oneDimT2 ν μ

/-- **1D Marton–Samson joint conditional $T_2$ inequality** [Marton1996,
BoucheronLugosiMassart2013]: `oneDimT2 μ ν + oneDimT2 ν μ ≤ 2 * klSum μ ν` whenever
`μ.support ⊆ ν.support`. -/
theorem oneDimT2_add_swap_le_two_mul_klSum {μ ν : PMF α} (hsupp : μ.support ⊆ ν.support) :
    oneDimT2 μ ν + oneDimT2 ν μ ≤ 2 * klSum μ ν := by
  rw [klSum_eq_sum_mul_klFun hsupp, Finset.mul_sum]
  unfold oneDimT2
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [oneDimT2_term_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    oneDimT2_term_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  by_cases hν : ν a = 0
  · have hμ : μ a = 0 :=
      (PMF.apply_eq_zero_iff μ a).mpr fun hma => (PMF.apply_eq_zero_iff ν a).mp hν (hsupp hma)
    simp [hν, hμ]
  have hνpos : 0 < (ν a).toReal := ENNReal.toReal_pos hν (PMF.apply_ne_top _ _)
  set t := (μ a).toReal / (ν a).toReal
  have ht0 : 0 ≤ t := div_nonneg ENNReal.toReal_nonneg hνpos.le
  rcases lt_trichotomy (ν a).toReal (μ a).toReal with hlt | heq | hgt
  · have ht1 : 1 ≤ t := (one_le_div hνpos).mpr hlt.le
    rw [ite_eq_left hlt, ite_eq_right (not_lt.mpr hlt.le), add_zero]
    have hrew : ((μ a).toReal - (ν a).toReal) ^ 2 / (μ a).toReal =
        (ν a).toReal * ((t - 1) ^ 2 / t) := by
      have hμpos : 0 < (μ a).toReal := hνpos.trans hlt
      simp only [t]
      field_simp [hνpos.ne', hμpos.ne']
    rw [hrew]
    nlinarith [sub_one_sq_div_le_two_mul_klFun ht1]
  · rw [heq, ite_eq_right (lt_irrefl _), add_zero]
    simp only [t, heq, div_self (heq ▸ hνpos.ne'), klFun_one, mul_zero, le_rfl]
  · have ht1 : t ≤ 1 := (div_le_one hνpos).mpr hgt.le
    rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_left hgt, zero_add]
    have hrew : ((ν a).toReal - (μ a).toReal) ^ 2 / (ν a).toReal =
        (ν a).toReal * (1 - t) ^ 2 := by
      simp only [t]
      field_simp [hνpos.ne']
    rw [hrew]
    nlinarith [one_sub_sq_le_two_mul_klFun ht0 ht1]

private theorem dist_sq_le_one_sub_mul_oneDimT2_swap {μ ν : PMF α} {θ : ℝ}
    {a₀ : α} (ha₀_lt : (ν a₀).toReal < (μ a₀).toReal) (hθa₀ : θ ≤ (ν a₀).toReal) :
    dist μ ν ^ 2 ≤ (1 - θ) * oneDimT2 ν μ := by
  classical
  let sNeg := Finset.univ.filter (fun a : α => (μ a).toReal < (ν a).toReal)
  have hqNeg : ∑ a ∈ sNeg, (ν a).toReal ≤ 1 - θ := by
    have hnotmem : a₀ ∉ sNeg := fun h => by linarith [(Finset.mem_filter.mp h).2]
    have hsub : sNeg ⊆ Finset.univ.erase a₀ := fun a ha =>
      Finset.mem_erase.mpr ⟨fun heq => hnotmem (heq ▸ ha), Finset.mem_univ a⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a => (ν a).toReal) hsub
      (fun _ _ _ => ENNReal.toReal_nonneg)
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ a₀), sum_toReal] at hle
    linarith
  rw [dist_comm]
  exact (dist_sq_le_filter_mass_mul_oneDimT2 ν μ).trans
    (mul_le_mul_of_nonneg_right hqNeg (oneDimT2_nonneg ν μ))

private theorem dembo_empty_filter_le {μ ν ρ σ : PMF α} (hsupp : μ.support ⊆ ν.support)
    {θ : ℝ} (hθ : ∀ a ∈ ν.support, θ ≤ (ν a).toReal)
    (hne : ¬(Finset.univ.filter (fun a : α => (σ a).toReal < (ρ a).toReal)).Nonempty) :
    oneDimT2 ρ σ ≤ 2 * (1 - θ) * klSum μ ν := by
  classical
  rw [oneDimT2_eq_sum_filter, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
  obtain ⟨a₀, ha₀⟩ := ν.support_nonempty
  have hθ_le_1 : θ ≤ 1 := (hθ a₀ ha₀).trans (toReal_apply_le_one ν a₀)
  exact mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hθ_le_1)) (klSum_nonneg hsupp)

/-- **Dembo's sharp `2 * (1 - θ)` 1D conditional $T_2$ inequality ($X$-side)** [Dembo1997]:
if `θ` lower-bounds `(ν a).toReal` on `ν.support`, then
`oneDimT2 μ ν ≤ 2 * (1 - θ) * klSum μ ν`. -/
theorem oneDimT2_le_dembo_klSum {μ ν : PMF α} (hsupp : μ.support ⊆ ν.support)
    {θ : ℝ} (hθ : ∀ a ∈ ν.support, θ ≤ (ν a).toReal) :
    oneDimT2 μ ν ≤ 2 * (1 - θ) * klSum μ ν := by
  classical
  set sPos := Finset.univ.filter (fun a : α => (ν a).toReal < (μ a).toReal)
  by_cases hne : sPos.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hne
    have ha₀_lt : (ν a₀).toReal < (μ a₀).toReal := (Finset.mem_filter.mp ha₀).2
    have ha₀_supp : a₀ ∈ ν.support := hsupp ((PMF.mem_support_iff μ a₀).mpr fun hz => by
      rw [hz, ENNReal.toReal_zero] at ha₀_lt
      linarith [(ENNReal.toReal_nonneg : 0 ≤ (ν a₀).toReal)])
    have hθX : θ * oneDimT2 μ ν ≤ dist μ ν ^ 2 := by
      rw [oneDimT2_eq_sum_filter, Finset.mul_sum, dist_eq_sum_filter_lt]
      have hterm : ∀ a ∈ sPos, θ * (((μ a).toReal - (ν a).toReal) ^ 2 / (μ a).toReal) ≤
          ((μ a).toReal - (ν a).toReal) ^ 2 := fun a ha => by
        have hlt : (ν a).toReal < (μ a).toReal := (Finset.mem_filter.mp ha).2
        have hμpos : 0 < (μ a).toReal := lt_of_le_of_lt ENNReal.toReal_nonneg hlt
        have hasupp : a ∈ ν.support := hsupp ((PMF.mem_support_iff μ a).mpr fun hz => by
          rw [hz, ENNReal.toReal_zero] at hlt
          linarith [(ENNReal.toReal_nonneg : 0 ≤ (ν a).toReal)])
        have hθ_le_μ : θ ≤ (μ a).toReal := (hθ a hasupp).trans hlt.le
        rw [mul_div_assoc', div_le_iff₀ hμpos]
        nlinarith [sq_nonneg ((μ a).toReal - (ν a).toReal)]
      exact (Finset.sum_le_sum hterm).trans (Finset.sum_sq_le_sq_sum_of_nonneg fun a ha =>
        sub_nonneg.mpr (Finset.mem_filter.mp ha).2.le)
    have hθ_le_1 : θ ≤ 1 := (hθ a₀ ha₀_supp).trans (toReal_apply_le_one ν a₀)
    have hdistY := dist_sq_le_one_sub_mul_oneDimT2_swap ha₀_lt (hθ a₀ ha₀_supp)
    have hjoint := oneDimT2_add_swap_le_two_mul_klSum hsupp
    nlinarith [oneDimT2_nonneg μ ν, oneDimT2_nonneg ν μ]
  · exact dembo_empty_filter_le hsupp hθ hne

private theorem sum_binaryKL_filter_lt_le_klSum {μ ν : PMF α} (hsupp : μ.support ⊆ ν.support) :
    ∑ b ∈ Finset.univ.filter (fun a => (μ a).toReal < (ν a).toReal),
        binaryKL (μ b).toReal (ν b).toReal ≤ klSum μ ν := by
  classical
  set sPos := Finset.univ.filter (fun a : α => (ν a).toReal < (μ a).toReal)
  set sNeg := Finset.univ.filter (fun a : α => (μ a).toReal < (ν a).toReal)
  by_cases hne : sNeg.Nonempty
  · obtain ⟨a₀, ha₀⟩ := exists_gt_of_exists_lt_pmf hne
    set x := ∑ a ∈ sPos, (ν a).toReal
    have hxpos : 0 < x := by
      have hμ0 : μ a₀ ≠ 0 := fun hz => by
        linarith [(Finset.mem_filter.mp ha₀).2, hz ▸ (ENNReal.toReal_zero : (0 : ℝ≥0∞).toReal = 0),
          (ENNReal.toReal_nonneg : 0 ≤ (ν a₀).toReal)]
      have hν0 : ν a₀ ≠ 0 :=
        (PMF.mem_support_iff ν a₀).mp (hsupp ((PMF.mem_support_iff μ a₀).mpr hμ0))
      exact lt_of_lt_of_le (ENNReal.toReal_pos hν0 (PMF.apply_ne_top _ _))
        (Finset.single_le_sum (fun _ _ => ENNReal.toReal_nonneg) ha₀)
    have hdelta : ∑ b ∈ sNeg, ((ν b).toReal - (μ b).toReal) =
        ∑ a ∈ sPos, ((μ a).toReal - (ν a).toReal) := by
      rw [← dist_eq_sum_filter_lt μ ν, dist_comm, dist_eq_sum_filter_lt ν μ]
    have hstep1 : ∑ b ∈ sNeg, binaryKL (μ b).toReal (ν b).toReal ≤
        ∑ b ∈ sNeg, (ν b).toReal * klFun ((μ b).toReal / (ν b).toReal) +
          ∑ b ∈ sNeg, klExcess x ((ν b).toReal - (μ b).toReal) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun b hb => ?_
      rw [binaryKL_def]
      have hxle : x ≤ 1 - (ν b).toReal := by
        have hsub : sPos ⊆ Finset.univ.erase b := fun a ha => Finset.mem_erase.mpr
          ⟨fun h => by linarith [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp (h ▸ hb)).2],
            Finset.mem_univ a⟩
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a => (ν a).toReal) hsub
          (fun _ _ _ => ENNReal.toReal_nonneg)
        rwa [Finset.sum_erase_eq_sub (Finset.mem_univ b), sum_toReal] at hle
      rw [show (1 - (ν b).toReal) * klFun ((1 - (μ b).toReal) / (1 - (ν b).toReal)) =
          klExcess (1 - (ν b).toReal) ((ν b).toReal - (μ b).toReal) by
            unfold klExcess
            congr 2
            ring]
      exact add_le_add le_rfl
        (klExcess_antitone_left hxpos hxle (sub_nonneg.mpr (Finset.mem_filter.mp hb).2.le))
    have hstep2 : ∑ b ∈ sNeg, klExcess x ((ν b).toReal - (μ b).toReal) ≤
        ∑ a ∈ sPos, (ν a).toReal * klFun ((μ a).toReal / (ν a).toReal) := by
      calc _ ≤ klExcess x (∑ b ∈ sNeg, ((ν b).toReal - (μ b).toReal)) :=
            klExcess_sum_le sNeg hxpos fun b hb => sub_nonneg.mpr (Finset.mem_filter.mp hb).2.le
        _ = x * klFun ((∑ a ∈ sPos, (μ a).toReal) / x) := by
            rw [hdelta, Finset.sum_sub_distrib]
            unfold klExcess
            congr 2
            ring
        _ ≤ _ := sum_mul_klFun_div_ge sPos (fun _ _ => ENNReal.toReal_nonneg)
            (fun _ _ => ENNReal.toReal_nonneg) (fun a _ hν0 => by
              have hνz : ν a = 0 :=
                ((ENNReal.toReal_eq_zero_iff _).mp hν0).resolve_right (PMF.apply_ne_top _ _)
              have hμz : μ a = 0 := (PMF.apply_eq_zero_iff μ a).mpr fun hma =>
                (PMF.apply_eq_zero_iff ν a).mp hνz (hsupp hma)
              simp [hμz]) hxpos
    have hdisj : Disjoint sNeg sPos := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
    calc _ ≤ ∑ a ∈ sNeg ∪ sPos, (ν a).toReal * klFun ((μ a).toReal / (ν a).toReal) := by
          rw [Finset.sum_union hdisj]
          exact hstep1.trans (add_le_add le_rfl hstep2)
      _ ≤ ∑ a, (ν a).toReal * klFun ((μ a).toReal / (ν a).toReal) :=
          Finset.sum_le_univ_sum_of_nonneg fun a => mul_nonneg ENNReal.toReal_nonneg
            (klFun_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
      _ = klSum μ ν := (klSum_eq_sum_mul_klFun hsupp).symm
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact klSum_nonneg hsupp

private theorem dembo_binary_term_le {p q θ : ℝ} (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q < 1)
    (hθ_le_q : θ ≤ q) (hθ_half : θ ≤ 1 / 2) :
    (q - p) ^ 2 / q ≤ 2 * (1 - θ) * binaryKL p q := by
  have hq0 : 0 < q := lt_of_le_of_lt hp0 hpq
  have hp1 : p ≤ 1 := hpq.le.trans hq1.le
  have hkl_nn : 0 ≤ binaryKL p q := binaryKL_nonneg ⟨hp0, hp1⟩ ⟨hq0.le, hq1.le⟩
  rcases le_total q (1 / 2) with hle_half | hge_half
  · have hdembo := dembo_binary_le_binaryKL hp0 hpq.le hq0 hle_half
    have h1 : (q - p) ^ 2 / q ≤ 2 * (1 - q) * binaryKL p q := by
      have h1q : 0 < 1 - q := sub_pos.mpr hq1
      rw [div_le_iff₀ hq0]
      rw [div_le_iff₀ (by positivity : 0 < 2 * q * (1 - q))] at hdembo
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hkl_nn)
  · have hpinsk := two_mul_sq_le_binaryKL ⟨hp0, hp1⟩ hq0 hq1
    have h1 : (q - p) ^ 2 / q ≤ 2 * (p - q) ^ 2 := by
      rw [div_le_iff₀ hq0, show (q - p) ^ 2 = (p - q) ^ 2 by ring]
      nlinarith [sq_nonneg (p - q)]
    have h2 : binaryKL p q ≤ 2 * (1 - θ) * binaryKL p q := by nlinarith
    exact (h1.trans hpinsk).trans h2

/-- **Dembo's sharp `2 * (1 - θ)` 1D conditional $T_2$ inequality ($Y$-side)** [Dembo1997]:
if `θ` lower-bounds `(ν a).toReal` on `ν.support`, then
`oneDimT2 ν μ ≤ 2 * (1 - θ) * klSum μ ν`. -/
theorem oneDimT2_swap_le_dembo_klSum {μ ν : PMF α} (hsupp : μ.support ⊆ ν.support)
    {θ : ℝ} (hθ : ∀ a ∈ ν.support, θ ≤ (ν a).toReal) :
    oneDimT2 ν μ ≤ 2 * (1 - θ) * klSum μ ν := by
  classical
  set sNeg := Finset.univ.filter (fun a : α => (μ a).toReal < (ν a).toReal)
  by_cases hne : sNeg.Nonempty
  · obtain ⟨a₀, ha₀⟩ := exists_gt_of_exists_lt_pmf hne
    have ha₀_lt : (ν a₀).toReal < (μ a₀).toReal := (Finset.mem_filter.mp ha₀).2
    have ha₀_supp : a₀ ∈ ν.support := hsupp ((PMF.mem_support_iff μ a₀).mpr fun hz => by
      rw [hz, ENNReal.toReal_zero] at ha₀_lt
      linarith [(ENNReal.toReal_nonneg : 0 ≤ (ν a₀).toReal)])
    have ha₀_pos : 0 < (ν a₀).toReal := ENNReal.toReal_pos ha₀_supp (PMF.apply_ne_top _ _)
    have hpair_le : ∀ b ∈ sNeg, (ν a₀).toReal + (ν b).toReal ≤ 1 := fun b hb => by
      have hneab : a₀ ≠ b := fun heq => by linarith [(Finset.mem_filter.mp (heq ▸ hb)).2]
      have h := Finset.sum_le_univ_sum_of_nonneg (s := ({a₀, b} : Finset α))
        (f := fun a => (ν a).toReal) (fun _ => ENNReal.toReal_nonneg)
      rwa [Finset.sum_pair hneab, sum_toReal] at h
    have hθ_half : θ ≤ 1 / 2 := by
      obtain ⟨b₀, hb₀⟩ := hne
      have hb₀_supp : b₀ ∈ ν.support := (PMF.mem_support_iff ν b₀).mpr fun hz => by
        have hlt := (Finset.mem_filter.mp hb₀).2
        rw [hz, ENNReal.toReal_zero] at hlt
        linarith [(ENNReal.toReal_nonneg : 0 ≤ (μ b₀).toReal)]
      linarith [hθ a₀ ha₀_supp, hθ b₀ hb₀_supp, hpair_le b₀ hb₀]
    have hterm : ∀ b ∈ sNeg, ((ν b).toReal - (μ b).toReal) ^ 2 / (ν b).toReal ≤
        2 * (1 - θ) * binaryKL (μ b).toReal (ν b).toReal := fun b hb => by
      have hlt : (μ b).toReal < (ν b).toReal := (Finset.mem_filter.mp hb).2
      have hb_supp : b ∈ ν.support := (PMF.mem_support_iff ν b).mpr fun hz => by
        rw [hz, ENNReal.toReal_zero] at hlt
        linarith [(ENNReal.toReal_nonneg : 0 ≤ (μ b).toReal)]
      exact dembo_binary_term_le ENNReal.toReal_nonneg hlt (by linarith [hpair_le b hb])
        (hθ b hb_supp) hθ_half
    calc oneDimT2 ν μ
        = ∑ b ∈ sNeg, ((ν b).toReal - (μ b).toReal) ^ 2 / (ν b).toReal :=
          oneDimT2_eq_sum_filter ν μ
      _ ≤ ∑ b ∈ sNeg, 2 * (1 - θ) * binaryKL (μ b).toReal (ν b).toReal :=
          Finset.sum_le_sum hterm
      _ = 2 * (1 - θ) * ∑ b ∈ sNeg, binaryKL (μ b).toReal (ν b).toReal := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * (1 - θ) * klSum μ ν :=
          mul_le_mul_of_nonneg_left (sum_binaryKL_filter_lt_le_klSum hsupp) (by linarith)
  · exact dembo_empty_filter_le hsupp hθ hne

/-- **Sharp uniform-Boolean 1D sandwich**: for `μ : PMF Bool` and `U = PMF.uniformOfFintype Bool`,
`dist μ U ^ 2 ≤ oneDimT2 μ U ≤ 2 * dist μ U ^ 2 = oneDimT2 U μ ≤ klSum μ U`. -/
theorem oneDimT2_uniformBool_sandwich (μ : PMF Bool) :
    dist μ (PMF.uniformOfFintype Bool) ^ 2 ≤ oneDimT2 μ (PMF.uniformOfFintype Bool) ∧
      oneDimT2 μ (PMF.uniformOfFintype Bool) ≤ 2 * dist μ (PMF.uniformOfFintype Bool) ^ 2 ∧
      2 * dist μ (PMF.uniformOfFintype Bool) ^ 2 = oneDimT2 (PMF.uniformOfFintype Bool) μ ∧
      oneDimT2 (PMF.uniformOfFintype Bool) μ ≤ klSum μ (PMF.uniformOfFintype Bool) := by
  let U := PMF.uniformOfFintype Bool
  have hU (b : Bool) : (U b).toReal = 1 / 2 := by simp [U, PMF.uniformOfFintype_apply]
  have hsum : (μ true).toReal + (μ false).toReal = 1 := by
    have h := sum_toReal μ
    rwa [Fintype.sum_bool] at h
  have hdist : dist μ U = |(μ true).toReal - 1 / 2| := dist_uniformOfFintype_bool μ
  have hsupp : μ.support ⊆ U.support := fun _ _ => by simp [U, PMF.mem_support_iff]
  have hT2Y : 2 * dist μ U ^ 2 = oneDimT2 U μ := by
    unfold oneDimT2
    rw [Fintype.sum_bool, oneDimT2_term_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      oneDimT2_term_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      hU true, hU false, hdist, sq_abs]
    rcases lt_trichotomy (μ true).toReal (1 / 2) with hlt | heq | hgt
    · rw [ite_eq_left hlt, ite_eq_right (by linarith)]
      ring
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), heq]
      norm_num
    · rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
      nlinarith [hsum]
  have hT2X_le : oneDimT2 μ U ≤ 2 * dist μ U ^ 2 := by
    unfold oneDimT2
    rw [Fintype.sum_bool, oneDimT2_term_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      oneDimT2_term_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      hU true, hU false, hdist, sq_abs]
    rcases lt_trichotomy (1 / 2 : ℝ) (μ true).toReal with hlt | heq | hgt
    · rw [ite_eq_left hlt, ite_eq_right (by linarith), add_zero]
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < (μ true).toReal)]
      nlinarith [sq_nonneg ((μ true).toReal - 1 / 2)]
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ← heq]
      norm_num
    · rw [ite_eq_right (by linarith), ite_eq_left (by linarith), zero_add]
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < (μ false).toReal)]
      have hsq : ((μ false).toReal - 1 / 2) ^ 2 = ((μ true).toReal - 1 / 2) ^ 2 := by
        nlinarith [hsum]
      rw [hsq]
      nlinarith [sq_nonneg ((μ true).toReal - 1 / 2)]
  refine ⟨dist_sq_le_oneDimT2 μ U, hT2X_le, hT2Y, ?_⟩
  rw [← hT2Y]
  exact two_mul_dist_sq_le_klSum hsupp

/-- Every TV-optimal coupling `ω` of `(μ, ν)` places exact mass `min (μ a) (ν a)` on every
diagonal pair `(a, a)`. -/
theorem optimal_coupling_diag_eq_min {μ ν : PMF α} {ω : PMF (α × α)}
    (hω : IsCoupling ω μ ν)
    (hdis : (ω.toOuterMeasure {ab | ab.1 ≠ ab.2}).toReal = dist μ ν) (a : α) :
    ω (a, a) = min (μ a) (ν a) := by
  classical
  have hle : ∀ x : α, (ω (x, x)).toReal ≤ min (μ x).toReal (ν x).toReal := fun x =>
    le_min (by ennreal_to_real using hω.1 ▸ apply_le_map_fst ω x x)
      (by ennreal_to_real using hω.2 ▸ le_map_apply ω Prod.snd (x, x))
  have hdiag_sum : ∑ x : α, (ω (x, x)).toReal = 1 - dist μ ν := by
    have htot : ∑ ab : α × α, (ω ab).toReal = 1 := sum_toReal ω
    rw [Fintype.sum_prod_type] at htot
    have hdis_sum : (ω.toOuterMeasure {ab | ab.1 ≠ ab.2}).toReal =
        ∑ x : α, ∑ y : α, if x ≠ y then (ω (x, y)).toReal else 0 := by
      rw [toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by simp
    have hsplit : ∀ x : α, ∑ y : α, (ω (x, y)).toReal =
        (ω (x, x)).toReal + ∑ y : α, if x ≠ y then (ω (x, y)).toReal else 0 := fun x => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
      congr 1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y
      simp [ne_comm]
    simp_rw [hsplit, Finset.sum_add_distrib] at htot
    linarith [hdis_sum]
  have hsum_eq : ∑ x : α, (ω (x, x)).toReal = ∑ x : α, min (μ x).toReal (ν x).toReal := by
    rw [hdiag_sum, sum_min_toReal]
  have hreal : (ω (a, a)).toReal = min (μ a).toReal (ν a).toReal := by
    by_contra hne
    have hsum_lt := Finset.sum_lt_sum (fun x _ => hle x)
      ⟨a, Finset.mem_univ a, lt_of_le_of_ne (hle a) hne⟩
    linarith
  have hmin_ne : min (μ a) (ν a) ≠ ⊤ := ne_top_of_le_ne_top (PMF.apply_ne_top _ _) (min_le_left _ _)
  ennreal_to_real
  exact hreal.trans (ENNReal.toReal_min (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).symm

/-- Under any TV-optimal coupling `ω` of `(μ, ν)`, the `X`-conditioned disagreement probability
equals `max 0 (1 - ν(a) / μ(a))` for every `a ∈ μ.support`. -/
theorem optimal_coupling_condDisagree_left {μ ν : PMF α} {ω : PMF (α × α)}
    (hω : IsCoupling ω μ ν)
    (hdis : (ω.toOuterMeasure {ab | ab.1 ≠ ab.2}).toReal = dist μ ν)
    {a : α} (ha : a ∈ μ.support) :
    ((conditionalSnd ω a).toOuterMeasure {b | a ≠ b}).toReal =
      max 0 (1 - (ν a).toReal / (μ a).toReal) := by
  classical
  have hcomp : ((conditionalSnd ω a).toOuterMeasure {b | a ≠ b}).toReal =
      1 - ((conditionalSnd ω a) a).toReal := by
    rw [show ({b | a ≠ b} : Set α) = {a}ᶜ from Set.ext fun _ => ne_comm,
      toOuterMeasure_toReal_compl, PMF.toOuterMeasure_apply_singleton]
  rw [hcomp, conditionalSnd_apply ω a (hω.1.symm ▸ ha), hω.1,
    optimal_coupling_diag_eq_min hω hdis a, ENNReal.toReal_div,
    ENNReal.toReal_min (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  have hμpos : 0 < (μ a).toReal := ENNReal.toReal_pos ha (PMF.apply_ne_top _ _)
  rcases le_total (μ a).toReal (ν a).toReal with h | h
  · rw [min_eq_left h, div_self hμpos.ne', sub_self,
      max_eq_left (by
        rw [sub_nonpos, one_le_div hμpos]
        exact h)]
  · rw [min_eq_right h, max_eq_right (by
      rw [sub_nonneg, div_le_one hμpos]
      exact h)]

/-- Under any TV-optimal coupling `ω` of `(μ, ν)`, the `X`-conditioned squared disagreement
expectation equals `oneDimT2 μ ν`. -/
theorem optimal_coupling_condDisagreeSq_left {μ ν : PMF α} {ω : PMF (α × α)}
    (hω : IsCoupling ω μ ν)
    (hdis : (ω.toOuterMeasure {ab | ab.1 ≠ ab.2}).toReal = dist μ ν) :
    ∑ a, (μ a).toReal * ((conditionalSnd ω a).toOuterMeasure {b | a ≠ b}).toReal ^ 2 =
      oneDimT2 μ ν := by
  unfold oneDimT2
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ μ.support
  · rw [optimal_coupling_condDisagree_left hω hdis ha]
  · rw [PMF.mem_support_iff, Classical.not_not] at ha
    simp [ha]

/-- Under any TV-optimal coupling `ω` of `(μ, ν)`, the `Y`-conditioned squared disagreement
expectation equals `oneDimT2 ν μ`. -/
theorem optimal_coupling_condDisagreeSq_right {μ ν : PMF α} {ω : PMF (α × α)}
    (hω : IsCoupling ω μ ν)
    (hdis : (ω.toOuterMeasure {ab | ab.1 ≠ ab.2}).toReal = dist μ ν) :
    ∑ b, (ν b).toReal *
        ((conditionalSnd (ω.map Prod.swap) b).toOuterMeasure {a | a ≠ b}).toReal ^ 2 =
      oneDimT2 ν μ := by
  have hdis_swap : ((ω.map Prod.swap).toOuterMeasure {ba | ba.1 ≠ ba.2}).toReal = dist ν μ := by
    rw [PMF.toOuterMeasure_map_apply, dist_comm, ← hdis]
    congr 2
    ext ⟨a, b⟩
    exact ne_comm
  have h := optimal_coupling_condDisagreeSq_left hω.symm hdis_swap
  refine (Finset.sum_congr rfl fun b _ => ?_).trans h
  have hset : {a : α | a ≠ b} = {a : α | b ≠ a} := by
    ext a
    exact ne_comm
  rw [hset]

end OneDimT2

end Cslib.Probability.PMF
