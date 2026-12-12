/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Davide Paglieri
-/
module

-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Interval.Set.Defs
import CslibFrontier.Foundations.MeasureTheory.Group.QuotientDensity
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Probability.AntiConcentration.BallSincIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Keith Ball (1986) Cube-Slicing & Uniform-Sum Anti-Concentration

This module proves Keith Ball's cube-slicing / uniform-sum density and slab
anti-concentration inequalities [Ball1986] (Proc. Amer. Math. Soc. 97(3):465–473; exact
theorem/page locator unverified against the journal PDF), wired unconditionally to
`Cslib.Probability.AntiConcentration.BallSincIntegral.integral_abs_sinc_mul_rpow_le`.

Geometrically, for any nonzero normal `a : Fin n → ℝ` with Euclidean norm `σ = √(∑ i, a i ^ 2)`,
the marginal density of `u ↦ ∑ i, a i * u i` on the unit cube `[-1/2, 1/2]^n` at `t` equals
`σ⁻¹` times the `(n - 1)`-dimensional volume of the hyperplane section
`{u ∈ [-1/2, 1/2]^n | ⟨a / σ, u⟩ = t / σ}`. Thus `ball_density_le` (marginal density `≤ √2 / σ`
on every interval `[c, d]`) is the integrated form of Ball's sharp `√2` section-volume bound on
the unit cube; equality characterization (central sections perpendicular to
`(±1/√2, ±1/√2, 0, …, 0)`) is not formalized here.

## Main definitions

- `uniformHalf`: canonical uniform probability measure `volume.restrict (Set.Icc (-1 / 2) (1 / 2))`.

## Main results

- `charFun_uniformHalf`: `charFun uniformHalf t = (Real.sinc (t / 2) : ℂ)`.
- `charFun_uniformHalf_sum`: characteristic function of weighted sums of i.i.d. `uniformHalf`
  coordinates equals `∏ i, (Real.sinc (a i * t / 2) : ℂ)`.
- `measureReal_Icc_le_of_integrable_charFun`: Gaussian-mollified Fourier density bound
  `μ.real (Set.Icc a b) ≤ ((1 / (2 * π)) * ∫ t, ‖charFun μ t‖) * (b - a)`.
- `ball_density_le`: unconditional sharp `√2 / σ` cube-slicing density theorem [Ball1986].
- `ball_cube_slicing_le`: unconditional sharp `2 * √2 * Δ / σ` cube-slicing slab theorem [Ball1986].

## References

- [K. Ball, *Cube slicing in $\mathbb{R}^n$*][Ball1986]
-/

set_option autoImplicit false

namespace Cslib.Probability.AntiConcentration.BallCubeSlicing

open MeasureTheory ProbabilityTheory Complex

/-! ### Part 1: Canonical uniform measure on `[-1/2, 1/2]` and its characteristic function -/

/-- Canonical uniform probability measure on `[-1/2, 1/2] ⊆ ℝ`. -/
@[expose] public noncomputable def uniformHalf : Measure ℝ :=
  volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))

/-- The canonical uniform measure on `[-1/2, 1/2]` is a probability measure. -/
public instance isProbabilityMeasure_uniformHalf : IsProbabilityMeasure uniformHalf where
  measure_univ := by
    rw [uniformHalf, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num

/-- Characteristic function of `uniformHalf` is `t ↦ Real.sinc (t / 2)`. -/
public theorem charFun_uniformHalf (t : ℝ) :
    charFun uniformHalf t = (Real.sinc (t / 2) : ℂ) := by
  by_cases ht : t = 0
  · subst ht
    simp [charFun_zero, Real.sinc_zero]
  · rw [charFun_apply_real, uniformHalf, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    have hsub := intervalIntegral.integral_comp_mul_left
      (f := fun u : ℝ => Complex.exp (↑u * I)) (a := -1 / 2) (b := 1 / 2) ht
    simp only [Complex.real_smul, show t * (-1 / 2) = -(t / 2) by ring,
      show t * (1 / 2) = t / 2 by ring, integral_exp_mul_I_eq_sinc] at hsub
    have heq : (∫ x in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (↑t * ↑x * I)) =
        ((t⁻¹ : ℝ) : ℂ) * (2 * ↑(t / 2) * ↑(Real.sinc (t / 2))) := by
      simpa only [Complex.ofReal_mul] using hsub
    rw [heq]
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    push_cast
    field_simp [htc]

/-- Characteristic function of a weighted sum `∑ i, a i * U_i` of i.i.d. `uniformHalf` variables. -/
public theorem charFun_uniformHalf_sum {n : ℕ} (a : Fin n → ℝ) (t : ℝ) :
    charFun (Measure.map (fun u : Fin n → ℝ => ∑ i, a i * u i)
      (Measure.pi fun _ : Fin n => uniformHalf)) t =
      ∏ i : Fin n, (Real.sinc (a i * t / 2) : ℂ) := by
  let scale : (Fin n → ℝ) → (Fin n → ℝ) := fun u i => a i * u i
  let sumFn : (Fin n → ℝ) → ℝ := fun v => ∑ i : Fin n, v i
  have hmeas_scale : Measurable scale := by fun_prop
  have hmeas_sum : Measurable sumFn := by fun_prop
  have : ∀ i : Fin n, IsProbabilityMeasure (Measure.map (fun x : ℝ => a i * x) uniformHalf) :=
    fun i => (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hmap_pi : Measure.map scale (Measure.pi fun _ : Fin n => uniformHalf) =
      Measure.pi fun i : Fin n => Measure.map (fun x : ℝ => a i * x) uniformHalf :=
    Measure.pi_map_pi fun i => by fun_prop
  change charFun (Measure.map (sumFn ∘ scale) _) t = _
  rw [← Measure.map_map hmeas_sum hmeas_scale, hmap_pi,
    congrFun (ProbabilityTheory.charFun_map_sum_pi_eq_prod _) t, Finset.prod_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [charFun_map_mul, charFun_uniformHalf]

/-! ### Part 2: Generalized multi-factor Hölder inequality -/

/-- Multi-factor Hölder integrability and Bochner-integral bound for a finite product of
nonnegative functions with `L^{p_i}` integrability (`∑ (p_i)⁻¹ = 1`), derived from Mathlib's
`ENNReal.lintegral_prod_norm_pow_le`. -/
private theorem integrable_and_integral_prod_le_prod_integral_rpow {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ) (p : ι → ℝ)
    (hf_nn : ∀ i ∈ s, ∀ x, 0 ≤ f i x)
    (hf_int : ∀ i ∈ s, Integrable (fun x => f i x ^ p i) μ)
    (hp : ∀ i ∈ s, 0 < p i)
    (hsum : ∑ i ∈ s, (p i)⁻¹ = 1) :
    Integrable (fun x => ∏ i ∈ s, f i x) μ ∧
      ∫ x, ∏ i ∈ s, f i x ∂μ ≤ ∏ i ∈ s, (∫ x, f i x ^ p i ∂μ) ^ (p i)⁻¹ := by
  have hf_meas : ∀ i ∈ s, AEStronglyMeasurable (f i) μ := fun i hi =>
    ((Real.continuous_rpow_const (inv_nonneg.mpr (hp i hi).le)).comp_aestronglyMeasurable
      (hf_int i hi).aestronglyMeasurable).congr <| Filter.Eventually.of_forall fun x => by
        dsimp only
        rw [← Real.rpow_mul (hf_nn i hi x), mul_inv_cancel₀ (hp i hi).ne', Real.rpow_one]
  have h_prod_nn (x : α) : 0 ≤ ∏ i ∈ s, f i x := Finset.prod_nonneg fun i hi => hf_nn i hi x
  have h_rhs_nn : 0 ≤ ∏ i ∈ s, (∫ x, f i x ^ p i ∂μ) ^ (p i)⁻¹ :=
    Finset.prod_nonneg fun i hi =>
      Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hf_nn i hi x) _) _
  have h_enorm : (∫⁻ x, ‖∏ i ∈ s, f i x‖ₑ ∂μ) = ∫⁻ x, ∏ i ∈ s, ENNReal.ofReal (f i x) ∂μ :=
    lintegral_congr fun x => by
      rw [Real.eNorm_eq_ofReal (h_prod_nn x),
        ENNReal.ofReal_prod_of_nonneg fun i hi => hf_nn i hi x]
  have h_lin : ∫⁻ x, ‖∏ i ∈ s, f i x‖ₑ ∂μ ≤
      ENNReal.ofReal (∏ i ∈ s, (∫ x, f i x ^ p i ∂μ) ^ (p i)⁻¹) := by
    rw [h_enorm]
    have h_holder := ENNReal.lintegral_prod_norm_pow_le (μ := μ) s
      (f := fun i x => ENNReal.ofReal (f i x) ^ p i)
      (fun i hi => ((hf_meas i hi).aemeasurable.ennreal_ofReal).pow_const (p i))
      hsum (fun i hi => inv_nonneg.mpr (hp i hi).le)
    have h_eq : ∫⁻ x, ∏ i ∈ s, ENNReal.ofReal (f i x) ∂μ =
        ∫⁻ x, ∏ i ∈ s, (ENNReal.ofReal (f i x) ^ p i) ^ (p i)⁻¹ ∂μ :=
      lintegral_congr fun x => Finset.prod_congr rfl fun i hi => by
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ (hp i hi).ne', ENNReal.rpow_one]
    rw [h_eq]
    refine h_holder.trans_eq ?_
    rw [ENNReal.ofReal_prod_of_nonneg fun i hi =>
      Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hf_nn i hi x) _) _]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hint_nn : 0 ≤ ∫ x, f i x ^ p i ∂μ :=
      integral_nonneg fun x => Real.rpow_nonneg (hf_nn i hi x) _
    rw [← ENNReal.ofReal_rpow_of_nonneg hint_nn (inv_nonneg.mpr (hp i hi).le),
      ofReal_integral_eq_lintegral_ofReal (hf_int i hi)
        (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hf_nn i hi x) _)]
    congr 1
    exact lintegral_congr fun x => ENNReal.ofReal_rpow_of_nonneg (hf_nn i hi x) (hp i hi).le
  have hint : Integrable (fun x => ∏ i ∈ s, f i x) μ :=
    ⟨Finset.aestronglyMeasurable_fun_prod s hf_meas, h_lin.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff h_rhs_nn).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall h_prod_nn),
    ← lintegral_congr fun x => Real.eNorm_eq_ofReal (h_prod_nn x)]
  exact h_lin

/-! ### Part 3: Single-coordinate conditioning / Fubini bound -/

/-- Conditioning on all coordinates except one nonzero coordinate `i₀` bounds the probability
that `∑ i, a i * u i ∈ [c, d]` by `(d - c) / |a i₀|`. -/
private theorem uniformHalf_sum_Icc_le_of_ne_zero {n : ℕ} (a : Fin n → ℝ) (i₀ : Fin n)
    (ha : a i₀ ≠ 0) {c d : ℝ} (hcd : c ≤ d) :
    (Measure.pi fun _ : Fin n => uniformHalf).real {u | ∑ i, a i * u i ∈ Set.Icc c d} ≤
      (d - c) / |a i₀| := by
  cases n with
  | zero => exact Fin.elim0 i₀
  | succ m =>
    let μ : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ : Fin (m + 1) => uniformHalf
    let ν : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => uniformHalf
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i₀
    let E : Set (ℝ × (Fin m → ℝ)) :=
      {p | a i₀ * Prod.fst p + ∑ j : Fin m, a (i₀.succAbove j) * Prod.snd p j ∈ Set.Icc c d}
    have hE_meas : MeasurableSet E := isClosed_Icc.measurableSet.preimage (by fun_prop)
    have hpre : e ⁻¹' E = {u | ∑ i, a i * u i ∈ Set.Icc c d} := by
      ext u
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, e]
      rw [Fin.sum_univ_succAbove (fun i => a i * u i) i₀]
      rfl
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => uniformHalf) i₀
    have hslice (v : Fin m → ℝ) :
        uniformHalf ((fun x => (x, v)) ⁻¹' E) ≤ ENNReal.ofReal ((d - c) / |a i₀|) := by
      let s_v : ℝ := ∑ j : Fin m, a (i₀.succAbove j) * v j
      calc uniformHalf ((fun x => (x, v)) ⁻¹' E)
          ≤ volume ((a i₀ * ·) ⁻¹' ((· + s_v) ⁻¹' Set.Icc c d)) := Measure.restrict_apply_le _ _
        _ = ENNReal.ofReal |a i₀|⁻¹ * volume (Set.Icc c d) := by
            rw [Real.volume_preimage_mul_left ha, abs_inv, measure_preimage_add_right]
        _ = ENNReal.ofReal ((d - c) / |a i₀|) := by
            rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div]
    have hbound : μ {u | ∑ i, a i * u i ∈ Set.Icc c d} ≤ ENNReal.ofReal ((d - c) / |a i₀|) := by
      rw [← hpre, ← Measure.map_apply e.measurable hE_meas, hmp.map_eq,
        Measure.prod_apply_symm hE_meas]
      calc ∫⁻ v, uniformHalf ((fun x => (x, v)) ⁻¹' E) ∂ν
          ≤ ∫⁻ _, ENNReal.ofReal ((d - c) / |a i₀|) ∂ν := lintegral_mono hslice
        _ = ENNReal.ofReal ((d - c) / |a i₀|) := by simp
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (sub_nonneg.mpr hcd) (abs_nonneg _)) hbound

/-! ### Part 4: Elementary Fourier density bound via Gaussian mollification -/

/-- Fourier representation of the centered Gaussian density `gaussianPDFReal 0 v y` for `v ≠ 0`:
`gaussianPDFReal 0 v y = (1 / (2 * π)) * ∫ t, exp (-v * t ^ 2 / 2) * exp (i * (-y * t))`. -/
private theorem gaussianPDFReal_eq_fourier_integral {v : NNReal} (hv : v ≠ 0) (y : ℝ) :
    ((gaussianPDFReal 0 v y : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, (Real.exp (-(v : ℝ) * t ^ 2 / 2) : ℂ) * Complex.exp (↑(-y * t) * I) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hcf := ProbabilityTheory.charFun_gaussianReal (μ := (0 : ℝ)) (v := v⁻¹) (-y)
  rw [charFun_apply_real, integral_gaussianReal_eq_integral_smul (inv_ne_zero hv)] at hcf
  have h_integrand (t : ℝ) :
      gaussianPDFReal 0 v⁻¹ t • Complex.exp (↑(-y) * ↑t * I) =
        (((√(2 * Real.pi * (v : ℝ)⁻¹))⁻¹ : ℝ) : ℂ) *
          ((Real.exp (-(v : ℝ) * t ^ 2 / 2) : ℂ) * Complex.exp (↑(-y * t) * I)) := by
    simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_inv, Complex.real_smul, Complex.ofReal_mul,
      mul_assoc]
    congr 3
    field_simp [hv_pos.ne']
  have h_rhs : Complex.exp (↑(-y) * ↑(0 : ℝ) * I - ↑((v : ℝ)⁻¹) * ↑(-y) ^ 2 / 2) =
      (Real.exp (-y ^ 2 / (2 * (v : ℝ))) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    field_simp [hv_pos.ne']
    ring
  simp_rw [h_integrand, integral_const_mul] at hcf
  rw [NNReal.coe_inv, h_rhs] at hcf
  rw [gaussianPDFReal_def]
  dsimp only
  rw [sub_zero, Complex.ofReal_mul, ← hcf, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [← mul_inv, ← Real.sqrt_mul (by positivity),
    show 2 * Real.pi * (v : ℝ) * (2 * Real.pi * (v : ℝ)⁻¹) = (2 * Real.pi) ^ 2 by
      field_simp [hv_pos.ne'],
    Real.sqrt_sq (by positivity), one_div]

/-- Fourier bounded-density theorem: if a probability measure `μ` on `ℝ` has integrable
characteristic function, then every closed interval `[a, b]` has measure at most
`((1 / (2 * π)) * ∫ t, ‖charFun μ t‖) * (b - a)`. -/
public theorem measureReal_Icc_le_of_integrable_charFun (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hInt : Integrable (charFun μ) volume) {a b : ℝ} (hab : a ≤ b) :
    μ.real (Set.Icc a b) ≤ ((1 / (2 * Real.pi)) * ∫ t : ℝ, ‖charFun μ t‖) * (b - a) := by
  let M : ℝ := (1 / (2 * Real.pi)) * ∫ t : ℝ, ‖charFun μ t‖
  have hM_nn : 0 ≤ M := mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  have hint_y (v : NNReal) (x : ℝ) : Integrable (fun y : ℝ => gaussianPDFReal 0 v (x - y)) μ :=
    Integrable.of_bound
      ((continuous_gaussianPDFReal 0 v).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
      (√(2 * Real.pi * (v : ℝ)))⁻¹
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 v (x - y))]
        exact gaussianPDFReal_le 0 v (x - y))
  -- Step 1: The Gaussian-mollified density `(μ ∗ N(0, v))'(x)` is pointwise bounded by `M`.
  have hp_bound (v : NNReal) (hv : v ≠ 0) (x : ℝ) :
      ∫ y : ℝ, gaussianPDFReal 0 v (x - y) ∂μ ≤ M := by
    have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    let K : ℝ → ℝ → ℂ := fun y t =>
      (Real.exp (-(v : ℝ) * t ^ 2 / 2) : ℂ) * Complex.exp (↑(-(x - y) * t) * I)
    have hK_int : Integrable (Function.uncurry K) (μ.prod volume) := by
      have hexp : Integrable (fun t : ℝ => Real.exp (-(v : ℝ) * t ^ 2 / 2)) volume :=
        (integrable_exp_neg_mul_sq (half_pos hv_pos)).congr <|
          Filter.Eventually.of_forall fun t => by dsimp only; congr 1; ring
      refine Integrable.mono'
        (g := fun p : ℝ × ℝ => (1 : ℝ) * Real.exp (-(v : ℝ) * p.2 ^ 2 / 2))
        ((integrable_const (1 : ℝ)).mul_prod hexp)
        (by unfold Function.uncurry K; fun_prop)
        (Filter.Eventually.of_forall fun ⟨y, t⟩ => le_of_eq ?_)
      simp only [Function.uncurry_apply_pair, K, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp_ofReal_mul_I, mul_one, one_mul]
    have h_cast : ((∫ y : ℝ, gaussianPDFReal 0 v (x - y) ∂μ : ℝ) : ℂ) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t : ℝ, (Real.exp (-(v : ℝ) * t ^ 2 / 2) : ℂ) *
            Complex.exp (↑(-x * t) * I) * charFun μ t := by
      rw [show ((∫ y : ℝ, gaussianPDFReal 0 v (x - y) ∂μ : ℝ) : ℂ) =
          ∫ y : ℝ, ((gaussianPDFReal 0 v (x - y) : ℝ) : ℂ) ∂μ from
        (Complex.ofRealCLM.integral_comp_comm (hint_y v x)).symm]
      simp_rw [gaussianPDFReal_eq_fourier_integral hv]
      rw [integral_const_mul, integral_integral_swap hK_int]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      have hfactor (y : ℝ) : K y t =
          ((Real.exp (-(v : ℝ) * t ^ 2 / 2) : ℂ) * Complex.exp (↑(-x * t) * I)) *
            Complex.exp (↑t * ↑y * I) := by
        simp only [K, mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      simp_rw [hfactor, integral_const_mul, charFun_apply_real]
    calc ∫ y : ℝ, gaussianPDFReal 0 v (x - y) ∂μ
        ≤ ‖((∫ y : ℝ, gaussianPDFReal 0 v (x - y) ∂μ : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real]; exact Real.le_norm_self _
      _ = (1 / (2 * Real.pi)) * ‖∫ t : ℝ, (Real.exp (-(v : ℝ) * t ^ 2 / 2) : ℂ) *
            Complex.exp (↑(-x * t) * I) * charFun μ t‖ := by
          rw [h_cast, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ M := by
          refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans <|
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              hInt.norm (Filter.Eventually.of_forall fun t => ?_)) (by positivity)
          simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact mul_le_of_le_one_left (norm_nonneg _)
            (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv_pos.le) (sq_nonneg t))
              (by norm_num)))
  -- Step 2: Compare lower and upper bounds on `(μ ∗ gaussianReal 0 v) [a - δ, b + δ]`.
  have h_delta (δ : ℝ) (hδ : 0 < δ) : μ.real (Set.Icc a b) ≤ M * (b - a + 2 * δ) := by
    let Iδ : Set ℝ := Set.Icc (a - δ) (b + δ)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let v : NNReal := ⟨δ ^ 2 * ε, by positivity⟩
    have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (by change δ ^ 2 * ε ≠ 0; positivity)
    have h_lower : μ (Set.Icc a b) * gaussianReal 0 v (Set.Icc (-δ) δ) ≤
        (μ ∗ gaussianReal 0 v) Iδ := by
      rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Icc, ← Measure.prod_prod]
      exact measure_mono fun p ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨by linarith, by linarith⟩
    have h_upper : (μ ∗ gaussianReal 0 v) Iδ ≤ ENNReal.ofReal (M * (b - a + 2 * δ)) := by
      rw [gaussianReal_of_var_ne_zero 0 hv,
        conv_withDensity_eq_withDensity_lintegral (measurable_gaussianPDF 0 v),
        withDensity_apply _ measurableSet_Icc]
      calc ∫⁻ x in Iδ, ∫⁻ y, gaussianPDF 0 v (-y + x) ∂μ
          ≤ ∫⁻ _ in Iδ, ENNReal.ofReal M := setLIntegral_mono' measurableSet_Icc fun x _ => by
            simp_rw [gaussianPDF, neg_add_eq_sub,
              ← ofReal_integral_eq_lintegral_ofReal (hint_y v x)
                (Filter.Eventually.of_forall fun _ => gaussianPDFReal_nonneg _ _ _)]
            exact ENNReal.ofReal_le_ofReal (hp_bound v hv x)
        _ = ENNReal.ofReal (M * (b - a + 2 * δ)) := by
            rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hM_nn]
            congr 1; ring
    have h_prod : μ.real (Set.Icc a b) * (gaussianReal 0 v).real (Set.Icc (-δ) δ) ≤
        M * (b - a + 2 * δ) := by
      simpa only [ENNReal.toReal_mul, ← measureReal_def] using
        ENNReal.toReal_le_of_le_ofReal (mul_nonneg hM_nn (by linarith)) (h_lower.trans h_upper)
    have h_tail : 1 - ε ≤ (gaussianReal 0 v).real (Set.Icc (-δ) δ) := by
      have hle : (gaussianReal 0 v).real (Set.Icc (-δ) δ)ᶜ ≤ ε := by
        have hsub : (Set.Icc (-δ) δ)ᶜ ⊆ {x : ℝ | δ ≤ |x - 0|} := fun x hx => by
          simp only [Set.mem_compl_iff, Set.mem_Icc, ← abs_le] at hx
          simpa only [Set.mem_ofPred_eq, sub_zero] using (not_le.mp hx).le
        have h := ENNReal.toReal_le_of_le_ofReal (by positivity)
          ((measure_mono hsub).trans (ProbabilityTheory.gaussianReal_meas_ge_le 0 v hδ))
        rwa [← measureReal_def,
          show (v : ℝ) / δ ^ 2 = ε by change δ ^ 2 * ε / δ ^ 2 = ε; field_simp [hδ.ne']] at h
      linarith only [hle, probReal_compl_eq_one_sub (μ := gaussianReal 0 v) (s := Set.Icc (-δ) δ)
        measurableSet_Icc]
    have hμ_le_one : μ.real (Set.Icc a b) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    nlinarith only [h_prod, h_tail, hμ_le_one, hε, measureReal_nonneg (μ := μ) (s := Set.Icc a b)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := h_delta (ε / (2 * (M + 1))) (by positivity)
  have hbound : 2 * M * (ε / (2 * (M + 1))) ≤ ε := by
    rw [show 2 * M * (ε / (2 * (M + 1))) = ε * (M / (M + 1)) by field_simp]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).mpr (by linarith only))
  linarith only [h, hbound]

/-! ### Part 5: Ball's Cube-Slicing Theorems -/

/-- Unconditional Keith Ball sharp cube-slicing bounded-density theorem [Ball1986] (Proc. Amer.
Math. Soc. 97(3):465–473; exact theorem/page locator unverified against the journal PDF):
for any `a : Fin n → ℝ` with `σ = √(∑ i, a i ^ 2) > 0` and `c ≤ d`,
`(Measure.pi fun _ => uniformHalf).real {u | ∑ i, a i * u i ∈ Set.Icc c d} ≤ (√2 / σ) * (d - c)`.
For unit normal `a / σ`, this is the integrated form of Ball's `√2` upper bound on the
`(n - 1)`-dimensional volume of hyperplane sections of the unit cube `[-1/2, 1/2]^n`. -/
public theorem ball_density_le {n : ℕ} (a : Fin n → ℝ)
    (hσ : 0 < Real.sqrt (∑ i, a i ^ 2)) {c d : ℝ} (hcd : c ≤ d) :
    (Measure.pi fun _ : Fin n => uniformHalf).real {u | ∑ i, a i * u i ∈ Set.Icc c d} ≤
      (Real.sqrt 2 / Real.sqrt (∑ i, a i ^ 2)) * (d - c) := by
  let σ := Real.sqrt (∑ i, a i ^ 2)
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  by_cases hbig : ∃ i₀ : Fin n, 1 / Real.sqrt 2 ≤ |a i₀| / σ
  · rcases hbig with ⟨i₀, hi₀⟩
    have hai_pos : 0 < |a i₀| :=
      (div_pos_iff_of_pos_right hσ).mp (lt_of_lt_of_le (div_pos one_pos hsqrt2) hi₀)
    have h2 : σ / Real.sqrt 2 ≤ |a i₀| := by
      have := (div_le_div_iff₀ hsqrt2 hσ).mp hi₀
      exact (div_le_iff₀ hsqrt2).mpr (by linarith)
    refine (uniformHalf_sum_Icc_le_of_ne_zero a i₀ (abs_pos.mp hai_pos) hcd).trans ?_
    calc (d - c) / |a i₀|
        ≤ (d - c) / (σ / Real.sqrt 2) := by gcongr
      _ = (Real.sqrt 2 / σ) * (d - c) := by field_simp [hsqrt2.ne', hσ.ne']
  · push Not at hbig
    let μ_pi : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => uniformHalf
    let sumFn : (Fin n → ℝ) → ℝ := fun u => ∑ i, a i * u i
    have hmeas_sum : Measurable sumFn := by fun_prop
    let μ_sum : Measure ℝ := Measure.map sumFn μ_pi
    have : IsProbabilityMeasure μ_sum :=
      (Measure.isProbabilityMeasure_map_iff hmeas_sum.aemeasurable).mpr inferInstance
    have h_map_eq : μ_pi.real {u | ∑ i, a i * u i ∈ Set.Icc c d} = μ_sum.real (Set.Icc c d) := by
      rw [measureReal_def, measureReal_def, Measure.map_apply hmeas_sum measurableSet_Icc]
      rfl
    rw [h_map_eq]
    let S : Finset (Fin n) := Finset.univ.filter fun i => a i ≠ 0
    have hS_sum : ∑ i ∈ S, a i ^ 2 = σ ^ 2 := by
      rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      simp [hi]
    let p : Fin n → ℝ := fun i => σ ^ 2 / a i ^ 2
    have hp_ge2 : ∀ i ∈ S, 2 ≤ p i := fun i hi => by
      have hai : a i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hsq : (|a i| / σ) ^ 2 < (1 / Real.sqrt 2) ^ 2 :=
        sq_lt_sq' (by linarith [div_nonneg (abs_nonneg (a i)) hσ.le, div_pos one_pos hsqrt2])
          (hbig i)
      rw [div_pow, sq_abs, div_pow, one_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
        div_lt_div_iff₀ (sq_pos_of_pos hσ) two_pos] at hsq
      exact (le_div_iff₀ (sq_pos_of_ne_zero hai)).mpr (by linarith)
    have hp_pos : ∀ i ∈ S, 0 < p i := fun i hi => lt_of_lt_of_le two_pos (hp_ge2 i hi)
    have hp_sum : ∑ i ∈ S, (p i)⁻¹ = 1 := by
      calc ∑ i ∈ S, (p i)⁻¹
          = ∑ i ∈ S, a i ^ 2 / σ ^ 2 := Finset.sum_congr rfl fun i _ => inv_div _ _
        _ = (∑ i ∈ S, a i ^ 2) / σ ^ 2 := (Finset.sum_div _ _ _).symm
        _ = 1 := by rw [hS_sum, div_self (sq_pos_of_pos hσ).ne']
    let f : Fin n → ℝ → ℝ := fun i t => |Real.sinc (a i * t / 2)|
    have hnorm_cf (t : ℝ) : ‖charFun μ_sum t‖ = ∏ i ∈ S, f i t := by
      rw [charFun_uniformHalf_sum, norm_prod]
      simp_rw [Complex.norm_real, Real.norm_eq_abs]
      symm
      refine Finset.prod_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      simp [f, hi, Real.sinc_zero]
    have hf_nn : ∀ i ∈ S, ∀ t : ℝ, 0 ≤ f i t := fun _ _ _ => abs_nonneg _
    have hf_int : ∀ i ∈ S, Integrable (fun t : ℝ => f i t ^ p i) volume := fun i hi => by
      have hai : a i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hbase := BallSincIntegral.integrable_abs_sinc_rpow (p := p i) (by linarith [hp_ge2 i hi])
      refine (hbase.comp_mul_left' (div_ne_zero hai two_ne_zero)).congr
        (Filter.Eventually.of_forall fun t => ?_)
      simp [f, mul_div_assoc, mul_comm]
    obtain ⟨hprod_int, h_holder⟩ :=
      integrable_and_integral_prod_le_prod_integral_rpow S f p hf_nn hf_int hp_pos hp_sum
    have hcf_int : Integrable (charFun μ_sum) volume :=
      Integrable.mono' hprod_int stronglyMeasurable_charFun.aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => le_of_eq (hnorm_cf t))
    refine (measureReal_Icc_le_of_integrable_charFun μ_sum hcf_int hcd).trans
      (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hcd))
    have h_each : ∀ i ∈ S, ∫ t : ℝ, f i t ^ p i ≤ 2 * Real.pi * Real.sqrt 2 / σ := fun i hi => by
      have hai : a i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hai_pos : 0 < |a i| := abs_pos.mpr hai
      have hfn : (fun t : ℝ => f i t ^ p i) = fun t => |Real.sinc ((a i / 2) * t)| ^ p i := by
        ext t; simp [f, div_mul_eq_mul_div]
      rw [hfn]
      refine (BallSincIntegral.integral_abs_sinc_mul_rpow_le
        (div_ne_zero hai two_ne_zero) (hp_ge2 i hi)).trans_eq ?_
      have hsqrt_p : Real.sqrt (p i) = σ / |a i| := by
        simp only [p]
        rw [Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ.le, Real.sqrt_sq_eq_abs]
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), hsqrt_p, abs_div,
        abs_of_pos (two_pos : (0 : ℝ) < 2)]
      field_simp [hai_pos.ne', hσ.ne']
    have h_int_bound : ∫ t : ℝ, ‖charFun μ_sum t‖ ≤ 2 * Real.pi * Real.sqrt 2 / σ := by
      simp_rw [hnorm_cf]
      calc ∫ t : ℝ, ∏ i ∈ S, f i t
          ≤ ∏ i ∈ S, (∫ t : ℝ, f i t ^ p i) ^ (p i)⁻¹ := h_holder
        _ ≤ ∏ i ∈ S, (2 * Real.pi * Real.sqrt 2 / σ) ^ (p i)⁻¹ :=
            Finset.prod_le_prod₀
              (fun i _ => Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)
              (fun i hi => Real.rpow_le_rpow (integral_nonneg fun _ => by positivity)
                (h_each i hi) (inv_nonneg.mpr (hp_pos i hi).le))
        _ = (2 * Real.pi * Real.sqrt 2 / σ) ^ (∑ i ∈ S, (p i)⁻¹) := by
            rw [Real.rpow_sum_of_pos (by positivity)]
        _ = 2 * Real.pi * Real.sqrt 2 / σ := by rw [hp_sum, Real.rpow_one]
    calc (1 / (2 * Real.pi)) * ∫ t : ℝ, ‖charFun μ_sum t‖
        ≤ (1 / (2 * Real.pi)) * (2 * Real.pi * Real.sqrt 2 / σ) :=
          mul_le_mul_of_nonneg_left h_int_bound (by positivity)
      _ = Real.sqrt 2 / σ := by field_simp [Real.pi_pos.ne']

/-- Unconditional Keith Ball sharp cube-slicing slab anti-concentration theorem [Ball1986] (Proc.
Amer. Math. Soc. 97(3):465–473; exact theorem/page locator unverified against the journal PDF):
for any `a : Fin n → ℝ` with `σ = √(∑ i, a i ^ 2) > 0`, `θ : ℝ`, and `0 ≤ Δ`,
`(Measure.pi fun _ => uniformHalf).real {u | |∑ i, a i * u i - θ| ≤ Δ} ≤ 2 * √2 * Δ / σ`.
Obtained by instantiating `ball_density_le` on the symmetric slab `[θ - Δ, θ + Δ]`. -/
public theorem ball_cube_slicing_le {n : ℕ} (a : Fin n → ℝ)
    (hσ : 0 < Real.sqrt (∑ i, a i ^ 2)) (θ : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (Measure.pi fun _ : Fin n => uniformHalf).real {u | |∑ i, a i * u i - θ| ≤ Δ} ≤
      2 * Real.sqrt 2 * Δ / Real.sqrt (∑ i, a i ^ 2) := by
  have hset : {u : Fin n → ℝ | |∑ i, a i * u i - θ| ≤ Δ} =
      {u | ∑ i, a i * u i ∈ Set.Icc (θ - Δ) (θ + Δ)} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_sub_le_iff]
    constructor <;> intro ⟨_, _⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [hset]
  calc (Measure.pi fun _ : Fin n => uniformHalf).real
        {u | ∑ i, a i * u i ∈ Set.Icc (θ - Δ) (θ + Δ)}
      ≤ (Real.sqrt 2 / Real.sqrt (∑ i, a i ^ 2)) * (θ + Δ - (θ - Δ)) :=
        ball_density_le a hσ (by linarith)
    _ = 2 * Real.sqrt 2 * Δ / Real.sqrt (∑ i, a i ^ 2) := by ring

end Cslib.Probability.AntiConcentration.BallCubeSlicing
