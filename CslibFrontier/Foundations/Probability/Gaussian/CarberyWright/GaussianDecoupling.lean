/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.Real
public import CslibFrontier.Init
import CslibFrontier.Foundations.MeasureTheory.Integral.CauchySchwarz
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import CslibFrontier.Foundations.Probability.Gaussian.ConvexCap
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.PiLinear
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Gaussian Khintchine and decoupling lower bounds

This module establishes the linear-Gaussian lower bounds underlying the filtered surface-area step
of the rotation-induction proof of multivariate Carbery–Wright anticoncentration
([CarberyWright2001]; [O'Donnell, §11.6][ODonnell2014]):

1. **Truncated Gaussian constants:** exact computation of the truncated first absolute moment
   `q1Const = E[|Z| 1_{|Z| ≤ 1}] = √(2 / π) (1 - e^{-1/2})` and lower bound
   `p1Const = √(2 / π) e^{-1/2} ≤ Pr[|Z| ≤ 1]`, together with the rational combination bound
   `1 / q1Const² + 3 / p1Const² ≤ 16 / (2 / π)`.
2. **Gaussian Khintchine lower bound:** fourth-moment hypercontractivity `E[‖B g‖₂⁴] ≤ 3 ‖B‖_F⁴`
   and Cauchy–Schwarz moment interpolation yield `E[‖B g‖₂] ≥ (√3)⁻¹ ‖B‖_F`.
3. **Gaussian decoupling lower bound:** for any vector `v : Fin m → ℝ`, matrix
   `A : Fin n → Fin m → ℝ`, and threshold `ε ≥ ‖v‖₂`, conditioning on `|v ⬝ᵥ z| ≤ ε` under
   `z ~ N(0, Iₘ)` retains at least `(√(2 / π) / 4) ‖A‖_F` in expectation
   (`gaussianDecoupling_lb`).

## Main definitions

* `ProbabilityTheory.CarberyWright.gaussMeasure`: standard `k`-dimensional Gaussian product
  measure `N(0, Iₖ)` on `Fin k → ℝ`.
* `ProbabilityTheory.CarberyWright.GaussianDecouplingBound`: `Prop`-valued structure bundling
  integrability and the lower bound `(√(2 / π) / 4) ‖A‖_F ≤ E[‖A z‖₂ 1_{|v ⬝ᵥ z| ≤ ε}]`.

## Main results

* `ProbabilityTheory.CarberyWright.gaussianDecoupling_lb`: Gaussian decoupling lower bound under
  conditioning on `|v ⬝ᵥ z| ≤ ε` for `‖v‖₂ ≤ ε`.
* `ProbabilityTheory.CarberyWright.measurePreserving_tail_pi_gaussianReal`: coordinate-0
  projection preserves `N(0, I)`.

## Implementation notes

* `IsOrthonormalAlignDecomp`, `GaussianSliceBounds`, and `GaussianDecouplingBound` are documented
  `Prop`-valued structures replacing multi-conjunct `∧` conclusions and positional `.1`/`.2`
  projections.
* `gaussianDecoupling_lb` directly instantiates the truncated Gaussian constants and Khintchine
  bound proved in the preceding sections, avoiding redundant hypothesis injection at call sites.

## References

* [A. Carbery and J. Wright, *Distributional and $L^q$ Norm Inequalities for Polynomials over
  Convex Bodies in $\mathbb{R}^n$*, *Math. Res. Lett.* 8(3):233–248, 2001][CarberyWright2001]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Section 11.6.
-/

public section

namespace ProbabilityTheory.CarberyWright

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

noncomputable section

/-- Standard `k`-dimensional Gaussian product measure `N(0, Iₖ)` on `Fin k → ℝ`. -/
abbrev gaussMeasure (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi fun _ : Fin k => gaussianReal 0 1

/-! ### Truncated Gaussian constants -/

section TruncatedGaussian

/-- Truncated first absolute moment constant `√(2 / π) * (1 - exp (-1 / 2))`. -/
private def q1Const : ℝ := √(2 / π) * (1 - Real.exp (-1 / 2))

private theorem q1Const_pos : 0 < q1Const := by
  have hlt : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact mul_pos (Real.sqrt_pos.mpr (div_pos two_pos pi_pos)) (sub_pos.mpr hlt)

/-- Symmetric decomposition of `|t| 1_{[-1, 1]}(t)` into positive and reflected `(0, 1]` halves. -/
private theorem indicator_Icc_abs_eq_add_Ioc (t : ℝ) :
    (Set.Icc (-1 : ℝ) 1).indicator (fun x => |x|) t =
      (Set.Ioc (0 : ℝ) 1).indicator id t + (Set.Ioc (0 : ℝ) 1).indicator id (-t) := by
  simp only [Set.indicator_apply, Set.mem_Icc, Set.mem_Ioc, id_eq]
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · by_cases h1 : -1 ≤ t
    · have h2 : t ≤ 1 := by linarith
      have h3 : -t ≤ 1 := by linarith
      have h4 : 0 < -t := by linarith
      simp [h1, h2, h3, h4, hlt.not_gt, abs_of_neg hlt]
    · have h3 : ¬(-t ≤ 1) := by linarith
      simp [h1, h3, hlt.not_gt]
  · simp
  · by_cases h1 : t ≤ 1
    · have h2 : -1 ≤ t := by linarith
      have h3 : ¬(0 < -t) := by linarith
      simp [h1, h2, h3, hgt, abs_of_pos hgt]
    · have h3 : ¬(0 < -t) := by linarith
      simp [h1, h3]

/-- The integral of `t` over `(0, 1]` under `N(0, 1)` equals `φ(0) - φ(1)`. -/
private theorem integral_Ioc_zero_one_gaussianReal :
    ∫ t in Set.Ioc (0 : ℝ) 1, t ∂gaussianReal 0 1 =
      gaussianPDFReal 0 1 0 - gaussianPDFReal 0 1 1 := by
  have hid : Integrable (fun t : ℝ => t) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), t ∂gaussianReal 0 1 =
      (∫ t in Set.Ioc (0 : ℝ) 1, t ∂gaussianReal 0 1) +
        ∫ t in Set.Ioi (1 : ℝ), t ∂gaussianReal 0 1 := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1),
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        hid.integrableOn hid.integrableOn]
  linarith [setIntegral_Ioi_id_gaussianReal 0, setIntegral_Ioi_id_gaussianReal 1]

/-- The truncated first absolute moment of the standard Gaussian on `[-1, 1]` equals `q1Const`. -/
private theorem integral_Icc_abs_gaussianReal :
    ∫ t, (Set.Icc (-1 : ℝ) 1).indicator (fun x => |x|) t ∂gaussianReal 0 1 = q1Const := by
  have hid : Integrable (fun t : ℝ => t) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hioc : Integrable (fun t => (Set.Ioc (0 : ℝ) 1).indicator id t) (gaussianReal 0 1) :=
    hid.indicator measurableSet_Ioc
  have hmp : MeasurePreserving (fun t : ℝ => -t) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, gaussianReal_zero_map_neg 1⟩
  have hioc_neg : Integrable (fun t => (Set.Ioc (0 : ℝ) 1).indicator id (-t))
      (gaussianReal 0 1) :=
    hmp.integrable_comp_of_integrable hioc
  have hneg : ∫ t, (Set.Ioc (0 : ℝ) 1).indicator id (-t) ∂gaussianReal 0 1 =
      ∫ t, (Set.Ioc (0 : ℝ) 1).indicator id t ∂gaussianReal 0 1 := by
    rw [← integral_map measurable_neg.aemeasurable
      (by simpa [gaussianReal_zero_map_neg] using hioc.aestronglyMeasurable),
      gaussianReal_zero_map_neg]
  have hioc_eq : ∫ t, (Set.Ioc (0 : ℝ) 1).indicator id t ∂gaussianReal 0 1 =
      gaussianPDFReal 0 1 0 - gaussianPDFReal 0 1 1 := by
    rw [integral_indicator measurableSet_Ioc]
    exact integral_Ioc_zero_one_gaussianReal
  simp_rw [indicator_Icc_abs_eq_add_Ioc]
  rw [integral_add hioc hioc_neg, hneg, hioc_eq, gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, neg_zero, Real.exp_zero, one_pow]
  have hhalf : -(1 : ℝ) / 2 = -1 / 2 := by ring
  rw [hhalf, ← two_mul]
  calc 2 * ((√(2 * π))⁻¹ - (√(2 * π))⁻¹ * Real.exp (-1 / 2))
      = (2 * (√(2 * π))⁻¹) * (1 - Real.exp (-1 / 2)) := by ring
    _ = √(2 / π) * (1 - Real.exp (-1 / 2)) := by
        rw [Real.sqrt_div' 2 pi_pos.le, Real.sqrt_mul (by norm_num)]
        field_simp
        norm_num
    _ = q1Const := rfl

/-- Truncated probability lower bound constant `√(2 / π) * exp (-1 / 2)`. -/
private def p1Const : ℝ := √(2 / π) * Real.exp (-1 / 2)

private theorem p1Const_pos : 0 < p1Const :=
  mul_pos (Real.sqrt_pos.mpr (div_pos two_pos pi_pos)) (Real.exp_pos _)

/-- The standard Gaussian assigns mass at least `p1Const` to `[-1, 1]`. -/
private theorem p1Const_le_integral_Icc_gaussianReal :
    p1Const ≤ ∫ t, (Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t ∂gaussianReal 0 1 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hsmul : (fun t => gaussianPDFReal 0 1 t •
        (Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t) =
      (Set.Icc (-1 : ℝ) 1).indicator (gaussianPDFReal 0 1) := by
    ext t
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1 <;> simp [ht]
  rw [hsmul, integral_indicator measurableSet_Icc]
  have hmono : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      (√(2 * π))⁻¹ * Real.exp (-1 / 2) ≤ gaussianPDFReal 0 1 t := by
    intro t ht
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hsq : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    linarith
  have hint_const : IntegrableOn (fun _ : ℝ => (√(2 * π))⁻¹ * Real.exp (-1 / 2))
      (Set.Icc (-1 : ℝ) 1) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hint_pdf : IntegrableOn (gaussianPDFReal 0 1) (Set.Icc (-1 : ℝ) 1) volume :=
    (continuous_gaussianPDFReal 0 1).continuousOn.integrableOn_Icc
  have hle := setIntegral_mono_on hint_const hint_pdf measurableSet_Icc hmono
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)] at hle
  calc p1Const = √(2 / π) * Real.exp (-1 / 2) := rfl
    _ = (2 * (√(2 * π))⁻¹) * Real.exp (-1 / 2) := by
        rw [Real.sqrt_div' 2 pi_pos.le, Real.sqrt_mul (by norm_num)]
        field_simp
        norm_num
    _ = (1 - -1) * ((√(2 * π))⁻¹ * Real.exp (-1 / 2)) := by ring
    _ ≤ ∫ t in Set.Icc (-1 : ℝ) 1, gaussianPDFReal 0 1 t := hle

/-- Numerical bound `1 / q1Const ^ 2 + 3 / p1Const ^ 2 ≤ 16 / (2 / π)`. -/
private theorem inv_q1_sq_add_three_div_p1_sq_le :
    1 / q1Const ^ 2 + 3 / p1Const ^ 2 ≤ 16 / (2 / π) := by
  have h_gt : (64 : ℝ) / 25 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h_lt : Real.exp 1 < (11 : ℝ) / 4 := by linarith [Real.exp_one_lt_d9]
  have hexp_sq : Real.exp (-1 / 2) ^ 2 = (Real.exp 1)⁻¹ := by
    calc Real.exp (-1 / 2) ^ 2
        = Real.exp ((2 : ℕ) * (-1 / 2 : ℝ)) := (Real.exp_natCast_mul _ _).symm
      _ = Real.exp (-1) := by norm_num
      _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have hexp_half_lt : Real.exp (-1 / 2) < 5 / 8 := by
    have hsq : Real.exp (-1 / 2) ^ 2 < (5 / 8 : ℝ) ^ 2 := by
      rw [hexp_sq]
      calc (Real.exp 1)⁻¹ < ((64 : ℝ) / 25)⁻¹ := inv_strictAnti₀ (by norm_num) h_gt
        _ = (5 / 8 : ℝ) ^ 2 := by norm_num
    nlinarith [Real.exp_pos (-1 / 2)]
  have h1sub : (3 : ℝ) / 8 < 1 - Real.exp (-1 / 2) := by linarith
  have h1sub_sq : (9 : ℝ) / 64 < (1 - Real.exp (-1 / 2)) ^ 2 := by nlinarith
  have hinv_q : ((1 - Real.exp (-1 / 2)) ^ 2)⁻¹ < 64 / 9 := by
    calc ((1 - Real.exp (-1 / 2)) ^ 2)⁻¹ < ((9 : ℝ) / 64)⁻¹ :=
          inv_strictAnti₀ (by norm_num) h1sub_sq
      _ = 64 / 9 := by norm_num
  have hcomb : ((1 - Real.exp (-1 / 2)) ^ 2)⁻¹ + 3 * Real.exp 1 ≤ 16 := by linarith
  have hc : (0 : ℝ) < 2 / π := div_pos two_pos pi_pos
  have hq : q1Const ^ 2 = (2 / π) * (1 - Real.exp (-1 / 2)) ^ 2 := by
    rw [q1Const, mul_pow, Real.sq_sqrt hc.le]
  have hp : p1Const ^ 2 = (2 / π) * (Real.exp 1)⁻¹ := by
    rw [p1Const, mul_pow, Real.sq_sqrt hc.le, hexp_sq]
  rw [hq, hp]
  have hid1 : 1 / ((2 / π) * (1 - Real.exp (-1 / 2)) ^ 2) =
      ((1 - Real.exp (-1 / 2)) ^ 2)⁻¹ / (2 / π) := by
    field_simp
  have hid2 : 3 / ((2 / π) * (Real.exp 1)⁻¹) = (3 * Real.exp 1) / (2 / π) := by
    field_simp
  rw [hid1, hid2, ← add_div]
  exact div_le_div_of_nonneg_right hcomb hc.le

end TruncatedGaussian

/-! ### Elementary Gaussian Khintchine lower bound -/

section Khintchine

variable {n m : ℕ}

/-- For `r ≤ 4`, `(√(∑ i, (b i ⬝ᵥ g) ^ 2)) ^ r` is integrable under the standard multivariate
Gaussian `gaussMeasure m`. -/
private theorem integrable_sqrt_sum_dotProduct_sq_pow (b : Fin n → Fin m → ℝ) {r : ℕ} (hr : r ≤ 4) :
    Integrable (fun g => (√(∑ i : Fin n, (b i ⬝ᵥ g) ^ 2)) ^ r) (gaussMeasure m) := by
  have hmem_abs (i : Fin n) : MemLp (fun g => |b i ⬝ᵥ g|) 4 (gaussMeasure m) :=
    (memLp_dotProduct_pi_gaussianReal (fun _ => 0) (fun _ => 1) (b i) (by simp)).norm
  have hmem_sum : MemLp (fun g => ∑ i : Fin n, |b i ⬝ᵥ g|) 4 (gaussMeasure m) :=
    memLp_finsetSum Finset.univ fun i _ => hmem_abs i
  have hbound (g : Fin m → ℝ) : √(∑ i : Fin n, (b i ⬝ᵥ g) ^ 2) ≤ ∑ i : Fin n, |b i ⬝ᵥ g| :=
    Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, by
      simpa only [sq_abs] using
        Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |b i ⬝ᵥ g|)
          fun _ _ => abs_nonneg _⟩
  have hmeas : Measurable fun g : Fin m → ℝ => √(∑ i : Fin n, (b i ⬝ᵥ g) ^ 2) := by fun_prop
  have hmemR : MemLp (fun g => √(∑ i : Fin n, (b i ⬝ᵥ g) ^ 2)) 4 (gaussMeasure m) :=
    hmem_sum.mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun g => by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact hbound g)
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp
  have hint := (hmemR.mono_exponent (by exact_mod_cast hr)).integrable_norm_pow hr0.ne'
  refine hint.congr (ae_of_all _ fun g => ?_)
  dsimp only
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]

private theorem integral_dotProduct_pow_gaussianReal (a : Fin m → ℝ) (k : ℕ) :
    ∫ g, (a ⬝ᵥ g) ^ (2 * k) ∂gaussMeasure m =
      (∑ i : Fin m, a i ^ 2) ^ k * ∫ t, t ^ (2 * k) ∂gaussianReal 0 1 := by
  have hD : Measurable fun g : Fin m → ℝ => a ⬝ᵥ g := by fun_prop
  rw [← integral_map hD.aemeasurable (continuous_pow (2 * k)).aestronglyMeasurable,
    pi_gaussianReal_map_dotProduct_eq_map_const_mul,
    integral_map (by fun_prop) (continuous_pow (2 * k)).aestronglyMeasurable]
  have hnn : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hpow (t : ℝ) : (√(a ⬝ᵥ a) * t) ^ (2 * k) = (a ⬝ᵥ a) ^ k * t ^ (2 * k) := by
    rw [mul_pow, pow_mul, Real.sq_sqrt hnn]
  simp_rw [hpow, integral_const_mul, dotProduct, sq]

private theorem integral_dotProduct_sq_gaussianReal (a : Fin m → ℝ) :
    ∫ g, (a ⬝ᵥ g) ^ 2 ∂gaussMeasure m = ∑ k : Fin m, a k ^ 2 := by
  simpa [integral_sq_gaussianReal] using integral_dotProduct_pow_gaussianReal a 1

private theorem integral_dotProduct_pow_four_gaussianReal (a : Fin m → ℝ) :
    ∫ g, (a ⬝ᵥ g) ^ 4 ∂gaussMeasure m = 3 * (∑ k : Fin m, a k ^ 2) ^ 2 := by
  simpa [integral_pow_four_gaussianReal, mul_comm] using integral_dotProduct_pow_gaussianReal a 2

/-- Fourth-moment hypercontractivity for Gaussian linear images: `E[‖B g‖₂⁴] ≤ 3 ‖B‖_F⁴`. -/
private theorem integral_norm_pow_four_le_three_sq (b : Fin n → Fin m → ℝ) :
    ∫ g, (√(∑ i : Fin n, (b i ⬝ᵥ g) ^ 2)) ^ 4 ∂gaussMeasure m ≤
      3 * (∑ i : Fin n, ∑ k : Fin m, b i k ^ 2) ^ 2 := by
  have hi_dot4 (i : Fin n) : Integrable (fun g => (b i ⬝ᵥ g) ^ 4) (gaussMeasure m) := by
    have h4 := memLp_dotProduct_pi_gaussianReal (fun _ => 0) (fun _ => 1) (b i)
      (by simp : (4 : ℝ≥0∞) ≠ ⊤)
    refine (h4.integrable_norm_pow (by norm_num)).congr (ae_of_all _ fun g => ?_)
    dsimp only
    rw [Real.norm_eq_abs]
    calc |b i ⬝ᵥ g| ^ 4 = (|b i ⬝ᵥ g| ^ 2) ^ 2 := by ring
      _ = ((b i ⬝ᵥ g) ^ 2) ^ 2 := by rw [sq_abs]
      _ = (b i ⬝ᵥ g) ^ 4 := by ring
  have hi_prod (i j : Fin n) :
      Integrable (fun g => (b i ⬝ᵥ g) ^ 2 * (b j ⬝ᵥ g) ^ 2) (gaussMeasure m) := by
    refine ((hi_dot4 i).add (hi_dot4 j)).mono' (by fun_prop) (ae_of_all _ fun g => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    nlinarith [sq_nonneg ((b i ⬝ᵥ g) ^ 2 - (b j ⬝ᵥ g) ^ 2)]
  have hexpand (g : Fin m → ℝ) :
      (√(∑ i : Fin n, (b i ⬝ᵥ g) ^ 2)) ^ 4 =
        ∑ i : Fin n, ∑ j : Fin n, (b i ⬝ᵥ g) ^ 2 * (b j ⬝ᵥ g) ^ 2 := by
    have hsq : √(∑ i : Fin n, (b i ⬝ᵥ g) ^ 2) ^ 2 = ∑ i : Fin n, (b i ⬝ᵥ g) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc (√(∑ i : Fin n, (b i ⬝ᵥ g) ^ 2)) ^ 4
        = (√(∑ i : Fin n, (b i ⬝ᵥ g) ^ 2) ^ 2) ^ 2 := by ring
      _ = (∑ i : Fin n, (b i ⬝ᵥ g) ^ 2) ^ 2 := by rw [hsq]
      _ = ∑ i : Fin n, ∑ j : Fin n, (b i ⬝ᵥ g) ^ 2 * (b j ⬝ᵥ g) ^ 2 := by sum_ring
  simp_rw [hexpand]
  rw [integral_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ => hi_prod i j]
  simp_rw [fun i => integral_finsetSum Finset.univ fun j _ => hi_prod i j]
  have hpair (i j : Fin n) :
      ∫ g, (b i ⬝ᵥ g) ^ 2 * (b j ⬝ᵥ g) ^ 2 ∂gaussMeasure m ≤
        3 * (∑ k : Fin m, b i k ^ 2) * (∑ k : Fin m, b j k ^ 2) := by
    have hcs := sq_integral_mul_le (P := gaussMeasure m)
      (f := fun g => (b i ⬝ᵥ g) ^ 2) (g := fun g => (b j ⬝ᵥ g) ^ 2)
      ((hi_dot4 i).congr (ae_of_all _ fun _ => by ring))
      ((hi_dot4 j).congr (ae_of_all _ fun _ => by ring)) (hi_prod i j)
    have hfi : ∫ g, ((b i ⬝ᵥ g) ^ 2) ^ 2 ∂gaussMeasure m = 3 * (∑ k : Fin m, b i k ^ 2) ^ 2 := by
      simpa only [← pow_mul] using integral_dotProduct_pow_four_gaussianReal (b i)
    have hfj : ∫ g, ((b j ⬝ᵥ g) ^ 2) ^ 2 ∂gaussMeasure m = 3 * (∑ k : Fin m, b j k ^ 2) ^ 2 := by
      simpa only [← pow_mul] using integral_dotProduct_pow_four_gaussianReal (b j)
    rw [hfi, hfj] at hcs
    have hnn : 0 ≤ 3 * (∑ k : Fin m, b i k ^ 2) * (∑ k : Fin m, b j k ^ 2) := by positivity
    have hsq_id : (3 * (∑ k : Fin m, b i k ^ 2) ^ 2) * (3 * (∑ k : Fin m, b j k ^ 2) ^ 2) =
        (3 * (∑ k : Fin m, b i k ^ 2) * (∑ k : Fin m, b j k ^ 2)) ^ 2 := by ring
    nlinarith [sq_nonneg (∫ g, (b i ⬝ᵥ g) ^ 2 * (b j ⬝ᵥ g) ^ 2 ∂gaussMeasure m), hsq_id]
  calc ∑ i : Fin n, ∑ j : Fin n, ∫ g, (b i ⬝ᵥ g) ^ 2 * (b j ⬝ᵥ g) ^ 2 ∂gaussMeasure m
      ≤ ∑ i : Fin n, ∑ j : Fin n, 3 * (∑ k : Fin m, b i k ^ 2) * (∑ k : Fin m, b j k ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    _ = 3 * (∑ i : Fin n, ∑ k : Fin m, b i k ^ 2) ^ 2 := by sum_ring

/-- **Elementary Gaussian Khintchine lower bound**: `E[‖B g‖₂] ≥ (√3)⁻¹ ‖B‖_F`. -/
private theorem khintchine_norm_l1_ge (b : Fin n → Fin m → ℝ) :
    (√3)⁻¹ * √(∑ i : Fin n, ∑ k : Fin m, b i k ^ 2) ≤
      ∫ g, √(∑ i : Fin n, (b i ⬝ᵥ g) ^ 2) ∂gaussMeasure m := by
  let R : (Fin m → ℝ) → ℝ := fun g => √(∑ i : Fin n, (b i ⬝ᵥ g) ^ 2)
  have hR_nn (g : Fin m → ℝ) : 0 ≤ R g := Real.sqrt_nonneg _
  have hR2 (g : Fin m → ℝ) : R g ^ 2 = ∑ i : Fin n, (b i ⬝ᵥ g) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hi1 : Integrable R (gaussMeasure m) := by
    simpa using integrable_sqrt_sum_dotProduct_sq_pow b (r := 1) (by norm_num)
  have hi2 : Integrable (fun g => R g ^ 2) (gaussMeasure m) :=
    integrable_sqrt_sum_dotProduct_sq_pow b (r := 2) (by norm_num)
  have hi3 : Integrable (fun g => R g ^ 3) (gaussMeasure m) :=
    integrable_sqrt_sum_dotProduct_sq_pow b (r := 3) (by norm_num)
  have hi4 : Integrable (fun g => R g ^ 4) (gaussMeasure m) :=
    integrable_sqrt_sum_dotProduct_sq_pow b (r := 4) le_rfl
  set E₁ := ∫ g, R g ∂gaussMeasure m
  set E₂ := ∫ g, R g ^ 2 ∂gaussMeasure m
  set E₃ := ∫ g, R g ^ 3 ∂gaussMeasure m
  set E₄ := ∫ g, R g ^ 4 ∂gaussMeasure m
  have hE2_eq : E₂ = ∑ i : Fin n, ∑ k : Fin m, b i k ^ 2 := by
    simp only [E₂, hR2]
    rw [integral_finsetSum Finset.univ fun i _ =>
      (memLp_dotProduct_pi_gaussianReal (fun _ => 0) (fun _ => 1) (b i) (by simp)).integrable_sq]
    exact Finset.sum_congr rfl fun i _ => integral_dotProduct_sq_gaussianReal (b i)
  -- Establish Cauchy–Schwarz moment inequalities `E₂² ≤ E₁ E₃` and `E₃² ≤ E₂ E₄`.
  have hmul_sqrt (g : Fin m → ℝ) : √(R g) * (R g * √(R g)) = R g ^ 2 := by
    calc √(R g) * (R g * √(R g)) = R g * √(R g) ^ 2 := by ring
      _ = R g * R g := by rw [Real.sq_sqrt (hR_nn g)]
      _ = R g ^ 2 := by ring
  have hsq_Rsqrt (g : Fin m → ℝ) : (R g * √(R g)) ^ 2 = R g ^ 3 := by
    rw [mul_pow, Real.sq_sqrt (hR_nn g)]
    ring
  have hcs1 : E₂ ^ 2 ≤ E₁ * E₃ := by
    have h := sq_integral_mul_le (P := gaussMeasure m)
      (f := fun g => √(R g)) (g := fun g => R g * √(R g))
      (hi1.congr (ae_of_all _ fun g => (Real.sq_sqrt (hR_nn g)).symm))
      (hi3.congr (ae_of_all _ fun g => (hsq_Rsqrt g).symm))
      (hi2.congr (ae_of_all _ fun g => (hmul_sqrt g).symm))
    have h1 : (∫ g, √(R g) ^ 2 ∂gaussMeasure m) = E₁ :=
      integral_congr_ae (ae_of_all _ fun g => Real.sq_sqrt (hR_nn g))
    have h2 : (∫ g, (R g * √(R g)) ^ 2 ∂gaussMeasure m) = E₃ :=
      integral_congr_ae (ae_of_all _ fun g => hsq_Rsqrt g)
    have h3 : (∫ g, √(R g) * (R g * √(R g)) ∂gaussMeasure m) = E₂ :=
      integral_congr_ae (ae_of_all _ fun g => hmul_sqrt g)
    rwa [h1, h2, h3] at h
  have hcs2 : E₃ ^ 2 ≤ E₂ * E₄ := by
    have h := sq_integral_mul_le (P := gaussMeasure m) (f := R) (g := fun g => R g ^ 2)
      hi2 (by simpa only [← pow_mul] using hi4)
      (hi3.congr (ae_of_all _ fun _ => by ring))
    have h3 : (∫ g, R g * R g ^ 2 ∂gaussMeasure m) = E₃ :=
      integral_congr_ae (ae_of_all _ fun _ => by ring)
    have h4 : (∫ g, (R g ^ 2) ^ 2 ∂gaussMeasure m) = E₄ :=
      integral_congr_ae (ae_of_all _ fun _ => by ring)
    rwa [h3, h4] at h
  -- Littlewood `L¹`–`L²`–`L⁴` interpolation using `E₄ ≤ 3 E₂²`.
  have hE1_nn : 0 ≤ E₁ := integral_nonneg hR_nn
  have hE2_nn : 0 ≤ E₂ := integral_nonneg fun g => sq_nonneg (R g)
  have hE4_le : E₄ ≤ 3 * E₂ ^ 2 := hE2_eq ▸ integral_norm_pow_four_le_three_sq b
  rw [← hE2_eq]
  rcases eq_or_lt_of_le hE2_nn with h0 | hpos
  · rw [← h0, Real.sqrt_zero, mul_zero]
    exact hE1_nn
  have hpow4 : E₂ ^ 4 ≤ (3 * E₁ ^ 2) * E₂ ^ 3 := by
    calc E₂ ^ 4 = (E₂ ^ 2) ^ 2 := by ring
      _ ≤ (E₁ * E₃) ^ 2 := pow_le_pow_left₀ (by positivity) hcs1 2
      _ = E₁ ^ 2 * E₃ ^ 2 := by ring
      _ ≤ E₁ ^ 2 * (E₂ * E₄) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
      _ ≤ E₁ ^ 2 * (E₂ * (3 * E₂ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE4_le hE2_nn) (sq_nonneg _)
      _ = (3 * E₁ ^ 2) * E₂ ^ 3 := by ring
  have hE2_pow4 : E₂ ^ 4 = E₂ * E₂ ^ 3 := by ring
  have hE2_le : E₂ ≤ 3 * E₁ ^ 2 := by nlinarith [pow_pos hpos 3, hE2_pow4]
  have hsq_le : ((√3)⁻¹ * √E₂) ^ 2 ≤ E₁ ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hE2_nn]
    linarith
  nlinarith [mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 3)) (Real.sqrt_nonneg E₂)]

end Khintchine

/-! ### Coordinate-0 splitting helpers and Gaussian decoupling lower bound -/

section OrthonormalDecoupling

variable {n m : ℕ}

/-- Dropping coordinate `0` preserves the standard Gaussian product measure. -/
theorem measurePreserving_tail_pi_gaussianReal (k : ℕ) :
    MeasurePreserving (Fin.tail : (Fin (k + 1) → ℝ) → Fin k → ℝ)
      (gaussMeasure (k + 1)) (gaussMeasure k) := by
  have h1 := measurePreserving_piFinSuccAbove
    (fun _ : Fin (k + 1) => gaussianReal 0 1) (0 : Fin (k + 1))
  have h2 := measurePreserving_snd.comp h1
  have heq : (Fin.tail : (Fin (k + 1) → ℝ) → Fin k → ℝ) =
      Prod.snd ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0 := by
    ext x i
    simp [Fin.tail]
  rw [heq]
  exact h2

private theorem sqrt_two_div_pi_div_four_le_inv_sqrt_three :
    √(2 / π) / 4 ≤ (√3)⁻¹ := by
  have hpi : 3 * (2 / π) ≤ 16 := by
    have hp : (3 : ℝ) < π := Real.pi_gt_three
    rw [← mul_div_assoc, div_le_iff₀ Real.pi_pos]
    linarith
  have hsq : (√(2 / π) / 4) ^ 2 ≤ ((√3)⁻¹) ^ 2 := by
    have hfour : (4 : ℝ) ^ 2 = 16 := by norm_num
    rw [div_pow, sq_sqrt (by positivity), inv_pow, sq_sqrt (by norm_num),
      hfour, div_le_iff₀ (by norm_num)]
    have hpi3 : (2 / π) ≤ 16 / 3 := by linarith
    calc (2 / π) ≤ 16 / 3 := hpi3
      _ = 3⁻¹ * 16 := by ring
  exact (sq_le_sq₀ (by positivity) (by positivity)).1 hsq

/-- Specification for an orthonormal Gaussian change of variables aligning a nonzero vector `v`
with coordinate `0` and splitting `A z` into its `v`-parallel and `vᗮ` components. -/
private structure IsOrthonormalAlignDecomp (v : Fin m → ℝ) (A : Fin n → Fin m → ℝ) {d : ℕ}
    (c : Fin n → ℝ) (B : Fin n → Fin d → ℝ) (Φ : (Fin m → ℝ) → (Fin (d + 1) → ℝ)) : Prop where
  measurePreserving : MeasurePreserving Φ (gaussMeasure m) (gaussMeasure (d + 1))
  dotProduct_v : ∀ z, v ⬝ᵥ z = √(∑ j : Fin m, v j ^ 2) * Φ z 0
  dotProduct_row : ∀ i z, A i ⬝ᵥ z = c i * Φ z 0 + B i ⬝ᵥ Fin.tail (Φ z)
  frobSq_eq : ∑ i : Fin n, ∑ j : Fin m, A i j ^ 2 =
    (∑ i : Fin n, c i ^ 2) + ∑ i : Fin n, ∑ k : Fin d, B i k ^ 2

/-- Orthogonal decomposition of any vector in `EuclideanSpace ℝ (Fin m)` along a unit vector `vHat`
and an orthonormal basis `b` of `(ℝ ∙ vHat)ᗮ`. -/
private theorem inner_eq_unit_add_orthBasis {d : ℕ} {vHat : EuclideanSpace ℝ (Fin m)}
    (hvHat : ‖vHat‖ = 1) (b : OrthonormalBasis (Fin d) ℝ (ℝ ∙ vHat)ᗮ)
    (w x : EuclideanSpace ℝ (Fin m)) :
    ⟪w, x⟫ = ⟪vHat, w⟫ * ⟪vHat, x⟫ + ∑ k : Fin d, ⟪(b k : EuclideanSpace ℝ (Fin m)), w⟫ *
      ⟪(b k : EuclideanSpace ℝ (Fin m)), x⟫ := by
  have hb_orth (k : Fin d) : ⟪vHat, (b k : EuclideanSpace ℝ (Fin m))⟫ = 0 :=
    (Submodule.mem_orthogonal (ℝ ∙ vHat) _).1 (b k).property vHat
      (Submodule.mem_span_singleton_self vHat)
  have hdecomp : w = ⟪vHat, w⟫ • vHat +
      ∑ k : Fin d, ⟪(b k : EuclideanSpace ℝ (Fin m)), w⟫ • (b k : EuclideanSpace ℝ (Fin m)) := by
    let w' : EuclideanSpace ℝ (Fin m) := w - ⟪vHat, w⟫ • vHat
    have hw' : w' ∈ (ℝ ∙ vHat)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
      dsimp only [w']
      rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hvHat, one_pow, mul_one, sub_self, mul_zero]
    have hrep : (∑ k : Fin d,
        ⟪(b k : EuclideanSpace ℝ (Fin m)), w'⟫ • (b k : EuclideanSpace ℝ (Fin m))) = w' := by
      have h1 := congrArg Subtype.val (b.sum_repr' ⟨w', hw'⟩)
      rw [Submodule.coe_sum] at h1
      refine (Finset.sum_congr rfl fun k _ => ?_).trans h1
      rw [Submodule.coe_smul]
      rfl
    have hsum : ∑ k : Fin d,
        ⟪(b k : EuclideanSpace ℝ (Fin m)), w⟫ • (b k : EuclideanSpace ℝ (Fin m)) = w' := by
      rw [← hrep]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hb' : ⟪(b k : EuclideanSpace ℝ (Fin m)), vHat⟫ = 0 :=
        (real_inner_comm _ _).trans (hb_orth k)
      dsimp only [w']
      rw [inner_sub_right, real_inner_smul_right, hb', mul_zero, sub_zero]
    rw [hsum]
    exact (add_sub_cancel _ _).symm
  conv_lhs => rw [hdecomp]
  rw [inner_add_left, real_inner_smul_left, sum_inner]
  congr 1
  exact Finset.sum_congr rfl fun k _ => real_inner_smul_left _ _ _

/-- Orthogonal change of variables aligning a nonzero vector `v : Fin m → ℝ` with coordinate `0`
under `N(0, Iₘ)`, splitting `A z` into its `v`-parallel and `vᗮ` components. -/
private theorem gaussianDecoupling_orthonormal_decomp {v : Fin m → ℝ} (hv0 : v ≠ 0)
    (A : Fin n → Fin m → ℝ) :
    ∃ (d : ℕ) (c : Fin n → ℝ) (B : Fin n → Fin d → ℝ) (Φ : (Fin m → ℝ) → (Fin (d + 1) → ℝ)),
      IsOrthonormalAlignDecomp v A c B Φ := by
  let E := EuclideanSpace ℝ (Fin m)
  let vLp : E := WithLp.toLp 2 v
  have hvLp_ne : vLp ≠ 0 := fun h => hv0 (congrArg WithLp.ofLp h)
  let r : ℝ := ‖vLp‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hvLp_ne
  have hr_eq : r = √(∑ j : Fin m, v j ^ 2) := by
    change ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m))‖ = _
    rw [EuclideanSpace.norm_eq]
    simp
  let vHat : E := r⁻¹ • vLp
  have hvHat_norm : ‖vHat‖ = 1 := by
    dsimp only [vHat]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr_pos), inv_mul_cancel₀ hr_pos.ne']
  have hvLp_eq : vLp = r • vHat := by
    dsimp only [vHat]
    rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
  -- Complete `vHat` to an orthonormal basis `u` of `E` using a basis `b` of `(ℝ ∙ vHat)ᗮ`.
  let d : ℕ := Module.finrank ℝ (ℝ ∙ vHat)ᗮ
  let b : OrthonormalBasis (Fin d) ℝ (ℝ ∙ vHat)ᗮ := stdOrthonormalBasis ℝ (ℝ ∙ vHat)ᗮ
  let u : Fin (d + 1) → E := Fin.cons vHat fun k => (b k : E)
  have hb_orth (k : Fin d) : ⟪vHat, (b k : E)⟫ = 0 :=
    (Submodule.mem_orthogonal (ℝ ∙ vHat) _).1 (b k).property vHat
      (Submodule.mem_span_singleton_self vHat)
  have hu_norm (j : Fin (d + 1)) : ‖u j‖ = 1 := by
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · exact hvHat_norm
    · exact b.norm_eq_one k
  have hu_orth : Pairwise fun i j : Fin (d + 1) => ⟪u i, u j⟫ = 0 := by
    intro i j hij
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k₁, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k₂, rfl⟩
    · exact absurd rfl hij
    · exact hb_orth k₂
    · rw [real_inner_comm]
      exact hb_orth k₁
    · exact b.inner_eq_zero fun h => hij (congrArg Fin.succ h)
  have hdot_inner (a z : Fin m → ℝ) : a ⬝ᵥ z = ⟪WithLp.toLp 2 a, WithLp.toLp 2 z⟫ := by
    rw [EuclideanSpace.inner_toLp_toLp (𝕜 := ℝ), star_trivial, dotProduct_comm]
  refine ⟨d, fun i => ⟪vHat, WithLp.toLp 2 (A i)⟫, fun i k => ⟪(b k : E), WithLp.toLp 2 (A i)⟫,
    fun z j => ⟪u j, WithLp.toLp 2 z⟫, ?_⟩
  refine
    { measurePreserving := (⟨by fun_prop, stdGaussian_map_inner_pi hu_norm hu_orth⟩ :
        MeasurePreserving (fun x : E => fun j : Fin (d + 1) => ⟪u j, x⟫)
          (stdGaussian E) _).comp (measurePreserving_toLp_pi_gaussianReal (Fin m))
      dotProduct_v := fun z => by
        rw [hdot_inner]
        change ⟪vLp, WithLp.toLp 2 z⟫ = _
        rw [hvLp_eq, real_inner_smul_left, hr_eq]
        rfl
      dotProduct_row := fun i z => by
        rw [hdot_inner, inner_eq_unit_add_orthBasis hvHat_norm b (WithLp.toLp 2 (A i))]
        rfl
      frobSq_eq := ?_ }
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hnormA : ∑ j : Fin m, A i j ^ 2 = ‖WithLp.toLp 2 (A i)‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq]
  rw [hnormA, ← real_inner_self_eq_norm_sq, inner_eq_unit_add_orthBasis hvHat_norm b]
  simp only [sq]

/-- Truncated 1D slice integrand `t ↦ 1_{|t| ≤ 1} ‖t c + w‖₂`. -/
private def gaussianSlice (c w : Fin n → ℝ) (t : ℝ) : ℝ :=
  if |t| ≤ 1 then √(∑ i : Fin n, (c i * t + w i) ^ 2) else 0

/-- Lower bounds on the 1D Gaussian slice integral in terms of `‖c‖₂` and `‖w‖₂`. -/
private structure GaussianSliceBounds (c w : Fin n → ℝ) (q1 p1 : ℝ) : Prop where
  parallel_le : q1 * √(∑ i : Fin n, c i ^ 2) ≤ ∫ t, gaussianSlice c w t ∂gaussianReal 0 1
  orth_le : p1 * √(∑ i : Fin n, w i ^ 2) ≤ ∫ t, gaussianSlice c w t ∂gaussianReal 0 1

private theorem gaussianSlice_eq_indicator_norm (c w : Fin n → ℝ) (t : ℝ) :
    gaussianSlice c w t = (Set.Icc (-1 : ℝ) 1).indicator
      (fun s => ‖s • (WithLp.toLp 2 c : EuclideanSpace ℝ (Fin n)) + WithLp.toLp 2 w‖) t := by
  have hadd : t • (WithLp.toLp 2 c : EuclideanSpace ℝ (Fin n)) + WithLp.toLp 2 w =
      WithLp.toLp 2 (fun i => c i * t + w i) := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  dsimp only [gaussianSlice]
  rw [Set.indicator_apply, hadd, EuclideanSpace.norm_eq]
  simp only [Set.mem_Icc, abs_le, Real.norm_eq_abs, sq_abs]

private theorem integrable_gaussianSlice (c w : Fin n → ℝ) :
    Integrable (gaussianSlice c w) (gaussianReal 0 1) := by
  let cLp : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 c
  let wLp : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 w
  have hslice_fun : gaussianSlice c w =
      (Set.Icc (-1 : ℝ) 1).indicator (fun s => ‖s • cLp + wLp‖) :=
    funext (gaussianSlice_eq_indicator_norm c w)
  rw [hslice_fun]
  refine (integrable_const (‖cLp‖ + ‖wLp‖)).mono'
    ((Measurable.indicator (by fun_prop) measurableSet_Icc).aestronglyMeasurable)
    (ae_of_all _ fun t => ?_)
  by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem ht, norm_norm]
    calc ‖t • cLp + wLp‖ ≤ ‖t • cLp‖ + ‖wLp‖ := norm_add_le _ _
      _ = |t| * ‖cLp‖ + ‖wLp‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * ‖cLp‖ + ‖wLp‖ := by
          gcongr
          exact abs_le.2 ht
      _ = ‖cLp‖ + ‖wLp‖ := by ring
  · rw [Set.indicator_of_notMem ht, norm_zero]
    positivity

/-- 1D Gaussian slice symmetry bounds for `t ↦ 1_{|t| ≤ 1} ‖t c + w‖`: by symmetry `t ↦ -t` and
the triangle inequality, the integral dominates both `q₁ ‖c‖` and `p₁ ‖w‖`. -/
private theorem gaussianDecoupling_slice_bounds (c w : Fin n → ℝ) {q1 p1 : ℝ}
    (hq1_eq : ∫ t, (Set.Icc (-1 : ℝ) 1).indicator (fun x => |x|) t ∂gaussianReal 0 1 = q1)
    (hp1_le : p1 ≤ ∫ t, (Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t ∂gaussianReal 0 1) :
    GaussianSliceBounds c w q1 p1 := by
  let cLp : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 c
  let wLp : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 w
  let g : ℝ → ℝ := fun s => ‖s • cLp + wLp‖
  have hslice_eq (t : ℝ) : gaussianSlice c w t = (Set.Icc (-1 : ℝ) 1).indicator g t :=
    gaussianSlice_eq_indicator_norm c w t
  -- Symmetrize `gaussianSlice c w` under `t ↦ -t`.
  have hslice_int : Integrable (gaussianSlice c w) (gaussianReal 0 1) :=
    integrable_gaussianSlice c w
  have hmp_neg : MeasurePreserving (fun t : ℝ => -t) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, gaussianReal_zero_map_neg (1 : ℝ≥0)⟩
  have hslice_neg_int : Integrable (fun t => gaussianSlice c w (-t)) (gaussianReal 0 1) :=
    hmp_neg.integrable_comp_of_integrable hslice_int
  have hsum_eq : ∫ t, (gaussianSlice c w t + gaussianSlice c w (-t)) ∂gaussianReal 0 1 =
      2 * ∫ t, gaussianSlice c w t ∂gaussianReal 0 1 := by
    rw [integral_add hslice_int hslice_neg_int,
      hmp_neg.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding (gaussianSlice c w)]
    ring
  have hneg_slice (t : ℝ) :
      gaussianSlice c w (-t) = (Set.Icc (-1 : ℝ) 1).indicator (fun s => g (-s)) t := by
    rw [hslice_eq, Set.indicator_apply, Set.indicator_apply]
    simp only [Set.mem_Icc, ← abs_le, abs_neg]
  have hdom_slice (c₀ : ℝ) {u : ℝ → ℝ}
      (hu : Integrable ((Set.Icc (-1 : ℝ) 1).indicator u) (gaussianReal 0 1))
      (hpt : ∀ t ∈ Set.Icc (-1 : ℝ) 1, c₀ * u t ≤ g t + g (-t)) :
      c₀ * ∫ t, (Set.Icc (-1 : ℝ) 1).indicator u t ∂gaussianReal 0 1 ≤
        2 * ∫ t, gaussianSlice c w t ∂gaussianReal 0 1 := by
    rw [← integral_const_mul]
    refine (integral_mono (hu.const_mul c₀) (hslice_int.add hslice_neg_int) fun t => ?_).trans_eq
      hsum_eq
    simp only [Pi.add_apply, hneg_slice, hslice_eq]
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · simp only [Set.indicator_of_mem ht]
      exact hpt t ht
    · simp only [Set.indicator_of_notMem ht, mul_zero, add_zero, le_rfl]
  -- Deduce the parallel (`c`) and orthogonal (`w`) bounds via the triangle inequality.
  refine ⟨?_, ?_⟩
  · have habs_int : Integrable ((Set.Icc (-1 : ℝ) 1).indicator (fun x : ℝ => |x|))
        (gaussianReal 0 1) :=
      (integrable_const (1 : ℝ)).mono'
        (Measurable.indicator (by fun_prop) measurableSet_Icc).aestronglyMeasurable
        (ae_of_all _ fun t => by
          by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
          · rw [Set.indicator_of_mem ht, Real.norm_eq_abs, abs_abs]
            exact abs_le.2 ht
          · simp [ht])
    have h_int := hdom_slice (2 * ‖cLp‖) habs_int fun t _ => by
      have hsub : (t • cLp + wLp) - ((-t) • cLp + wLp) = (2 * t) • cLp := by
        ext i
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have h1 := norm_sub_le (t • cLp + wLp) ((-t) • cLp + wLp)
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      linarith
    rw [hq1_eq, EuclideanSpace.norm_eq] at h_int
    simp only [cLp, Real.norm_eq_abs, sq_abs] at h_int
    linarith
  · have h_int := hdom_slice (2 * ‖wLp‖) ((integrable_const (1 : ℝ)).indicator measurableSet_Icc)
      fun t _ => by
        have hadd : (t • cLp + wLp) + ((-t) • cLp + wLp) = (2 : ℝ) • wLp := by
          ext i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        have h1 := norm_add_le (t • cLp + wLp) ((-t) • cLp + wLp)
        rw [hadd, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
        linarith
    rw [EuclideanSpace.norm_eq] at h_int
    simp only [wLp, Real.norm_eq_abs, sq_abs] at h_int
    have hp1_mul := mul_le_mul_of_nonneg_left hp1_le (by positivity : 0 ≤ 2 * √(∑ i, w i ^ 2))
    linarith

/-- Specification of the Gaussian decoupling lower bound for `(v, A, ε)`: integrability of the
truncated norm and lower bound `(√(2 / π) / 4) ‖A‖_F`. -/
structure GaussianDecouplingBound (v : Fin m → ℝ) (A : Fin n → Fin m → ℝ) (ε : ℝ) : Prop where
  /-- Integrability of `z ↦ 1_{|v ⬝ᵥ z| ≤ ε} ‖A z‖₂` under `N(0, Iₘ)`. -/
  integrable : Integrable
    (fun z => if |v ⬝ᵥ z| ≤ ε then √(∑ i : Fin n, (A i ⬝ᵥ z) ^ 2) else 0) (gaussMeasure m)
  /-- Expectation lower bound in terms of the Frobenius norm `‖A‖_F`. -/
  lower_le : (√(2 / π) / 4) * √(∑ i : Fin n, ∑ j : Fin m, A i j ^ 2) ≤
    ∫ z, (if |v ⬝ᵥ z| ≤ ε then √(∑ i : Fin n, (A i ⬝ᵥ z) ^ 2) else 0) ∂gaussMeasure m

private theorem integrable_ite_norm_dotProduct {m' : ℕ} (M : Fin n → Fin m' → ℝ)
    (p : (Fin m' → ℝ) → Prop) [DecidablePred p] (hp : MeasurableSet {y | p y}) :
    Integrable (fun y => if p y then √(∑ i : Fin n, (M i ⬝ᵥ y) ^ 2) else 0) (gaussMeasure m') := by
  have hL2_int : Integrable (fun g => √(∑ i : Fin n, (M i ⬝ᵥ g) ^ 2)) (gaussMeasure m') := by
    simpa using integrable_sqrt_sum_dotProduct_sq_pow M (r := 1) (by omega)
  exact hL2_int.mono' (Measurable.ite hp
    (Finset.measurable_sum _ fun i _ => by fun_prop).sqrt measurable_const).aestronglyMeasurable
    (ae_of_all _ fun y => by split_ifs <;> simp [abs_of_nonneg (sqrt_nonneg _), sqrt_nonneg])

/-- **Gaussian decoupling lower bound**: conditioning on `|v ⬝ᵥ z| ≤ ε` for
`ε ≥ √(∑ j, v j ^ 2)` retains at least `(√(2 / π) / 4) * ‖A‖_F` of the Frobenius norm
in expectation under `z ~ N(0, Iₘ)`. -/
theorem gaussianDecoupling_lb (v : Fin m → ℝ) (A : Fin n → Fin m → ℝ)
    {ε : ℝ} (hv : √(∑ j : Fin m, v j ^ 2) ≤ ε) :
    GaussianDecouplingBound v A ε := by
  let F : (Fin m → ℝ) → ℝ := fun z =>
    if |v ⬝ᵥ z| ≤ ε then √(∑ i : Fin n, (A i ⬝ᵥ z) ^ 2) else 0
  have hF_int : Integrable F (gaussMeasure m) :=
    integrable_ite_norm_dotProduct A _ (measurableSet_le (by fun_prop) measurable_const)
  refine ⟨hF_int, ?_⟩
  by_cases hv0 : v = 0
  · -- Degenerate case `v = 0`: the condition `0 ≤ ε` always holds, reducing to Khintchine.
    change _ ≤ ∫ z, F z ∂gaussMeasure m
    have hF_eq (z : Fin m → ℝ) : F z = √(∑ i : Fin n, (A i ⬝ᵥ z) ^ 2) := by
      simp only [F, hv0, zero_dotProduct, abs_zero, (sqrt_nonneg _).trans hv, ↓reduceIte]
    simp_rw [hF_eq]
    exact (mul_le_mul_of_nonneg_right sqrt_two_div_pi_div_four_le_inv_sqrt_three
      (sqrt_nonneg _)).trans (khintchine_norm_l1_ge A)
  · -- Align `v` with coordinate `0` via an orthogonal Gaussian transformation `Φ`.
    obtain ⟨d, c, B, Φ, hdec⟩ := gaussianDecoupling_orthonormal_decomp hv0 A
    let A' : Fin n → Fin (d + 1) → ℝ := fun i => Fin.cons (c i) (B i)
    have hA'_dot (i : Fin n) (y : Fin (d + 1) → ℝ) :
        A' i ⬝ᵥ y = c i * y 0 + B i ⬝ᵥ Fin.tail y := by
      rw [dotProduct, Fin.sum_univ_succ]
      simp only [A', Fin.cons_zero, Fin.cons_succ, Fin.tail, dotProduct]
    let G : (Fin (d + 1) → ℝ) → ℝ := fun y =>
      if |√(∑ j : Fin m, v j ^ 2) * y 0| ≤ ε then √(∑ i : Fin n, (A' i ⬝ᵥ y) ^ 2) else 0
    let H : (Fin (d + 1) → ℝ) → ℝ := fun y =>
      if |y 0| ≤ 1 then √(∑ i : Fin n, (A' i ⬝ᵥ y) ^ 2) else 0
    have hG_int : Integrable G (gaussMeasure (d + 1)) :=
      integrable_ite_norm_dotProduct A' _ (measurableSet_le (by fun_prop) measurable_const)
    have hH_int : Integrable H (gaussMeasure (d + 1)) :=
      integrable_ite_norm_dotProduct A' _ (measurableSet_le (by fun_prop) measurable_const)
    let J : ℝ := ∫ y, H y ∂gaussMeasure (d + 1)
    have hJ_le_F : J ≤ ∫ z, F z ∂gaussMeasure m := by
      have hF_eq_G : ∫ z, F z ∂gaussMeasure m = ∫ y, G y ∂gaussMeasure (d + 1) := by
        rw [← hdec.measurePreserving.map_eq,
          integral_map hdec.measurePreserving.measurable.aemeasurable
            (hdec.measurePreserving.map_eq.symm ▸ hG_int.aestronglyMeasurable)]
        exact integral_congr_ae (ae_of_all _ fun z => by
          simp only [F, G, hdec.dotProduct_v, hdec.dotProduct_row, hA'_dot])
      rw [hF_eq_G]
      refine integral_mono hH_int hG_int fun y => ?_
      by_cases hy : |y 0| ≤ 1
      · have hry : |√(∑ j : Fin m, v j ^ 2) * y 0| ≤ ε := by
          rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
          exact (mul_le_of_le_one_right (sqrt_nonneg _) hy).trans hv
        simp only [H, G, hy, hry, ↓reduceIte, le_rfl]
      · simp only [H, G, hy, ↓reduceIte]
        split_ifs <;> positivity
    -- Bound coordinate-0 (`∑ c_i²`) and tail (`∑ B_{ik}²`) contributions via 1D slice bounds.
    have hH_upd (y : Fin (d + 1) → ℝ) (t : ℝ) :
        H (Function.update y 0 t) = gaussianSlice c (fun i => B i ⬝ᵥ Fin.tail y) t := by
      simp only [H, gaussianSlice, hA'_dot, Function.update_self, Fin.tail_update_zero]
    have hslice (y : Fin (d + 1) → ℝ) :
        GaussianSliceBounds c (fun i => B i ⬝ᵥ Fin.tail y) q1Const p1Const :=
      gaussianDecoupling_slice_bounds c (fun i => B i ⬝ᵥ Fin.tail y)
        integral_Icc_abs_gaussianReal p1Const_le_integral_Icc_gaussianReal
    have hH_slice_int : Integrable (fun y => ∫ t, H (Function.update y 0 t) ∂gaussianReal 0 1)
        (gaussMeasure (d + 1)) :=
      ((measurePreserving_update (fun _ : Fin (d + 1) => gaussianReal 0 1)
        0).integrable_comp_of_integrable hH_int).integral_prod_left
    have hH_slice_eq : ∫ y, (∫ t, H (Function.update y 0 t) ∂gaussianReal 0 1)
        ∂gaussMeasure (d + 1) = J :=
      integral_integral_update (fun _ : Fin (d + 1) => gaussianReal 0 1) hH_int 0
    have hC_sq : ∑ i : Fin n, c i ^ 2 ≤ J ^ 2 / q1Const ^ 2 := by
      refine (le_div_iff₀ (pow_pos q1Const_pos 2)).2 ?_
      have hC_bound : q1Const * √(∑ i : Fin n, c i ^ 2) ≤ J := by
        simpa only [integral_const, probReal_univ, one_smul, hH_slice_eq] using
          integral_mono (integrable_const _) hH_slice_int fun y => by
            simpa only [hH_upd y] using (hslice y).parallel_le
      simpa [mul_pow, mul_comm, sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] using
        pow_le_pow_left₀ (mul_nonneg q1Const_pos.le (sqrt_nonneg _)) hC_bound 2
    have hB_sq : ∑ i : Fin n, ∑ k : Fin d, B i k ^ 2 ≤ 3 * (J ^ 2 / p1Const ^ 2) := by
      have hL2_B : Integrable (fun g => √(∑ i : Fin n, (B i ⬝ᵥ g) ^ 2)) (gaussMeasure d) := by
        simpa using integrable_sqrt_sum_dotProduct_sq_pow B (r := 1) (by omega)
      have hmp_tail := measurePreserving_tail_pi_gaussianReal d
      have h1 := integral_mono
        ((hmp_tail.integrable_comp_of_integrable hL2_B).const_mul p1Const)
        hH_slice_int fun y => by
          simpa only [hH_upd y, Function.comp_apply] using (hslice y).orth_le
      rw [integral_const_mul, hH_slice_eq] at h1
      have htail_eq : ∫ y, ((fun g => √(∑ i : Fin n, (B i ⬝ᵥ g) ^ 2)) ∘ Fin.tail) y
          ∂gaussMeasure (d + 1) = ∫ g, √(∑ i : Fin n, (B i ⬝ᵥ g) ^ 2) ∂gaussMeasure d := by
        rw [← hmp_tail.map_eq, integral_map hmp_tail.measurable.aemeasurable
          (hmp_tail.map_eq.symm ▸ hL2_B.aestronglyMeasurable)]
        rfl
      rw [htail_eq] at h1
      have hsq := pow_le_pow_left₀
        (mul_nonneg p1Const_pos.le (mul_nonneg (inv_nonneg.2 (sqrt_nonneg _)) (sqrt_nonneg _)))
        ((mul_le_mul_of_nonneg_left (khintchine_norm_l1_ge B) p1Const_pos.le).trans h1) 2
      rw [mul_pow, mul_pow, inv_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
      rw [mul_div_assoc', le_div_iff₀ (pow_pos p1Const_pos 2)]
      linarith
    have hAsq_le : ∑ i : Fin n, ∑ j : Fin m, A i j ^ 2 ≤ (16 / (2 / π)) * J ^ 2 :=
      hdec.frobSq_eq.trans_le (((add_le_add hC_sq hB_sq).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right inv_q1_sq_add_three_div_p1_sq_le (sq_nonneg J)))
    have hJ_nonneg : 0 ≤ J := integral_nonneg fun y => by
      dsimp only [H]
      split_ifs <;> positivity
    refine ((sq_le_sq₀ (by positivity) hJ_nonneg).1 ?_).trans hJ_le_F
    rw [mul_pow, div_pow, sq_sqrt (by positivity),
      sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left hAsq_le (by positivity)).trans_eq ?_
    field_simp [div_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero]
    norm_num

end OrthonormalDecoupling

end

end ProbabilityTheory.CarberyWright
