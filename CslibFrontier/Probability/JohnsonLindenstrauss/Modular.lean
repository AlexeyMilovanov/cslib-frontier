/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.JohnsonLindenstrauss.ModularCore
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Foundations.Analysis.SpecialFunctions.RationalExpLog
import CslibFrontier.Foundations.Probability.Gaussian.ExpSq
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worst-Case Modular Johnson–Lindenstrauss Lower-Tail Bounds

Proves the Case 2 zero-wraparound integer Johnson–Lindenstrauss (`JL`) lower-tail bound over all
unit vectors `u ∈ ℝ^N` via the Hubbard–Stratonovich Gaussian Fourier identity
`E_π[exp(-t ⟨π, u⟩²)] = E_{g ~ N(0,1)}[∏_j cos²(√(t/2) g u_j)]` and worst-case Chernoff factor
`rhoHS`, combines it with Case 1 (`CslibFrontier.Probability.JohnsonLindenstrauss.ModularCore`) to
obtain the unconditional worst-case modular JL lower-tail theorem over all centered vectors
`s ∈ (-q/2, q/2]^N`, and instantiates the concrete `m = 512, γ = 5/2` (`< 2^{-180}`) bound.

## Main definitions

* `Cslib.Probability.ModularJL.rhoHS`: worst-case per-row Hubbard–Stratonovich Chernoff base factor.

## Main results

* `Cslib.Probability.ModularJL.jl_no_wraparound_of_linf`: zero-wraparound criterion `4 N B₀ < q`
  for `ZMod.valMinAbs`.
* `Cslib.Probability.ModularJL.exp_neg_sq_eq_gaussian_cos`,
  `Cslib.Probability.ModularJL.jl_row_mgf_eq_gaussian_prod_cos_sq`,
  `Cslib.Probability.ModularJL.cos_sq_le_exp_neg_sq`: Gaussian Fourier representation and cosine
  bound.
* `Cslib.Probability.ModularJL.jl_row_mgf_le_of_exists_ge`,
  `Cslib.Probability.ModularJL.jl_row_mgf_le_of_forall_le`,
  `Cslib.Probability.ModularJL.jl_integer_worst_case_lower_tail`: worst-case per-row MGF and
  `m`-row integer JL lower-tail bounds.
* `Cslib.Probability.ModularJL.modular_jl_lower_tail_all_centered`: combined worst-case modular JL
  lower-tail theorem over all centered vectors `s ∈ (-q/2, q/2]^N`.
* `Cslib.Probability.ModularJL.modular_jl_m512_gamma_5_2_lt`: concrete `< 2^{-180}` instantiation at
  `m = 512, γ = 5/2`.

## References

* [W. Beullens and G. Seiler, *LaBRADOR: Compact Proofs for R1CS from
  Module-SIS*][BeullensSeiler2023], CRYPTO 2023 (locator not verified).
* [V. Lyubashevsky, N. K. Nguyen, and M. Plançon, *Lattice-Based Zero-Knowledge Proofs and
  Applications: Shorter, Simpler, and More General*][LyubashevskyNguyenPlancon2022], CRYPTO 2022
  (locator not verified).
* [V. Lyubashevsky and G. Seiler, *Short, Invertible Elements in Partially Splitting Cyclotomic
  Rings and Applications to Lattice-Based Zero-Knowledge Proofs*][LyubashevskySeiler2018],
  EUROCRYPT 2018 (locator not verified).
-/

public section

namespace Cslib.Probability.ModularJL

open MeasureTheory ProbabilityTheory Finset
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)
open scoped BigOperators ENNReal NNReal

/-! ### 1. Zero-Wraparound Transfer and Gaussian Fourier MGF -/

/-- **Zero-wraparound transfer**: if `∀ j, |s j| ≤ 2 * B₀` and `4 * N * B₀ < q`, then for every
`π : Fin N → ℤ` with `∀ j, |π j| ≤ 1`,
`((∑ j, π j * s j : ℤ) : ZMod q).valMinAbs = ∑ j, π j * s j`. -/
theorem jl_no_wraparound_of_linf {q N B₀ : ℕ} {s π : Fin N → ℤ}
    (hs : ∀ j, |s j| ≤ 2 * (B₀ : ℤ)) (hπ : ∀ j, |π j| ≤ 1) (hq : 4 * N * B₀ < q) :
    ((∑ j, π j * s j : ℤ) : ZMod q).valMinAbs = ∑ j, π j * s j := by
  have hsum : |∑ j : Fin N, π j * s j| ≤ ∑ _j : Fin N, (2 * (B₀ : ℤ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    calc |π j| * |s j| ≤ 1 * |s j| := mul_le_mul_of_nonneg_right (hπ j) (abs_nonneg _)
      _ = |s j| := one_mul _
      _ ≤ 2 * (B₀ : ℤ) := hs j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hqZ : (4 : ℤ) * (N : ℤ) * (B₀ : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hlt : 2 * |∑ j : Fin N, π j * s j| < (q : ℤ) := by linarith
  have : NeZero q := ⟨by omega⟩
  refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, Set.mem_Ioc.mpr ?_⟩
  rcases le_or_gt 0 (∑ j : Fin N, π j * s j) with h | h
  · rw [abs_of_nonneg h] at hlt
    omega
  · rw [abs_of_neg h] at hlt
    omega

/-- **Hubbard–Stratonovich Gaussian identity**: for all `a : ℝ`,
`exp (-(a^2) / 2) = ∫ g, cos (a * g) ∂(gaussianReal 0 1)`. -/
theorem exp_neg_sq_eq_gaussian_cos (a : ℝ) :
    Real.exp (-(a ^ 2) / 2) = ∫ g, Real.cos (a * g) ∂(gaussianReal 0 1) := by
  have hcf := charFun_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) a
  rw [charFun_apply_real] at hcf
  have hint : Integrable (fun g : ℝ => Complex.exp ((a : ℂ) * (g : ℂ) * Complex.I))
      (gaussianReal 0 1) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun g => ?_)
    · exact (Complex.continuous_exp.comp ((continuous_const.mul
        Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable
    · rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hre : (∫ g : ℝ, Complex.exp ((a : ℂ) * (g : ℂ) * Complex.I) ∂gaussianReal 0 1).re =
      ∫ g : ℝ, (Complex.exp ((a : ℂ) * (g : ℂ) * Complex.I)).re ∂gaussianReal 0 1 := by
    change Complex.reCLM (∫ g : ℝ, Complex.exp ((a : ℂ) * (g : ℂ) * Complex.I) ∂gaussianReal 0 1) =
      ∫ g : ℝ, Complex.reCLM (Complex.exp ((a : ℂ) * (g : ℂ) * Complex.I)) ∂gaussianReal 0 1
    exact (Complex.reCLM.integral_comp_comm hint).symm
  have hlhs : (∫ g : ℝ, Complex.exp ((a : ℂ) * (g : ℂ) * Complex.I) ∂gaussianReal 0 1).re =
      Real.exp (-(a ^ 2) / 2) := by
    have harg : (a : ℂ) * (0 : ℝ) * Complex.I - (1 : ℝ) * (a : ℂ) ^ 2 / 2 =
        (((-(a ^ 2) / 2 : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [hcf, NNReal.coe_one, harg, ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [← hlhs, hre]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Shared square-root scaling identity `2 * √(t / 2) = √(2 * t)` for `t ≥ 0`. -/
private theorem two_mul_sqrt_half {t : ℝ} (ht : 0 ≤ t) :
    2 * Real.sqrt (t / 2) = Real.sqrt (2 * t) := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (t / 2)), mul_pow,
    Real.sq_sqrt (by positivity)]
  congr 1
  ring

/-- Helper evaluating an integral over `(jlRowPMF N).toMeasure` as a finite normalized sum over
`Fin N → Bool × Bool`. -/
private theorem jlRowPMF_integral_eq {N : ℕ} (f : (Fin N → ℤ) → ℝ)
    (hf : Integrable f (jlRowPMF N).toMeasure) :
    ∫ π, f π ∂(jlRowPMF N).toMeasure =
      ((4 : ℝ) ^ N)⁻¹ * ∑ ω : Fin N → Bool × Bool, f (fun j => cbd1OfBoolPair (ω j)) := by
  let g : (Fin N → Bool × Bool) → (Fin N → ℤ) := fun ω j => cbd1OfBoolPair (ω j)
  have hg_meas : Measurable g := measurable_pi_iff.mpr fun j =>
    (measurable_of_countable cbd1OfBoolPair).comp (measurable_pi_apply j)
  have hf' :
      AEStronglyMeasurable f
        (Measure.map g (uniformOfFintype (Fin N → Bool × Bool)).toMeasure) := by
    rw [PMF.toMeasure_map _ _ hg_meas]
    exact hf.1
  rw [jlRowPMF, ← PMF.toMeasure_map _ _ hg_meas,
    integral_map hg_meas.aemeasurable hf', PMF.integral_eq_sum]
  simp only [uniformOfFintype_apply, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, smul_eq_mul]
  have hinv : ((↑(2 * 2 : ℕ) ^ N : ℝ≥0∞)⁻¹).toReal = ((4 : ℝ) ^ N)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_pow]
    norm_num
  rw [hinv, ← Finset.mul_sum]

/-- Integrability of `exp (-t * ⟨π, u⟩²)` under `(jlRowPMF N).toMeasure` for `t ≥ 0`. -/
private theorem integrable_exp_neg_mul_sq_jlRow {N : ℕ} (u : Fin N → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun π : Fin N → ℤ => Real.exp (-t * (∑ j : Fin N, (π j : ℝ) * u j) ^ 2))
      (jlRowPMF N).toMeasure := by
  have hmeas : Measurable
      (fun π : Fin N → ℤ => Real.exp (-t * (∑ j : Fin N, (π j : ℝ) * u j) ^ 2)) :=
    Real.measurable_exp.comp (measurable_const.mul
      ((Finset.measurable_sum Finset.univ fun j _ =>
        (measurable_from_top.comp (measurable_pi_apply j)).mul measurable_const).pow_const 2))
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun π => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sq_nonneg _)

/-- Single-coordinate Fourier factor for `CBD_1` expressed as `cos²(√(t/2) * g * w)`. -/
private theorem jl_row_mgf_coord_char {t : ℝ} (ht : 0 ≤ t) (g w : ℝ) :
    (4 : ℂ)⁻¹ * ∑ p : Bool × Bool,
        Complex.exp (((Real.sqrt (2 * t) * g * w * (cbd1OfBoolPair p : ℝ) : ℝ) : ℂ) *
          Complex.I) =
      ((Real.cos (Real.sqrt (t / 2) * g * w) ^ 2 : ℝ) : ℂ) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  set θ : ℝ := Real.sqrt (2 * t) * g * w
  have hθ_half : θ / 2 = Real.sqrt (t / 2) * g * w := by
    dsimp only [θ]
    rw [← two_mul_sqrt_half ht]
    ring
  simp only [cbd1OfBoolPair, Bool.false_eq_true, ↓reduceIte, sub_zero, zero_sub, sub_self,
    Int.cast_zero, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    Int.cast_neg, Int.cast_one, mul_neg, mul_one, Complex.ofReal_neg]
  have hneg : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hcos_pair : Complex.exp (-(θ : ℂ) * Complex.I) + Complex.exp ((θ : ℂ) * Complex.I) =
      ((2 * Real.cos θ : ℝ) : ℂ) := by
    rw [hneg, Complex.exp_ofReal_mul_I θ, Complex.exp_ofReal_mul_I (-θ)]
    simp only [Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hre_id : (4 : ℂ)⁻¹ * (1 + Complex.exp ((θ : ℂ) * Complex.I) +
      (Complex.exp (-(θ : ℂ) * Complex.I) + 1)) =
      (((1 / 2 + 1 / 2 * Real.cos θ : ℝ) : ℂ)) := by
    have hcalc : (1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I) +
        (Complex.exp (-(θ : ℂ) * Complex.I) + 1) =
        2 + (Complex.exp (-(θ : ℂ) * Complex.I) + Complex.exp ((θ : ℂ) * Complex.I)) := by ring
    rw [hcalc, hcos_pair]
    push_cast
    ring
  rw [hre_id, ← hθ_half]
  congr 1
  have hcos2 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    simpa only [two_mul, add_halves] using Real.cos_two_mul (θ / 2)
  linarith

/-- Pointwise Fourier factorization of the row average over `{0,1} × {0,1}` pairs. -/
private theorem jl_row_mgf_integrand_eq {N : ℕ} (u : Fin N → ℝ) {t : ℝ} (ht : 0 ≤ t) (g : ℝ) :
    ((4 : ℝ) ^ N)⁻¹ * ∑ ω : Fin N → Bool × Bool,
        Real.cos (Real.sqrt (2 * t) * (∑ j, (cbd1OfBoolPair (ω j) : ℝ) * u j) * g) =
      ∏ j : Fin N, Real.cos (Real.sqrt (t / 2) * g * u j) ^ 2 := by
  have hcos_re (ω : Fin N → Bool × Bool) :
      Real.cos (Real.sqrt (2 * t) * (∑ j, (cbd1OfBoolPair (ω j) : ℝ) * u j) * g) =
        (∏ j : Fin N, Complex.exp
          (((Real.sqrt (2 * t) * g * u j * (cbd1OfBoolPair (ω j) : ℝ) : ℝ) : ℂ) *
            Complex.I)).re := by
    rw [← Complex.exp_sum, ← Complex.exp_ofReal_mul_I_re]
    congr 2
    rw [← Finset.sum_mul]
    push_cast
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hcos_re]
  have hsum_re :
      ((4 : ℝ) ^ N)⁻¹ * ∑ ω : Fin N → Bool × Bool,
          (∏ j : Fin N, Complex.exp
            (((Real.sqrt (2 * t) * g * u j * (cbd1OfBoolPair (ω j) : ℝ) : ℝ) : ℂ) *
              Complex.I)).re =
        (((4 : ℂ) ^ N)⁻¹ * ∑ ω : Fin N → Bool × Bool,
          ∏ j : Fin N, Complex.exp
            (((Real.sqrt (2 * t) * g * u j * (cbd1OfBoolPair (ω j) : ℝ) : ℝ) : ℂ) *
              Complex.I)).re := by
    have hmul := Complex.re_ofReal_mul (((4 : ℝ) ^ N)⁻¹)
      (∑ ω : Fin N → Bool × Bool, ∏ j : Fin N,
        Complex.exp (((Real.sqrt (2 * t) * g * u j * (cbd1OfBoolPair (ω j) : ℝ) : ℝ) : ℂ) *
          Complex.I))
    rw [← Complex.re_sum, ← hmul]
    congr 2
    rw [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [hsum_re, ← Fintype.prod_sum fun j (p : Bool × Bool) =>
      Complex.exp (((Real.sqrt (2 * t) * g * u j * (cbd1OfBoolPair p : ℝ) : ℝ) : ℂ) *
        Complex.I)]
  have hinv_pow : ((4 : ℂ) ^ N)⁻¹ = ∏ _j : Fin N, (4 : ℂ)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  rw [hinv_pow, ← Finset.prod_mul_distrib]
  simp_rw [jl_row_mgf_coord_char ht g, ← Complex.ofReal_prod, Complex.ofReal_re]

/-- **Exact row Laplace transform**: for any `u : Fin N → ℝ` and `t ≥ 0`,
`E_{π ~ jlRowPMF N}[exp (-t * ⟨π, u⟩²)] = E_g[∏ j, cos²(√(t/2) * g * u j)]`. -/
theorem jl_row_mgf_eq_gaussian_prod_cos_sq {N : ℕ} (u : Fin N → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ π, Real.exp (-t * (∑ j : Fin N, (π j : ℝ) * u j) ^ 2) ∂(jlRowPMF N).toMeasure =
      ∫ g, (∏ j : Fin N, Real.cos (Real.sqrt (t / 2) * g * u j) ^ 2) ∂(gaussianReal 0 1) := by
  rw [jlRowPMF_integral_eq _ (integrable_exp_neg_mul_sq_jlRow u ht)]
  have hstep (ω : Fin N → Bool × Bool) :
      Real.exp (-t * (∑ j : Fin N, (cbd1OfBoolPair (ω j) : ℝ) * u j) ^ 2) =
        ∫ g, Real.cos (Real.sqrt (2 * t) * (∑ j, (cbd1OfBoolPair (ω j) : ℝ) * u j) * g)
          ∂(gaussianReal 0 1) := by
    have h := exp_neg_sq_eq_gaussian_cos
      (Real.sqrt (2 * t) * ∑ j, (cbd1OfBoolPair (ω j) : ℝ) * u j)
    have hsq : -((Real.sqrt (2 * t) * ∑ j, (cbd1OfBoolPair (ω j) : ℝ) * u j) ^ 2) / 2 =
        -t * (∑ j, (cbd1OfBoolPair (ω j) : ℝ) * u j) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      ring
    rwa [hsq] at h
  simp_rw [hstep]
  have hint_cos (ω : Fin N → Bool × Bool) :
      Integrable
        (fun g => Real.cos (Real.sqrt (2 * t) * (∑ j, (cbd1OfBoolPair (ω j) : ℝ) * u j) * g))
        (gaussianReal 0 1) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun g => by
      simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one _)
  rw [← integral_finsetSum Finset.univ (fun ω _ => hint_cos ω), ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun g => jl_row_mgf_integrand_eq u ht g)

/-! ### 2. Case 2 — Worst-Case Row MGF and Exact Integer JL Lower-Tail -/

/-- Elementary trigonometric Gaussian bound: `cos x ^ 2 ≤ exp (-(x ^ 2))` for `|x| ≤ π / 2`. -/
theorem cos_sq_le_exp_neg_sq {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    Real.cos x ^ 2 ≤ Real.exp (-(x ^ 2)) := by
  suffices hpos : ∀ y : ℝ, 0 ≤ y → y ≤ Real.pi / 2 → Real.cos y ^ 2 ≤ Real.exp (-(y ^ 2)) by
    simpa only [Real.cos_abs, sq_abs] using hpos |x| (abs_nonneg x) hx
  intro y hy0 hypi
  let g : ℝ → ℝ := fun s => Real.sin s - s * Real.cos s
  have hdg (s : ℝ) : HasDerivAt g (s * Real.sin s) s := by
    refine ((Real.hasDerivAt_sin s).sub
      ((hasDerivAt_id' s).mul (Real.hasDerivAt_cos s))).congr_deriv ?_
    ring
  have hg_mono : MonotoneOn g (Set.Icc 0 (Real.pi / 2)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (Real.pi / 2))
      (fun s _ => (hdg s).continuousAt.continuousWithinAt) (fun s _ => (hdg s).hasDerivWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        exact mul_nonneg hs.1.le
          (Real.sin_nonneg_of_nonneg_of_le_pi hs.1.le (by linarith [hs.2, Real.pi_pos])))
  let h : ℝ → ℝ := fun s => Real.cos s * Real.exp (s ^ 2 / 2)
  have hdh (s : ℝ) : HasDerivAt h ((s * Real.cos s - Real.sin s) * Real.exp (s ^ 2 / 2)) s := by
    refine ((Real.hasDerivAt_cos s).mul (((hasDerivAt_pow 2 s).div_const 2).exp)).congr_deriv ?_
    ring
  have hh_anti : AntitoneOn h (Set.Icc 0 (Real.pi / 2)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 (Real.pi / 2))
      (fun s _ => (hdh s).continuousAt.continuousWithinAt) (fun s _ => (hdh s).hasDerivWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        have hgs : 0 ≤ g s := by
          have hle := hg_mono ⟨le_rfl, Real.pi_div_two_pos.le⟩ ⟨hs.1.le, hs.2.le⟩ hs.1.le
          simpa only [g, Real.sin_zero, zero_mul, sub_zero] using hle
        have hgs' : s * Real.cos s - Real.sin s ≤ 0 := by
          dsimp only [g] at hgs
          linarith
        exact mul_nonpos_of_nonpos_of_nonneg hgs' (Real.exp_pos _).le)
  have hhy : h y ≤ 1 := by
    simpa only [h, Real.cos_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one] using
      hh_anti ⟨le_rfl, Real.pi_div_two_pos.le⟩ ⟨hy0, hypi⟩ hy0
  have hcos_le : Real.cos y ≤ Real.exp (-(y ^ 2) / 2) := by
    rw [show -(y ^ 2) / 2 = -(y ^ 2 / 2) by ring, Real.exp_neg, ← one_div,
      le_div_iff₀ (Real.exp_pos _)]
    exact hhy
  have hcos_nn : 0 ≤ Real.cos y := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hypi⟩
  calc Real.cos y ^ 2 ≤ Real.exp (-(y ^ 2) / 2) ^ 2 := pow_le_pow_left₀ hcos_nn hcos_le 2
    _ = Real.exp (-(y ^ 2)) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring

/-- Standard Gaussian two-sided tail bound: `Pr_{g ~ N(0,1)}[G₀ < |g|] ≤ 2 * exp (-G₀^2 / 2)`
for `0 < G₀`. -/
private theorem gaussianReal_abs_gt_le {G₀ : ℝ} (hG : 0 < G₀) :
    (gaussianReal 0 1).real {g : ℝ | G₀ < |g|} ≤ 2 * Real.exp (-(G₀ ^ 2 / 2)) := by
  have hsub : {g : ℝ | G₀ < |g|} ⊆ {g : ℝ | G₀ ≤ g} ∪ {g : ℝ | g ≤ -G₀} := by
    intro g hg
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hg ⊢
    exact (lt_abs.mp hg).imp le_of_lt fun h => by linarith
  have hge := measure_ge_le_exp_mul_mgf G₀ (μ := gaussianReal 0 1) (t := G₀) hG.le
    (integrable_exp_mul_gaussianReal G₀)
  have hle := measure_le_le_exp_mul_mgf (-G₀) (μ := gaussianReal 0 1) (t := -G₀)
    (neg_nonpos.mpr hG.le) (integrable_exp_mul_gaussianReal (-G₀))
  rw [mgf_fun_id_gaussianReal, ← Real.exp_add,
    show -G₀ * G₀ + (0 * G₀ + ((1 : ℝ≥0) : ℝ) * G₀ ^ 2 / 2) = -(G₀ ^ 2 / 2) by
      push_cast
      ring] at hge
  rw [mgf_fun_id_gaussianReal, ← Real.exp_add,
    show -(-G₀) * (-G₀) + (0 * (-G₀) + ((1 : ℝ≥0) : ℝ) * (-G₀) ^ 2 / 2) = -(G₀ ^ 2 / 2) by
      push_cast
      ring] at hle
  calc (gaussianReal 0 1).real {g : ℝ | G₀ < |g|}
      ≤ (gaussianReal 0 1).real ({g : ℝ | G₀ ≤ g} ∪ {g : ℝ | g ≤ -G₀}) := measureReal_mono hsub
    _ ≤ (gaussianReal 0 1).real {g : ℝ | G₀ ≤ g} + (gaussianReal 0 1).real {g : ℝ | g ≤ -G₀} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(G₀ ^ 2 / 2)) := by linarith

/-- Exact Gaussian expectation of a single `cos²(√(t/2) * g * w)` factor for `t ≥ 0`. -/
private theorem integral_cos_sq_gaussianReal {t : ℝ} (ht : 0 ≤ t) (w : ℝ) :
    ∫ g, Real.cos (Real.sqrt (t / 2) * g * w) ^ 2 ∂(gaussianReal 0 1) =
      1 / 2 + (1 / 2) * Real.exp (-t * w ^ 2) := by
  have hcos_eq (g : ℝ) :
      Real.cos (Real.sqrt (t / 2) * g * w) ^ 2 =
        1 / 2 + (1 / 2) * Real.cos (Real.sqrt (2 * t) * w * g) := by
    have h2 : 2 * (Real.sqrt (t / 2) * g * w) = Real.sqrt (2 * t) * w * g := by
      rw [← two_mul_sqrt_half ht]
      ring
    have hcos2 := Real.cos_two_mul (Real.sqrt (t / 2) * g * w)
    rw [h2] at hcos2
    linarith
  have hint_c : Integrable (fun g => Real.cos (Real.sqrt (2 * t) * w * g)) (gaussianReal 0 1) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun g => by
      simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one _)
  simp_rw [hcos_eq]
  rw [integral_add (integrable_const _) (hint_c.const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    ← exp_neg_sq_eq_gaussian_cos]
  have hsq : -((Real.sqrt (2 * t) * w) ^ 2) / 2 = -t * w ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    ring
  rw [hsq]

/-- **Case A Worst-Case Row MGF Bound**: when some coordinate satisfies `δ ≤ |u j*|`,
`E[exp (-tA ⟨π, u⟩²)] ≤ 1/2 + (1/2) exp (-tA δ²)`. -/
theorem jl_row_mgf_le_of_exists_ge {N : ℕ} {δ tA : ℝ} (htA : 0 ≤ tA) (u : Fin N → ℝ)
    (h_large : ∃ j_star : Fin N, δ ≤ |u j_star|) (hδ : 0 ≤ δ) :
    ∫ π, Real.exp (-tA * (∑ j, (π j : ℝ) * u j) ^ 2) ∂(jlRowPMF N).toMeasure ≤
      1 / 2 + (1 / 2) * Real.exp (-tA * δ ^ 2) := by
  obtain ⟨j_star, hj_star⟩ := h_large
  rw [jl_row_mgf_eq_gaussian_prod_cos_sq u htA]
  have hprod_le (g : ℝ) :
      (∏ j : Fin N, Real.cos (Real.sqrt (tA / 2) * g * u j) ^ 2) ≤
        Real.cos (Real.sqrt (tA / 2) * g * u j_star) ^ 2 := by
    simpa only [Finset.prod_singleton] using Finset.prod_le_prod_of_subset_of_le_one₀
      (f := fun j : Fin N => Real.cos (Real.sqrt (tA / 2) * g * u j) ^ 2)
      (Finset.subset_univ {j_star}) (fun _ _ => sq_nonneg _)
      (fun j _ _ => Real.cos_sq_le_one _)
  have hint_lhs : Integrable
      (fun g => ∏ j : Fin N, Real.cos (Real.sqrt (tA / 2) * g * u j) ^ 2) (gaussianReal 0 1) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun g => by
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _)]
      exact Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) fun j _ => Real.cos_sq_le_one _)
  have hint_rhs : Integrable
      (fun g => Real.cos (Real.sqrt (tA / 2) * g * u j_star) ^ 2) (gaussianReal 0 1) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun g => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact Real.cos_sq_le_one _)
  calc ∫ g, (∏ j : Fin N, Real.cos (Real.sqrt (tA / 2) * g * u j) ^ 2) ∂(gaussianReal 0 1)
      ≤ ∫ g, Real.cos (Real.sqrt (tA / 2) * g * u j_star) ^ 2 ∂(gaussianReal 0 1) :=
        integral_mono hint_lhs hint_rhs hprod_le
    _ = 1 / 2 + (1 / 2) * Real.exp (-tA * u j_star ^ 2) :=
        integral_cos_sq_gaussianReal htA (u j_star)
    _ ≤ 1 / 2 + (1 / 2) * Real.exp (-tA * δ ^ 2) := by
        have hsq : δ ^ 2 ≤ u j_star ^ 2 := by
          simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (u j_star)]) hj_star
        have hexp : Real.exp (-tA * u j_star ^ 2) ≤ Real.exp (-tA * δ ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith)
        linarith

/-- Pointwise bound in Case B (`∀ j, |u j| ≤ δ`, `1 ≤ ‖u‖₂²`) inside vs outside `[-G₀, G₀]`. -/
private theorem jl_row_mgf_caseB_pointwise {N : ℕ} {δ tB : ℝ} (hδ : 0 < δ) (htB : 0 < tB)
    (u : Fin N → ℝ) (hu : 1 ≤ ∑ j : Fin N, u j ^ 2) (hall : ∀ j : Fin N, |u j| ≤ δ) (g : ℝ) :
    (∏ j : Fin N, Real.cos (Real.sqrt (tB / 2) * g * u j) ^ 2) ≤
      Real.exp (-(tB / 2) * g ^ 2) +
        (Set.Icc (-(Real.pi / (δ * Real.sqrt (2 * tB))))
          (Real.pi / (δ * Real.sqrt (2 * tB))))ᶜ.indicator (fun _ => (1 : ℝ)) g := by
  let G₀ : ℝ := Real.pi / (δ * Real.sqrt (2 * tB))
  have hG₀ : 0 < G₀ := by positivity
  let S : Set ℝ := Set.Icc (-G₀) G₀
  by_cases hg : g ∈ S
  · have hg_abs : |g| ≤ G₀ := abs_le.mpr hg
    have hfactor (j : Fin N) :
        Real.cos (Real.sqrt (tB / 2) * g * u j) ^ 2 ≤
          Real.exp (-(tB / 2) * g ^ 2 * u j ^ 2) := by
      have harg : |Real.sqrt (tB / 2) * g * u j| ≤ Real.pi / 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have h1 : Real.sqrt (tB / 2) * |g| * |u j| ≤ Real.sqrt (tB / 2) * G₀ * δ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hg_abs (Real.sqrt_nonneg _))
            (hall j) (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hG₀.le)
        have h2 : Real.sqrt (tB / 2) * G₀ * δ = Real.pi / 2 := by
          dsimp only [G₀]
          rw [← two_mul_sqrt_half htB.le]
          have hspos : 0 < Real.sqrt (tB / 2) := Real.sqrt_pos.mpr (by linarith)
          field_simp
        exact h1.trans_eq h2
      refine (cos_sq_le_exp_neg_sq harg).trans_eq (congrArg Real.exp ?_)
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
      ring
    have hprod :
        (∏ j : Fin N, Real.cos (Real.sqrt (tB / 2) * g * u j) ^ 2) ≤
          Real.exp (-(tB / 2) * g ^ 2) := by
      calc ∏ j : Fin N, Real.cos (Real.sqrt (tB / 2) * g * u j) ^ 2
          ≤ ∏ j : Fin N, Real.exp (-(tB / 2) * g ^ 2 * u j ^ 2) :=
            Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun j _ => hfactor j
        _ = Real.exp (∑ j : Fin N, -(tB / 2) * g ^ 2 * u j ^ 2) := by rw [Real.exp_sum]
        _ ≤ Real.exp (-(tB / 2) * g ^ 2) := by
            rw [← Finset.mul_sum]
            exact Real.exp_le_exp.mpr <| by
              simpa only [mul_one] using mul_le_mul_of_nonpos_left hu (by nlinarith [sq_nonneg g])
    exact hprod.trans (le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
  · have hprod1 : (∏ j : Fin N, Real.cos (Real.sqrt (tB / 2) * g * u j) ^ 2) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) fun _ _ => Real.cos_sq_le_one _
    rw [Set.indicator_of_mem (show g ∈ Sᶜ from hg)]
    linarith [Real.exp_pos (-(tB / 2) * g ^ 2)]

/-- **Case B Worst-Case Row MGF Bound**: when `1 ≤ ∑ j, u j ^ 2` and all coordinates satisfy
`|u j| ≤ δ`, `E[exp (-tB ⟨π, u⟩²)] ≤ (√(1 + tB))⁻¹ + 2 exp (-π² / (4 δ² tB))`. -/
theorem jl_row_mgf_le_of_forall_le {N : ℕ} {δ tB : ℝ} (hδ : 0 < δ) (htB : 0 < tB)
    (u : Fin N → ℝ) (hu : 1 ≤ ∑ j : Fin N, u j ^ 2) (hall : ∀ j : Fin N, |u j| ≤ δ) :
    ∫ π, Real.exp (-tB * (∑ j, (π j : ℝ) * u j) ^ 2) ∂(jlRowPMF N).toMeasure ≤
      (Real.sqrt (1 + tB))⁻¹ + 2 * Real.exp (-(Real.pi ^ 2) / (4 * δ ^ 2 * tB)) := by
  rw [jl_row_mgf_eq_gaussian_prod_cos_sq u htB.le]
  let G₀ : ℝ := Real.pi / (δ * Real.sqrt (2 * tB))
  have hG₀ : 0 < G₀ := by positivity
  let S : Set ℝ := Set.Icc (-G₀) G₀
  have hc : -(tB / 2) * ((1 : ℝ≥0) : ℝ) < 1 / 2 := by
    rw [NNReal.coe_one, mul_one]
    linarith
  have hint_lhs : Integrable
      (fun g => ∏ j : Fin N, Real.cos (Real.sqrt (tB / 2) * g * u j) ^ 2) (gaussianReal 0 1) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun g => by
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _)]
      exact Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) fun _ _ => Real.cos_sq_le_one _)
  have hint_exp : Integrable (fun g => Real.exp (-(tB / 2) * g ^ 2)) (gaussianReal 0 1) :=
    integrable_exp_mul_sq_gaussianReal hc
  have hint_ind : Integrable (Sᶜ.indicator (fun _ => (1 : ℝ))) (gaussianReal 0 1) :=
    (integrableOn_const (C := (1 : ℝ))).integrable_indicator measurableSet_Icc.compl
  have htail : ∫ g, Sᶜ.indicator (fun _ => (1 : ℝ)) g ∂(gaussianReal 0 1) ≤
      2 * Real.exp (-(Real.pi ^ 2) / (4 * δ ^ 2 * tB)) := by
    rw [integral_indicator measurableSet_Icc.compl, setIntegral_const, smul_eq_mul, mul_one]
    have hSc : Sᶜ = {g : ℝ | G₀ < |g|} := Set.ext fun g => by
      simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_ofPred_eq, S, ← abs_le, not_le]
    have hG_sq : G₀ ^ 2 / 2 = Real.pi ^ 2 / (4 * δ ^ 2 * tB) := by
      dsimp only [G₀]
      rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]
      ring
    rw [hSc]
    simpa only [hG_sq, neg_div] using gaussianReal_abs_gt_le hG₀
  calc ∫ g, (∏ j : Fin N, Real.cos (Real.sqrt (tB / 2) * g * u j) ^ 2) ∂(gaussianReal 0 1)
      ≤ ∫ g, (Real.exp (-(tB / 2) * g ^ 2) + Sᶜ.indicator (fun _ => (1 : ℝ)) g)
          ∂(gaussianReal 0 1) :=
        integral_mono hint_lhs (hint_exp.add hint_ind) (jl_row_mgf_caseB_pointwise hδ htB u hu hall)
    _ = ∫ g, Real.exp (-(tB / 2) * g ^ 2) ∂(gaussianReal 0 1) +
          ∫ g, Sᶜ.indicator (fun _ => (1 : ℝ)) g ∂(gaussianReal 0 1) :=
        integral_add hint_exp hint_ind
    _ ≤ (Real.sqrt (1 + tB))⁻¹ + 2 * Real.exp (-(Real.pi ^ 2) / (4 * δ ^ 2 * tB)) := by
        rw [integral_exp_mul_sq_gaussianReal hc, NNReal.coe_one, mul_one,
          show (1 : ℝ) - 2 * -(tB / 2) = 1 + tB by ring]
        linarith

/-- Per-row worst-case Hubbard–Stratonovich Chernoff base factor `ρ_HS(γ, δ, tA, tB)` combining
the `‖u‖_∞ ≥ δ` and `‖u‖_∞ < δ` regimes. -/
@[expose] noncomputable def rhoHS (γ δ tA tB : ℝ) : ℝ :=
  max
    (Real.exp (tA / (2 * γ ^ 2)) * (1 / 2 + (1 / 2) * Real.exp (-tA * δ ^ 2)))
    (Real.exp (tB / (2 * γ ^ 2)) *
      ((Real.sqrt (1 + tB))⁻¹ + 2 * Real.exp (-(Real.pi ^ 2) / (4 * δ ^ 2 * tB))))

/-- Pointwise exponential Markov inequality inside `jl_integer_markov_bound`. -/
private theorem jl_integer_markov_pointwise {m N : ℕ} {γ B_target B_p norm2 t : ℝ}
    (hγ : 0 < γ) (ht : 0 < t) (s : Fin N → ℤ)
    (hs : B_target ^ 2 ≤ ∑ j : Fin N, (s j : ℝ) ^ 2)
    (hnorm2_pos : 0 < norm2) (hnorm2_sq : norm2 ^ 2 = ∑ j : Fin N, (s j : ℝ) ^ 2)
    (hBp_sq : B_p ^ 2 = (m : ℝ) / (2 * γ ^ 2) * B_target ^ 2)
    (Ω : Fin m → Fin N → Bool × Bool) :
    (if (fun Ω' i j => cbd1OfBoolPair (Ω' i j)) Ω ∈
        {M : Fin m → Fin N → ℤ | ∑ i : Fin m, (∑ j : Fin N, (M i j : ℝ) * (s j : ℝ)) ^ 2 ≤ B_p ^ 2}
      then (1 : ℝ) else 0) ≤
      Real.exp (t * (m : ℝ) / (2 * γ ^ 2)) *
        ∏ i : Fin m,
          Real.exp (-t * (∑ j, (cbd1OfBoolPair (Ω i j) : ℝ) * ((s j : ℝ) / norm2)) ^ 2) := by
  classical
  let E : Set (Fin m → Fin N → Bool × Bool) :=
    (fun Ω' i j => cbd1OfBoolPair (Ω' i j)) ⁻¹'
      {M | ∑ i : Fin m, (∑ j : Fin N, (M i j : ℝ) * (s j : ℝ)) ^ 2 ≤ B_p ^ 2}
  change (if Ω ∈ E then (1 : ℝ) else 0) ≤ _
  by_cases hΩ : Ω ∈ E
  · simp only [hΩ, ↓reduceIte]
    have hineq :
        ∑ i : Fin m, (∑ j, (cbd1OfBoolPair (Ω i j) : ℝ) * (s j : ℝ)) ^ 2 ≤ B_p ^ 2 := by
      simpa only [E, Set.mem_preimage, Set.mem_ofPred_eq] using hΩ
    have hnormSq : 0 < ∑ j : Fin N, (s j : ℝ) ^ 2 := hnorm2_sq ▸ sq_pos_of_pos hnorm2_pos
    have hscale :
        ∑ i : Fin m, (∑ j, (cbd1OfBoolPair (Ω i j) : ℝ) * (s j : ℝ)) ^ 2 =
          (∑ j : Fin N, (s j : ℝ) ^ 2) *
            ∑ i : Fin m, (∑ j, (cbd1OfBoolPair (Ω i j) : ℝ) * ((s j : ℝ) / norm2)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs_u : ∑ j, (cbd1OfBoolPair (Ω i j) : ℝ) * (s j : ℝ) =
          norm2 * ∑ j, (cbd1OfBoolPair (Ω i j) : ℝ) * ((s j : ℝ) / norm2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp
      rw [hs_u, mul_pow, hnorm2_sq]
    rw [hscale, hBp_sq] at hineq
    have hle_b :
        (∑ j : Fin N, (s j : ℝ) ^ 2) *
            ∑ i : Fin m, (∑ j, (cbd1OfBoolPair (Ω i j) : ℝ) * ((s j : ℝ) / norm2)) ^ 2 ≤
          (∑ j : Fin N, (s j : ℝ) ^ 2) * ((m : ℝ) / (2 * γ ^ 2)) :=
      hineq.trans ((mul_le_mul_of_nonneg_left hs
        (by positivity : (0 : ℝ) ≤ (m : ℝ) / (2 * γ ^ 2))).trans_eq (mul_comm _ _))
    have hu_sum := le_of_mul_le_mul_left hle_b hnormSq
    rw [← Real.exp_sum, ← Real.exp_add, Real.one_le_exp_iff]
    have hmul := mul_le_mul_of_nonneg_left hu_sum ht.le
    rw [← Finset.mul_sum]
    linarith [show t * (m : ℝ) / (2 * γ ^ 2) = t * ((m : ℝ) / (2 * γ ^ 2)) by ring]
  · simp only [hΩ, ↓reduceIte]
    positivity

/-- Product Chernoff Markov step factorized across `m` independent rows of `jlMatrixPMF m N`. -/
private theorem jl_integer_markov_bound {m N : ℕ} {γ B_target : ℝ} (hγ : 0 < γ) (hB : 0 < B_target)
    (s : Fin N → ℤ) (hs : B_target ^ 2 ≤ ∑ j : Fin N, (s j : ℝ) ^ 2)
    (t : ℝ) (ht : 0 < t) :
    let B_p := Real.sqrt (m / 2) * B_target / γ
    let norm2 := Real.sqrt (∑ j : Fin N, (s j : ℝ) ^ 2)
    let u : Fin N → ℝ := fun j => (s j : ℝ) / norm2
    ((jlMatrixPMF m N).toOuterMeasure
      {M | ∑ i : Fin m, (∑ j : Fin N, (M i j : ℝ) * (s j : ℝ)) ^ 2 ≤ B_p ^ 2}).toReal ≤
      (Real.exp (t / (2 * γ ^ 2)) *
        ∫ π, Real.exp (-t * (∑ j, (π j : ℝ) * u j) ^ 2) ∂(jlRowPMF N).toMeasure) ^ m := by
  intro B_p norm2 u
  have hnormSq : 0 < ∑ j : Fin N, (s j : ℝ) ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hB) hs
  have hnorm2_pos : 0 < norm2 := Real.sqrt_pos.mpr hnormSq
  have hnorm2_sq : norm2 ^ 2 = ∑ j : Fin N, (s j : ℝ) ^ 2 := Real.sq_sqrt hnormSq.le
  have hBp_sq : B_p ^ 2 = (m : ℝ) / (2 * γ ^ 2) * B_target ^ 2 := by
    dsimp only [B_p]
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  classical
  rw [jlMatrixPMF, PMF.toOuterMeasure_map_apply,
    Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  let E : Set (Fin m → Fin N → Bool × Bool) :=
    (fun Ω i j => cbd1OfBoolPair (Ω i j)) ⁻¹'
      {M | ∑ i : Fin m, (∑ j : Fin N, (M i j : ℝ) * (s j : ℝ)) ^ 2 ≤ B_p ^ 2}
  let Umat := uniformOfFintype (Fin m → Fin N → Bool × Bool)
  have hsum_le :
      ∑ Ω : Fin m → Fin N → Bool × Bool, (Umat Ω).toReal * (if Ω ∈ E then (1 : ℝ) else 0) ≤
        Real.exp (t * (m : ℝ) / (2 * γ ^ 2)) *
          ∑ Ω : Fin m → Fin N → Bool × Bool,
            (Umat Ω).toReal * ∏ i : Fin m,
              Real.exp (-t * (∑ j, (cbd1OfBoolPair (Ω i j) : ℝ) * u j) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun Ω _ => ?_
    have hpt := jl_integer_markov_pointwise hγ ht s hs hnorm2_pos hnorm2_sq hBp_sq Ω
    dsimp only [E, u]
    exact (mul_le_mul_of_nonneg_left hpt ENNReal.toReal_nonneg).trans_eq (by ring)
  have hfactor :
      ∑ Ω : Fin m → Fin N → Bool × Bool,
          (Umat Ω).toReal * ∏ i : Fin m,
            Real.exp (-t * (∑ j, (cbd1OfBoolPair (Ω i j) : ℝ) * u j) ^ 2) =
        (∫ π, Real.exp (-t * (∑ j, (π j : ℝ) * u j) ^ 2) ∂(jlRowPMF N).toMeasure) ^ m := by
    rw [jlRowPMF_integral_eq _ (integrable_exp_neg_mul_sq_jlRow u ht.le)]
    have hU_apply (Ω : Fin m → Fin N → Bool × Bool) : (Umat Ω).toReal = ((4 : ℝ) ^ N)⁻¹ ^ m := by
      simp only [Umat, uniformOfFintype_apply, Fintype.card_fun, Fintype.card_prod,
        Fintype.card_bool, Fintype.card_fin]
      rw [show (2 * 2 : ℕ) = 4 by norm_num, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
    simp_rw [hU_apply, ← Finset.mul_sum]
    rw [← Fintype.prod_sum fun (_ : Fin m) (ω : Fin N → Bool × Bool) =>
        Real.exp (-t * (∑ j, (cbd1OfBoolPair (ω j) : ℝ) * u j) ^ 2),
      Finset.prod_const, Finset.card_fin, mul_pow]
  have hexp_pow : Real.exp (t * (m : ℝ) / (2 * γ ^ 2)) = (Real.exp (t / (2 * γ ^ 2))) ^ m := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  exact hsum_le.trans_eq (by rw [hfactor, hexp_pow, mul_pow])

/-- **Case 2 (Exact Integer Worst-Case JL Lower-Tail)**:
For every `s : Fin N → ℤ` with `B_target ^ 2 ≤ ∑ j, (s j : ℝ) ^ 2` (`B_target > 0`) and
`B_p = √(m / 2) * B_target / γ`:
`Pr_M[ ∑ i, ⟨m_i, s⟩^2 ≤ B_p^2 ] ≤ rhoHS γ δ tA tB ^ m`. -/
theorem jl_integer_worst_case_lower_tail {m N : ℕ} {γ δ tA tB B_target : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (htA : 0 < tA) (htB : 0 < tB) (hB : 0 < B_target)
    (s : Fin N → ℤ) (hs : B_target ^ 2 ≤ ∑ j : Fin N, (s j : ℝ) ^ 2) :
    let B_p := Real.sqrt (m / 2) * B_target / γ
    ((jlMatrixPMF m N).toOuterMeasure
      {M | ∑ i : Fin m, (∑ j : Fin N, (M i j : ℝ) * (s j : ℝ)) ^ 2 ≤ B_p ^ 2}).toReal ≤
      rhoHS γ δ tA tB ^ m := by
  intro B_p
  set normSq : ℝ := ∑ j : Fin N, (s j : ℝ) ^ 2
  have hnormSq : 0 < normSq := lt_of_lt_of_le (sq_pos_of_pos hB) hs
  set norm2 : ℝ := Real.sqrt normSq
  have hnorm2_sq : norm2 ^ 2 = normSq := Real.sq_sqrt hnormSq.le
  let u : Fin N → ℝ := fun j => (s j : ℝ) / norm2
  have hu : ∑ j : Fin N, u j ^ 2 = 1 := by
    simp only [u, div_pow, ← Finset.sum_div, hnorm2_sq]
    exact div_self hnormSq.ne'
  by_cases h_large : ∃ j_star : Fin N, δ ≤ |u j_star|
  · refine (jl_integer_markov_bound hγ hB s hs tA htA).trans ?_
    refine pow_le_pow_left₀ (by positivity) ?_ m
    exact (mul_le_mul_of_nonneg_left (jl_row_mgf_le_of_exists_ge htA.le u h_large hδ.le)
      (Real.exp_pos _).le).trans (le_max_left _ _)
  · push Not at h_large
    refine (jl_integer_markov_bound hγ hB s hs tB htB).trans ?_
    refine pow_le_pow_left₀ (by positivity) ?_ m
    exact (mul_le_mul_of_nonneg_left
      (jl_row_mgf_le_of_forall_le hδ htB u hu.ge fun j => (h_large j).le)
      (Real.exp_pos _).le).trans (le_max_right _ _)

/-! ### 3. Headline Worst-Case Modular JL Theorem and `m = 512, γ = 5/2` Instantiation -/

/-- **Headline Worst-Case Modular JL Lower-Tail Theorem**:
For every centered vector `s : Fin N → ℤ` (`∀ j, 2 * |s j| ≤ q`) with `‖s‖₂ ≥ B_target`,
if `4 * N * B₀ < q` and `B_p^2 ≤ (k + 1) * B₀^2` (where `B_p = √(m / 2) * B_target / γ`), then
`Pr_M[ ∑ i, ((∑ j, M i j * s j : ℤ) : ZMod q).valMinAbs ^ 2 ≤ B_p^2 ]` is at most
`max ((∑ j ∈ range (k + 1), C(m, j)) / 2^m) (rhoHS γ δ tA tB ^ m)`. -/
theorem modular_jl_lower_tail_all_centered {q m N k B₀ : ℕ} {γ δ tA tB B_target : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (htA : 0 < tA) (htB : 0 < tB) (hB : 0 < B_target)
    (hnowrap : 4 * N * B₀ < q)
    (hBp : (Real.sqrt (m / 2) * B_target / γ) ^ 2 ≤ ((k : ℝ) + 1) * (B₀ : ℝ) ^ 2)
    (s : Fin N → ℤ) (hs_center : ∀ j, 2 * |s j| ≤ (q : ℤ))
    (hs_norm : B_target ^ 2 ≤ ∑ j : Fin N, (s j : ℝ) ^ 2) :
    let B_p := Real.sqrt (m / 2) * B_target / γ
    ((jlMatrixPMF m N).toOuterMeasure
      {M | ∑ i : Fin m, (((∑ j, M i j * s j : ℤ) : ZMod q).valMinAbs : ℝ) ^ 2 ≤ B_p ^ 2}).toReal ≤
      max ((∑ j ∈ Finset.range (k + 1), (Nat.choose m j : ℝ)) / (2 : ℝ) ^ m)
        (rhoHS γ δ tA tB ^ m) := by
  intro B_p
  by_cases h_inf : ∃ j_star : Fin N, 2 * (B₀ : ℤ) < |s j_star|
  · obtain ⟨j_star, hj⟩ := h_inf
    exact (jl_modular_large_coord_tail s ⟨j_star, hj, hs_center j_star⟩ hBp).trans (le_max_left _ _)
  · push Not at h_inf
    have hcase2 := jl_integer_worst_case_lower_tail (m := m) hγ hδ htA htB hB s hs_norm
    change ((jlMatrixPMF m N).toOuterMeasure _).toReal ≤ _ at hcase2
    rw [jlMatrixPMF, PMF.toOuterMeasure_map_apply] at hcase2 ⊢
    refine le_trans ?_ (hcase2.trans (le_max_right _ _))
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono fun Ω hΩ => ?_)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hΩ ⊢
    refine hΩ.trans_eq' (Finset.sum_congr rfl fun i _ => ?_)
    rw [jl_no_wraparound_of_linf h_inf (fun j => abs_cbd1OfBoolPair_le_one (Ω i j)) hnowrap]
    push_cast
    rfl

/-- Shared helper converting a positive rational lower bound `Real.expLower` into an upper bound on
`Real.exp (-x)`. -/
private theorem exp_neg_le_inv_expLower {N : ℕ} {q : ℚ} {x : ℝ}
    (hq : 0 ≤ q) (hpos : (0 : ℚ) < Real.expLower N q) (hx : (q : ℝ) ≤ x) :
    Real.exp (-x) ≤ ((Real.expLower N q : ℝ))⁻¹ := by
  have hlo := Real.expLower_le_exp N hq
  have hposR : (0 : ℝ) < (Real.expLower N q : ℝ) := by exact_mod_cast hpos
  have hinv := inv_anti₀ hposR hlo
  rw [← Real.exp_neg] at hinv
  exact (Real.exp_le_exp.mpr (neg_le_neg hx)).trans hinv

/-- Fast `O(k)` Pascal-ratio accumulator returning `(∑_{j ≤ k} C(m, j), C(m, k))`. -/
private def binomPartial (m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 =>
    let (s, c) := binomPartial m k
    let c' := c * (m - k) / (k + 1)
    (s + c', c')

private theorem binomPartial_eq (m k : ℕ) :
    (binomPartial m k).1 = ∑ j ∈ Finset.range (k + 1), Nat.choose m j ∧
      (binomPartial m k).2 = Nat.choose m k := by
  induction k with
  | zero =>
    simp only [binomPartial, zero_add, Finset.range_one, Finset.sum_singleton,
      Nat.choose_zero_right, and_self]
  | succ k ih =>
    have hc' : (binomPartial m k).2 * (m - k) / (k + 1) = Nat.choose m (k + 1) := by
      rw [ih.2, ← Nat.choose_succ_right_eq m k]
      exact Nat.mul_div_cancel _ (Nat.succ_pos k)
    refine ⟨?_, hc'⟩
    dsimp only [binomPartial]
    rw [Finset.sum_range_succ _ (k + 1), ← ih.1, ← hc']

/-- Shared helper turning a 1-step `Real.expTaylorUpper` bound into `Real.exp x ≤ q_hi`. -/
private theorem exp_le_expTaylorUpper_one {N : ℕ} {q : ℚ} {x : ℝ}
    (hN : 1 ≤ N) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hx : x = (q : ℝ)) :
    Real.exp x ≤ (Real.expTaylorUpper N 1 q : ℝ) := by
  simpa only [hx, Nat.cast_one, one_mul] using
    Real.exp_le_expTaylorUpper (N := N) hN 1 (y := q) hq0 hq1

/-- Explicit kernel-verified bound `rhoHS (5/2) (71/100) (33/10) (11/10) ≤ 39 / 50`. -/
private theorem rhoHS_5_2_le :
    rhoHS (5 / 2 : ℝ) (71 / 100 : ℝ) (33 / 10 : ℝ) (11 / 10 : ℝ) ≤ (39 / 50 : ℝ) := by
  refine max_le ?_ ?_
  · have hexp1 := exp_le_expTaylorUpper_one (N := 6) (q := 33 / 125) (by norm_num) (by norm_num)
      (by norm_num) (show (33 / 10 : ℝ) / (2 * (5 / 2 : ℝ) ^ 2) = ((33 / 125 : ℚ) : ℝ) by norm_num)
    have hexp2 : Real.exp (-(33 / 10 : ℝ) * (71 / 100 : ℝ) ^ 2) ≤
        ((Real.expLower 10 (166353 / 100000 : ℚ) : ℝ))⁻¹ := by
      simpa only [show -(33 / 10 : ℝ) * (71 / 100 : ℝ) ^ 2 = -((166353 / 100000 : ℚ) : ℝ) by
        norm_num] using exp_neg_le_inv_expLower (N := 10) (q := 166353 / 100000)
          (by norm_num) (by norm_num [Real.expLower]) le_rfl
    have hmul := mul_le_mul hexp1 (show 1 / 2 + (1 / 2) * Real.exp (-(33 / 10 : ℝ) *
        (71 / 100 : ℝ) ^ 2) ≤ 1 / 2 + (1 / 2) * ((Real.expLower 10 (166353 / 100000 : ℚ) : ℝ))⁻¹
        by gcongr) (by positivity)
      (by exact_mod_cast (show (0 : ℚ) ≤ Real.expTaylorUpper 6 1 (33 / 125 : ℚ) by
        norm_num [Real.expTaylorUpper, Real.expLower]))
    exact hmul.trans (by norm_num [Real.expTaylorUpper, Real.expLower])
  · have hexp1 := exp_le_expTaylorUpper_one (N := 5) (q := 11 / 125) (by norm_num) (by norm_num)
      (by norm_num) (show (11 / 10 : ℝ) / (2 * (5 / 2 : ℝ) ^ 2) = ((11 / 125 : ℚ) : ℝ) by norm_num)
    have hsqrt : (Real.sqrt (1 + (11 / 10 : ℝ)))⁻¹ ≤ (1000 / 1449 : ℝ) :=
      (inv_anti₀ (by norm_num)
        (Real.le_sqrt_of_sq_le (x := (1449 / 1000 : ℝ)) (by norm_num))).trans_eq (by norm_num)
    have hpi : ((889 / 200 : ℚ) : ℝ) ≤ Real.pi ^ 2 / (4 * (71 / 100 : ℝ) ^ 2 * (11 / 10 : ℝ)) := by
      have hpi2 : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 :=
        pow_lt_pow_left₀ Real.pi_gt_d2 (by norm_num) (by norm_num)
      exact ((show ((889 / 200 : ℚ) : ℝ) <
        (3.14 : ℝ) ^ 2 / (4 * (71 / 100 : ℝ) ^ 2 * (11 / 10 : ℝ)) by norm_num).trans
        (div_lt_div_of_pos_right hpi2 (by norm_num))).le
    have hexp2 : Real.exp (-(Real.pi ^ 2) / (4 * (71 / 100 : ℝ) ^ 2 * (11 / 10 : ℝ))) ≤
        ((Real.expLower 14 (889 / 200 : ℚ) : ℝ))⁻¹ := by
      rw [neg_div]
      exact exp_neg_le_inv_expLower (N := 14) (q := 889 / 200) (by norm_num)
        (by norm_num [Real.expLower]) hpi
    have hmul := mul_le_mul hexp1
      (add_le_add hsqrt (mul_le_mul_of_nonneg_left hexp2 (a := (2 : ℝ)) (by norm_num)))
      (by positivity)
      (by exact_mod_cast (show (0 : ℚ) ≤ Real.expTaylorUpper 5 1 (11 / 125 : ℚ) by
        norm_num [Real.expTaylorUpper, Real.expLower]))
    exact hmul.trans (by norm_num [Real.expTaylorUpper, Real.expLower])

/-- **Concrete Worst-Case Modular JL Security Corollary (`m = 512, γ = 5/2`)**:
For any modulus `q`, dimension `N`, threshold `B₀` with `4 * N * B₀ < q`, and any centered
vector `s : Fin N → ℤ` with `‖s‖₂ ≥ B_target` (`B_p² ≤ 41 B₀²`), the projection lower-tail
probability is strictly below `2^{-180}`. -/
theorem modular_jl_m512_gamma_5_2_lt {q N B₀ : ℕ} {B_target : ℝ}
    (hB : 0 < B_target) (hnowrap : 4 * N * B₀ < q)
    (hBp : (Real.sqrt (512 / 2 : ℝ) * B_target / (5 / 2 : ℝ)) ^ 2 ≤ 41 * (B₀ : ℝ) ^ 2)
    (s : Fin N → ℤ) (hs_center : ∀ j, 2 * |s j| ≤ (q : ℤ))
    (hs_norm : B_target ^ 2 ≤ ∑ j : Fin N, (s j : ℝ) ^ 2) :
    let B_p := Real.sqrt (512 / 2 : ℝ) * B_target / (5 / 2 : ℝ)
    ((jlMatrixPMF 512 N).toOuterMeasure
      {M | ∑ i : Fin 512, (((∑ j, M i j * s j : ℤ) : ZMod q).valMinAbs : ℝ) ^ 2 ≤
        B_p ^ 2}).toReal < 1 / (2 : ℝ) ^ 180 := by
  intro B_p
  have hBp' : (Real.sqrt ((512 : ℕ) / 2 : ℝ) * B_target / (5 / 2 : ℝ)) ^ 2 ≤
      ((40 : ℕ) + 1 : ℝ) * (B₀ : ℝ) ^ 2 := by
    convert hBp using 2
    norm_num
  have hmain := modular_jl_lower_tail_all_centered (q := q) (m := 512) (N := N) (k := 40) (B₀ := B₀)
    (γ := 5 / 2) (δ := 71 / 100) (tA := 33 / 10) (tB := 11 / 10) (B_target := B_target)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB hnowrap hBp' s hs_center hs_norm
  refine hmain.trans_lt (max_lt ?_ ?_)
  · have hnat : (binomPartial 512 40).1 * ((2 ^ 90) ^ 2) < (2 ^ 128) ^ 4 := by decide
    rw [(binomPartial_eq 512 40).1, show (40 + 1 : ℕ) = 41 by rfl] at hnat
    have hreal : (∑ j ∈ Finset.range 41, (Nat.choose 512 j : ℝ)) * (2 : ℝ) ^ 180 <
        (2 : ℝ) ^ 512 := by
      have hr : ((∑ j ∈ Finset.range 41, Nat.choose 512 j : ℕ) : ℝ) * (((2 ^ 90) ^ 2 : ℕ) : ℝ) <
          (((2 ^ 128) ^ 4 : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sum] at hr
      simpa only [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul] using hr
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    simpa only [one_mul] using hreal
  · have hrho_nonneg : 0 ≤ rhoHS (5 / 2 : ℝ) (71 / 100 : ℝ) (33 / 10 : ℝ) (11 / 10 : ℝ) :=
      le_trans (by positivity) (le_max_left _ _)
    have hpow := pow_le_pow_left₀ hrho_nonneg rhoHS_5_2_le 512
    have hq128 : (39 / 50 : ℝ) ^ 128 < 1 / (2 : ℝ) ^ 45 := by
      have hr : (39 : ℝ) ^ 128 * (2 : ℝ) ^ 45 < (50 : ℝ) ^ 128 := by
        exact_mod_cast (show (39 : ℕ) ^ 128 * 2 ^ 45 < 50 ^ 128 by norm_num)
      rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hq512 : (39 / 50 : ℝ) ^ 512 < 1 / (2 : ℝ) ^ 180 := by
      rw [show (39 / 50 : ℝ) ^ 512 = ((39 / 50 : ℝ) ^ 128) ^ 4 by rw [← pow_mul],
        show (1 / (2 : ℝ) ^ 180) = (1 / (2 : ℝ) ^ 45) ^ 4 by rw [div_pow, one_pow, ← pow_mul]]
      exact pow_lt_pow_left₀ hq128 (by positivity) (by norm_num)
    exact hpow.trans_lt hq512

-- Concrete non-vacuity witness exercising `modular_jl_m512_gamma_5_2_lt` at `N = 1, q = 401`.
private example :
    let B_p := Real.sqrt (512 / 2 : ℝ) * (50 : ℝ) / (5 / 2 : ℝ)
    ((jlMatrixPMF 512 1).toOuterMeasure
      {M | ∑ i : Fin 512, (((∑ j : Fin 1, M i j * (50 : ℤ) : ℤ) : ZMod 401).valMinAbs : ℝ) ^ 2 ≤
        B_p ^ 2}).toReal < 1 / (2 : ℝ) ^ 180 := by
  refine modular_jl_m512_gamma_5_2_lt (q := 401) (N := 1) (B₀ := 100) (B_target := 50)
    (by norm_num) (by decide) ?_ (fun _ => 50) (fun _ => by norm_num) (by norm_num)
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

end Cslib.Probability.ModularJL
