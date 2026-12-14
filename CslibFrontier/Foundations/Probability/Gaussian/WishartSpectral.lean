/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, extreme singular values of Gaussian matrices and Wishart bounds)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.Gaussian.Wishart
import CslibFrontier.Foundations.Probability.Gaussian.Gordon
import CslibFrontier.Foundations.Probability.Gaussian.LipschitzConcentration
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Extreme singular values of Gaussian matrices and Wishart spectral bounds

This file proves the Davidson–Szarek extreme singular value tail bounds for standard Gaussian
matrices (Davidson–Szarek 2001, Theorem II.13,
`ProbabilityTheory.gaussianMatrix_extremeSingular_tail`) and the resulting Loewner-order tail
bounds for Wishart distributions (Anthropic 2026, Paper 4, §2.3, Lemma 2.8(c),
`ProbabilityTheory.wishartLaw_loewner_tail`).

The proof combines:
1. Monotonicity of `√n - E ‖g_n‖` for a standard `n`-dimensional Gaussian vector
   (`ProbabilityTheory.sqrt_sub_integral_norm_stdGaussian_anti`);
2. Gordon's and Sudakov–Fernique's Gaussian comparison theorems
   (`ProbabilityTheory.gordon_comparison`) bounding the expected largest and negative-smallest
   singular values by `√R + √r` and `√r - √R`;
3. Sharp `1`-Lipschitz Gaussian concentration (`ProbabilityTheory.hasSubgaussianMGF_stdGaussian`
   and `ProbabilityTheory.HasSubgaussianMGF.measure_ge_lt`) yielding the exact `exp (-t² / 2)`
   tails.

In Mathlib's standard covariance convention (`wishartLaw R S` for `Z ∼ gaussianRows (Fin R) S`),
both Loewner bounds hold verbatim for `Ω` against `(√R ± √(card ι) ± t)² • S`; substituting
`S = (2 * π)⁻¹ • H` recovers Paper 4 Lemma 2.8(c)'s `(2π) • Ω` against `(√R ± √r ± t)² • H`.

Adapted natively to Mathlib's `ProbabilityTheory.stdGaussian`, `Matrix.PosSemidef`, and
`MatrixOrder` from `anthropics/formal-math` (commit `6bb031d7`, Paper 4, §2.3, Lemma 2.8(c)).

## Main results

* `ProbabilityTheory.integral_norm_sq_stdGaussian`,
  `ProbabilityTheory.integral_norm_stdGaussian_le`,
  `ProbabilityTheory.sqrt_sub_integral_norm_stdGaussian_anti`: second moment, Cauchy–Schwarz
  upper bound, and dimension monotonicity of `√n - E ‖g‖` under `stdGaussian E`.
* `ProbabilityTheory.gaussianMatrix_extremeSingular_tail`: Davidson–Szarek extreme singular value
  tail bounds (`< exp (-t² / 2)` for all `R, r : ℕ` and `0 < t`).
* `ProbabilityTheory.wishartLaw_loewner_tail`: upper and lower Loewner-order tail bounds for
  `wishartLaw R S` (`S.PosSemidef`, Paper 4, §2.3, Lemma 2.8(c)).
-/

public section

namespace ProbabilityTheory

open MeasureTheory Matrix Real Set Module
open scoped MatrixOrder RealInnerProductSpace

section GaussianNormExpectation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Second moment of the Euclidean norm under `stdGaussian E`: `E[‖x‖²] = finrank ℝ E`. -/
theorem integral_norm_sq_stdGaussian :
    ∫ x, ‖x‖ ^ 2 ∂stdGaussian E = finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  have hmp (i : Fin (finrank ℝ E)) :
      MeasurePreserving (fun x : E => ⟪b i, x⟫) (stdGaussian E) (gaussianReal 0 1) :=
    ⟨by fun_prop, stdGaussian_map_inner_unit (b.orthonormal.1 i)⟩
  simp_rw [← b.sum_sq_inner_right]
  rw [integral_finsetSum _ fun i _ => by
    simpa [Function.comp_def] using (hmp i).integrable_comp_of_integrable
      (by simpa using (IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).integrable_sq)]
  have hcoord (i : Fin (finrank ℝ E)) : ∫ x, ⟪b i, x⟫ ^ 2 ∂stdGaussian E = 1 := by
    rw [← integral_sq_gaussianReal, ← (hmp i).map_eq,
      integral_map (hmp i).measurable.aemeasurable (continuous_pow 2).aestronglyMeasurable]
  simp [hcoord]

/-- Cauchy–Schwarz bound on the expected Euclidean norm: `E[‖x‖] ≤ √(finrank ℝ E)`. -/
theorem integral_norm_stdGaussian_le :
    ∫ x, ‖x‖ ∂stdGaussian E ≤ √(finrank ℝ E) := by
  have hmem : MemLp (fun x : E => ‖x‖) 2 (stdGaussian E) := IsGaussian.memLp_two_id.norm
  have hcs := integral_mul_norm_le_Lp_mul_Lq (f := fun x : E => ‖x‖) (g := fun _ : E => (1 : ℝ))
    .two_two (by simpa using hmem) (by simpa using memLp_const (1 : ℝ))
  have h1 : (∫ _ : E, ‖(1 : ℝ)‖ ^ (2 : ℝ) ∂stdGaussian E) ^ (1 / (2 : ℝ)) = 1 := by
    simp [probReal_univ]
  rw [h1, mul_one] at hcs
  simp only [norm_norm, norm_one, mul_one, Real.rpow_two, integral_norm_sq_stdGaussian] at hcs
  rwa [← Real.sqrt_eq_rpow] at hcs

private noncomputable def gaussRadMom (k : ℕ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), y ^ k * exp (-y ^ 2 / 2)

private theorem gaussRadMom_eq (k : ℕ) :
    gaussRadMom k = (1 / 2 : ℝ) ^ (-(k + 1 : ℝ) / 2) * (1 / 2) * Gamma ((k + 1) / 2) := by
  rw [← integral_rpow_mul_exp_neg_mul_rpow two_pos (by linarith [k.cast_nonneg (α := ℝ)])
    one_half_pos, gaussRadMom]
  simp only [rpow_natCast, rpow_two]
  congr! 4
  ring

private theorem gaussRadMom_pos (k : ℕ) : 0 < gaussRadMom k := by
  rw [gaussRadMom_eq]
  positivity

private theorem gaussRadMom_add_two (k : ℕ) : gaussRadMom (k + 2) = (k + 1) * gaussRadMom k := by
  have h1 : (((k + 2 : ℕ) : ℝ) + 1) / 2 = (k + 1) / 2 + 1 := by
    push_cast
    ring
  have h2 : -(((k + 2 : ℕ) : ℝ) + 1) / 2 = -(k + 1) / 2 - 1 := by
    push_cast
    ring
  rw [gaussRadMom_eq, gaussRadMom_eq, h1, Gamma_add_one (by positivity), h2,
    rpow_sub_one (by norm_num)]
  ring

private noncomputable def gaussNormMean (k : ℕ) : ℝ :=
  gaussRadMom (k + 1) / gaussRadMom k

private theorem integral_norm_stdGaussian_eq {k : ℕ} (hk : finrank ℝ E = k + 1) :
    ∫ x, ‖x‖ ∂stdGaussian E = gaussNormMean k := by
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hk
  let c : ℝ := (√(2 * π) ^ finrank ℝ E)⁻¹
  have hdens (f : E → ℝ) : ∫ x, f x ∂stdGaussian E = ∫ x, f x * (c * exp (-‖x‖ ^ 2 / 2)) := by
    rw [stdGaussian_eq_withDensity,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    congr 1
    funext x
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, div_eq_mul_inv]
    ring
  have hmass := (hdens fun _ => 1).trans
    (integral_fun_norm_addHaar volume fun y => 1 * (c * exp (-y ^ 2 / 2)))
  have hmean := (hdens fun x => ‖x‖).trans
    (integral_fun_norm_addHaar volume fun y => y * (c * exp (-y ^ 2 / 2)))
  simp only [hk, Nat.add_sub_cancel, smul_eq_mul, one_mul, mul_left_comm _ c, ← mul_assoc,
    ← pow_succ, integral_const, probReal_univ, nsmul_eq_mul] at hmass hmean
  simp only [mul_assoc c, integral_const_mul] at hmass hmean
  rw [gaussNormMean, eq_div_iff (gaussRadMom_pos k).ne', hmean, gaussRadMom, gaussRadMom]
  linear_combination (-∫ y in Ioi (0 : ℝ), y ^ (k + 1) * exp (-y ^ 2 / 2)) * hmass

private theorem gaussNormMean_mul (m : ℕ) : gaussNormMean m * gaussNormMean (m + 1) = m + 1 := by
  have h1 := (gaussRadMom_pos m).ne'
  have h2 := (gaussRadMom_pos (m + 1)).ne'
  rw [gaussNormMean, gaussNormMean, gaussRadMom_add_two]
  field_simp

private theorem gaussNormMean_sq_le_sharp (k : ℕ) :
    gaussNormMean k ^ 2 ≤ k + 1 / 2 + 0.15 / (k + 1) := by
  have hm_pos (m : ℕ) : 0 < gaussNormMean m := div_pos (gaussRadMom_pos _) (gaussRadMom_pos _)
  have hm_add2 (m : ℕ) : gaussNormMean (m + 2) = (m + 2) / (m + 1) * gaussNormMean m := by
    refine mul_left_cancel₀ (hm_pos (m + 1)).ne' ?_
    rw [gaussNormMean_mul (m + 1), mul_left_comm, mul_comm (gaussNormMean _), gaussNormMean_mul m]
    push_cast
    field_simp
    ring
  have hm_sq (m : ℕ) : gaussNormMean m ^ 2 ≤ m + 1 := by
    have hle := integral_norm_stdGaussian_le (E := EuclideanSpace ℝ (Fin (m + 1)))
    rw [integral_norm_stdGaussian_eq finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      Nat.cast_succ] at hle
    exact (le_sqrt (hm_pos m).le (by positivity)).1 hle
  let u (m : ℕ) : ℝ := m + 1 / 2 + 0.15 / (m + 1)
  have hle_u (m : ℕ) : (m : ℝ) + 1 / 2 ≤ u m := le_add_of_nonneg_right (by positivity)
  have hu_pos (m : ℕ) : 0 < u m := lt_of_lt_of_le (by positivity) (hle_u m)
  have hstep (m : ℕ) : gaussNormMean m ^ 2 / u m ≤ gaussNormMean (m + 2) ^ 2 / u (m + 2) := by
    have hm' := m.cast_nonneg (α := ℝ)
    have hratio : 1 / u m ≤ ((m + 2 : ℝ) / (m + 1)) ^ 2 / u (m + 2) := by
      rw [div_le_div_iff₀ (hu_pos m) (hu_pos (m + 2))]
      simp only [u]
      push_cast
      field_simp
      nlinarith [sq_nonneg ((m : ℝ) - 1), pow_nonneg hm' 3]
    rw [hm_add2, mul_pow, mul_div_right_comm, div_eq_inv_mul, inv_eq_one_div]
    exact mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
  have hsteps (j : ℕ) : gaussNormMean k ^ 2 / u k ≤
      gaussNormMean (k + 2 * j) ^ 2 / u (k + 2 * j) := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact ih.trans (hstep _)
  have hnear (j : ℕ) : gaussNormMean k ^ 2 / u k ≤ 1 + 1 / (j + 1 : ℝ) := by
    refine (hsteps j).trans ?_
    have h1 : gaussNormMean (k + 2 * j) ^ 2 / u (k + 2 * j) ≤
        ((k + 2 * j : ℕ) + 1 : ℝ) / ((k + 2 * j : ℕ) + 1 / 2) :=
      div_le_div₀ (by positivity) (hm_sq _) (by positivity) (hle_u _)
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have hk' := k.cast_nonneg (α := ℝ)
    have hj' := j.cast_nonneg (α := ℝ)
    push_cast
    field_simp
    nlinarith
  have hlim := ge_of_tendsto'
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1) hnear
  rwa [add_zero, div_le_one (hu_pos k)] at hlim

private theorem gaussNormMean_step (k : ℕ) :
    √(k + 1 + 1 : ℝ) - gaussNormMean (k + 1) ≤ √(k + 1 : ℝ) - gaussNormMean k := by
  have hk := k.cast_nonneg (α := ℝ)
  have hm_pos : 0 < gaussNormMean k := div_pos (gaussRadMom_pos _) (gaussRadMom_pos _)
  set x := √(k + 1 : ℝ)
  set y := √(k + 1 + 1 : ℝ)
  set c := 0.15 / (k + 1 : ℝ)
  have hx2 : x ^ 2 = k + 1 := sq_sqrt (by positivity)
  have hy2 : y ^ 2 = k + 1 + 1 := sq_sqrt (by positivity)
  have hmul : (k : ℝ) + 1 + 1 / 3 ≤ x * y := by
    rw [← sqrt_mul (by positivity)]
    exact le_sqrt_of_sq_le (by linarith)
  have hc_le : c ≤ 0.15 := div_le_self (by norm_num) (by linarith)
  have hc_mul : c * (k + 1) = 0.15 := div_mul_cancel₀ _ (by positivity)
  have hsq : gaussNormMean k ^ 2 ≤ k + 1 / 2 + c := gaussNormMean_sq_le_sharp k
  have hmean_le : gaussNormMean k ≤ (1 / 2 - c) * (x + y) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (by linarith) (by positivity))
    calc gaussNormMean k ^ 2 ≤ k + 1 / 2 + c := hsq
      _ ≤ (1 / 2 - c) ^ 2 * (4 * k + 17 / 3) := by nlinarith [mul_nonneg hk (sq_nonneg c)]
      _ ≤ (1 / 2 - c) ^ 2 * (x + y) ^ 2 := by
          have hxy : 4 * (k : ℝ) + 17 / 3 ≤ (x + y) ^ 2 := by linarith
          exact mul_le_mul_of_nonneg_left hxy (sq_nonneg _)
      _ = ((1 / 2 - c) * (x + y)) ^ 2 := (mul_pow ..).symm
  have hgap : gaussNormMean k * (y - x) ≤ 1 / 2 - c := by
    refine le_of_mul_le_mul_right (le_of_eq_of_le ?_ hmean_le) (by positivity)
    linear_combination gaussNormMean k * (hy2 - hx2)
  refine le_of_mul_le_mul_left ?_ hm_pos
  nlinarith [gaussNormMean_mul k, hsq, hgap]

/-- The gap `√n - E[‖g‖]` for a standard Gaussian vector decreases with dimension `n ≥ 1`. -/
theorem sqrt_sub_integral_norm_stdGaussian_anti {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (h₁ : 1 ≤ finrank ℝ E) (h : finrank ℝ E ≤ finrank ℝ E') :
    √(finrank ℝ E') - ∫ x, ‖x‖ ∂stdGaussian E' ≤ √(finrank ℝ E) - ∫ x, ‖x‖ ∂stdGaussian E := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h₁
  obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' (h₁.trans h)
  rw [integral_norm_stdGaussian_eq hk, integral_norm_stdGaussian_eq hk', hk, hk']
  push_cast
  exact antitone_nat_of_succ_le (f := fun m => √(m + 1 : ℝ) - gaussNormMean m)
    (fun m => by simpa using gaussNormMean_step m) (by omega)

end GaussianNormExpectation

section ExtremeSingularValues

variable {R r : ℕ}

private abbrev Euclid (ι : Type*) := EuclideanSpace ℝ ι

private noncomputable def flatMulVec (G : Euclid (Fin R × Fin r)) (u : Euclid (Fin r)) :
    Euclid (Fin R) :=
  WithLp.toLp 2 fun i => ∑ j, G.ofLp (i, j) * u.ofLp j

private noncomputable def outerVec (u : Euclid (Fin r)) (v : Euclid (Fin R)) :
    Euclid (Fin R × Fin r) :=
  WithLp.toLp 2 fun p => v.ofLp p.1 * u.ofLp p.2

private theorem inner_outerVec (u : Euclid (Fin r)) (v : Euclid (Fin R))
    (G : Euclid (Fin R × Fin r)) :
    ⟪outerVec u v, G⟫ = ⟪v, flatMulVec G u⟫ := by
  simp only [outerVec, flatMulVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem norm_flatMulVec_le (G : Euclid (Fin R × Fin r)) (u : Euclid (Fin r)) :
    ‖flatMulVec G u‖ ≤ ‖G‖ * ‖u‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg G) (norm_nonneg u))
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [flatMulVec, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => G.ofLp (i, j)) (fun j => u.ofLp j)

private theorem abs_norm_flatMulVec_sub_left (G G' : Euclid (Fin R × Fin r)) (u : Euclid (Fin r)) :
    |‖flatMulVec G u‖ - ‖flatMulVec G' u‖| ≤ ‖G - G'‖ * ‖u‖ := by
  have hsub : flatMulVec G u - flatMulVec G' u = flatMulVec (G - G') u := by
    ext i
    simp only [PiLp.sub_apply, flatMulVec, WithLp.ofLp_toLp, ← Finset.sum_sub_distrib, ← sub_mul]
  exact (abs_norm_sub_norm_le _ _).trans (hsub ▸ norm_flatMulVec_le (G - G') u)

private theorem iSup_add_inner_sphere {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [Nontrivial F] (c : ℝ) (w : F) :
    ⨆ v : Metric.sphere (0 : F) 1, (c + ⟪v.val, w⟫) = c + ‖w‖ := by
  have hup (v : Metric.sphere (0 : F) 1) : c + ⟪v.val, w⟫ ≤ c + ‖w‖ := by
    have h1 : ⟪v.val, w⟫ ≤ ‖w‖ := by
      simpa [norm_eq_of_mem_sphere] using real_inner_le_norm v.val w
    linarith
  have : Nonempty (Metric.sphere (0 : F) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  refine (ciSup_le hup).antisymm ?_
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · refine le_ciSup_of_le ⟨_, Set.forall_mem_range.2 hup⟩
      ⟨‖w‖⁻¹ • w, by simp [norm_smul, hw]⟩ ?_
    simp [real_inner_smul_left, sq, hw]

private theorem norm_pair_sub_sq {u u' : Euclid (Fin r)} {v v' : Euclid (Fin R)}
    (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1) :
    ‖WithLp.toLp 2 (u, v) - WithLp.toLp 2 (u', v')‖ ^ 2 =
      ‖outerVec u v - outerVec u' v'‖ ^ 2 + 2 * ((1 - ⟪u, u'⟫) * (1 - ⟪v, v'⟫)) := by
  have houter (a b : Euclid (Fin r)) (c d : Euclid (Fin R)) :
      ⟪outerVec a c, outerVec b d⟫ = ⟪a, b⟫ * ⟪c, d⟫ := by
    rw [mul_comm ⟪a, b⟫]
    simp only [outerVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fintype.sum_prod_type, Fintype.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    WithLp.prod_inner_apply, houter, real_inner_comm u u', real_inner_comm v v']
  simp only [real_inner_self_eq_norm_sq, hu, hu', hv, hv']
  ring

private noncomputable def extremeSing (ε : ℝ) (G : Euclid (Fin R × Fin r)) : ℝ :=
  ⨆ u : Metric.sphere (0 : Euclid (Fin r)) 1, ε * ‖flatMulVec G u‖

private theorem sign_mul_le {ε a b c : ℝ} (hε : ε = 1 ∨ ε = -1) (h : |a - b| ≤ c) :
    ε * a ≤ ε * b + c := by
  rcases hε with rfl | rfl <;> linarith [abs_le.1 h]

private theorem le_extremeSing {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (G : Euclid (Fin R × Fin r))
    {u : Euclid (Fin r)} (hu : ‖u‖ = 1) :
    ε * ‖flatMulVec G u‖ ≤ extremeSing ε G := by
  refine le_ciSup (f := fun u : Metric.sphere (0 : Euclid (Fin r)) 1 => ε * ‖flatMulVec G u‖)
    ⟨‖G‖, ?_⟩ ⟨u, by simpa⟩
  rintro _ ⟨v, rfl⟩
  have hle : |‖flatMulVec G v‖ - 0| ≤ ‖G‖ := by
    simpa [norm_eq_of_mem_sphere] using norm_flatMulVec_le G v
  simpa using sign_mul_le hε hle

private theorem lipschitz_extremeSing [NeZero r] {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    LipschitzWith 1 (extremeSing ε : Euclid (Fin R × Fin r) → ℝ) := by
  have : Nontrivial (Euclid (Fin r)) := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    simpa [finrank_euclideanSpace_fin] using NeZero.pos r)
  have : Nonempty (Metric.sphere (0 : Euclid (Fin r)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  refine LipschitzWith.of_le_add fun G G' => ciSup_le fun u => ?_
  calc ε * ‖flatMulVec G u‖
      ≤ ε * ‖flatMulVec G' u‖ + ‖G - G'‖ * ‖u.val‖ :=
        sign_mul_le hε (abs_norm_flatMulVec_sub_left ..)
    _ ≤ extremeSing ε G' + dist G G' := by
        rw [norm_eq_of_mem_sphere, mul_one, ← dist_eq_norm]
        gcongr
        exact le_extremeSing hε G' (norm_eq_of_mem_sphere u)

private theorem integral_extremeSing_le [NeZero r] [NeZero R] {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∫ G, extremeSing ε G ∂stdGaussian (Euclid (Fin R × Fin r)) ≤
      ∫ h, ‖h‖ ∂stdGaussian (Euclid (Fin r)) + ε * ∫ g, ‖g‖ ∂stdGaussian (Euclid (Fin R)) := by
  let Sr := Metric.sphere (0 : Euclid (Fin r)) 1
  let SR := Metric.sphere (0 : Euclid (Fin R)) 1
  have : Nontrivial (Euclid (Fin r)) := Module.nontrivial_of_finrank_pos (R := ℝ)
    ((finrank_euclideanSpace_fin (𝕜 := ℝ)).symm ▸ NeZero.pos r)
  have : Nontrivial (Euclid (Fin R)) := Module.nontrivial_of_finrank_pos (R := ℝ)
    ((finrank_euclideanSpace_fin (𝕜 := ℝ)).symm ▸ NeZero.pos R)
  have : Nonempty Sr := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have : Nonempty SR := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hεabs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  have hx_c : Continuous (Function.uncurry fun (u : Sr) (v : SR) => outerVec u.val v.val) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p =>
      ((continuous_apply p.1).comp ((PiLp.continuous_ofLp 2 _).comp
        (continuous_subtypeVal.comp continuous_snd))).mul ((continuous_apply p.2).comp
        ((PiLp.continuous_ofLp 2 _).comp (continuous_subtypeVal.comp continuous_fst))))
  have hcmp := gordon_comparison (ε := ε) (x := fun (u : Sr) (v : SR) => outerVec u.val v.val)
    (y := fun (u : Sr) (v : SR) => WithLp.toLp 2 (u.val, v.val)) hεabs hx_c
    ((WithLp.prod_continuous_toLp 2 _ _).comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd)))
    (fun u v v' => le_of_eq <| congrArg (ε * ·) <| (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <|
      by
        rw [norm_pair_sub_sq (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere u)
          (norm_eq_of_mem_sphere v) (norm_eq_of_mem_sphere v'), real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere]
        ring)
    (fun u v u' v' _ => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
      rw [norm_pair_sub_sq (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere u')
        (norm_eq_of_mem_sphere v) (norm_eq_of_mem_sphere v')]
      have hsub {n : ℕ} (a b : Metric.sphere (0 : Euclid (Fin n)) 1) : 0 ≤ 1 - ⟪a.val, b.val⟫ :=
        sub_nonneg.2 (by simpa [norm_eq_of_mem_sphere] using real_inner_le_norm a.val b.val)
      linarith [mul_nonneg (hsub u u') (hsub v v')])
  have hlhs (G) : (⨆ u : Sr, ε * ⨆ v : SR, ⟪outerVec u.val v.val, G⟫) = extremeSing ε G := by
    simp only [extremeSing, Sr, inner_outerVec, show ∀ w : Euclid (Fin R),
      (⨆ v : SR, ⟪v.val, w⟫) = ‖w‖ from fun w => by simpa using iSup_add_inner_sphere 0 w]
  have hrhs (ω : WithLp 2 (Euclid (Fin r) × Euclid (Fin R))) :
      (⨆ u : Sr, ε * ⨆ v : SR, ⟪WithLp.toLp 2 (u.val, v.val), ω⟫) = ‖ω.fst‖ + ε * ‖ω.snd‖ := by
    simp_rw [show ∀ (u : Sr) (v : SR),
        ⟪WithLp.toLp 2 (u.val, v.val), ω⟫ = ⟪u.val, ω.fst⟫ + ⟪v.val, ω.snd⟫ from
        fun _ _ => by simp [WithLp.prod_inner_apply],
      show ∀ u : Sr, (⨆ v : SR, ⟪u.val, ω.fst⟫ + ⟪v.val, ω.snd⟫) = ⟪u.val, ω.fst⟫ + ‖ω.snd‖ from
        fun _ => iSup_add_inner_sphere _ _,
      show ∀ u : Sr, ε * (⟪u.val, ω.fst⟫ + ‖ω.snd‖) = ε * ‖ω.snd‖ + ⟪u.val, ε • ω.fst⟫ from
        fun u => by linarith [real_inner_smul_right u.val ω.fst ε]]
    rw [iSup_add_inner_sphere (ε * ‖ω.snd‖) (ε • ω.fst), norm_smul, Real.norm_eq_abs, hεabs,
      one_mul, add_comm]
  have hmp := measurePreserving_ofLp_stdGaussian (F₁ := Euclid (Fin r)) (F₂ := Euclid (Fin R))
  have hfst := measurePreserving_fst.comp hmp
  have hsnd := measurePreserving_snd.comp hmp
  simp_rw [hlhs, hrhs] at hcmp
  rw [integral_add
      (by simpa [Function.comp_def] using
        hfst.integrable_comp_of_integrable IsGaussian.integrable_fun_id.norm)
      (by simpa [Function.comp_def] using
        (hsnd.integrable_comp_of_integrable IsGaussian.integrable_fun_id.norm).const_mul ε),
    integral_const_mul] at hcmp
  rwa [← hfst.map_eq, ← hsnd.map_eq,
    integral_map hfst.measurable.aemeasurable continuous_norm.aestronglyMeasurable,
    integral_map hsnd.measurable.aemeasurable continuous_norm.aestronglyMeasurable]

private theorem extremeSing_tail [NeZero r] [NeZero R] {ε c t : ℝ} (hε : ε = 1 ∨ ε = -1)
    (ht : 0 < t)
    (hc : ∫ h, ‖h‖ ∂stdGaussian (Euclid (Fin r)) + ε * ∫ g, ‖g‖ ∂stdGaussian (Euclid (Fin R)) ≤ c) :
    (Measure.pi fun _ : Fin R × Fin r => gaussianReal 0 1).real
      {g | ∃ x : Fin r → ℝ, ∑ j, x j ^ 2 = 1 ∧
        c + t ≤ ε * √(∑ i, (∑ j, g (i, j) * x j) ^ 2)} < exp (-t ^ 2 / 2) := by
  have hpi := measurePreserving_toLp_pi_gaussianReal (Fin R × Fin r)
  have hlip := lipschitz_extremeSing (R := R) (r := r) hε
  have htail := (hasSubgaussianMGF_stdGaussian hlip).measure_ge_lt (by norm_num) ht
  refine lt_of_le_of_lt ?_ (by simpa [le_sub_iff_add_le', neg_div] using htail)
  have hclosed : MeasurableSet {G : Euclid (Fin R × Fin r) |
      ∫ G', extremeSing ε G' ∂stdGaussian (Euclid (Fin R × Fin r)) + t ≤ extremeSing ε G} :=
    (isClosed_le continuous_const hlip.continuous).measurableSet
  rw [← hpi.measureReal_preimage hclosed.nullMeasurableSet]
  refine measureReal_mono fun g ⟨x, hunit, hlarge⟩ => ?_
  have hmean := (integral_extremeSing_le hε).trans hc
  have hnorm : ‖flatMulVec (WithLp.toLp 2 g) (WithLp.toLp 2 x)‖ =
      √(∑ i, (∑ j, g (i, j) * x j) ^ 2) := by
    simp only [flatMulVec, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  have hxnorm : ‖WithLp.toLp 2 x‖ = 1 := by
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, hunit, sqrt_one]
  change ∫ G', extremeSing ε G' ∂stdGaussian (Euclid (Fin R × Fin r)) + t ≤
    extremeSing ε (WithLp.toLp 2 g)
  linarith [hmean, hnorm ▸ hlarge, le_extremeSing hε (WithLp.toLp 2 g) hxnorm]

/-- Davidson–Szarek extreme singular value tail bounds (Davidson–Szarek 2001, Theorem II.13): for
any `R × r` matrix `g` with independent `N(0, 1)` entries and `t > 0`, both the upper
singular-value deviation above `√R + √r + t` and the lower singular-value deviation below
`√R - √r - t` have probability strictly less than `exp (-t² / 2)`. -/
theorem gaussianMatrix_extremeSingular_tail (R r : ℕ) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin R × Fin r => gaussianReal 0 1).real
      {g | ∃ x : Fin r → ℝ, ∑ j, x j ^ 2 = 1 ∧
        √R + √r + t ≤ √(∑ i, (∑ j, g (i, j) * x j) ^ 2)} < exp (-t ^ 2 / 2) ∧
    (Measure.pi fun _ : Fin R × Fin r => gaussianReal 0 1).real
      {g | ∃ x : Fin r → ℝ, ∑ j, x j ^ 2 = 1 ∧
        √(∑ i, (∑ j, g (i, j) * x j) ^ 2) ≤ √R - √r - t} < exp (-t ^ 2 / 2) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [exp_pos]
  rcases Nat.eq_zero_or_pos R with rfl | hRpos
  · have h1 : ¬ √(r : ℝ) + t ≤ 0 := by linarith [sqrt_nonneg (r : ℝ)]
    have h2 : ¬ (0 : ℝ) ≤ -√(r : ℝ) - t := by linarith [sqrt_nonneg (r : ℝ)]
    simp [h1, h2, exp_pos]
  have : NeZero r := ⟨hr.ne'⟩
  have : NeZero R := ⟨hRpos.ne'⟩
  have hmean (n : ℕ) : ∫ x, ‖x‖ ∂stdGaussian (Euclid (Fin n)) ≤ √n := by
    simpa [finrank_euclideanSpace_fin] using integral_norm_stdGaussian_le (E := Euclid (Fin n))
  refine ⟨?_, ?_⟩
  · simpa only [one_mul] using
      extremeSing_tail (R := R) (r := r) (c := √R + √r) (.inl rfl) ht
        (by linarith [hmean r, hmean R])
  · by_cases hR : r ≤ R
    · have hgap : √R - ∫ x, ‖x‖ ∂stdGaussian (Euclid (Fin R)) ≤
          √r - ∫ x, ‖x‖ ∂stdGaussian (Euclid (Fin r)) := by
        simpa only [finrank_euclideanSpace_fin] using
          sqrt_sub_integral_norm_stdGaussian_anti (E := Euclid (Fin r)) (E' := Euclid (Fin R))
            (by simpa [finrank_euclideanSpace_fin]) (by simpa [finrank_euclideanSpace_fin])
      convert extremeSing_tail (R := R) (r := r) (c := √r - √R) (.inr rfl) ht (by linarith) using 7
      constructor <;> intro <;> linarith
    · have hlt : √(R : ℝ) < √(r : ℝ) :=
        Real.sqrt_lt_sqrt (Nat.cast_nonneg R) (Nat.cast_lt.mpr (Nat.lt_of_not_ge hR))
      have hempty : {g : Fin R × Fin r → ℝ | ∃ x : Fin r → ℝ, ∑ j, x j ^ 2 = 1 ∧
          √(∑ i, (∑ j, g (i, j) * x j) ^ 2) ≤ √R - √r - t} = ∅ :=
        Set.eq_empty_of_forall_notMem fun g ⟨x, _, hle⟩ => by
          linarith [sqrt_nonneg (∑ i : Fin R, (∑ j : Fin r, g (i, j) * x j) ^ 2)]
      simp [hempty, exp_pos]

end ExtremeSingularValues

section WishartLoewnerTail

private theorem posSemidef_of_unit_quad {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hs : A.IsHermitian) (h : ∀ x : ι → ℝ, x ⬝ᵥ x = 1 → 0 ≤ x ⬝ᵥ A *ᵥ x) :
    A.PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg hs fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hxx : 0 < x ⬝ᵥ x := lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i))
  have hq := h ((√(x ⬝ᵥ x))⁻¹ • x) (by
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      mul_self_sqrt hxx.le, inv_mul_cancel₀ hxx.ne'])
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc] at hq
  exact nonneg_of_mul_nonneg_right hq (by positivity)

private theorem wishartLaw_eq_map_stdMat {ι : Type*} [Fintype ι] [DecidableEq ι] (R : ℕ)
    {S : Matrix ι ι ℝ} (E : Matrix ι (Fin (Fintype.card ι)) ℝ) (hE : E * Eᵀ = S) :
    wishartLaw R S = (Measure.pi fun _ : Fin R × Fin (Fintype.card ι) => gaussianReal 0 1).map
      fun g => E * ((Matrix.of fun i j => g (i, j))ᵀ * Matrix.of fun i j => g (i, j)) * Eᵀ := by
  let unflat (g : Fin R × Fin (Fintype.card ι) → ℝ) : Matrix (Fin R) (Fin (Fintype.card ι)) ℝ :=
    Matrix.of fun i j => g (i, j)
  let unc (f : Fin R → Fin (Fintype.card ι) → ℝ) (p : Fin R × Fin (Fintype.card ι)) := f p.1 p.2
  have hunflat : Measurable unflat :=
    (continuous_matrix fun i j => continuous_apply (i, j)).measurable
  have hgram : Measurable fun Z : Matrix (Fin R) (Fin (Fintype.card ι)) ℝ => Zᵀ * Z :=
    (continuous_id.matrix_transpose.matrix_mul continuous_id).measurable
  have hunc : Measurable unc :=
    Measurable.of_eval fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have hpi_eq : (Measure.pi fun _ : Fin R =>
      Measure.pi fun _ : Fin (Fintype.card ι) => gaussianReal 0 1).map unc =
      Measure.pi fun _ : Fin R × Fin (Fintype.card ι) => gaussianReal 0 1 :=
    (Measure.pi_eq fun s hs => by
      rw [Measure.map_apply hunc (.univ_pi hs),
        show unc ⁻¹' Set.univ.pi s = Set.univ.pi fun i => Set.univ.pi fun j => s (i, j) from
          Set.ext fun f => by simp [unc],
        Measure.pi_pi, Fintype.prod_prod_type]
      exact Finset.prod_congr rfl fun i _ => Measure.pi_pi _ _).symm
  have hconj := wishartLaw_map_conj R (PosSemidef.one (n := Fin (Fintype.card ι)) (R := ℝ)) E
  rw [Matrix.mul_one, hE] at hconj
  rw [← hconj, wishartLaw, show gaussianRows (Fin R) (1 : Matrix _ _ ℝ) =
      (Measure.pi fun _ : Fin R × Fin (Fintype.card ι) => gaussianReal 0 1).map unflat by
      rw [← hpi_eq, Measure.map_map hunflat hunc]
      simp only [gaussianRows, gaussianVec_one]
      rfl,
    Measure.map_map hgram hunflat, Measure.map_map (g := fun Ω => E * Ω * Eᵀ)
      (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable)
      (hgram.comp hunflat)]
  rfl

/-- Wishart Loewner-order tail bounds (Anthropic 2026, Paper 4, §2.3, Lemma 2.8(c)): for any
`R : ℕ`, `S.PosSemidef`, and `t ≥ 0`, the Wishart matrix `Ω ∼ wishartLaw R S` satisfies
`Ω ≤ (√R + √(card ι) + t)² • S` with failure probability at most `exp (-t² / 2)`, and when
`√(card ι) + t ≤ √R`, `(√R - √(card ι) - t)² • S ≤ Ω` with failure probability at most
`exp (-t² / 2)`. Rescaling `S = (2π)⁻¹ • H` yields Paper 4's Gaussian-width convention. -/
theorem wishartLaw_loewner_tail {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ℕ}
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (wishartLaw R S).real {Ω | ¬ Ω ≤ (√R + √(Fintype.card ι) + t) ^ 2 • S} ≤ exp (-t ^ 2 / 2) ∧
    (√(Fintype.card ι) + t ≤ √R →
      (wishartLaw R S).real {Ω | ¬ (√R - √(Fintype.card ι) - t) ^ 2 • S ≤ Ω} ≤
        exp (-t ^ 2 / 2)) := by
  obtain rfl | ht := ht.eq_or_lt
  · simp [measureReal_le_one]
  cases isEmpty_or_nonempty ι with
  | inl _ => simp [Subsingleton.elim _ (0 : Matrix ι ι ℝ), Real.exp_nonneg]
  | inr _ =>
  obtain ⟨hlarge, hsmall⟩ := gaussianMatrix_extremeSingular_tail R (Fintype.card ι) ht
  let E : Matrix ι (Fin (Fintype.card ι)) ℝ := (CFC.sqrt S).submatrix id (Fintype.equivFin ι).symm
  have hfactor : E * Eᵀ = S := by
    rw [transpose_submatrix, submatrix_mul_equiv,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.isSymm.eq,
      CFC.sqrt_mul_sqrt_self S hS.nonneg, submatrix_id_id]
  let F (g : Fin R × Fin (Fintype.card ι) → ℝ) : Matrix ι ι ℝ :=
    E * ((Matrix.of fun i j => g (i, j))ᵀ * Matrix.of fun i j => g (i, j)) * Eᵀ
  have hF : Measurable F := by
    have hU : Continuous fun g : Fin R × Fin (Fintype.card ι) → ℝ =>
        Matrix.of fun i j => g (i, j) := continuous_matrix fun i j => continuous_apply (i, j)
    exact ((continuous_const.matrix_mul (hU.matrix_transpose.matrix_mul hU)).matrix_mul
      continuous_const).measurable
  have hconj_psd (g) (c s : ℝ)
      (h : ∀ x : Fin (Fintype.card ι) → ℝ, x ⬝ᵥ x = 1 →
        0 ≤ s * (c - ∑ i, (∑ j, g (i, j) * x j) ^ 2)) : (s • (c • S - F g)).PosSemidef := by
    let U : Matrix (Fin R) (Fin (Fintype.card ι)) ℝ := Matrix.of fun i j => g (i, j)
    have hcore : (s • (c • (1 : Matrix _ _ ℝ) - Uᵀ * U)).PosSemidef :=
      posSemidef_of_unit_quad (by simp [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial])
        fun x hx => (h x hx).trans_eq <| by
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul, sub_mulVec, dotProduct_sub, smul_mulVec,
            one_mulVec, dotProduct_smul, smul_eq_mul, hx, mul_one, ← mulVec_mulVec,
            dotProduct_mulVec, vecMul_transpose]
          simp only [dotProduct, mulVec, U, Matrix.of_apply, sq]
    simpa only [F, U, hfactor, conjTranspose_eq_transpose_of_trivial, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, smul_sub] using
      hcore.mul_mul_conjTranspose_same E
  have hmeas_c (c : ℝ) : MeasurableSet {Ω : Matrix ι ι ℝ | ¬ Ω ≤ c • S} ∧
      MeasurableSet {Ω : Matrix ι ι ℝ | ¬ c • S ≤ Ω} := by
    let hcl := isClosed_setOfPred_posSemidef (n := ι) (R := ℝ)
    simp_rw [Matrix.le_iff]
    exact ⟨(hcl.preimage (continuous_const.sub continuous_id)).measurableSet.compl,
      (hcl.preimage (continuous_id.sub continuous_const)).measurableSet.compl⟩
  rw [wishartLaw_eq_map_stdMat R E hfactor]
  change (Measure.map F _).real _ ≤ _ ∧ (_ → (Measure.map F _).real _ ≤ _)
  rw [map_measureReal_apply hF (hmeas_c _).1, map_measureReal_apply hF (hmeas_c _).2]
  refine ⟨(measureReal_mono fun g hg => ?_).trans hlarge.le,
    fun h => (measureReal_mono fun g hg => ?_).trans hsmall.le⟩
  · by_contra hn
    refine hg (Matrix.le_iff.2 ((one_smul ℝ _).subst (hconj_psd g _ 1 fun x hx => ?_)))
    have hlt := not_le.1 (not_and.1 (not_exists.1 hn x) (by simpa [dotProduct, sq] using hx))
    rw [one_mul, sub_nonneg]
    exact (Real.sqrt_le_iff.1 hlt.le).2
  · by_contra hn
    refine hg (Matrix.le_iff.2 (((neg_one_smul ℝ _).trans (neg_sub _ _)).subst
      (hconj_psd g _ (-1) fun x hx => ?_)))
    have hlt := not_le.1 (not_and.1 (not_exists.1 hn x) (by simpa [dotProduct, sq] using hx))
    rw [neg_one_mul, neg_sub, sub_nonneg]
    exact (Real.le_sqrt (by linarith) (by positivity)).1 hlt.le

private example :
    (wishartLaw 4 (1 : Matrix Unit Unit ℝ)).real
        {Ω | ¬ Ω ≤ (√(4 : ℕ) + √(Fintype.card Unit) + 1) ^ 2 • (1 : Matrix Unit Unit ℝ)} ≤
      exp (-(1 : ℝ) ^ 2 / 2) ∧
    (wishartLaw 4 (1 : Matrix Unit Unit ℝ)).real
        {Ω | ¬ (√(4 : ℕ) - √(Fintype.card Unit) - 1) ^ 2 • (1 : Matrix Unit Unit ℝ) ≤ Ω} ≤
      exp (-(1 : ℝ) ^ 2 / 2) := by
  have h := wishartLaw_loewner_tail (ι := Unit) (R := 4) PosSemidef.one zero_le_one
  refine ⟨h.1, h.2 ?_⟩
  rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  norm_num

end WishartLoewnerTail

end ProbabilityTheory
