/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

import CslibFrontier.Foundations.Probability.Multilinear.Bonami
import Mathlib.Probability.UniformOn

/-! # Sharpness witnesses for reasonable random variables

A uniform bit read as `0` or `1` is `2`-reasonable but not `1`-reasonable; a sparse sign is
`10`-reasonable but not `9`-reasonable, and its degree-`2` product `z₀ z₁` is `100`-reasonable
but not `99`-reasonable, witnessing sharpness of the Bonami Lemma (O'Donnell, Corollary 9.6). -/

namespace CslibFrontierTests.Reasonable

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- A uniform bit read as `0` or `1` is not `1`-reasonable: `𝔼 X ^ 4 = 1 / 2` exceeds
`(𝔼 X ^ 2) ^ 2 = 1 / 4`. (It is `2`-reasonable.) -/
example : ¬ IsReasonable 1 (fun b : Bool => if b then (1 : ℝ) else 0)
      (uniformOn (Set.univ : Set Bool)) ∧
    IsReasonable 2 (fun b : Bool => if b then (1 : ℝ) else 0)
      (uniformOn (Set.univ : Set Bool)) := by
  simp only [isReasonable_uniformOn_univ_iff, Finset.expect_eq_sum_div_card, Fintype.sum_bool,
    Finset.card_univ, Fintype.card_bool]
  norm_num

/-! ### The Bonami Lemma for a `10`-reasonable variable -/

/-- A sparse sign: `1` and `-1` with probability `1 / 20` each and `0` otherwise, as a function of
a uniformly random point of `Fin 20`. -/
noncomputable def sparseSign (x : Fin 20) : ℝ := if x = 0 then 1 else if x = 1 then -1 else 0

/-- The law of `sparseSign` on `ℝ`. -/
noncomputable abbrev sparseSignLaw : Measure ℝ :=
  (uniformOn (Set.univ : Set (Fin 20))).map sparseSign

theorem hasLaw_sparseSign : HasLaw sparseSign sparseSignLaw (uniformOn Set.univ) :=
  ⟨(measurable_of_countable _).aemeasurable, rfl⟩

/-- The sparse sign has `E[z²] = 1 / 10` and `E[z⁴] = 1 / 10 = 10 E[z²] ^ 2`: it is
`10`-reasonable but not `9`-reasonable, so Hypothesis 11.65 does not apply. -/
theorem isReasonable_sparseSign :
    IsReasonable 10 id sparseSignLaw ∧ ¬ IsReasonable 9 id sparseSignLaw := by
  simp only [← hasLaw_sparseSign.isReasonable_iff, isReasonable_uniformOn_univ_iff,
    Finset.expect_eq_sum_div_card, Fin.sum_univ_succ, Finset.card_univ, Fintype.card_fin,
    sparseSign]
  norm_num

/-- The sparse sign has mean `0` and third moment `0`. -/
theorem integral_sparseSign :
    ∫ z, z ∂sparseSignLaw = 0 ∧ ∫ z, z ^ 3 ∂sparseSignLaw = 0 := by
  rw [← hasLaw_sparseSign.integral_comp (f := fun z => z) (by fun_prop),
    ← hasLaw_sparseSign.integral_comp (f := fun z => z ^ 3) (by fun_prop),
    integral_uniformOn_univ, integral_uniformOn_univ]
  norm_num [Finset.expect_eq_sum_div_card, Fin.sum_univ_succ, sparseSign]

/-- **Corollary 9.6** with `B = 10 > 9`: every polynomial in two independent sparse signs, which
has degree at most `2`, is `max(10, 9) ^ 2 = 100`-reasonable. -/
example (c : Finset (Fin 2) → ℝ) :
    IsReasonable 100 (multilinearEval c) (Measure.pi fun _ => sparseSignLaw) := by
  have h := isReasonable_multilinearEval (fun _ : Fin 2 => sparseSignLaw)
    (fun _ => isReasonable_sparseSign.1) (fun _ => integral_sparseSign.1)
    (fun _ => integral_sparseSign.2) (k := 2) (c := c)
    (fun S hS => absurd (S.card_le_univ.trans_lt hS) (by simp))
  norm_num at h
  exact h

/-- The degree-`2` bound is sharp for the sparse sign: `z₀ z₁` has `E[(z₀ z₁)⁴] = 1 / 100` and
`E[(z₀ z₁)²] = 1 / 100`, so it is `100`-reasonable but not `99`-reasonable. -/
example : ¬ IsReasonable 99 (fun z : Fin 2 → ℝ => z 0 * z 1)
    (Measure.pi fun _ => sparseSignLaw) := by
  have hmom (p : ℕ) : ∫ z : Fin 2 → ℝ, (z 0 * z 1) ^ p ∂Measure.pi (fun _ => sparseSignLaw) =
      (∫ x, x ^ p ∂sparseSignLaw) ^ 2 := by
    simpa [Fin.prod_univ_two, mul_pow] using
      integral_fintype_prod_eq_pow (ι := Fin 2) (μ := sparseSignLaw) (fun x : ℝ => x ^ p)
  have hp (p : ℕ) (hp : p = 2 ∨ p = 4) : ∫ x, x ^ p ∂sparseSignLaw = 1 / 10 := by
    rw [← hasLaw_sparseSign.integral_comp (f := fun x => x ^ p) (by fun_prop),
      integral_uniformOn_univ]
    rcases hp with rfl | rfl <;>
      simp only [Finset.expect_eq_sum_div_card, Fin.sum_univ_succ, Fin.sum_univ_zero] <;>
      norm_num [sparseSign]
  intro h
  have h4 := h.integral_pow_four_le
  simp only [hmom, hp 4 (.inr rfl), hp 2 (.inl rfl)] at h4
  norm_num at h4

/-! ### Measure-mass and `L²`-integrability guards -/

/-- An infinite measure (such as Lebesgue measure on `ℝ`) is rejected by `HasInvarianceMoments`. -/
example : ¬ HasInvarianceMoments (volume : Measure ℝ) := fun h => by
  have := h.isProbabilityMeasure.measure_univ
  simp at this

/-- A non-probability finite measure of total mass `4` whose raw moments satisfy
`∫ z = 0`, `∫ z² = 1`, `∫ z³ = 0`, and `∫ z⁴ = 1 / 4 ≤ 9`, yet which is rejected by
`HasInvarianceMoments`. -/
noncomputable def massFourMeasure : Measure ℝ :=
  (2 : ℝ≥0∞) • Measure.dirac (-(2 : ℝ)⁻¹) + (2 : ℝ≥0∞) • Measure.dirac (2 : ℝ)⁻¹

example : (∫ z, z ∂massFourMeasure = 0 ∧ ∫ z, z ^ 2 ∂massFourMeasure = 1 ∧
      ∫ z, z ^ 3 ∂massFourMeasure = 0 ∧ ∫ z, z ^ 4 ∂massFourMeasure = 1 / 4) ∧
    ¬ HasInvarianceMoments massFourMeasure := by
  have hint (g : ℝ → ℝ) :
      ∫ z, g z ∂massFourMeasure = 2 * g (-(2 : ℝ)⁻¹) + 2 * g (2 : ℝ)⁻¹ := by
    have hi (a : ℝ) : Integrable g ((2 : ℝ≥0∞) • Measure.dirac a) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    rw [massFourMeasure, integral_add_measure (hi _) (hi _), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]
    simp only [smul_eq_mul, ENNReal.toReal_ofNat]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun h => ?_⟩
  · rw [hint]; norm_num
  · rw [hint]; norm_num
  · rw [hint]; norm_num
  · rw [hint]; norm_num
  · have h1 := h.isProbabilityMeasure.measure_univ
    simp only [massFourMeasure, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one] at h1
    norm_num at h1

/-- On an infinite weighted counting measure on `ℕ`, `n ↦ 2⁻ⁿ` belongs to `L⁴` (with fourth-moment
sum `∑ 4⁻ⁿ = 4 / 3 < ∞`) yet lies outside `L²` (second-moment sum `∑ 1 = ∞`), so `IsReasonable`
rejects it via `memLp_two`. -/
noncomputable def geomInfMeasure : Measure ℕ :=
  Measure.sum fun n : ℕ => ((4 : ℝ≥0∞) ^ n) • Measure.dirac n

example (B : ℝ) :
    MemLp (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) 4 geomInfMeasure ∧
      ¬ IsReasonable B (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) geomInfMeasure := by
  have hm : AEStronglyMeasurable (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) geomInfMeasure :=
    (measurable_of_countable _).aestronglyMeasurable
  have hnorm (n : ℕ) : ‖((2 : ℝ)⁻¹) ^ n‖ₑ = ((2 : ℝ≥0∞)⁻¹) ^ n := by
    simp only [eNorm_pow, Real.eNorm_eq_ofReal (by positivity : (0 : ℝ) ≤ 2⁻¹),
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hL4 : MemLp (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) 4 geomInfMeasure := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
      eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)]
    · simp only [geomInfMeasure, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac,
        smul_eq_mul, hnorm, ENNReal.toReal_ofNat]
      have hterm (n : ℕ) :
          (4 : ℝ≥0∞) ^ n * (((2 : ℝ≥0∞)⁻¹) ^ n) ^ (4 : ℝ) = ((4 : ℝ≥0∞)⁻¹) ^ n := by
        rw [← ENNReal.rpow_natCast ((2 : ℝ≥0∞)⁻¹) n, ← ENNReal.rpow_mul,
          show (n : ℝ) * 4 = (4 : ℕ) * (n : ℕ) by push_cast; ring, ENNReal.rpow_mul,
          ENNReal.rpow_natCast, ENNReal.rpow_natCast, ← mul_pow,
          show (4 : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ 4 = (4 : ℝ≥0∞)⁻¹ by
            rw [← ENNReal.inv_pow, show (2 : ℝ≥0∞) ^ 4 = 4 * 4 by norm_num,
              ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
              ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]]
      simp_rw [hterm, ENNReal.tsum_geometric]
      exact ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr (by norm_num))
    · exact hm
  refine ⟨hL4, fun h => ?_⟩
  have h2 := h.memLp_two.eLpNorm_lt_top
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)] at h2
  · simp only [geomInfMeasure, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac,
      smul_eq_mul, hnorm, ENNReal.toReal_ofNat] at h2
    have hterm2 (n : ℕ) : (4 : ℝ≥0∞) ^ n * (((2 : ℝ≥0∞)⁻¹) ^ n) ^ (2 : ℝ) = 1 := by
      rw [← ENNReal.rpow_natCast ((2 : ℝ≥0∞)⁻¹) n, ← ENNReal.rpow_mul,
        show (n : ℝ) * 2 = (2 : ℕ) * (n : ℕ) by push_cast; ring, ENNReal.rpow_mul,
        ENNReal.rpow_natCast, ENNReal.rpow_natCast, ← mul_pow,
        show (4 : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ 2 = 1 by
          rw [← ENNReal.inv_pow, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num,
            ENNReal.mul_inv_cancel (by norm_num) (by norm_num)], one_pow]
    simp_rw [hterm2] at h2
    rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero] at h2
    exact lt_irrefl ⊤ h2
  · exact hm

end CslibFrontierTests.Reasonable
