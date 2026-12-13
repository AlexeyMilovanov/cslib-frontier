/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests for attack success from a witness)

import CslibFrontier.Probability.Distinguishing.Witness
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Attack success from a witness: instances

* **Bounded dither.** Noise that stays within `s` of its mean is sub-Gaussian with parameter `s²`
  by Hoeffding's lemma (`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`), so the nearest-mean
  test reaches advantage `1 - 2 δ` once `8 s² ln (1 / δ) ≤ N Δ²`, whatever the law of the noise.
* **The bracket in numbers.** The scalar Gaussian example of
  `CslibFrontierTests/Probability/Distinguishing` (amplitude `a = Δ = 10⁻⁵`, variance
  `σ² = 10⁻⁶`): advantage `1/2` (`δ = 1/4`) needs at least `10⁴` traces for every test, and
  `111000` traces suffice for the nearest-mean test.
-/

namespace Cslib.Probability.DistinguishingWitnessTests

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-- A `module` client with an ordinary import can verify measurability of `nearestMeanTest` and
decide membership on a concrete trace record (including the tie-breaking rule in favour of `0`). -/
example :
    MeasurableSet (nearestMeanTest 2 (id : ℝ → ℝ) 1 0) ∧
      (![(1 : ℝ), 0] : Fin 2 → ℝ) ∈ nearestMeanTest 2 id 1 0 ∧
      (![(0 : ℝ), 0] : Fin 2 → ℝ) ∉ nearestMeanTest 2 id 1 0 := by
  refine ⟨measurableSet_nearestMeanTest measurable_id 1 0, ?_, ?_⟩
  · simp [Fin.sum_univ_two]
    norm_num
  · simp [Fin.sum_univ_two]

/-- **Bounded dither.** Scalar traces whose law under secret `b` has mean `m_b` and stays within
`s > 0` of it: the nearest-mean test has advantage at least `1 - 2 δ` once
`8 s² ln (1 / δ) ≤ N Δ²`. -/
example {N : ℕ} {μ₀ μ₁ : Fin N → Measure ℝ} [∀ j, IsProbabilityMeasure (μ₀ j)]
    [∀ j, IsProbabilityMeasure (μ₁ j)] {m₀ m₁ Δ δ : ℝ} {s : ℝ≥0} (hs : 0 < s)
    (hb₀ : ∀ j, ∀ᵐ x ∂μ₀ j, x ∈ Set.Icc (m₀ - s) (m₀ + s)) (hm₀ : ∀ j, ∫ x, x ∂μ₀ j = m₀)
    (hb₁ : ∀ j, ∀ᵐ x ∂μ₁ j, x ∈ Set.Icc (m₁ - s) (m₁ + s)) (hm₁ : ∀ j, ∫ x, x ∂μ₁ j = m₁)
    (hΔ : 0 ≤ Δ) (hw : Δ ≤ |m₀ - m₁|) (hδ : 0 < δ) (hN : 8 * s ^ 2 * log (1 / δ) ≤ N * Δ ^ 2) :
    1 - 2 * δ ≤
      (Measure.pi μ₀).real (nearestMeanTest N id m₀ m₁) -
        (Measure.pi μ₁).real (nearestMeanTest N id m₀ m₁) := by
  have hc (m : ℝ) : (‖(m + s) - (m - s)‖₊ / 2) ^ 2 = s ^ 2 := by
    ext
    simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
      NNReal.coe_ofNat]
    rw [show m + s - (m - s) = 2 * (s : ℝ) by ring, abs_of_nonneg (by positivity)]
    ring
  have hsub {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℝ}
      (hb : ∀ᵐ x ∂μ, x ∈ Set.Icc (m - s) (m + s)) (hm : ∫ x, x ∂μ = m) :
      HasSubgaussianMGF (fun x => id x - m) (s ^ 2) μ := by
    have h := hasSubgaussianMGF_of_mem_Icc (X := id) aemeasurable_id hb
    rw [hc] at h
    simpa [hm] using h
  exact one_sub_two_mul_le_measureReal_pi_nearestMeanTest_sub (by positivity) hΔ
    hw (fun j => hsub (hb₀ j) (hm₀ j)) (fun j => hsub (hb₁ j) (hm₁ j)) hδ (by exact_mod_cast hN)

/-- **The bracket in numbers.** Scalar traces with means `10⁻⁵` and `0` and Gaussian noise of
variance `10⁻⁶`: with `111000` traces the nearest-mean test has advantage at least `1/2`, and every
test with advantage at least `1/2` needs at least `10⁴` traces. -/
example {v : ℝ≥0} (hv : (v : ℝ) = 1 / 10 ^ 6) :
    ((1 / 2 : ℝ) ≤
      |(Measure.pi fun _ : Fin 111000 =>
            Measure.pi fun _ : Fin 1 => gaussianReal (1 / 10 ^ 5) v).real
          (nearestMeanTest 111000 (fun x => x 0) (1 / 10 ^ 5) 0) -
        (Measure.pi fun _ : Fin 111000 => Measure.pi fun _ : Fin 1 => gaussianReal 0 v).real
          (nearestMeanTest 111000 (fun x => x 0) (1 / 10 ^ 5) 0)|) ∧
    ∀ (N : ℕ) (A : Set (Fin N → Fin 1 → ℝ)), MeasurableSet A →
      (1 / 2 : ℝ) ≤
        |(Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin 1 => gaussianReal (1 / 10 ^ 5) v).real
            A -
          (Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin 1 => gaussianReal 0 v).real A| →
      10000 ≤ N := by
  have hv0 : 0 < v := by rw [← NNReal.coe_pos, hv]; norm_num
  have hw : (1 / 10 ^ 5 : ℝ) ≤ |(fun _ : Fin 1 => (1 / 10 ^ 5 : ℝ)) 0 - (fun _ => 0) 0| := by
    norm_num
  have ha : ∑ k : Fin 1, ((fun _ => (1 / 10 ^ 5 : ℝ)) k - (fun _ => 0) k) ^ 2 ≤
      (1 / 10 ^ 5 : ℝ) ^ 2 := by
    simp
  -- `ln 4 < 1.3875`, from `ln 2 < 0.6931471808`
  have log_four_lt : log (1 / (1 / 4)) < 1.3875 := by
    rw [show (1 : ℝ) / (1 / 4) = 2 ^ 2 by norm_num, log_pow]
    linarith [log_two_lt_d9]
  obtain ⟨hup, hlo⟩ := trace_count_bracket_pi_gaussianReal hv0 (t := 0) (by norm_num) hw ha
    (δ := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨?_, fun N A hA hadv => ?_⟩
  · have h := hup 111000 (by rw [hv]; nlinarith [log_four_lt])
    norm_num at h ⊢
    exact h
  · have h := hlo N A hA ((by norm_num : (1 : ℝ) - 2 * (1 / 4) = 1 / 2).trans_le hadv)
    rw [hv] at h
    have hN : (10000 : ℝ) ≤ N := by nlinarith
    exact_mod_cast hN

end Cslib.Probability.DistinguishingWitnessTests
