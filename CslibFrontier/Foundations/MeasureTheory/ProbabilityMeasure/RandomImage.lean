/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Finite mixtures of pushforwards of a probability measure

## Main definitions

* `randomImage` averages the pushforwards under a finite family of continuous maps.

## Main results

* `randomImage_toMeasure` gives the weighted sum of the pushforward measures.
* `randomImage_apply` computes the probability of a measurable event.
* `integral_randomImage` averages continuous observables on a compact target.
-/

public noncomputable section

open scoped NNReal BigOperators

namespace MeasureTheory.ProbabilityMeasure

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace X] [TopologicalSpace Y] [OpensMeasurableSpace X] [BorelSpace Y]
  {I : Type*} [Fintype I]

/-- Push forward under a finite random choice of continuous map, with fixed probabilities. -/
def randomImage (w : I → ℝ≥0) (hw : ∑ i, w i = 1) (f : I → C(X, Y)) :
    C(ProbabilityMeasure X, ProbabilityMeasure Y) where
  toFun μ :=
    let m : FiniteMeasure Y := ∑ i, w i • (μ.map (f i)).toFiniteMeasure
    ⟨m, isProbabilityMeasure_iff_real.2 (by
      have h : m.mass = 1 := by simpa [m, FiniteMeasure.mass, sum_apply] using hw
      simpa using! h)⟩
  continuous_toFun := (ProbabilityMeasure.toFiniteMeasure_isEmbedding Y).continuous_iff.mpr <|
    show Continuous (fun μ : ProbabilityMeasure X =>
        ∑ i, w i • (μ.map (f i)).toFiniteMeasure) from
      continuous_finsetSum _ fun i _ => (continuous_const (y := w i)).smul
        (ProbabilityMeasure.toFiniteMeasure_continuous.comp (ProbabilityMeasure.continuous_map
          (f i).continuous))

/-- The underlying measure of a finite random image. -/
theorem randomImage_toMeasure (w : I → ℝ≥0) (hw : ∑ i, w i = 1) (f : I → C(X, Y))
    (μ : ProbabilityMeasure X) :
    (randomImage w hw f μ : Measure Y) = ∑ i, w i • (μ : Measure X).map (f i) := by
  change ((∑ i, w i • (μ.map (f i)).toFiniteMeasure : FiniteMeasure Y) : Measure Y) = _
  simp [FiniteMeasure.toMeasure_smul]

/-- On measurable events the random image is the weighted sum of the preimage probabilities. -/
theorem randomImage_apply (w : I → ℝ≥0) (hw : ∑ i, w i = 1) (f : I → C(X, Y))
    (μ : ProbabilityMeasure X) {s : Set Y} (hs : MeasurableSet s) :
    randomImage w hw f μ s = ∑ i, w i * μ (f i ⁻¹' s) := by
  change (∑ i, w i • (μ.map (f i)).toFiniteMeasure) s = _
  simp [sum_apply, ProbabilityMeasure.map_apply _ (f _).continuous.measurable.aemeasurable hs]

/-- Integrate a continuous observable against a finite random image of continuous maps. -/
theorem integral_randomImage [CompactSpace Y] (w : I → ℝ≥0) (hw : ∑ i, w i = 1)
    (f : I → C(X, Y)) (μ : ProbabilityMeasure X) (g : C(Y, ℝ)) :
    ∫ y, g y ∂(randomImage w hw f μ : Measure Y) =
      ∑ i, (w i : ℝ) * ∫ x, g (f i x) ∂(μ : Measure X) := by
  rw [randomImage_toMeasure, integral_finsetSum_measure (s := Finset.univ)
    (μ := fun i => w i • (μ : Measure X).map (f i)) (fun i _ =>
    (g.continuous.integrable_of_hasCompactSupport (μ := (μ : Measure X).map (f i))
      (HasCompactSupport.of_compactSpace _)).smul_measure_nnreal)]
  simp only [integral_smul_nnreal_measure,
    integral_map_of_stronglyMeasurable (f _).continuous.measurable g.continuous.stronglyMeasurable,
    NNReal.smul_def, smul_eq_mul]

end MeasureTheory.ProbabilityMeasure
