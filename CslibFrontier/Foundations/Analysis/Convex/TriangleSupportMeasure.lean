/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Foundations.Analysis.Convex.TriangleSupport
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Triangle support functions determine sphere measures

In each open hemisphere, weight the measure by the positive defining linear form and
project to the affine hyperplane where that form is one. The weighted intersections of
hemispheres give every linear marginal of this projection. Uniqueness of characteristic
functions, radial normalization, and removal of the positive weight recover the measure.

`measure_eq_of_integral_onSphere_eq` proves uniqueness for finite measures in every
finite-dimensional real inner product space.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*, Approximation by triangle
  support functions][OpenAI2026EuclideanSpectrum]
-/

public section

open MeasureTheory Metric Set
open scoped RealInnerProductSpace ENNReal

namespace Cslib.TriangleSupport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "U" => sphere (0 : E) 1

private noncomputable def weight (v : E) (u : U) : ℝ≥0∞ := ENNReal.ofReal ⟪v, (u : E)⟫

private noncomputable def project (v : E) (u : U) : E := ⟪v, (u : E)⟫⁻¹ • (u : E)

omit [FiniteDimensional ℝ E] in
private theorem weight_measurable (v : E) : Measurable (weight v) := by
  unfold weight
  fun_prop

private theorem project_measurable (v : E) : Measurable (project v) := by
  unfold project
  fun_prop

private theorem inner_integrable (ρ : Measure U) [IsFiniteMeasure ρ] (v : E) :
    Integrable (fun u : U => ⟪v, (u : E)⟫) ρ :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)

private instance (ρ : Measure U) [IsFiniteMeasure ρ] (v : E) :
    IsFiniteMeasure (ρ.withDensity (weight v)) :=
  isFiniteMeasure_withDensity_ofReal (inner_integrable ρ v).hasFiniteIntegral

omit [FiniteDimensional ℝ E] in
private theorem weight_ae_pos (ρ : Measure U) (v : E) :
    ∀ᵐ (u : U) ∂ρ.withDensity (weight v), 0 < ⟪v, (u : E)⟫ := by
  rw [ae_withDensity_iff (weight_measurable v)]
  exact ae_of_all _ fun _ h => ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr h)

private theorem projected_tail (ρ : Measure U) [IsFiniteMeasure ρ] (v w : E) (t : ℝ) :
    ((ρ.withDensity (weight v)).map (fun u => ⟪project v u, w⟫)) (Ici t) =
      ENNReal.ofReal (∫ u in {u : U | 0 ≤ ⟪v, (u : E)⟫} ∩
        {u : U | 0 ≤ ⟪w - t • v, (u : E)⟫}, ⟪v, (u : E)⟫ ∂ρ) := by
  let H := {u : U | 0 ≤ ⟪v, (u : E)⟫} ∩ {u : U | 0 ≤ ⟪w - t • v, (u : E)⟫}
  have hm : MeasurableSet H := (measurableSet_le measurable_const (by fun_prop)).inter
    (measurableSet_le measurable_const (by fun_prop))
  have he : (fun u => ⟪project v u, w⟫) ⁻¹' Ici t =ᵐ[ρ.withDensity (weight v)] H := by
    filter_upwards [weight_ae_pos ρ v] with u hu
    change (t ≤ ⟪project v u, w⟫) ↔ (0 ≤ ⟪v, (u : E)⟫ ∧ 0 ≤ ⟪w - t • v, (u : E)⟫)
    rw [project, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      real_inner_comm (u : E) w, ← div_eq_inv_mul, le_div_iff₀ hu]
    constructor <;> intro h <;> grind
  have hf : Measurable (fun u => ⟪project v u, w⟫) :=
    (show Continuous (fun x : E => ⟪x, w⟫) by fun_prop).measurable.comp (project_measurable v)
  rw [Measure.map_apply hf measurableSet_Ici,
    measure_congr he, withDensity_apply _ hm, ofReal_integral_eq_lintegral_ofReal]
  · rfl
  · exact (inner_integrable ρ v).integrableOn
  · filter_upwards [ae_restrict_mem hm] with u hu
    exact hu.1

private theorem projected_eq (μ ν : Measure U) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b c : E, ∫ u, onSphere a b c u ∂μ = ∫ u, onSphere a b c u ∂ν) (v : E) :
    (μ.withDensity (weight v)).map (project v) = (ν.withDensity (weight v)).map (project v) := by
  apply Measure.ext_of_charFun
  funext w
  rw [charFun_map_eq_charFun_map_inner_one (project_measurable v).aemeasurable,
    charFun_map_eq_charFun_map_inner_one (project_measurable v).aemeasurable]
  congr 1
  apply Measure.ext_of_Ici
  intro t
  rw [projected_tail, projected_tail, setIntegral_weight_inter_hemisphere_eq μ ν h]

private theorem weighted_eq (μ ν : Measure U) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b c : E, ∫ u, onSphere a b c u ∂μ = ∫ u, onSphere a b c u ∂ν) (v : E) :
    μ.withDensity (weight v) = ν.withDensity (weight v) := by
  let normDir (x : E) := ‖x‖⁻¹ • x
  have hd : Measurable normDir := by dsimp [normDir]; fun_prop
  have hrec (ρ : Measure U) :
      ((ρ.withDensity (weight v)).map (project v)).map normDir =
        (ρ.withDensity (weight v)).map Subtype.val := by
    rw [Measure.map_map hd (project_measurable v)]
    apply Measure.map_congr
    filter_upwards [weight_ae_pos ρ v] with u hu
    simp [normDir, project, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hu).le,
      mem_sphere_zero_iff_norm.mp u.property, smul_smul, hu.ne']
  apply (MeasurableEmbedding.subtypeVal (Metric.isClosed_sphere.measurableSet)).map_injective
  rw [← hrec, ← hrec, projected_eq μ ν h]

private theorem restrict_hemisphere_eq (μ ν : Measure U) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b c : E, ∫ u, onSphere a b c u ∂μ = ∫ u, onSphere a b c u ∂ν) (v : E) :
    μ.restrict {u : U | 0 < ⟪v, (u : E)⟫} = ν.restrict {u : U | 0 < ⟪v, (u : E)⟫} := by
  let H := {u : U | 0 < ⟪v, (u : E)⟫}
  have hm : MeasurableSet H := measurableSet_lt measurable_const (by fun_prop)
  have hrec (ρ : Measure U) :
      (ρ.withDensity (weight v)).withDensity (weight v)⁻¹ = ρ.restrict H := by
    rw [← withDensity_mul ρ (weight_measurable v) (weight_measurable v).inv]
    rw [← withDensity_indicator_one hm]
    apply withDensity_congr_ae
    filter_upwards with u
    by_cases hu : 0 < ⟪v, (u : E)⟫
    · have hn := ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hu).ne' ENNReal.ofReal_ne_top
      simp [H, weight, hu, hn]
    · simp [Pi.mul_apply, H, weight, hu, ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hu)]
  rw [← hrec, ← hrec, weighted_eq μ ν h]

/-- Finite Borel measures on the Euclidean unit sphere are determined by the integrals of
triangle support functions, including degenerate triangles. -/
theorem measure_eq_of_integral_onSphere_eq (μ ν : Measure U) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (h : ∀ a b c : E, ∫ u, onSphere a b c u ∂μ = ∫ u, onSphere a b c u ∂ν) : μ = ν := by
  let H (v : E) := {u : U | 0 < ⟪v, (u : E)⟫}
  have hopen (v : E) : IsOpen (H v) := isOpen_lt continuous_const (by fun_prop)
  have hcov : univ ⊆ ⋃ v : E, H v := by
    intro u _
    apply mem_iUnion.mpr
    refine ⟨(u : E), ?_⟩
    change 0 < ⟪(u : E), (u : E)⟫
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.property]
    norm_num
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover H hopen hcov
  have he := Measure.restrict_biUnion_finset_congr.mpr fun v (_ : v ∈ F) =>
    restrict_hemisphere_eq μ ν h v
  change μ.restrict (⋃ v ∈ F, H v) = ν.restrict (⋃ v ∈ F, H v) at he
  simpa [univ_subset_iff.mp hF] using he

end Cslib.TriangleSupport
