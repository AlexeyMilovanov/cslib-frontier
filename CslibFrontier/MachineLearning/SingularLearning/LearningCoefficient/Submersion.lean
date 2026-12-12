/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Regular
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The learning coefficient of a squared distance to a value

For `G : E → F` with a strict derivative at `w`, the function `x ↦ ‖G x - G w‖ ^ 2` has at `w` a
local learning coefficient of at least half the rank of the derivative, with equality when the
derivative is surjective. The squared loss of a regression problem has this form at an exact fit,
up to a positive factor, with `G` the map from parameters to outputs.

The value at a surjective derivative is after an argument of [MAISA6, Section 4], in the remark
"Width is eventually free". The remark gives it for the output map of one network: near a
submersion point the zero set is a submanifold and the loss is comparable to the squared distance
to it. Here the map is arbitrary and the derivative is only assumed at the point. The proof
straightens `G` by a change of variables, without the implicit function theorem.

These are values of `learningCoeff`, the local exponent of the volume of the sublevel sets, taken
without a prior. They are not statements about the real log canonical threshold: that the two
agree is not proved in this library (cslib-frontier issue #8727).

The derivative at `w` has to be strict. On the plane let `G (x, y)` be `0` for `|x| ≤ y ^ 2` and `x`
elsewhere. Its derivative at the origin is surjective, but its zeros have positive area in every
ball about the origin, so the coefficient there is `0`.

## Main results

* `Cslib.MachineLearning.learningCoeff_comp_of_hasStrictFDerivAt`: invariance under a change of
  variables with invertible strict derivative.
* `Cslib.MachineLearning.learningCoeff_norm_sub_sq_of_hasStrictFDerivAt`: the value
  `finrank ℝ F / 2` where the derivative is surjective.
* `Cslib.MachineLearning.finrank_range_div_two_le_learningCoeff_norm_sub_sq`: the lower bound by
  half the rank of the derivative.

## References

* [*Does geometric simplicity force a legible mechanism? Singular geometry of modular
  addition*, agenda MAIS-A6, Section 4][MAISA6]
-/

public section

namespace Cslib.MachineLearning

open MeasureTheory Filter Topology Module Metric Set
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **Invariance under a change of variables.** If `f` has an invertible strict derivative at `w`,
then `K ∘ f` has at `w` the local learning coefficient that `K` has at `f w`. Nothing is assumed
of `K`. -/
theorem learningCoeff_comp_of_hasStrictFDerivAt {f : E → E} {f' : E ≃L[ℝ] E} {w : E}
    (hf : HasStrictFDerivAt f (f' : E →L[ℝ] E) w) (K : E → ℝ) :
    learningCoeff (K ∘ f) w = learningCoeff K (f w) := by
  have hdet : 0 < |(f' : E →L[ℝ] E).det| :=
    abs_pos.2 (LinearEquiv.isUnit_det' f'.toLinearEquiv).ne_zero
  set d : ℝ≥0 := Real.toNNReal |(f' : E →L[ℝ] E).det| with hd
  have hd0 : 0 < d := Real.toNNReal_pos.2 hdet
  have hup := addHaar_image_le_mul_of_det_lt volume (f' : E →L[ℝ] E) (m := d + 1)
    (by rw [ENNReal.ofReal, ← hd]; exact_mod_cast lt_add_one d)
  have hlow := mul_le_addHaar_image_of_lt_det volume (f' : E →L[ℝ] E) (m := d / 2)
    (by rw [ENNReal.ofReal, ← hd]; exact_mod_cast half_lt_self hd0)
  obtain ⟨δ, ⟨h1, h2⟩, hδ⟩ := ((hup.and hlow).and self_mem_nhdsWithin).exists
  obtain ⟨s, hs, happ⟩ := hf.approximates_deriv_on_nhds (c := δ) (Or.inr hδ)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.1 hs
  apply le_antisymm
  · rw [learningCoeff_le_iff]
    intro r hr
    have hr1 : 0 < min r r₀ := lt_min hr hr₀
    have him : f '' ball w (min r r₀) ∈ 𝓝 (f w) := by
      rw [← hf.map_nhds_eq_of_equiv]; exact image_mem_map (ball_mem_nhds w hr1)
    obtain ⟨r', hr', hsub⟩ := Metric.mem_nhds_iff.1 him
    refine (volumeExponent_anti _ w (min_le_left r r₀)).trans
      (le_trans ?_ (volumeExponent_le_learningCoeff K (f w) hr'))
    refine volumeExponent_le_of_sublevelVolume_le one_pos (D := (d + 1 : ℝ≥0)) ENNReal.coe_ne_top
      (.of_forall fun ε => ?_)
    rw [one_mul]
    refine le_trans (measure_mono ?_) (h1 _ f (happ.mono_set
      (inter_subset_left.trans ((ball_subset_ball (min_le_right r r₀)).trans hball))))
    rintro y ⟨hy, hKy⟩
    obtain ⟨x, hx, rfl⟩ := hsub hy
    exact ⟨x, ⟨hx, hKy⟩, rfl⟩
  · rw [learningCoeff_le_iff]
    intro r hr
    obtain ⟨t, ht, htb⟩ := Metric.mem_nhds_iff.1 (hf.continuousAt (ball_mem_nhds (f w) hr))
    have hr1 : 0 < min t r₀ := lt_min ht hr₀
    refine le_trans ?_ (volumeExponent_le_learningCoeff (K ∘ f) w hr1)
    have hc0 : ((d / 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (half_pos hd0).ne'
    refine volumeExponent_le_of_sublevelVolume_le one_pos (D := ((d / 2 : ℝ≥0) : ℝ≥0∞)⁻¹)
      (ENNReal.inv_ne_top.2 hc0) (.of_forall fun ε => ?_)
    rw [one_mul, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hc0)
      (Or.inl ENNReal.coe_ne_top), mul_comm]
    refine le_trans (h2 _ f (happ.mono_set
      (inter_subset_left.trans ((ball_subset_ball (min_le_right t r₀)).trans hball))))
      (measure_mono ?_)
    rintro _ ⟨x, ⟨hx, hKx⟩, rfl⟩
    exact ⟨htb (ball_subset_ball (min_le_left t r₀) hx), hKx⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For a surjective linear map `L`, in coordinates `F × ker L` the sublevel sets near `w` lie
between products of a ball in `F` and a ball in `ker L`. -/
private theorem learningCoeff_norm_sub_sq_linear {L : E →L[ℝ] F}
    (hL : Function.Surjective L) (w : E) :
    learningCoeff (fun x => ‖L x - L w‖ ^ 2) w = (((finrank ℝ F : ℝ) / 2 : ℝ) : EReal) := by
  have : FiniteDimensional ℝ F := Module.Finite.of_surjective (L : E →ₗ[ℝ] F) hL
  obtain ⟨R, hR⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hL)
  let e := ContinuousLinearEquiv.equivOfRightInverse L R fun u => by
    simpa using DFunLike.congr_fun hR u
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  let : MeasureSpace F := ⟨Measure.addHaar⟩
  have : (volume : Measure F).IsAddHaarMeasure := inferInstanceAs (Measure.addHaar).IsAddHaarMeasure
  let N := LinearMap.ker (L : E →ₗ[ℝ] F)
  let κ : Measure N := Measure.addHaar
  have : (Measure.map e volume).IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ≥0, c ≠ 0 ∧ Measure.map e volume = c • (volume.prod κ) :=
    ⟨_, (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne',
      Measure.isAddLeftInvariant_eq_smul _ _⟩
  have hvol (A : Set F) (B : Set N) : volume (e ⁻¹' (A ×ˢ B)) = c * (volume A * κ B) := by
    have h := e.toHomeomorph.toMeasurableEquiv.map_apply (μ := volume) (A ×ˢ B)
    change Measure.map e volume _ = volume (e ⁻¹' _) at h
    rw [← h, hc, smul_apply, Measure.prod_prod]; rfl
  rw [← learningCoeff_norm_sub_sq (L w)]
  apply le_antisymm
  · rw [learningCoeff_le_iff]
    intro r hr
    have hnhds : e.symm ⁻¹' ball w r ∈ 𝓝 (e w) :=
      e.symm.continuous.continuousAt (by simpa using ball_mem_nhds w hr)
    obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.1 hnhds
    refine le_trans ?_ (volumeExponent_le_learningCoeff _ (L w) hρ)
    have hB0 : κ (ball (e w).2 ρ) ≠ 0 := (measure_ball_pos κ _ hρ).ne'
    have hcne : (c : ℝ≥0∞) * κ (ball (e w).2 ρ) ≠ 0 := mul_ne_zero (by exact_mod_cast hc0) hB0
    refine volumeExponent_le_of_sublevelVolume_le one_pos (D := (c * κ (ball (e w).2 ρ))⁻¹)
      (ENNReal.inv_ne_top.2 hcne) (.of_forall fun ε => ?_)
    rw [one_mul, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hcne)
      (Or.inl (ENNReal.mul_ne_top ENNReal.coe_ne_top measure_ball_lt_top.ne))]
    calc _ = volume (e ⁻¹' ((ball (L w) ρ ∩ {u | ‖u - L w‖ ^ 2 ≤ ε}) ×ˢ ball (e w).2 ρ)) := by
          rw [hvol, sublevelVolume]; ring
      _ ≤ _ := measure_mono ?_
    rintro x ⟨⟨hx1, hx2⟩, hx3⟩
    have h1 : e x ∈ ball (e w) ρ := by
      rw [← Prod.mk.eta (p := e w), ← ball_prod_same]
      exact ⟨hx1, hx3⟩
    exact ⟨by simpa using hsub h1, hx2⟩
  · rw [learningCoeff_le_iff]
    intro r hr
    obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.1
      (e.continuous.continuousAt (ball_mem_nhds (e w) hr))
    refine le_trans ?_ (volumeExponent_le_learningCoeff _ w hρ)
    refine volumeExponent_le_of_sublevelVolume_le one_pos (D := c * κ (ball (e w).2 r))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top measure_ball_lt_top.ne) (.of_forall fun ε => ?_)
    rw [one_mul]
    calc _ ≤ volume (e ⁻¹' ((ball (L w) r ∩ {u | ‖u - L w‖ ^ 2 ≤ ε}) ×ˢ ball (e w).2 r)) :=
          measure_mono fun x hx => ?_
      _ = _ := by rw [hvol, sublevelVolume]; ring
    have h1 : e x ∈ ball (e w) r := hsub hx.1
    rw [← Prod.mk.eta (p := e w), ← ball_prod_same] at h1
    exact ⟨⟨h1.1, hx.2⟩, h1.2⟩

/-- **A submersion point.** If `G` has a surjective strict derivative at `w`, then
`x ↦ ‖G x - G w‖ ^ 2` has local learning coefficient `finrank ℝ F / 2` at `w`: half the dimension of
the target, whatever the dimension of the source. The norm on `F` is arbitrary. At `G = id` this is
`learningCoeff_norm_sub_sq`. -/
theorem learningCoeff_norm_sub_sq_of_hasStrictFDerivAt {G : E → F}
    {G' : E →L[ℝ] F} {w : E} (hG : HasStrictFDerivAt G G' w) (hsurj : Function.Surjective G') :
    learningCoeff (fun x => ‖G x - G w‖ ^ 2) w = (((finrank ℝ F : ℝ) / 2 : ℝ) : EReal) := by
  have : FiniteDimensional ℝ F := Module.Finite.of_surjective (G' : E →ₗ[ℝ] F) hsurj
  obtain ⟨R, hR⟩ := G'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hsurj)
  have hR' (u : F) : G' (R u) = u := by simpa using DFunLike.congr_fun hR u
  -- `f x = x + R (G x - G w - G' (x - w))` straightens `G`
  set f : E → E := fun x => x + R (G x - G w - G' (x - w)) with hfdef
  have hf : HasStrictFDerivAt f ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) w := by
    have h1 := (hasStrictFDerivAt_id w).add (R.hasStrictFDerivAt.comp w
      ((hG.sub_const (G w)).sub (G'.hasStrictFDerivAt.comp w
        ((hasStrictFDerivAt_id w).sub_const w))))
    refine h1.congr_fderiv ?_
    ext v; simp
  have hfw : f w = w := by simp [hfdef]
  have hGf (x : E) : G x - G w = G' (f x) - G' (f w) := by
    rw [hfw]; simp only [hfdef, map_add, hR', map_sub]; abel
  have := learningCoeff_comp_of_hasStrictFDerivAt hf (fun y => ‖G' y - G' (f w)‖ ^ 2)
  rw [learningCoeff_norm_sub_sq_linear hsurj] at this
  rw [← this]
  simp only [Function.comp_def, hGf]

/-- **The rank bound.** If `G` has a strict derivative at `w`, the local learning coefficient of
`x ↦ ‖G x - G w‖ ^ 2` at `w` is at least half the rank of that derivative. It is an equality at a
submersion point (`learningCoeff_norm_sub_sq_of_hasStrictFDerivAt`). -/
theorem finrank_range_div_two_le_learningCoeff_norm_sub_sq {G : E → F}
    {G' : E →L[ℝ] F} {w : E} (hG : HasStrictFDerivAt G G' w) :
    (((finrank ℝ (LinearMap.range (G' : E →ₗ[ℝ] F)) : ℝ) / 2 : ℝ) : EReal) ≤
      learningCoeff (fun x => ‖G x - G w‖ ^ 2) w := by
  set V := LinearMap.range (G' : E →ₗ[ℝ] F)
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional V
  have hs : HasStrictFDerivAt (fun x => P (G x)) (P ∘L G') w := P.hasStrictFDerivAt.comp w hG
  have hsurj : Function.Surjective (P ∘L G') := by
    rintro ⟨_, v, rfl⟩
    exact ⟨v, hP ⟨_, v, rfl⟩⟩
  rw [← learningCoeff_norm_sub_sq_of_hasStrictFDerivAt hs hsurj]
  refine learningCoeff_le_of_le (C := ‖P‖ ^ 2 + 1) (by positivity) (.of_forall fun x => ?_)
  have h1 : ‖P (G x) - P (G w)‖ ≤ ‖P‖ * ‖G x - G w‖ := by rw [← map_sub]; exact P.le_opNorm _
  calc ‖P (G x) - P (G w)‖ ^ 2 ≤ (‖P‖ * ‖G x - G w‖) ^ 2 := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg ‖G x - G w‖]
end Cslib.MachineLearning
