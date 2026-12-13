/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Convex.TriangleSupport
import CslibFrontier.Foundations.Analysis.Convex.TriangleSupportMeasure
import CslibFrontier.Foundations.MeasureTheory.Integral.SignedRiesz
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Uniform density of triangle support functions

Finite real linear combinations of triangle support functions approximate all real
continuous functions on the unit sphere. Separation of the closed span gives a functional
represented by two finite measures. Agreement on triangles forces those measures to coincide.

## Main definitions

* `Cslib.TriangleSupport.continuousSupport` restricts triangle support to the unit sphere.

## Main results

* `Cslib.TriangleSupport.dense_span_continuousSupport` gives density in the uniform norm.
* `Cslib.TriangleSupport.exists_sum_triangles_approx` gives a single finite approximation
  valid in every unit direction.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*, Approximation by triangle
  support functions][OpenAI2026EuclideanSpectrum]
-/

public section

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

namespace Cslib.TriangleSupport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "U" => sphere (0 : E) 1

/-- The continuous support function of an ordered triple of points on unit directions. -/
@[expose] noncomputable def continuousSupport (p : E × E × E) : C(U, ℝ) :=
  let (a, b, c) := p
  ⟨onSphere a b c, by unfold onSphere; fun_prop⟩

variable [FiniteDimensional ℝ E]

variable (E) in
/-- Triangle support functions span a uniformly dense subspace of the continuous real
functions on the Euclidean unit sphere. -/
theorem dense_span_continuousSupport :
    Dense (Submodule.span ℝ (range (continuousSupport (E := E))) : Set C(U, ℝ)) := by
  let S := Submodule.span ℝ (range (continuousSupport (E := E)))
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply top_unique
  intro f _
  change f ∈ S.topologicalClosure
  by_contra hnot
  obtain ⟨L, r, hSr, hf⟩ := geometric_hahn_banach_closed_point S.topologicalClosure.convex
    S.isClosed_topologicalClosure hnot
  have hzero (g : C(U, ℝ)) (hg : g ∈ S.topologicalClosure) : L g = 0 := by
    by_contra hn
    have hh := hSr _ (S.topologicalClosure.smul_mem (r / L g) hg)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at hh
    exact hh.false
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨μ, ν, hμ, hν, hL⟩ := exists_measures_sub_integral L
  have hmeas : μ = ν := by
    apply measure_eq_of_integral_onSphere_eq
    intro a b c
    let p : E × E × E := (a, b, c)
    have hh := hzero (continuousSupport p)
      (S.le_topologicalClosure (Submodule.subset_span (mem_range_self p)))
    exact sub_eq_zero.mp ((hL (continuousSupport p)).symm.trans hh)
  have hf0 := hL f
  rw [hmeas, sub_self] at hf0
  have hr := hSr _ S.topologicalClosure.zero_mem
  rw [map_zero] at hr
  linarith

/-- Explicit finite signed triangle approximation, with a single error bound valid for all
directions on the unit sphere. -/
theorem exists_sum_triangles_approx (f : C(U, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (t : Fin n → ℝ) (a b c : Fin n → E), ∀ u : U,
      |f u - ∑ i, t i * onSphere (a i) (b i) (c i) u| < ε := by
  classical
  obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.mp (dense_span_continuousSupport E f) ε hε
  obtain ⟨w, hw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  let e := (Fintype.equivFin w.support).symm
  let p (i) : E × E × E := (e i).val
  refine ⟨_, fun i => w (p i), fun i => (p i).1, fun i => (p i).2.1, fun i => (p i).2.2, ?_⟩
  intro u
  have he : (∑ i, w (p i) • continuousSupport (p i)) = g := by
    let s (j : E × E × E) := w j • continuousSupport j
    calc
      _ = ∑ j : w.support, s j := e.sum_comp (fun j : w.support => s j)
      _ = ∑ j ∈ w.support, s j := Finset.sum_coe_sort w.support s
      _ = g := hw
  have hau := (f - g).norm_coe_le_norm u
  rw [dist_eq_norm] at hd
  refine lt_of_le_of_lt ?_ hd
  rw [← he] at hau ⊢
  simpa [continuousSupport, sum_apply, smul_eq_mul] using hau

end Cslib.TriangleSupport
