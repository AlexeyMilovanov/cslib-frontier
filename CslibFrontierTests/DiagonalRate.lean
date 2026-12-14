/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Geometry.DiagonalRate
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate

/-! # The diagonal rate of points in a ball

The normalization of the mean width: a unit segment, in any dimension, has mean width `1`, so the
patch formula gives a two-point set the length of the segment between its points. The
hypotheses `Cslib.DiagonalRate.Axioms` are witnessed non-vacuously on `ℝ` by the diameter
`δ A = max A - min A`, with concrete checks for positivity (`δ {0, 1} = 1`), strict monotonicity,
submodularity on intersecting non-nested sets `{0, 1}` and `{1, 2}`, and the Euclidean patch
formula on a unit segment.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DiagonalRate

open Cslib.DiagonalRate ProbabilityTheory MeasureTheory Real Finset
open scoped RealInnerProductSpace

private theorem integral_max_zero_inner_unit {k : ℕ} (u : EuclideanSpace ℝ (Fin k))
    (hu : ‖u‖ = 1) :
    √(2 * π) * ∫ x, max 0 ⟪u, x⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin k)) = 1 := by
  have hlaw : (stdGaussian (EuclideanSpace ℝ (Fin k))).map (fun x => ⟪u, x⟫) =
      gaussianReal 0 1 := stdGaussian_map_inner_unit hu
  rw [← integral_map (f := fun y => max 0 y) (by fun_prop) (by fun_prop), hlaw]
  have h := integral_max_sub_gaussianReal 0
  simp only [sub_zero, zero_mul, gaussianPDFReal_def] at h
  simp only [max_comm (0 : ℝ), h, NNReal.coe_one, mul_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, neg_zero, zero_div, exp_zero]
  exact mul_inv_cancel₀ (sqrt_pos.2 (by positivity)).ne'

-- A unit segment has mean width `1`: `√(2π) 𝔼 max(0, ⟨u, G⟩) = √(2π) φ(0) = 1`.
example {k : ℕ} (u : EuclideanSpace ℝ (Fin k)) (hu : ‖u‖ = 1) : meanWidth {0, u} = 1 := by
  rw [meanWidth, dite_eq_left (insert_nonempty _ _)]
  simp only [sup'_insert (H := singleton_nonempty u), sup'_singleton, inner_zero_left]
  exact integral_max_zero_inner_unit u hu

private noncomputable def diam (A : Finset ℝ) : ℝ :=
  if h : A.Nonempty then A.sup' h id - A.inf' h id else 0

private theorem diam_of_nonempty {A : Finset ℝ} (hA : A.Nonempty) :
    diam A = A.sup' hA id - A.inf' hA id :=
  dite_eq_left hA

private theorem diam_mono {S T : Finset ℝ} (hS : S.Nonempty) (hST : S ⊆ T) :
    diam S ≤ diam T := by
  have hT : T.Nonempty := hS.mono hST
  rw [diam_of_nonempty hS, diam_of_nonempty hT]
  have hsup : S.sup' hS id ≤ T.sup' hT id :=
    sup'_le hS id fun x hx => le_sup' (f := id) (hST hx)
  have hinf : T.inf' hT id ≤ S.inf' hS id :=
    le_inf' hS id fun x hx => inf'_le (f := id) (hST hx)
  linarith

private theorem diam_submod {S T : Finset ℝ} (hST : (S ∩ T).Nonempty) :
    diam (S ∪ T) + diam (S ∩ T) ≤ diam S + diam T := by
  have hS : S.Nonempty := hST.mono inter_subset_left
  have hT : T.Nonempty := hST.mono inter_subset_right
  have hU : (S ∪ T).Nonempty := hS.mono subset_union_left
  rw [diam_of_nonempty hU, diam_of_nonempty hST, diam_of_nonempty hS, diam_of_nonempty hT,
    sup'_union hS hT, inf'_union hS hT]
  have hsupI : (S ∩ T).sup' hST id ≤ min (S.sup' hS id) (T.sup' hT id) :=
    le_min (sup'_le hST id fun x hx => le_sup' (f := id) (inter_subset_left hx))
      (sup'_le hST id fun x hx => le_sup' (f := id) (inter_subset_right hx))
  have hinfI : max (S.inf' hS id) (T.inf' hT id) ≤ (S ∩ T).inf' hST id :=
    max_le (le_inf' hST id fun x hx => inf'_le (f := id) (inter_subset_left hx))
      (le_inf' hST id fun x hx => inf'_le (f := id) (inter_subset_right hx))
  linarith [max_add_min (S.sup' hS id) (T.sup' hT id), max_add_min (S.inf' hS id) (T.inf' hT id)]

private theorem eq_add_smul_of_dist_add {k : ℕ} {a b v : EuclideanSpace ℝ (Fin k)} {t d : ℝ}
    (hd : 0 < d) (hab : dist b a = d) (hva : dist v a = t) (hbv : dist b v = d - t) :
    v = a + t • (d⁻¹ • (b - a)) := by
  have hba : ‖b - a‖ = d := by rwa [← dist_eq_norm]
  have hv : ‖v - a‖ = t := by rwa [← dist_eq_norm]
  have hbv' : ‖(b - a) - (v - a)‖ = d - t := by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm]
    exact hbv
  have hsq1 := norm_sub_sq_real (b - a) (v - a)
  rw [hbv', hba, hv] at hsq1
  have hinner : ⟪b - a, v - a⟫ = d * t := by linarith
  set u := d⁻¹ • (b - a)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd.le), hba, inv_mul_cancel₀ hd.ne']
  have hinner_u : ⟪v - a, u⟫ = t := by
    rw [inner_smul_right, real_inner_comm, hinner, inv_mul_cancel_left₀ hd.ne']
  have hsq2 := norm_sub_sq_real (v - a) (t • u)
  rw [hv, inner_smul_right, hinner_u, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs] at hsq2
  have hzero : ‖(v - a) - t • u‖ = 0 := by nlinarith [norm_nonneg ((v - a) - t • u)]
  exact eq_add_of_sub_eq' (sub_eq_zero.1 (norm_eq_zero.1 hzero))

private theorem integrable_inner_stdGaussian {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    Integrable (fun x => ⟪v, x⟫) (stdGaussian (EuclideanSpace ℝ (Fin k))) := by
  have h : Integrable id ((stdGaussian (EuclideanSpace ℝ (Fin k))).map (fun x => ⟪v, x⟫)) := by
    rw [stdGaussian_map_inner]
    exact (memLp_id_gaussianReal 1).integrable le_rfl
  exact (integrable_map_measure h.aestronglyMeasurable (by fun_prop)).mp h

private theorem sup'_eq_inner_add_mul_max {k : ℕ} {V : Finset (EuclideanSpace ℝ (Fin k))}
    (hV : V.Nonempty) {a b u : EuclideanSpace ℝ (Fin k)} {d : ℝ} (ha : a ∈ V) (hb : b ∈ V)
    (t : EuclideanSpace ℝ (Fin k) → ℝ) (htd : t b = d)
    (ht : ∀ v ∈ V, 0 ≤ t v ∧ t v ≤ d ∧ v = a + t v • u) (x : EuclideanSpace ℝ (Fin k)) :
    V.sup' hV (fun v => ⟪v, x⟫) = ⟪a, x⟫ + d * max 0 ⟪u, x⟫ := by
  refine le_antisymm (sup'_le hV _ fun v hv => ?_) ?_
  · obtain ⟨h0, hle, hv_eq⟩ := ht v hv
    conv_lhs => rw [hv_eq]
    rw [inner_add_left, inner_smul_left]
    simp only [conj_trivial]
    rcases le_total 0 ⟪u, x⟫ with hux | hux
    · rw [max_eq_right hux]
      nlinarith
    · rw [max_eq_left hux, mul_zero]
      nlinarith
  · rcases le_total 0 ⟪u, x⟫ with hux | hux
    · rw [max_eq_right hux]
      have hbe := (ht b hb).2.2
      calc ⟪a, x⟫ + d * ⟪u, x⟫ = ⟪b, x⟫ := by
            conv_rhs => rw [hbe, htd, inner_add_left, inner_smul_left]
            simp
        _ ≤ V.sup' hV (fun v => ⟪v, x⟫) := le_sup' (fun v => ⟪v, x⟫) hb
    · rw [max_eq_left hux, mul_zero, add_zero]
      exact le_sup' (fun v => ⟪v, x⟫) ha

private theorem meanWidth_singleton {k : ℕ} (a : EuclideanSpace ℝ (Fin k)) :
    meanWidth {a} = 0 := by
  rw [meanWidth, dite_eq_left (singleton_nonempty a)]
  simp only [sup'_singleton]
  have h0 : ∫ x, ⟪a, x⟫ ∂stdGaussian _ = 0 := by
    simpa using integral_strongDual_stdGaussian (innerSL ℝ a)
  rw [h0, mul_zero]

private theorem diam_patch (k : ℕ) (C : Set (EuclideanSpace ℝ (Fin k)))
    (e : EuclideanSpace ℝ (Fin k) → ℝ) (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y)
    (V : Finset (EuclideanSpace ℝ (Fin k))) (hV : V.Nonempty) (hVC : ↑V ⊆ C) :
    diam (V.image e) = meanWidth V := by
  have hVe : (V.image e).Nonempty := hV.image e
  obtain ⟨ya, hya, hinf⟩ := exists_mem_eq_inf' hVe id
  obtain ⟨yb, hyb, hsup⟩ := exists_mem_eq_sup' hVe id
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hya
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hyb
  have hbounds (v : EuclideanSpace ℝ (Fin k)) (hv : v ∈ V) : e a ≤ e v ∧ e v ≤ e b :=
    ⟨by simpa [hinf] using inf'_le (f := id) (mem_image_of_mem e hv),
      by simpa [hsup] using le_sup' (f := id) (mem_image_of_mem e hv)⟩
  set d := e b - e a
  have hdiam : diam (V.image e) = d := by
    rw [diam_of_nonempty hVe, hsup, hinf]
    rfl
  have hd0 : 0 ≤ d := sub_nonneg.2 (hbounds b hb).1
  rcases hd0.eq_or_lt with hdzero | hd
  · have hV1 : V = {a} := eq_singleton_iff_unique_mem.2 ⟨ha, fun v hv => dist_eq_zero.1 <| by
      rw [← he v (hVC hv) a (hVC ha), Real.dist_eq]
      have ⟨h1, h2⟩ := hbounds v hv
      have : e v = e a := by linarith
      simp [this]⟩
    subst hV1
    rw [hdiam, ← hdzero, meanWidth_singleton]
  · have hab : dist b a = d := by
      rw [← he b (hVC hb) a (hVC ha), Real.dist_eq, abs_of_nonneg hd.le]
    set u := d⁻¹ • (b - a)
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd.le), ← dist_eq_norm, hab,
        inv_mul_cancel₀ hd.ne']
    have hline : ∀ v ∈ V, 0 ≤ e v - e a ∧ e v - e a ≤ d ∧ v = a + (e v - e a) • u := by
      intro v hv
      have ⟨h1, h2⟩ := hbounds v hv
      refine ⟨sub_nonneg.2 h1, by linarith, eq_add_smul_of_dist_add hd hab ?_ ?_⟩
      · rw [← he v (hVC hv) a (hVC ha), Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h1)]
      · rw [← he b (hVC hb) v (hVC hv), Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h2)]
        ring
    rw [hdiam, meanWidth, dite_eq_left hV]
    simp_rw [sup'_eq_inner_add_mul_max hV ha hb (fun v => e v - e a)
      (show e b - e a = d from rfl) hline]
    have hint_a : Integrable (fun x => ⟪a, x⟫) (stdGaussian (EuclideanSpace ℝ (Fin k))) :=
      integrable_inner_stdGaussian a
    have hint_u : Integrable (fun x => d * max 0 ⟪u, x⟫)
        (stdGaussian (EuclideanSpace ℝ (Fin k))) :=
      ((integrable_const (0 : ℝ)).sup (integrable_inner_stdGaussian u)).const_mul d
    rw [integral_add hint_a hint_u,
      show ∫ x, ⟪a, x⟫ ∂stdGaussian _ = 0 by
        simpa using integral_strongDual_stdGaussian (innerSL ℝ a),
      zero_add, integral_const_mul]
    calc d = d * (√(2 * π) * ∫ x, max 0 ⟪u, x⟫ ∂stdGaussian _) := by
          rw [integral_max_zero_inner_unit u hu, mul_one]
      _ = √(2 * π) * (d * ∫ x, max 0 ⟪u, x⟫ ∂stdGaussian _) := by ring

-- Non-vacuous witness of `Axioms` on `ℝ`: the diameter `δ A = max A - min A`.
private theorem diam_axioms : Axioms (X := ℝ) diam where
  mono _ _ hS hST := diam_mono hS hST
  submod _ _ hST := diam_submod hST
  patch k C _ e he V hV hVC := diam_patch k C e he V hV hVC

example :
    diam {0, 1} = 1 ∧
      0 < diam {0, 1} ∧
      diam {1, 2} = 1 ∧
      diam {0, 1} ≤ diam {0, 1, 2} ∧
      diam {0, 1} < diam {0, 1, 2} ∧
      diam ({0, 1} ∪ {1, 2}) + diam ({0, 1} ∩ {1, 2}) ≤ diam {0, 1} + diam {1, 2} ∧
      diam (({0, EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} :
        Finset (EuclideanSpace ℝ (Fin 1))).image fun x => x 0) =
        meanWidth ({0, EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} :
          Finset (EuclideanSpace ℝ (Fin 1))) := by
  have h01 : diam {0, 1} = 1 := by
    rw [diam_of_nonempty (by simp)]
    norm_num [sup'_insert, inf'_insert]
  have h12 : diam {1, 2} = 1 := by
    rw [diam_of_nonempty (by simp)]
    norm_num [sup'_insert, inf'_insert]
  have h012 : diam {0, 1, 2} = 2 := by
    rw [diam_of_nonempty (by simp)]
    norm_num [sup'_insert, inf'_insert]
  have hmono := diam_axioms.mono (S := ({0, 1} : Finset ℝ)) (T := {0, 1, 2}) (by simp) (by simp)
  have hsub := diam_axioms.submod (S := ({0, 1} : Finset ℝ)) (T := {1, 2}) ⟨1, by simp⟩
  have hpatch := diam_axioms.patch 1 Set.univ convex_univ
    (fun x : EuclideanSpace ℝ (Fin 1) => x 0)
    (fun x _ y _ => by simp [EuclideanSpace.dist_eq, Real.dist_eq, Real.sqrt_sq_eq_abs])
    ({0, EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} : Finset (EuclideanSpace ℝ (Fin 1)))
    (by simp) (Set.subset_univ _)
  exact ⟨h01, by linarith, h12, hmono, by linarith, hsub, hpatch⟩

end CslibFrontierTests.DiagonalRate
