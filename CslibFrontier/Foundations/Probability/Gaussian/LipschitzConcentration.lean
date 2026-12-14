/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, Prékopa–Leindler and Gaussian Lipschitz concentration)

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.SubGaussian
import CslibFrontier.Foundations.Probability.Gaussian.Standard
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Prékopa–Leindler inequality and Gaussian Lipschitz concentration

This file proves the Prékopa–Leindler inequality on finite-dimensional real inner product spaces
(`MeasureTheory.prekopa_leindler`), its Gaussian specialization
(`ProbabilityTheory.prekopa_leindler_stdGaussian`), the product factorization of `stdGaussian` on
`WithLp 2 (F₁ × F₂)` (`ProbabilityTheory.measurePreserving_ofLp_stdGaussian`), sharp sub-Gaussian
concentration of Lipschitz functions under `stdGaussian E`
(`ProbabilityTheory.hasSubgaussianMGF_stdGaussian`), strict sub-Gaussian Chernoff tails
(`ProbabilityTheory.HasSubgaussianMGF.measure_ge_lt`), and directional Stein integration by parts
(`ProbabilityTheory.integral_mul_inner_stdGaussian`).

Adapted natively to Mathlib's `ProbabilityTheory.stdGaussian`, `HasSubgaussianMGF`, and
`HasLineDerivAt` from `anthropics/formal-math` (commit `6bb031d7`, used for Paper 4, §2.3,
Lemma 2.8(c)).

## Main results

* `MeasureTheory.prekopa_leindler`: the Prékopa–Leindler inequality on finite-dimensional real inner
  product spaces.
* `ProbabilityTheory.stdGaussian_eq_withDensity`: canonical Lebesgue density of `stdGaussian E`.
* `ProbabilityTheory.measurePreserving_ofLp_stdGaussian`: product factorization of `stdGaussian`
  on `WithLp 2 (F₁ × F₂)`.
* `ProbabilityTheory.prekopa_leindler_stdGaussian`: Prékopa–Leindler with quadratic transport for
  `stdGaussian E`.
* `ProbabilityTheory.integrable_of_lipschitz_stdGaussian`: every Lipschitz function is integrable
  under `stdGaussian E`.
* `ProbabilityTheory.hasSubgaussianMGF_stdGaussian`: sharp Gaussian Lipschitz concentration
  (variance proxy `K ^ 2`).
* `ProbabilityTheory.HasSubgaussianMGF.measure_ge_lt`: strict Chernoff upper tail bound
  `< exp (-t ^ 2 / (2 * c))` for any sub-Gaussian random variable with `0 < c`, `0 < t`.
* `ProbabilityTheory.integral_mul_inner_stdGaussian`: directional Stein integration by parts under
  `stdGaussian E`.
-/

public section

open MeasureTheory Real Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

section PrekopaLeindler

private theorem brunnMinkowski_compact {K L C : Set ℝ} (hK : IsCompact K) (hL : IsCompact L)
    (hK0 : K.Nonempty) (hL0 : L.Nonempty) (h : ∀ x ∈ K, ∀ y ∈ L, x + y ∈ C) :
    volume K + volume L ≤ volume C := by
  obtain ⟨k, hk, hk'⟩ := hK.exists_isGreatest hK0
  obtain ⟨l, hl, hl'⟩ := hL.exists_isLeast hL0
  rw [← measure_preimage_add_right volume (-l) K, ← measure_preimage_add_right volume (-k) L,
    ← measure_union₀ (hL.measurableSet.preimage (by fun_prop)).nullMeasurableSet]
  · refine measure_mono ?_
    rintro z (hz | hz)
    · simpa using h _ hz _ hl
    · simpa using h _ hk _ hz
  · refine measure_mono_null (fun z hz => ?_) (measure_singleton (k + l))
    have hleft := hk' hz.1
    have hright := hl' hz.2
    simp only [mem_singleton_iff] at *
    linarith

private theorem brunnMinkowski_real {A B C : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA0 : A.Nonempty) (hB0 : B.Nonempty) (h : ∀ x ∈ A, ∀ y ∈ B, x + y ∈ C) :
    volume A + volume B ≤ volume C := by
  obtain ⟨x, hx⟩ := hA0
  obtain ⟨y, hy⟩ := hB0
  rw [hA.measure_eq_iSup_isCompact, hB.measure_eq_iSup_isCompact]
  simp only [iSup_and', iSup_subtype']
  have : Nonempty {K : Set ℝ // K ⊆ A ∧ IsCompact K} := ⟨⟨∅, by simp⟩⟩
  have : Nonempty {K : Set ℝ // K ⊆ B ∧ IsCompact K} := ⟨⟨∅, by simp⟩⟩
  refine ENNReal.iSup_add_iSup_le fun K L => ?_
  refine le_trans ?_ (brunnMinkowski_compact (K.property.2.insert x) (L.property.2.insert y)
    (by simp) (by simp) fun u hu v hv =>
      h u (insert_subset hx K.property.1 hu) v (insert_subset hy L.property.1 hv))
  gcongr <;> exact subset_insert _ _

private theorem brunnMinkowski_smul {A B C : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA0 : A.Nonempty) (hB0 : B.Nonempty) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ x ∈ A, ∀ y ∈ B, a • x + b • y ∈ C) :
    ENNReal.ofReal a * volume A + ENNReal.ofReal b * volume B ≤ volume C := by
  have hbm := brunnMinkowski_real (C := C) (hA.const_smul₀ a) (hB.const_smul₀ b)
    hA0.smul_set hB0.smul_set (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact h x hx y hy)
  simpa [Measure.addHaar_smul, abs_of_pos, ha, hb] using hbm

private theorem lintegral_min_one_eq_layer {u : ℝ → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ x, min (u x) 1 = ∫⁻ t in Ioi 0, volume {x | ENNReal.ofReal t < min (u x) 1} := by
  have hne (x) : min (u x) 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hcake := lintegral_eq_lintegral_meas_lt volume (f := fun x => (min (u x) 1).toReal)
    (.of_forall fun _ => ENNReal.toReal_nonneg) (by fun_prop)
  simp only [ENNReal.ofReal_toReal (hne _)] at hcake
  rw [hcake]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt ht) (hne _)]

private theorem ennreal_amgm (x y : ℝ≥0∞) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    x ^ a * y ^ b ≤ ENNReal.ofReal a * x + ENNReal.ofReal b * y := by
  simpa [← ENNReal.rpow_mul, ha.ne', hb.ne', ENNReal.ofReal_inv_of_pos, ha, hb,
    div_eq_mul_inv, mul_comm] using
    ENNReal.young_inequality (x ^ a) (y ^ b) (Real.HolderConjugate.inv_inv ha hb hab)

private theorem prekopa_line_normalized {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf1 : ⨆ x, f x = 1) (hg1 : ⨆ x, g x = 1)
    (H : ∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y)) :
    (∫⁻ x, f x) ^ a * (∫⁻ x, g x) ^ b ≤ ∫⁻ x, h x := by
  have ef (x) : f x = min (f x) 1 := (min_eq_left (hf1 ▸ le_iSup f x)).symm
  have eg (x) : g x = min (g x) 1 := (min_eq_left (hg1 ▸ le_iSup g x)).symm
  have hm {u : ℝ → ℝ≥0∞} : Measurable fun t : ℝ => volume {x | ENNReal.ofReal t < min (u x) 1} :=
    Antitone.measurable fun s t hst =>
      measure_mono fun x hx => (ENNReal.ofReal_le_ofReal hst).trans_lt hx
  refine (ennreal_amgm _ _ ha hb hab).trans
    (le_trans ?_ (lintegral_mono fun x => min_le_left (h x) 1))
  rw [lintegral_congr ef, lintegral_congr eg, lintegral_min_one_eq_layer hf,
    lintegral_min_one_eq_layer hg, lintegral_min_one_eq_layer hh,
    ← lintegral_const_mul _ hm, ← lintegral_const_mul _ hm,
    ← lintegral_add_left (hm.const_mul _)]
  refine setLIntegral_mono hm fun t ht => ?_
  by_cases h1 : ENNReal.ofReal t < 1
  · refine brunnMinkowski_smul (measurableSet_lt measurable_const (by fun_prop))
      (measurableSet_lt measurable_const (by fun_prop)) ?_ ?_ ha hb
      fun x hx y hy => lt_min (lt_of_lt_of_le ?_ (H x y)) h1
    · simpa only [← ef, Set.Nonempty, mem_ofPred_eq, ← lt_iSup_iff, hf1]
    · simpa only [← eg, Set.Nonempty, mem_ofPred_eq, ← lt_iSup_iff, hg1]
    · have h0 : ENNReal.ofReal t ≠ 0 := by simpa using ht
      rw [← ENNReal.rpow_one (ENNReal.ofReal t), ← hab,
        ENNReal.rpow_add _ _ h0 ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_mul (ENNReal.rpow_lt_rpow (lt_min_iff.1 hx).1 ha)
        (ENNReal.rpow_lt_rpow (lt_min_iff.1 hy).1 hb)
  · simp [h1]

private theorem prekopa_line_bounded {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf1 : ⨆ x, f x ≠ ⊤) (hg1 : ⨆ x, g x ≠ ⊤)
    (H : ∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y)) :
    (∫⁻ x, f x) ^ a * (∫⁻ x, g x) ^ b ≤ ∫⁻ x, h x := by
  by_cases hf0 : ⨆ x, f x = 0
  · simp [ENNReal.iSup_eq_zero.1 hf0, ha]
  by_cases hg0 : ⨆ x, g x = 0
  · simp [ENNReal.iSup_eq_zero.1 hg0, hb]
  set F := ⨆ x, f x
  set G := ⨆ x, g x
  have hscaled := prekopa_line_normalized ha hb hab
    (f := fun x => F⁻¹ * f x) (g := fun x => G⁻¹ * g x) (h := fun x => F⁻¹ ^ a * G⁻¹ ^ b * h x)
    (by fun_prop) (by fun_prop) (by fun_prop)
    (by rw [← ENNReal.mul_iSup, ENNReal.inv_mul_cancel hf0 hf1])
    (by rw [← ENNReal.mul_iSup, ENNReal.inv_mul_cancel hg0 hg1]) fun x y => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le, ENNReal.mul_rpow_of_nonneg _ _ hb.le,
        mul_mul_mul_comm]
      gcongr
      exact H x y
  rw [lintegral_const_mul _ hf, lintegral_const_mul _ hg, lintegral_const_mul _ hh,
    ENNReal.mul_rpow_of_nonneg _ _ ha.le, ENNReal.mul_rpow_of_nonneg _ _ hb.le,
    mul_mul_mul_comm] at hscaled
  refine (ENNReal.mul_le_mul_iff_right ?_ ?_).1 hscaled
  · simp [hf1, hg1, ha, hb, ha.not_gt, hb.not_gt]
  · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ha.le (by simpa))
      (ENNReal.rpow_ne_top_of_nonneg hb.le (by simpa))

private def PrekopaLeindler {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    (μ : Measure E) (a b : ℝ) : Prop :=
  ∀ f g h : E → ℝ≥0∞, Measurable f → Measurable g → Measurable h →
    (∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y)) →
    (∫⁻ x, f x ∂μ) ^ a * (∫⁻ x, g x ∂μ) ^ b ≤ ∫⁻ x, h x ∂μ

private theorem lintegral_rpow_mul_le_of_min {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {c : ℝ≥0∞} (h : ∀ n : ℕ, (∫⁻ x, min (f x) n ∂μ) ^ a * (∫⁻ x, min (g x) n ∂μ) ^ b ≤ c) :
    (∫⁻ x, f x ∂μ) ^ a * (∫⁻ x, g x ∂μ) ^ b ≤ c := by
  have hlim {u : α → ℝ≥0∞} (hu : Measurable u) :
      Tendsto (fun n : ℕ => ∫⁻ x, min (u x) n ∂μ) atTop (𝓝 (∫⁻ x, u x ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n => by fun_prop)
      (.of_forall fun x m n hmn => min_le_min_left _ (by exact_mod_cast hmn))
      (.of_forall fun x => ?_)
    simpa using (tendsto_const_nhds (x := u x)).min ENNReal.tendsto_nat_nhds_top
  by_cases hf0 : ∫⁻ x, f x ∂μ = 0
  · simp [hf0, ha]
  by_cases hg0 : ∫⁻ x, g x ∂μ = 0
  · simp [hg0, hb]
  exact le_of_tendsto'
    (ENNReal.Tendsto.mul ((hlim hf).ennrpow_const a) (.inl (by simp [hf0, ha.not_gt]))
      ((hlim hg).ennrpow_const b) (.inl (by simp [hg0, hb.not_gt]))) h

private theorem prekopaLeindler_real {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    PrekopaLeindler (volume : Measure ℝ) a b := by
  intro f g h hf hg hh H
  have hbd (u : ℝ → ℝ≥0∞) (n : ℕ) : ⨆ x, min (u x) n ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (iSup_le fun _ => min_le_right _ _)
  refine lintegral_rpow_mul_le_of_min hf hg ha hb fun n => ?_
  refine prekopa_line_bounded ha hb hab (by fun_prop) (by fun_prop) hh (hbd f n) (hbd g n)
    fun x y => le_trans ?_ (H x y)
  gcongr <;> exact min_le_left _ _

private theorem PrekopaLeindler.map {E F : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    [AddCommGroup F] [Module ℝ F] [MeasurableSpace F] {μ : Measure E} {ν : Measure F} {a b : ℝ}
    (h : PrekopaLeindler μ a b) {φ : E → F} (hφ : MeasurePreserving φ μ ν)
    (hl : ∀ x y, φ (a • x + b • y) = a • φ x + b • φ y) : PrekopaLeindler ν a b :=
  fun f g k hf hg hk H => by
    rw [← hφ.lintegral_comp hf, ← hφ.lintegral_comp hg, ← hφ.lintegral_comp hk]
    exact h _ _ _ (hf.comp hφ.measurable) (hg.comp hφ.measurable) (hk.comp hφ.measurable)
      fun x y => by simpa [hl] using H _ _

private theorem PrekopaLeindler.prod {E F : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    [AddCommGroup F] [Module ℝ F] [MeasurableSpace F] {μ : Measure E} {ν : Measure F} {a b : ℝ}
    [SFinite ν] (h : PrekopaLeindler μ a b) (h' : PrekopaLeindler ν a b) :
    PrekopaLeindler (μ.prod ν) a b :=
  fun f g k hf hg hk H => by
    rw [lintegral_prod _ hf.aemeasurable, lintegral_prod _ hg.aemeasurable,
      lintegral_prod _ hk.aemeasurable]
    exact h _ _ _ hf.lintegral_prod_right' hg.lintegral_prod_right' hk.lintegral_prod_right'
      fun x y => h' _ _ _ (by fun_prop) (by fun_prop) (by fun_prop) fun z w => H (x, z) (y, w)

private theorem prekopaLeindler_pi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    ∀ n : ℕ, PrekopaLeindler (volume : Measure (Fin n → ℝ)) a b
  | 0 => by
    have hdir : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac 0 := by
      rw [volume_pi, Measure.pi_of_empty _ 0]
    rw [hdir]
    intro f g h _ _ _ H
    simpa using H 0 0
  | n + 1 => by
    have hcons : MeasurePreserving
        (fun x : ℝ × (Fin n → ℝ) => (Fin.cons x.1 x.2 : Fin (n + 1) → ℝ))
        (volume.prod (volume : Measure (Fin n → ℝ))) volume := by
      have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ))
        0).symm
      simpa [volume_pi, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv] using hp
    refine ((prekopaLeindler_real ha hb hab).prod (prekopaLeindler_pi ha hb hab n)).map hcons ?_
    intro x y
    ext i
    refine Fin.cases ?_ ?_ i <;> simp

/-- Prékopa–Leindler inequality on a finite-dimensional real inner product space: if
`f x ^ a * g y ^ b ≤ h (a • x + b • y)` for `a, b > 0` with `a + b = 1`, then
`(∫⁻ x, f x) ^ a * (∫⁻ x, g x) ^ b ≤ ∫⁻ x, h x`. -/
theorem prekopa_leindler {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f g h : E → ℝ≥0∞}
    (hh : AEMeasurable h) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (combo : ∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y)) :
    (∫⁻ x, f x) ^ a * (∫⁻ x, g x) ^ b ≤ ∫⁻ x, h x := by
  classical
  have hvol : PrekopaLeindler (volume : Measure E) a b :=
    ((prekopaLeindler_pi ha hb hab _).map (PiLp.volume_preserving_toLp _) (by simp)).map
      (stdOrthonormalBasis ℝ E).measurePreserving_repr_symm (by simp)
  obtain ⟨f', f_meas, f_le, f_eq⟩ := exists_measurable_le_lintegral_eq volume f
  obtain ⟨g', g_meas, g_le, g_eq⟩ := exists_measurable_le_lintegral_eq volume g
  obtain ⟨N, bad, N_meas, hnull⟩ := exists_measurable_superset_of_null (ae_iff.1 hh.ae_eq_mk)
  have hagree {x : E} (hx : x ∉ N) : N.piecewise ⊤ (hh.mk h) x = h x := by
    rw [piecewise_eq_of_notMem _ _ _ hx]
    exact (not_not.1 fun hne => hx (bad hne)).symm
  have hle (x : E) : h x ≤ N.piecewise ⊤ (hh.mk h) x := by
    by_cases hx : x ∈ N
    · simp [hx]
    · exact (hagree hx).ge
  calc (∫⁻ x, f x) ^ a * (∫⁻ x, g x) ^ b
      = (∫⁻ x, f' x) ^ a * (∫⁻ x, g' x) ^ b := by rw [f_eq, g_eq]
    _ ≤ ∫⁻ x, N.piecewise ⊤ (hh.mk h) x :=
        hvol _ _ _ f_meas g_meas (.piecewise N_meas measurable_const hh.measurable_mk) fun x y =>
          le_trans (mul_le_mul (ENNReal.rpow_le_rpow (f_le x) ha.le)
            (ENNReal.rpow_le_rpow (g_le y) hb.le) zero_le zero_le) ((combo x y).trans (hle _))
    _ = ∫⁻ x, h x :=
        lintegral_congr_ae ((measure_eq_zero_iff_ae_notMem.1 hnull).mono fun _ => hagree)

end PrekopaLeindler

end MeasureTheory

namespace ProbabilityTheory

section GaussianConcentration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Canonical Lebesgue density representation of `stdGaussian E`:
`d(stdGaussian E)(x) = (2π)^{-d/2} exp(-‖x‖² / 2) dx`. -/
theorem stdGaussian_eq_withDensity :
    stdGaussian E = volume.withDensity
      fun x : E => ENNReal.ofReal (exp (-‖x‖ ^ 2 / 2) / √(2 * π) ^ Module.finrank ℝ E) := by
  have hs : 0 < √(2 * π) := by positivity
  have h := gaussianWeight_withDensity_eq_map_stdGaussian (E := E) √(2 * π) hs
  rw [div_self hs.ne'] at h
  have hid : (fun x : E => (1 : ℝ) • x) = id := funext fun x => one_smul ℝ x
  rw [hid, Measure.map_id] at h
  rw [← h]
  congr 1
  funext x
  congr 2
  rw [gaussianWeight, sq_sqrt two_pi_pos.le]
  congr 1
  field_simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_sq_convex_combo (x y : E) {a b : ℝ} (hab : a + b = 1) :
    a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 = ‖a • x + b • y‖ ^ 2 := by
  have ha2 : a ^ 2 = a - a * b := by linear_combination a * hab
  have hb2 : b ^ 2 = b - a * b := by linear_combination b * hab
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm y x]
  linear_combination ⟪x, x⟫ * ha2.symm + ⟪y, y⟫ * hb2.symm

/-- Prékopa–Leindler inequality for `stdGaussian E` with quadratic transport cost
`exp (a * b * ‖x - y‖ ^ 2 / 2)`. -/
theorem prekopa_leindler_stdGaussian {f g h : E → ℝ≥0∞}
    (hh : AEMeasurable h) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (H : ∀ x y, f x ^ a * g y ^ b ≤
      ENNReal.ofReal (exp (a * b * ‖x - y‖ ^ 2 / 2)) * h (a • x + b • y)) :
    (∫⁻ x, f x ∂stdGaussian E) ^ a * (∫⁻ x, g x ∂stdGaussian E) ^ b ≤
      ∫⁻ x, h x ∂stdGaussian E := by
  let c : ℝ := √(2 * π) ^ Module.finrank ℝ E
  have hc : 0 < c := by positivity
  let w (z : E) : ℝ := exp (-‖z‖ ^ 2 / 2) / c
  have hw_pos (z : E) : 0 < w z := div_pos (exp_pos _) hc
  have hw_meas : Measurable fun x : E => ENNReal.ofReal (w x) := by fun_prop
  have hwd (u : E → ℝ≥0∞) :
      ∫⁻ x, u x ∂stdGaussian E = ∫⁻ x, ENNReal.ofReal (w x) * u x := by
    rw [stdGaussian_eq_withDensity,
      lintegral_withDensity_eq_lintegral_mul_non_measurable volume hw_meas
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    rfl
  rw [hwd f, hwd g, hwd h]
  refine prekopa_leindler (hw_meas.aemeasurable.mul hh) ha hb hab fun x y => ?_
  have hdens : w x ^ a * w y ^ b * exp (a * b * ‖x - y‖ ^ 2 / 2) = w (a • x + b • y) := by
    simp only [w, div_rpow (exp_pos _).le hc.le, ← exp_mul]
    rw [div_mul_div_comm, ← exp_add, ← rpow_add hc, hab, rpow_one, div_mul_eq_mul_div, ← exp_add]
    congr 2
    linear_combination -norm_sq_convex_combo x y hab / 2
  rw [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ ha.le, ENNReal.mul_rpow_of_nonneg _ _ hb.le,
    mul_mul_mul_comm, ← hdens,
    ENNReal.ofReal_mul (mul_nonneg (rpow_nonneg (hw_pos x).le a) (rpow_nonneg (hw_pos y).le b)),
    ENNReal.ofReal_mul (rpow_nonneg (hw_pos x).le a),
    ENNReal.ofReal_rpow_of_pos (hw_pos x), ENNReal.ofReal_rpow_of_pos (hw_pos y),
    mul_assoc _ _ (h _)]
  exact mul_le_mul_right (H x y) _

private theorem integrable_exp_mul_norm_stdGaussian (c : ℝ) :
    Integrable (fun x : E => exp (c * ‖x‖)) (stdGaussian E) := by
  obtain ⟨a, ha, hint⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian E)
  refine (hint.const_mul (exp (c ^ 2 / (4 * a)))).mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [norm_of_nonneg (exp_pos _).le, ← exp_add]
  refine exp_le_exp.mpr ?_
  have hsq : 0 ≤ (2 * a * ‖x‖ - c) ^ 2 := sq_nonneg _
  rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
  nlinarith

/-- Every Lipschitz function on `E` is integrable under `stdGaussian E`. -/
theorem integrable_of_lipschitz_stdGaussian {F : E → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F) :
    Integrable F (stdGaussian E) := by
  have hint : Integrable (fun x : E => |F 0| + K * ‖x‖) (stdGaussian E) :=
    (integrable_const _).add (IsGaussian.integrable_id.norm.const_mul (K : ℝ))
  refine hint.mono' hF.continuous.aestronglyMeasurable (.of_forall fun x => ?_)
  have hlip : |F x - F 0| ≤ K * ‖x‖ := by
    simpa [Real.dist_eq, dist_zero_right] using hF.dist_le_mul x 0
  rw [Real.norm_eq_abs]
  linarith [abs_sub_abs_le_abs_sub (F x) (F 0)]

omit [BorelSpace E] in
private theorem one_le_lintegral_exp_centered {F : E → ℝ} (hF : Integrable F (stdGaussian E))
    {c : ℝ}
    (hexp : Integrable (fun x => exp (c * (F x - ∫ y, F y ∂stdGaussian E))) (stdGaussian E)) :
    1 ≤ ∫⁻ x, ENNReal.ofReal (exp (c * (F x - ∫ y, F y ∂stdGaussian E))) ∂stdGaussian E := by
  have hg : Integrable (fun x => c * (F x - ∫ y, F y ∂stdGaussian E)) (stdGaussian E) :=
    (hF.sub (integrable_const _)).const_mul c
  have h1 : (1 : ℝ) ≤ ∫ x, exp (c * (F x - ∫ y, F y ∂stdGaussian E)) ∂stdGaussian E := by
    calc (1 : ℝ) = ∫ x, (c * (F x - ∫ y, F y ∂stdGaussian E) + 1) ∂stdGaussian E := by
          simp [integral_add hg (integrable_const 1), integral_const_mul,
            integral_sub hF (integrable_const _), probReal_univ]
      _ ≤ _ := integral_mono (hg.add (integrable_const 1)) hexp fun _ => add_one_le_exp _
  rw [← ofReal_integral_eq_lintegral_ofReal hexp (.of_forall fun _ => (exp_pos _).le)]
  exact ENNReal.one_le_ofReal.mpr h1

/-- Gaussian Lipschitz concentration (sharp sub-Gaussian MGF): if `F : E → ℝ` is `K`-Lipschitz,
then `F - E[F]` has sub-Gaussian MGF with variance proxy `K ^ 2` under `stdGaussian E`. -/
theorem hasSubgaussianMGF_stdGaussian {F : E → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F) :
    HasSubgaussianMGF (fun x => F x - ∫ y, F y ∂stdGaussian E) (K ^ 2) (stdGaussian E) := by
  set m := ∫ y, F y ∂stdGaussian E
  have hFint := integrable_of_lipschitz_stdGaussian hF
  have hint (t : ℝ) : Integrable (fun x => exp (t * (F x - m))) (stdGaussian E) := by
    have hFm : Measurable F := hF.continuous.measurable
    refine ((integrable_exp_mul_norm_stdGaussian (|t| * K)).const_mul
      (exp (|t| * |F 0 - m|))).mono' (by fun_prop) (.of_forall fun x => ?_)
    have hlip : |F x - F 0| ≤ K * ‖x‖ := by
      simpa [Real.dist_eq, dist_zero_right] using hF.dist_le_mul x 0
    have hgrowth : |F x - m| ≤ |F 0 - m| + K * ‖x‖ := by linarith [abs_sub_le (F x) (F 0) m]
    rw [norm_of_nonneg (exp_pos _).le, ← exp_add]
    refine exp_le_exp.mpr ?_
    calc t * (F x - m) ≤ |t * (F x - m)| := le_abs_self _
      _ = |t| * |F x - m| := abs_mul t _
      _ ≤ |t| * (|F 0 - m| + K * ‖x‖) := mul_le_mul_of_nonneg_left hgrowth (abs_nonneg t)
      _ = |t| * |F 0 - m| + |t| * K * ‖x‖ := by ring
  refine ⟨hint, fun t => ?_⟩
  have hmgf (b : ℝ) (hb : b ∈ Ioo (0 : ℝ) 1) :
      mgf (fun x => F x - m) (stdGaussian E) t ≤ exp (K ^ 2 * t ^ 2 / 2 / b) := by
    have ha : 0 < 1 - b := sub_pos.2 hb.2
    have hbp : 0 < b := hb.1
    rw [← ENNReal.ofReal_le_ofReal_iff (exp_pos _).le, mgf,
      ofReal_integral_eq_lintegral_ofReal (hint t) (.of_forall fun _ => (exp_pos _).le)]
    have hpl := prekopa_leindler_stdGaussian (E := E) (a := 1 - b) (b := b)
      (f := fun x => ENNReal.ofReal (exp (t * (F x - m))))
      (g := fun y => ENNReal.ofReal (exp (-((1 - b) / b * t) * (F y - m))))
      (h := fun _ => ENNReal.ofReal (exp (K ^ 2 * t ^ 2 / 2 / b)) ^ (1 - b))
      aemeasurable_const ha hbp (by ring) fun x y => by
        simp only [ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul,
          ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
        refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
        have hlip : t * (F x - F y) ≤ |t| * (K * ‖x - y‖) :=
          (le_abs_self _).trans ((abs_mul ..).trans_le
            (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hF.dist_le_mul x y)
              (abs_nonneg _)))
        have hamgm : |t| * (K * ‖x - y‖) ≤ b * ‖x - y‖ ^ 2 / 2 + K ^ 2 * t ^ 2 / 2 / b := by
          rw [← sq_abs t]
          field_simp
          nlinarith [sq_nonneg (b * ‖x - y‖ - |t| * K)]
        calc t * (F x - m) * (1 - b) + -((1 - b) / b * t) * (F y - m) * b
            = (1 - b) * (t * (F x - F y)) := by
              field_simp
              ring
          _ ≤ (1 - b) * (b * ‖x - y‖ ^ 2 / 2 + K ^ 2 * t ^ 2 / 2 / b) :=
              mul_le_mul_of_nonneg_left (hlip.trans hamgm) ha.le
          _ = (1 - b) * b * ‖x - y‖ ^ 2 / 2 + K ^ 2 * t ^ 2 / 2 / b * (1 - b) := by ring
    rw [lintegral_const, measure_univ, mul_one] at hpl
    have hcent := one_le_lintegral_exp_centered hFint (hint (-((1 - b) / b * t)))
    exact (ENNReal.rpow_le_rpow_iff ha).mp
      ((le_mul_of_one_le_right' (ENNReal.one_le_rpow hcent hbp)).trans hpl)
  have hlim : Tendsto (fun b : ℝ => exp (K ^ 2 * t ^ 2 / 2 / b)) (𝓝[<] 1)
      (𝓝 (exp (K ^ 2 * t ^ 2 / 2 / 1))) :=
    (ContinuousAt.tendsto (by fun_prop (disch := simp))).mono_left nhdsWithin_le_nhds
  simpa using ge_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsLT one_pos) hmgf)

/-- Directional Stein integration by parts under `stdGaussian E`:
`E[f(x) ⟪v, x⟫] = E[∂_v f(x)]`. -/
theorem integral_mul_inner_stdGaussian {f f' : E → ℝ} {v : E}
    (hd : ∀ x, HasLineDerivAt ℝ f (f' x) x v)
    (hf : Integrable f (stdGaussian E)) (hf' : Integrable f' (stdGaussian E))
    (hv : Integrable (fun x => f x * ⟪v, x⟫) (stdGaussian E)) :
    ∫ x, f x * ⟪v, x⟫ ∂stdGaussian E = ∫ x, f' x ∂stdGaussian E := by
  let c : ℝ := √(2 * π) ^ Module.finrank ℝ E
  have hc : 0 < c := by positivity
  let w (x : E) : ℝ := exp (-‖x‖ ^ 2 / 2) / c
  have hw_nonneg (x : E) : 0 ≤ w x := div_nonneg (exp_pos _).le hc.le
  have hw_meas : Measurable fun x : E => ENNReal.ofReal (w x) := by fun_prop
  have hiff {g : E → ℝ} :
      Integrable g (stdGaussian E) ↔ Integrable (fun x => w x * g x) := by
    rw [stdGaussian_eq_withDensity,
      integrable_withDensity_iff_integrable_smul' hw_meas
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hw_nonneg _), smul_eq_mul, w, c]
  have hint_eq {g : E → ℝ} :
      ∫ x, g x ∂stdGaussian E = ∫ x, w x * g x := by
    rw [stdGaussian_eq_withDensity,
      integral_withDensity_eq_integral_toReal_smul hw_meas
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hw_nonneg _), smul_eq_mul, w, c]
  have hdens (x : E) : HasLineDerivAt ℝ w (-(w x * ⟪v, x⟫)) x v := by
    have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hnorm : HasDerivAt (fun t : ℝ => ‖x + t • v‖ ^ 2) (2 * ⟪x, v⟫) 0 := by
      have hsq : (fun t : ℝ => ‖x + t • v‖ ^ 2) =
          fun t => ‖x‖ ^ 2 + 2 * ⟪x, v⟫ * t + ‖v‖ ^ 2 * t ^ 2 := by
        funext t
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_right]
        ring
      rw [hsq]
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (2 * ⟪x, v⟫)).const_add (‖x‖ ^ 2)).fun_add
        (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖v‖ ^ 2)))
    refine (((hnorm.neg.div_const 2).exp).div_const c).congr_deriv ?_
    simp only [w, Pi.neg_apply, zero_smul, add_zero, real_inner_comm x v]
    ring
  have hparts := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ)
    (by simpa [mul_assoc, neg_mul, mul_comm (f _)] using (hiff.mp hv).neg) (hiff.mp hf')
    (hiff.mp hf) (fun x _ => hdens x) (fun x _ => hd x)
  simp only [ContinuousLinearMap.mul_apply', neg_mul, integral_neg, neg_neg, mul_assoc,
    mul_comm (⟪v, _⟫)] at hparts
  rw [hint_eq, hint_eq, ← hparts]

end GaussianConcentration

/-- Product factorization of the standard Gaussian measure on an `L²` direct sum
`WithLp 2 (F₁ × F₂)`: `WithLp.ofLp` pushes `stdGaussian (WithLp 2 (F₁ × F₂))` to
`(stdGaussian F₁).prod (stdGaussian F₂)`. -/
theorem measurePreserving_ofLp_stdGaussian {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [MeasurableSpace F₁] [BorelSpace F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    [MeasurableSpace F₂] [BorelSpace F₂] :
    MeasurePreserving WithLp.ofLp (stdGaussian (WithLp 2 (F₁ × F₂)))
      ((stdGaussian F₁).prod (stdGaussian F₂)) := by
  have hto : MeasurePreserving (WithLp.toLp 2 : F₁ × F₂ → WithLp 2 (F₁ × F₂))
      ((stdGaussian F₁).prod (stdGaussian F₂)) (stdGaussian (WithLp 2 (F₁ × F₂))) := by
    have hvol : MeasurePreserving (WithLp.toLp 2 : F₁ × F₂ → WithLp 2 (F₁ × F₂))
        (volume.prod volume) volume := by
      simpa [Measure.volume_eq_prod] using WithLp.volume_preserving_toLp (U := F₁) (V := F₂)
    refine ⟨by fun_prop, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply (by fun_prop) hs, stdGaussian_eq_withDensity, stdGaussian_eq_withDensity,
      stdGaussian_eq_withDensity, prod_withDensity (by fun_prop) (by fun_prop),
      withDensity_apply _ (hs.preimage (by fun_prop)), withDensity_apply _ hs,
      ← hvol.setLIntegral_comp_preimage_emb (MeasurableEquiv.toLp 2 (F₁ × F₂)).measurableEmbedding]
    congr 1
    funext p
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hdim : Module.finrank ℝ (WithLp 2 (F₁ × F₂)) =
        Module.finrank ℝ F₁ + Module.finrank ℝ F₂ := by
      rw [(WithLp.linearEquiv 2 ℝ (F₁ × F₂)).finrank_eq, Module.finrank_prod]
    rw [hdim, pow_add, WithLp.prod_norm_sq_eq_of_L2, div_mul_div_comm, ← exp_add]
    congr 2
    change -‖p.1‖ ^ 2 / 2 + -‖p.2‖ ^ 2 / 2 = -(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2
    ring
  exact hto.symm (MeasurableEquiv.toLp 2 (F₁ × F₂))

/-- Strict Chernoff upper tail bound for a sub-Gaussian random variable with positive variance
proxy `c` and `t > 0`: `μ.real {ω | t ≤ X ω} < exp (-t ^ 2 / (2 * c))`. -/
theorem HasSubgaussianMGF.measure_ge_lt {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ) (hc : 0 < c)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ X ω} < exp (-t ^ 2 / (2 * (c : ℝ))) := by
  have hXm : AEMeasurable X μ :=
    (Real.measurable_log.comp_aemeasurable
      (hX.integrable_exp_mul 1).aemeasurable).congr (.of_forall fun ω => by simp)
  have hA : NullMeasurableSet {ω | t ≤ X ω} μ :=
    nullMeasurableSet_le aemeasurable_const hXm
  have hc' : (0 : ℝ) < c := hc
  let s : ℝ := t / (c : ℝ)
  have hs : 0 < s := by positivity
  have hint := hX.integrable_exp_mul s
  have hlt1 : μ.real {ω | t ≤ X ω} < 1 :=
    (hX.measure_ge_le ht.le).trans_lt (exp_lt_one_iff.2
      (div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos ht)) (by positivity)))
  have hrest : 0 < ∫ ω in {ω | t ≤ X ω}ᶜ, exp (s * X ω) ∂μ := by
    have : NeZero (μ.restrict {ω | t ≤ X ω}ᶜ) := ⟨fun h0 => hlt1.ne <| by
      rw [Measure.restrict_eq_zero] at h0
      have h1 : μ {ω | t ≤ X ω} = 1 := by
        have hadd := measure_add_measure_compl₀ hA (μ := μ)
        rw [h0, add_zero, measure_univ] at hadd
        exact hadd
      simp [Measure.real, h1]⟩
    exact integral_exp_pos hint.integrableOn
  refine lt_of_mul_lt_mul_right ?_ (exp_pos (s * t)).le
  calc μ.real {ω | t ≤ X ω} * exp (s * t)
      = ∫ _ in {ω | t ≤ X ω}, exp (s * t) ∂μ := by simp
    _ ≤ ∫ ω in {ω | t ≤ X ω}, exp (s * X ω) ∂μ :=
        setIntegral_mono_on₀ integrableOn_const hint.integrableOn hA
          fun _ hω => exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hs.le)
    _ < mgf X μ s := by
        rw [mgf, ← integral_add_compl₀ hA hint]
        linarith
    _ ≤ exp ((c : ℝ) * s ^ 2 / 2) := by simpa using hX.mgf_le s
    _ = exp (-t ^ 2 / (2 * (c : ℝ))) * exp (s * t) := by
        rw [← exp_add]
        congr 1
        dsimp only [s]
        field_simp
        ring

private example :
    HasSubgaussianMGF (fun x : ℝ => x - ∫ y : ℝ, y ∂stdGaussian ℝ) 1 (stdGaussian ℝ) ∧
      (stdGaussian ℝ).real {x : ℝ | 1 ≤ x - ∫ y : ℝ, y ∂stdGaussian ℝ} < exp (-1 / 2) := by
  have h : HasSubgaussianMGF (fun x : ℝ => x - ∫ y : ℝ, y ∂stdGaussian ℝ) 1 (stdGaussian ℝ) := by
    simpa using hasSubgaussianMGF_stdGaussian (E := ℝ) LipschitzWith.id
  exact ⟨h, by simpa using h.measure_ge_lt one_pos zero_lt_one⟩

end ProbabilityTheory
