/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.Quotient

import CslibFrontier.Foundations.Analysis.Lattice.QuotientMeasure
import CslibFrontier.Foundations.Probability.Gaussian.Measure
import CslibFrontier.Foundations.Probability.Gaussian.Standard
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The dual attack: a distinguisher from one dual vector

A nonzero vector `d` of the dual `L*` of a full-rank lattice `L ⊂ E` gives the acceptance function
`a(x) = (1 + cos 2π⟪d, x⟫) / 2` with values in `[0, 1]`. It is `L`-periodic, so it is an
acceptance function on the torus `E ⧸ L`. Its acceptance probability is `(1 + e^{-π s² ‖d‖²}) / 2`
on continuous Gaussian noise of width `s` reduced modulo `L`, and `1 / 2` on the uniform
(normalized Haar) distribution of `E ⧸ L`. Its advantage at width `s` is therefore exactly
`e^{-π s² ‖d‖²} / 2`, which is at least `1 / (2 n^{π c²})` whenever `‖d‖ ≤ c √(ln n) / s`.

The Gaussian of width `s` is the normalized density `ρ_s / s^{dim E}` of
`ProbabilityTheory.gaussianWeight`, under which each coordinate in an orthonormal basis has
variance `s² / 2π` (the source's `ν_s`). The uniform distribution is the normalized quotient
measure of `ZLattice.isProbabilityMeasure_normalized_quotient`.

## Main definitions

* `Cslib.Crypto.dualTest`: the acceptance function `(1 + cos 2π⟪d, x⟫) / 2` on `E`.
* `Cslib.Crypto.dualTestMod`: the same function on `E ⧸ L`, for `d ∈ L*`.

## Main results

* `Cslib.Crypto.dualTest_add_of_mem`: `L`-periodicity for `d ∈ L*`.
* `Cslib.Crypto.integral_cos_inner_gaussianWeight`: `E[cos 2π⟪d, z⟫] = e^{-π s² ‖d‖²}` for
  Gaussian `z` of width `s`.
* `Cslib.Crypto.integral_dualTestMod_map_gaussianWeight`: acceptance probability on Gaussian noise
  modulo `L`.
* `Cslib.Crypto.integral_dualTestMod_uniform`: acceptance probability `1 / 2` on the uniform
  distribution of `E ⧸ L`, for `d ≠ 0`.
* `Cslib.Crypto.dualTestMod_advantage`: the exact advantage `e^{-π s² ‖d‖²} / 2`.
* `Cslib.Crypto.one_div_two_mul_rpow_le_dualTestMod_advantage`: the advantage is at least
  `1 / (2 n^{π c²})` when `‖d‖ ≤ c √(ln n) / s`.

## Differences from the source

[AnthropicLattices2026P03] states the dual attack (§5.1, p. 26, and §13.1, p. 49) for a
distinguisher that reads the point `B⁻¹ z` rounded to the grid `(2^{-p} ℤ / ℤ)^n`; its Lean
statement of the converse adds a polynomial-time circuit and the rounding error
`(π ‖Bᵀ d‖₁ + 4) 2^{-p}`, and halves the threshold bound to `1 / (4 n^{π c²})` to absorb that error.
This file proves the exact identity for the acceptance function itself (the source's
Definition 6.1, p. 30), on any finite-dimensional real inner product space; the grid rounding and
the circuit are not formalized here.

## References

* [Anthropic, *A converse of the dual attack, and a quantum equivalence of SIVP and LWE at small
  noise rates*][AnthropicLattices2026P03], §5.1, Definition 6.1 and §13.1.
-/

public section

noncomputable section

open MeasureTheory Module ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace Cslib.Crypto

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The acceptance probability `(1 + cos 2π⟪d, x⟫) / 2` of the dual test with frequency `d` at
the point `x` ([AnthropicLattices2026P03], §13.1, p. 49). -/
@[expose] def dualTest (d x : E) : ℝ :=
  (1 + Real.cos (2 * Real.pi * ⟪d, x⟫)) / 2

theorem dualTest_nonneg (d x : E) : 0 ≤ dualTest d x := by
  rw [dualTest]
  linarith [Real.neg_one_le_cos (2 * Real.pi * ⟪d, x⟫)]

theorem dualTest_le_one (d x : E) : dualTest d x ≤ 1 := by
  rw [dualTest]
  linarith [Real.cos_le_one (2 * Real.pi * ⟪d, x⟫)]

/-- For `d ∈ L*` the dual test is `L`-periodic. -/
theorem dualTest_add_of_mem {L : Submodule ℤ E} {d : E}
    (hd : d ∈ LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (x : E) {v : E} (hv : v ∈ L) :
    dualTest d (x + v) = dualTest d x := by
  obtain ⟨m, hm⟩ := Submodule.mem_one.mp (hd v hv)
  change (m : ℝ) = ⟪d, v⟫ at hm
  rw [dualTest, dualTest, inner_add_right, ← hm,
    show 2 * Real.pi * (⟪d, x⟫ + m) = 2 * Real.pi * ⟪d, x⟫ + m * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi]

/-- The dual test as a function on `E ⧸ L`, for a dual vector `d ∈ L*`. -/
@[expose] def dualTestMod (L : Submodule ℤ E)
    (d : LinearMap.BilinForm.dualSubmodule (innerₗ E) L) : E ⧸ L.toAddSubgroup → ℝ :=
  Quotient.lift (dualTest (d : E)) fun x y h ↦ by
    have hv : -x + y ∈ L := QuotientAddGroup.leftRel_apply.mp h
    rw [← dualTest_add_of_mem d.property x hv, add_neg_cancel_left]

@[simp]
theorem dualTestMod_mk (L : Submodule ℤ E) (d : LinearMap.BilinForm.dualSubmodule (innerₗ E) L)
    (x : E) : dualTestMod L d (x : E ⧸ L.toAddSubgroup) = dualTest (d : E) x :=
  rfl

variable [MeasurableSpace E] [BorelSpace E]

theorem measurable_dualTestMod (L : Submodule ℤ E)
    (d : LinearMap.BilinForm.dualSubmodule (innerₗ E) L) : Measurable (dualTestMod L d) :=
  QuotientAddGroup.measurable_from_quotient.mpr <| by
    change Measurable (dualTest (d : E))
    unfold dualTest
    fun_prop

private theorem integrable_of_mem_Icc {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) {a b : ℝ} (h : ∀ x, f x ∈ Set.Icc a b) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable (max |a| |b|) <| ae_of_all _ fun x ↦
    abs_le_max_abs_abs (h x).1 (h x).2

variable [FiniteDimensional ℝ E]

/-- Under the Gaussian of width `s`, `E[cos 2π⟪d, z⟫] = e^{-π s² ‖d‖²}`. -/
theorem integral_cos_inner_gaussianWeight (s : ℝ) (hs : 0 < s) (d : E) :
    ∫ x, Real.cos (2 * Real.pi * ⟪d, x⟫) ∂(volume.withDensity
      (fun x : E ↦ ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E))) =
      Real.exp (-Real.pi * s ^ 2 * ‖d‖ ^ 2) := by
  set v : NNReal := ((s * ‖d‖) ^ 2 / (2 * Real.pi)).toNNReal
  have hv : (v : ℝ) = (s * ‖d‖) ^ 2 / (2 * Real.pi) := Real.coe_toNNReal _ (by positivity)
  have hcos : Continuous fun y : ℝ ↦ Real.cos (2 * Real.pi * y) := by fun_prop
  rw [← integral_map (f := fun y : ℝ ↦ Real.cos (2 * Real.pi * y)) (by fun_prop)
    hcos.aestronglyMeasurable, gaussianWeight_withDensity_map_inner s hs d]
  have hint : Integrable (fun y : ℝ ↦ Complex.exp ((2 * Real.pi : ℝ) * y * Complex.I))
      (gaussianReal 0 v) :=
    Integrable.of_bound (by fun_prop) 1 <| ae_of_all _ fun y ↦ by
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have h := congrArg Complex.re (charFun_gaussianReal (μ := 0) (v := v) (2 * Real.pi))
  have hre := integral_re hint
  simp only [RCLike.re_to_complex] at hre
  rw [charFun_apply_real, ← hre] at h
  simp only [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re] at h
  have harg : ((2 * Real.pi * 0 : ℝ) : ℂ) * Complex.I - ((v : ℝ) : ℂ) *
      ((2 * Real.pi : ℝ) : ℂ) ^ 2 / 2 = ((-(v : ℝ) * (2 * Real.pi) ^ 2 / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, harg, Complex.exp_ofReal_re, hv]
  congr 1
  field_simp

/-- The dual test accepts Gaussian noise of width `s` with probability
`(1 + e^{-π s² ‖d‖²}) / 2`. -/
theorem integral_dualTest_gaussianWeight (s : ℝ) (hs : 0 < s) (d : E) :
    ∫ x, dualTest d x ∂(volume.withDensity
      (fun x : E ↦ ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E))) =
      (1 + Real.exp (-Real.pi * s ^ 2 * ‖d‖ ^ 2)) / 2 := by
  have := isProbabilityMeasure_gaussianWeight (E := E) s hs
  have hcos : Integrable (fun x : E ↦ Real.cos (2 * Real.pi * ⟪d, x⟫)) (volume.withDensity
      (fun x : E ↦ ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E))) :=
    integrable_of_mem_Icc (by fun_prop) fun x ↦
      ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  simp only [dualTest]
  rw [integral_div, integral_add (integrable_const 1) hcos, integral_const,
    integral_cos_inner_gaussianWeight s hs d, probReal_univ, one_smul]

variable (L : Submodule ℤ E)

/-- The dual test accepts Gaussian noise of width `s` reduced modulo `L` with probability
`(1 + e^{-π s² ‖d‖²}) / 2`. -/
theorem integral_dualTestMod_map_gaussianWeight
    (d : LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (s : ℝ) (hs : 0 < s) :
    ∫ y, dualTestMod L d y ∂(Measure.map (QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup)
      (volume.withDensity (fun x : E ↦ ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E)))) =
      (1 + Real.exp (-Real.pi * s ^ 2 * ‖(d : E)‖ ^ 2)) / 2 := by
  rw [integral_map (by fun_prop) (measurable_dualTestMod L d).aestronglyMeasurable]
  exact integral_dualTest_gaussianWeight s hs (d : E)

variable [DiscreteTopology L] [IsZLattice ℝ L]

local instance : Countable L.toAddSubgroup := inferInstanceAs (Countable L)

/-- For a nonzero `d ∈ L*`, the dual test accepts a uniform point of `E ⧸ L` with
probability `1 / 2`: translating by a point `c` with `⟪d, c⟫ = 1 / 2` turns the test `a` into
`1 - a`, and the uniform distribution is translation invariant. -/
theorem integral_dualTestMod_uniform (d : LinearMap.BilinForm.dualSubmodule (innerₗ E) L)
    (hd : (d : E) ≠ 0) {F : Set E} (hF : IsAddFundamentalDomain L.toAddSubgroup.op F volume) :
    ∫ y, dualTestMod L d y ∂((ENNReal.ofReal (ZLattice.covolume L))⁻¹ •
      Measure.map (QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup) (volume.restrict F)) =
      1 / 2 := by
  set U := (ENNReal.ofReal (ZLattice.covolume L))⁻¹ •
    Measure.map (QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup) (volume.restrict F)
  have := ZLattice.isProbabilityMeasure_normalized_quotient L volume hF
  have := ZLattice.isAddLeftInvariant_normalized_quotient L volume hF
  have hn : ‖(d : E)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
  set c : E := (1 / (2 * ‖(d : E)‖ ^ 2)) • (d : E)
  have hc : ⟪(d : E), c⟫ = 1 / 2 := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hshift (y : E ⧸ L.toAddSubgroup) :
      dualTestMod L d ((c : E ⧸ L.toAddSubgroup) + y) = 1 - dualTestMod L d y := by
    induction y using QuotientAddGroup.induction_on with | H x
    rw [← QuotientAddGroup.mk_add, dualTestMod_mk, dualTestMod_mk, dualTest, dualTest,
      inner_add_right, hc, show 2 * Real.pi * (1 / 2 + ⟪(d : E), x⟫) =
        2 * Real.pi * ⟪(d : E), x⟫ + Real.pi by ring, Real.cos_add_pi]
    ring
  have hint : Integrable (dualTestMod L d) U :=
    integrable_of_mem_Icc (measurable_dualTestMod L d) fun y ↦ by
      induction y using QuotientAddGroup.induction_on with | H x
      exact ⟨dualTest_nonneg _ x, dualTest_le_one _ x⟩
  have h := integral_add_left_eq_self (μ := U) (dualTestMod L d) (c : E ⧸ L.toAddSubgroup)
  simp only [hshift] at h
  rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ, one_smul] at h
  linarith

/-- The dual attack ([AnthropicLattices2026P03], §13.1, p. 49): for a nonzero `d ∈ L*`, the
advantage of the dual test at width `s`, the difference of its acceptance probabilities on
Gaussian noise modulo `L` and on the uniform distribution of `E ⧸ L` (Definition 6.1, p. 30),
is exactly `e^{-π s² ‖d‖²} / 2`. -/
theorem dualTestMod_advantage (d : LinearMap.BilinForm.dualSubmodule (innerₗ E) L)
    (hd : (d : E) ≠ 0) {F : Set E} (hF : IsAddFundamentalDomain L.toAddSubgroup.op F volume)
    (s : ℝ) (hs : 0 < s) :
    ∫ y, dualTestMod L d y ∂(Measure.map (QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup)
      (volume.withDensity (fun x : E ↦ ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E)))) -
      ∫ y, dualTestMod L d y ∂((ENNReal.ofReal (ZLattice.covolume L))⁻¹ •
        Measure.map (QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup) (volume.restrict F)) =
      Real.exp (-Real.pi * s ^ 2 * ‖(d : E)‖ ^ 2) / 2 := by
  rw [integral_dualTestMod_map_gaussianWeight L d s hs, integral_dualTestMod_uniform L d hd hF]
  ring

/-- The dual attack has inverse-polynomial advantage `≥ 1 / (2 n^{π c²})` at width `s` when
`‖d‖ ≤ c √(ln n) / s` ([AnthropicLattices2026P03], §5.1, p. 26). -/
theorem one_div_two_mul_rpow_le_dualTestMod_advantage
    (d : LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (hd : (d : E) ≠ 0) {F : Set E}
    (hF : IsAddFundamentalDomain L.toAddSubgroup.op F volume) (s : ℝ) (hs : 0 < s) {n : ℕ}
    (hn : 1 ≤ n) {c : ℝ} (hdn : ‖(d : E)‖ ≤ c * √(Real.log n) / s) :
    1 / (2 * (n : ℝ) ^ (Real.pi * c ^ 2)) ≤
      ∫ y, dualTestMod L d y ∂(Measure.map (QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup)
        (volume.withDensity (fun x : E ↦ ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E)))) -
        ∫ y, dualTestMod L d y ∂((ENNReal.ofReal (ZLattice.covolume L))⁻¹ •
          Measure.map (QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup) (volume.restrict F)) := by
  rw [dualTestMod_advantage L d hd hF s hs]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hsd : s * ‖(d : E)‖ ≤ c * √(Real.log n) := by
    rwa [le_div_iff₀ hs, mul_comm] at hdn
  have hsq : (s * ‖(d : E)‖) ^ 2 ≤ c ^ 2 * Real.log n := by
    calc (s * ‖(d : E)‖) ^ 2 ≤ (c * √(Real.log n)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsd 2
      _ = c ^ 2 * Real.log n := by rw [mul_pow, Real.sq_sqrt hlog]
  rw [Real.rpow_def_of_pos hn0, one_div, mul_inv, ← Real.exp_neg, div_eq_mul_inv,
    mul_comm (2 : ℝ)⁻¹]
  gcongr
  nlinarith [Real.pi_pos]

/-! ### A rank-one witness: `L = ℤ ⊂ ℝ` and `d = 1` -/

private abbrev lineLattice : Submodule ℤ ℝ := Submodule.span ℤ (Set.range (Basis.singleton Unit ℝ))

private theorem one_mem_dual_lineLattice :
    (1 : ℝ) ∈ LinearMap.BilinForm.dualSubmodule (innerₗ ℝ) lineLattice := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact Submodule.mem_one.mpr ⟨1, by simp⟩
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using add_mem hx hy
  | smul n x _ hx => simpa only [LinearMap.map_smul_of_tower] using Submodule.smul_mem _ n hx

/-- On `ℤ ⊂ ℝ` with `d = 1`, `s = 1` and `n = 3`, the hypotheses are met (`1 ≤ √(ln 3)`), so the
dual attack has advantage at least `1 / (2 · 3^π)`. -/
private example :
    1 / (2 * (3 : ℝ) ^ (Real.pi * 1 ^ 2)) ≤
      ∫ y, dualTestMod lineLattice ⟨1, one_mem_dual_lineLattice⟩ y ∂(Measure.map
        (QuotientAddGroup.mk : ℝ → ℝ ⧸ lineLattice.toAddSubgroup)
        (volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (gaussianWeight 1 x / 1 ^ finrank ℝ ℝ)))) -
        ∫ y, dualTestMod lineLattice ⟨1, one_mem_dual_lineLattice⟩ y
          ∂((ENNReal.ofReal (ZLattice.covolume lineLattice))⁻¹ •
            Measure.map (QuotientAddGroup.mk : ℝ → ℝ ⧸ lineLattice.toAddSubgroup)
              (volume.restrict (ZSpan.fundamentalDomain (Basis.singleton Unit ℝ)))) := by
  have hF := Cslib.ForMathlib.MeasureTheory.isAddFundamentalDomain_op_iff.mpr
    (ZSpan.isAddFundamentalDomain' (Basis.singleton Unit ℝ) volume)
  refine one_div_two_mul_rpow_le_dualTestMod_advantage lineLattice _ one_ne_zero hF 1 one_pos
    (by norm_num) ?_
  have h3 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact Real.exp_one_lt_three.le
  simpa using Real.one_le_sqrt.mpr h3

end Cslib.Crypto
