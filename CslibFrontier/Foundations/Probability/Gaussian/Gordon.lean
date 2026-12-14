/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, Gordon and Sudakov–Fernique Gaussian comparison)

public import CslibFrontier.Init
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.LipschitzConcentration
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Gordon and Sudakov–Fernique comparison theorems for Gaussian processes

For two Gaussian processes `⟪x u v, g₁⟫` (`g₁ ∼ stdGaussian E₁`) and `⟪y u v, g₂⟫`
(`g₂ ∼ stdGaussian E₂`) indexed by pairs `(u, v)` with `|ε| = 1`, within-row comparison
`ε * ‖x u v - x u v'‖ ≤ ε * ‖y u v - y u v'‖`, and cross-row comparison
`‖x u v - x u' v'‖ ≤ ‖y u v - y u' v'‖` (`u ≠ u'`), the minimax expectation satisfies
`E[sup_u ε sup_v ⟪x u v, g₁⟫] ≤ E[sup_u ε sup_v ⟪y u v, g₂⟫]`. This recovers both
Sudakov–Fernique (`ε = 1`, `‖x u v - x u' v'‖ ≤ ‖y u v - y u' v'‖` everywhere) and Gordon's
comparison theorem (`ε = -1`, Davidson–Szarek 2001, Lemma II.9).

Adapted natively to Mathlib's `ProbabilityTheory.stdGaussian` from `anthropics/formal-math`
(commit `6bb031d7`, Davidson–Szarek 2001 Lemma II.9, used for Anthropic 2026 Paper 4, §2.3,
Lemma 2.8(c)).

## Main results

* `ProbabilityTheory.gordon_comparison_finite`: finite-index Gordon (`ε = -1`) and
  Sudakov–Fernique (`ε = 1`) comparison for `stdGaussian E₁` and `stdGaussian E₂`.
* `ProbabilityTheory.gordon_comparison`: compact-metric-space Gordon (`ε = -1`) and
  Sudakov–Fernique (`ε = 1`) comparison (Davidson–Szarek 2001, Lemma II.9).
-/

public section

namespace ProbabilityTheory

open MeasureTheory Real Set Filter
open scoped NNReal RealInnerProductSpace

section SmoothMax

variable {ι : Type*} [Fintype ι] {f d : ι → ℝ} {M : ℝ}

private noncomputable def lse (f : ι → ℝ) : ℝ := log (∑ i, exp (f i))

private noncomputable def smax (f : ι → ℝ) (i : ι) : ℝ := exp (f i) / ∑ j, exp (f j)

private noncomputable def smean (f : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun d := ∑ i, smax f i * d i
  map_add' _ _ := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_left_comm]

private theorem smean_apply (f d : ι → ℝ) : smean f d = ∑ i, smax f i * d i := rfl

private theorem le_lse (f : ι → ℝ) (i : ι) : f i ≤ lse f := by
  have hle : exp (f i) ≤ ∑ j, exp (f j) :=
    Finset.single_le_sum (fun j _ => (exp_pos (f j)).le) (Finset.mem_univ i)
  simpa only [log_exp, lse] using log_le_log (exp_pos _) hle

private theorem smax_nonneg (f : ι → ℝ) (i : ι) : 0 ≤ smax f i := by
  unfold smax
  positivity

private theorem smean_nonneg (h : ∀ i, 0 ≤ d i) : 0 ≤ smean f d :=
  Finset.sum_nonneg fun i _ => mul_nonneg (smax_nonneg f i) (h i)

variable [Nonempty ι]

private theorem sum_exp_pos (f : ι → ℝ) : 0 < ∑ i, exp (f i) :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

private theorem sum_smax (f : ι → ℝ) : ∑ i, smax f i = 1 := by
  simp only [smax, ← Finset.sum_div, div_self (sum_exp_pos f).ne']

private theorem smax_le_one (f : ι → ℝ) (i : ι) : smax f i ≤ 1 :=
  (Finset.single_le_sum (fun j _ => smax_nonneg f j) (Finset.mem_univ i)).trans_eq (sum_smax f)

private theorem smean_const (f : ι → ℝ) (c : ℝ) : smean f (fun _ => c) = c := by
  rw [smean_apply, ← Finset.sum_mul, sum_smax, one_mul]

private theorem abs_smean_le (h : ∀ i, |d i| ≤ M) : |smean f d| ≤ M :=
  calc |smean f d| ≤ ∑ i, |smax f i * d i| := Finset.abs_sum_le_sum_abs ..
    _ = ∑ i, smax f i * |d i| := by simp only [abs_mul, abs_of_nonneg (smax_nonneg f _)]
    _ ≤ ∑ i, smax f i * M := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (h i) (smax_nonneg f i)
    _ = M := smean_const f M

private theorem lse_le (h : ∀ i, f i ≤ M) : lse f ≤ M + log (Fintype.card ι) := by
  rw [lse, log_le_iff_le_exp (sum_exp_pos f), exp_add,
    exp_log (Nat.cast_pos.2 Fintype.card_pos), mul_comm]
  have hsum : ∑ i, exp (f i) ≤ ∑ _ : ι, exp M := Finset.sum_le_sum fun i _ => exp_le_exp.mpr (h i)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum

private theorem abs_lse_sub_le {a : ι → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ i, |f i - β * a i| ≤ M) :
    |lse f - β * ⨆ i, a i| ≤ M + log (Fintype.card ι) := by
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := a)
  have hlow : β * (⨆ i, a i) - M ≤ lse f := by
    rw [← hi]
    linarith [(abs_le.1 (h i)).1, le_lse f i]
  have hterm (j : ι) : f j ≤ β * (⨆ i, a i) + M := by
    have hmax : β * a j ≤ β * ⨆ i, a i :=
      mul_le_mul_of_nonneg_left (le_ciSup (Finite.bddAbove_range a) j) hβ
    linarith [(abs_le.1 (h j)).2]
  rw [abs_le]
  exact ⟨by linarith [log_natCast_nonneg (Fintype.card ι)], by linarith [lse_le hterm]⟩

private theorem abs_lse_le (h : ∀ i, |f i| ≤ M) : |lse f| ≤ M + log (Fintype.card ι) := by
  simpa using abs_lse_sub_le (f := f) (a := 0) le_rfl (by simpa using h)

private theorem hasDerivAt_lse {γ : ℝ → ι → ℝ} {s : ℝ}
    (h : ∀ i, HasDerivAt (γ · i) (d i) s) :
    HasDerivAt (fun s => lse (γ s)) (smean (γ s) d) s := by
  refine ((HasDerivAt.fun_sum fun i _ => (h i).exp).log (sum_exp_pos _).ne').congr_deriv ?_
  simp only [smean_apply, smax, Finset.sum_div, div_mul_eq_mul_div]

private theorem hasDerivAt_smax {γ : ℝ → ι → ℝ} {s : ℝ}
    (h : ∀ i, HasDerivAt (γ · i) (d i) s) (i : ι) :
    HasDerivAt (fun s => smax (γ s) i) (smax (γ s) i * (d i - smean (γ s) d)) s := by
  have heq (g : ι → ℝ) : smax g i = exp (g i - lse g) := by
    rw [exp_sub, lse, exp_log (sum_exp_pos g), smax]
  simpa only [heq] using ((h i).fun_sub (hasDerivAt_lse h)).exp

end SmoothMax

section GordonFinite

variable {U V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def gproc (x : U → V → E) (g : E) (u : U) (v : V) : ℝ := ⟪x u v, g⟫

variable [Fintype U] [Fintype V]

private theorem abs_gproc_le (x : U → V → E) (g : E) (u : U) (v : V) :
    |gproc x g u v| ≤ ‖x‖ * ‖g‖ := by
  calc |⟪x u v, g⟫| ≤ ‖x u v‖ * ‖g‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖x u‖ * ‖g‖ := mul_le_mul_of_nonneg_right (norm_le_pi_norm (x u) v) (norm_nonneg g)
    _ ≤ ‖x‖ * ‖g‖ := mul_le_mul_of_nonneg_right (norm_le_pi_norm x u) (norm_nonneg g)

private theorem abs_gproc_blend_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (x y : U → V → E)
    (g : E) (u : U) (v : V) :
    |gproc (a • x + b • y) g u v| ≤ (‖x‖ + ‖y‖) * ‖g‖ := by
  refine (abs_gproc_le (a • x + b • y) g u v).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg g))
  calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
    _ = |a| * ‖x‖ + |b| * ‖y‖ := by simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ 1 * ‖x‖ + 1 * ‖y‖ :=
        add_le_add (mul_le_mul_of_nonneg_right ha (norm_nonneg x))
          (mul_le_mul_of_nonneg_right hb (norm_nonneg y))
    _ = ‖x‖ + ‖y‖ := by ring

variable (ε : ℝ)

private noncomputable def innerMax (z : U → V → ℝ) (u : U) : ℝ := ε * lse (z u)

private noncomputable def smoothMax (z : U → V → ℝ) : ℝ := lse (innerMax ε z)

private noncomputable def gweight (z : U → V → ℝ) (u : U) (v : V) : ℝ :=
  smax (innerMax ε z) u * smax (z u) v

private noncomputable def gweightMean (z d : U → V → ℝ) : ℝ :=
  smean (innerMax ε z) fun u => smean (z u) (d u)

private noncomputable def glogSlope (z d : U → V → ℝ) (u : U) (v : V) : ℝ :=
  d u v + (ε - 1) * smean (z u) (d u) - ε * gweightMean ε z d

private theorem gweightMean_eq_sum (z d : U → V → ℝ) :
    gweightMean ε z d = ∑ u, ∑ v, gweight ε z u v * d u v := by
  simp only [gweightMean, gweight, smean_apply, Finset.mul_sum, mul_assoc]

variable [Nonempty U] [Nonempty V]

private theorem abs_gweight_le_one (z : U → V → ℝ) (u : U) (v : V) : |gweight ε z u v| ≤ 1 := by
  rw [gweight, abs_of_nonneg (mul_nonneg (smax_nonneg ..) (smax_nonneg ..))]
  exact (mul_le_of_le_one_left (smax_nonneg ..) (smax_le_one ..)).trans (smax_le_one ..)

private theorem abs_smoothMax_le {z : U → V → ℝ} {M : ℝ} (h : ∀ u v, |z u v| ≤ M) :
    |smoothMax ε z| ≤ |ε| * (M + log (Fintype.card V)) + log (Fintype.card U) := by
  refine abs_lse_le fun u => ?_
  rw [innerMax, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_lse_le (h u)) (abs_nonneg ε)

private theorem abs_gweightMean_le {z d : U → V → ℝ} {M : ℝ} (h : ∀ u v, |d u v| ≤ M) :
    |gweightMean ε z d| ≤ M :=
  abs_smean_le fun u => abs_smean_le (h u)

private theorem abs_glogSlope_le {z d : U → V → ℝ} {M : ℝ} (h : ∀ u v, |d u v| ≤ M) (u : U)
    (v : V) :
    |glogSlope ε z d u v| ≤ M + |ε - 1| * M + |ε| * M := by
  have h1 := abs_smean_le (f := z u) (h u)
  have h2 := abs_gweightMean_le ε (z := z) h
  calc |d u v + (ε - 1) * smean (z u) (d u) - ε * gweightMean ε z d|
      ≤ |d u v + (ε - 1) * smean (z u) (d u)| + |ε * gweightMean ε z d| := abs_sub _ _
    _ ≤ |d u v| + |(ε - 1) * smean (z u) (d u)| + |ε * gweightMean ε z d| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ = |d u v| + |ε - 1| * |smean (z u) (d u)| + |ε| * |gweightMean ε z d| := by
        simp only [abs_mul]
    _ ≤ M + |ε - 1| * M + |ε| * M :=
        add_le_add (add_le_add (h u v) (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)))
          (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))

private theorem abs_smoothMax_sub_le (hε : |ε| = 1) (z : U → V → ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    |smoothMax ε (fun u v => β * z u v) - β * ⨆ u, ε * ⨆ v, z u v| ≤
      log (Fintype.card V) + log (Fintype.card U) := by
  refine abs_lse_sub_le hβ fun u => ?_
  rw [innerMax, mul_left_comm, ← mul_sub, abs_mul, hε, one_mul]
  simpa using abs_lse_sub_le (f := fun v => β * z u v) (a := z u) (M := 0) hβ (by simp)

private theorem gweightMean_glogSlope (z n : U → V → ℝ) {k : U → V → U → V → ℝ}
    (hk : ∀ u v, k u v u v = 0) :
    gweightMean ε z (fun u v => glogSlope ε z (fun u' v' => n u v + n u' v' + k u v u' v') u v) =
      (ε - 1) * smean (innerMax ε z) (fun u => smean (z u) fun v => smean (z u) (k u v u)) -
        ε * gweightMean ε z fun u v => gweightMean ε z (k u v) := by
  simp only [glogSlope, gweightMean, hk, ← smul_eq_mul, ← Pi.add_def, ← Pi.sub_def,
    ← Pi.smul_def, map_add, map_sub, map_smul, smean_const]
  module

private theorem mul_gweightMean_glogSlope_nonpos (hε : |ε| = 1) (z n : U → V → ℝ)
    {k : U → V → U → V → ℝ} (hk_diag : ∀ u v, k u v u v = 0)
    (hk_row : ∀ u v v', 0 ≤ ε * k u v u v')
    (hk_off : ∀ u v u' v', u ≠ u' → 0 ≤ k u v u' v') :
    ε * gweightMean ε z
        (fun u v => glogSlope ε z (fun u' v' => n u v + n u' v' + k u v u' v') u v) ≤ 0 := by
  classical
  rw [gweightMean_glogSlope ε z n hk_diag]
  rcases abs_eq zero_le_one |>.1 hε with rfl | rfl
  · simp only [one_mul, sub_self, zero_mul, zero_sub, neg_nonpos]
    exact smean_nonneg fun u => smean_nonneg fun v => smean_nonneg fun u' => smean_nonneg fun v' =>
      if hu : u = u' then hu ▸ by simpa using hk_row u v v' else hk_off u v u' v' hu
  · let p := smax (innerMax (-1) z)
    let O (u u' : U) : ℝ := smean (z u) fun v => smean (z u') (k u v u')
    have hD (u : U) : O u u ≤ 0 :=
      Finset.sum_nonpos fun v _ => mul_nonpos_of_nonneg_of_nonpos (smax_nonneg ..)
        (Finset.sum_nonpos fun v' _ => mul_nonpos_of_nonneg_of_nonpos (smax_nonneg ..)
          (by linarith [hk_row u v v']))
    have hswap (u : U) :
        smean (z u) (fun v => gweightMean (-1) z (k u v)) = ∑ u', p u' * O u u' := by
      simp only [gweightMean, O, p, smean_apply (z u), smean_apply (innerMax (-1) z),
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v _ => by ring
    have hrew : (-1 : ℝ) * (((-1 : ℝ) - 1) * (∑ u, p u * O u u) -
        (-1) * (∑ u, p u * ∑ u', p u' * O u u')) =
        ∑ u, p u * ((2 - p u) * O u u - ∑ u' ∈ Finset.univ.erase u, p u' * O u u') := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      ring
    rw [gweightMean]
    simp_rw [hswap]
    rw [smean_apply, smean_apply, hrew]
    refine Finset.sum_nonpos fun u _ => mul_nonpos_of_nonneg_of_nonpos (smax_nonneg ..) ?_
    have hrest : 0 ≤ ∑ u' ∈ Finset.univ.erase u, p u' * O u u' :=
      Finset.sum_nonneg fun u' hu' => mul_nonneg (smax_nonneg ..)
        (smean_nonneg fun v => smean_nonneg fun v' =>
          hk_off u v u' v' (Finset.ne_of_mem_erase hu').symm)
    have hp2 : 0 ≤ 2 - p u := by linarith [smax_le_one (innerMax (-1) z) u]
    linarith [mul_nonpos_of_nonneg_of_nonpos hp2 (hD u)]

private theorem hasDerivAt_smoothMax {γ : ℝ → U → V → ℝ} {d : U → V → ℝ} {s : ℝ}
    (h : ∀ u v, HasDerivAt (γ · u v) (d u v) s) :
    HasDerivAt (fun s => smoothMax ε (γ s)) (ε * gweightMean ε (γ s) d) s := by
  rw [gweightMean, ← smul_eq_mul, ← map_smul]
  exact hasDerivAt_lse fun u => (hasDerivAt_lse (h u)).const_mul ε

private theorem hasDerivAt_gweight {γ : ℝ → U → V → ℝ} {d : U → V → ℝ} {s : ℝ}
    (h : ∀ u v, HasDerivAt (γ · u v) (d u v) s) (u : U) (v : V) :
    HasDerivAt (fun s => gweight ε (γ s) u v)
      (gweight ε (γ s) u v * glogSlope ε (γ s) d u v) s := by
  have houter := hasDerivAt_smax (γ := fun s => innerMax ε (γ s))
    (fun u' => (hasDerivAt_lse (h u')).const_mul ε) u
  refine (houter.fun_mul (hasDerivAt_smax (h u) v)).congr_deriv ?_
  simp only [gweight, glogSlope, gweightMean, ← smul_eq_mul ε, ← Pi.smul_def, map_smul]
  simp only [smul_eq_mul]
  ring

omit [Fintype U] [Fintype V] [Nonempty U] [Nonempty V] in
private theorem continuous_gproc (x : U → V → E) : Continuous (gproc x) :=
  continuous_pi fun _ => continuous_pi fun _ => continuous_const.inner continuous_id

private theorem continuous_lse_comp {α : Type*} [TopologicalSpace α] {ι : Type*} [Fintype ι]
    [Nonempty ι] {F : α → ι → ℝ} (hF : Continuous F) : Continuous fun a => lse (F a) :=
  Continuous.log (by fun_prop) fun _ => (sum_exp_pos _).ne'

private theorem continuous_smax_comp {α : Type*} [TopologicalSpace α] {ι : Type*} [Fintype ι]
    [Nonempty ι] {F : α → ι → ℝ} (hF : Continuous F) (i : ι) :
    Continuous fun a => smax (F a) i :=
  Continuous.div (by fun_prop) (by fun_prop) fun _ => (sum_exp_pos _).ne'

private theorem continuous_smean_comp {α : Type*} [TopologicalSpace α] {ι : Type*} [Fintype ι]
    [Nonempty ι] {F D : α → ι → ℝ} (hF : Continuous F) (hD : Continuous D) :
    Continuous fun a => smean (F a) (D a) := by
  have hterm (i : ι) : Continuous fun a => smax (F a) i * D a i :=
    (continuous_smax_comp hF i).mul ((continuous_apply i).comp hD)
  simp only [smean_apply]
  fun_prop

omit [Fintype U] [Nonempty U] in
private theorem continuous_innerMax_gproc (x : U → V → E) :
    Continuous fun g => innerMax ε (gproc x g) :=
  continuous_pi fun u =>
    continuous_const.mul (continuous_lse_comp ((continuous_apply u).comp (continuous_gproc x)))

private theorem continuous_gweight (x : U → V → E) (u : U) (v : V) :
    Continuous fun g => gweight ε (gproc x g) u v :=
  (continuous_smax_comp (continuous_innerMax_gproc ε x) u).mul
    (continuous_smax_comp ((continuous_apply u).comp (continuous_gproc x)) v)

private theorem continuous_gweightMean (x : U → V → E) {D : E → U → V → ℝ} (hD : Continuous D) :
    Continuous fun g => gweightMean ε (gproc x g) (D g) :=
  continuous_smean_comp (continuous_innerMax_gproc ε x)
    (continuous_pi fun u => continuous_smean_comp
      ((continuous_apply u).comp (continuous_gproc x)) ((continuous_apply u).comp hD))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem integrable_iSup_finite {ι : Type*} [Finite ι] {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun a => ⨆ i, f i a) μ := by
  have := Fintype.ofFinite ι
  refine (integrable_finsetSum Finset.univ fun i _ => (hf i).norm).mono'
    (AEMeasurable.iSup fun i => (hf i).aemeasurable).aestronglyMeasurable (.of_forall fun a => ?_)
  cases isEmpty_or_nonempty ι
  · simp
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => f i a)
  exact hi ▸ Finset.single_le_sum (f := fun i => ‖f i a‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)

private theorem integrable_smoothMax (x : U → V → E) :
    Integrable (fun g => smoothMax ε (gproc x g)) (stdGaussian E) := by
  have hbd : Integrable (fun g : E =>
      |ε| * (‖x‖ * ‖g‖ + log (Fintype.card V)) + log (Fintype.card U)) (stdGaussian E) :=
    (((IsGaussian.integrable_fun_id.norm.const_mul _).add
      (integrable_const _)).const_mul _).add (integrable_const _)
  exact hbd.mono' (continuous_lse_comp (continuous_innerMax_gproc ε x)).aestronglyMeasurable
    (.of_forall fun g => abs_smoothMax_le ε (abs_gproc_le x g))

private theorem integrable_gweight_mul (x : U → V → E) (u : U) (v : V) {f : E → ℝ}
    (hf : Integrable f (stdGaussian E)) :
    Integrable (fun g => gweight ε (gproc x g) u v * f g) (stdGaussian E) :=
  hf.bdd_mul (continuous_gweight ε x u v).aestronglyMeasurable
    (.of_forall fun _ => abs_gweight_le_one ..)

private theorem integrable_glogSlope (x : U → V → E) (w : E) (u : U) (v : V) :
    Integrable (fun g => glogSlope ε (gproc x g) (gproc x w) u v) (stdGaussian E) := by
  have hcont : Continuous fun g => glogSlope ε (gproc x g) (gproc x w) u v :=
    (continuous_const.add (continuous_const.mul
      (continuous_smean_comp ((continuous_apply u).comp (continuous_gproc x))
        continuous_const))).sub
      (continuous_const.mul (continuous_gweightMean ε x continuous_const))
  exact .of_bound hcont.aestronglyMeasurable _
    (.of_forall fun g => abs_glogSlope_le ε (abs_gproc_le x w) u v)

private theorem integral_gweightMean (x : U → V → E) {D : E → U → V → ℝ}
    (hD : ∀ u v, Integrable (D · u v) (stdGaussian E)) :
    ∫ g, gweightMean ε (gproc x g) (D g) ∂stdGaussian E =
      ∑ u, ∑ v, ∫ g, gweight ε (gproc x g) u v * D g u v ∂stdGaussian E := by
  have hsum (u v) := integrable_gweight_mul ε x u v (hD u v)
  simp only [gweightMean_eq_sum]
  rw [integral_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ => hsum u v]
  simp only [integral_finsetSum _ fun v _ => hsum _ v]

private theorem integral_gweightMean_gproc (x y : U → V → E) :
    ∫ g, gweightMean ε (gproc x g) (gproc y g) ∂stdGaussian E =
      ∫ g, gweightMean ε (gproc x g) (fun u v => glogSlope ε (gproc x g) (gproc x (y u v)) u v)
        ∂stdGaussian E := by
  rw [integral_gweightMean ε x (D := gproc y) fun u v => IsGaussian.integrable_id.const_inner _,
    integral_gweightMean ε x fun u v => integrable_glogSlope ε x (y u v) u v]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have hw_int : Integrable (fun g => gweight ε (gproc x g) u v) (stdGaussian E) :=
    .of_bound (continuous_gweight ε x u v).aestronglyMeasurable 1
      (.of_forall fun g => abs_gweight_le_one ..)
  have hinner_int : Integrable (fun g => gweight ε (gproc x g) u v * ⟪y u v, g⟫) (stdGaussian E) :=
    integrable_gweight_mul ε x u v (IsGaussian.integrable_id.const_inner (y u v))
  refine integral_mul_inner_stdGaussian (fun g => ?_) hw_int
    (integrable_gweight_mul ε x u v (integrable_glogSlope ε x (y u v) u v)) hinner_int
  have hline (u' v') :
      HasDerivAt (fun s : ℝ => gproc x (g + s • y u v) u' v') (gproc x (y u v) u' v') 0 := by
    simpa only [gproc, inner_add_right, real_inner_smul_right, one_mul, id] using
      ((hasDerivAt_id (0 : ℝ)).mul_const ⟪x u' v', y u v⟫).const_add ⟪x u' v', g⟫
  have hder := hasDerivAt_gweight ε hline u v
  simpa only [HasLineDerivAt, zero_smul, add_zero] using hder

private theorem hasDerivAt_integral_smoothMax (x y : U → V → E) (θ : ℝ) :
    HasDerivAt
      (fun θ => ∫ g, smoothMax ε (gproc (sin θ • x + cos θ • y) g) ∂stdGaussian E)
      (∫ g, ε * gweightMean ε (gproc (sin θ • x + cos θ • y) g)
        (gproc (cos θ • x + -sin θ • y) g) ∂stdGaussian E) θ := by
  have hint (θ : ℝ) := integrable_smoothMax ε (sin θ • x + cos θ • y)
  have hcont : Continuous fun g =>
      ε * gweightMean ε (gproc (sin θ • x + cos θ • y) g) (gproc (cos θ • x + -sin θ • y) g) :=
    continuous_const.mul (continuous_gweightMean ε _ (continuous_gproc _))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun g => |ε| * ((‖x‖ + ‖y‖) * ‖g‖))
    (F' := fun θ g => ε * gweightMean ε (gproc (sin θ • x + cos θ • y) g)
      (gproc (cos θ • x + -sin θ • y) g))
    univ_mem (.of_forall fun θ => (hint θ).1) (hint θ) hcont.aestronglyMeasurable
    (.of_forall fun g θ _ => ?_)
    ((IsGaussian.integrable_fun_id.norm.const_mul _).const_mul _)
    (.of_forall fun g θ _ => hasDerivAt_smoothMax ε fun u v => ?_)).2
  · have hnsin : |-sin θ| ≤ 1 := (abs_neg _).trans_le (abs_sin_le_one θ)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_gweightMean_le ε (abs_gproc_blend_le (abs_cos_le_one θ) hnsin x y g)) (abs_nonneg ε)
  · simp only [gproc, Pi.add_apply, Pi.smul_apply, inner_add_left, real_inner_smul_left]
    exact ((hasDerivAt_sin θ).mul_const _).fun_add ((hasDerivAt_cos θ).mul_const _)

private theorem abs_integral_smoothMax_sub_le (hε : |ε| = 1) (x : U → V → E) {β : ℝ} (hβ : 0 ≤ β) :
    |∫ g, smoothMax ε (gproc (β • x) g) ∂stdGaussian E -
        β * ∫ g, ⨆ u, ε * ⨆ v, ⟪x u v, g⟫ ∂stdGaussian E| ≤
      log (Fintype.card V) + log (Fintype.card U) := by
  have hmax : Integrable (fun g => ⨆ u, ε * ⨆ v, ⟪x u v, g⟫) (stdGaussian E) :=
    integrable_iSup_finite fun u =>
      (integrable_iSup_finite fun v => IsGaussian.integrable_id.const_inner _).const_mul ε
  have hsmul (g) : gproc (β • x) g = fun u v => β * ⟪x u v, g⟫ := by
    ext u v
    exact real_inner_smul_left ..
  rw [← integral_const_mul, ← integral_sub (integrable_smoothMax ε _) (hmax.const_mul β)]
  have hpt (g) : ‖smoothMax ε (gproc (β • x) g) - β * ⨆ u, ε * ⨆ v, ⟪x u v, g⟫‖ ≤
      log (Fintype.card V) + log (Fintype.card U) := by
    rw [hsmul]
    exact abs_smoothMax_sub_le ε hε _ hβ
  simpa using norm_integral_le_of_norm_le_const (μ := stdGaussian E) (.of_forall hpt)

private theorem integral_smoothMax_le (hε : |ε| = 1) {x y : U → V → E}
    (horth : ∀ u v u' v', ⟪x u v, y u' v'⟫ = 0)
    (hrow : ∀ u v v', ε * ‖x u v - x u v'‖ ≤ ε * ‖y u v - y u v'‖)
    (hdist : ∀ u v u' v', u ≠ u' → ‖x u v - x u' v'‖ ≤ ‖y u v - y u' v'‖) :
    ∫ g, smoothMax ε (gproc x g) ∂stdGaussian E ≤
      ∫ g, smoothMax ε (gproc y g) ∂stdGaussian E := by
  have hslope {a b : ℝ} (hab : 0 ≤ a * b) :
      ∫ g, ε * gweightMean ε (gproc (a • x + b • y) g) (gproc (b • x + -a • y) g)
        ∂stdGaussian E ≤ 0 := by
    let n (u v) := a * b * (‖x u v‖ ^ 2 - ‖y u v‖ ^ 2) / 2
    let k (u v u' v') := a * b * (‖y u v - y u' v'‖ ^ 2 - ‖x u v - x u' v'‖ ^ 2) / 2
    have hcov (u v) : gproc (a • x + b • y) ((b • x + -a • y) u v) =
        fun u' v' => n u v + n u' v' + k u v u' v' := by
      ext u' v'
      simp only [gproc, n, k, Pi.add_apply, Pi.smul_apply, inner_add_left, inner_add_right,
        real_inner_smul_right, horth, real_inner_comm (x _ _) (y _ _), norm_sub_sq_real,
        real_inner_comm (x u v), real_inner_comm (y u v)]
      ring
    have hk_off (u v u' v') (hu : u ≠ u') : 0 ≤ k u v u' v' :=
      div_nonneg (mul_nonneg hab (sub_nonneg.2
        (pow_le_pow_left₀ (norm_nonneg _) (hdist u v u' v' hu) 2))) zero_le_two
    have hk_row (u v v') : 0 ≤ ε * k u v u v' := by
      rcases abs_eq zero_le_one |>.1 hε with rfl | rfl
      · simpa only [one_mul] using div_nonneg (mul_nonneg hab (sub_nonneg.2
          (pow_le_pow_left₀ (norm_nonneg _) (by simpa using hrow u v v') 2))) zero_le_two
      · have hsq : ‖y u v - y u v'‖ ^ 2 ≤ ‖x u v - x u v'‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (by linarith [hrow u v v']) 2
        have hk_le : k u v u v' ≤ 0 := div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hab (sub_nonpos.2 hsq)) zero_le_two
        linarith
    rw [integral_const_mul, integral_gweightMean_gproc, ← integral_const_mul]
    refine integral_nonpos fun g => ?_
    simp only [hcov, Pi.zero_apply]
    exact mul_gweightMean_glogSlope_nonpos ε hε _ n (fun _ _ => by simp [k]) hk_row hk_off
  have hder := hasDerivAt_integral_smoothMax ε x y
  have hanti : AntitoneOn
      (fun θ => ∫ g, smoothMax ε (gproc (sin θ • x + cos θ • y) g) ∂stdGaussian E)
      (Icc 0 (π / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 (π / 2))
      (fun θ _ => (hder θ).continuousAt.continuousWithinAt)
      (fun θ _ => (hder θ).hasDerivWithinAt) fun θ hθ => ?_
    have hmem : θ ∈ Icc 0 (π / 2) := interior_subset hθ
    have hsin : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hmem.1 (by linarith [hmem.2, pi_pos])
    have hcos : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hmem.1, pi_pos], hmem.2⟩
    exact hslope (mul_nonneg hsin hcos)
  have hpi2 : 0 ≤ π / 2 := by positivity
  simpa using hanti (left_mem_Icc.2 hpi2) (right_mem_Icc.2 hpi2) hpi2

omit [Fintype U] [Fintype V] in
private theorem gordon_comparison_finite_orth [Finite U] [Finite V] {ε : ℝ} (hε : |ε| = 1)
    (x y : U → V → E)
    (horth : ∀ u v u' v', ⟪x u v, y u' v'⟫ = 0)
    (hrow : ∀ u v v', ε * ‖x u v - x u v'‖ ≤ ε * ‖y u v - y u v'‖)
    (hdist : ∀ u v u' v', u ≠ u' → ‖x u v - x u' v'‖ ≤ ‖y u v - y u' v'‖) :
    ∫ g, ⨆ u, ε * ⨆ v, ⟪x u v, g⟫ ∂stdGaussian E ≤
      ∫ g, ⨆ u, ε * ⨆ v, ⟪y u v, g⟫ ∂stdGaussian E := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  by_contra hlt
  push Not at hlt
  let η := (∫ g, ⨆ u, ε * ⨆ v, ⟪x u v, g⟫ ∂stdGaussian E -
    ∫ g, ⨆ u, ε * ⨆ v, ⟪y u v, g⟫ ∂stdGaussian E) / 2
  have hη : 0 < η := by
    dsimp only [η]
    linarith
  let C := log (Fintype.card V) + log (Fintype.card U)
  let β := (2 * C + 1) / η
  have hC : 0 ≤ C := add_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)
  have hβ : 0 < β := by positivity
  have hsmooth : ∫ g, smoothMax ε (gproc (β • x) g) ∂stdGaussian E ≤
      ∫ g, smoothMax ε (gproc (β • y) g) ∂stdGaussian E := by
    refine integral_smoothMax_le ε hε ?_ ?_ ?_
    · simp [real_inner_smul_left, real_inner_smul_right, horth]
    · intro u v v'
      simp only [Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hβ]
      have h := mul_le_mul_of_nonneg_left (hrow u v v') hβ.le
      linarith
    · intro u v u' v' hu
      simp only [Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hβ]
      exact mul_le_mul_of_nonneg_left (hdist u v u' v' hu) hβ.le
  have hnx := abs_le.1 (abs_integral_smoothMax_sub_le ε hε x hβ.le)
  have hny := abs_le.1 (abs_integral_smoothMax_sub_le ε hε y hβ.le)
  have hle : β * ∫ g, ⨆ u, ε * ⨆ v, ⟪x u v, g⟫ ∂stdGaussian E ≤
      β * (∫ g, ⨆ u, ε * ⨆ v, ⟪y u v, g⟫ ∂stdGaussian E + η) := by
    have hβη : β * η = 2 * C + 1 := div_mul_cancel₀ _ hη.ne'
    rw [mul_add, hβη]
    linarith [hnx.1, hny.2]
  have hle' := le_of_mul_le_mul_left hle hβ
  dsimp only [η] at hle'
  linarith

end GordonFinite

section GordonPublic

/-- Finite-index Gordon (`ε = -1`) and Sudakov–Fernique (`ε = 1`) comparison: for `|ε| = 1` and
finite Gaussian processes with `ε * ‖x u v - x u v'‖ ≤ ε * ‖y u v - y u v'‖` within each row and
`‖x u v - x u' v'‖ ≤ ‖y u v - y u' v'‖` across distinct rows `u ≠ u'`,
`E[sup_u ε sup_v ⟪x u v, g₁⟫] ≤ E[sup_u ε sup_v ⟪y u v, g₂⟫]`. -/
theorem gordon_comparison_finite {U V E₁ E₂ : Type*} [Finite U] [Finite V]
    [Nonempty U] [Nonempty V]
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    {ε : ℝ} (hε : |ε| = 1) (x : U → V → E₁) (y : U → V → E₂)
    (hrow : ∀ u v v', ε * ‖x u v - x u v'‖ ≤ ε * ‖y u v - y u v'‖)
    (hdist : ∀ u v u' v', u ≠ u' → ‖x u v - x u' v'‖ ≤ ‖y u v - y u' v'‖) :
    ∫ g, ⨆ u, ε * ⨆ v, ⟪x u v, g⟫ ∂stdGaussian E₁ ≤
      ∫ g, ⨆ u, ε * ⨆ v, ⟪y u v, g⟫ ∂stdGaussian E₂ := by
  let x' : U → V → WithLp 2 (E₁ × E₂) := fun u v => WithLp.toLp 2 (x u v, 0)
  let y' : U → V → WithLp 2 (E₁ × E₂) := fun u v => WithLp.toLp 2 (0, y u v)
  have h1 := measurePreserving_fst.comp (measurePreserving_ofLp_stdGaussian (F₁ := E₁) (F₂ := E₂))
  have h2 := measurePreserving_snd.comp (measurePreserving_ofLp_stdGaussian (F₁ := E₁) (F₂ := E₂))
  rw [← h1.map_eq, integral_map h1.measurable.aemeasurable (h1.map_eq.symm ▸
      (AEMeasurable.iSup fun u => (AEMeasurable.iSup fun v =>
        (continuous_const.inner continuous_id).aemeasurable).const_mul ε).aestronglyMeasurable),
    ← h2.map_eq, integral_map h2.measurable.aemeasurable (h2.map_eq.symm ▸
      (AEMeasurable.iSup fun u => (AEMeasurable.iSup fun v =>
        (continuous_const.inner continuous_id).aemeasurable).const_mul ε).aestronglyMeasurable)]
  have hnx (a : E₁) : ‖WithLp.toLp 2 (a, (0 : E₂))‖ = ‖a‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp)
  have hny (b : E₂) : ‖WithLp.toLp 2 ((0 : E₁), b)‖ = ‖b‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp)
  have heq : (∀ p : WithLp 2 (E₁ × E₂),
        (⨆ u, ε * ⨆ v, ⟪x u v, (Prod.fst ∘ WithLp.ofLp) p⟫) = ⨆ u, ε * ⨆ v, ⟪x' u v, p⟫) ∧
      (∀ p : WithLp 2 (E₁ × E₂),
        (⨆ u, ε * ⨆ v, ⟪y u v, (Prod.snd ∘ WithLp.ofLp) p⟫) = ⨆ u, ε * ⨆ v, ⟪y' u v, p⟫) :=
    ⟨fun _ => by simp [x', WithLp.prod_inner_apply], fun _ => by simp [y', WithLp.prod_inner_apply]⟩
  simp_rw [heq.1, heq.2]
  refine gordon_comparison_finite_orth hε x' y' (by simp [x', y', WithLp.prod_inner_apply])
    (fun u v v' => by
      simpa only [x', y', ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self, hnx, hny] using hrow u v v')
    (fun u v u' v' hu => by
      simpa only [x', y', ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self, hnx, hny] using
        hdist u v u' v' hu)

end GordonPublic

section GordonCompact

private theorem abs_iSup_sub_iSup_le {α β : Type*} [Nonempty α] [Nonempty β]
    {f : α → ℝ} {g : β → ℝ} {c : ℝ}
    (h1 : ∀ a, ∃ b, |f a - g b| ≤ c) (h2 : ∀ b, ∃ a, |f a - g b| ≤ c)
    (hf : BddAbove (range f)) (hg : BddAbove (range g)) :
    |(⨆ a, f a) - (⨆ b, g b)| ≤ c := by
  rw [abs_le]
  constructor
  · have : (⨆ b, g b) ≤ (⨆ a, f a) + c := ciSup_le fun b => by
      obtain ⟨a, ha⟩ := h2 b
      linarith [(abs_le.1 ha).1, le_ciSup hf a]
    linarith
  · have : (⨆ a, f a) ≤ (⨆ b, g b) + c := ciSup_le fun a => by
      obtain ⟨b, hb⟩ := h1 a
      linarith [(abs_le.1 hb).2, le_ciSup hg b]
    linarith

private theorem lipschitz_iSup_compact {U V E : Type*} [PseudoMetricSpace U] [CompactSpace U]
    [Nonempty U] [PseudoMetricSpace V] [CompactSpace V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ε : ℝ} (hε : |ε| = 1) {z : U → V → E}
    (hz : Continuous z.uncurry) :
    ∃ K : ℝ≥0, LipschitzWith K (fun g : E => ⨆ u, ε * ⨆ v, ⟪z u v, g⟫) := by
  obtain ⟨M, hM⟩ := (isCompact_univ.image hz.norm).bddAbove
  let K : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  refine ⟨K, LipschitzWith.of_dist_le_mul fun g₁ g₂ => ?_⟩
  rw [Real.dist_eq, dist_eq_norm]
  have hbd (u : U) (v : V) (w : E) : |⟪z u v, w⟫| ≤ (K : ℝ) * ‖w‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((hM ⟨(u, v), mem_univ _, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _))
  have hbddV (u : U) (g : E) : BddAbove (range fun v => ⟪z u v, g⟫) := by
    have hc : Continuous fun v : V => ⟪z u v, g⟫ :=
      (hz.comp (continuous_const.prodMk continuous_id)).inner continuous_const
    simpa only [Set.image_univ] using (isCompact_univ.image hc).bddAbove
  have hbddU (g : E) : BddAbove (range fun u => ε * ⨆ v, ⟪z u v, g⟫) := by
    refine ⟨(K : ℝ) * ‖g‖, ?_⟩
    rintro _ ⟨u, rfl⟩
    have hsup : |⨆ v, ⟪z u v, g⟫| ≤ (K : ℝ) * ‖g‖ :=
      abs_le.2 ⟨(abs_le.1 (hbd u (Classical.arbitrary V) g)).1.trans (le_ciSup (hbddV u g) _),
        ciSup_le fun v => (abs_le.1 (hbd u v g)).2⟩
    refine (le_abs_self _).trans ?_
    rw [abs_mul, hε, one_mul]
    exact hsup
  have hrow_diff (u : U) :
      |ε * (⨆ v, ⟪z u v, g₁⟫) - ε * ⨆ v, ⟪z u v, g₂⟫| ≤ (K : ℝ) * ‖g₁ - g₂‖ := by
    rw [← mul_sub, abs_mul, hε, one_mul]
    have hpair (v : V) : |⟪z u v, g₁⟫ - ⟪z u v, g₂⟫| ≤ (K : ℝ) * ‖g₁ - g₂‖ := by
      rw [← inner_sub_right]
      exact hbd u v (g₁ - g₂)
    exact abs_iSup_sub_iSup_le (fun v => ⟨v, hpair v⟩) (fun v => ⟨v, hpair v⟩)
      (hbddV u g₁) (hbddV u g₂)
  exact abs_iSup_sub_iSup_le (fun u => ⟨u, hrow_diff u⟩) (fun u => ⟨u, hrow_diff u⟩)
    (hbddU g₁) (hbddU g₂)

private theorem abs_iSup_net_sub_le {U V E : Type*} [PseudoMetricSpace U] [CompactSpace U]
    [Nonempty U] [PseudoMetricSpace V] [CompactSpace V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U' : Set U} {V' : Set V} [Finite U'] [Finite V'] [Nonempty U'] [Nonempty V']
    {ε δ η : ℝ} (hε : |ε| = 1) (hδ : 0 < δ)
    (hU : ∀ u : U, ∃ u' : U', dist u u' < δ) (hV : ∀ v : V, ∃ v' : V', dist v v' < δ)
    {z : U → V → E} (hz_cont : Continuous z.uncurry)
    (hz : ∀ p q : U × V, dist p q < δ → dist (z p.1 p.2) (z q.1 q.2) < η) (g : E) :
    |(⨆ u, ε * ⨆ v, ⟪z u v, g⟫) - ⨆ u : U', ε * ⨆ v : V', ⟪z u v, g⟫| ≤ η * ‖g‖ := by
  have hbddV (u : U) : BddAbove (range fun v => ⟪z u v, g⟫) := by
    have hc : Continuous fun v : V => ⟪z u v, g⟫ :=
      (hz_cont.comp (continuous_const.prodMk continuous_id)).inner continuous_const
    simpa only [Set.image_univ] using (isCompact_univ.image hc).bddAbove
  have hbddU : BddAbove (range fun u => ε * ⨆ v, ⟪z u v, g⟫) := by
    obtain ⟨M, hM⟩ := (isCompact_univ.image hz_cont.norm).bddAbove
    refine ⟨|ε| * (M * ‖g‖), ?_⟩
    rintro _ ⟨u, rfl⟩
    have hv (v : V) : ⟪z u v, g⟫ ≤ M * ‖g‖ :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hM ⟨(u, v), mem_univ _, rfl⟩) (norm_nonneg g))
    have hlv (v : V) : -(M * ‖g‖) ≤ ⟪z u v, g⟫ :=
      (abs_le.1 ((abs_real_inner_le_norm (z u v) g).trans
        (mul_le_mul_of_nonneg_right (hM ⟨(u, v), mem_univ _, rfl⟩) (norm_nonneg g)))).1
    have hsup : |⨆ v, ⟪z u v, g⟫| ≤ M * ‖g‖ :=
      abs_le.2 ⟨(hlv (Classical.arbitrary V)).trans (le_ciSup (hbddV u) _), ciSup_le hv⟩
    exact (le_abs_self _).trans
      ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left hsup (abs_nonneg ε)))
  have hterm {u u' v v'} (hu : dist u u' < δ) (hv : dist v v' < δ) :
      |⟪z u v, g⟫ - ⟪z u' v', g⟫| ≤ η * ‖g‖ := by
    rw [← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((dist_eq_norm _ _).symm.trans_le
        (hz (u, v) (u', v') (max_lt hu hv)).le) (norm_nonneg g))
  have hrow_net {u u'} (hu : dist u u' < δ) :
      |ε * (⨆ v, ⟪z u v, g⟫) - ε * ⨆ v : V', ⟪z u' v, g⟫| ≤ η * ‖g‖ := by
    rw [← mul_sub, abs_mul, hε, one_mul]
    exact abs_iSup_sub_iSup_le (fun v => (hV v).imp fun _ => hterm hu)
      (fun v => ⟨v, hterm hu (by simp [hδ])⟩) (hbddV u) (Finite.bddAbove_range _)
  exact abs_iSup_sub_iSup_le (fun u => (hU u).imp fun _ => hrow_net)
    (fun u => ⟨u, hrow_net (by simp [hδ])⟩) hbddU (Finite.bddAbove_range _)

/-- Compact-index Gordon (`ε = -1`) and Sudakov–Fernique (`ε = 1`) comparison (Davidson–Szarek
2001, Lemma II.9): for compact metric spaces `U, V`, `|ε| = 1`, and continuous Gaussian processes
with `ε * ‖x u v - x u v'‖ ≤ ε * ‖y u v - y u v'‖` within each row and
`‖x u v - x u' v'‖ ≤ ‖y u v - y u' v'‖` across distinct rows `u ≠ u'`,
`E[sup_u ε sup_v ⟪x u v, g₁⟫] ≤ E[sup_u ε sup_v ⟪y u v, g₂⟫]`. -/
theorem gordon_comparison {U V E₁ E₂ : Type*} [PseudoMetricSpace U] [CompactSpace U] [Nonempty U]
    [PseudoMetricSpace V] [CompactSpace V] [Nonempty V]
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    {ε : ℝ} (hε : |ε| = 1) {x : U → V → E₁} {y : U → V → E₂}
    (hx : Continuous x.uncurry) (hy : Continuous y.uncurry)
    (hrow : ∀ u v v', ε * ‖x u v - x u v'‖ ≤ ε * ‖y u v - y u v'‖)
    (hdist : ∀ u v u' v', u ≠ u' → ‖x u v - x u' v'‖ ≤ ‖y u v - y u' v'‖) :
    ∫ g, ⨆ u, ε * ⨆ v, ⟪x u v, g⟫ ∂stdGaussian E₁ ≤
      ∫ g, ⨆ u, ε * ⨆ v, ⟪y u v, g⟫ ∂stdGaussian E₂ := by
  have hFx := integrable_of_lipschitz_stdGaussian (lipschitz_iSup_compact hε hx).choose_spec
  have hGy := integrable_of_lipschitz_stdGaussian (lipschitz_iSup_compact hε hy).choose_spec
  let z := ∫ g, ‖g‖ ∂stdGaussian E₁ + ∫ g, ‖g‖ ∂stdGaussian E₂
  have hη_bound (η : ℝ) (hη : 0 < η) :
      ∫ g, ⨆ u, ε * ⨆ v, ⟪x u v, g⟫ ∂stdGaussian E₁ ≤
        ∫ g, ⨆ u, ε * ⨆ v, ⟪y u v, g⟫ ∂stdGaussian E₂ + z * η := by
    obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous (hx.prodMk hy)) η hη
    obtain ⟨U', -, hUfin, hUcov⟩ := finite_cover_balls_of_compact (isCompact_univ (X := U)) hδ
    obtain ⟨V', -, hVfin, hVcov⟩ := finite_cover_balls_of_compact (isCompact_univ (X := V)) hδ
    have := hUfin.fintype
    have := hVfin.fintype
    have hU (u : U) : ∃ u' : U', dist u u' < δ := by simpa using hUcov (mem_univ u)
    have hV (v : V) : ∃ v' : V', dist v v' < δ := by simpa using hVcov (mem_univ v)
    have : Nonempty U' := (hU (Classical.arbitrary U)).nonempty
    have : Nonempty V' := (hV (Classical.arbitrary V)).nonempty
    have hintx : Integrable (fun g : E₁ => ⨆ u : U', ε * ⨆ v : V', ⟪x u v, g⟫) (stdGaussian E₁) :=
      integrable_iSup_finite fun u =>
        (integrable_iSup_finite fun v => IsGaussian.integrable_id.const_inner _).const_mul ε
    have hinty : Integrable (fun g : E₂ => ⨆ u : U', ε * ⨆ v : V', ⟪y u v, g⟫) (stdGaussian E₂) :=
      integrable_iSup_finite fun u =>
        (integrable_iSup_finite fun v => IsGaussian.integrable_id.const_inner _).const_mul ε
    have hlow := integral_mono hFx (hintx.add (IsGaussian.integrable_fun_id.norm.const_mul η))
      fun g => by
        have h2 := (abs_le.1 (abs_iSup_net_sub_le hε hδ hU hV hx
          (fun _ _ h => (max_lt_iff.1 (hclose h)).1) g)).2
        linarith [Pi.add_apply (fun g : E₁ => ⨆ u : U', ε * ⨆ v : V', ⟪x u v, g⟫) (η * ‖·‖) g]
    have hup := integral_mono hinty (hGy.add (IsGaussian.integrable_fun_id.norm.const_mul η))
      fun g => by
        have h2 := (abs_le.1 (abs_iSup_net_sub_le hε hδ hU hV hy
          (fun _ _ h => (max_lt_iff.1 (hclose h)).2) g)).1
        linarith [Pi.add_apply (fun g : E₂ => ⨆ u, ε * ⨆ v, ⟪y u v, g⟫) (η * ‖·‖) g]
    rw [integral_add' hintx (IsGaussian.integrable_fun_id.norm.const_mul η),
      integral_const_mul] at hlow
    rw [integral_add' hGy (IsGaussian.integrable_fun_id.norm.const_mul η),
      integral_const_mul] at hup
    have hfin := gordon_comparison_finite hε (fun (u : U') (v : V') => x u v) (fun u v => y u v)
      (fun _ _ _ => hrow ..) (fun u v u' v' hu => hdist u v u' v' (Subtype.coe_ne_coe.mpr hu))
    dsimp only [z]
    linarith
  by_contra hlt
  push Not at hlt
  have hz : 0 ≤ z :=
    add_nonneg (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
  let η := (∫ g, ⨆ u, ε * ⨆ v, ⟪x u v, g⟫ ∂stdGaussian E₁ -
    ∫ g, ⨆ u, ε * ⨆ v, ⟪y u v, g⟫ ∂stdGaussian E₂) / (2 * (z + 1))
  have hη : 0 < η := div_pos (sub_pos.2 hlt) (by positivity)
  have hle := hη_bound η hη
  have h2 : (z + 1) * η = (∫ g, ⨆ u, ε * ⨆ v, ⟪x u v, g⟫ ∂stdGaussian E₁ -
      ∫ g, ⨆ u, ε * ⨆ v, ⟪y u v, g⟫ ∂stdGaussian E₂) / 2 := by
    dsimp only [η]
    field_simp
  linarith [mul_lt_mul_of_pos_right (lt_add_one z) hη]

private example :
    let x : Fin 2 → Unit → ℝ := fun u _ => if u = 0 then 0 else 1
    let y : Fin 2 → Unit → ℝ := fun u _ => if u = 0 then 0 else 2
    ∫ g, ⨆ u, (1 : ℝ) * ⨆ v, ⟪x u v, g⟫ ∂stdGaussian ℝ ≤
      ∫ g, ⨆ u, (1 : ℝ) * ⨆ v, ⟪y u v, g⟫ ∂stdGaussian ℝ := by
  intro x y
  refine gordon_comparison_finite abs_one x y (fun _ _ _ => by simp) ?_
  intro u _ u' _ _
  fin_cases u <;> fin_cases u' <;> norm_num [x, y]

private example :
    let x : Unit → Fin 2 → ℝ := fun _ v => if v = 0 then 0 else 2
    let y : Unit → Fin 2 → ℝ := fun _ v => if v = 0 then 0 else 1
    ∫ g, ⨆ u, (-1 : ℝ) * ⨆ v, ⟪x u v, g⟫ ∂stdGaussian ℝ ≤
      ∫ g, ⨆ u, (-1 : ℝ) * ⨆ v, ⟪y u v, g⟫ ∂stdGaussian ℝ := by
  intro x y
  refine gordon_comparison_finite (by norm_num) x y ?_
    (fun u _ u' _ hu => (hu (Subsingleton.elim u u')).elim)
  intro _ v v'
  fin_cases v <;> fin_cases v' <;> norm_num [x, y]

end GordonCompact

end ProbabilityTheory
