/-
Copyright (c) 2026 Samuel Schlesinger, Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Renfei Zhou
-/

module
-- upstream: candidate (addition to `Cslib/Probability/PMF.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Finset.Density
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.ToReal

/-!
# Uniform experiments as averages

An experiment that starts by drawing `a` uniformly from a finite type and then runs `f a` outputs
`b` with probability the average over `a` of the probability that `f a` outputs `b`
(`toReal_uniformOfFintype_bind_apply`). In particular, a Boolean function `g` of a uniform sample
is `true` with probability the density of the set where `g` is `true`
(`toReal_uniformOfFintype_map_apply_true`). These translate experiments written with `PMF.bind`
into the vocabulary of `Finset.expect` (`𝔼`) and `Finset.dens`.

## Main results

* `Cslib.Probability.PMF.sum_le_affine`: average pointwise affine bounds.
* `Cslib.Probability.PMF.sum_map_mul`, `.sum_bind_mul`, `.tsum_toReal_map_mul_natCast`: average
  deterministic and random scores (including finite-source pushforwards onto arbitrary codomains).
* `Cslib.Probability.PMF.tsum_map_mul`, `.tsum_bind_mul`, `.tsum_pure_mul`: expectations of
  extended nonnegative scores under maps, random continuations, and point masses.
* `Cslib.Probability.PMF.tsum_pure_toReal_mul`, `.sum_pure_toReal_mul`: real expectations
  under a point mass evaluate the score at that point.
* `Cslib.Probability.PMF.sq_tsum_le_tsum_sq`: Jensen's inequality `E[g]² ≤ E[g²]` for a
  `[0, 1]`-valued score.
* `Cslib.Probability.PMF.toReal_uniformOfFintype_bind_apply`: a uniform first stage averages the
  second stages.
* `Cslib.Probability.PMF.toReal_uniformOfFintype_map_apply`: output probabilities are densities.
* `Cslib.Probability.PMF.sum_uniformOfFintype_map_mul`: an expectation under the image of a
  uniform sample is an average.
* `Cslib.Probability.PMF.toReal_uniformOfFintype_map_apply_true`: the probability that a Boolean
  function of a uniform sample is `true` is a density.
-/

public section

namespace Cslib.Probability.PMF

open Finset
open scoped BigOperators ENNReal

/-- Expectation of `k : β → ℝ≥0∞` under `p.map g` equals expectation of `k ∘ g` under `p`. -/
theorem tsum_map_mul {α β : Type*} (p : PMF α) (g : α → β) (k : β → ℝ≥0∞) :
    (∑' b, p.map g b * k b) = ∑' a, p a * k (g a) := by
  simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single (g a)]
  · simp
  · intro b hb
    simp [hb]

/-- Expectation of `k : β → ℝ≥0∞` under `p.bind f` decomposes as an iterated expectation. -/
theorem tsum_bind_mul {α β : Type*} (p : PMF α) (f : α → PMF β) (k : β → ℝ≥0∞) :
    (∑' b, (p.bind f) b * k b) = ∑' a, p a * ∑' b, f a b * k b := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact tsum_comm

/-- The expectation under a point mass is the value at the point. -/
theorem tsum_pure_mul {α : Type*} (a : α) (f : α → ℝ≥0∞) :
    ∑' x, PMF.pure a x * f x = f a := by
  rw [tsum_eq_single a (fun x hx => by simp [PMF.pure_apply, hx]), PMF.pure_apply_self, one_mul]

/-- Summing a real score against a point mass gives the score at that point. -/
theorem tsum_pure_toReal_mul {α : Type*} (a : α) (f : α → ℝ) :
    ∑' x, (PMF.pure a x).toReal * f x = f a := by
  rw [tsum_eq_single a fun x hx => by simp [PMF.pure_apply_of_ne _ _ hx],
    PMF.pure_apply_self, ENNReal.toReal_one, one_mul]

/-- The same point-mass expectation can be summed over any finite set containing the point. -/
theorem sum_pure_toReal_mul {α : Type*} {s : Finset α} {a : α} (ha : a ∈ s) (f : α → ℝ) :
    ∑ x ∈ s, (PMF.pure a x).toReal * f x = f a := by
  rw [← tsum_pure_toReal_mul a f]
  exact (tsum_eq_sum fun x hx => by
    simp [PMF.pure_apply_of_ne a x (fun h => hx (h.symm ▸ ha))]).symm

/-- Averaging a score after a deterministic map averages its composite with that map.
Adapted from the cslib `crypto` branch at `5ff69ca`. -/
theorem sum_map_mul {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → β) (score : β → ℝ) :
    ∑ b, ((p.map f) b).toReal * score b = ∑ a, (p a).toReal * score (f a) := by
  classical
  simp only [map_apply_toReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

/-- Real-valued expectation pushforward for `ℕ`-valued scores from a finite distribution `p` onto
an arbitrary codomain `β`. -/
theorem tsum_toReal_map_mul_natCast {α β : Type*} [Fintype α]
    (p : PMF α) (f : α → β) (c : β → ℕ) :
    (∑' b, ((p.map f) b).toReal * (c b : ℝ)) = ∑ a, (p a).toReal * (c (f a) : ℝ) := by
  have htsum := tsum_map_mul p f (fun b => (c b : ℝ≥0∞))
  conv_rhs at htsum => rw [tsum_fintype]
  have h1 := ENNReal.tsum_toReal_eq (f := fun b => (p.map f) b * (c b : ℝ≥0∞))
    fun b => ENNReal.mul_ne_top (PMF.apply_ne_top _ b) (ENNReal.natCast_ne_top _)
  have h2 := ENNReal.toReal_sum (s := Finset.univ) (f := fun a => p a * (c (f a) : ℝ≥0∞))
    fun a _ => ENNReal.mul_ne_top (PMF.apply_ne_top p a) (ENNReal.natCast_ne_top _)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1 h2
  exact h1.symm.trans ((congrArg ENNReal.toReal htsum).trans h2)

/-- Averaging a score after a random choice averages its conditional scores.
Adapted from the cslib `crypto` branch at `5ff69ca`. -/
theorem sum_bind_mul {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (kernel : α → PMF β) (score : β → ℝ) :
    ∑ b, (p.bind kernel b).toReal * score b =
      ∑ a, (p a).toReal * ∑ b, (kernel a b).toReal * score b := by
  simp only [bind_apply_toReal, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- The expectation of an affine score is the affine function of its expectation.
Adapted from the cslib `crypto` branch at `5ff69ca`. -/
theorem sum_affine {α : Type*} [Fintype α] (p : PMF α) (a b : ℝ) (score : α → ℝ) :
    (∑ x, (p x).toReal * (a + b * score x)) =
      a + b * ∑ x, (p x).toReal * score x := by
  simp only [mul_add, mul_left_comm _ b, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_toReal, one_mul, ← Finset.mul_sum]

/-- Pointwise affine bounds survive averaging over a finite distribution. -/
theorem sum_le_affine {α : Type*} [Fintype α] (p : PMF α) {a b : ℝ} {score bound : α → ℝ}
    (h : ∀ x, score x ≤ a + b * bound x) :
    (∑ x, (p x).toReal * score x) ≤ a + b * ∑ x, (p x).toReal * bound x :=
  (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) ENNReal.toReal_nonneg).trans_eq
    (sum_affine p a b bound)

/-- A uniform upper bound on a score also bounds its expectation. -/
theorem sum_mul_le {α : Type*} [Fintype α] (p : PMF α) (score : α → ℝ) (bound : ℝ)
    (hscore : ∀ a, score a ≤ bound) : ∑ a, (p a).toReal * score a ≤ bound :=
  (Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (hscore a) ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, sum_toReal, one_mul])

/-- Expected absolute difference between two conditional output probabilities at `b`, when both
kernels receive the same finite random input. -/
@[expose] noncomputable def meanAbsDiffAt {ι β : Type*} [Fintype ι] (μ : PMF ι) (b : β)
    (p q : ι → PMF β) : ℝ := ∑ y, (μ y).toReal * |(p y b).toReal - (q y b).toReal|

/-- The probability gap after mixing is bounded by the mean conditional gap. -/
theorem abs_bind_sub_le_meanAbsDiffAt {ι β : Type*} [Fintype ι] (μ : PMF ι) (b : β)
    (p q : ι → PMF β) :
    |(μ.bind p b).toReal - (μ.bind q b).toReal| ≤ meanAbsDiffAt μ b p q := by
  simp only [bind_apply_toReal, meanAbsDiffAt, ← Finset.sum_sub_distrib, ← mul_sub]
  simpa only [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using
    Finset.abs_sum_le_sum_abs (fun y => (μ y).toReal * ((p y b).toReal - (q y b).toReal))
      Finset.univ

/-- Triangle inequality for the mean conditional probability gap. -/
theorem meanAbsDiffAt_triangle {ι β : Type*} [Fintype ι] (μ : PMF ι) (b : β)
    (p q r : ι → PMF β) :
    meanAbsDiffAt μ b p r ≤ meanAbsDiffAt μ b p q + meanAbsDiffAt μ b q r := by
  unfold meanAbsDiffAt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le ..) ENNReal.toReal_nonneg

/-- A uniform upper bound on the mean absolute difference survives mixing over an arbitrary
discrete first stage. -/
theorem meanAbsDiffAt_bind_le {ι α β : Type*} [Fintype ι] (μ : PMF ι) (ν : PMF α)
    (b : β) (p q : α → ι → PMF β) {B : ℝ} (bound : ∀ j, meanAbsDiffAt μ b (p j) (q j) ≤ B) :
    meanAbsDiffAt μ b (fun y => ν.bind fun j => p j y) (fun y => ν.bind fun j => q j y) ≤ B := by
  have hk (k : α → ι → PMF β) (y : ι) : Summable fun j => (ν j).toReal * (k j y b).toReal :=
    summable_toReal_mul_of_abs_le ν _ (C := 1) fun j _ =>
      (abs_of_nonneg ENNReal.toReal_nonneg).trans_le (toReal_apply_le_one (k j y) b)
  have hdiff (y : ι) :
      Summable fun j => (ν j).toReal * ((p j y b).toReal - (q j y b).toReal) := by
    simpa only [mul_sub] using (hk p y).sub (hk q y)
  have habs (y : ι) :
      Summable fun j => (μ y).toReal * ((ν j).toReal * |(p j y b).toReal - (q j y b).toReal|) := by
    have hnorm := (hdiff y).norm.mul_left (μ y).toReal
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using hnorm
  have hbind (y : ι) :
      |((ν.bind fun j => p j y) b).toReal - ((ν.bind fun j => q j y) b).toReal| ≤
        ∑' j, (ν j).toReal * |(p j y b).toReal - (q j y b).toReal| := by
    rw [bind_apply_toReal_tsum, bind_apply_toReal_tsum, ← (hk p y).tsum_sub (hk q y)]
    simp_rw [← mul_sub]
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using
      norm_tsum_le_tsum_norm (hdiff y).norm
  have hmean : Summable fun j => (ν j).toReal * meanAbsDiffAt μ b (p j) (q j) := by
    simp_rw [meanAbsDiffAt, Finset.mul_sum, mul_left_comm ((ν _).toReal) ((μ _).toReal)]
    exact summable_sum fun y _ => habs y
  calc
    meanAbsDiffAt μ b (fun y => ν.bind fun j => p j y) (fun y => ν.bind fun j => q j y)
      ≤ ∑ y, (μ y).toReal * ∑' j, (ν j).toReal * |(p j y b).toReal - (q j y b).toReal| :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hbind y) ENNReal.toReal_nonneg
    _ = ∑ y, ∑' j, (μ y).toReal * ((ν j).toReal * |(p j y b).toReal - (q j y b).toReal|) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← tsum_mul_left]
    _ = ∑' j, ∑ y, (μ y).toReal * ((ν j).toReal * |(p j y b).toReal - (q j y b).toReal|) :=
          (Summable.tsum_finsetSum fun y _ => habs y).symm
    _ = ∑' j, (ν j).toReal * meanAbsDiffAt μ b (p j) (q j) := by
          refine tsum_congr fun j => ?_
          simp only [meanAbsDiffAt, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => mul_left_comm ..
    _ ≤ B := tsum_toReal_mul_le_of_support ν hmean fun j _ => bound j

/-- Mean absolute difference at `b` between two kernels that agree at `b` outside `bad` is
bounded by the probability mass of `bad`. -/
theorem meanAbsDiffAt_le_toOuterMeasure {ι β : Type*} [Fintype ι] (μ : PMF ι) (b : β)
    (p q : ι → PMF β) (bad : Set ι) (same : ∀ y, y ∉ bad → p y b = q y b) :
    meanAbsDiffAt μ b p q ≤ (μ.toOuterMeasure bad).toReal := by
  classical
  rw [toOuterMeasure_toReal_eq_sum_ite]
  refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  by_cases h : y ∈ bad
  · simp only [h, ↓reduceIte, abs_le]
    have hp0 : 0 ≤ (p y b).toReal := ENNReal.toReal_nonneg
    have hq0 : 0 ≤ (q y b).toReal := ENNReal.toReal_nonneg
    constructor <;> linarith [toReal_apply_le_one (p y) b, toReal_apply_le_one (q y) b]
  · simp [h, same y h]

/-- Jensen's inequality `E[g]² ≤ E[g²]` for a function with values in `[0, 1]`. -/
theorem sq_tsum_le_tsum_sq {α : Type*} (μ : PMF α) {g : α → ℝ} (h0 : ∀ a, 0 ≤ g a)
    (h1 : ∀ a, g a ≤ 1) :
    (∑' a, (μ a).toReal * g a) ^ 2 ≤ ∑' a, (μ a).toReal * g a ^ 2 :=
  sq_tsum_toReal_mul_le μ (C := 1) fun a _ => by
    rw [abs_of_nonneg (h0 a)]
    exact h1 a

variable {α β : Type*} [Fintype α] [Nonempty α]

/-- An experiment whose first stage draws `a` uniformly outputs `b` with probability the average
over `a` of the probability that the second stage `f a` outputs `b`. -/
theorem toReal_uniformOfFintype_bind_apply (f : α → PMF β) (b : β) :
    ((uniformOfFintype α).bind f b).toReal = 𝔼 a, (f a b).toReal := by
  simp only [bind_apply_toReal, uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, inv_mul_eq_div, Fintype.expect_eq_sum_div_card, sum_div]

/-- The mass of an output of a uniform sample is the density of its fiber. -/
theorem toReal_uniformOfFintype_map_apply [DecidableEq β] (f : α → β) (b : β) :
    ((uniformOfFintype α).map f b).toReal = dens {a | f a = b} := by
  rw [← PMF.bind_pure_comp, toReal_uniformOfFintype_bind_apply]
  have h (a : α) : ((Function.comp PMF.pure f a) b).toReal =
      if f a = b then 1 else 0 := by
    simp only [Function.comp_apply, PMF.pure_apply, eq_comm (a := b)]
    split_ifs <;> rfl
  simp only [h]
  exact Fintype.expect_boole _

/-- The expectation of `F` under the image of a uniform sample by `g` is the average of `F ∘ g`. -/
theorem sum_uniformOfFintype_map_mul [Fintype β] (g : α → β) (F : β → ℝ) :
    ∑ b, ((uniformOfFintype α).map g b).toReal * F b = 𝔼 a, F (g a) := by
  rw [sum_map_mul]
  simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Fintype.expect_eq_sum_div_card, inv_mul_eq_div, sum_div]

/-- A Boolean function `g` of a uniform sample is `true` with probability the density of the set
where `g` is `true`. -/
theorem toReal_uniformOfFintype_map_apply_true (g : α → Bool) :
    ((uniformOfFintype α).map g true).toReal = dens {a | g a = true} :=
  toReal_uniformOfFintype_map_apply g true

end Cslib.Probability.PMF
