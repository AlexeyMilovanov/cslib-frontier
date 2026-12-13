/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF.RealExpect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-PMF $L^p$ Moment Inequalities and Paley–Zygmund Anticoncentration

Provides finite-domain $L^p$ norms (`PMF.l1Norm`, `PMF.l4Norm`, `PMF.l8Norm`) complementing
`PMF.expect`, `PMF.inner`, and `PMF.l2Norm` from `CslibFrontier.Probability.PMF.RealExpect`,
together with finite Jensen (`sq_expect_le_expect_sq`), $L^p$ log-convexity between
$(L^1, L^2, L^4)$ and $(L^2, L^4, L^8)$ norms, and weighted Paley–Zygmund anticoncentration
bounds for real-valued functions on finite probability spaces (`PMF Ω`).

The weighted Paley–Zygmund inequality (`paley_zygmund_nonneg`) and fourth-moment
anticoncentration bound (`paley_zygmund_anticoncentrated_sharp`) adapt the classical
Paley–Zygmund second-moment inequality ([PaleyZygmund1932]; [ODonnell2014], Section 9.1 and
Proposition 9.4 for the uniform finite case, formalized separately in
`CslibFrontier.Foundations.Data.Finset.PaleyZygmund`) to arbitrary finite `PMF`s. The finite-`PMF`
$L^1$/$L^4$/$L^8$ norm wrappers, log-convexity inequalities, and `IsAnticoncentrated` predicate
are library-native derivations.

## Main definitions

* `Cslib.Probability.PMF.l1Norm`, `Cslib.Probability.PMF.l4Norm`, `Cslib.Probability.PMF.l8Norm`:
  finite-space $L^1$, $L^4$, and $L^8$ norms under a probability mass function (complementing
  `Cslib.Probability.PMF.l2Norm`).
* `Cslib.Probability.PMF.IsAnticoncentrated`: $(a, b)$-anticoncentration predicate
  $\Pr_\mu[|f(x)| \ge b \|f\|_{2,\mu}] \ge a$.

## Main results

* `Cslib.Probability.PMF.l2Norm_cube_le_l1_mul_l4_sq`,
  `Cslib.Probability.PMF.log_convexity_L1_L2_L4`,
  `Cslib.Probability.PMF.l4Norm_cube_le_l2_mul_l8_sq`,
  `Cslib.Probability.PMF.log_convexity_L2_L4_L8`: cleared-denominator and ratio log-convexity of
  finite $L^p$ norms.
* `Cslib.Probability.PMF.paley_zygmund_nonneg`,
  `Cslib.Probability.PMF.paley_zygmund_anticoncentrated_sharp`: weighted Paley–Zygmund
  anticoncentration bounds on finite probability mass functions.

## References

* [R. E. A. C. Paley, A. Zygmund,
  *A Note on Analytic Functions in the Unit Circle*][PaleyZygmund1932]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Section 9.1, Proposition 9.4
-/

public section

namespace Cslib.Probability.PMF

open Finset
open scoped BigOperators ENNReal

variable {Ω : Type*} [Fintype Ω]

/-- $L^1(\mu)$ norm $\|f\|_{1,\mu} = \mathbb{E}_\mu[|f|]$. -/
@[expose] protected noncomputable def l1Norm (μ : PMF Ω) (f : Ω → ℝ) : ℝ :=
  expect μ (fun x ↦ |f x|)

/-- $L^4(\mu)$ norm $\|f\|_{4,\mu} = \mathbb{E}_\mu[f^4]^{1/4}$. -/
@[expose] protected noncomputable def l4Norm (μ : PMF Ω) (f : Ω → ℝ) : ℝ :=
  expect μ (fun x ↦ f x ^ 4) ^ ((1 : ℝ) / 4)

/-- $L^8(\mu)$ norm $\|f\|_{8,\mu} = \mathbb{E}_\mu[f^8]^{1/8}$. -/
@[expose] protected noncomputable def l8Norm (μ : PMF Ω) (f : Ω → ℝ) : ℝ :=
  expect μ (fun x ↦ f x ^ 8) ^ ((1 : ℝ) / 8)

/-- $(a, b)$-anticoncentration of a real-valued random variable `f` under `μ`:
$\Pr_{x \sim \mu}[|f(x)| \ge b \cdot \|f\|_{2,\mu}] \ge a$. -/
@[expose] def IsAnticoncentrated (μ : PMF Ω) (f : Ω → ℝ) (a b : ℝ) : Prop :=
  a ≤ (μ.toOuterMeasure {x | b * PMF.l2Norm μ f ≤ |f x|}).toReal

/-- Nonnegativity of `PMF.l1Norm`. -/
theorem l1Norm_nonneg (μ : PMF Ω) (f : Ω → ℝ) : 0 ≤ PMF.l1Norm μ f :=
  sum_toReal_mul_nonneg μ fun _ _ ↦ abs_nonneg _

/-- Nonnegativity of `PMF.l4Norm`. -/
theorem l4Norm_nonneg (μ : PMF Ω) (f : Ω → ℝ) : 0 ≤ PMF.l4Norm μ f :=
  Real.rpow_nonneg (sum_toReal_mul_nonneg μ fun _ _ ↦ by positivity) _

/-- Fourth power of `PMF.l4Norm` is the fourth moment. -/
theorem l4Norm_pow_four (μ : PMF Ω) (f : Ω → ℝ) :
    PMF.l4Norm μ f ^ 4 = expect μ (fun x ↦ f x ^ 4) := by
  have hnn : 0 ≤ expect μ (fun x ↦ f x ^ 4) := sum_toReal_mul_nonneg μ fun _ _ ↦ by positivity
  rw [PMF.l4Norm, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

/-- Nonnegativity of `PMF.l8Norm`. -/
theorem l8Norm_nonneg (μ : PMF Ω) (f : Ω → ℝ) : 0 ≤ PMF.l8Norm μ f :=
  Real.rpow_nonneg (sum_toReal_mul_nonneg μ fun _ _ ↦ by positivity) _

/-- Eighth power of `PMF.l8Norm` is the eighth moment. -/
theorem l8Norm_pow_eight (μ : PMF Ω) (f : Ω → ℝ) :
    PMF.l8Norm μ f ^ 8 = expect μ (fun x ↦ f x ^ 8) := by
  have hnn : 0 ≤ expect μ (fun x ↦ f x ^ 8) := sum_toReal_mul_nonneg μ fun _ _ ↦ by positivity
  rw [PMF.l8Norm, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

/-- Jensen's inequality: $\mathbb{E}_\mu[f]^2 \le \mathbb{E}_\mu[f^2]$. -/
theorem sq_expect_le_expect_sq (μ : PMF Ω) (f : Ω → ℝ) :
    expect μ f ^ 2 ≤ expect μ (fun x ↦ f x ^ 2) := by
  have h := inner_sq_le μ f (fun _ ↦ 1)
  rw [inner_self_eq_expect_sq] at h
  simpa only [PMF.inner, expect, mul_one, one_pow, sum_toReal] using h

/-- Monotonicity of $L^p$ norms: $\|f\|_{2,\mu} \le \|f\|_{4,\mu}$. -/
theorem l2Norm_le_l4Norm (μ : PMF Ω) (f : Ω → ℝ) :
    PMF.l2Norm μ f ≤ PMF.l4Norm μ f := by
  have hsq : expect μ (fun x ↦ f x ^ 2) ^ 2 ≤ expect μ (fun x ↦ f x ^ 4) := by
    have h := sq_expect_le_expect_sq μ (fun x ↦ f x ^ 2)
    have h4 : (fun x : Ω ↦ (f x ^ 2) ^ 2) = fun x ↦ f x ^ 4 := funext fun x ↦ by ring
    rwa [h4] at h
  have h4 : PMF.l2Norm μ f ^ 4 ≤ PMF.l4Norm μ f ^ 4 := by
    rw [show PMF.l2Norm μ f ^ 4 = (PMF.l2Norm μ f ^ 2) ^ 2 by ring, l2Norm_sq, l4Norm_pow_four]
    exact hsq
  exact le_of_pow_le_pow_left₀ (by decide) (l4Norm_nonneg μ f) h4

/-- Core Cauchy–Schwarz moment inequality: for `u` nonnegative on `μ.support`,
$(\mathbb{E}_\mu[u^2])^3 \le (\mathbb{E}_\mu[u])^2 \cdot \mathbb{E}_\mu[u^4]$. -/
theorem expect_sq_cube_le (μ : PMF Ω) {u : Ω → ℝ} (hu : ∀ x ∈ μ.support, 0 ≤ u x) :
    expect μ (fun x ↦ u x ^ 2) ^ 3 ≤
      expect μ u ^ 2 * expect μ (fun x ↦ u x ^ 4) := by
  have h1 : expect μ (fun x ↦ u x ^ 2) ^ 2 ≤
      expect μ u * expect μ (fun x ↦ u x ^ 3) := by
    have hcs := inner_sq_le μ (fun x ↦ Real.sqrt (u x)) (fun x ↦ Real.sqrt (u x) * u x)
    have hL : PMF.inner μ (fun x ↦ Real.sqrt (u x)) (fun x ↦ Real.sqrt (u x) * u x) =
        expect μ (fun x ↦ u x ^ 2) :=
      sum_toReal_mul_congr_support μ fun x hx ↦ by
        rw [← mul_assoc (Real.sqrt (u x)), Real.mul_self_sqrt (hu x hx), sq]
    have hR1 : PMF.inner μ (fun x ↦ Real.sqrt (u x)) (fun x ↦ Real.sqrt (u x)) = expect μ u :=
      sum_toReal_mul_congr_support μ fun x hx ↦ Real.mul_self_sqrt (hu x hx)
    have hR2 : PMF.inner μ (fun x ↦ Real.sqrt (u x) * u x) (fun x ↦ Real.sqrt (u x) * u x) =
        expect μ (fun x ↦ u x ^ 3) :=
      sum_toReal_mul_congr_support μ fun x hx ↦ by
        have h : (Real.sqrt (u x) * u x) * (Real.sqrt (u x) * u x) =
            (Real.sqrt (u x) * Real.sqrt (u x)) * u x ^ 2 := by ring
        rw [h, Real.mul_self_sqrt (hu x hx)]
        ring
    rwa [hL, hR1, hR2] at hcs
  have h2 : expect μ (fun x ↦ u x ^ 3) ^ 2 ≤
      expect μ (fun x ↦ u x ^ 2) * expect μ (fun x ↦ u x ^ 4) := by
    have hcs := inner_sq_le μ u (fun x ↦ u x ^ 2)
    have hL : PMF.inner μ u (fun x ↦ u x ^ 2) = expect μ (fun x ↦ u x ^ 3) :=
      sum_congr rfl fun x _ ↦ by ring
    have hR2 : PMF.inner μ (fun x ↦ u x ^ 2) (fun x ↦ u x ^ 2) = expect μ (fun x ↦ u x ^ 4) :=
      sum_congr rfl fun x _ ↦ by ring
    rwa [hL, inner_self_eq_expect_sq, hR2] at hcs
  have hE2 : 0 ≤ expect μ (fun x ↦ u x ^ 2) := sum_toReal_mul_nonneg μ fun _ _ ↦ sq_nonneg _
  have h4 : expect μ (fun x ↦ u x ^ 2) ^ 4 ≤
      expect μ (fun x ↦ u x ^ 2) * (expect μ u ^ 2 * expect μ (fun x ↦ u x ^ 4)) := by
    calc expect μ (fun x ↦ u x ^ 2) ^ 4
        = (expect μ (fun x ↦ u x ^ 2) ^ 2) ^ 2 := by ring
      _ ≤ (expect μ u * expect μ (fun x ↦ u x ^ 3)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ = expect μ u ^ 2 * expect μ (fun x ↦ u x ^ 3) ^ 2 := by ring
      _ ≤ expect μ u ^ 2 *
            (expect μ (fun x ↦ u x ^ 2) * expect μ (fun x ↦ u x ^ 4)) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = _ := by ring
  rcases hE2.eq_or_lt with h0 | hpos
  · rw [← h0, zero_pow (by decide)]
    exact mul_nonneg (sq_nonneg _) (sum_toReal_mul_nonneg μ fun _ _ ↦ by positivity)
  · refine le_of_mul_le_mul_left ?_ hpos
    simpa [pow_succ'] using h4

/-- Cleared-denominator $L^1$-$L^2$-$L^4$ log-convexity inequality:
$\|f\|_{2,\mu}^3 \le \|f\|_{1,\mu} \cdot \|f\|_{4,\mu}^2$. -/
theorem l2Norm_cube_le_l1_mul_l4_sq (μ : PMF Ω) (f : Ω → ℝ) :
    PMF.l2Norm μ f ^ 3 ≤ PMF.l1Norm μ f * PMF.l4Norm μ f ^ 2 := by
  have hcore := expect_sq_cube_le μ (u := fun x ↦ |f x|) (fun _ _ ↦ abs_nonneg _)
  have h2 : expect μ (fun x ↦ |f x| ^ 2) = PMF.l2Norm μ f ^ 2 := by
    rw [l2Norm_sq]
    exact sum_congr rfl fun x _ ↦ by dsimp only; rw [sq_abs]
  have h4 : expect μ (fun x ↦ |f x| ^ 4) = PMF.l4Norm μ f ^ 4 := by
    rw [l4Norm_pow_four]
    exact sum_congr rfl fun x _ ↦ by
      dsimp only
      rw [show |f x| ^ 4 = (|f x| ^ 2) ^ 2 by ring, sq_abs]
      ring
  rw [h2, h4] at hcore
  have hsq : (PMF.l2Norm μ f ^ 3) ^ 2 ≤ (PMF.l1Norm μ f * PMF.l4Norm μ f ^ 2) ^ 2 := by
    calc (PMF.l2Norm μ f ^ 3) ^ 2 = (PMF.l2Norm μ f ^ 2) ^ 3 := by ring
      _ ≤ PMF.l1Norm μ f ^ 2 * PMF.l4Norm μ f ^ 4 := hcore
      _ = (PMF.l1Norm μ f * PMF.l4Norm μ f ^ 2) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (l1Norm_nonneg μ f) (sq_nonneg _)) hsq

/-- Log-convexity of finite $L^p$ norms ($p = 1, 2, 4$): for $\|f\|_{4,\mu} > 0$,
$\|f\|_{2,\mu}^3 / \|f\|_{4,\mu}^2 \le \|f\|_{1,\mu}$. -/
theorem log_convexity_L1_L2_L4 (μ : PMF Ω) (f : Ω → ℝ) (hf : 0 < PMF.l4Norm μ f) :
    PMF.l2Norm μ f ^ 3 / PMF.l4Norm μ f ^ 2 ≤ PMF.l1Norm μ f :=
  (div_le_iff₀ (sq_pos_of_pos hf)).mpr (l2Norm_cube_le_l1_mul_l4_sq μ f)

/-- Cleared-denominator $L^2$-$L^4$-$L^8$ log-convexity inequality:
$\|f\|_{4,\mu}^3 \le \|f\|_{2,\mu} \cdot \|f\|_{8,\mu}^2$. -/
theorem l4Norm_cube_le_l2_mul_l8_sq (μ : PMF Ω) (f : Ω → ℝ) :
    PMF.l4Norm μ f ^ 3 ≤ PMF.l2Norm μ f * PMF.l8Norm μ f ^ 2 := by
  have hcore := expect_sq_cube_le μ (u := fun x ↦ f x ^ 2) (fun _ _ ↦ sq_nonneg _)
  have h2 : expect μ (fun x ↦ f x ^ 2) = PMF.l2Norm μ f ^ 2 := (l2Norm_sq μ f).symm
  have h4 : expect μ (fun x ↦ (f x ^ 2) ^ 2) = PMF.l4Norm μ f ^ 4 := by
    rw [l4Norm_pow_four]
    exact sum_congr rfl fun x _ ↦ by ring
  have h8 : expect μ (fun x ↦ (f x ^ 2) ^ 4) = PMF.l8Norm μ f ^ 8 := by
    rw [l8Norm_pow_eight]
    exact sum_congr rfl fun x _ ↦ by ring
  rw [h4, h2, h8] at hcore
  have hpow4 : (PMF.l4Norm μ f ^ 3) ^ 4 ≤ (PMF.l2Norm μ f * PMF.l8Norm μ f ^ 2) ^ 4 := by
    calc (PMF.l4Norm μ f ^ 3) ^ 4 = (PMF.l4Norm μ f ^ 4) ^ 3 := by ring
      _ ≤ (PMF.l2Norm μ f ^ 2) ^ 2 * PMF.l8Norm μ f ^ 8 := hcore
      _ = (PMF.l2Norm μ f * PMF.l8Norm μ f ^ 2) ^ 4 := by ring
  exact le_of_pow_le_pow_left₀ (by decide)
    (mul_nonneg (l2Norm_nonneg μ f) (sq_nonneg _)) hpow4

/-- Log-convexity of finite $L^p$ norms ($p = 2, 4, 8$): for $\|f\|_{2,\mu} > 0$,
$\|f\|_{4,\mu} / \|f\|_{2,\mu} \le \|f\|_{8,\mu}^2 / \|f\|_{4,\mu}^2$. -/
theorem log_convexity_L2_L4_L8 (μ : PMF Ω) (f : Ω → ℝ) (hf : 0 < PMF.l2Norm μ f) :
    PMF.l4Norm μ f / PMF.l2Norm μ f ≤ PMF.l8Norm μ f ^ 2 / PMF.l4Norm μ f ^ 2 := by
  have h4pos : 0 < PMF.l4Norm μ f := lt_of_lt_of_le hf (l2Norm_le_l4Norm μ f)
  rw [div_le_div_iff₀ hf (sq_pos_of_pos h4pos)]
  calc PMF.l4Norm μ f * PMF.l4Norm μ f ^ 2 = PMF.l4Norm μ f ^ 3 := by ring
    _ ≤ PMF.l2Norm μ f * PMF.l8Norm μ f ^ 2 := l4Norm_cube_le_l2_mul_l8_sq μ f
    _ = PMF.l8Norm μ f ^ 2 * PMF.l2Norm μ f := by ring

/-- Weighted Paley–Zygmund inequality ([PaleyZygmund1932]; [ODonnell2014], Section 9.1) for a
random variable `Z` nonnegative on `μ.support`:
$((1 - \tau) \mathbb{E}_\mu[Z])^2 \le \Pr_\mu[Z \ge \tau \mathbb{E}_\mu[Z]] \cdot
\mathbb{E}_\mu[Z^2]$. -/
theorem paley_zygmund_nonneg (μ : PMF Ω) {Z : Ω → ℝ} (hZ : ∀ x ∈ μ.support, 0 ≤ Z x)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ((1 - τ) * expect μ Z) ^ 2 ≤
      (μ.toOuterMeasure {x | τ * expect μ Z ≤ Z x}).toReal *
        expect μ (fun x ↦ Z x ^ 2) := by
  classical
  set m := expect μ Z
  have hm0 : 0 ≤ m := sum_toReal_mul_nonneg μ hZ
  let E : Ω → ℝ := fun x ↦ if τ * m ≤ Z x then 1 else 0
  have hpt (x : Ω) : Z x ≤ τ * m + E x * Z x := by
    dsimp only [E]
    split_ifs with hx
    · linarith [mul_nonneg hτ0 hm0]
    · push Not at hx
      linarith
  have hsplit : m ≤ τ * m + PMF.inner μ E Z := by
    calc m = expect μ Z := rfl
      _ ≤ expect μ (fun x ↦ τ * m + E x * Z x) := sum_toReal_mul_mono_support μ fun x _ ↦ hpt x
      _ = τ * m + PMF.inner μ E Z := by rw [expect_add, expect_const, PMF.inner, expect]
  have h1m : (1 - τ) * m ≤ PMF.inner μ E Z := by linarith
  have hEsq : PMF.inner μ E E = (μ.toOuterMeasure {x | τ * m ≤ Z x}).toReal := by
    rw [toOuterMeasure_toReal_eq_sum_ite, PMF.inner]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases hx : τ * m ≤ Z x <;> simp [E, hx]
  calc ((1 - τ) * m) ^ 2 ≤ PMF.inner μ E Z ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (by linarith) hm0) h1m 2
    _ ≤ PMF.inner μ E E * PMF.inner μ Z Z := inner_sq_le μ E Z
    _ = _ := by rw [hEsq, inner_self_eq_expect_sq]

/-- Sharp Paley–Zygmund anticoncentration ([PaleyZygmund1932]; [ODonnell2014], Proposition 9.4):
any real-valued random variable `f` with positive fourth moment $\mathbb{E}_\mu[f^4] > 0$ is
$((1 - \theta^2)^2 \mathbb{E}[f^2]^2 / \mathbb{E}[f^4], \theta)$-anticoncentrated for
$\theta \in [0, 1]$. -/
theorem paley_zygmund_anticoncentrated_sharp (μ : PMF Ω) (f : Ω → ℝ)
    (hf : 0 < expect μ (fun x ↦ f x ^ 4)) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsAnticoncentrated μ f
      ((1 - θ ^ 2) ^ 2 * expect μ (fun x ↦ f x ^ 2) ^ 2 / expect μ (fun x ↦ f x ^ 4)) θ := by
  unfold IsAnticoncentrated
  rw [div_le_iff₀ hf]
  have hset : {x : Ω | θ ^ 2 * expect μ (fun y ↦ f y ^ 2) ≤ f x ^ 2} =
      {x : Ω | θ * PMF.l2Norm μ f ≤ |f x|} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [← sq_le_sq₀ (mul_nonneg hθ0 (l2Norm_nonneg μ f)) (abs_nonneg _), mul_pow,
      l2Norm_sq, sq_abs]
  have hpz := paley_zygmund_nonneg μ (Z := fun x ↦ f x ^ 2) (fun _ _ ↦ sq_nonneg _)
    (sq_nonneg θ) (by nlinarith)
  have h4eq : expect μ (fun x ↦ (f x ^ 2) ^ 2) = expect μ (fun x ↦ f x ^ 4) :=
    sum_congr rfl fun _ _ ↦ by ring
  rw [hset, h4eq] at hpz
  simpa only [mul_pow] using hpz

private example :
    IsAnticoncentrated (uniformOfFintype Bool) (fun b : Bool ↦ if b then (1 : ℝ) else 0)
      (9 / 32) (1 / 2) ∧
      ((uniformOfFintype Bool).toOuterMeasure
        {b | (1 / 2 : ℝ) * PMF.l2Norm (uniformOfFintype Bool)
          (fun b : Bool ↦ if b then (1 : ℝ) else 0) ≤
            |if b then (1 : ℝ) else 0|}).toReal < 1 := by
  set μ := uniformOfFintype Bool
  set f : Bool → ℝ := fun b ↦ if b then 1 else 0
  have h2 : expect μ (fun b ↦ f b ^ 2) = 1 / 2 := by
    simp [μ, f, expect, uniformOfFintype_apply]
  have h4 : expect μ (fun b ↦ f b ^ 4) = 1 / 2 := by
    simp [μ, f, expect, uniformOfFintype_apply]
  have hanti := paley_zygmund_anticoncentrated_sharp μ f (by rw [h4]; norm_num)
    (θ := 1 / 2) (by norm_num) (by norm_num)
  rw [h2, h4] at hanti
  refine ⟨by norm_num at hanti; exact hanti, ?_⟩
  have hfalse : ¬ ((1 / 2 : ℝ) * PMF.l2Norm μ f ≤ |f false|) := by
    have hpos : 0 < PMF.l2Norm μ f := Real.sqrt_pos.mpr (by rw [h2]; norm_num)
    simp only [f, Bool.false_eq_true, ↓reduceIte, abs_zero]
    linarith
  have hle : (μ.toOuterMeasure {b | (1 / 2 : ℝ) * PMF.l2Norm μ f ≤ |f b|}).toReal ≤
      (μ.toOuterMeasure {true}).toReal := by
    refine toOuterMeasure_toReal_mono μ fun b hb ↦ ?_
    cases b
    · exact absurd hb hfalse
    · rfl
  have htrue : (μ.toOuterMeasure {true}).toReal = 1 / 2 := by
    simp [μ, uniformOfFintype_apply]
  linarith

end Cslib.Probability.PMF
