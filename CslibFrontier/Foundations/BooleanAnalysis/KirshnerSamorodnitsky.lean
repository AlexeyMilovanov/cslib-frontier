/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity.LpNorm
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Data.Finset.Density
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.OneAddRpow
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kirshner–Samorodnitsky moment and tail bounds for low-degree Boolean polynomials

Let `f : (ι → Bool) → ℝ` be a polynomial of degree at most `w` on the `n`-dimensional Boolean cube
(`f ∈ BitString.lowDegree ℝ ι w`, `n = |ι|`), with `2 w ≤ n`. Kirshner and Samorodnitsky
[KirshnerSamorodnitsky2021, Theorem 1.3, Corollary 1.4, and Theorem 1.5] improve the Bonami–Beckner
hypercontractive moment ratio `𝔼 |f| ^ p / (𝔼 f ^ 2) ^ (p / 2) ≤ (p - 1) ^ (p w / 2)` to an
explicit exponent `ψ(p, w / n)` (in nats, `Cslib.BitString.ksPsi`):

* **Moment ratio bound** [KirshnerSamorodnitsky2021, Corollary 1.4]: for `p ≥ 2` and `2 w ≤ n`,
  `𝔼 |f| ^ p ≤ (𝔼 f ^ 2) ^ (p / 2) exp (n ψ(p, w / n))`
  (`Cslib.BitString.expect_abs_rpow_le_of_lowDegree`). At `p = 3` and `2 w ≤ n`, this specializes
  to `𝔼 |f| ^ 3 ≤ (𝔼 f ^ 2) ^ (3 / 2) exp (n (h(ρ) / 2 - γ(ρ)))` with `ρ = w / n` and
  `γ = Cslib.BitString.ksGamma` (`Cslib.BitString.expect_abs_pow_three_le_of_lowDegree`), matching
  [Saglam2027, Appendix A].
* **Upper tail bound** [KirshnerSamorodnitsky2021, Theorem 1.5]: for `0 < w`, `2 w ≤ n`, `f ≠ 0`,
  and `0 ≤ y ≤ 1 / 2`,
  `Pr[|f| ≥ ‖f‖₂ exp (n (τ(w / n, y) - h(w / n) / 2))] ≤ exp (n (h(y) - log 2))`
  (`Cslib.BitString.dens_ge_le_exp_binEntropy_sub_log_two`), where `τ = Cslib.BitString.ksTau`
  agrees with the integral exponent `Cslib.BitString.ksTailExponent` on `y ≤ 1 / 2 - √(ρ (1 - ρ))`
  and equals `(log 2 + h(ρ) - h(y)) / 2` beyond it. As printed, Theorem 1.5 fails at `w = 0` and
  `y = 0` (`f ≡ 1` has probability `1 > 2 ^ (-n)`), so `0 < w` is necessary for the `≥` event; on
  the non-Chebyshev integral sub-regime `0 ≤ y ≤ 1 / 2 - √(ρ (1 - ρ))` (where `τ` agrees with
  `Cslib.BitString.ksTailExponent`), the strict-event corollary
  `Cslib.BitString.dens_gt_le_exp_binEntropy_sub_log_two` drops both `0 < w` and `f ≠ 0`.

## Proof overview

Rather than inducting against Krawtchouk polynomials and tensorizing as in
[KirshnerSamorodnitsky2021, Section 4], we give a direct coordinate-by-coordinate proof via
two-point concavity and `L^{p/2}`-Minkowski:

1. For `p ≥ 2`, the function `v ↦ (((1 + √v) ^ p + (1 - √v) ^ p) / 2) ^ (2 / p)` is concave on
   `[0, 1]`: in `r = (1 - u) / (1 + u) ∈ (0, 1)`, the log-derivative of its slope reduces directly
   to `sinh ((p - 1) θ) ≥ (p - 1) sinh θ` (`r = e ^ (-θ)`). Its tangent line at `v = t ^ 2`,
   combined with `(a, b)` symmetry and `c₀ ≤ c₁`, gives the two-point inequality
   `((|a + b| ^ p + |a - b| ^ p) / 2) ^ (2 / p) ≤ c₀ a ^ 2 + c₁ b ^ 2`
   with `c₀ = h_p(t) ^ (2 / p) (1 - x_p(t))` and `c₁ = h_p(t) ^ (2 / p) x_p(t) / t ^ 2`.
2. Induction on `n` using Minkowski's inequality in `L^{p/2}` (`p / 2 ≥ 1`) tensorizes any such
   two-point bound into `‖f‖_p ^ 2 ≤ ∑_S c₀ ^ (n - |S|) c₁ ^ |S| f̂(S) ^ 2`
   (`Cslib.BitString.lpNorm_sq_le_sum_pow_mul_fourierCoeff_sq`).
3. Since `c₀ ≤ c₁` (`(1 + t) ^ (p - 2) ≥ (1 - t) ^ (p - 2)`), every degree-`w` polynomial satisfies
   `𝔼 |f| ^ p ≤ (𝔼 f ^ 2) ^ (p / 2) exp (n · ksMomentExp p (w / n) t)` for every `t ∈ (0, 1)` by
   Gibbs' inequality (`Cslib.one_sub_pow_mul_pow_le_exp_neg_binEntropy`). Taking the infimum over
   `t` gives Corollary 1.4 (`ksPsi`).
4. For the tail bound on `0 < y < 1 / 2 - √(ρ (1 - ρ))`, the positive quadratic root
   `r = ((1 - 2 ρ) + √((1 - 2 ρ) ^ 2 - 4 y (1 - y))) / (2 (1 - y))` yields explicit parameters
   `p = log ((1 - y) / y) / log (1 / r) ≥ 2` and `t = (1 - r) / (1 + r) ∈ (0, 1)` realizing
   Legendre duality (`Cslib.BitString.exists_ksMomentExp_eq_ksTailExponent`). Markov's inequality on
   `|f| ^ p` then gives Theorem 1.5; the endpoint `y = 0` follows from the low-degree `L∞`/`L²`
   bound (`Cslib.BitString.abs_le_sqrt_sum_choose_mul_lpNorm_two`) and the strict entropy ball bound
   (`Cslib.sum_choose_lt_exp_mul_binEntropy`), and `y ≥ 1 / 2 - √(ρ (1 - ρ))` is Chebyshev's
   inequality (`p = 2`).

## Main definitions

* `Cslib.BitString.ksParam`: the auxiliary parameter `x_p(t) = a(p, (1 - t) / 2)`.
* `Cslib.BitString.ksMomentExp`, `Cslib.BitString.ksPsi`: the Kirshner–Samorodnitsky moment
  exponent `ψ(p, ρ)` in nats.
* `Cslib.BitString.ksGamma`: the `p = 3` excess exponent `γ(ρ) = h(ρ) / 2 - ψ(3, ρ)` in nats.
* `Cslib.BitString.ksTailIntegrand`, `Cslib.BitString.ksTailExponent`, `Cslib.BitString.ksTau`:
  the Kirshner–Samorodnitsky tail exponent `τ(ρ, y)` in nats.

## Main results

* `Cslib.BitString.two_point_tangent_le`: the two-point tangent inequality for `p ≥ 2` and
  `t ∈ (0, 1)`.
* `Cslib.BitString.lpNorm_sq_le_sum_pow_mul_fourierCoeff_sq`: weighted Fourier `L^2`-to-`L^p`
  tensorization from any two-point bound.
* `Cslib.BitString.expect_abs_rpow_le_exp_ksMomentExp_of_lowDegree`: parametric moment bound for
  all `t ∈ (0, 1)`.
* `Cslib.BitString.expect_abs_rpow_le_of_lowDegree`: Kirshner–Samorodnitsky Corollary 1.4.
* `Cslib.BitString.expect_abs_pow_three_le_of_lowDegree`: third-moment specialization with
  `ksGamma`.
* `Cslib.BitString.abs_le_sqrt_sum_choose_mul_lpNorm_two`: low-degree `L∞`/`L²` bound.
* `Cslib.BitString.exists_ksMomentExp_eq_ksTailExponent`: Legendre-duality realization of the tail
  exponent.
* `Cslib.BitString.dens_ge_le_exp_binEntropy_sub_log_two`: Kirshner–Samorodnitsky Theorem 1.5
  (upper tail bound on `0 ≤ y ≤ 1 / 2` with `ksTau`, for `0 < w` and `f ≠ 0`).
* `Cslib.BitString.dens_gt_le_exp_binEntropy_sub_log_two`: strict-event upper tail bound on the
  non-Chebyshev integral sub-regime `0 ≤ y ≤ 1 / 2 - √((w / |ι|) (1 - w / |ι|))` with
  `ksTailExponent`, dropping `0 < w` and `f ≠ 0`.

## References

* [N. Kirshner and A. Samorodnitsky, *A moment ratio bound for polynomials and some extremal
  properties of Krawtchouk polynomials and Hamming spheres*][KirshnerSamorodnitsky2021],
  arXiv:1909.11929v1, Theorem 1.3, Corollary 1.4, Theorem 1.5, and Section 2.1.
* [M. Saglam, *Linear codes exceeding the Gilbert–Varshamov bound*][Saglam2027], STOC 2027
  submission 1516, Appendix A.
-/

public section

namespace Cslib.BitString

open Finset Real
open scoped BigOperators

private lemma binEntropy_eq (p : ℝ) :
    binEntropy p = -(p * log p) - (1 - p) * log (1 - p) := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog]
  ring

/-! ### Kirshner–Samorodnitsky exponents -/

section Exponents

/-- The auxiliary parameter `x_p(t) = t ((1 + t) ^ (p - 1) - (1 - t) ^ (p - 1)) /
((1 + t) ^ p + (1 - t) ^ p)` of [KirshnerSamorodnitsky2021, Lemma 2.5], written in terms of
`t = 1 - 2 δ ∈ [0, 1]` so that `ksParam p (1 - 2 δ) = a(p, δ)`. -/
@[expose] noncomputable def ksParam (p t : ℝ) : ℝ :=
  t * ((1 + t) ^ (p - 1) - (1 - t) ^ (p - 1)) / ((1 + t) ^ p + (1 - t) ^ p)

/-- The parametric moment exponent `log (((1 + t) ^ p + (1 - t) ^ p) / 2) - (p / 2) h(ρ) -
p ρ log t` in nats, whose infimum over `t ∈ (0, 1)` is `ksPsi p ρ`
[KirshnerSamorodnitsky2021, Proposition 2.6]. -/
@[expose] noncomputable def ksMomentExp (p ρ t : ℝ) : ℝ :=
  log (((1 + t) ^ p + (1 - t) ^ p) / 2) - p / 2 * binEntropy ρ - p * ρ * log t

/-- The Kirshner–Samorodnitsky moment ratio exponent `ψ(p, ρ)` in nats
[KirshnerSamorodnitsky2021, Proposition 2.6]: the infimum of `ksMomentExp p ρ t` over
`t ∈ (0, 1)`. The paper's base-`2` exponent equals `ksPsi p ρ / log 2`. -/
@[expose] noncomputable def ksPsi (p ρ : ℝ) : ℝ :=
  sInf (ksMomentExp p ρ '' Set.Ioo 0 1)

/-- The exponent `γ` of the Kirshner–Samorodnitsky third-moment bound as specialized in
[Saglam2027, Appendix A], in nats:
`γ(ρ) = -(ρ / 2) log ρ - 2 (1 - ρ) log (1 - ρ) - log 2 + (1 - 3 ρ / 2) log (2 - 3 ρ)`.
It satisfies `ksPsi 3 ρ = binEntropy ρ / 2 - ksGamma ρ` for `0 ≤ ρ ≤ 1 / 2`. -/
@[expose] noncomputable def ksGamma (ρ : ℝ) : ℝ :=
  -(ρ / 2 * log ρ) - 2 * (1 - ρ) * log (1 - ρ) - log 2 + (1 - 3 * ρ / 2) * log (2 - 3 * ρ)

/-- The integrand `log ((1 - 2 ρ + √((1 - 2 ρ) ^ 2 - 4 z (1 - z))) / (2 (1 - z)))` of the
Kirshner–Samorodnitsky tail exponent [KirshnerSamorodnitsky2021, §2.1.1] [Saglam2027, Appendix A],
in nats. -/
@[expose] noncomputable def ksTailIntegrand (ρ z : ℝ) : ℝ :=
  log ((1 - 2 * ρ + √((1 - 2 * ρ) ^ 2 - 4 * z * (1 - z))) / (2 * (1 - z)))

/-- The Kirshner–Samorodnitsky tail exponent `T(ρ, y) = h(ρ) + ∫_0^y ksTailIntegrand ρ z dz`
on `0 ≤ y ≤ 1 / 2 - √(ρ (1 - ρ))` [KirshnerSamorodnitsky2021, §2.1.2] [Saglam2027, Appendix A],
in nats. -/
@[expose] noncomputable def ksTailExponent (ρ y : ℝ) : ℝ :=
  binEntropy ρ + ∫ z in (0 : ℝ)..y, ksTailIntegrand ρ z

/-- The full Kirshner–Samorodnitsky tail exponent `τ(ρ, y)` on `0 ≤ ρ, y ≤ 1 / 2`, in nats
[KirshnerSamorodnitsky2021, §2.1.2]: equal to `ksTailExponent ρ y` for `y ≤ 1 / 2 - √(ρ (1 - ρ))`
and to `(log 2 + h(ρ) - h(y)) / 2` otherwise. -/
@[expose] noncomputable def ksTau (ρ y : ℝ) : ℝ :=
  if y ≤ 1 / 2 - √(ρ * (1 - ρ)) then ksTailExponent ρ y
  else (log 2 + binEntropy ρ - binEntropy y) / 2

/-- Complement identity `1 - ksParam p t = ((1 + t) ^ (p - 1) + (1 - t) ^ (p - 1)) /
((1 + t) ^ p + (1 - t) ^ p)` for `t ∈ (0, 1)`. -/
private theorem one_sub_ksParam {p t : ℝ} (hp : 2 ≤ p) (ht0 : 0 < t) (ht1 : t < 1) :
    1 - ksParam p t = ((1 + t) ^ (p - 1) + (1 - t) ^ (p - 1)) / ((1 + t) ^ p + (1 - t) ^ p) := by
  have h1p : 0 < 1 + t := by linarith
  have h1m : 0 < 1 - t := by linarith
  have hden : (1 + t) ^ p + (1 - t) ^ p ≠ 0 := by positivity
  have hp1 : (1 + t) ^ p = (1 + t) * (1 + t) ^ (p - 1) := by
    rw [← rpow_one_add' h1p.le (by linarith : 1 + (p - 1) ≠ 0)]; ring_nf
  have hm1 : (1 - t) ^ p = (1 - t) * (1 - t) ^ (p - 1) := by
    rw [← rpow_one_add' h1m.le (by linarith : 1 + (p - 1) ≠ 0)]; ring_nf
  rw [ksParam, one_sub_div hden]
  congr 1
  linarith [hp1, hm1]

/-- `ksParam p t` lies in `(0, 1 / 2)` for `p ≥ 2` and `t ∈ (0, 1)`. -/
theorem ksParam_mem_Ioo {p t : ℝ} (hp : 2 ≤ p) (ht0 : 0 < t) (ht1 : t < 1) :
    ksParam p t ∈ Set.Ioo 0 (1 / 2) := by
  have h1p : 0 < 1 + t := by linarith
  have h1m : 0 < 1 - t := by linarith
  have hden : 0 < (1 + t) ^ p + (1 - t) ^ p := by positivity
  have hlt : (1 - t) ^ (p - 1) < (1 + t) ^ (p - 1) :=
    rpow_lt_rpow h1m.le (by linarith) (by linarith)
  constructor
  · exact div_pos (mul_pos ht0 (sub_pos.2 hlt)) hden
  · suffices ksParam p t < 1 - ksParam p t by linarith
    rw [one_sub_ksParam hp ht0 ht1, ksParam, div_lt_div_iff_of_pos_right hden]
    have hp_pos : 0 < (1 + t) ^ (p - 1) := by positivity
    have hm_pos : 0 < (1 - t) ^ (p - 1) := by positivity
    nlinarith

/-- Monotonicity of Fourier degree weights: `1 - ksParam p t ≤ ksParam p t / t ^ 2` for `p ≥ 2`
and `t ∈ (0, 1)`, equivalent to `(1 - t) ^ (p - 2) ≤ (1 + t) ^ (p - 2)`. -/
private theorem one_sub_ksParam_le_ksParam_div_sq {p t : ℝ} (hp : 2 ≤ p) (ht0 : 0 < t)
    (ht1 : t < 1) : 1 - ksParam p t ≤ ksParam p t / t ^ 2 := by
  have h1p : 0 < 1 + t := by linarith
  have h1m : 0 < 1 - t := by linarith
  have hden : 0 < (1 + t) ^ p + (1 - t) ^ p := by positivity
  rw [one_sub_ksParam hp ht0 ht1, ksParam, div_div, div_le_div_iff₀ hden (by positivity)]
  have hpow : (1 - t) ^ (p - 2) ≤ (1 + t) ^ (p - 2) :=
    rpow_le_rpow h1m.le (by linarith) (by linarith)
  have hp1 : (1 + t) ^ (p - 1) = (1 + t) * (1 + t) ^ (p - 2) := by
    rw [← rpow_one_add' h1p.le (by linarith : 1 + (p - 2) ≠ 0)]; ring_nf
  have hm1 : (1 - t) ^ (p - 1) = (1 - t) * (1 - t) ^ (p - 2) := by
    rw [← rpow_one_add' h1m.le (by linarith : 1 + (p - 2) ≠ 0)]; ring_nf
  have hdiff : t * ((1 + t) ^ (p - 1) + (1 - t) ^ (p - 1)) ≤
      (1 + t) ^ (p - 1) - (1 - t) ^ (p - 1) := by
    rw [hp1, hm1]
    nlinarith [mul_pos h1p h1m]
  have hmul := mul_le_mul_of_nonneg_right hdiff (mul_nonneg ht0.le hden.le)
  linarith [hmul]

/-- For `p ≥ 2`, `ksParam p` is strictly increasing on `(0, 1)`
[KirshnerSamorodnitsky2021, Lemma 2.5]. -/
theorem strictMonoOn_ksParam {p : ℝ} (hp : 2 ≤ p) : StrictMonoOn (ksParam p) (Set.Ioo 0 1) := by
  -- Write `1 - 2 * ksParam p t = g ((1 - t) / (1 + t))`, `g r = (r + r ^ (p - 1)) / (1 + r ^ p)`.
  let g : ℝ → ℝ := fun r => (r + r ^ (p - 1)) / (1 + r ^ p)
  have hg : StrictMonoOn g (Set.Ioo 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
    · refine ContinuousOn.div ?_ ?_ fun r hr => by
        have := rpow_nonneg hr.1.le p
        positivity
      · exact continuousOn_id.add
          (ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr (by linarith))
      · exact continuousOn_const.add
          (ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr (by linarith))
    · intro r hr
      rw [interior_Ioo] at hr
      have hr0 : 0 < r := hr.1
      have hr1 : r < 1 := hr.2
      have hden : 0 < 1 + r ^ p := by positivity
      have hd1 : HasDerivAt (fun x : ℝ => x + x ^ (p - 1)) (1 + (p - 1) * r ^ (p - 2)) r := by
        refine ((hasDerivAt_id r).add
          (hasDerivAt_rpow_const (p := p - 1) (Or.inl hr0.ne'))).congr_deriv ?_
        rw [show p - 1 - 1 = p - 2 by ring]
      have hd2 : HasDerivAt (fun x : ℝ => 1 + x ^ p) (p * r ^ (p - 1)) r := by
        simpa using (hasDerivAt_rpow_const (p := p) (Or.inl hr0.ne')).const_add (1 : ℝ)
      have hdg : HasDerivAt g
          (((1 + (p - 1) * r ^ (p - 2)) * (1 + r ^ p) -
            (r + r ^ (p - 1)) * (p * r ^ (p - 1))) / (1 + r ^ p) ^ 2) r :=
        hd1.div hd2 hden.ne'
      rw [hdg.deriv]
      refine div_pos ?_ (sq_pos_of_pos hden)
      have hrp : r ^ (p - 2) * r ^ p = r ^ (2 * p - 2) := by
        rw [← rpow_add hr0]
        congr 1
        ring
      have hrr : r * r ^ (p - 1) = r ^ p := by
        rw [← rpow_one_add' hr0.le (by linarith : 1 + (p - 1) ≠ 0)]
        ring_nf
      have hr2 : r ^ (p - 1) * r ^ (p - 1) = r ^ (2 * p - 2) := by
        rw [← rpow_add hr0]
        congr 1
        ring
      have hr2' : r ^ (p - 2) * r ^ 2 = r ^ p := by
        rw [← rpow_natCast r 2, ← rpow_add hr0]
        congr 1
        ring
      have hnum : (1 + (p - 1) * r ^ (p - 2)) * (1 + r ^ p) -
          (r + r ^ (p - 1)) * (p * r ^ (p - 1)) =
          (1 - r ^ (2 * p - 2)) + (p - 1) * r ^ (p - 2) * (1 - r ^ 2) := by
        linear_combination (p - 1) * hrp - p * hrr - p * hr2 + (p - 1) * hr2'
      rw [hnum]
      have h1 : 0 < 1 - r ^ (2 * p - 2) := sub_pos.2 (rpow_lt_one hr0.le hr1 (by linarith))
      have h2 : 0 < 1 - r ^ 2 := by nlinarith
      have hp1 : 0 < p - 1 := by linarith
      positivity
  have hrel : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 1 - 2 * ksParam p t = g ((1 - t) / (1 + t)) := by
    intro t ht
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have h1m : 0 < 1 - t := by linarith [ht.2]
    set r := (1 - t) / (1 + t) with hr
    have hr0 : 0 < r := div_pos h1m h1p
    have h1mr : 1 - t = r * (1 + t) := by rw [hr, div_mul_cancel₀ _ h1p.ne']
    have h2t : 2 * t = (1 + t) * (1 - r) := by linarith [h1mr]
    have hp1 : (1 + t) ^ p = (1 + t) * (1 + t) ^ (p - 1) := by
      rw [← rpow_one_add' h1p.le (by linarith : 1 + (p - 1) ≠ 0)]
      ring_nf
    have hrr : r ^ p = r * r ^ (p - 1) := by
      rw [← rpow_one_add' hr0.le (by linarith : 1 + (p - 1) ≠ 0)]
      ring_nf
    have hmp : (1 - t) ^ p = r ^ p * (1 + t) ^ p := by rw [h1mr, mul_rpow hr0.le h1p.le]
    have hmp1 : (1 - t) ^ (p - 1) = r ^ (p - 1) * (1 + t) ^ (p - 1) := by
      rw [h1mr, mul_rpow hr0.le h1p.le]
    have hden1 : (1 + t) ^ p + (1 - t) ^ p ≠ 0 := by positivity
    have hden2 : 1 + r ^ p ≠ 0 := by positivity
    dsimp only [g]
    rw [ksParam]
    field_simp [hden1, hden2]
    rw [hmp, hmp1, hp1, h2t, hrr]
    ring
  intro t₁ ht₁ t₂ ht₂ hlt
  have hr₁ : (1 - t₁) / (1 + t₁) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith [ht₁.2]) (by linarith [ht₁.1]),
     (div_lt_one (by linarith [ht₁.1])).2 (by linarith [ht₁.1])⟩
  have hr₂ : (1 - t₂) / (1 + t₂) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith [ht₂.2]) (by linarith [ht₂.1]),
     (div_lt_one (by linarith [ht₂.1])).2 (by linarith [ht₂.1])⟩
  have hrlt : (1 - t₂) / (1 + t₂) < (1 - t₁) / (1 + t₁) := by
    rw [div_lt_div_iff₀ (by linarith [ht₂.1]) (by linarith [ht₁.1])]
    nlinarith
  have hglt := hg hr₂ hr₁ hrlt
  rw [← hrel t₁ ht₁, ← hrel t₂ ht₂] at hglt
  linarith

/-- For `p ≥ 2` and `0 < ρ < 1 / 2`, `ksMomentExp p ρ` achieves its global minimum on `(0, 1)` at
any `t ∈ (0, 1)` solving `ksParam p t = ρ`, so `ksPsi p ρ = ksMomentExp p ρ t`. -/
theorem ksPsi_eq_ksMomentExp {p ρ t₀ : ℝ} (hp : 2 ≤ p) (ht₀ : t₀ ∈ Set.Ioo 0 1)
    (hparam : ksParam p t₀ = ρ) : ksPsi p ρ = ksMomentExp p ρ t₀ := by
  have hp0 : 0 < p := by linarith
  have hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (ksMomentExp p ρ) (p / t * (ksParam p t - ρ)) t := by
    intro t ht
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have h1m : 0 < 1 - t := by linarith [ht.2]
    have hsum : 0 < ((1 + t) ^ p + (1 - t) ^ p) / 2 := by positivity
    have h1 := ((hasDerivAt_one_add_rpow p (by linarith [ht.1] : -1 < t)).add
      (hasDerivAt_one_sub_rpow p ht.2)).div_const 2
    have hlog := h1.log hsum.ne'
    have h2 := (hasDerivAt_log ht.1.ne').const_mul (p * ρ)
    refine ((hlog.sub (hasDerivAt_const t (p / 2 * binEntropy ρ))).sub h2).congr_deriv ?_
    dsimp only [Pi.add_apply]
    rw [ksParam]
    have hden : (1 + t) ^ p + (1 - t) ^ p ≠ 0 := by positivity
    field_simp [ht.1.ne', hden]
    ring
  have hmvt : ∀ {a b : ℝ}, a ∈ Set.Ioo (0 : ℝ) 1 → b ∈ Set.Ioo (0 : ℝ) 1 → a < b →
      ∃ c ∈ Set.Ioo a b,
        ksMomentExp p ρ b - ksMomentExp p ρ a = (b - a) * (p / c * (ksParam p c - ρ)) := by
    intro a b ha hb hab
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (ksMomentExp p ρ)
      (fun x => p / x * (ksParam p x - ρ)) hab
      (fun x hx => (hd x ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩).continuousAt.continuousWithinAt)
      (fun x hx => hd x ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩)
    exact ⟨c, hc, by rw [hslope, mul_div_cancel₀ _ (sub_pos.2 hab).ne']⟩
  have hmin : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ksMomentExp p ρ t₀ ≤ ksMomentExp p ρ t := by
    intro t ht
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · obtain ⟨c, hc, heq⟩ := hmvt ht ht₀ hlt
      have hkc := strictMonoOn_ksParam hp ⟨ht.1.trans hc.1, hc.2.trans ht₀.2⟩ ht₀ hc.2
      have hc0 : 0 < c := ht.1.trans hc.1
      have : (t₀ - t) * (p / c * (ksParam p c - ρ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith)
          (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hp0.le hc0.le) (by linarith [hparam]))
      linarith
    · exact le_rfl
    · obtain ⟨c, hc, heq⟩ := hmvt ht₀ ht hgt
      have hkc := strictMonoOn_ksParam hp ht₀ ⟨ht₀.1.trans hc.1, hc.2.trans ht.2⟩ hc.1
      have hc0 : 0 < c := ht₀.1.trans hc.1
      have : 0 ≤ (t - t₀) * (p / c * (ksParam p c - ρ)) :=
        mul_nonneg (by linarith) (mul_nonneg (div_nonneg hp0.le hc0.le) (by linarith [hparam]))
      linarith
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨ksMomentExp p ρ t₀, by rintro _ ⟨t, ht, rfl⟩; exact hmin t ht⟩ ⟨t₀, ht₀, rfl⟩
  · exact le_csInf ⟨ksMomentExp p ρ t₀, t₀, ht₀, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hmin t ht)

/-- For `p = 3` and `0 ≤ ρ ≤ 1 / 2`, `ksPsi 3 ρ = h(ρ) / 2 - ksGamma ρ` [Saglam2027, Appendix A]:
on `(0, 1 / 2)` the closed-form parameter `t = √(ρ / (2 - 3 ρ)) ∈ (0, 1)` solves `ksParam 3 t = ρ`,
while `ρ = 0` and `ρ = 1 / 2` follow as the `t → 0⁺` and `t → 1⁻` infima. -/
theorem ksPsi_three_eq {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2) :
    ksPsi 3 ρ = binEntropy ρ / 2 - ksGamma ρ := by
  have havg3 (t : ℝ) : ((1 + t) ^ (3 : ℝ) + (1 - t) ^ (3 : ℝ)) / 2 = 1 + 3 * t ^ 2 := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, rpow_natCast, rpow_natCast]
    ring
  rcases hρ0.eq_or_lt with rfl | hρ0
  · have hrhs : binEntropy 0 / 2 - ksGamma 0 = 0 := by norm_num [ksGamma]
    rw [hrhs, ksPsi]
    have hnonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ ksMomentExp 3 0 t := fun t ht => by
      rw [ksMomentExp, havg3, binEntropy_zero, mul_zero, sub_zero, mul_zero, zero_mul, sub_zero]
      exact log_nonneg (by nlinarith [sq_nonneg t])
    have hbdd : BddBelow (ksMomentExp 3 0 '' Set.Ioo 0 1) :=
      ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact hnonneg x hx⟩
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
      (le_csInf ⟨ksMomentExp 3 0 (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
        (by rintro _ ⟨x, hx, rfl⟩; exact hnonneg x hx))
    set t := min (1 / 2) (√(ε / 3))
    have ht0 : 0 < t := lt_min (by norm_num) (sqrt_pos.2 (by positivity))
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have ht2 : t ^ 2 ≤ ε / 3 :=
      (pow_le_pow_left₀ ht0.le (min_le_right _ _) 2).trans_eq (sq_sqrt (by positivity))
    refine (csInf_le hbdd ⟨t, ⟨ht0, ht1⟩, rfl⟩).trans ?_
    rw [ksMomentExp, havg3, binEntropy_zero]
    have hlog := log_le_sub_one_of_pos (show 0 < 1 + 3 * t ^ 2 by positivity)
    linarith
  rcases hρ.eq_or_lt with rfl | hρ
  · have hHhalf : binEntropy (1 / 2) = log 2 := by rw [one_div, binEntropy_two_inv]
    have hrhs : binEntropy (1 / 2) / 2 - ksGamma (1 / 2) = log 2 / 2 := by
      rw [hHhalf, ksGamma]
      norm_num
      simp only [one_div, log_inv]
      ring
    rw [hrhs, ksPsi]
    have hlb : ∀ t ∈ Set.Ioo (0 : ℝ) 1, log 2 / 2 ≤ ksMomentExp 3 (1 / 2) t := fun t ht => by
      rw [ksMomentExp, havg3, hHhalf]
      set s := √t
      have hs : 0 < s := sqrt_pos.2 ht.1
      have ht_eq : t = s ^ 2 := (sq_sqrt ht.1.le).symm
      have hamgm : 4 * s ^ 3 ≤ 1 + 3 * t ^ 2 := by
        rw [ht_eq]
        nlinarith [sq_nonneg (s - 1), mul_nonneg (sq_nonneg (s - 1))
          (show 0 ≤ 3 * s ^ 2 + 2 * s + 1 by positivity)]
      real_log [hamgm, ht_eq]
    have hbdd : BddBelow (ksMomentExp 3 (1 / 2) '' Set.Ioo 0 1) :=
      ⟨log 2 / 2, by rintro _ ⟨x, hx, rfl⟩; exact hlb x hx⟩
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
      (le_csInf ⟨ksMomentExp 3 (1 / 2) (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
        (by rintro _ ⟨x, hx, rfl⟩; exact hlb x hx))
    set t := (1 + ε / 2)⁻¹
    have ht0 : 0 < t := by positivity
    have ht1 : t < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    refine (csInf_le hbdd ⟨t, ⟨ht0, ht1⟩, rfl⟩).trans ?_
    rw [ksMomentExp, havg3, hHhalf]
    have h1 : log (1 + 3 * t ^ 2) ≤ 2 * log 2 := by
      have : 1 + 3 * t ^ 2 ≤ 4 := by nlinarith
      real_log [this]
    have h2 : -log t ≤ ε / 2 := by
      rw [show -log t = log (1 + ε / 2) by simp [t]]
      linarith [log_le_sub_one_of_pos (show 0 < 1 + ε / 2 by linarith)]
    linarith
  have h23 : 0 < 2 - 3 * ρ := by linarith
  have h1ρ : 0 < 1 - ρ := by linarith
  set t := √(ρ / (2 - 3 * ρ)) with htdef
  have ht2 : t ^ 2 = ρ / (2 - 3 * ρ) := sq_sqrt (by positivity)
  have ht0 : 0 < t := sqrt_pos.2 (by positivity)
  have ht1 : t < 1 := by
    rw [htdef, sqrt_lt' one_pos, one_pow, div_lt_one h23]
    linarith
  have hden : 2 * (1 + 3 * (ρ / (2 - 3 * ρ))) = 4 / (2 - 3 * ρ) := by
    field_simp [h23.ne']
    ring
  have hparam : ksParam 3 t = ρ := by
    rw [ksParam, show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, rpow_natCast, rpow_natCast,
      show (3 : ℝ) = (3 : ℕ) by norm_num, rpow_natCast, rpow_natCast,
      show t * ((1 + t) ^ 2 - (1 - t) ^ 2) = 4 * t ^ 2 by ring,
      show (1 + t) ^ 3 + (1 - t) ^ 3 = 2 * (1 + 3 * t ^ 2) by ring, ht2, hden]
    field_simp [h23.ne']
    exact div_self (by linarith)
  have havg_eq : 1 + 3 * t ^ 2 = 2 / (2 - 3 * ρ) := by
    rw [ht2]
    field_simp [h23.ne']
    ring
  rw [ksPsi_eq_ksMomentExp (by norm_num) ⟨ht0, ht1⟩ hparam, ksMomentExp, havg3, havg_eq,
    htdef, log_sqrt (by positivity), log_div two_ne_zero h23.ne', log_div hρ0.ne' h23.ne',
    binEntropy_eq, ksGamma]
  ring

end Exponents

/-! ### Two-point concavity inequality -/

section TwoPoint

/-- For `λ ≥ 1` and `θ ≥ 0`, `λ sinh θ ≤ sinh (λ θ)`. -/
private theorem mul_sinh_le_sinh_mul {lam θ : ℝ} (hlam : 1 ≤ lam) (hθ : 0 ≤ θ) :
    lam * sinh θ ≤ sinh (lam * θ) := by
  let f : ℝ → ℝ := fun x => sinh (lam * x) - lam * sinh x
  have hf : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact ((continuous_sinh.comp (continuous_const.mul continuous_id)).sub
        (continuous_const.mul continuous_sinh)).continuousOn
    · intro x _
      exact (((hasDerivAt_id x).const_mul lam).sinh.sub
        ((hasDerivAt_sinh x).const_mul lam)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := interior_subset hx
      have hd : HasDerivAt f (lam * (cosh (lam * x) - cosh x)) x := by
        refine (((hasDerivAt_id x).const_mul lam).sinh.sub
          ((hasDerivAt_sinh x).const_mul lam)).congr_deriv ?_
        simp only [id_eq]; ring
      rw [hd.deriv]
      refine mul_nonneg (by linarith) (sub_nonneg.2 ?_)
      have hle : x ≤ lam * x := by nlinarith
      exact cosh_le_cosh.2 (by rw [abs_of_nonneg hx0, abs_of_nonneg (by linarith)]; exact hle)
  have h0 := hf (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hθ hθ
  simp only [f, mul_zero, sinh_zero, sub_self] at h0
  linarith

/-- Core algebraic inequality behind concavity of `v ↦ (((1 + √v)^p + (1 - √v)^p)/2)^(2/p)`:
for `p ≥ 2` and `0 < r < 1`, `(p - 2) (1 - r ^ 2) r ^ (p - 2) ≤ (1 + r ^ p) (1 - r ^ (p - 2))`. -/
private theorem sub_two_mul_rpow_le {p r : ℝ} (hp : 2 ≤ p) (hr0 : 0 < r) (hr1 : r < 1) :
    (p - 2) * (1 - r ^ 2) * r ^ (p - 2) ≤ (1 + r ^ p) * (1 - r ^ (p - 2)) := by
  set θ := -log r with hθdef
  have hθ : 0 < θ := neg_pos.2 (log_neg hr0 hr1)
  have hr : r = exp (-θ) := by rw [hθdef, neg_neg, exp_log hr0]
  have hsinh := mul_sinh_le_sinh_mul (lam := p - 1) (by linarith) hθ.le
  rw [sinh_eq, sinh_eq] at hsinh
  have h1 : r ^ (p - 2) = exp (-(p - 2) * θ) := by
    rw [hr, ← exp_mul]
    congr 1
    ring
  have h2 : r ^ p = exp (-p * θ) := by
    rw [hr, ← exp_mul]
    congr 1
    ring
  have h3 : r ^ 2 = exp (-2 * θ) := by
    rw [hr, ← exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hkey : 0 ≤ exp (-(p - 1) * θ) *
      ((exp ((p - 1) * θ) - exp (-((p - 1) * θ))) - (p - 1) * (exp θ - exp (-θ))) :=
    mul_nonneg (exp_pos _).le (by linarith)
  have hexpand : exp (-(p - 1) * θ) *
      ((exp ((p - 1) * θ) - exp (-((p - 1) * θ))) - (p - 1) * (exp θ - exp (-θ))) =
      (1 + r ^ p) * (1 - r ^ (p - 2)) - (p - 2) * (1 - r ^ 2) * r ^ (p - 2) := by
    rw [h1, h2, h3]
    have e1 : exp (-(p - 1) * θ) * exp ((p - 1) * θ) = 1 := by
      rw [← exp_add, show -(p - 1) * θ + (p - 1) * θ = 0 by ring, exp_zero]
    have e2 : exp (-(p - 1) * θ) * exp (-((p - 1) * θ)) = exp (-p * θ) * exp (-(p - 2) * θ) := by
      rw [← exp_add, ← exp_add]
      congr 1
      ring
    have e3 : exp (-(p - 1) * θ) * exp θ = exp (-(p - 2) * θ) := by
      rw [← exp_add]
      congr 1
      ring
    have e4 : exp (-(p - 1) * θ) * exp (-θ) = exp (-p * θ) := by
      rw [← exp_add]
      congr 1
      ring
    have e5 : exp (-2 * θ) * exp (-(p - 2) * θ) = exp (-p * θ) := by
      rw [← exp_add]
      congr 1
      ring
    linear_combination e1 - e2 - (p - 1) * e3 + (p - 1) * e4 - (p - 2) * e5
  linarith

/-- Slope function `φ_p(u) = (1 / (2 u)) (((1 + u)^p + (1 - u)^p) / 2)^(2/p - 1) *
((1 + u)^(p - 1) - (1 - u)^(p - 1))`, equal to `d/dv [G_p(v)]` at `v = u ^ 2`. -/
private noncomputable def ksSlope (p u : ℝ) : ℝ :=
  (((1 + u) ^ p + (1 - u) ^ p) / 2) ^ (2 / p - 1) * ((1 + u) ^ (p - 1) - (1 - u) ^ (p - 1)) /
    (2 * u)

/-- `ksSlope p` is antitone on `(0, 1]`: in `r = (1 - u) / (1 + u) ∈ [0, 1)`,
`ksSlope p u = 2 ^ (1 - 2 / p) * (1 + r ^ p) ^ (2 / p - 1) * (1 - r ^ (p - 1)) / (1 - r)`, whose
log-derivative numerator is `(1 + r ^ p) (1 - r ^ (p - 2)) - (p - 2) (1 - r ^ 2) r ^ (p - 2) ≥ 0`.
-/
private theorem antitoneOn_ksSlope {p : ℝ} (hp : 2 ≤ p) : AntitoneOn (ksSlope p) (Set.Ioc 0 1) := by
  have hp0 : 0 < p := by linarith
  let g : ℝ → ℝ := fun r => (2 / p - 1) * log (1 + r ^ p) + log (1 - r ^ (p - 1)) - log (1 - r)
  have h1p : ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 < 1 + r ^ p := fun r hr =>
    add_pos_of_pos_of_nonneg one_pos (rpow_nonneg hr.1 p)
  have h1m : ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 < 1 - r ^ (p - 1) := fun r hr =>
    sub_pos.2 (rpow_lt_one hr.1 hr.2 (by linarith))
  have hdg : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g
      ((2 / p - 1) * (p * r ^ (p - 1) / (1 + r ^ p)) +
        -((p - 1) * r ^ (p - 1 - 1)) / (1 - r ^ (p - 1)) - (-1 / (1 - r))) r := fun r hr =>
    ((((hasDerivAt_rpow_const (p := p) (Or.inl hr.1.ne')).const_add 1).log
        (h1p r ⟨hr.1.le, hr.2⟩).ne').const_mul (2 / p - 1)).add
      (((hasDerivAt_rpow_const (p := p - 1) (Or.inl hr.1.ne')).const_sub 1).log
        (h1m r ⟨hr.1.le, hr.2⟩).ne') |>.sub
      (((hasDerivAt_id r).const_sub 1).log (show 1 - r ≠ 0 by linarith [hr.2]))
  have hg_mono : MonotoneOn g (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_
      (fun r hr => by
        rw [interior_Ico] at hr
        exact (hdg r hr).differentiableAt.differentiableWithinAt) ?_
    · refine ((continuousOn_const.mul ((continuousOn_const.add
          (continuousOn_id.rpow_const fun _ _ => Or.inr (by linarith))).log
          fun r hr => (h1p r hr).ne')).add
        ((continuousOn_const.sub (continuousOn_id.rpow_const fun _ _ => Or.inr (by linarith))).log
          fun r hr => (h1m r hr).ne')).sub
        ((continuousOn_const.sub continuousOn_id).log fun r hr =>
          show 1 - r ≠ 0 by linarith [hr.2])
    · intro r hr
      rw [interior_Ico] at hr
      rw [(hdg r hr).deriv]
      have h1pr : 0 < 1 + r ^ p := h1p r ⟨hr.1.le, hr.2⟩
      have h1mrp : 0 < 1 - r ^ (p - 1) := h1m r ⟨hr.1.le, hr.2⟩
      have h1mr : 0 < 1 - r := by linarith [hr.2]
      have hr1 : r ^ (p - 1) = r * r ^ (p - 2) := by
        rw [← rpow_one_add' hr.1.le (by linarith : 1 + (p - 2) ≠ 0)]
        ring_nf
      have hrp : r ^ p = r ^ 2 * r ^ (p - 2) := by
        rw [← rpow_natCast r 2, ← rpow_add hr.1]
        congr 1
        ring
      have hnum : (2 / p - 1) * (p * r ^ (p - 1) / (1 + r ^ p)) +
          -((p - 1) * r ^ (p - 1 - 1)) / (1 - r ^ (p - 1)) - (-1 / (1 - r)) =
          ((1 + r ^ p) * (1 - r ^ (p - 2)) - (p - 2) * (1 - r ^ 2) * r ^ (p - 2)) /
            ((1 + r ^ p) * (1 - r ^ (p - 1)) * (1 - r)) := by
        rw [show p - 1 - 1 = p - 2 by ring]
        field_simp [hp0.ne', h1pr.ne', h1mrp.ne', h1mr.ne']
        rw [hr1, hrp]
        ring
      rw [hnum]
      exact div_nonneg (sub_nonneg.2 (sub_two_mul_rpow_le hp hr.1 hr.2)) (by positivity)
  have hrep : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      ksSlope p u = (2 : ℝ) ^ (1 - 2 / p) * exp (g ((1 - u) / (1 + u))) := by
    intro u hu
    have h1u : 0 < 1 + u := by linarith [hu.1]
    set r := (1 - u) / (1 + u) with hrdef
    have hr0 : 0 ≤ r := div_nonneg (by linarith [hu.2]) h1u.le
    have hr1 : r < 1 := (div_lt_one h1u).2 (by linarith [hu.1])
    have h1mr : 1 - u = r * (1 + u) := by rw [hrdef, div_mul_cancel₀ _ h1u.ne']
    have h2u : 2 * u = (1 + u) * (1 - r) := by linarith [h1mr]
    have h1pr : 0 < 1 + r ^ p := h1p r ⟨hr0, hr1⟩
    have h1mrp : 0 < 1 - r ^ (p - 1) := h1m r ⟨hr0, hr1⟩
    have hexp : exp (g r) = (1 + r ^ p) ^ (2 / p - 1) * (1 - r ^ (p - 1)) / (1 - r) := by
      dsimp only [g]
      rw [exp_sub, exp_add, mul_comm (2 / p - 1), ← rpow_def_of_pos h1pr, exp_log h1mrp,
        exp_log (by linarith)]
    rw [hexp, ksSlope, h1mr, mul_rpow hr0 h1u.le, mul_rpow hr0 h1u.le, h2u,
      show ((1 + u) ^ p + r ^ p * (1 + u) ^ p) / 2 = (1 + u) ^ p * (1 + r ^ p) / 2 by ring,
      div_rpow (by positivity) zero_le_two, mul_rpow (rpow_nonneg h1u.le p) h1pr.le,
      ← rpow_mul h1u.le,
      show (1 + u) ^ (p - 1) - r ^ (p - 1) * (1 + u) ^ (p - 1) =
        (1 + u) ^ (p - 1) * (1 - r ^ (p - 1)) by ring]
    have hpowu : (1 + u) ^ (p * (2 / p - 1)) * (1 + u) ^ (p - 1) = 1 + u := by
      rw [← rpow_add h1u, show p * (2 / p - 1) + (p - 1) = 1 by
          linarith [mul_div_cancel₀ 2 hp0.ne'],
        rpow_one]
    have hpow2 : (2 : ℝ) ^ (2 / p - 1) = ((2 : ℝ) ^ (1 - 2 / p))⁻¹ := by
      rw [← rpow_neg zero_le_two, show -(1 - 2 / p) = 2 / p - 1 by ring]
    rw [hpow2, div_inv_eq_mul]
    calc (1 + u) ^ (p * (2 / p - 1)) * (1 + r ^ p) ^ (2 / p - 1) * 2 ^ (1 - 2 / p) *
            ((1 + u) ^ (p - 1) * (1 - r ^ (p - 1))) / ((1 + u) * (1 - r))
        = ((1 + u) ^ (p * (2 / p - 1)) * (1 + u) ^ (p - 1)) / (1 + u) *
            (2 ^ (1 - 2 / p) * ((1 + r ^ p) ^ (2 / p - 1) * (1 - r ^ (p - 1)) / (1 - r))) := by
          field_simp [h1u.ne', (show 1 - r ≠ 0 by linarith)]
      _ = _ := by rw [hpowu, div_self h1u.ne', one_mul]
  intro u₁ hu₁ u₂ hu₂ hle
  rw [hrep u₁ hu₁, hrep u₂ hu₂]
  have hrmem {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) : (1 - u) / (1 + u) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hu.2]) (by linarith [hu.1]),
     (div_lt_one (by linarith [hu.1])).2 (by linarith [hu.1])⟩
  have hrle : (1 - u₂) / (1 + u₂) ≤ (1 - u₁) / (1 + u₁) := by
    rw [div_le_div_iff₀ (by linarith [hu₂.1]) (by linarith [hu₁.1])]
    nlinarith
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (hg_mono (hrmem hu₂) (hrmem hu₁) hrle))
    (rpow_nonneg zero_le_two _)

/-- **Two-point tangent inequality**: for `p ≥ 2`, `t ∈ (0, 1)`, and all `a, b : ℝ`,
`((|a + b| ^ p + |a - b| ^ p) / 2) ^ (2 / p) ≤ h_p(t) ^ (2 / p) ((1 - x) a ^ 2 + (x / t ^ 2) b ^ 2)`
where `h_p(t) = ((1 + t) ^ p + (1 - t) ^ p) / 2` and `x = ksParam p t`. -/
theorem two_point_tangent_le {p t : ℝ} (hp : 2 ≤ p) (ht0 : 0 < t) (ht1 : t < 1)
    (a b : ℝ) :
    ((|a + b| ^ p + |a - b| ^ p) / 2) ^ (2 / p) ≤
      (((1 + t) ^ p + (1 - t) ^ p) / 2) ^ (2 / p) *
        ((1 - ksParam p t) * a ^ 2 + (ksParam p t / t ^ 2) * b ^ 2) := by
  have hp0 : 0 < p := by linarith
  have h1pt : 0 < 1 + t := by linarith
  have h1mt : 0 < 1 - t := by linarith
  set h := ((1 + t) ^ p + (1 - t) ^ p) / 2
  have hh : 0 < h := by positivity
  set c₀ := h ^ (2 / p) * (1 - ksParam p t)
  set c₁ := h ^ (2 / p) * (ksParam p t / t ^ 2)
  have hc01 : c₀ ≤ c₁ :=
    mul_le_mul_of_nonneg_left (one_sub_ksParam_le_ksParam_div_sq hp ht0 ht1) (rpow_nonneg hh.le _)
  have hc1_eq : c₁ = ksSlope p t := by
    have hHpow : h ^ (2 / p) = h ^ (2 / p - 1) * h := by
      rw [← rpow_add_one hh.ne', show 2 / p - 1 + 1 = 2 / p by ring]
    have hden : (1 + t) ^ p + (1 - t) ^ p ≠ 0 := by positivity
    dsimp only [c₁]
    rw [ksParam, ksSlope, hHpow]
    dsimp only [h]
    field_simp [hden, ht0.ne']
  -- By `(a, b)` symmetry and `c₀ ≤ c₁`, it suffices to prove the bound when `|b| ≤ |a|`
  suffices hle : ∀ x y : ℝ, |y| ≤ |x| →
      ((|x + y| ^ p + |x - y| ^ p) / 2) ^ (2 / p) ≤ c₀ * x ^ 2 + c₁ * y ^ 2 by
    rcases le_total |b| |a| with hba | hab
    · exact (hle a b hba).trans_eq (by dsimp only [c₀, c₁, h]; ring)
    · have hswap := hle b a hab
      rw [add_comm b a, ← abs_neg (b - a), neg_sub] at hswap
      have hsq : a ^ 2 ≤ b ^ 2 := sq_le_sq.2 hab
      exact hswap.trans (by dsimp only [c₀, c₁, h]; nlinarith)
  intro x y hyx
  by_cases hx : x = 0
  · have hy : y = 0 := abs_eq_zero.1 (le_antisymm (by simpa [hx] using hyx) (abs_nonneg y))
    simp [hx, hy, zero_rpow hp0.ne', zero_rpow (show 2 / p ≠ 0 by positivity)]
  have hx0 : 0 < |x| := abs_pos.2 hx
  set u := |y| / |x| with hudef
  have hu0 : 0 ≤ u := div_nonneg (abs_nonneg y) hx0.le
  have hu1 : u ≤ 1 := (div_le_one hx0).2 hyx
  have hxy_eq : |x + y| ^ p + |x - y| ^ p = |x| ^ p * ((1 + u) ^ p + (1 - u) ^ p) := by
    rw [abs_add_rpow_add_abs_sub_rpow hyx p,
      show |x| + |y| = |x| * (1 + u) by rw [hudef]; field_simp [hx0.ne'],
      show |x| - |y| = |x| * (1 - u) by rw [hudef]; field_simp [hx0.ne'],
      mul_rpow hx0.le (by linarith), mul_rpow hx0.le (by linarith)]
    ring
  rw [show ((|x + y| ^ p + |x - y| ^ p) / 2) ^ (2 / p) =
      x ^ 2 * (((1 + u) ^ p + (1 - u) ^ p) / 2) ^ (2 / p) by
    rw [hxy_eq, mul_div_assoc, mul_rpow (rpow_nonneg hx0.le p) (by positivity),
      ← rpow_mul hx0.le, mul_div_cancel₀ 2 hp0.ne', rpow_two, sq_abs],
    show c₀ * x ^ 2 + c₁ * y ^ 2 = x ^ 2 * (c₀ + c₁ * u ^ 2) by
      rw [hudef, div_pow, sq_abs, sq_abs]; field_simp [hx]]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg x)
  let D : ℝ → ℝ := fun z => (((1 + z) ^ p + (1 - z) ^ p) / 2) ^ (2 / p) - (c₀ + c₁ * z ^ 2)
  suffices D u ≤ 0 by dsimp only [D] at this; linarith
  have hDt : D t = 0 := by dsimp only [D, c₀, c₁, h]; field_simp [ht0.ne']; ring
  have hDcont : ContinuousOn D (Set.Icc 0 1) := by
    refine ContinuousOn.sub (ContinuousOn.rpow_const (ContinuousOn.div_const
      ((ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
          fun _ _ => Or.inr (by linarith)).add
        (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
          fun _ _ => Or.inr (by linarith))) 2) fun z hz => Or.inl ?_)
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_pow 2)))
    have h1 : 0 < (1 + z) ^ p := rpow_pos_of_pos (by linarith [hz.1]) p
    have h2 : 0 ≤ (1 - z) ^ p := rpow_nonneg (by linarith [hz.2]) p
    linarith
  have hDderiv : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt D (2 * z * (ksSlope p z - ksSlope p t)) z := by
    intro z hz
    have hHz : 0 < ((1 + z) ^ p + (1 - z) ^ p) / 2 :=
      div_pos (add_pos (rpow_pos_of_pos (by linarith [hz.1]) p)
        (rpow_pos_of_pos (by linarith [hz.2]) p)) two_pos
    have hdH := (((hasDerivAt_one_add_rpow p (by linarith [hz.1] : -1 < z)).add
      (hasDerivAt_one_sub_rpow p hz.2)).div_const 2).rpow_const (p := 2 / p) (Or.inl hHz.ne')
    have hdL := ((hasDerivAt_pow 2 z).const_mul c₁).const_add c₀
    refine (hdH.sub hdL).congr_deriv ?_
    simp only [Pi.add_apply, Nat.cast_ofNat, hc1_eq, ksSlope]
    field_simp [hp0.ne', hz.1.ne', ht0.ne']; ring
  have hmvt : ∀ {a₁ b₁ : ℝ}, 0 ≤ a₁ → b₁ ≤ 1 → a₁ < b₁ →
      ∃ c ∈ Set.Ioo a₁ b₁, D b₁ - D a₁ = (b₁ - a₁) * (2 * c * (ksSlope p c - ksSlope p t)) := by
    intro a₁ b₁ ha₁ hb₁ hab
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope D
      (fun z => 2 * z * (ksSlope p z - ksSlope p t)) hab
      (hDcont.mono fun _ hz => ⟨ha₁.trans hz.1, hz.2.trans hb₁⟩)
      (fun z hz => hDderiv z ⟨ha₁.trans_lt hz.1, hz.2.trans_le hb₁⟩)
    exact ⟨c, hc, by rw [hslope, mul_div_cancel₀ _ (sub_pos.2 hab).ne']⟩
  rcases lt_trichotomy u t with hlt | rfl | hgt
  · obtain ⟨c, hc, heq⟩ := hmvt hu0 ht1.le hlt
    have hsc := antitoneOn_ksSlope hp ⟨hu0.trans_lt hc.1, (hc.2.trans ht1).le⟩ ⟨ht0, ht1.le⟩ hc.2.le
    have : 0 ≤ (t - u) * (2 * c * (ksSlope p c - ksSlope p t)) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith [hu0, hc.1]) (by linarith))
    linarith
  · exact hDt.le
  · obtain ⟨c, hc, heq⟩ := hmvt ht0.le hu1 hgt
    have hsc := antitoneOn_ksSlope hp ⟨ht0, ht1.le⟩ ⟨ht0.trans hc.1, hc.2.le.trans hu1⟩ hc.1.le
    have : (u - t) * (2 * c * (ksSlope p c - ksSlope p t)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (mul_nonpos_of_nonneg_of_nonpos (by linarith [ht0, hc.1]) (by linarith))
    linarith

end TwoPoint

/-! ### Weighted Fourier `L^2`-to-`L^p` tensorization -/

section Tensorization

/-- `L^q` Minkowski inequality for uniform averages (`q ≥ 1`). -/
private theorem expect_add_rpow_le {α : Type*} [Fintype α] [Nonempty α] {q : ℝ} (hq : 1 ≤ q)
    {u v : α → ℝ} (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) :
    (𝔼 x, (u x + v x) ^ q) ^ q⁻¹ ≤ (𝔼 x, u x ^ q) ^ q⁻¹ + (𝔼 x, v x ^ q) ^ q⁻¹ := by
  have hq0 : 0 < q := by linarith
  have hcard : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have hmink := Real.Lp_add_le (s := Finset.univ) (f := u) (g := v) hq
  simp only [abs_of_nonneg (hu _), abs_of_nonneg (hv _), abs_of_nonneg (add_nonneg (hu _) (hv _)),
    one_div] at hmink
  have hrew : ∀ w : α → ℝ, (∀ x, 0 ≤ w x) →
      (𝔼 x, w x ^ q) ^ q⁻¹ = (∑ x, w x ^ q) ^ q⁻¹ / (Fintype.card α : ℝ) ^ q⁻¹ := fun w hw => by
    rw [Fintype.expect_eq_sum_div_card,
      div_rpow (sum_nonneg fun x _ => rpow_nonneg (hw x) q) hcard.le]
  rw [hrew _ (fun x => add_nonneg (hu x) (hv x)), hrew u hu, hrew v hv, ← add_div]
  exact div_le_div_of_nonneg_right hmink (rpow_nonneg hcard.le _)

/-- Splitting Fourier coefficients of `f : (Fin (n + 1) → Bool) → ℝ` along coordinate `0`. -/
private theorem fourierCoeff_cons_split {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    let g₀ : (Fin n → Bool) → ℝ := fun y => (f (Fin.cons false y) + f (Fin.cons true y)) / 2
    let g₁ : (Fin n → Bool) → ℝ := fun y => (f (Fin.cons false y) - f (Fin.cons true y)) / 2
    (∀ S : Finset (Fin n), fourierCoeff f (S.map (Fin.succEmb n)) = fourierCoeff g₀ S) ∧
    (∀ S : Finset (Fin n),
      fourierCoeff f (insert 0 (S.map (Fin.succEmb n))) = fourierCoeff g₁ S) := by
  intro g₀ g₁
  have hchi0 : ∀ (S : Finset (Fin n)) (b : Bool) (y : Fin n → Bool),
      chi ℝ (S.map (Fin.succEmb n)) (Fin.cons b y) = chi ℝ S y := fun S b y => by
    simp [chi, prod_map]
  have h0not : ∀ S : Finset (Fin n), (0 : Fin (n + 1)) ∉ S.map (Fin.succEmb n) := fun S h => by
    obtain ⟨i, _, hi⟩ := mem_map.1 h
    exact Fin.succ_ne_zero i hi
  constructor
  · intro S
    rw [fourierCoeff, Fin.expect_univ_cons_bool]
    simp only [hchi0, fourierCoeff, g₀, ← expect_add_distrib, expect_div]
    exact expect_congr rfl fun y _ => by ring
  · intro S
    rw [fourierCoeff, Fin.expect_univ_cons_bool]
    have hchi1 : ∀ (b : Bool) (y : Fin n → Bool),
        chi ℝ (insert 0 (S.map (Fin.succEmb n))) (Fin.cons b y) =
          (-1 : ℝ) ^ b.toNat * chi ℝ S y := fun b y => by
      rw [chi, prod_insert (h0not S), Fin.cons_zero]
      exact congrArg _ (hchi0 S b y)
    simp only [hchi1, Bool.toNat_false, pow_zero, one_mul, Bool.toNat_true, pow_one,
      fourierCoeff, g₁, ← expect_add_distrib, expect_div]
    exact expect_congr rfl fun y _ => by ring

/-- Rewriting `lpNorm p g ^ 2` as an `(p / 2)⁻¹`-power for Minkowski tensorization. -/
private lemma lpNorm_sq_eq {α : Type*} [Fintype α] [DecidableEq α] {p : ℝ} (g : (α → Bool) → ℝ) :
    lpNorm p g ^ 2 = (𝔼 x, |g x| ^ p) ^ (p / 2)⁻¹ := by
  rw [lpNorm, ← rpow_natCast, ← rpow_mul (expect_abs_rpow_nonneg p g), Nat.cast_ofNat]
  congr 1
  field_simp

/-- Weighted Fourier `L^2`-to-`L^p` tensorization on `Fin n → Bool`. -/
private theorem lpNorm_sq_le_sum_pow_mul_fourierCoeff_sq_fin {p c₀ c₁ : ℝ} (hp : 2 ≤ p)
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (h1 : ∀ a b : ℝ, ((|a + b| ^ p + |a - b| ^ p) / 2) ^ (2 / p) ≤ c₀ * a ^ 2 + c₁ * b ^ 2) :
    ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ),
      lpNorm p f ^ 2 ≤ ∑ S : Finset (Fin n), c₀ ^ (n - #S) * c₁ ^ #S * fourierCoeff f S ^ 2
  | 0, f => by
    have hconst : f = fun _ => f Fin.elim0 := funext fun x => congrArg f (Subsingleton.elim x _)
    have hdef : (default : Finset (Fin 0)) = ∅ := Subsingleton.elim _ _
    rw [lpNorm_of_isEmpty (by linarith) f Fin.elim0, sq_abs, Finset.univ_unique, sum_singleton,
      hdef, fourierCoeff]
    simp_rw [chi_empty, mul_one]
    rw [hconst, Fintype.expect_const]
    simp
  | n + 1, f => by
    have hp0 : 0 < p := by linarith
    have hq : 1 ≤ p / 2 := by linarith
    let g₀ : (Fin n → Bool) → ℝ := fun y => (f (Fin.cons false y) + f (Fin.cons true y)) / 2
    let g₁ : (Fin n → Bool) → ℝ := fun y => (f (Fin.cons false y) - f (Fin.cons true y)) / 2
    have hf0 (y) : f (Fin.cons false y) = g₀ y + g₁ y := by ring
    have hf1 (y) : f (Fin.cons true y) = g₀ y - g₁ y := by ring
    have hpt (y : Fin n → Bool) :
        (|g₀ y + g₁ y| ^ p + |g₀ y - g₁ y| ^ p) / 2 ≤
          (c₀ * g₀ y ^ 2 + c₁ * g₁ y ^ 2) ^ (p / 2) := by
      have h := rpow_le_rpow (by positivity) (h1 (g₀ y) (g₁ y)) (by positivity : 0 ≤ p / 2)
      rwa [← rpow_mul (by positivity), div_mul_div_cancel₀ hp0.ne', div_self two_ne_zero,
        rpow_one] at h
    have hnorm : lpNorm p f ^ 2 ≤ c₀ * lpNorm p g₀ ^ 2 + c₁ * lpNorm p g₁ ^ 2 := by
      have hsplit : 𝔼 x, |f x| ^ p = 𝔼 y, (|g₀ y + g₁ y| ^ p + |g₀ y - g₁ y| ^ p) / 2 := by
        rw [Fin.expect_univ_cons_bool]
        simp only [hf0, hf1, ← expect_add_distrib, expect_div]
      have hterm : ∀ (c : ℝ) (g : (Fin n → Bool) → ℝ), 0 ≤ c →
          (𝔼 y, (c * g y ^ 2) ^ (p / 2)) ^ (p / 2)⁻¹ = c * lpNorm p g ^ 2 := fun c g hc => by
        have hpt' (y) : (c * g y ^ 2) ^ (p / 2) = c ^ (p / 2) * |g y| ^ p := by
          rw [mul_rpow hc (sq_nonneg _), ← sq_abs (g y), ← rpow_natCast |g y| 2,
            ← rpow_mul (abs_nonneg _), Nat.cast_ofNat, mul_div_cancel₀ p two_ne_zero]
        simp_rw [hpt', ← mul_expect]
        rw [mul_rpow (rpow_nonneg hc _) (expect_abs_rpow_nonneg p g),
          rpow_rpow_inv hc (by positivity), lpNorm_sq_eq]
      calc lpNorm p f ^ 2
          = (𝔼 y, (|g₀ y + g₁ y| ^ p + |g₀ y - g₁ y| ^ p) / 2) ^ (p / 2)⁻¹ := by
            rw [lpNorm_sq_eq, hsplit]
        _ ≤ (𝔼 y, (c₀ * g₀ y ^ 2 + c₁ * g₁ y ^ 2) ^ (p / 2)) ^ (p / 2)⁻¹ :=
            rpow_le_rpow (expect_nonneg fun _ _ => by positivity)
              (expect_le_expect fun y _ => hpt y) (by positivity)
        _ ≤ (𝔼 y, (c₀ * g₀ y ^ 2) ^ (p / 2)) ^ (p / 2)⁻¹ +
              (𝔼 y, (c₁ * g₁ y ^ 2) ^ (p / 2)) ^ (p / 2)⁻¹ :=
            expect_add_rpow_le hq (fun _ => by positivity) (fun _ => by positivity)
        _ = c₀ * lpNorm p g₀ ^ 2 + c₁ * lpNorm p g₁ ^ 2 := by
            rw [hterm c₀ g₀ hc₀, hterm c₁ g₁ hc₁]
    obtain ⟨hfc0, hfc1⟩ := fourierCoeff_cons_split f
    have h0not (S : Finset (Fin n)) : (0 : Fin (n + 1)) ∉ S.map (Fin.succEmb n) := fun h => by
      obtain ⟨i, _, hi⟩ := mem_map.1 h
      exact Fin.succ_ne_zero i hi
    have hnot0 : (univ.filter fun T : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∉ T) =
        univ.image (Finset.map (Fin.succEmb n)) := by
      ext T
      simp only [mem_filter, mem_univ, true_and, mem_image]
      refine ⟨fun h0 => ⟨T.preimage Fin.succ (Fin.succ_injective n).injOn, ?_⟩,
        fun ⟨S, hS⟩ => hS ▸ h0not S⟩
      ext i
      exact Fin.cases (by simp [h0]) (fun j => by simp) i
    have hsum_split :
        ∑ T : Finset (Fin (n + 1)), c₀ ^ (n + 1 - #T) * c₁ ^ #T * fourierCoeff f T ^ 2 =
        c₀ * (∑ S : Finset (Fin n), c₀ ^ (n - #S) * c₁ ^ #S * fourierCoeff g₀ S ^ 2) +
        c₁ * (∑ S : Finset (Fin n), c₀ ^ (n - #S) * c₁ ^ #S * fourierCoeff g₁ S ^ 2) := by
      rw [← sum_filter_add_sum_filter_not univ
        (fun T : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∉ T)]
      simp_rw [not_not]
      rw [sum_filter_mem_eq_sum_filter_notMem (0 : Fin (n + 1)), hnot0,
        sum_image (fun _ _ _ _ h => map_injective _ h),
        sum_image (fun _ _ _ _ h => map_injective _ h), mul_sum, mul_sum]
      congr 1 <;> refine sum_congr rfl fun S _ => ?_
      · have hle : #S ≤ n := (card_le_univ S).trans_eq (by simp)
        rw [hfc0 S, card_map, Nat.sub_add_comm hle, pow_succ]
        ring
      · rw [hfc1 S, card_insert_of_notMem (h0not S), card_map, Nat.add_sub_add_right, pow_succ]
        ring
    rw [hsum_split]
    exact hnorm.trans (add_le_add
      (mul_le_mul_of_nonneg_left (lpNorm_sq_le_sum_pow_mul_fourierCoeff_sq_fin hp hc₀ hc₁ h1 n g₀)
        hc₀)
      (mul_le_mul_of_nonneg_left (lpNorm_sq_le_sum_pow_mul_fourierCoeff_sq_fin hp hc₀ hc₁ h1 n g₁)
        hc₁))

/-- **Weighted Fourier `L^2`-to-`L^p` tensorization**: for `p ≥ 2`, any two-point inequality
`((|a + b| ^ p + |a - b| ^ p) / 2) ^ (2 / p) ≤ c₀ a ^ 2 + c₁ b ^ 2` tensorizes across the
`n`-dimensional Boolean cube to `‖f‖_p ^ 2 ≤ ∑_S c₀ ^ (n - |S|) c₁ ^ |S| f̂(S) ^ 2`. -/
theorem lpNorm_sq_le_sum_pow_mul_fourierCoeff_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p c₀ c₁ : ℝ} (hp : 2 ≤ p)
    (h1 : ∀ a b : ℝ, ((|a + b| ^ p + |a - b| ^ p) / 2) ^ (2 / p) ≤ c₀ * a ^ 2 + c₁ * b ^ 2)
    (f : (ι → Bool) → ℝ) :
    lpNorm p f ^ 2 ≤
      ∑ S : Finset ι, c₀ ^ (Fintype.card ι - #S) * c₁ ^ #S * fourierCoeff f S ^ 2 := by
  have hc₀ : 0 ≤ c₀ := by
    have := h1 1 0
    simp only [add_zero, sub_zero, abs_one, one_rpow, one_pow, mul_one, zero_pow two_ne_zero,
      mul_zero, show (1 + 1 : ℝ) / 2 = 1 by norm_num] at this
    linarith
  have hc₁ : 0 ≤ c₁ := by
    have := h1 0 1
    simp only [zero_add, zero_sub, abs_one, abs_neg, one_rpow, one_pow, mul_one,
      zero_pow two_ne_zero, mul_zero, show (1 + 1 : ℝ) / 2 = 1 by norm_num] at this
    linarith
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let g : (Fin (Fintype.card ι) → Bool) → ℝ := fun x => f fun i => x (e i)
  have hfin := lpNorm_sq_le_sum_pow_mul_fourierCoeff_sq_fin hp hc₀ hc₁ h1 (Fintype.card ι) g
  have hnorm : lpNorm p g = lpNorm p f := lpNorm_comp_arrowCongr e.symm p f
  rw [hnorm] at hfin
  refine hfin.trans_eq ?_
  refine sum_bij (fun S _ => S.map e.symm.toEmbedding) (fun _ _ => mem_univ _)
    (fun S₁ _ S₂ _ h => map_injective e.symm.toEmbedding h)
    (fun T _ => ⟨T.map e.toEmbedding, mem_univ _, by ext i; simp⟩) fun S _ => ?_
  have hfc : fourierCoeff g S = fourierCoeff f (S.map e.symm.toEmbedding) := by
    have h := fourierCoeff_comp_arrowCongr e.symm f S
    simpa [g, Finset.map_eq_image] using h
  rw [hfc, card_map]

end Tensorization

/-! ### Kirshner–Samorodnitsky moment bound (Corollary 1.4) -/

section MomentBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Parametric Kirshner–Samorodnitsky moment bound**: for every `p ≥ 2`, every `t ∈ (0, 1)`,
every `w ≤ |ι|`, and every `f ∈ lowDegree ℝ ι w`,
`𝔼 |f| ^ p ≤ (𝔼 f ^ 2) ^ (p / 2) exp (|ι| · ksMomentExp p (w / |ι|) t)`. -/
theorem expect_abs_rpow_le_exp_ksMomentExp_of_lowDegree {p t : ℝ} (hp : 2 ≤ p) (ht0 : 0 < t)
    (ht1 : t < 1) {w : ℕ} (hwn : w ≤ Fintype.card ι) {f : (ι → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ ι w) :
    𝔼 x, |f x| ^ p ≤
      (𝔼 x, f x ^ 2) ^ (p / 2) * exp (Fintype.card ι * ksMomentExp p (w / Fintype.card ι) t) := by
  have hp0 : 0 < p := by linarith
  set n := Fintype.card ι
  set h := ((1 + t) ^ p + (1 - t) ^ p) / 2
  set x := ksParam p t
  have hh : 0 < h := by
    have : 0 < 1 + t := by linarith
    have : 0 < 1 - t := by linarith
    positivity
  obtain ⟨hx0, hx1⟩ := ksParam_mem_Ioo hp ht0 ht1
  have h1x : 0 < 1 - x := by linarith
  set c₀ := h ^ (2 / p) * (1 - x)
  set c₁ := h ^ (2 / p) * (x / t ^ 2)
  have hc₀ : 0 ≤ c₀ := by positivity
  have hc01 : c₀ ≤ c₁ :=
    mul_le_mul_of_nonneg_left (one_sub_ksParam_le_ksParam_div_sq hp ht0 ht1) (rpow_nonneg hh.le _)
  have h2 := lpNorm_sq_le_sum_pow_mul_fourierCoeff_sq (c₀ := c₀) (c₁ := c₁) hp
    (fun a b => (two_point_tangent_le hp ht0 ht1 a b).trans_eq (by dsimp only [c₀, c₁, h, x]; ring))
    f
  have hdeg := mem_lowDegree_iff_fourierCoeff_eq_zero.1 hf
  -- Bound each degree-`≤ w` weight by `c₀ ^ (n - w) * c₁ ^ w`
  have hsum : ∑ S : Finset ι, c₀ ^ (n - #S) * c₁ ^ #S * fourierCoeff f S ^ 2 ≤
      c₀ ^ (n - w) * c₁ ^ w * (𝔼 y, f y ^ 2) := by
    rw [expect_sq_eq_sum_fourierCoeff_sq, mul_sum]
    refine sum_le_sum fun S _ => ?_
    by_cases hS : w < #S
    · rw [hdeg S hS, zero_pow two_ne_zero, mul_zero, mul_zero]
    · push Not at hS
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hsub : n - #S = (n - w) + (w - #S) := by omega
      have hadd : w = #S + (w - #S) := by omega
      rw [hsub, pow_add, mul_assoc, mul_comm (c₀ ^ (w - #S)), ← mul_assoc]
      calc c₀ ^ (n - w) * c₁ ^ #S * c₀ ^ (w - #S)
          ≤ c₀ ^ (n - w) * c₁ ^ #S * c₁ ^ (w - #S) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀ hc01 _) (by positivity)
        _ = c₀ ^ (n - w) * c₁ ^ w := by rw [mul_assoc, ← pow_add, ← hadd]
  have hpow := rpow_le_rpow (sq_nonneg _) (h2.trans hsum) (by positivity : 0 ≤ p / 2)
  have hlhs : (lpNorm p f ^ 2) ^ (p / 2) = 𝔼 y, |f y| ^ p := by
    rw [← rpow_natCast (lpNorm p f) 2, ← rpow_mul (lpNorm_nonneg p f), Nat.cast_ofNat,
      mul_div_cancel₀ p two_ne_zero, lpNorm_rpow hp0.ne']
  rw [hlhs, mul_rpow (by positivity) (expect_nonneg fun _ _ => sq_nonneg _)] at hpow
  refine hpow.trans ?_
  rw [mul_comm _ ((𝔼 y, f y ^ 2) ^ (p / 2))]
  refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg (expect_nonneg fun _ _ => sq_nonneg _) _)
  have hsplit : c₀ ^ (n - w) * c₁ ^ w =
      h ^ (2 * n / p) * ((1 - x) ^ (n - w) * x ^ w) * (t ^ (2 * w))⁻¹ := by
    dsimp only [c₀, c₁]
    rw [mul_pow, mul_pow, div_pow, ← pow_mul, div_eq_mul_inv]
    have hHp : (h ^ (2 / p)) ^ (n - w) * (h ^ (2 / p)) ^ w = h ^ (2 * n / p) := by
      rw [← pow_add, Nat.sub_add_cancel hwn, ← rpow_natCast, ← rpow_mul hh.le]; congr 1; ring
    calc (h ^ (2 / p)) ^ (n - w) * (1 - x) ^ (n - w) *
            ((h ^ (2 / p)) ^ w * (x ^ w * (t ^ (2 * w))⁻¹))
        = ((h ^ (2 / p)) ^ (n - w) * (h ^ (2 / p)) ^ w) *
            ((1 - x) ^ (n - w) * x ^ w) * (t ^ (2 * w))⁻¹ := by ring
      _ = _ := by rw [hHp]
  rw [hsplit]
  have hgibbs := Cslib.one_sub_pow_mul_pow_le_exp_neg_binEntropy hwn hx0.le (by linarith)
  have hstep : h ^ (2 * n / p) * ((1 - x) ^ (n - w) * x ^ w) * (t ^ (2 * w))⁻¹ ≤
      h ^ (2 * n / p) * exp (-(n * binEntropy (w / n))) * (t ^ (2 * w))⁻¹ := by gcongr
  refine (rpow_le_rpow (by positivity) hstep (by positivity)).trans_eq ?_
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · obtain rfl : w = 0 := by omega
    simp [hn0]
  · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0.ne'
    rw [mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
      ← rpow_mul hh.le, show 2 * (n : ℝ) / p * (p / 2) = n by field_simp [hp0.ne'],
      ← exp_mul, inv_rpow (by positivity), ← rpow_natCast, ← rpow_mul ht0.le,
      show ((2 * w : ℕ) : ℝ) * (p / 2) = p * w by push_cast; ring,
      rpow_def_of_pos hh, rpow_def_of_pos ht0, ← exp_neg, ← exp_add, ← exp_add]
    congr 1; rw [ksMomentExp]; dsimp only [h]; field_simp [hnR]; ring

/-- **Kirshner–Samorodnitsky moment ratio bound** [KirshnerSamorodnitsky2021, Theorem 1.3 and
Corollary 1.4]: for every `p ≥ 2`, every `w` with `2 w ≤ |ι|`, and every polynomial
`f ∈ lowDegree ℝ ι w`, `𝔼 |f| ^ p ≤ (𝔼 f ^ 2) ^ (p / 2) exp (|ι| · ksPsi p (w / |ι|))`. -/
theorem expect_abs_rpow_le_of_lowDegree {p : ℝ} (hp : 2 ≤ p) {w : ℕ}
    (hwn : 2 * w ≤ Fintype.card ι) {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι w) :
    𝔼 x, |f x| ^ p ≤
      (𝔼 x, f x ^ 2) ^ (p / 2) * exp (Fintype.card ι * ksPsi p (w / Fintype.card ι)) := by
  set n := Fintype.card ι
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hn0
    let x₀ : ι → Bool := isEmptyElim
    have hconst : ∀ y, f y = f x₀ := fun y => congrArg f (Subsingleton.elim y x₀)
    simp only [hn0, Nat.cast_zero, zero_mul, exp_zero, mul_one]
    rw [show (fun y => |f y| ^ p) = fun _ => |f x₀| ^ p from funext fun y => by rw [hconst y],
      show (fun y => f y ^ 2) = fun _ => f x₀ ^ 2 from funext fun y => by rw [hconst y],
      Fintype.expect_const, Fintype.expect_const, ← sq_abs, ← rpow_natCast |f x₀| 2,
      ← rpow_mul (abs_nonneg _), Nat.cast_ofNat, mul_div_cancel₀ p two_ne_zero]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  rcases (expect_nonneg fun x _ => sq_nonneg (f x)).eq_or_lt with hf0 | hfpos
  · have hzero : ∀ x, f x = 0 := fun x => by
      have := (Fintype.expect_eq_zero_iff_of_nonneg (fun y => sq_nonneg (f y))).1 hf0.symm
      exact sq_eq_zero_iff.1 (congrFun this x)
    simp [hzero, zero_rpow (show p ≠ 0 by linarith), zero_rpow (show p / 2 ≠ 0 by linarith)]
  have hEp : 0 < 𝔼 x, |f x| ^ p := by
    have hne : f ≠ 0 := fun h => by subst h; simp at hfpos
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
    exact expect_pos' (fun _ _ => rpow_nonneg (abs_nonneg _) p)
      ⟨x, mem_univ x, rpow_pos_of_pos (abs_pos.2 hx) p⟩
  have hle : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      log ((𝔼 x, |f x| ^ p) / (𝔼 x, f x ^ 2) ^ (p / 2)) / n ≤ ksMomentExp p (w / n) t := by
    intro t ht
    have hb := expect_abs_rpow_le_exp_ksMomentExp_of_lowDegree hp ht.1 ht.2 (by omega) hf
    rw [div_le_iff₀ hnR, mul_comm, ← exp_le_exp, exp_log (div_pos hEp (rpow_pos_of_pos hfpos _)),
      div_le_iff₀ (rpow_pos_of_pos hfpos _), mul_comm]
    exact hb
  have hinf : log ((𝔼 x, |f x| ^ p) / (𝔼 x, f x ^ 2) ^ (p / 2)) / n ≤ ksPsi p (w / n) := by
    refine le_csInf ⟨ksMomentExp p (w / n) (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hle t ht
  rw [div_le_iff₀ hnR, mul_comm] at hinf
  have hexp := exp_le_exp.2 hinf
  rw [exp_log (div_pos hEp (rpow_pos_of_pos hfpos _)), div_le_iff₀ (rpow_pos_of_pos hfpos _),
    mul_comm] at hexp
  exact hexp

/-- **Third-moment specialization** [KirshnerSamorodnitsky2021, Corollary 1.4 at `p = 3`]
[Saglam2027, Appendix A]: for `2 w ≤ |ι|` and `f ∈ lowDegree ℝ ι w`,
`𝔼 |f| ^ 3 ≤ (𝔼 f ^ 2) ^ (3 / 2) exp (|ι| (h(w / |ι|) / 2 - ksGamma (w / |ι|)))`. -/
theorem expect_abs_pow_three_le_of_lowDegree {w : ℕ} (hwn : 2 * w ≤ Fintype.card ι)
    {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι w) :
    𝔼 x, |f x| ^ 3 ≤
      (𝔼 x, f x ^ 2) ^ (3 / 2 : ℝ) *
        exp (Fintype.card ι *
          (binEntropy (w / Fintype.card ι) / 2 - ksGamma (w / Fintype.card ι))) := by
  have h := expect_abs_rpow_le_of_lowDegree (p := 3) (by norm_num) hwn hf
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hn0 | hn0
  · simpa only [hn0, Nat.cast_zero, zero_mul, show (3 : ℝ) = (3 : ℕ) by norm_num,
      rpow_natCast] using h
  · have hnpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hn0
    have hρ : (w : ℝ) / Fintype.card ι ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hnpos two_pos]; exact_mod_cast (by omega : w * 2 ≤ 1 * Fintype.card ι)
    rw [ksPsi_three_eq (by positivity) hρ] at h
    simpa only [show (3 : ℝ) = (3 : ℕ) by norm_num, rpow_natCast] using h

end MomentBound

/-! ### Kirshner–Samorodnitsky tail bound (Theorem 1.5) -/

section TailBound

/-- The larger quadratic root `r(ρ, z) = (1 - 2 ρ + √((1 - 2 ρ) ^ 2 - 4 z (1 - z))) / (2 (1 - z))`
entering `ksTailIntegrand ρ z = log (ksTailRoot ρ z)`. -/
private noncomputable def ksTailRoot (ρ z : ℝ) : ℝ :=
  (1 - 2 * ρ + √((1 - 2 * ρ) ^ 2 - 4 * z * (1 - z))) / (2 * (1 - z))

/-- The closed-form antiderivative
`Φ(ρ, y) = log 2 - (1 - ρ) log (1 + r) - ρ log (1 - r) + y log r` of `ksTailIntegrand ρ`. -/
private noncomputable def ksTailPhi (ρ y : ℝ) : ℝ :=
  log 2 - (1 - ρ) * log (1 + ksTailRoot ρ y) - ρ * log (1 - ksTailRoot ρ y) +
    y * log (ksTailRoot ρ y)

/-- Basic bounds and quadratic identity for `ksTailRoot ρ z` on
`0 ≤ z ≤ 1 / 2 - √(ρ (1 - ρ))`. -/
private theorem ksTailRoot_props {ρ z : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 2) (hz0 : 0 ≤ z)
    (hz : z ≤ 1 / 2 - √(ρ * (1 - ρ))) :
    0 ≤ (1 - 2 * ρ) ^ 2 - 4 * z * (1 - z) ∧
    0 < ksTailRoot ρ z ∧ ksTailRoot ρ z ≤ 1 - 2 * ρ ∧
    (1 - z) * ksTailRoot ρ z ^ 2 - (1 - 2 * ρ) * ksTailRoot ρ z + z = 0 := by
  have h1ρ : 0 < 1 - 2 * ρ := by linarith
  have hsq_nonneg : 0 ≤ ρ * (1 - ρ) := by nlinarith
  have hz_half : z ≤ 1 / 2 := hz.trans (sub_le_self _ (sqrt_nonneg _))
  have h1z : 0 < 1 - z := by linarith
  have h2z : 2 * √(ρ * (1 - ρ)) ≤ 1 - 2 * z := by linarith
  have hdisc : 0 ≤ (1 - 2 * ρ) ^ 2 - 4 * z * (1 - z) := by
    have hsq := pow_le_pow_left₀ (by positivity) h2z 2
    rw [mul_pow, sq_sqrt hsq_nonneg] at hsq
    nlinarith
  have hrpos : 0 < ksTailRoot ρ z :=
    div_pos (add_pos_of_pos_of_nonneg h1ρ (sqrt_nonneg _)) (mul_pos two_pos h1z)
  have hrle : ksTailRoot ρ z ≤ 1 - 2 * ρ := by
    rw [ksTailRoot, div_le_iff₀ (mul_pos two_pos h1z)]
    have h12z : 0 ≤ 1 - 2 * z := by linarith
    have hs : √((1 - 2 * ρ) ^ 2 - 4 * z * (1 - z)) ≤ (1 - 2 * ρ) * (1 - 2 * z) := by
      rw [sqrt_le_left (mul_nonneg h1ρ.le h12z)]
      have h1 : (1 - 2 * ρ) ^ 2 ≤ 1 := by nlinarith
      have h2 : 0 ≤ z * (1 - z) := by nlinarith
      nlinarith
    linarith
  have hquad : (1 - z) * ksTailRoot ρ z ^ 2 - (1 - 2 * ρ) * ksTailRoot ρ z + z = 0 := by
    have h2r : 2 * (1 - z) * ksTailRoot ρ z - (1 - 2 * ρ) =
        √((1 - 2 * ρ) ^ 2 - 4 * z * (1 - z)) := by
      rw [ksTailRoot, mul_div_cancel₀ _ (mul_pos two_pos h1z).ne']; ring
    have hsq := congrArg (· ^ 2) h2r
    rw [sq_sqrt hdisc] at hsq
    have h4 : 4 * (1 - z) *
        ((1 - z) * ksTailRoot ρ z ^ 2 - (1 - 2 * ρ) * ksTailRoot ρ z + z) = 0 := by
      linarith [hsq]
    exact (mul_eq_zero.1 h4).resolve_left (by positivity)
  exact ⟨hdisc, hrpos, hrle, hquad⟩

/-- **Closed-form evaluation of `ksTailExponent`**: for `0 < ρ < 1 / 2` and
`0 ≤ y ≤ 1 / 2 - √(ρ (1 - ρ))`, `ksTailExponent ρ y = ksTailPhi ρ y`. -/
private theorem ksTailExponent_eq_ksTailPhi {ρ y : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 2)
    (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2 - √(ρ * (1 - ρ))) :
    ksTailExponent ρ y = ksTailPhi ρ y := by
  have h1ρ : 0 < 1 - 2 * ρ := by linarith
  have h1ρ' : 0 < 1 - ρ := by linarith
  have hPhi0 : ksTailPhi ρ 0 = binEntropy ρ := by
    have hr0 : ksTailRoot ρ 0 = 1 - 2 * ρ := by
      rw [ksTailRoot]
      simp [sqrt_sq h1ρ.le]
    rw [ksTailPhi, hr0, zero_mul, add_zero, show 1 + (1 - 2 * ρ) = 2 * (1 - ρ) by ring,
      show 1 - (1 - 2 * ρ) = 2 * ρ by ring, log_mul two_ne_zero h1ρ'.ne',
      log_mul two_ne_zero hρ0.ne', binEntropy_eq]
    ring
  have hr_cont : ContinuousOn (ksTailRoot ρ) (Set.Icc 0 y) := by
    refine ContinuousOn.div ?_ (by fun_prop) fun z hz => by
      have : z ≤ 1 / 2 := (hz.2.trans hy).trans (sub_le_self _ (sqrt_nonneg _))
      linarith
    exact continuousOn_const.add (ContinuousOn.sqrt (by fun_prop))
  have hPhi_cont : ContinuousOn (ksTailPhi ρ) (Set.Icc 0 y) := by
    refine (((continuousOn_const.sub ?_).sub ?_).add ?_)
    · exact continuousOn_const.mul ((continuousOn_const.add hr_cont).log fun z hz => by
        obtain ⟨_, hrpos, _, _⟩ := ksTailRoot_props hρ0 hρ hz.1 (hz.2.trans hy)
        change 1 + ksTailRoot ρ z ≠ 0
        linarith)
    · exact continuousOn_const.mul ((continuousOn_const.sub hr_cont).log fun z hz => by
        obtain ⟨_, _, hrle, _⟩ := ksTailRoot_props hρ0 hρ hz.1 (hz.2.trans hy)
        change 1 - ksTailRoot ρ z ≠ 0
        linarith)
    · exact continuousOn_id.mul (hr_cont.log fun z hz =>
        (ksTailRoot_props hρ0 hρ hz.1 (hz.2.trans hy)).2.1.ne')
  have hint_cont : ContinuousOn (ksTailIntegrand ρ) (Set.Icc 0 y) :=
    hr_cont.log fun z hz => (ksTailRoot_props hρ0 hρ hz.1 (hz.2.trans hy)).2.1.ne'
  have hderiv : ∀ z ∈ Set.Ioo (0 : ℝ) y, HasDerivAt (ksTailPhi ρ) (ksTailIntegrand ρ z) z := by
    intro z hz
    have hz_lt : z < 1 / 2 - √(ρ * (1 - ρ)) := hz.2.trans_le hy
    have hz_half : z < 1 / 2 := hz_lt.trans_le (sub_le_self _ (sqrt_nonneg _))
    obtain ⟨_, hrpos, hrle, hquad⟩ := ksTailRoot_props hρ0 hρ hz.1.le hz_lt.le
    have hdisc_pos : 0 < (1 - 2 * ρ) ^ 2 - 4 * z * (1 - z) := by
      have h2z : 2 * √(ρ * (1 - ρ)) < 1 - 2 * z := by linarith
      have hsq := pow_lt_pow_left₀ h2z (by positivity) two_ne_zero
      rw [mul_pow, sq_sqrt (by nlinarith)] at hsq
      nlinarith
    have hr_diff : DifferentiableAt ℝ (ksTailRoot ρ) z := by
      unfold ksTailRoot
      refine DifferentiableAt.div ?_ (by fun_prop) (by linarith)
      refine (differentiableAt_const (1 - 2 * ρ)).add ?_
      simp_rw [sqrt_eq_rpow]
      exact DifferentiableAt.rpow_const (by fun_prop) (Or.inl hdisc_pos.ne')
    set r := ksTailRoot ρ z
    set r' := deriv (ksTailRoot ρ) z
    have hdr : HasDerivAt (ksTailRoot ρ) r' z := hr_diff.hasDerivAt
    have h1pr : 0 < 1 + r := by linarith
    have h1mr : 0 < 1 - r := by linarith
    have hd1 := ((hdr.const_add 1).log h1pr.ne').const_mul (1 - ρ)
    have hd2 := ((hdr.const_sub 1).log h1mr.ne').const_mul ρ
    have hd3 := (hasDerivAt_id z).mul (hdr.log hrpos.ne')
    refine ((((hasDerivAt_const z (log 2)).sub hd1).sub hd2).add hd3).congr_deriv ?_
    have hcoef : -((1 - ρ) / (1 + r)) + ρ / (1 - r) + z / r = 0 := by
      field_simp [h1pr.ne', h1mr.ne', hrpos.ne']
      linarith [hquad]
    change 0 - (1 - ρ) * (r' / (1 + r)) - ρ * (-r' / (1 - r)) + (1 * log r + z * (r' / r)) = log r
    linear_combination r' * hcoef
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy0 hPhi_cont hderiv
    (hint_cont.intervalIntegrable_of_Icc hy0)
  rw [ksTailExponent, hftc, hPhi0]
  ring

/-- At `ρ = 0`, the tail exponent vanishes identically on `[0, 1 / 2]`. -/
theorem ksTailExponent_zero {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) :
    ksTailExponent 0 y = 0 := by
  have hint : ∀ z ∈ Set.uIcc (0 : ℝ) y, ksTailIntegrand 0 z = 0 := by
    intro z hz
    rw [Set.uIcc_of_le hy0] at hz
    have h12z : 0 ≤ 1 - 2 * z := by linarith [hz.2]
    have h1z : 0 < 1 - z := by linarith [hz.2]
    rw [ksTailIntegrand, show (1 - 2 * (0 : ℝ)) ^ 2 - 4 * z * (1 - z) = (1 - 2 * z) ^ 2 by ring,
      sqrt_sq h12z, show 1 - 2 * (0 : ℝ) + (1 - 2 * z) = 2 * (1 - z) by ring,
      div_self (by positivity), log_one]
  rw [ksTailExponent, binEntropy_zero, zero_add,
    intervalIntegral.integral_congr hint, intervalIntegral.integral_zero]

/-- Continuity of `ksTau` at the transition point `y = 1 / 2 - √(ρ (1 - ρ))`
[KirshnerSamorodnitsky2021, §2.1.2]: for `0 ≤ ρ ≤ 1 / 2`, the integral tail exponent agrees with
the Chebyshev branch `(log 2 + h(ρ) - h(y)) / 2`. -/
theorem ksTailExponent_half_sub_sqrt {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2) :
    let y := 1 / 2 - √(ρ * (1 - ρ))
    ksTailExponent ρ y = (log 2 + binEntropy ρ - binEntropy y) / 2 := by
  intro y
  rcases hρ0.eq_or_lt with rfl | hρ0
  · have hy : y = 1 / 2 := by simp [y]
    rw [hy, ksTailExponent_zero (by norm_num) le_rfl, binEntropy_zero, one_div, binEntropy_two_inv]
    ring
  rcases hρ.eq_or_lt with rfl | hρ
  · have hy : y = 0 := by
      dsimp only [y]
      rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num), sub_self]
    rw [hy, ksTailExponent, intervalIntegral.integral_same, add_zero, one_div, binEntropy_two_inv,
      binEntropy_zero]
    ring
  have h1ρ : 0 < 1 - ρ := by linarith
  have hsq : √(ρ * (1 - ρ)) ^ 2 = ρ * (1 - ρ) := sq_sqrt (by positivity)
  have hsqrt_lt : √(ρ * (1 - ρ)) < 1 / 2 := by
    rw [sqrt_lt' (by norm_num)]
    nlinarith
  have hy0 : 0 < y := sub_pos.2 hsqrt_lt
  have h1y : 0 < 1 - y := by
    dsimp only [y]
    linarith [sqrt_nonneg (ρ * (1 - ρ))]
  rw [ksTailExponent_eq_ksTailPhi hρ0 hρ hy0.le le_rfl]
  have hdisc0 : (1 - 2 * ρ) ^ 2 - 4 * y * (1 - y) = 0 := by
    dsimp only [y]
    linear_combination 4 * hsq
  have hr : ksTailRoot ρ y = √(y / (1 - y)) := by
    rw [ksTailRoot, hdisc0, sqrt_zero, add_zero]
    have h12ρ : 0 < 1 - 2 * ρ := by linarith
    refine (sqrt_eq_iff_eq_sq (by positivity) (div_nonneg h12ρ.le (by positivity))).2 ?_ |>.symm
    rw [div_pow]
    field_simp [h1y.ne']
    linarith [hdisc0]
  have hr_sq : ksTailRoot ρ y ^ 2 = y / (1 - y) := by rw [hr, sq_sqrt (by positivity)]
  have h2 : 2 * √(y * (1 - y)) = 1 - 2 * ρ := by
    rw [← sqrt_sq (show 0 ≤ 2 * √(y * (1 - y)) by positivity), mul_pow, sq_sqrt (by positivity),
      show 2 ^ 2 * (y * (1 - y)) = (1 - 2 * ρ) ^ 2 by linarith [hdisc0], sqrt_sq (by linarith)]
  have hcross : ksTailRoot ρ y = √(y * (1 - y)) / (1 - y) := by
    rw [hr, sqrt_div hy0.le, sqrt_mul hy0.le, div_eq_div_iff (sqrt_pos.2 h1y).ne' h1y.ne',
      mul_assoc, mul_self_sqrt h1y.le]
  have h1pr_sq : (1 + ksTailRoot ρ y) ^ 2 = 2 * (1 - ρ) / (1 - y) := by
    rw [show (1 + ksTailRoot ρ y) ^ 2 = 1 + 2 * ksTailRoot ρ y + ksTailRoot ρ y ^ 2 by ring,
      hr_sq, hcross]
    field_simp [h1y.ne']
    linarith [h2]
  have h1mr_sq : (1 - ksTailRoot ρ y) ^ 2 = 2 * ρ / (1 - y) := by
    rw [show (1 - ksTailRoot ρ y) ^ 2 = 1 - 2 * ksTailRoot ρ y + ksTailRoot ρ y ^ 2 by ring,
      hr_sq, hcross]
    field_simp [h1y.ne']
    linarith [h2]
  obtain ⟨_, hrpos, hrle, _⟩ := ksTailRoot_props hρ0 hρ hy0.le le_rfl
  have h1pr : 0 < 1 + ksTailRoot ρ y := by linarith
  have h1mr : 0 < 1 - ksTailRoot ρ y := by linarith
  rw [ksTailPhi, binEntropy_eq, binEntropy_eq]
  real_log [h1pr_sq, h1mr_sq, hr_sq]

/-- **Legendre-duality realization of the tail exponent** [KirshnerSamorodnitsky2021, §2.1.4]:
for `0 < ρ < 1 / 2` and `0 < y < 1 / 2 - √(ρ (1 - ρ))`, there exist `p ≥ 2` and `t ∈ (0, 1)`
such that `ksMomentExp p ρ t = p * (ksTailExponent ρ y - h(ρ) / 2) + h(y) - log 2`. -/
theorem exists_ksMomentExp_eq_ksTailExponent {ρ y : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 2)
    (hy0 : 0 < y) (hy : y < 1 / 2 - √(ρ * (1 - ρ))) :
    ∃ p ≥ 2, ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      ksMomentExp p ρ t = p * (ksTailExponent ρ y - binEntropy ρ / 2) + binEntropy y - log 2 := by
  have hy_half : y < 1 / 2 := hy.trans_le (sub_le_self _ (sqrt_nonneg _))
  have h1y : 0 < 1 - y := by linarith
  have h1ρ : 0 < 1 - ρ := by linarith
  obtain ⟨_, hrpos, hrle, hquad⟩ := ksTailRoot_props hρ0 hρ hy0.le hy.le
  set r := ksTailRoot ρ y
  have hr1 : r < 1 := hrle.trans_lt (by linarith)
  have hdisc_pos : 0 < (1 - 2 * ρ) ^ 2 - 4 * y * (1 - y) := by
    have h2y : 2 * √(ρ * (1 - ρ)) < 1 - 2 * y := by linarith
    have hsq := pow_lt_pow_left₀ h2y (by positivity) two_ne_zero
    rw [mul_pow, sq_sqrt (by positivity)] at hsq
    nlinarith
  have hr_gt_sqrt : y / (1 - y) < r ^ 2 := by
    have hr_gt : (1 - 2 * ρ) / (2 * (1 - y)) < r := by
      dsimp only [r, ksTailRoot]
      exact div_lt_div_of_pos_right (lt_add_of_pos_right _ (sqrt_pos.2 hdisc_pos)) (by positivity)
    have hpos_diff : 0 < 2 * (1 - y) * r - (1 - 2 * ρ) := by
      have := (div_lt_iff₀ (mul_pos two_pos h1y)).1 hr_gt
      linarith
    rw [div_lt_iff₀ h1y]
    nlinarith [hquad, mul_pos hrpos hpos_diff]
  have hlogr_neg : log r < 0 := log_neg hrpos hr1
  have hlogr_pos : 0 < log (1 / r) := by
    rw [log_div one_ne_zero hrpos.ne', log_one]
    linarith
  set p := log ((1 - y) / y) / log (1 / r) with hpdef
  have hp2 : 2 ≤ p := by
    rw [hpdef, le_div_iff₀ hlogr_pos]
    have h1 : (1 / r) ^ 2 < (1 - y) / y := by
      rw [one_div, inv_pow, inv_lt_comm₀ (pow_pos hrpos 2) (div_pos h1y hy0), inv_div]
      exact hr_gt_sqrt
    have h2 := log_lt_log (by positivity) h1
    rw [log_pow, Nat.cast_ofNat] at h2
    linarith
  set t := (1 - r) / (1 + r) with htdef
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hrp : r ^ p = y / (1 - y) := by
    rw [← exp_log (rpow_pos_of_pos hrpos p), log_rpow hrpos, hpdef,
      log_div one_ne_zero hrpos.ne', log_one, zero_sub,
      show log ((1 - y) / y) / -log r * log r = -log ((1 - y) / y) by field_simp [hlogr_neg.ne],
      ← log_inv, inv_div, exp_log (div_pos hy0 h1y)]
  refine ⟨p, hp2, t, ⟨ht0, ht1⟩, ?_⟩
  rw [ksTailExponent_eq_ksTailPhi hρ0 hρ hy0.le hy.le, ksMomentExp, ksTailPhi]
  have h1r : 0 < 1 + r := by linarith
  have h1mr : 0 < 1 - r := by linarith
  have h1pt : 1 + t = 2 / (1 + r) := by
    rw [htdef]
    field_simp [h1r.ne']
    ring
  have h1mt : 1 - t = 2 * r / (1 + r) := by
    rw [htdef]
    field_simp [h1r.ne']
    ring
  have havg : ((1 + t) ^ p + (1 - t) ^ p) / 2 = 2 ^ (p - 1) / ((1 + r) ^ p * (1 - y)) := by
    rw [h1pt, h1mt, div_rpow zero_le_two h1r.le, div_rpow (by positivity) h1r.le,
      mul_rpow zero_le_two hrpos.le, hrp]
    have h2p : (2 : ℝ) ^ p = 2 * 2 ^ (p - 1) := by
      rw [← rpow_one_add' zero_le_two (by linarith : 1 + (p - 1) ≠ 0)]
      ring_nf
    have h1rp : (1 + r) ^ p ≠ 0 := by positivity
    field_simp [h1y.ne', h1rp]
    rw [h2p]
    ring
  have hlogH : log (((1 + t) ^ p + (1 - t) ^ p) / 2) =
      (p - 1) * log 2 - p * log (1 + r) - log (1 - y) := by
    rw [havg]
    real_log
  have hlogt : log t = log (1 - r) - log (1 + r) := by
    rw [htdef]
    real_log
  have hplogr : p * log r = log y - log (1 - y) := by real_log [hrp]
  have hHy : binEntropy y = -(y * (p * log r)) - log (1 - y) := by
    rw [hplogr, binEntropy_eq]
    ring
  rw [hlogH, hlogt, hHy]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Low-degree `L∞`/`L²` bound** [KirshnerSamorodnitsky2021, §1.2.2]: for every
`f ∈ lowDegree ℝ ι w` and every `x : ι → Bool`,
`|f x| ≤ √(∑_{j ≤ w} C(|ι|, j)) ‖f‖₂`, by Cauchy–Schwarz on the Fourier coefficients of degree at
most `w`. -/
theorem abs_le_sqrt_sum_choose_mul_lpNorm_two {w : ℕ} {f : (ι → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ ι w) (x : ι → Bool) :
    |f x| ≤ √(∑ j ∈ range (w + 1), ((Fintype.card ι).choose j : ℝ)) * lpNorm 2 f := by
  let W : Finset (Finset ι) := univ.filter fun S => #S ≤ w
  have hfexp : f x = ∑ S ∈ W, fourierCoeff f S * chi ℝ S x := by
    rw [← sum_fourierCoeff_mul_chi f x]
    refine (sum_subset (subset_univ W) fun S _ hSW => ?_).symm
    rw [mem_lowDegree_iff_fourierCoeff_eq_zero.1 hf S (not_le.1 (by simpa [W] using hSW)), zero_mul]
  have habs : |f x| ≤ ∑ S ∈ W, |fourierCoeff f S| := hfexp ▸ abs_sum_mul_chi_le W (fourierCoeff f) x
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt W (fun _ => (1 : ℝ)) (fun S => |fourierCoeff f S|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hsum_sq : ∑ S ∈ W, fourierCoeff f S ^ 2 ≤ lpNorm 2 f ^ 2 := by
    rw [lpNorm_two_sq, expect_sq_eq_sum_fourierCoeff_sq]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ W) fun _ _ _ => sq_nonneg _
  have hWcard : (#W : ℝ) = ∑ j ∈ range (w + 1), ((Fintype.card ι).choose j : ℝ) := by
    exact_mod_cast Finset.card_filter_card_le_eq_sum_choose (α := ι) w
  calc |f x| ≤ √(#W) * √(∑ S ∈ W, fourierCoeff f S ^ 2) := habs.trans hcs
    _ ≤ √(#W) * lpNorm 2 f := by
        gcongr
        exact (sqrt_le_sqrt hsum_sq).trans_eq (sqrt_sq (lpNorm_nonneg 2 f))
    _ = √(∑ j ∈ range (w + 1), ((Fintype.card ι).choose j : ℝ)) * lpNorm 2 f := by rw [hWcard]

/-- Markov's inequality for `|f| ^ p` (`p > 0`): `Pr[T ≤ |f|] ≤ (𝔼 |f| ^ p) / T ^ p`. -/
private theorem dens_ge_le_div_rpow {f : (ι → Bool) → ℝ} {p T : ℝ} (hp : 0 < p) (hT : 0 < T) :
    (dens ({x : ι → Bool | T ≤ |f x|} : Finset _) : ℝ) ≤ (𝔼 x, |f x| ^ p) / T ^ p := by
  classical
  have hmark := Fintype.mul_dens_filter_le_expect (f := fun x => |f x| ^ p)
    (fun _ => rpow_nonneg (abs_nonneg _) p) (T ^ p)
  have hsub : ({x : ι → Bool | T ≤ |f x|} : Finset _) ⊆
      ({x : ι → Bool | T ^ p ≤ |f x| ^ p} : Finset _) := fun x hx => by
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact rpow_le_rpow hT.le hx hp.le
  have hdens_le : (dens ({x : ι → Bool | T ≤ |f x|} : Finset _) : ℝ) ≤
      (dens ({x : ι → Bool | T ^ p ≤ |f x| ^ p} : Finset _) : ℝ) := by
    exact_mod_cast dens_le_dens hsub
  rw [le_div_iff₀ (rpow_pos_of_pos hT p), mul_comm]
  exact (mul_le_mul_of_nonneg_left hdens_le (rpow_nonneg hT.le p)).trans hmark

/-- **Kirshner–Samorodnitsky upper tail bound** [KirshnerSamorodnitsky2021, Theorem 1.5]: for
`0 < w`, `2 w ≤ |ι|`, every nonzero polynomial `f ∈ lowDegree ℝ ι w`, and every `0 ≤ y ≤ 1 / 2`,
`Pr[|f| ≥ ‖f‖₂ exp (|ι| (ksTau (w / |ι|) y - h(w / |ι|) / 2))] ≤ exp (|ι| (h(y) - log 2))`.

As printed in [KirshnerSamorodnitsky2021, Theorem 1.5], the `≥` event fails at `w = 0, y = 0`
(`f ≡ 1` has probability `1 > 2 ^ (-n)`) and at `f = 0` (threshold `0` has probability `1`). -/
theorem dens_ge_le_exp_binEntropy_sub_log_two {w : ℕ} (hw0 : 0 < w)
    (hwn : 2 * w ≤ Fintype.card ι) {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι w) (hf0 : f ≠ 0)
    {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) :
    (dens ({x | lpNorm 2 f * exp (Fintype.card ι * (ksTau (w / Fintype.card ι) y -
        binEntropy (w / Fintype.card ι) / 2)) ≤ |f x|} : Finset (ι → Bool)) : ℝ) ≤
      exp (Fintype.card ι * (binEntropy y - log 2)) := by
  classical
  set n := Fintype.card ι
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  set ρ : ℝ := w / n
  have hρ0 : 0 < ρ := div_pos (Nat.cast_pos.2 hw0) hnR
  have hρle : ρ ≤ 1 / 2 := by
    dsimp only [ρ]
    rw [div_le_div_iff₀ hnR two_pos]
    exact_mod_cast (by omega : w * 2 ≤ 1 * n)
  have hNpos : 0 < lpNorm 2 f := by
    rw [lpNorm_two]
    exact sqrt_pos.2 (Fintype.expect_sq_pos hf0)
  -- Case 1: Chebyshev region `1 / 2 - √(ρ (1 - ρ)) ≤ y`
  by_cases hcheb : 1 / 2 - √(ρ * (1 - ρ)) ≤ y
  · have htau : ksTau ρ y = (log 2 + binEntropy ρ - binEntropy y) / 2 := by
      rcases hcheb.eq_or_lt with rfl | hgt
      · simp only [ksTau, le_rfl, ↓reduceIte]
        exact ksTailExponent_half_sub_sqrt hρ0.le hρle
      · simp only [ksTau, not_le.2 hgt, ↓reduceIte]
    rw [htau]
    set T := lpNorm 2 f * exp (n * ((log 2 + binEntropy ρ - binEntropy y) / 2 - binEntropy ρ / 2))
    refine (dens_ge_le_div_rpow (p := 2) two_pos (by positivity : 0 < T)).trans_eq ?_
    have hsq_eq : 𝔼 x, |f x| ^ (2 : ℝ) = lpNorm 2 f ^ 2 := by
      simp_rw [rpow_two, sq_abs]
      exact (lpNorm_two_sq f).symm
    rw [hsq_eq]
    dsimp only [T]
    real_log
  -- Now `y < 1 / 2 - √(ρ (1 - ρ))`, so necessarily `ρ < 1 / 2`
  push Not at hcheb
  have hρ : ρ < 1 / 2 := hρle.lt_of_ne fun h => by
    rw [h, show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num),
      sub_self] at hcheb
    linarith
  simp only [ksTau, hcheb.le, ↓reduceIte]
  -- Case 2: `y = 0`, where the event is empty by the `L∞`/`L²` bound + strict entropy ball bound
  rcases hy0.eq_or_lt with rfl | hypos
  · rw [show ksTailExponent ρ 0 = binEntropy ρ by simp [ksTailExponent]]
    have hball : (∑ j ∈ range (w + 1), (n.choose j : ℝ)) < exp (n * binEntropy ρ) :=
      Cslib.sum_choose_lt_exp_mul_binEntropy hn0 hρ0 hρle
        (by dsimp only [ρ]; rw [div_mul_cancel₀ _ hnR.ne'])
    have hempty : ({x : ι → Bool | lpNorm 2 f * exp (n * (binEntropy ρ - binEntropy ρ / 2)) ≤
        |f x|} : Finset _) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      have hfx : |f x| < lpNorm 2 f * exp (n * (binEntropy ρ - binEntropy ρ / 2)) :=
        calc |f x| ≤ √(∑ j ∈ range (w + 1), (n.choose j : ℝ)) * lpNorm 2 f :=
              abs_le_sqrt_sum_choose_mul_lpNorm_two hf x
          _ < √(exp (n * binEntropy ρ)) * lpNorm 2 f :=
              mul_lt_mul_of_pos_right (sqrt_lt_sqrt (by positivity) hball) hNpos
          _ = lpNorm 2 f * exp (n * (binEntropy ρ - binEntropy ρ / 2)) := by
              rw [mul_comm, ← exp_half]
              congr 2
              ring
      linarith
    rw [hempty, dens_empty, NNRat.cast_zero]
    exact (exp_pos _).le
  -- Case 3: `0 < y < 1 / 2 - √(ρ (1 - ρ))` — Markov on `|f| ^ p` via Legendre duality
  obtain ⟨p, hp2, t, ⟨ht0, ht1⟩, hexp_id⟩ := exists_ksMomentExp_eq_ksTailExponent hρ0 hρ hypos hcheb
  have hp0 : 0 < p := by linarith
  set T := lpNorm 2 f * exp (n * (ksTailExponent ρ y - binEntropy ρ / 2))
  have hTpos : 0 < T := by positivity
  have hmom := expect_abs_rpow_le_exp_ksMomentExp_of_lowDegree hp2 ht0 ht1 (by omega) hf
  rw [← lpNorm_two_sq f, ← rpow_natCast (lpNorm 2 f) 2, ← rpow_mul (lpNorm_nonneg 2 f),
    Nat.cast_ofNat, mul_div_cancel₀ p two_ne_zero] at hmom
  refine (dens_ge_le_div_rpow hp0 hTpos).trans ?_
  refine (div_le_div_of_nonneg_right hmom (rpow_nonneg hTpos.le p)).trans_eq ?_
  dsimp only [T]
  rw [hexp_id]
  real_log

/-- **Strict-event Kirshner–Samorodnitsky upper tail bound**
[KirshnerSamorodnitsky2021, Theorem 1.5] [Saglam2027, Appendix A]: for `2 w ≤ |ι|`, every
`f ∈ lowDegree ℝ ι w` (including `w = 0` and `f = 0`), and every
`0 ≤ y ≤ 1 / 2 - √((w / |ι|) (1 - w / |ι|))` (the non-Chebyshev integral sub-regime where `ksTau`
agrees with `ksTailExponent`, as opposed to the full `[0, 1 / 2]` range covered by
`dens_ge_le_exp_binEntropy_sub_log_two` for `0 < w` and `f ≠ 0`),
`Pr[|f| > ‖f‖₂ exp (|ι| (ksTailExponent (w / |ι|) y - h(w / |ι|) / 2))] ≤`
`exp (|ι| (h(y) - log 2))`. -/
theorem dens_gt_le_exp_binEntropy_sub_log_two {w : ℕ} (hwn : 2 * w ≤ Fintype.card ι)
    {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι w) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : y ≤ 1 / 2 - √((w : ℝ) / Fintype.card ι * (1 - (w : ℝ) / Fintype.card ι))) :
    (dens ({x | lpNorm 2 f * exp (Fintype.card ι * (ksTailExponent (w / Fintype.card ι) y -
        binEntropy (w / Fintype.card ι) / 2)) < |f x|} : Finset (ι → Bool)) : ℝ) ≤
      exp (Fintype.card ι * (binEntropy y - log 2)) := by
  classical
  rcases Nat.eq_zero_or_pos w with rfl | hw0
  · have hconst : ∀ x, f x = fourierCoeff f ∅ := fun x => by
      rw [← sum_fourierCoeff_mul_chi f x, sum_eq_single ∅]
      · simp
      · intro S _ hS
        rw [mem_lowDegree_iff_fourierCoeff_eq_zero.1 hf S (card_pos.2 (ne_empty_iff_nonempty.1 hS)),
          zero_mul]
      · simp
    have hnorm : lpNorm 2 f = |fourierCoeff f ∅| := by
      rw [lpNorm_two, show (fun x => f x ^ 2) = fun _ => fourierCoeff f ∅ ^ 2 from
        funext fun x => by rw [hconst x], Fintype.expect_const, sqrt_sq_eq_abs]
    have hyhalf : y ≤ 1 / 2 := hy.trans (sub_le_self _ (sqrt_nonneg _))
    have hempty : ({x : ι → Bool | lpNorm 2 f * exp (Fintype.card ι *
        (ksTailExponent ((0 : ℕ) / Fintype.card ι) y -
          binEntropy ((0 : ℕ) / Fintype.card ι) / 2)) < |f x|} : Finset _) = ∅ := by
      ext x
      simp only [Nat.cast_zero, zero_div, ksTailExponent_zero hy0 hyhalf, binEntropy_zero,
        zero_div, sub_self, mul_zero, exp_zero, mul_one, hnorm, hconst x, mem_filter, mem_univ,
        true_and, lt_self_iff_false, notMem_empty]
    rw [hempty, dens_empty, NNRat.cast_zero]
    exact (exp_pos _).le
  by_cases hf0 : f = 0
  · subst hf0
    have hempty : ({x : ι → Bool | lpNorm 2 (0 : (ι → Bool) → ℝ) *
        exp (Fintype.card ι * (ksTailExponent (w / Fintype.card ι) y -
          binEntropy (w / Fintype.card ι) / 2)) < |(0 : (ι → Bool) → ℝ) x|} : Finset _) = ∅ := by
      ext x; simp [lpNorm_two]
    rw [hempty, dens_empty, NNRat.cast_zero]
    exact (exp_pos _).le
  have hge := dens_ge_le_exp_binEntropy_sub_log_two hw0 hwn hf hf0 hy0
    (hy.trans (sub_le_self _ (sqrt_nonneg _)))
  simp only [ksTau, hy, ↓reduceIte] at hge
  refine le_trans ?_ hge
  exact_mod_cast dens_le_dens fun x hx => by
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact hx.le

end TailBound

/-! ### Checked nonvacuous instances and boundary control -/

/-- Nonvacuous instance of the third-moment bound on a degree-1 linear form over 3 bits
(`w = 1, n = 3`). -/
private example :
    let f : (Fin 3 → Bool) → ℝ := chi ℝ {0} + chi ℝ {1} + chi ℝ {2}
    𝔼 x, |f x| ^ 3 ≤
      (𝔼 x, f x ^ 2) ^ (3 / 2 : ℝ) *
        exp ((3 : ℕ) *
          (binEntropy ((1 : ℕ) / (3 : ℕ)) / 2 - ksGamma ((1 : ℕ) / (3 : ℕ)))) := by
  have h0 : chi ℝ ({0} : Finset (Fin 3)) ∈ lowDegree ℝ (Fin 3) 1 := by
    simpa only [card_singleton] using chi_mem_lowDegree (F := ℝ) ({0} : Finset (Fin 3))
  have h1 : chi ℝ ({1} : Finset (Fin 3)) ∈ lowDegree ℝ (Fin 3) 1 := by
    simpa only [card_singleton] using chi_mem_lowDegree (F := ℝ) ({1} : Finset (Fin 3))
  have h2 : chi ℝ ({2} : Finset (Fin 3)) ∈ lowDegree ℝ (Fin 3) 1 := by
    simpa only [card_singleton] using chi_mem_lowDegree (F := ℝ) ({2} : Finset (Fin 3))
  have hdeg : (chi ℝ ({0} : Finset (Fin 3)) + chi ℝ {1} + chi ℝ {2}) ∈
      lowDegree ℝ (Fin 3) 1 :=
    Submodule.add_mem _ (Submodule.add_mem _ h0 h1) h2
  simpa only [Fintype.card_fin] using
    expect_abs_pow_three_le_of_lowDegree (ι := Fin 3) (w := 1) (by decide) hdeg

/-- Boundary control explaining why `0 < w` is necessary for the `≥` event in Theorem 1.5:
for the degree-0 constant function `f ≡ 1` on `n = 1` bit and `y = 0`, the `≥` event has density
`1`, which strictly exceeds `exp (1 * (h(0) - log 2)) = 1 / 2`. -/
private example :
    let f : (Fin 1 → Bool) → ℝ := fun _ => 1
    exp ((1 : ℕ) * (binEntropy 0 - log 2)) <
      (dens ({x | lpNorm 2 f * exp ((1 : ℕ) * (ksTau 0 0 - binEntropy 0 / 2)) ≤ |f x|} :
        Finset (Fin 1 → Bool)) : ℝ) := by
  intro f
  have hnorm : lpNorm 2 f = 1 := by simp [lpNorm_two, f]
  have htau : ksTau 0 0 = 0 := by simp [ksTau, ksTailExponent]
  rw [hnorm, htau, binEntropy_zero]
  simp only [Nat.cast_one, one_mul, zero_div, sub_self, mul_zero, exp_zero, mul_one, f,
    abs_one, le_refl, filter_true, dens_univ, NNRat.cast_one, zero_sub, exp_neg, exp_log two_pos]
  norm_num

end Cslib.BitString
