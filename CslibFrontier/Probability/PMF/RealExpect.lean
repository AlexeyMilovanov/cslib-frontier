/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Probability.PMF.SupportTsum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-valued expectations and weighted $L^2$ geometry under discrete distributions

Basic calculus for finite real-valued expectations `expect p f = ∑ a, (p a).toReal * f a` and
infinite real-valued expectations `∑' a, (p a).toReal * f a` under `p : PMF α`, together with the
weighted inner product `PMF.inner`, $L^2(p)$ norm `PMF.l2Norm`, relative density `PMF.relDensity`,
Cauchy–Schwarz, and Jensen / triangle / positive-negative decomposition inequalities for bounded
scores.

## Main definitions

* `Cslib.Probability.PMF.expect`: real-valued expectation `∑ a, (p a).toReal * f a` under a finite
  `PMF`.
* `Cslib.Probability.PMF.inner`: $L^2(p)$ inner product `∑ a, (p a).toReal * (f a * g a)`.
* `Cslib.Probability.PMF.l2Norm`: $L^2(p)$ norm `√(expect p (fun a => f a ^ 2))`.
* `Cslib.Probability.PMF.relDensity`: relative density `(q a).toReal / (p a).toReal - 1`.

## Main results

* `Cslib.Probability.PMF.apply_eq_zero_of_support_subset`: support inclusion transfers zero mass.
* `Cslib.Probability.PMF.expect_const`, `.expect_add`, `.expect_sub`, `.expect_mul_const`,
  `.expect_sum`, `.expect_ite_const`: linearity and indicator laws for `expect`.
* `Cslib.Probability.PMF.sum_toReal_mul_const`, `.sum_toReal_mul_nonneg`,
  `.sum_toReal_mul_le_of_support`, `.le_sum_toReal_mul_of_support`, `.sum_toReal_mul_one_sub`,
  `.abs_sum_toReal_mul_le_of_support`: finite expectation bounds.
* `Cslib.Probability.PMF.inner_sq_le`, `.abs_inner_le_l2Norm`,
  `.expect_sub_eq_inner_relDensity`, `.inner_relDensity_self_eq`: weighted $L^2(p)$ Cauchy–Schwarz
  and expectation-difference identities.
* `Cslib.Probability.PMF.tsum_toReal_mul_nonneg`, `.tsum_toReal_mul_mono_support`,
  `.tsum_toReal_mul_le_of_support`, `.tsum_toReal_mul_affine`,
  `.tsum_toReal_mul_le_affine_of_support`: support-restricted monotonicity and affine laws for
  summable real scores on arbitrary types.
* `Cslib.Probability.PMF.summable_toReal_mul_of_abs_le`, `.abs_tsum_toReal_mul_le`,
  `.abs_tsum_toReal_mul_sub_le`, `.sq_tsum_toReal_mul_le`, `.tsum_toReal_mul_eq_pos_sub_neg`,
  `.tsum_toReal_mul_abs_eq_pos_add_neg`: summability, triangle, Jensen, and positive/negative-part
  identities for bounded real scores on arbitrary types.
* `Cslib.Probability.PMF.tsum_bind_toReal_mul`, `.tsum_map_toReal_mul`: finite-support tower law
  and pushforward identity for real expectations under `PMF.bind` and `PMF.map`.
-/

public section

namespace Cslib.Probability.PMF

open scoped BigOperators ENNReal

variable {α : Type*}

/-- If `q.support ⊆ p.support` and `p x = 0`, then `q x = 0`. -/
theorem apply_eq_zero_of_support_subset {p q : PMF α} (hsupp : q.support ⊆ p.support)
    {x : α} (hx : p x = 0) : q x = 0 :=
  (q.apply_eq_zero_iff x).mpr fun hmem => (p.apply_eq_zero_iff x).mp hx (hsupp hmem)

/-! ### Finite real expectations -/

/-- Expectation `∑ x, (p x).toReal * f x` of a real-valued function under a finite `PMF`. -/
@[expose] noncomputable def expect [Fintype α] (p : PMF α) (f : α → ℝ) : ℝ :=
  ∑ x, (p x).toReal * f x

/-- The expectation of a constant function is that constant. -/
theorem expect_const [Fintype α] (p : PMF α) (c : ℝ) : expect p (fun _ => c) = c := by
  rw [expect, ← Finset.sum_mul, sum_toReal, one_mul]

/-- Additivity of finite `PMF` expectation. -/
theorem expect_add [Fintype α] (p : PMF α) (f g : α → ℝ) :
    expect p (fun x => f x + g x) = expect p f + expect p g := by
  simp only [expect, mul_add, Finset.sum_add_distrib]

/-- Finite `PMF` expectation preserves subtraction. -/
theorem expect_sub [Fintype α] (p : PMF α) (f g : α → ℝ) :
    expect p (fun x => f x - g x) = expect p f - expect p g := by
  simp only [expect, mul_sub, Finset.sum_sub_distrib]

/-- Pulling a right constant factor out of a finite `PMF` expectation. -/
theorem expect_mul_const [Fintype α] (p : PMF α) (f : α → ℝ) (c : ℝ) :
    expect p (fun x => f x * c) = expect p f * c := by
  simp only [expect, Finset.sum_mul, mul_assoc]

/-- Finite `PMF` expectation commutes with finite sums. -/
theorem expect_sum {ι : Type*} [Fintype α] (s : Finset ι) (p : PMF α) (f : ι → α → ℝ) :
    expect p (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, expect p (f i) :=
  (Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _).trans Finset.sum_comm

/-- Expectation of a scaled indicator function under a finite distribution. -/
theorem expect_ite_const [Fintype α] (p : PMF α) (q : α → Prop) [DecidablePred q] (c : ℝ) :
    expect p (fun x => if q x then c else 0) = (∑ x : α, if q x then (p x).toReal else 0) * c := by
  rw [expect, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : q x <;> simp [hx]

/-- The finite real expectation of a constant score is that constant. -/
theorem sum_toReal_mul_const [Fintype α] (p : PMF α) (c : ℝ) :
    ∑ a, (p a).toReal * c = c :=
  expect_const p c

/-- A real score nonnegative on `p.support` has nonnegative finite expectation. -/
theorem sum_toReal_mul_nonneg [Fintype α] (p : PMF α) {f : α → ℝ}
    (h : ∀ a ∈ p.support, 0 ≤ f a) :
    0 ≤ ∑ a, (p a).toReal * f a := by
  simpa only [mul_zero, Finset.sum_const_zero] using sum_toReal_mul_mono_support p h

/-- A real score bounded above by `c` on `p.support` has finite expectation at most `c`. -/
theorem sum_toReal_mul_le_of_support [Fintype α] (p : PMF α) {f : α → ℝ} {c : ℝ}
    (h : ∀ a ∈ p.support, f a ≤ c) :
    ∑ a, (p a).toReal * f a ≤ c :=
  (sum_toReal_mul_mono_support p h).trans_eq (sum_toReal_mul_const p c)

/-- A real score bounded below by `c` on `p.support` has finite expectation at least `c`. -/
theorem le_sum_toReal_mul_of_support [Fintype α] (p : PMF α) {f : α → ℝ} {c : ℝ}
    (h : ∀ a ∈ p.support, c ≤ f a) :
    c ≤ ∑ a, (p a).toReal * f a :=
  (sum_toReal_mul_const p c).symm.trans_le (sum_toReal_mul_mono_support p h)

/-- The finite real expectation of `1 - f` is one minus the expectation of `f`. -/
theorem sum_toReal_mul_one_sub [Fintype α] (p : PMF α) (f : α → ℝ) :
    ∑ a, (p a).toReal * (1 - f a) = 1 - ∑ a, (p a).toReal * f a := by
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, sum_toReal]

/-- A real score with `|f a| ≤ c` on `p.support` has finite expectation of absolute value
at most `c`. -/
theorem abs_sum_toReal_mul_le_of_support [Fintype α] (p : PMF α) {f : α → ℝ} {c : ℝ}
    (h : ∀ a ∈ p.support, |f a| ≤ c) :
    |∑ a, (p a).toReal * f a| ≤ c :=
  ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ => by
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])).trans (sum_toReal_mul_le_of_support p h)

/-! ### Weighted $L^2$ inner product, norm, and relative density -/

/-- The $L^2(p)$ inner product `∑ x, (p x).toReal * (f x * g x)` weighted by `p`. -/
@[expose] protected noncomputable def inner [Fintype α] (p : PMF α) (f g : α → ℝ) : ℝ :=
  ∑ x, (p x).toReal * (f x * g x)

/-- The $L^2(p)$ norm `√(expect p (fun x => f x ^ 2))`. -/
@[expose] protected noncomputable def l2Norm [Fintype α] (p : PMF α) (f : α → ℝ) : ℝ :=
  Real.sqrt (expect p (fun x => f x ^ 2))

/-- The relative density `(q x).toReal / (p x).toReal - 1` of `q` with respect to `p`. -/
@[expose] protected noncomputable def relDensity (p q : PMF α) (x : α) : ℝ :=
  (q x).toReal / (p x).toReal - 1

/-- The $L^2(p)$ self-inner-product equals the second moment `expect p (fun x => f x ^ 2)`. -/
theorem inner_self_eq_expect_sq [Fintype α] (p : PMF α) (f : α → ℝ) :
    PMF.inner p f f = expect p (fun x => f x ^ 2) := by
  simp only [PMF.inner, expect, sq]

/-- The $L^2(p)$ norm is nonnegative. -/
theorem l2Norm_nonneg [Fintype α] (p : PMF α) (f : α → ℝ) : 0 ≤ PMF.l2Norm p f :=
  Real.sqrt_nonneg _

/-- The square of the $L^2(p)$ norm is the second moment. -/
theorem l2Norm_sq [Fintype α] (p : PMF α) (f : α → ℝ) :
    PMF.l2Norm p f ^ 2 = expect p (fun x => f x ^ 2) :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))

/-- Characterization of unit $L^2(p)$ norm. -/
theorem l2Norm_eq_one_iff [Fintype α] (p : PMF α) (f : α → ℝ) :
    PMF.l2Norm p f = 1 ↔ expect p (fun x => f x ^ 2) = 1 :=
  ⟨fun h => by rw [← l2Norm_sq, h, one_pow], fun h => by rw [PMF.l2Norm, h, Real.sqrt_one]⟩

/-- Cauchy–Schwarz inequality in $L^2(p)$. -/
theorem inner_sq_le [Fintype α] (p : PMF α) (f g : α → ℝ) :
    PMF.inner p f g ^ 2 ≤ PMF.inner p f f * PMF.inner p g g := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun x => Real.sqrt (p x).toReal * f x) (fun x => Real.sqrt (p x).toReal * g x)
  have h1 : ∑ x, (Real.sqrt (p x).toReal * f x) * (Real.sqrt (p x).toReal * g x) =
      PMF.inner p f g :=
    Finset.sum_congr rfl fun x _ => by
      linear_combination (f x * g x) * Real.mul_self_sqrt (ENNReal.toReal_nonneg (a := p x))
  have h2 (u : α → ℝ) : ∑ x, (Real.sqrt (p x).toReal * u x) ^ 2 = PMF.inner p u u :=
    Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, sq]
  rwa [h1, h2 f, h2 g] at hcs

/-- Norm form of Cauchy–Schwarz in $L^2(p)$: `|⟨f, g⟩_p| ≤ ‖f‖_p · ‖g‖_p`. -/
theorem abs_inner_le_l2Norm [Fintype α] (p : PMF α) (f g : α → ℝ) :
    |PMF.inner p f g| ≤ PMF.l2Norm p f * PMF.l2Norm p g := by
  have hsq : PMF.inner p f g ^ 2 ≤ expect p (fun x => f x ^ 2) * expect p (fun x => g x ^ 2) := by
    simpa only [inner_self_eq_expect_sq] using inner_sq_le p f g
  have hf : 0 ≤ expect p (fun x => f x ^ 2) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  rw [PMF.l2Norm, PMF.l2Norm, ← Real.sqrt_mul hf]
  exact Real.abs_le_sqrt hsq

/-- Difference of expectations between `q` and `p` as an $L^2(p)$ inner product with the relative
density `PMF.relDensity p q`, assuming `q.support ⊆ p.support`. -/
theorem expect_sub_eq_inner_relDensity [Fintype α] {p q : PMF α}
    (hsupp : q.support ⊆ p.support) (g : α → ℝ) :
    expect q g - expect p g = PMF.inner p g (PMF.relDensity p q) := by
  simp only [expect, PMF.inner, PMF.relDensity, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : p x = 0
  · simp [hx, apply_eq_zero_of_support_subset hsupp hx]
  · have hpos : (p x).toReal ≠ 0 := (ENNReal.toReal_pos hx (p.apply_ne_top x)).ne'
    field_simp [hpos]

/-- Squared $L^2(p)$ norm of the relative density equals the `p.support`-restricted sum
`∑ x, if p x = 0 then 0 else ((q x).toReal - (p x).toReal) ^ 2 / (p x).toReal` (which agrees with
the Pearson $\chi^2$ divergence when `q.support ⊆ p.support`). -/
theorem inner_relDensity_self_eq [Fintype α] (p q : PMF α) :
    PMF.inner p (PMF.relDensity p q) (PMF.relDensity p q) =
      ∑ x, if p x = 0 then 0 else ((q x).toReal - (p x).toReal) ^ 2 / (p x).toReal := by
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : p x = 0
  · simp [hx]
  · have hpos : (p x).toReal ≠ 0 := (ENNReal.toReal_pos hx (p.apply_ne_top x)).ne'
    simp only [PMF.relDensity, hx, ↓reduceIte]
    field_simp [hpos]

/-! ### Infinite (`tsum`) real expectations -/

/-- Any score bounded in absolute value on `p.support` is summable against `(p a).toReal`. -/
theorem summable_toReal_mul_of_abs_le (p : PMF α) (f : α → ℝ) {C : ℝ}
    (hC : ∀ a ∈ p.support, |f a| ≤ C) :
    Summable fun a => (p a).toReal * f a :=
  Summable.of_norm_bounded ((summable_toReal p).mul_right C) fun a => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    by_cases ha : a ∈ p.support
    · exact mul_le_mul_of_nonneg_left (hC a ha) ENNReal.toReal_nonneg
    · rw [(p.apply_eq_zero_iff a).mpr ha, ENNReal.toReal_zero, zero_mul, zero_mul]

/-- A real score nonnegative on `p.support` has nonnegative expectation on any ambient type. -/
theorem tsum_toReal_mul_nonneg (p : PMF α) {f : α → ℝ}
    (h : ∀ a ∈ p.support, 0 ≤ f a) :
    0 ≤ ∑' a, (p a).toReal * f a := by
  refine tsum_nonneg fun a => ?_
  by_cases ha : a ∈ p.support
  · exact mul_nonneg ENNReal.toReal_nonneg (h a ha)
  · rw [(p.apply_eq_zero_iff a).mpr ha, ENNReal.toReal_zero, zero_mul]

/-- Summable real expectations are monotone under pointwise inequalities on `p.support`. -/
theorem tsum_toReal_mul_mono_support (p : PMF α) {f g : α → ℝ}
    (hf : Summable fun a => (p a).toReal * f a)
    (hg : Summable fun a => (p a).toReal * g a)
    (h : ∀ a ∈ p.support, f a ≤ g a) :
    ∑' a, (p a).toReal * f a ≤ ∑' a, (p a).toReal * g a := by
  refine hf.tsum_le_tsum (fun a => ?_) hg
  by_cases ha : a ∈ p.support
  · exact mul_le_mul_of_nonneg_left (h a ha) ENNReal.toReal_nonneg
  · rw [(p.apply_eq_zero_iff a).mpr ha, ENNReal.toReal_zero, zero_mul, zero_mul]

/-- A summable real score bounded above by `c` on `p.support` has expectation at most `c`. -/
theorem tsum_toReal_mul_le_of_support (p : PMF α) {f : α → ℝ} {c : ℝ}
    (hf : Summable fun a => (p a).toReal * f a)
    (h : ∀ a ∈ p.support, f a ≤ c) :
    ∑' a, (p a).toReal * f a ≤ c :=
  (tsum_toReal_mul_mono_support p hf ((summable_toReal p).mul_right c) h).trans_eq
    (by rw [tsum_mul_right, tsum_toReal, one_mul])

/-- Affine linearity of real expectations on arbitrary types. -/
theorem tsum_toReal_mul_affine (p : PMF α) (a b : ℝ) {f : α → ℝ}
    (hf : Summable fun x => (p x).toReal * f x) :
    (∑' x, (p x).toReal * (a + b * f x)) = a + b * ∑' x, (p x).toReal * f x := by
  have hrew : (fun x => (p x).toReal * (a + b * f x)) =
      fun x => (p x).toReal * a + b * ((p x).toReal * f x) := by
    funext x
    rw [mul_add, mul_left_comm]
  rw [hrew, ((summable_toReal p).mul_right a).tsum_add (hf.mul_left b),
    tsum_mul_right, tsum_toReal, one_mul, tsum_mul_left]

/-- Pointwise affine upper bounds on `p.support` survive averaging over any discrete
distribution. -/
theorem tsum_toReal_mul_le_affine_of_support (p : PMF α) {a b : ℝ} {f g : α → ℝ}
    (hf : Summable fun x => (p x).toReal * f x)
    (hg : Summable fun x => (p x).toReal * g x)
    (h : ∀ x ∈ p.support, f x ≤ a + b * g x) :
    (∑' x, (p x).toReal * f x) ≤ a + b * ∑' x, (p x).toReal * g x := by
  have hsum : Summable fun x => (p x).toReal * (a + b * g x) := by
    have hrew : (fun x => (p x).toReal * (a + b * g x)) =
        fun x => (p x).toReal * a + b * ((p x).toReal * g x) := by
      funext x
      rw [mul_add, mul_left_comm]
    rw [hrew]
    exact ((summable_toReal p).mul_right a).add (hg.mul_left b)
  exact (tsum_toReal_mul_mono_support p hf hsum h).trans_eq (tsum_toReal_mul_affine p a b hg)

/-- Triangle inequality for the `tsum` real expectation of a score bounded on `p.support`. -/
theorem abs_tsum_toReal_mul_le (p : PMF α) {f : α → ℝ} {C : ℝ}
    (hC : ∀ a ∈ p.support, |f a| ≤ C) :
    |∑' a, (p a).toReal * f a| ≤ ∑' a, (p a).toReal * |f a| := by
  have hsum : Summable fun a => (p a).toReal * |f a| :=
    summable_toReal_mul_of_abs_le p (fun a => |f a|) (C := C) fun a ha => by
      rw [abs_abs]
      exact hC a ha
  have hnorm : Summable fun a => ‖(p a).toReal * f a‖ := by
    convert hsum using 1
    ext a
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using
    norm_tsum_le_tsum_norm hnorm

/-- Deviation of a bounded score's expectation from a constant `c` is bounded by the expected
absolute deviation `∑' a, (p a).toReal * |f a - c|`. -/
theorem abs_tsum_toReal_mul_sub_le (p : PMF α) {f : α → ℝ} {C : ℝ}
    (hC : ∀ a ∈ p.support, |f a| ≤ C) (c : ℝ) :
    |(∑' a, (p a).toReal * f a) - c| ≤ ∑' a, (p a).toReal * |f a - c| := by
  have hsub : (∑' a, (p a).toReal * f a) - c = ∑' a, (p a).toReal * (f a - c) := by
    have hc : c = ∑' a, (p a).toReal * c := by rw [tsum_mul_right, tsum_toReal, one_mul]
    conv_lhs => rw [hc]
    rw [← (summable_toReal_mul_of_abs_le p f hC).tsum_sub ((summable_toReal p).mul_right c)]
    exact tsum_congr fun a => (mul_sub _ _ _).symm
  rw [hsub]
  exact abs_tsum_toReal_mul_le p (C := C + |c|) fun a ha => by
    linarith [abs_sub (f a) c, hC a ha]

/-- Jensen's inequality `E[f]² ≤ E[f²]` for a real score bounded on `p.support`. -/
theorem sq_tsum_toReal_mul_le (p : PMF α) {f : α → ℝ} {C : ℝ}
    (hC : ∀ a ∈ p.support, |f a| ≤ C) :
    (∑' a, (p a).toReal * f a) ^ 2 ≤ ∑' a, (p a).toReal * f a ^ 2 := by
  have hf : Summable fun a => (p a).toReal * f a :=
    summable_toReal_mul_of_abs_le p f hC
  have hf2 : Summable fun a => (p a).toReal * f a ^ 2 :=
    summable_toReal_mul_of_abs_le p (fun a => f a ^ 2) (C := C ^ 2) fun a ha => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC a ha) 2
  set e := ∑' a, (p a).toReal * f a
  have hsplit : (fun a => (p a).toReal * (f a - e) ^ 2) = fun a =>
      ((p a).toReal * f a ^ 2 - 2 * e * ((p a).toReal * f a)) + e ^ 2 * (p a).toReal :=
    funext fun a => by ring
  have hexpand : ∑' a, (p a).toReal * (f a - e) ^ 2 = ∑' a, (p a).toReal * f a ^ 2 - e ^ 2 := by
    rw [hsplit, (hf2.sub (hf.mul_left (2 * e))).tsum_add ((summable_toReal p).mul_left (e ^ 2)),
      hf2.tsum_sub (hf.mul_left (2 * e)), tsum_mul_left, tsum_mul_left, tsum_toReal]
    ring
  have hnn : 0 ≤ ∑' a, (p a).toReal * (f a - e) ^ 2 :=
    tsum_nonneg fun a => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  linarith

private theorem summable_toReal_mul_posPart (p : PMF α) {f : α → ℝ} {C : ℝ}
    (hC : ∀ a ∈ p.support, |f a| ≤ C) : Summable fun a => (p a).toReal * max (f a) 0 := by
  obtain ⟨a₀, ha₀⟩ := p.support_nonempty
  have hC0 : 0 ≤ C := (abs_nonneg (f a₀)).trans (hC a₀ ha₀)
  exact summable_toReal_mul_of_abs_le p (fun a => max (f a) 0) (C := C) fun a ha => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self (f a)).trans (hC a ha)) hC0

/-- Positive-negative decomposition of the `tsum` expectation of a score bounded on `p.support`:
`E[f] = E[max f 0] - E[max (-f) 0]`. -/
theorem tsum_toReal_mul_eq_pos_sub_neg (p : PMF α) {f : α → ℝ} {C : ℝ}
    (hC : ∀ a ∈ p.support, |f a| ≤ C) :
    ∑' a, (p a).toReal * f a =
      (∑' a, (p a).toReal * max (f a) 0) - ∑' a, (p a).toReal * max (-f a) 0 := by
  have hpos := summable_toReal_mul_posPart p hC
  have hneg := summable_toReal_mul_posPart p (f := fun a => -f a) fun a ha => by
    rw [abs_neg]
    exact hC a ha
  rw [← hpos.tsum_sub hneg]
  refine tsum_congr fun a => ?_
  rw [← mul_sub]
  congr 1
  rcases le_total 0 (f a) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]

/-- Positive-negative decomposition of the `tsum` absolute expectation of a real score bounded on
`p.support`: `E[|f|] = E[max f 0] + E[max (-f) 0]`. -/
theorem tsum_toReal_mul_abs_eq_pos_add_neg (p : PMF α) {f : α → ℝ} {C : ℝ}
    (hC : ∀ a ∈ p.support, |f a| ≤ C) :
    ∑' a, (p a).toReal * |f a| =
      (∑' a, (p a).toReal * max (f a) 0) + ∑' a, (p a).toReal * max (-f a) 0 := by
  have hpos := summable_toReal_mul_posPart p hC
  have hneg := summable_toReal_mul_posPart p (f := fun a => -f a) fun a ha => by
    rw [abs_neg]
    exact hC a ha
  rw [← hpos.tsum_add hneg]
  refine tsum_congr fun a => ?_
  rw [← mul_add]
  congr 1
  rcases le_total 0 (f a) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), add_zero, abs_of_nonneg h]
  · rw [max_eq_right h, max_eq_left (by linarith), zero_add, abs_of_nonpos h]

/-- Finite-support tower law for real expectations under `PMF.bind`: if `p.support` is finite and
every `f a` on `p.support` has finite support, then
`∑' b, ((p.bind f) b).toReal * g b = ∑' a, (p a).toReal * ∑' b, (f a b).toReal * g b`. -/
theorem tsum_bind_toReal_mul {β : Type*} (p : PMF α) (hp : p.support.Finite)
    (f : α → PMF β) (hf : ∀ a ∈ p.support, (f a).support.Finite) (g : β → ℝ) :
    ∑' b, ((p.bind f) b).toReal * g b =
      ∑' a, (p a).toReal * ∑' b, (f a b).toReal * g b := by
  classical
  have hfin : (p.bind f).support.Finite := by
    rw [PMF.support_bind]
    exact hp.biUnion hf
  set s := hp.toFinset
  set t := hfin.toFinset
  have hp0 : ∀ a ∉ s, p a = 0 := fun a ha =>
    (p.apply_eq_zero_iff a).mpr fun h => ha (hp.mem_toFinset.mpr h)
  have hbf0 : ∀ b ∉ t, p.bind f b = 0 := fun b hb =>
    ((p.bind f).apply_eq_zero_iff b).mpr fun h => hb (hfin.mem_toFinset.mpr h)
  have hf0 : ∀ a ∈ s, ∀ b ∉ t, f a b = 0 := fun a ha b hb =>
    ((f a).apply_eq_zero_iff b).mpr fun h =>
      hb (hfin.mem_toFinset.mpr
        (by rw [PMF.support_bind]; exact Set.mem_biUnion (hp.mem_toFinset.mp ha) h))
  rw [tsum_eq_sum (s := t) fun b hb => by rw [hbf0 b hb, ENNReal.toReal_zero, zero_mul],
    tsum_eq_sum (s := s) fun a ha => by rw [hp0 a ha, ENNReal.toReal_zero, zero_mul]]
  have hpoint : ∀ b ∈ t, ((p.bind f) b).toReal * g b =
      ∑ a ∈ s, (p a).toReal * ((f a b).toReal * g b) := fun b _ => by
    rw [bind_apply_toReal_tsum, tsum_eq_sum (s := s) fun a ha => by
      rw [hp0 a ha, ENNReal.toReal_zero, zero_mul], Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _
  rw [Finset.sum_congr rfl hpoint, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← Finset.mul_sum, tsum_eq_sum (s := t) fun b hb => by
    rw [hf0 a ha b hb, ENNReal.toReal_zero, zero_mul]]

/-- Finite-support pushforward identity for real expectations under `PMF.map`: if `p.support` is
finite, then `∑' b, ((p.map f) b).toReal * g b = ∑' a, (p a).toReal * g (f a)`. -/
theorem tsum_map_toReal_mul {β : Type*} (p : PMF α) (hp : p.support.Finite)
    (f : α → β) (g : β → ℝ) :
    ∑' b, ((p.map f) b).toReal * g b = ∑' a, (p a).toReal * g (f a) := by
  change ∑' b, ((p.bind fun a => PMF.pure (f a)) b).toReal * g b = _
  rw [tsum_bind_toReal_mul p hp _ fun a _ => by rw [PMF.support_pure]; exact Set.finite_singleton _]
  refine tsum_congr fun a => congrArg _ ?_
  rw [tsum_eq_single (f a) fun b hb => by simp [PMF.pure_apply, hb]]
  simp [PMF.pure_apply]

end Cslib.Probability.PMF
