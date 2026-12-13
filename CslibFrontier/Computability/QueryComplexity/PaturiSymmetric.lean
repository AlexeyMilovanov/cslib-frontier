/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
import CslibFrontier.Computability.QueryComplexity.PaturiSymmetric.Basic
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Foundations.Analysis.CoppersmithRivlin
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatDegree
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Paturi's tight characterization of approximate degree for symmetric Boolean functions

This module formalizes Paturi's tight characterization of the bounded-error approximate degree of
every symmetric Boolean function `f : BitString n → Bool` [Paturi1992], showing
`approxDegree ε f = Θ_ε(√(n · Γ(n, a)))`, where `Γ(n, a)` (`transitionParam`) measures the closest
Hamming-weight transition of `f`'s profile `a` to the boundary `{0, n}`.

The underlying pure `ℝ[X]` analysis—Coppersmith–Rivlin global bounds, generalized interior
Ehlich–Zeller boundedness, and the interior derivative-degree inequality
`Polynomial.mul_mul_sq_le_of_deriv_at_interior`—lives in
`CslibFrontier.Foundations.Analysis.CoppersmithRivlin`, while the one-sided Fejér-bump
interpolant (`leftBumpPoly`, `natDegree_leftBumpPoly_le`, `leftBumpPoly_error_le`) lives in
`CslibFrontier.Computability.QueryComplexity.PaturiSymmetric.Basic`.

## Main definitions

* `Cslib.QueryComplexity.PaturiSymmetric.transitionParam`: Paturi's transition parameter `Γ(n, a)`,
  the maximum of `min (j + 1) (n - j)` over adjacent weight transitions `a j ≠ a (j + 1)`.

## Main results

* **Symmetrization bridges** (`exists_univariate_approx_of_isSymmetric`,
  `approxDegree_le_of_univariate_approx`): Minsky–Papert reduction between `approxDegree ε f` and
  univariate polynomial approximation of the profile `a` on `{0, …, n}`.
* **Paturi lower, upper, and tight bounds** (`paturi_approxDegree_lower_bound`,
  `paturi_approxDegree_upper_bound`, `paturi_approxDegree_tight`,
  `paturi_approxDegree_third_tight`) [Paturi1992]: two-sided `Θ_ε(√(n · Γ(n, a)))`
  characterization for every `0 < ε < 1 / 2`.
* **Threshold and majority corollaries** (`approxDegree_threshold_tight`,
  `approxDegree_majority_tight`): tight `1 / 3`-error bounds for `Cslib.threshold` and
  `Cslib.majority`.

## References

* [R. Paturi, *On the degree of polynomials that approximate symmetric Boolean
  functions*][Paturi1992]
-/

namespace Cslib.QueryComplexity.PaturiSymmetric

open scoped BigOperators NNReal
open Finset Polynomial Real
open Cslib.BitString

/-! ### Section 1: Minsky–Papert Symmetrization Bridges -/

private theorem abs_layerAverage_sub_le {n k : ℕ} (hk : k ≤ n) {p : BitString n → ℝ} {c ε : ℝ}
    (h : ∀ x : BitString n, weight x = k → |p x - c| ≤ ε) :
    |layerAverage p k - c| ≤ ε := by
  set s : Finset (BitString n) := univ.filter (fun x : BitString n => weight x = k)
  have hsne : s.Nonempty := by simpa only [s, weightLayer] using weightLayer_nonempty hk
  have hscard : (0 : ℝ) < (#s : ℝ) := by exact_mod_cast hsne.card_pos
  have hdiff : layerAverage p k - c = (∑ x ∈ s, (p x - c)) / (#s : ℝ) := by
    simp only [layerAverage, Finset.expect_eq_sum_div_card, s]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ (ne_of_gt hscard)]
  rw [hdiff, abs_div, abs_of_pos hscard, div_le_iff₀ hscard]
  calc |∑ x ∈ s, (p x - c)| ≤ ∑ x ∈ s, |p x - c| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ s, ε := sum_le_sum (fun x hx => h x (mem_filter.mp hx).right)
    _ = ε * (#s : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- Minsky–Papert symmetrization for approximate degree: any symmetric Boolean function `f` with
profile `a : ℕ → Bool` admits a univariate polynomial of degree at most `approxDegree ε f`
approximating `bitVal ℝ (a k)` within `ε` on `{0, …, n}`. -/
public theorem exists_univariate_approx_of_isSymmetric {n : ℕ} {f : BooleanFunction n}
    {a : ℕ → Bool} (ha : ∀ x : BitString n, a (weight x) = f x) (ε : ℝ≥0) :
    ∃ q : ℝ[X], q.natDegree ≤ approxDegree ε f ∧
      ∀ k ≤ n, |q.eval (k : ℝ) - bitVal ℝ (a k)| ≤ (ε : ℝ) := by
  obtain ⟨p, hp_mem, hp_approx⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
  obtain ⟨q, hq_deg, hq_eval⟩ := exists_natDegree_le_eval_eq_layerAverage hp_mem
  refine ⟨q, hq_deg, fun k hk => ?_⟩
  have hk' : k ≤ Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  rw [hq_eval k hk']
  refine abs_layerAverage_sub_le hk (fun x hx => ?_)
  have hfx : a k = f x := by rw [← hx, ha x]
  rw [hfx]
  exact hp_approx x

/-- Converse Minsky–Papert symmetrization: a univariate polynomial `q` of degree at most `D`
approximating the symmetric profile `a` within `ε` on `{0, …, n}` certifies
`approxDegree ε f ≤ D`. -/
public theorem approxDegree_le_of_univariate_approx {n D : ℕ} {f : BooleanFunction n}
    {a : ℕ → Bool} (ha : ∀ x : BitString n, a (weight x) = f x) {ε : ℝ≥0}
    {q : ℝ[X]} (hq_deg : q.natDegree ≤ D)
    (hq_approx : ∀ k ≤ n, |q.eval (k : ℝ) - bitVal ℝ (a k)| ≤ (ε : ℝ)) :
    approxDegree ε f ≤ D := by
  have hmem : (fun x : BitString n => q.eval (weight x : ℝ)) ∈ lowDegree ℝ (Fin n) D :=
    lowDegree_mono hq_deg (eval_weight_mem_lowDegree q)
  refine approxDegree_le_of_mem_lowDegree hmem (fun x => ?_)
  rw [← ha x]
  have hwx : weight x ≤ n := by simpa only [Fintype.card_fin] using weight_le x
  exact hq_approx (weight x) hwx

/-! ### Section 2: Transition Parameter and Paturi Lower Bound -/

/-- Paturi's transition parameter `Γ(n, a)`: the maximum of `min (j + 1) (n - j)` over all
adjacent Hamming weight transitions `a j ≠ a (j + 1)` with `j < n` (and `0` if `a` is constant
on `{0, …, n}`). -/
@[expose]
public def transitionParam (n : ℕ) (a : ℕ → Bool) : ℕ :=
  ((range n).filter (fun j => a j ≠ a (j + 1))).sup (fun j => min (j + 1) (n - j))

/-- The transition parameter satisfies `2 * transitionParam n a ≤ n + 1`. -/
public theorem two_mul_transitionParam_le (n : ℕ) (a : ℕ → Bool) :
    2 * transitionParam n a ≤ n + 1 := by
  have h : transitionParam n a ≤ (n + 1) / 2 := Finset.sup_le fun j _ => by omega
  omega

/-- A positive transition parameter is witnessed by an adjacent weight transition `a j ≠ a (j + 1)`
with `min (j + 1) (n - j) = transitionParam n a`. -/
public theorem exists_transition_of_transitionParam_pos {n : ℕ} {a : ℕ → Bool}
    (hpos : 0 < transitionParam n a) :
    ∃ j < n, a j ≠ a (j + 1) ∧ min (j + 1) (n - j) = transitionParam n a := by
  set s := (range n).filter (fun j => a j ≠ a (j + 1))
  have hsne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : transitionParam n a = 0 := by
      simp only [transitionParam, s, h, sup_empty]
      rfl
    omega
  obtain ⟨j, hj, hsup⟩ := Finset.exists_mem_eq_sup s hsne (fun j => min (j + 1) (n - j))
  rw [mem_filter, mem_range] at hj
  exact ⟨j, hj.left, hj.right, hsup.symm⟩

/-- A symmetric profile `a` is constant on the middle plateau
`[transitionParam n a, n - transitionParam n a]`. -/
public theorem eq_of_transitionParam_le {n : ℕ} {a : ℕ → Bool} {j : ℕ}
    (hlo : transitionParam n a ≤ j) (hhi : j ≤ n - transitionParam n a) :
    a j = a (transitionParam n a) := by
  induction j, hlo using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have heq : a m = a (m + 1) := by
      by_contra hne
      have hmem : m ∈ (range n).filter (fun i => a i ≠ a (i + 1)) :=
        mem_filter.mpr ⟨mem_range.mpr (by omega), hne⟩
      have hle : min (m + 1) (n - m) ≤ transitionParam n a :=
        Finset.le_sup (f := fun i => min (i + 1) (n - i)) hmem
      omega
    rw [← heq, ih (by omega)]

/-- For `1 ≤ t ≤ n`, the transition parameter of the threshold profile `fun j => decide (t ≤ j)`
is `min t (n - t + 1)`. -/
public theorem transitionParam_threshold {n t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) :
    transitionParam n (fun j => decide (t ≤ j)) = min t (n - t + 1) := by
  have hfilt : (range n).filter (fun j => decide (t ≤ j) ≠ decide (t ≤ j + 1)) = {t - 1} := by
    ext j
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨_, hne⟩
      by_cases h1 : t ≤ j <;> by_cases h2 : t ≤ j + 1
      · simp only [h1, h2, decide_true, ne_eq, not_true_eq_false] at hne
      · omega
      · omega
      · simp only [h1, h2, decide_false, ne_eq, not_true_eq_false] at hne
    · rintro rfl
      refine ⟨by omega, ?_⟩
      have h1 : ¬(t ≤ t - 1) := by omega
      have h2 : t ≤ t - 1 + 1 := by omega
      simp only [h1, h2, decide_false, decide_true, ne_eq, Bool.false_eq_true, not_false_eq_true]
  unfold transitionParam
  rw [hfilt, sup_singleton, show t - 1 + 1 = t by omega, show n - (t - 1) = n - t + 1 by omega]

/-- Paturi's lower bound for every symmetric Boolean function: if `a (weight x) = f x` and
`ε < 1 / 2`, then
`(1 - 2 * ε) ^ 2 * n * Γ(n, a) ≤ 6_000_000 * (1 + ε) ^ 2 * (approxDegree ε f) ^ 2`. -/
public theorem paturi_approxDegree_lower_bound {n : ℕ} {f : BooleanFunction n}
    {a : ℕ → Bool} (ha : ∀ x : BitString n, a (weight x) = f x)
    {ε : ℝ≥0} (hε : (ε : ℝ) < 1 / 2) :
    (1 - 2 * (ε : ℝ)) ^ 2 * (n : ℝ) * (transitionParam n a : ℝ) ≤
      6_000_000 * (1 + (ε : ℝ)) ^ 2 * (approxDegree ε f : ℝ) ^ 2 := by
  set Γ := transitionParam n a
  by_cases hΓ : Γ = 0
  · simp only [hΓ, Nat.cast_zero, mul_zero]
    positivity
  have hΓpos : 0 < Γ := Nat.pos_of_ne_zero hΓ
  obtain ⟨j, hjn, hne, hmin⟩ := exists_transition_of_transitionParam_pos hΓpos
  obtain ⟨q, hq_deg, hq_approx⟩ := exists_univariate_approx_of_isSymmetric ha ε
  have hB : ∀ m ≤ n, |q.eval (m : ℝ)| ≤ 1 + (ε : ℝ) := fun m hm => by
    have hbm : |bitVal ℝ (a m)| ≤ 1 := by cases a m <;> norm_num [bitVal]
    have h1 := abs_le.mp (hq_approx m hm)
    have h2 := abs_le.mp hbm
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hjump : 1 - 2 * (ε : ℝ) ≤ |q.eval ((j : ℝ) + 1) - q.eval (j : ℝ)| := by
    have ha1 := abs_le.mp (hq_approx j (le_of_lt hjn))
    have ha2 := abs_le.mp (by simpa only [Nat.cast_add, Nat.cast_one] using hq_approx (j + 1) hjn)
    cases h1 : a j <;> cases h2 : a (j + 1)
    · exfalso
      exact hne (by rw [h1, h2])
    · simp only [h1, h2, bitVal, Bool.false_eq_true, ↓reduceIte] at ha1 ha2
      exact le_trans (by linarith) (le_abs_self _)
    · simp only [h1, h2, bitVal, Bool.false_eq_true, ↓reduceIte] at ha1 ha2
      exact le_trans (by linarith) (neg_le_abs _)
    · exfalso
      exact hne (by rw [h1, h2])
  have hdiffq : Differentiable ℝ (fun x => q.eval x) := fun x => (q.hasDerivAt x).differentiableAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (fun x => q.eval x)
    (by linarith : (j : ℝ) < (j : ℝ) + 1) hdiffq.continuous.continuousOn hdiffq.differentiableOn
  have hderiv_eq : q.derivative.eval ξ = q.eval ((j : ℝ) + 1) - q.eval (j : ℝ) := by
    have hd : deriv (fun x => q.eval x) ξ = q.derivative.eval ξ := (q.hasDerivAt ξ).deriv
    rw [← hd, hslope]
    ring
  have hξ_mem : ξ ∈ Set.Icc ((Γ : ℝ) - 1) ((n : ℝ) - (Γ : ℝ) + 1) := by
    have h1 : Γ ≤ j + 1 := by omega
    have h2 : j + Γ ≤ n := by omega
    exact ⟨by cast_linarith only [h1, hξ.left], by cast_linarith only [h2, hξ.right]⟩
  have hcore := Polynomial.mul_mul_sq_le_of_deriv_at_interior hq_deg
    (by linarith : 0 ≤ 1 - 2 * (ε : ℝ))
    (by linarith [ε.coe_nonneg] : 1 - 2 * (ε : ℝ) ≤ 1 + (ε : ℝ)) hB hξ_mem
    (by
      rw [hderiv_eq]
      exact hjump)
  linarith only [hcore]

/-! ### Section 3: Fejér-Bump Upper Bound and Tight Characterization -/

private theorem fejerBump_approx {n r : ℕ} {a : ℕ → Bool}
    (hΓ : 1 ≤ transitionParam n a) (hΓn : 16 * transitionParam n a ≤ n) (hr : 1 ≤ r) :
    ∃ Q : ℝ[X], Q.natDegree ≤ r - 1 ∧
      ∀ j ≤ n, |Q.eval (j : ℝ) - bitVal ℝ (a j)| ≤
        120 * (n : ℝ) * (transitionParam n a : ℝ) / (r : ℝ) ^ 2 := by
  set Γ := transitionParam n a
  set c := bitVal ℝ (a Γ)
  set wL : ℕ → ℝ := fun m => bitVal ℝ (a m) - c
  set wR : ℕ → ℝ := fun m => bitVal ℝ (a (n - m)) - c
  set aff : ℝ[X] := C (1 : ℝ) - C (2 / (n : ℝ)) * X
  set Q : ℝ[X] := C c + (leftBumpPoly r n Γ wL).comp aff + (leftBumpPoly r n Γ wR).comp (-aff)
  have hQ_deg : Q.natDegree ≤ r - 1 := by
    have _ := natDegree_leftBumpPoly_le r n Γ wL
    have _ := natDegree_leftBumpPoly_le r n Γ wR
    nat_degree
  have hwL : ∀ m < Γ, |wL m| ≤ 1 := fun m _ => by
    dsimp only [wL, c]
    cases a m <;> cases a Γ <;> norm_num [bitVal]
  have hwR : ∀ m < Γ, |wR m| ≤ 1 := fun m _ => by
    dsimp only [wR, c]
    cases a (n - m) <;> cases a Γ <;> norm_num [bitVal]
  refine ⟨Q, hQ_deg, fun j hjn => ?_⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have haff_j : aff.eval (j : ℝ) = 1 - 2 * (j : ℝ) / (n : ℝ) := by
    simp only [aff, eval_sub, eval_mul, eval_C, eval_X]
    ring
  have hnaff_j : (-aff).eval (j : ℝ) = 1 - 2 * ((n - j : ℕ) : ℝ) / (n : ℝ) := by
    rw [eval_neg, haff_j, Nat.cast_sub hjn]
    field_simp [ne_of_gt hnpos]
    ring
  have htarget : c + (if j < Γ then wL j else 0) + (if n - j < Γ then wR (n - j) else 0) =
      bitVal ℝ (a j) := by
    by_cases h1 : j < Γ
    · simp only [h1, show ¬(n - j < Γ) by omega, ↓reduceIte, wL]
      ring
    · by_cases h2 : n - j < Γ
      · simp only [h1, h2, ↓reduceIte, wR, show n - (n - j) = j by omega]
        ring
      · simp only [h1, h2, ↓reduceIte, c, add_zero]
        exact congrArg (bitVal ℝ)
          (eq_of_transitionParam_le (n := n) (a := a) (j := j) (by omega) (by omega)).symm
  have hdecomp : Q.eval (j : ℝ) - bitVal ℝ (a j) =
      ((leftBumpPoly r n Γ wL).eval (1 - 2 * (j : ℝ) / (n : ℝ)) - (if j < Γ then wL j else 0)) +
      ((leftBumpPoly r n Γ wR).eval (1 - 2 * ((n - j : ℕ) : ℝ) / (n : ℝ)) -
        (if n - j < Γ then wR (n - j) else 0)) := by
    simp only [Q, eval_add, eval_C, eval_comp, haff_j, hnaff_j]
    linarith only [htarget]
  rw [hdecomp]
  linarith only [abs_add_le
    ((leftBumpPoly r n Γ wL).eval (1 - 2 * (j : ℝ) / (n : ℝ)) - (if j < Γ then wL j else 0))
    ((leftBumpPoly r n Γ wR).eval (1 - 2 * ((n - j : ℕ) : ℝ) / (n : ℝ)) -
      (if n - j < Γ then wR (n - j) else 0)),
    leftBumpPoly_error_le hΓn hr hwL hjn,
    leftBumpPoly_error_le hΓn hr hwR (by omega : n - j ≤ n),
    show 60 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 + 60 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 =
      120 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 by ring]

/-- Paturi's upper bound for every symmetric Boolean function: for every `ε > 0`,
`approxDegree ε f ≤ √(120 * n * Γ(n, a) / ε)`. -/
public theorem paturi_approxDegree_upper_bound {n : ℕ} {f : BooleanFunction n}
    {a : ℕ → Bool} (ha : ∀ x : BitString n, a (weight x) = f x)
    {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) :
    (approxDegree ε f : ℝ) ≤
      Real.sqrt (120 * (n : ℝ) * (transitionParam n a : ℝ) / (ε : ℝ)) := by
  set Γ := transitionParam n a
  by_cases hΓ : Γ = 0
  · have hdeg0 := approxDegree_le_of_univariate_approx ha (D := 0) (ε := ε)
      (q := C (bitVal ℝ (a 0))) (by simp only [natDegree_C, le_refl]) fun k hk => by
        have h := eq_of_transitionParam_le (n := n) (a := a) (j := k) (by omega) (by omega)
        have hΓ' : transitionParam n a = 0 := hΓ
        rw [hΓ'] at h
        simp only [eval_C, h, sub_self, abs_zero]
        exact le_of_lt hε
    simp only [Nat.eq_zero_of_le_zero hdeg0, Nat.cast_zero]
    exact Real.sqrt_nonneg _
  by_cases hεhalf : (1 / 2 : ℝ) ≤ (ε : ℝ)
  · rw [approxDegree_eq_zero_of_le hεhalf, Nat.cast_zero]
    exact Real.sqrt_nonneg _
  have hΓ1 : 1 ≤ Γ := Nat.pos_of_ne_zero hΓ
  by_cases hΓn : 16 * Γ ≤ n
  · set S := Real.sqrt (120 * (n : ℝ) * (Γ : ℝ) / (ε : ℝ))
    have hSpos : 0 < S := Real.sqrt_pos.mpr (by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have : (0 : ℝ) < (Γ : ℝ) := by exact_mod_cast hΓ1
      positivity)
    set r := Nat.ceil S
    have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr hSpos))
    obtain ⟨Q, hQ_deg, hQ_err⟩ := fejerBump_approx (a := a) hΓ1 hΓn hr1
    have hbound : 120 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 ≤ (ε : ℝ) := by
      have hsq : 120 * (n : ℝ) * (Γ : ℝ) / (ε : ℝ) ≤ (r : ℝ) ^ 2 := by
        have h1 := pow_le_pow_left₀ (le_of_lt hSpos) (Nat.le_ceil S) 2
        rwa [Real.sq_sqrt (by positivity)] at h1
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (r : ℝ) ^ 2)]
      rw [div_le_iff₀ hε] at hsq
      linarith only [hsq]
    have hdeg := approxDegree_le_of_univariate_approx ha hQ_deg fun j hj =>
      le_trans (hQ_err j hj) hbound
    have hrc : ((r - 1 : ℕ) : ℝ) ≤ S := by
      rw [Nat.cast_sub hr1, Nat.cast_one]
      linarith [Nat.ceil_lt_add_one (le_of_lt hSpos)]
    exact le_trans (by exact_mod_cast hdeg) hrc
  · refine le_trans (Nat.cast_le.mpr (approxDegree_le_card (ε := ε) (f := f))) ?_
    have hnΓ : (n : ℝ) ≤ 16 * (Γ : ℝ) := by exact_mod_cast (by omega : n ≤ 16 * Γ)
    have hsq : (n : ℝ) ^ 2 ≤ 120 * (n : ℝ) * (Γ : ℝ) / (ε : ℝ) := by
      rw [le_div_iff₀ hε]
      nlinarith only [hnΓ, hεhalf, hε, Nat.cast_nonneg (α := ℝ) n]
    exact le_trans (le_of_eq (Real.sqrt_sq (Nat.cast_nonneg n)).symm) (Real.sqrt_le_sqrt hsq)

/-- Paturi's two-sided characterization for every symmetric Boolean function at any error
`0 < ε < 1 / 2`: `approxDegree ε f = Θ_ε(√(n * Γ(n, a)))`. -/
public theorem paturi_approxDegree_tight {n : ℕ} {f : BooleanFunction n}
    {a : ℕ → Bool} (ha : ∀ x : BitString n, a (weight x) = f x)
    {ε : ℝ≥0} (hε0 : 0 < (ε : ℝ)) (hεhalf : (ε : ℝ) < 1 / 2) :
    ((1 - 2 * (ε : ℝ)) / (2500 * (1 + (ε : ℝ)))) *
        Real.sqrt ((n : ℝ) * (transitionParam n a : ℝ)) ≤ (approxDegree ε f : ℝ) ∧
      (approxDegree ε f : ℝ) ≤
        Real.sqrt (120 * (n : ℝ) * (transitionParam n a : ℝ) / (ε : ℝ)) := by
  refine ⟨?_, paturi_approxDegree_upper_bound ha hε0⟩
  have hlb := paturi_approxDegree_lower_bound ha hεhalf
  have hsq : ((1 - 2 * (ε : ℝ)) * Real.sqrt ((n : ℝ) * (transitionParam n a : ℝ))) ^ 2 ≤
      (2500 * (1 + (ε : ℝ)) * (approxDegree ε f : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith only [hlb, sq_nonneg ((1 + (ε : ℝ)) * (approxDegree ε f : ℝ))]
  have hle : (1 - 2 * (ε : ℝ)) * Real.sqrt ((n : ℝ) * (transitionParam n a : ℝ)) ≤
      2500 * (1 + (ε : ℝ)) * (approxDegree ε f : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (mul_nonneg (by linarith only [hεhalf]) (Real.sqrt_nonneg _)),
      Real.sqrt_sq (by positivity)] at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2500 * (1 + (ε : ℝ)))]
  linarith only [hle]

/-- Standard `1 / 3`-error Paturi characterization [Paturi1992]:
`√(n * Γ(n, a)) / 10000 ≤ approxDegree (1 / 3) f ≤ 20 * √(n * Γ(n, a))`. -/
public theorem paturi_approxDegree_third_tight {n : ℕ} {f : BooleanFunction n}
    {a : ℕ → Bool} (ha : ∀ x : BitString n, a (weight x) = f x) :
    Real.sqrt ((n : ℝ) * (transitionParam n a : ℝ)) / 10000 ≤ (approxDegree (1 / 3) f : ℝ) ∧
      (approxDegree (1 / 3) f : ℝ) ≤ 20 * Real.sqrt ((n : ℝ) * (transitionParam n a : ℝ)) := by
  have hε : (((1 / 3 : ℝ≥0) : ℝ)) = 1 / 3 := by norm_num
  obtain ⟨hlb, hub⟩ := paturi_approxDegree_tight ha (ε := (1 / 3 : ℝ≥0))
    (by linarith) (by linarith)
  rw [hε] at hlb hub
  refine ⟨by linarith only [hlb], le_trans hub ?_⟩
  have h1 : 120 * (n : ℝ) * (transitionParam n a : ℝ) / (1 / 3 : ℝ) ≤
      400 * ((n : ℝ) * (transitionParam n a : ℝ)) := by
    nlinarith only [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) (transitionParam n a)]
  calc Real.sqrt (120 * (n : ℝ) * (transitionParam n a : ℝ) / (1 / 3 : ℝ))
      ≤ Real.sqrt (400 * ((n : ℝ) * (transitionParam n a : ℝ))) := Real.sqrt_le_sqrt h1
    _ = 20 * Real.sqrt ((n : ℝ) * (transitionParam n a : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num), show (400 : ℝ) = 20 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]

/-- Tight Paturi characterization for `Cslib.threshold n t` (`1 ≤ t ≤ n`) [Paturi1992]:
`approxDegree (1 / 3) (Cslib.threshold n t) = Θ(√(n * min t (n - t + 1)))`. -/
public theorem approxDegree_threshold_tight {n t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) :
    Real.sqrt ((n : ℝ) * ((min t (n - t + 1) : ℕ) : ℝ)) / 10000 ≤
        (approxDegree (1 / 3) (Cslib.threshold n t) : ℝ) ∧
      (approxDegree (1 / 3) (Cslib.threshold n t) : ℝ) ≤
        20 * Real.sqrt ((n : ℝ) * ((min t (n - t + 1) : ℕ) : ℝ)) := by
  have h := paturi_approxDegree_third_tight (f := Cslib.threshold n t)
    (a := fun j => decide (t ≤ j)) (fun _ => rfl)
  rwa [transitionParam_threshold ht1 htn] at h

/-- Tight linear Paturi characterization for `Cslib.majority n` (`1 ≤ n`) [Paturi1992]:
`n / 20000 ≤ approxDegree (1 / 3) (Cslib.majority n) ≤ 20 * n`. -/
public theorem approxDegree_majority_tight {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / 20000 ≤ (approxDegree (1 / 3) (Cslib.majority n) : ℝ) ∧
      (approxDegree (1 / 3) (Cslib.majority n) : ℝ) ≤ 20 * (n : ℝ) := by
  obtain ⟨hlb, hub⟩ := approxDegree_threshold_tight (n := n) (t := (n + 1) / 2)
    (by omega) (by omega)
  have hmin : min ((n + 1) / 2) (n - (n + 1) / 2 + 1) = (n + 1) / 2 := by omega
  rw [hmin] at hlb hub
  have hlo : (n : ℝ) / 2 ≤ Real.sqrt ((n : ℝ) * (((n + 1) / 2 : ℕ) : ℝ)) := by
    have h1 : (n : ℝ) ^ 2 / 4 ≤ (n : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) := by
      have h2 : (n : ℝ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n ≤ 2 * ((n + 1) / 2))
      nlinarith only [h2, Nat.cast_nonneg (α := ℝ) n]
    calc (n : ℝ) / 2 = Real.sqrt (((n : ℝ) / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((n : ℝ) * (((n + 1) / 2 : ℕ) : ℝ)) := Real.sqrt_le_sqrt (by linarith only [h1])
  have hhi : Real.sqrt ((n : ℝ) * (((n + 1) / 2 : ℕ) : ℝ)) ≤ (n : ℝ) := by
    have h1 : (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : (n + 1) / 2 ≤ n)
    calc Real.sqrt ((n : ℝ) * (((n + 1) / 2 : ℕ) : ℝ))
        ≤ Real.sqrt ((n : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith only [h1, Nat.cast_nonneg (α := ℝ) n])
      _ = (n : ℝ) := Real.sqrt_sq (Nat.cast_nonneg n)
  change (n : ℝ) / 20000 ≤ (approxDegree (1 / 3) (Cslib.threshold n ((n + 1) / 2)) : ℝ) ∧
    (approxDegree (1 / 3) (Cslib.threshold n ((n + 1) / 2)) : ℝ) ≤ 20 * (n : ℝ)
  exact ⟨by linarith only [hlb, hlo], by linarith only [hub, hhi]⟩

end Cslib.QueryComplexity.PaturiSymmetric
