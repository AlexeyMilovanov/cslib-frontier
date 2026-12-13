/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation.CutMultiplicity
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Computability.Circuit.Frontier.Correlation.BinomialBasis
import CslibFrontier.Computability.Circuit.Frontier.Correlation.RealRank
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# First- and second-moment bounds for overlaps of rectangles

Let `m` count the rectangles containing a uniform input and let `d` be a positive integer.
Truncating inclusion-exclusion at degree `d` gives the correct rejection indicator whenever
`m ≤ d`. At larger counts the absolute error is `(m - 1).choose d`. Its mean pays for both
the error in the correlation and the total mass of intersections used by the estimate.

## Main definitions

* `binomialSignWeight` gives the coefficients of the truncated inclusion--exclusion sign
  polynomial.

## Main results

* `abs_correlation_quadForm_le_of_binomialTail` applies to any family of rectangles, including
  repeated ones, bounding correlation by the ambiguity tail, the small-subset count, and the
  total intersection mass.
* `abs_correlation_quadForm_le_of_binomialTailL2` instead applies the real-rank Lindsey bound to
  the whole truncated sign matrix. Its Frobenius norm is the exact second moment of the
  polynomial, and `abs_correlation_quadForm_le_of_binomialTailSecondMoment` bounds it by the
  first two moments of the binomial error.
* `Network.abs_correlation_le_of_binomialFactorialMoments` specializes the binomial-basis
  first-moment bound to inclusion--exclusion using only low-order factorial moments.
* `Network.abs_correlation_le_of_binomialAverageTail` derives those factorial moments from the
  average ambiguity tail alone, keeping the smaller rank-gap exponent `2 ^ ((w + 1) * d)`.
* `Network.abs_correlation_le_of_binomialTail` applies this estimate to the feasible states
  at a cut of a Boolean constraint network, charging twice the average ambiguity tail plus a
  rank-gap residual.
* `Network.abs_correlation_le_of_binomialTailSecondMoment` gives the corresponding feasible-state
  cut obstruction without the additive `d + 3` loss in the first-moment rank-gap condition.

These bounds combine the classical alternating binomial sum with Lindsey's lemma on
rectangle intersections. The application to average multiplicities and factorial moments is
original here.
-/

public section

namespace Cslib.Circuits.Frontier
open Set Matrix
open scoped Finset

variable {ι κ : Type*}

/-- Binomial coefficients of `m` up to degree `d` are controlled by the degree-`d` ambiguity
tail. Both coefficients are sharp: the constant term is attained at `m = d`, and the tail
coefficient is forced by `m = d + 1`. -/
private theorem sum_choose_le_pow_add_tail (m d : ℕ) :
    ∑ j ∈ Finset.range (d + 1), m.choose j ≤
      2 ^ d + (2 ^ d - 1) * (m - 1).choose d := by
  induction d generalizing m with
  | zero => simp
  | succ d ih =>
    rcases m with _ | _ | m
    · simpa [Finset.sum_range_succ'] using (Nat.one_le_two_pow (n := d + 1))
    · simpa [Finset.sum_range_succ', Nat.choose_succ_succ, pow_succ] using
        Nat.mul_le_mul_right 2 (Nat.one_le_two_pow (n := d))
    · have hx := (Finset.sum_range_succ' (m + 1).choose (d + 1)).symm.trans
        (Finset.sum_range_succ _ _)
      rw [Nat.choose_zero_right] at hx
      rw [Finset.sum_range_succ', Nat.choose_zero_right]
      simp_rw [Nat.choose_succ_succ (m + 1), Nat.succ_eq_add_one]
      rw [Finset.sum_add_distrib, Nat.add_sub_cancel]
      have hh : m.choose d ≤ (m + 1).choose (d + 1) := by rw [Nat.choose_succ_succ]; omega
      have h := (ih (m + 1)).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hh) _)
      have he' : 2 ^ (d + 1) - 1 = 2 * (2 ^ d - 1) + 1 := by
        have := Nat.one_le_two_pow (n := d)
        rw [pow_succ]
        omega
      rw [he', add_mul, one_mul, mul_assoc]
      have := pow_succ 2 d
      omega

/-- Coefficient of degree `j` in the truncated sign form of inclusion--exclusion. -/
@[expose] def binomialSignWeight (j : ℕ) : ℝ :=
  (if j = 0 then 1 else 0) - 2 * (-1) ^ j

private theorem binomialSignWeight_error (m d : ℕ) (hd : 0 < d) :
    |(if m = 0 then (-1 : ℝ) else 1) -
      ∑ j ∈ Finset.range (d + 1), binomialSignWeight j * m.choose j| =
        2 * ((m - 1).choose d : ℝ) := by
  simp only [binomialSignWeight, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_range, Nat.succ_pos, ite_true, Nat.choose_zero_right,
    Nat.cast_one, mul_assoc, ← Finset.mul_sum]
  cases m with
  | zero => norm_num [Finset.sum_range_succ', Nat.choose_eq_zero_of_lt hd]
  | succ m =>
    have he : ∑ j ∈ Finset.range (d + 1), (-1 : ℝ)^j * ((m + 1).choose j : ℝ) =
        (-1)^d * (m.choose d : ℝ) := by
      simpa using congrArg (Int.cast (R := ℝ))
        (Int.alternating_sum_range_choose_eq_choose (n := m) (m := d))
    rw [he, ite_eq_right (Nat.succ_ne_zero m), sub_sub_cancel, abs_mul, abs_mul]
    simp

private theorem binomialSignWeight_sq_choose_sum (m d : ℕ) :
    (∑ j ∈ Finset.range (d + 1),
      (binomialSignWeight j) ^ 2 * (m.choose j : ℝ)) =
      1 + 4 * ∑ j ∈ Finset.range d, (m.choose (j + 1) : ℝ) := by
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · norm_num [binomialSignWeight]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [binomialSignWeight, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      zero_sub, neg_sq, mul_pow]
    rw [← pow_mul, mul_comm (j + 1) 2, pow_mul]
    norm_num

/-- On counts at most the truncation degree, the binomial sign polynomial is exact. -/
theorem sum_binomialSignWeight_choose_eq_of_le {m d : ℕ} (hmd : m ≤ d) :
    (∑ j ∈ Finset.range (d + 1),
      binomialSignWeight j * (m.choose j : ℝ)) = if m = 0 then -1 else 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hm : m = 0 := Nat.eq_zero_of_le_zero hmd
    subst hm
    norm_num [binomialSignWeight]
  · have h := binomialSignWeight_error m d hd
    have htail : (m - 1).choose d = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [htail, Nat.cast_zero, mul_zero] at h
    exact (sub_eq_zero.mp (abs_eq_zero.mp h)).symm

open Classical in
private theorem abs_sub_binomialSign_eq (T : Set (ι → Bool)) (A : (ι → Bool) → Finset κ)
    (hT : ∀ x, x ∈ T ↔ (A x).card ≠ 0) {d : ℕ} (hd : 0 < d) (x : ι → Bool) :
    |(if x ∈ T then (1 : ℝ) else -1) -
      ∑ j ∈ Finset.range (d + 1), binomialSignWeight j * ((A x).card.choose j : ℝ)| =
        2 * (((A x).card - 1).choose d : ℝ) := by
  have hsign : (if x ∈ T then (1 : ℝ) else -1) = if (A x).card = 0 then -1 else 1 := by
    by_cases ha : (A x).card = 0 <;> simp [hT, ha]
  rw [hsign, binomialSignWeight_error _ _ hd]

/-- Count the rectangles containing each input. The only error term is the sum of
the binomial tail on inputs lying in more than `d` rectangles. -/
theorem abs_correlation_quadForm_le_of_binomialTail [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Q : Matrix ι ι (ZMod 2)) (X : Set ι)
    (T : Set (ι → Bool)) (A : (ι → Bool) → Finset κ)
    (hT : ∀ x, x ∈ T ↔ (A x).card ≠ 0)
    (hr : ∀ s, ∃ (U : Set (X → Bool)) (V : Set (↥Xᶜ → Bool)),
      {x | s ∈ A x} = rectangle X U V) {d : ℕ} (hd : 0 < d) :
    let N := (Fintype.card (ι → Bool) : ℝ)
    let E := ∑ x, (((A x).card - 1).choose d : ℝ)
    let B : ℝ := ∑ j ∈ Finset.range (d + 1), (Fintype.card κ).choose j
    let M := N * 2 ^ d + (2 ^ d - 1) * E
    |correlation {x | BitString.quadForm Q x} T| * N ≤
      2 * E + 2 * √(B * M * N / 2 ^ (Q + Qᵀ).cutRank X) := by
  classical
  intro N E B M
  have H := abs_correlation_quadForm_le_of_binomialBasis Q X T A hr binomialSignWeight d
  dsimp only at H
  simp_rw [abs_sub_binomialSign_eq T A hT hd, ← Finset.mul_sum,
    binomialSignWeight_sq_choose_sum] at H
  refine H.trans ?_
  have hM : (∑ x, (1 + 4 * ∑ j ∈ Finset.range d, ((A x).card.choose (j + 1) : ℝ))) ≤ 4 * M := by
    have hpoint (m : ℕ) :
        1 + 4 * ∑ j ∈ Finset.range d, (m.choose (j + 1) : ℝ) ≤
          4 * ((2 : ℝ) ^ d + (2 ^ d - 1) * ((m - 1).choose d : ℝ)) := by
      have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have hsum : (∑ j ∈ Finset.range (d + 1), (m.choose j : ℝ)) ≤
          (2 : ℝ) ^ d + (2 ^ d - 1) * ((m - 1).choose d : ℝ) := by
        exact_mod_cast sum_choose_le_pow_add_tail m d
      rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one] at hsum
      linarith
    calc
      _ ≤ ∑ x, 4 * ((2 : ℝ) ^ d + (2 ^ d - 1) * (((A x).card - 1).choose d : ℝ)) :=
            Finset.sum_le_sum fun x _ => hpoint (A x).card
      _ = 4 * M := by
            simp only [M, N, E, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul]
  have hsqrt : √(B * (4 * M) * N / 2 ^ (Q + Qᵀ).cutRank X) =
      2 * √(B * M * N / 2 ^ (Q + Qᵀ).cutRank X) := by
    rw [show B * (4 * M) * N / 2 ^ (Q + Qᵀ).cutRank X =
        4 * (B * M * N / 2 ^ (Q + Qᵀ).cutRank X) by ring,
      Real.sqrt_mul (by norm_num),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  refine add_le_add le_rfl ?_
  rw [← hsqrt]
  gcongr

variable [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- **Second-moment inclusion--exclusion bound.** The rank of the truncated sign-polynomial
matrix is at most the number of rectangle intersections of degree at most `d`, while its
Frobenius norm is exactly the second moment `P` below. This can be strictly sharper than
`abs_correlation_quadForm_le_of_binomialTail`, which bounds each rectangle separately. -/
theorem abs_correlation_quadForm_le_of_binomialTailL2
    (Q : Matrix ι ι (ZMod 2)) (X : Set ι)
    (T : Set (ι → Bool)) (A : (ι → Bool) → Finset κ)
    (hT : ∀ x, x ∈ T ↔ (A x).card ≠ 0)
    (hr : ∀ s, ∃ (U : Set (X → Bool)) (V : Set (↥Xᶜ → Bool)),
      {x | s ∈ A x} = rectangle X U V) {d : ℕ} (hd : 0 < d) :
    let N := (Fintype.card (ι → Bool) : ℝ)
    let E := ∑ x, (((A x).card - 1).choose d : ℝ)
    let B : ℝ := ∑ j ∈ Finset.range (d + 1), (Fintype.card κ).choose j
    let P : ℝ := ∑ x, (∑ j ∈ Finset.range (d + 1),
      binomialSignWeight j * ((A x).card.choose j : ℝ)) ^ 2
    |correlation {x | BitString.quadForm Q x} T| * N ≤
      2 * E + √(B * P * N / 2 ^ (Q + Qᵀ).cutRank X) := by
  classical
  intro N E B P
  let F : (ι → Bool) → ℝ := fun x =>
    ∑ j ∈ Finset.range (d + 1), binomialSignWeight j * ((A x).card.choose j : ℝ)
  have H := abs_correlation_quadForm_mul_card_le_of_weightedRank Q T X F
  dsimp only [F] at H
  simp_rw [abs_sub_binomialSign_eq T A hT hd, ← Finset.mul_sum] at H
  refine H.trans ?_
  have hrank := Nat.cast_le (α := ℝ).mpr (rank_binomialBasis_le X A hr binomialSignWeight d)
  rw [Nat.cast_sum] at hrank
  gcongr

/-- Control the Frobenius term by the first and second moments of the binomial approximation
error. The degree-`d` sign polynomial has squared value at most `1 + 4e + 4e²` on an input
whose error magnitude is `2e`. -/
theorem abs_correlation_quadForm_le_of_binomialTailSecondMoment
    (Q : Matrix ι ι (ZMod 2)) (X : Set ι)
    (T : Set (ι → Bool)) (A : (ι → Bool) → Finset κ)
    (hT : ∀ x, x ∈ T ↔ (A x).card ≠ 0)
    (hr : ∀ s, ∃ (U : Set (X → Bool)) (V : Set (↥Xᶜ → Bool)),
      {x | s ∈ A x} = rectangle X U V) {d : ℕ} (hd : 0 < d) :
    let N := (Fintype.card (ι → Bool) : ℝ)
    let E₁ := ∑ x, (((A x).card - 1).choose d : ℝ)
    let E₂ := ∑ x, (((A x).card - 1).choose d : ℝ) ^ 2
    let B : ℝ := ∑ j ∈ Finset.range (d + 1), (Fintype.card κ).choose j
    |correlation {x | BitString.quadForm Q x} T| * N ≤
      2 * E₁ + √(B * (N + 4 * E₁ + 4 * E₂) * N /
        2 ^ (Q + Qᵀ).cutRank X) := by
  classical
  intro N E₁ E₂ B
  let F : (ι → Bool) → ℝ := fun x =>
    ∑ j ∈ Finset.range (d + 1), binomialSignWeight j * ((A x).card.choose j : ℝ)
  have H := abs_correlation_quadForm_mul_card_le_of_weightedRankSecondMoment Q T X F
  dsimp only [F] at H
  simp_rw [abs_sub_binomialSign_eq T A hT hd, mul_pow, ← Finset.mul_sum] at H
  refine H.trans ?_
  have hrank := Nat.cast_le (α := ℝ).mpr (rank_binomialBasis_le X A hr binomialSignWeight d)
  rw [Nat.cast_sum] at hrank
  have hC : N + 2 * (2 * E₁) + 2 ^ 2 * E₂ = N + 4 * E₁ + 4 * E₂ := by ring
  rw [hC]
  gcongr

variable {V E : Type*} [Finite E]

private theorem sum_choose_two_pow_le (w d : ℕ) :
    (∑ j ∈ Finset.range (d + 1), (2 ^ w : ℕ).choose j) ≤ 2 ^ ((w + 1) * d) := by
  refine (Cslib.sum_range_choose_le_add_one_pow (2 ^ w) d).trans ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by rw [pow_succ]; have := Nat.one_le_two_pow (n := w); omega) d

omit [Fintype κ] in
/-- **First-moment factorial criterion.** The truncated inclusion--exclusion sign incurs the
usual degree-`d` binomial tail. Its rectangle term requires only the sum of the first `d`
positive factorial moments, rather than a second moment of the sign polynomial. -/
theorem Network.abs_correlation_le_of_binomialFactorialMoments
    (N : Network Bool ι V E) (L : Set V) (Q : Matrix ι ι (ZMod 2))
    {d : ℕ} (hd : 0 < d) {δ μ r : ℝ} (hr : 0 ≤ r)
    (ht : (∑ x, (((N.feasibleCutStates L x).ncard - 1).choose d : ℝ)) ≤
      δ * 2 ^ Fintype.card ι)
    (hm : (∑ x, ∑ j ∈ Finset.range d,
      (((N.feasibleCutStates L x).ncard.choose (j + 1) : ℕ) : ℝ)) ≤
        μ * 2 ^ Fintype.card ι)
    (hgap : (2 : ℝ) ^ (((N.edgeCut L).ncard + 1) * d) ≤
      r ^ 2 * 2 ^ (Q + Qᵀ).cutRank (N.readIn L)) :
    |correlation {x | BitString.quadForm Q x} N.accepted| ≤
      2 * δ + √(1 + 4 * μ) * r := by
  classical
  refine N.abs_correlation_le_of_cutBinomialBasisMoments
    L Q binomialSignWeight d (Real.sqrt_nonneg _) hr ?_ ?_ ?_
  · simp_rw [binomialSignWeight_error _ d hd]
    rw [← Finset.mul_sum]
    calc
      2 * ∑ x, (((N.feasibleCutStates L x).ncard - 1).choose d : ℝ) ≤
          2 * (δ * 2 ^ Fintype.card ι) := mul_le_mul_of_nonneg_left ht (by norm_num)
      _ = 2 * δ * 2 ^ Fintype.card ι := by ring
  · simp_rw [binomialSignWeight_sq_choose_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, Fintype.card_fun, Fintype.card_bool,
      Nat.cast_pow, Nat.cast_ofNat]
    have hμ : 0 ≤ μ := nonneg_of_mul_nonneg_left
      ((Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity).trans hm)
      (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    linarith
  · have hb : (∑ j ∈ Finset.range (d + 1),
        ((2 ^ (N.edgeCut L).ncard).choose j : ℕ) : ℝ) ≤
        2 ^ (((N.edgeCut L).ncard + 1) * d) := by
      exact_mod_cast sum_choose_two_pow_le (N.edgeCut L).ncard d
    exact hb.trans hgap

omit [Fintype κ] in
/-- **Average-tail criterion.** The average degree-`d` ambiguity tail controls all of the first
`d` factorial moments, so the factorial-moment correlation theorem needs no separate moment
hypothesis. The sharp binomial-mass envelope gives the same coefficient `2 ^ d - 1` for the
baseline and tail-dependent terms. -/
theorem Network.abs_correlation_le_of_binomialAverageTail
    (N : Network Bool ι V E) (L : Set V) (Q : Matrix ι ι (ZMod 2))
    {d : ℕ} (hd : 0 < d) {δ r : ℝ} (hr : 0 ≤ r)
    (ht : (∑ x, (((N.feasibleCutStates L x).ncard - 1).choose d : ℝ)) ≤
      δ * 2 ^ Fintype.card ι)
    (hgap : (2 : ℝ) ^ (((N.edgeCut L).ncard + 1) * d) ≤
      r ^ 2 * 2 ^ (Q + Qᵀ).cutRank (N.readIn L)) :
    |correlation {x | BitString.quadForm Q x} N.accepted| ≤
      2 * δ + √(1 + 4 * ((2 : ℝ) ^ d - 1) * (1 + δ)) * r := by
  classical
  have H := N.abs_correlation_le_of_binomialFactorialMoments L Q hd hr ht
    (μ := ((2 : ℝ) ^ d - 1) * (1 + δ)) ?_ hgap
  · simpa only [mul_assoc] using H
  have hpoint (m : ℕ) :
      (∑ j ∈ Finset.range d, (m.choose (j + 1) : ℝ)) ≤
        ((2 : ℝ) ^ d - 1) + ((2 : ℝ) ^ d - 1) * ((m - 1).choose d : ℝ) := by
    have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have h : (∑ j ∈ Finset.range (d + 1), (m.choose j : ℝ)) ≤
        (2 : ℝ) ^ d + ((2 : ℝ) ^ d - 1) * ((m - 1).choose d : ℝ) := by
      exact_mod_cast sum_choose_le_pow_add_tail m d
    rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one] at h
    linarith
  have hC : (0 : ℝ) ≤ (2 : ℝ) ^ d - 1 :=
    sub_nonneg.mpr (by exact_mod_cast Nat.one_le_two_pow (n := d))
  calc
    (∑ x, ∑ j ∈ Finset.range d,
        (((N.feasibleCutStates L x).ncard.choose (j + 1) : ℕ) : ℝ)) ≤
        ∑ x, (((2 : ℝ) ^ d - 1) +
          ((2 : ℝ) ^ d - 1) * (((N.feasibleCutStates L x).ncard - 1).choose d : ℝ)) :=
      Finset.sum_le_sum fun x _ => hpoint (N.feasibleCutStates L x).ncard
    _ = ((2 : ℝ) ^ d - 1) * 2 ^ Fintype.card ι + ((2 : ℝ) ^ d - 1) *
        ∑ x, (((N.feasibleCutStates L x).ncard - 1).choose d : ℝ) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Finset.mul_sum, Fintype.card_fun, Fintype.card_bool,
        Nat.cast_pow, Nat.cast_ofNat]
      ring
    _ ≤ ((2 : ℝ) ^ d - 1) * 2 ^ Fintype.card ι +
        ((2 : ℝ) ^ d - 1) * (δ * 2 ^ Fintype.card ι) := by
      gcongr
    _ = ((2 : ℝ) ^ d - 1) * (1 + δ) * 2 ^ Fintype.card ι := by ring

omit [Fintype κ] in
/-- Charge only the average binomial tail beyond degree `d` of feasible state counts. -/
theorem Network.abs_correlation_le_of_binomialTail (N : Network Bool ι V E) (L : Set V)
    (Q : Matrix ι ι (ZMod 2)) {d : ℕ} (hd : 0 < d) {δ r : ℝ} (hr : 0 ≤ r)
    (ht : (∑ x, (((N.feasibleCutStates L x).ncard - 1).choose d : ℝ)) ≤
      δ * 2 ^ Fintype.card ι)
    (hgap : (2 : ℝ) ^ (((N.edgeCut L).ncard + 1) * d + d + 3) ≤
      r ^ 2 * 2 ^ (Q + Qᵀ).cutRank (N.readIn L)) :
    |correlation {x | BitString.quadForm Q x} N.accepted| ≤ 2 * δ + r := by
  by_cases hδ : 1 ≤ 2 * δ
  · exact (abs_correlation_le_one _ _).trans (hδ.trans (le_add_of_nonneg_right hr))
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (d + 3) := by positivity
  have hgap' : (2 : ℝ) ^ (((N.edgeCut L).ncard + 1) * d) ≤
      (r / √((2 : ℝ) ^ (d + 3))) ^ 2 * 2 ^ (Q + Qᵀ).cutRank (N.readIn L) := by
    rw [div_pow, Real.sq_sqrt hpow.le, div_mul_eq_mul_div, le_div_iff₀ hpow, ← pow_add, ← add_assoc]
    exact hgap
  refine (N.abs_correlation_le_of_binomialAverageTail L Q hd (by positivity) ht hgap').trans ?_
  have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.one_le_two_pow (n := d)
  have hcoef : 1 + 4 * ((2 : ℝ) ^ d - 1) * (1 + δ) ≤ (2 : ℝ) ^ (d + 3) := by
    have : 4 * ((2 : ℝ) ^ d - 1) * (1 + δ) ≤ 4 * ((2 : ℝ) ^ d - 1) * (3 / 2) := by
      gcongr
      linarith
    rw [pow_add]
    norm_num at *
    linarith
  refine add_le_add le_rfl ?_
  calc
    √(1 + 4 * ((2 : ℝ) ^ d - 1) * (1 + δ)) * (r / √((2 : ℝ) ^ (d + 3))) ≤
        √((2 : ℝ) ^ (d + 3)) * (r / √((2 : ℝ) ^ (d + 3))) := by gcongr
    _ = r := mul_div_cancel₀ r (Real.sqrt_ne_zero'.mpr hpow)

omit [Fintype κ] in
/-- **Frobenius/second-moment feasible-state bound.** Specializes
`abs_correlation_quadForm_le_of_binomialTailSecondMoment` (via
`abs_correlation_quadForm_le_of_binomialTailL2`) to the feasible cut states of a network. If the
normalized first moment of the binomial error is at most `δ` and the normalized second moment is
at most `τ²`, the Frobenius multiplier is `√(1 + 4δ + 4τ²)` (equal to `1` when the ambiguity tail
vanishes), without the additive `d + 3` rank-gap loss in
`Network.abs_correlation_le_of_binomialTail`. -/
theorem Network.abs_correlation_le_of_binomialTailSecondMoment
    (N : Network Bool ι V E) (L : Set V) (Q : Matrix ι ι (ZMod 2))
    {d : ℕ} (hd : 0 < d) {δ τ r : ℝ} (hr : 0 ≤ r)
    (ht : (∑ x, (((N.feasibleCutStates L x).ncard - 1).choose d : ℝ)) ≤
      δ * 2 ^ Fintype.card ι)
    (ht2 : (∑ x, (((N.feasibleCutStates L x).ncard - 1).choose d : ℝ) ^ 2) ≤
      τ ^ 2 * 2 ^ Fintype.card ι)
    (hgap : (2 : ℝ) ^ (((N.edgeCut L).ncard + 1) * d) ≤
      r ^ 2 * 2 ^ (Q + Qᵀ).cutRank (N.readIn L)) :
    |correlation {x | BitString.quadForm Q x} N.accepted| ≤
      2 * δ + √(1 + 4 * δ + 4 * τ ^ 2) * r := by
  classical
  let := Fintype.ofFinite ↥(N.edgeCut L)
  obtain ⟨A, ha, he, hrect⟩ := N.exists_feasibleCutStateData L
  have H := abs_correlation_quadForm_le_of_binomialTailSecondMoment
    Q (N.readIn L) N.accepted A he hrect hd
  simp only [ha, Fintype.card_fun, Fintype.card_bool, Set.fintypeCard_eq_ncard,
    Nat.cast_pow, Nat.cast_ofNat] at H
  let NR : ℝ := 2 ^ Fintype.card ι
  let K : ℝ := 2 ^ (Q + Qᵀ).cutRank (N.readIn L)
  let B : ℝ := ∑ j ∈ Finset.range (d + 1), ((2 ^ (N.edgeCut L).ncard).choose j : ℕ)
  let T : ℝ := ∑ x, (((N.feasibleCutStates L x).ncard - 1).choose d : ℝ)
  let T2 : ℝ := ∑ x, (((N.feasibleCutStates L x).ncard - 1).choose d : ℝ) ^ 2
  have hn : 0 < NR := by positivity
  have hk : 0 < K := by positivity
  have hB : B ≤ 2 ^ (((N.edgeCut L).ncard + 1) * d) := by
    dsimp only [B]
    exact_mod_cast sum_choose_two_pow_le (N.edgeCut L).ncard d
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => by positivity
  have hδ : 0 ≤ δ := by nlinarith
  have hc : 0 ≤ 1 + 4 * δ + 4 * τ ^ 2 := by positivity
  have hmass : NR + 4 * T + 4 * T2 ≤ (1 + 4 * δ + 4 * τ ^ 2) * NR := by
    calc
      _ ≤ NR + 4 * (δ * NR) + 4 * (τ ^ 2 * NR) := by gcongr
      _ = (1 + 4 * δ + 4 * τ ^ 2) * NR := by ring
  have hmain : √(B * (NR + 4 * T + 4 * T2) * NR / K) ≤
      √(1 + 4 * δ + 4 * τ ^ 2) * r * NR := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, (div_le_iff₀ hk).mpr ?_⟩
    calc
      B * (NR + 4 * T + 4 * T2) * NR ≤
          2 ^ (((N.edgeCut L).ncard + 1) * d) *
            ((1 + 4 * δ + 4 * τ ^ 2) * NR) * NR := by gcongr
      _ ≤ (r ^ 2 * K) * ((1 + 4 * δ + 4 * τ ^ 2) * NR) * NR := by gcongr
      _ = (1 + 4 * δ + 4 * τ ^ 2) * r ^ 2 * NR ^ 2 * K := by ring
      _ = √(1 + 4 * δ + 4 * τ ^ 2) ^ 2 * r ^ 2 * NR ^ 2 * K := by
        rw [Real.sq_sqrt hc]
      _ = (√(1 + 4 * δ + 4 * τ ^ 2) * r * NR) ^ 2 * K := by ring
  apply le_of_mul_le_mul_right _ hn
  change |correlation {x | BitString.quadForm Q x} N.accepted| * NR ≤
    (2 * δ + √(1 + 4 * δ + 4 * τ ^ 2) * r) * NR
  change |correlation {x | BitString.quadForm Q x} N.accepted| * NR ≤
    2 * T + √(B * (NR + 4 * T + 4 * T2) * NR / K) at H
  calc
    _ ≤ 2 * T + √(B * (NR + 4 * T + 4 * T2) * NR / K) := H
    _ ≤ 2 * (δ * NR) + √(1 + 4 * δ + 4 * τ ^ 2) * r * NR := add_le_add
      (mul_le_mul_of_nonneg_left ht (by norm_num)) hmain
    _ = _ := by ring

end Cslib.Circuits.Frontier
