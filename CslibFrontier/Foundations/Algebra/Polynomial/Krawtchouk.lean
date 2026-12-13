/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, q-ary Krawtchouk polynomials)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.BinomialBasis
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# `q`-ary Krawtchouk polynomials

Defines the univariate `q`-ary Krawtchouk polynomial `Polynomial.krawtchoukPoly K q n k` over a
field `K` of characteristic zero (without importing `Real` or `Complex`) via the
falling-factorial binomial basis `Polynomial.binomPoly`:
`K_k(X; n, q) = ∑_{j = 0}^k (-1)^j (q - 1)^{k - j} C(X, j) C(n - X, k - j)`.
Characteristic zero is required in the definition so the factorial denominators in `binomPoly`
never vanish (otherwise terms with `j ≥ char K` or `k - j ≥ char K` would silently drop via
`0⁻¹ = 0`).

This module establishes its exact degree and leading
coefficient (for `q ≠ 0`), evaluation at natural numbers `w ≤ n`, the Pascal shift identity, the
three-term recurrence for all `k : ℕ` (including `k > n`), the generating function, involution
orthogonality, the subset-intersection sum over `Finset.powersetCard`, and the polynomial basis
expansion [Delsarte1973] [MacWilliamsSloane1977].

## Main definitions

* `Polynomial.krawtchoukPoly`: the `k`-th `q`-ary Krawtchouk polynomial `K_k(X; n, q) ∈ K[X]`.

## Main results

* `Polynomial.map_krawtchoukPoly`: compatibility with ring homomorphisms between fields of
  characteristic zero.
* `Polynomial.natDegree_krawtchoukPoly_le`, `Polynomial.coeff_krawtchoukPoly_self`,
  `Polynomial.natDegree_krawtchoukPoly`, `Polynomial.leadingCoeff_krawtchoukPoly`,
  `Polynomial.krawtchoukPoly_ne_zero`: degree bounds, top coefficient `(-q)^k / k!`, and exact
  degree/leading coefficient/nonvanishing for `q ≠ 0`.
* `Polynomial.eval_krawtchoukPoly_natCast`, `Polynomial.eval_krawtchoukPoly_zero`: evaluation at
  `w ≤ n` and at `0`.
* `Polynomial.krawtchoukPoly_succ_sub`: shift identity
  `K_{k+1}(X; n+1, q) = K_{k+1}(X - 1; n, q) - K_k(X - 1; n, q)`.
* `Polynomial.krawtchoukPoly_three_term`: three-term recurrence valid for all `n, k : ℕ`.
* `Polynomial.krawtchoukPoly_genfun`, `Polynomial.krawtchoukPoly_genfun_eval`,
  `Polynomial.krawtchoukPoly_orth`: univariate and homogeneous bivariate generating functions,
  and involution orthogonality `∑_{k ≤ n} K_j(k; n, q) K_k(d; n, q) = q^n δ_{j, d}` for `d ≤ n`.
* `Polynomial.sum_powersetCard_eq_eval_krawtchoukPoly`: expansion of `K_k(|T|; |ι|, q)` as a sum
  over `k`-element subsets of a finite type `ι`.
* `Polynomial.exists_coeffs_eq_sum_krawtchoukPoly`: every polynomial of degree at most `d` is a
  `K`-linear combination of `K_0, …, K_d` when `q ≠ 0`.

## References

* [P. Delsarte, *An Algebraic Approach to the Association Schemes of Coding Theory*][Delsarte1973]
* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977]
-/

assert_not_exists Real
assert_not_exists Complex

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Polynomial

/-- The `k`-th `q`-ary Krawtchouk polynomial
`K_k(X; n, q) = ∑_{j = 0}^k (-1)^j (q - 1)^{k - j} C(X, j) C(n - X, k - j)` in `K[X]`
over a field `K` of characteristic zero [Delsarte1973] [MacWilliamsSloane1977]. -/
-- Characteristic zero prevents `binomPoly` from silently dropping terms via `0⁻¹ = 0`.
@[expose, nolint unusedArguments] noncomputable def krawtchoukPoly (K : Type*) [Field K]
    [CharZero K] (q : K) (n k : ℕ) : K[X] :=
  ∑ j ∈ Finset.range (k + 1), C ((-1 : K) ^ j * (q - 1) ^ (k - j)) *
    binomPoly K j * (binomPoly K (k - j)).comp (C (n : K) - X)

section FieldHelpers

variable {K : Type*} [Field K]

private theorem natDegree_C_sub_X (a : K) : (C a - X).natDegree = 1 := by
  rw [← neg_sub, natDegree_neg, natDegree_X_sub_C]

private theorem leadingCoeff_C_sub_X (a : K) : (C a - X).leadingCoeff = -1 := by
  rw [← neg_sub, leadingCoeff_neg, (monic_X_sub_C a).leadingCoeff]

private theorem coeff_one_add_C_mul_X_pow (c : K) (m a : ℕ) :
    ((1 + C c * X) ^ m).coeff a = c ^ a * (m.choose a : K) := by
  rw [add_comm, add_pow, finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (m + 1),
      ((C c * X) ^ i * 1 ^ (m - i) * (m.choose i : K[X])).coeff a =
        if a = i then c ^ i * (m.choose i : K) else 0 := fun i _ => by
    simp only [one_pow, mul_one, mul_pow, ← C_pow, ← C_eq_natCast]
    rw [mul_right_comm, ← C_mul, coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  split_ifs with ha
  · rfl
  · rw [Finset.mem_range] at ha
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

end FieldHelpers

section CharZero

variable {K : Type*} [Field K] [CharZero K]

/-- `K_0(X; n, q) = 1`. -/
@[simp] theorem krawtchoukPoly_zero (q : K) (n : ℕ) : krawtchoukPoly K q n 0 = 1 := by
  simp [krawtchoukPoly]

/-- `K_1(X; n, q) = n (q - 1) - q X`. -/
@[simp] theorem krawtchoukPoly_one (q : K) (n : ℕ) :
    krawtchoukPoly K q n 1 = C ((n : K) * (q - 1)) - C q * X := by
  unfold krawtchoukPoly
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, Nat.sub_zero, one_mul, pow_one, binomPoly_zero, mul_one, binomPoly_one,
    X_comp, Nat.sub_self, one_comp, map_mul, map_sub, map_one, map_neg]
  ring

/-- Mapping `krawtchoukPoly` along a ring homomorphism between fields of characteristic zero maps
the parameter `q`. -/
@[simp] theorem map_krawtchoukPoly {L : Type*} [Field L] [CharZero L] (f : K →+* L)
    (q : K) (n k : ℕ) :
    (krawtchoukPoly K q n k).map f = krawtchoukPoly L (f q) n k := by
  have hbinom : ∀ t : ℕ, (binomPoly K t).map f = binomPoly L t := fun t => by
    simp [binomPoly, Polynomial.map_mul, map_C, map_inv₀, map_natCast, descPochhammer_map]
  unfold krawtchoukPoly
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [map_comp, hbinom]

/-- `krawtchoukPoly K q n k` has degree at most `k`. -/
theorem natDegree_krawtchoukPoly_le (q : K) (n k : ℕ) :
    (krawtchoukPoly K q n k).natDegree ≤ k := by
  unfold krawtchoukPoly
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : (C ((-1 : K) ^ j * (q - 1) ^ (k - j)) * binomPoly K j).natDegree ≤ j :=
    (natDegree_C_mul_le _ _).trans (natDegree_binomPoly_le K j)
  have h2 : ((binomPoly K (k - j)).comp (C (n : K) - X)).natDegree ≤ k - j :=
    natDegree_comp_le.trans (by
      rw [natDegree_C_sub_X, mul_one]
      exact natDegree_binomPoly_le K (k - j))
  exact natDegree_mul_le.trans ((Nat.add_le_add h1 h2).trans_eq (Nat.add_sub_cancel' hjk))

private theorem binomPoly_ne_zero (t : ℕ) : binomPoly K t ≠ 0 := by
  rw [← leadingCoeff_ne_zero, leadingCoeff_binomPoly]
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t))

private theorem coeff_binomPoly_mul_comp_C_sub_X (n : ℕ) {k j : ℕ} (hjk : j ≤ k) :
    (binomPoly K j * (binomPoly K (k - j)).comp (C (n : K) - X)).coeff k =
      (-1 : K) ^ (k - j) * (k.choose j : K) / (k.factorial : K) := by
  have hlin : (C (n : K) - X).natDegree ≠ 0 := by
    rw [natDegree_C_sub_X]
    exact one_ne_zero
  have hcomp_deg : ((binomPoly K (k - j)).comp (C (n : K) - X)).natDegree = k - j := by
    rw [natDegree_comp, natDegree_binomPoly, natDegree_C_sub_X, mul_one]
  have hcomp_lc : ((binomPoly K (k - j)).comp (C (n : K) - X)).leadingCoeff =
      (((k - j).factorial : ℕ) : K)⁻¹ * (-1 : K) ^ (k - j) := by
    rw [leadingCoeff_comp hlin, leadingCoeff_binomPoly, leadingCoeff_C_sub_X,
      natDegree_binomPoly]
  have hcomp_ne : (binomPoly K (k - j)).comp (C (n : K) - X) ≠ 0 := by
    rw [← leadingCoeff_ne_zero, hcomp_lc]
    exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have hdeg : (binomPoly K j * (binomPoly K (k - j)).comp (C (n : K) - X)).natDegree = k := by
    rw [natDegree_mul (binomPoly_ne_zero j) hcomp_ne, natDegree_binomPoly, hcomp_deg,
      Nat.add_sub_cancel' hjk]
  have hcoeff : (binomPoly K j * (binomPoly K (k - j)).comp (C (n : K) - X)).coeff k =
      (binomPoly K j * (binomPoly K (k - j)).comp (C (n : K) - X)).leadingCoeff := by
    rw [leadingCoeff, hdeg]
  rw [hcoeff, leadingCoeff_mul, leadingCoeff_binomPoly, hcomp_lc]
  have hjf : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hkjf : ((k - j).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))
  have hkf : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hch :
      (k.choose j : K) * (j.factorial : K) * ((k - j).factorial : K) = (k.factorial : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  field_simp [hjf, hkjf, hkf]
  rw [← hch]
  ring

/-- The degree-`k` coefficient of `krawtchoukPoly K q n k` is `(-q) ^ k / k!`. -/
theorem coeff_krawtchoukPoly_self (q : K) (n k : ℕ) :
    (krawtchoukPoly K q n k).coeff k = (-q) ^ k / (k.factorial : K) := by
  unfold krawtchoukPoly
  rw [finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (C ((-1 : K) ^ j * (q - 1) ^ (k - j)) * binomPoly K j *
        (binomPoly K (k - j)).comp (C (n : K) - X)).coeff k =
      ((-1 : K) ^ k / (k.factorial : K)) *
        ((1 : K) ^ j * (q - 1) ^ (k - j) * (k.choose j : K)) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [mul_assoc, coeff_C_mul, coeff_binomPoly_mul_comp_C_sub_X n hjk, one_pow, one_mul]
    have hpow : (-1 : K) ^ j * (-1 : K) ^ (k - j) = (-1 : K) ^ k := by
      rw [← pow_add, Nat.add_sub_cancel' hjk]
    rw [← hpow]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow]
  rw [show (1 : K) + (q - 1) = q by ring, div_mul_eq_mul_div, ← mul_pow, neg_one_mul]

/-- For `q ≠ 0`, `krawtchoukPoly K q n k` has exact degree `k`. -/
theorem natDegree_krawtchoukPoly {q : K} (hq : q ≠ 0) (n k : ℕ) :
    (krawtchoukPoly K q n k).natDegree = k := by
  refine (natDegree_krawtchoukPoly_le q n k).antisymm (le_natDegree_of_ne_zero ?_)
  rw [coeff_krawtchoukPoly_self]
  exact div_ne_zero (pow_ne_zero k (neg_ne_zero.mpr hq))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

/-- For `q ≠ 0`, `krawtchoukPoly K q n k` has leading coefficient `(-q) ^ k / k!`. -/
theorem leadingCoeff_krawtchoukPoly {q : K} (hq : q ≠ 0) (n k : ℕ) :
    (krawtchoukPoly K q n k).leadingCoeff = (-q) ^ k / (k.factorial : K) := by
  rw [leadingCoeff, natDegree_krawtchoukPoly hq, coeff_krawtchoukPoly_self]

/-- For `q ≠ 0`, every Krawtchouk polynomial `krawtchoukPoly K q n k` is nonzero. -/
theorem krawtchoukPoly_ne_zero {q : K} (hq : q ≠ 0) (n k : ℕ) :
    krawtchoukPoly K q n k ≠ 0 := by
  rw [← leadingCoeff_ne_zero, leadingCoeff_krawtchoukPoly hq]
  exact div_ne_zero (pow_ne_zero k (neg_ne_zero.mpr hq))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

/-- Evaluation of `krawtchoukPoly K q n k` at a natural number `w ≤ n`. -/
theorem eval_krawtchoukPoly_natCast (q : K) {n w : ℕ} (hw : w ≤ n) (k : ℕ) :
    (krawtchoukPoly K q n k).eval (w : K) =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : K) ^ j * (q - 1) ^ (k - j) * (w.choose j : K) * ((n - w).choose (k - j) : K) := by
  unfold krawtchoukPoly
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_mul, eval_C, eval_comp, eval_sub, eval_C, eval_X, ← Nat.cast_sub hw,
    eval_binomPoly_natCast_of_charZero, eval_binomPoly_natCast_of_charZero]

/-- Evaluation at `0`: `K_k(0; n, q) = C(n, k) * (q - 1) ^ k`. -/
theorem eval_krawtchoukPoly_zero (q : K) (n k : ℕ) :
    (krawtchoukPoly K q n k).eval 0 = (n.choose k : K) * (q - 1) ^ k := by
  have h := eval_krawtchoukPoly_natCast q (Nat.zero_le n) k
  rw [Nat.cast_zero] at h
  rw [h, Finset.sum_eq_single 0]
  · simp [mul_comm]
  · intro j _ hj
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0

/-- Pascal shift identity for Krawtchouk polynomials:
`K_{k + 1}(X; n + 1, q) = K_{k + 1}(X - 1; n, q) - K_k(X - 1; n, q)`. -/
theorem krawtchoukPoly_succ_sub (q : K) (n k : ℕ) :
    krawtchoukPoly K q (n + 1) (k + 1) =
      (krawtchoukPoly K q n (k + 1)).comp (X - 1) -
        (krawtchoukPoly K q n k).comp (X - 1) := by
  have hshift : (C (n : K) - X).comp (X - 1) = C (((n + 1 : ℕ) : K)) - X := by
    rw [sub_comp, C_comp, X_comp, Nat.cast_succ, map_add, map_one]
    ring
  have hcomp : ∀ r : ℕ, (krawtchoukPoly K q n r).comp (X - 1) =
      ∑ j ∈ Finset.range (r + 1), C ((-1 : K) ^ j * (q - 1) ^ (r - j)) *
        (binomPoly K j).comp (X - 1) *
        (binomPoly K (r - j)).comp (C (((n + 1 : ℕ) : K)) - X) := fun r => by
    unfold krawtchoukPoly
    rw [sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comp, mul_comp, C_comp, comp_assoc, hshift]
  have hpascal : ∀ j : ℕ,
      binomPoly K (j + 1) =
        (binomPoly K (j + 1)).comp (X - 1) + (binomPoly K j).comp (X - 1) := fun j => by
    have h := congrArg (fun p : K[X] => p.comp (X - 1)) (binomPoly_comp_add_one (K := K) j)
    have hcancel : (X + 1 : K[X]).comp (X - 1) = X := by
      rw [add_comp, X_comp, one_comp]
      ring
    rwa [comp_assoc, hcancel, comp_X, add_comp] at h
  rw [hcomp (k + 1), hcomp k, krawtchoukPoly]
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ']
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.succ_sub_succ_eq_sub, pow_succ (-1 : K) j]
    conv_lhs => rw [hpascal j]
    simp only [map_mul, map_neg, map_one]
    ring
  · simp

private theorem C_succ_mul_binomPoly (t : ℕ) :
    C ((t : K) + 1) * binomPoly K (t + 1) = (X - C (t : K)) * binomPoly K t := by
  have h := eq_sub_of_add_eq (X_mul_binomPoly (K := K) t).symm
  rw [h, sub_mul]

private theorem C_succ_mul_binomPoly_comp (p : K[X]) (t : ℕ) :
    C ((t : K) + 1) * (binomPoly K (t + 1)).comp p =
      (p - C (t : K)) * (binomPoly K t).comp p := by
  have h := congrArg (fun f : K[X] => f.comp p) (C_succ_mul_binomPoly (K := K) t)
  simpa only [mul_comp, sub_comp, C_comp, X_comp] using h

private theorem krawtchoukPoly_shift_sums (q : K) (n m : ℕ) :
    let u : ℕ → K[X] := fun a => C ((-1 : K) ^ a) * binomPoly K a
    let v : ℕ → K[X] := fun b => C ((q - 1) ^ b) * (binomPoly K b).comp (C (n : K) - X)
    let S : ℕ → K[X] := fun d => ∑ r ∈ Finset.range (d + 1), C (r : K) * u r * v (d - r)
    let T : ℕ → K[X] := fun d =>
      ∑ r ∈ Finset.range (d + 1), u r * (C (((d - r : ℕ) : K)) * v (d - r))
    S m + T m = C (m : K) * krawtchoukPoly K q n m ∧
    S (m + 1) = S m - X * krawtchoukPoly K q n m ∧
    T (m + 1) = C (q - 1) * ((C (n : K) - X) * krawtchoukPoly K q n m - T m) := by
  intro u v S T
  have hK : krawtchoukPoly K q n m = ∑ r ∈ Finset.range (m + 1), u r * v (m - r) := by
    unfold krawtchoukPoly
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [u, v]
    rw [map_mul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [S, T]
    rw [← Finset.sum_add_distrib, hK, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Nat.cast_sub hrm, map_sub]
    ring
  · dsimp only [S]
    rw [Finset.sum_range_succ', hK, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp only [Nat.cast_zero, map_zero, zero_mul, add_zero, Nat.succ_sub_succ_eq_sub]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hu : C (((r + 1 : ℕ) : K)) * u (r + 1) = (C (r : K) - X) * u r := by
      dsimp only [u]
      rw [Nat.cast_succ, pow_succ, map_mul, map_neg, map_one]
      calc C ((r : K) + 1) * (C ((-1 : K) ^ r) * -1 * binomPoly K (r + 1))
          = -C ((-1 : K) ^ r) * (C ((r : K) + 1) * binomPoly K (r + 1)) := by ring
        _ = -C ((-1 : K) ^ r) * ((X - C (r : K)) * binomPoly K r) := by rw [C_succ_mul_binomPoly]
        _ = (C (r : K) - X) * (C ((-1 : K) ^ r) * binomPoly K r) := by ring
    rw [hu]
    ring
  · dsimp only [T]
    rw [Finset.sum_range_succ, hK, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    simp only [Nat.sub_self, Nat.cast_zero, map_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [show m + 1 - r = (m - r) + 1 by omega]
    have hv : C (((m - r + 1 : ℕ) : K)) * v (m - r + 1) =
        C (q - 1) * ((C (n : K) - X) - C (((m - r : ℕ) : K))) * v (m - r) := by
      dsimp only [v]
      rw [Nat.cast_succ, pow_succ, map_mul]
      calc C (((m - r : ℕ) : K) + 1) *
              (C ((q - 1) ^ (m - r)) * C (q - 1) * (binomPoly K (m - r + 1)).comp (C (n : K) - X))
          = C (q - 1) * C ((q - 1) ^ (m - r)) *
              (C (((m - r : ℕ) : K) + 1) * (binomPoly K (m - r + 1)).comp (C (n : K) - X)) := by
            ring
        _ = C (q - 1) * C ((q - 1) ^ (m - r)) *
              (((C (n : K) - X) - C (((m - r : ℕ) : K))) *
                (binomPoly K (m - r)).comp (C (n : K) - X)) := by
            rw [C_succ_mul_binomPoly_comp]
        _ = _ := by ring
    rw [hv]
    ring

/-- Three-term recurrence for `q`-ary Krawtchouk polynomials, valid for all `n, k : ℕ` (including
`k > n`):
`(k + 2) K_{k + 2} = ((n - (k + 1))(q - 1) + (k + 1) - q X) K_{k + 1} - (q - 1)(n - k) K_k`. -/
theorem krawtchoukPoly_three_term (q : K) (n k : ℕ) :
    C ((k : K) + 2) * krawtchoukPoly K q n (k + 2) =
      (C (((n : K) - ((k : K) + 1)) * (q - 1) + ((k : K) + 1)) - C q * X) *
        krawtchoukPoly K q n (k + 1) -
      C ((q - 1) * ((n : K) - (k : K))) * krawtchoukPoly K q n k := by
  obtain ⟨hST0, hS0, hT0⟩ := krawtchoukPoly_shift_sums q n k
  obtain ⟨hST1, hS1, hT1⟩ := krawtchoukPoly_shift_sums q n (k + 1)
  obtain ⟨hST2, -, -⟩ := krawtchoukPoly_shift_sums q n (k + 2)
  dsimp only at hST0 hS0 hT0 hST1 hS1 hT1 hST2
  set S0 := ∑ r ∈ Finset.range (k + 1),
    C (r : K) * (C ((-1 : K) ^ r) * binomPoly K r) *
      (C ((q - 1) ^ (k - r)) * (binomPoly K (k - r)).comp (C (n : K) - X))
  set T0 := ∑ r ∈ Finset.range (k + 1),
    (C ((-1 : K) ^ r) * binomPoly K r) *
      (C (((k - r : ℕ) : K)) *
        (C ((q - 1) ^ (k - r)) * (binomPoly K (k - r)).comp (C (n : K) - X)))
  set S1 := ∑ r ∈ Finset.range (k + 1 + 1),
    C (r : K) * (C ((-1 : K) ^ r) * binomPoly K r) *
      (C ((q - 1) ^ (k + 1 - r)) * (binomPoly K (k + 1 - r)).comp (C (n : K) - X))
  set T1 := ∑ r ∈ Finset.range (k + 1 + 1),
    (C ((-1 : K) ^ r) * binomPoly K r) *
      (C (((k + 1 - r : ℕ) : K)) *
        (C ((q - 1) ^ (k + 1 - r)) * (binomPoly K (k + 1 - r)).comp (C (n : K) - X)))
  have hdiff : T1 - C (q - 1) * S1 =
      C ((q - 1) * ((n : K) - (k : K))) * krawtchoukPoly K q n k := by
    rw [hT0, hS0]
    calc C (q - 1) * ((C (n : K) - X) * krawtchoukPoly K q n k - T0) -
            C (q - 1) * (S0 - X * krawtchoukPoly K q n k)
        = C (q - 1) * (C (n : K) * krawtchoukPoly K q n k - (S0 + T0)) := by ring
      _ = C ((q - 1) * ((n : K) - (k : K))) * krawtchoukPoly K q n k := by
          simp only [hST0, map_mul, map_sub]
          ring
  have hc2 : C (((k + 2 : ℕ) : K)) = C ((k : K) + 2) := by
    congr 1
    push_cast
    ring
  rw [← hc2, ← hST2, hS1, hT1]
  have hcomb :
      S1 - X * krawtchoukPoly K q n (k + 1) +
        C (q - 1) * ((C (n : K) - X) * krawtchoukPoly K q n (k + 1) - T1) =
      (C (q - 1) * C (n : K) - C q * X) * krawtchoukPoly K q n (k + 1) +
        (1 - C (q - 1)) * (S1 + T1) - (T1 - C (q - 1) * S1) := by
    simp only [map_sub, map_one]
    ring
  rw [hcomb, hST1, hdiff]
  simp only [Nat.cast_add, Nat.cast_one, map_add, map_sub, map_mul, map_one]
  ring

private theorem coeff_krawtchoukPoly_genfun (q : K) {n w : ℕ} (hw : w ≤ n) (k : ℕ) :
    ((1 + C (q - 1) * X) ^ (n - w) * (1 - X) ^ w).coeff k =
      (krawtchoukPoly K q n k).eval (w : K) := by
  have hsub : (1 - X : K[X]) = 1 + C (-1 : K) * X := by
    simp [sub_eq_add_neg]
  rw [mul_comm, hsub, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    eval_krawtchoukPoly_natCast q hw k]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_one_add_C_mul_X_pow, coeff_one_add_C_mul_X_pow]
  ring

/-- Generating function for `q`-ary Krawtchouk polynomials evaluated at `w ≤ n`:
`∑_{k = 0}^n K_k(w; n, q) X^k = (1 + (q - 1) X)^{n - w} (1 - X)^w`. -/
theorem krawtchoukPoly_genfun (q : K) {n w : ℕ} (hw : w ≤ n) :
    ∑ k ∈ Finset.range (n + 1), C ((krawtchoukPoly K q n k).eval (w : K)) * X ^ k =
      (1 + C (q - 1) * X) ^ (n - w) * (1 - X) ^ w := by
  have hdeg : ((1 + C (q - 1) * X) ^ (n - w) * (1 - X) ^ w).natDegree < n + 1 := by
    have h1 : (1 + C (q - 1) * X : K[X]).natDegree ≤ 1 := by compute_degree
    have h2 : (1 - X : K[X]).natDegree ≤ 1 := by compute_degree
    have hle : ((1 + C (q - 1) * X) ^ (n - w) * (1 - X) ^ w).natDegree ≤ (n - w) * 1 + w * 1 :=
      natDegree_mul_le.trans (Nat.add_le_add
        (natDegree_pow_le.trans (Nat.mul_le_mul_left _ h1))
        (natDegree_pow_le.trans (Nat.mul_le_mul_left _ h2)))
    omega
  conv_rhs => rw [as_sum_range_C_mul_X_pow' _ hdeg]
  exact Finset.sum_congr rfl fun k _ => by rw [coeff_krawtchoukPoly_genfun q hw k]

/-- Homogeneous bivariate generating function for `q`-ary Krawtchouk polynomials evaluated at
`w ≤ n`: `∑_{k = 0}^n K_k(w; n, q) a^{n - k} b^k = (a + (q - 1) b)^{n - w} (a - b)^w`. -/
theorem krawtchoukPoly_genfun_eval (q : K) {n w : ℕ} (hw : w ≤ n) (a b : K) :
    ∑ k ∈ Finset.range (n + 1),
        (krawtchoukPoly K q n k).eval (w : K) * a ^ (n - k) * b ^ k =
      (a + (q - 1) * b) ^ (n - w) * (a - b) ^ w := by
  by_cases ha : a = 0
  · subst ha
    rw [Finset.sum_eq_single n]
    · simp only [Nat.sub_self, pow_zero, mul_one, zero_add, zero_sub]
      rw [eval_krawtchoukPoly_natCast q hw n, Finset.sum_eq_single w]
      · simp only [Nat.choose_self, Nat.cast_one, mul_one, mul_pow, neg_eq_neg_one_mul b]
        rw [show b ^ n = b ^ (n - w) * b ^ w by rw [← pow_add, Nat.sub_add_cancel hw]]
        ring
      · intro j hj hjw
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rcases lt_or_gt_of_ne hjw with hlt | hgt
        · rw [Nat.choose_eq_zero_of_lt (show n - w < n - j by omega)]
          simp
        · rw [Nat.choose_eq_zero_of_lt hgt]
          simp
      · intro hwn
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hw)) hwn
    · intro k hk hkn
      have hpos : n - k ≠ 0 := by
        have := Finset.mem_range.mp hk
        omega
      simp [zero_pow hpos]
    · intro hn
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn
  · have h := congrArg (fun x : K => a ^ n * x)
      (congrArg (eval (b / a)) (krawtchoukPoly_genfun q hw))
    simp only [eval_finsetSum, eval_mul, eval_pow, eval_add, eval_sub, eval_C, eval_X,
      eval_one, Finset.mul_sum] at h
    calc ∑ k ∈ Finset.range (n + 1),
            (krawtchoukPoly K q n k).eval (w : K) * a ^ (n - k) * b ^ k
        = ∑ k ∈ Finset.range (n + 1),
            a ^ n * ((krawtchoukPoly K q n k).eval (w : K) * (b / a) ^ k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [show a ^ n = a ^ (n - k) * a ^ k by rw [← pow_add, Nat.sub_add_cancel hkn]]
          rw [show a ^ (n - k) * a ^ k * ((krawtchoukPoly K q n k).eval (w : K) * (b / a) ^ k) =
              (krawtchoukPoly K q n k).eval (w : K) * a ^ (n - k) * (a * (b / a)) ^ k by
            rw [mul_pow]
            ring]
          rw [mul_div_cancel₀ b ha]
      _ = a ^ n * ((1 + (q - 1) * (b / a)) ^ (n - w) * (1 - b / a) ^ w) := h
      _ = (a * (1 + (q - 1) * (b / a))) ^ (n - w) * (a * (1 - b / a)) ^ w := by
          rw [show a ^ n = a ^ (n - w) * a ^ w by rw [← pow_add, Nat.sub_add_cancel hw],
            mul_pow, mul_pow]
          ring
      _ = (a + (q - 1) * b) ^ (n - w) * (a - b) ^ w := by
          congr 2
          · rw [mul_add, mul_one, mul_left_comm, mul_div_cancel₀ b ha]
          · rw [mul_sub, mul_one, mul_div_cancel₀ b ha]

/-- Involution orthogonality for `q`-ary Krawtchouk polynomials: for all `j : ℕ` and `d ≤ n`,
`∑_{k = 0}^n K_j(k; n, q) K_k(d; n, q) = if j = d then q ^ n else 0`. -/
theorem krawtchoukPoly_orth (q : K) {n d : ℕ} (j : ℕ) (hd : d ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
        (krawtchoukPoly K q n j).eval (k : K) * (krawtchoukPoly K q n k).eval (d : K) =
      if j = d then q ^ n else 0 := by
  let A : K[X] := 1 + C (q - 1) * X
  let B : K[X] := 1 - X
  have hpoly : ∑ k ∈ Finset.range (n + 1),
        C ((krawtchoukPoly K q n k).eval (d : K)) * (A ^ (n - k) * B ^ k) =
      C (q ^ n) * X ^ d := by
    refine Polynomial.funext fun x => ?_
    simp only [A, B, eval_finsetSum, eval_mul, eval_pow, eval_add, eval_sub, eval_C, eval_X,
      eval_one, ← mul_assoc]
    rw [krawtchoukPoly_genfun_eval q hd (1 + (q - 1) * x) (1 - x)]
    rw [show 1 + (q - 1) * x + (q - 1) * (1 - x) = q by ring,
      show 1 + (q - 1) * x - (1 - x) = q * x by ring,
      mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hd]
  have hcoeff := congrArg (fun p : K[X] => p.coeff j) hpoly
  rw [finsetSum_coeff, coeff_C_mul_X_pow] at hcoeff
  rw [← hcoeff]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_C_mul, coeff_krawtchoukPoly_genfun q hkn j, mul_comm]

/-- Subset-intersection sum formula: for any finite type `ι`, subset `T : Finset ι`, and `k : ℕ`,
`∑_{S ∈ powersetCard k univ} (-1)^{|T ∩ S|} (q - 1)^{k - |T ∩ S|} = K_k(|T|; |ι|, q)`. -/
theorem sum_powersetCard_eq_eval_krawtchoukPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : K) (T : Finset ι) (k : ℕ) :
    ∑ S ∈ (Finset.univ : Finset ι).powersetCard k,
        (-1 : K) ^ (T ∩ S).card * (q - 1) ^ (k - (T ∩ S).card) =
      (krawtchoukPoly K q (Fintype.card ι) k).eval (T.card : K) := by
  let f : ι → K := fun i => if i ∈ T then -1 else q - 1
  have hprod : (∏ i : ι, (1 + C (f i) * X)) =
      (1 + C (q - 1) * X) ^ (Fintype.card ι - T.card) * (1 - X) ^ T.card := by
    rw [← Finset.prod_sdiff (Finset.subset_univ T)]
    congr 1
    · calc ∏ i ∈ Finset.univ \ T, (1 + C (f i) * X)
          = ∏ _i ∈ Finset.univ \ T, (1 + C (q - 1) * X) :=
            Finset.prod_congr rfl fun i hi => by
              simp only [f, (Finset.mem_sdiff.mp hi).2, ↓reduceIte]
        _ = (1 + C (q - 1) * X) ^ (Fintype.card ι - T.card) := by
            rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ T),
              Finset.card_univ]
    · calc ∏ i ∈ T, (1 + C (f i) * X)
          = ∏ _i ∈ T, (1 - X : K[X]) :=
            Finset.prod_congr rfl fun i hi => by
              simp [f, hi, sub_eq_add_neg]
        _ = (1 - X) ^ T.card := Finset.prod_const _
  rw [← coeff_krawtchoukPoly_genfun q (Finset.card_le_univ T) k, ← hprod, Finset.prod_one_add,
    finsetSum_coeff]
  have hterm : ∀ S ∈ (Finset.univ : Finset ι).powerset,
      (∏ i ∈ S, (C (f i) * X)).coeff k = if S.card = k then ∏ i ∈ S, f i else 0 := fun S _ => by
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const, coeff_C_mul_X_pow]
    by_cases h : S.card = k
    · simp [h]
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
    show (Finset.univ : Finset ι).powerset.filter (fun S => S.card = k) =
        (Finset.univ : Finset ι).powersetCard k by
      ext S
      simp [Finset.mem_powersetCard]]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSk : S.card = k := (Finset.mem_powersetCard.mp hS).2
  simp only [f]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : S.filter (· ∈ T) = T ∩ S := by
    ext i
    simp [and_comm]
  have h2 : (S.filter (· ∉ T)).card = k - (T ∩ S).card := by
    have hs := Finset.card_filter_add_card_filter_not (s := S) (p := (· ∈ T))
    rw [h1, hSk] at hs
    omega
  rw [h1, h2]

/-- For `q ≠ 0`, every polynomial `f : K[X]` of degree at most `d` expands as a `K`-linear
combination of `krawtchoukPoly K q n 0, …, krawtchoukPoly K q n d`. -/
theorem exists_coeffs_eq_sum_krawtchoukPoly {q : K} (hq : q ≠ 0) (n : ℕ) :
    ∀ (d : ℕ) (f : K[X]), f.natDegree ≤ d →
      ∃ c : ℕ → K, f = ∑ j ∈ Finset.range (d + 1), C (c j) * krawtchoukPoly K q n j
  | 0, f, hf => by
    refine ⟨fun _ => f.coeff 0, ?_⟩
    rw [Finset.sum_range_one, krawtchoukPoly_zero, mul_one]
    exact eq_C_of_natDegree_le_zero hf
  | d + 1, f, hf => by
    let lc : K := (krawtchoukPoly K q n (d + 1)).coeff (d + 1)
    have hlc : lc ≠ 0 := by
      dsimp only [lc]
      rw [coeff_krawtchoukPoly_self]
      exact div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hq))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    let a : K := f.coeff (d + 1) / lc
    let g : K[X] := f - C a * krawtchoukPoly K q n (d + 1)
    have hg : g.natDegree ≤ d := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun r hr => ?_
      simp only [g, coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with rfl | hgt
      · simp only [a, lc, div_mul_cancel₀ _ hlc, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (hf.trans_lt hgt),
          coeff_eq_zero_of_natDegree_lt
            ((natDegree_krawtchoukPoly_le q n (d + 1)).trans_lt hgt),
          mul_zero, sub_zero]
    obtain ⟨c', hc'⟩ := exists_coeffs_eq_sum_krawtchoukPoly hq n d g hg
    refine ⟨fun j => if j = d + 1 then a else c' j, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte]
    have hsum : ∑ j ∈ Finset.range (d + 1),
        C (if j = d + 1 then a else c' j) * krawtchoukPoly K q n j = g := by
      rw [hc']
      exact Finset.sum_congr rfl fun j hj => by
        simp only [(Finset.mem_range.mp hj).ne, ↓reduceIte]
    rw [hsum]
    exact (sub_add_cancel _ _).symm

end CharZero

/-- Concrete `ℚ`-valued check verifying exact quadratic Krawtchouk polynomials
`K_2(X; 2, 2) = 2 X^2 - 4 X + 1` and `K_2(X; 2, 3) = (9/2) X^2 - (21/2) X + 4`
(with fractional leading coefficient `(-3)^2 / 2! = 9/2`) and evaluations at `0, 1`. -/
private example :
    krawtchoukPoly ℚ 2 2 2 = C 2 * X ^ 2 - C 4 * X + 1 ∧
      (krawtchoukPoly ℚ 2 2 2).eval 1 = -1 ∧
      krawtchoukPoly ℚ 3 2 2 = C (9 / 2 : ℚ) * X ^ 2 - C (21 / 2 : ℚ) * X + C 4 ∧
      (krawtchoukPoly ℚ 3 2 2).eval 0 = 4 ∧
      (krawtchoukPoly ℚ 3 2 2).eval 1 = -2 := by
  have heval : ∀ (q x : ℚ),
      (krawtchoukPoly ℚ q 2 2).eval x =
        (q - 1) ^ 2 * ((2 - x) * (1 - x) / 2) - (q - 1) * x * (2 - x) + x * (x - 1) / 2 := by
    intro q x
    simp only [krawtchoukPoly, binomPoly, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.sub_self, Nat.sub_zero, descPochhammer_succ_right, descPochhammer_zero, Nat.factorial,
      eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_one, eval_comp, zero_add,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, inv_one, mul_one, one_mul,
      sub_zero]
    ring
  have h2 : krawtchoukPoly ℚ 2 2 2 = C 2 * X ^ 2 - C 4 * X + 1 := by
    refine Polynomial.funext fun x => ?_
    rw [heval]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
    ring
  have h3 : krawtchoukPoly ℚ 3 2 2 = C (9 / 2 : ℚ) * X ^ 2 - C (21 / 2 : ℚ) * X + C 4 := by
    refine Polynomial.funext fun x => ?_
    rw [heval]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
    ring
  refine ⟨h2, ?_, h3, ?_, ?_⟩
  · rw [h2]; norm_num [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
  · rw [h3]; norm_num [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  · rw [h3]; norm_num [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]

end Polynomial
