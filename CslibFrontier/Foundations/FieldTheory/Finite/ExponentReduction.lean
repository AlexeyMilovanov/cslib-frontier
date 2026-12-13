/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.FieldTheory.Finite.Basic

/-!
# Finite-field exponent reduction modulo `a ^ q = a`

Defines coordinate-wise exponent reduction `redExp q n` modulo `Fintype.card K - 1` (`0` maps to
`0`, positive `n` maps to `(n - 1) % (q - 1) + 1 ∈ [1, q - 1]`) and lifts it to multivariate
polynomials `reducePolyExponents q P`, preserving pointwise evaluation over any finite field `K`
while bounding each variable degree by `q - 1` and preserving total degree bounds.

## Main definitions

* `Cslib.FieldTheory.Finite.redExp`: reduced exponent in `{0, …, q - 1}` preserving nonzero
  residues modulo `q - 1`.
* `Cslib.FieldTheory.Finite.reducePolyExponents`: coordinate-wise exponent reduction on
  `MvPolynomial σ R`.

## Main results

* `Cslib.FieldTheory.Finite.pow_redExp_eq`: `a ^ redExp (Fintype.card K) n = a ^ n` for `a : K`.
* `Cslib.FieldTheory.Finite.eval_reducePolyExponents`: `reducePolyExponents (Fintype.card K) P`
  agrees with `P` on all embedded `K`-points.
* `Cslib.FieldTheory.Finite.totalDegree_reducePolyExponents_le`:
  `(reducePolyExponents q P).totalDegree ≤ P.totalDegree`.
* `Cslib.FieldTheory.Finite.degreeOf_reducePolyExponents_le`:
  `(reducePolyExponents q P).degreeOf i ≤ q - 1` for `1 < q`.
-/

assert_not_exists Real

public section

namespace Cslib.FieldTheory.Finite

open Finset MvPolynomial

/-- Reduced exponent modulo `a ^ q = a` on a finite field of cardinality `q`. -/
@[expose] def redExp (q n : ℕ) : ℕ :=
  if n = 0 then 0 else (n - 1) % (q - 1) + 1

/-- Zero reduces to zero under `redExp`. -/
@[simp] theorem redExp_zero (q : ℕ) : redExp q 0 = 0 := rfl

/-- For `1 < q`, every reduced exponent is at most `q - 1`. -/
theorem redExp_le {q n : ℕ} (hq : 1 < q) : redExp q n ≤ q - 1 := by
  by_cases hn : n = 0
  · simp [redExp, hn]
  · simp only [redExp, hn, ↓reduceIte]
    have hlt := Nat.mod_lt (n - 1) (show 0 < q - 1 by omega)
    omega

/-- Exponent reduction never increases an exponent. -/
theorem redExp_le_self (q n : ℕ) : redExp q n ≤ n := by
  by_cases hn : n = 0
  · simp [redExp, hn]
  · simp only [redExp, hn, ↓reduceIte]
    have hmod := Nat.mod_le (n - 1) (q - 1)
    omega

/-- `redExp q c` agrees with `c` modulo `q - 1`. -/
theorem redExp_mod_eq {q : ℕ} (c : ℕ) : redExp q c % (q - 1) = c % (q - 1) := by
  unfold redExp
  split_ifs with hc
  · subst hc
    simp
  · have hdiv := Nat.mod_add_div (c - 1) (q - 1)
    have hc_eq : c = ((c - 1) % (q - 1) + 1) + (q - 1) * ((c - 1) / (q - 1)) := by omega
    conv_rhs => rw [hc_eq]
    rw [Nat.add_mul_mod_self_left]

/-- Characterization of `redExp q c` as the unique representative in `{1, …, q - 1}` congruent to
`c` modulo `q - 1` when `1 ≤ c`. -/
theorem redExp_eq_of_le_of_mod_eq {q r c : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ q - 1) (hc : 1 ≤ c)
    (hmod : c % (q - 1) = r % (q - 1)) : redExp q c = r := by
  unfold redExp
  rw [ite_eq_right (by omega : c ≠ 0)]
  have hdiv_c := Nat.mod_add_div (c - 1) (q - 1)
  have hrem_lt : (c - 1) % (q - 1) < q - 1 := Nat.mod_lt _ (by omega)
  have hc1 : c = ((c - 1) % (q - 1) + 1) + (q - 1) * ((c - 1) / (q - 1)) := by omega
  by_cases hrm_eq : r = q - 1
  · rw [hrm_eq, Nat.mod_self] at hmod
    have hmod2 : ((c - 1) % (q - 1) + 1) % (q - 1) = 0 := by
      conv_lhs at hmod => rw [hc1]
      rwa [Nat.add_mul_mod_self_left] at hmod
    have hle : (c - 1) % (q - 1) + 1 ≤ q - 1 := by omega
    rcases eq_or_lt_of_le hle with heq | hlt
    · omega
    · rw [Nat.mod_eq_of_lt hlt] at hmod2
      omega
  · have hr_lt : r < q - 1 := by omega
    rw [Nat.mod_eq_of_lt hr_lt] at hmod
    conv_lhs at hmod => rw [hc1]
    rw [Nat.add_mul_mod_self_left] at hmod
    by_cases htop : (c - 1) % (q - 1) + 1 = q - 1
    · rw [htop, Nat.mod_self] at hmod
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hmod
      exact hmod

/-- Over any finite field `K`, reducing exponents by `redExp (Fintype.card K)` preserves powers. -/
theorem pow_redExp_eq {K : Type*} [Field K] [Fintype K] (a : K) (n : ℕ) :
    a ^ redExp (Fintype.card K) n = a ^ n := by
  by_cases hn : n = 0
  · simp [redExp, hn]
  · simp only [redExp, hn, ↓reduceIte]
    by_cases ha : a = 0
    · subst ha
      rw [zero_pow (by omega), zero_pow hn]
    · have hq : 1 < Fintype.card K := Fintype.one_lt_card
      have hpow1 : a ^ (Fintype.card K - 1) = 1 := FiniteField.pow_card_sub_one_eq_one a ha
      have hdiv : n = (Fintype.card K - 1) * ((n - 1) / (Fintype.card K - 1)) +
          ((n - 1) % (Fintype.card K - 1) + 1) := by
        have := Nat.div_add_mod (n - 1) (Fintype.card K - 1)
        omega
      conv_rhs => rw [hdiv, pow_add, pow_mul, hpow1, one_pow, one_mul]

/-- Exponent-reduced polynomial obtained by replacing each coordinate exponent `e i` with
`redExp q (e i)`. -/
@[expose] noncomputable def reducePolyExponents {σ R : Type*} [CommRing R] (q : ℕ)
    (P : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ d ∈ P.support, monomial (Finsupp.mapRange (redExp q) (redExp_zero q) d) (P.coeff d)

/-- Reducing coordinate exponents modulo `|K| - 1` preserves polynomial evaluation on embedded
`K`-points. -/
theorem eval_reducePolyExponents {K : Type*} [Field K] [Fintype K]
    {L : Type*} [CommRing L] {σ : Type*} [Finite σ] (φ : K →+* L)
    (P : MvPolynomial σ L) (u : σ → K) :
    MvPolynomial.eval (fun a => φ (u a)) (reducePolyExponents (Fintype.card K) P) =
      MvPolynomial.eval (fun a => φ (u a)) P := by
  let _ := Fintype.ofFinite σ
  simp only [reducePolyExponents, map_sum, eval_monomial]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, eval_monomial]
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Finsupp.mapRange_apply, ← map_pow, ← map_pow, pow_redExp_eq]

/-- Coordinate-wise exponent reduction does not increase `totalDegree`. -/
theorem totalDegree_reducePolyExponents_le {σ R : Type*} [CommRing R] (q : ℕ)
    (P : MvPolynomial σ R) :
    (reducePolyExponents q P).totalDegree ≤ P.totalDegree := by
  total_degree [reducePolyExponents]
  rename_i m hm
  refine le_trans ?_ (MvPolynomial.le_totalDegree hm)
  rw [Finsupp.sum_of_support_subset _ Finsupp.support_mapRange _ (fun _ _ => rfl), Finsupp.sum]
  exact Finset.sum_le_sum fun v _ => by
    simpa only [id, Finsupp.mapRange_apply] using redExp_le_self q (m v)

/-- For `1 < q`, every coordinate degree of `reducePolyExponents q P` is at most `q - 1`. -/
theorem degreeOf_reducePolyExponents_le {σ R : Type*} [CommRing R]
    {q : ℕ} (hq : 1 < q) (P : MvPolynomial σ R) (i : σ) :
    (reducePolyExponents q P).degreeOf i ≤ q - 1 := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Finset.sup_le fun m' hm' => ?_
  rw [reducePolyExponents, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm'
  obtain ⟨m, _, hm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm'
  rw [MvPolynomial.coeff_monomial] at hm_ne
  split_ifs at hm_ne with heq
  · subst heq
    simpa only [Finsupp.mapRange_apply] using redExp_le hq
  · exact absurd rfl hm_ne

end Cslib.FieldTheory.Finite
