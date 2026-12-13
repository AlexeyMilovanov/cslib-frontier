/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import CslibFrontier.Foundations.FieldTheory.OreStickelbergerRabin.DiscriminantAndFactors
import CslibFrontier.Foundations.FieldTheory.OreStickelbergerRabin.NormalBasis
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Swan's Trinomial Discriminant Formula and Binary Trinomial `mod 8` Reductions

Pure-algebra (`assert_not_exists Real`, `assert_not_exists Complex`) formalization of R. G. Swan's
(1962, Theorem 2) exact all-`CommRing` trinomial discriminant formula for `X ^ n + a X ^ k + b`
(both general `d = Nat.gcd n k` and coprime `Nat.Coprime n k`), together with Swan's computable
boolean classifier `swanSquarefreeEvenFactors` and the modular-`2` / modular-`8` discriminant
evaluations for binary trinomials `X ^ n + X ^ k + 1` [Swan1962].

Cross-reference: `CslibFrontier.Foundations.FieldTheory.Finite.Trinomial` treats only the
cyclotomic family `X ^ (2 * 3 ^ t) + X ^ (3 ^ t) + 1`.

## Main definitions

* `Cslib.FieldTheory.OreStickelberger.swanSquarefreeEvenFactors`: computable zero-axiom boolean
  parity criterion for squarefree binary trinomials `X ^ n + X ^ k + 1 ∈ (ZMod 2)[X]` with
  `1 ≤ k < n` and `¬ (n % 2 = 0 ∧ k % 2 = 0)`.

## Main results

* `Cslib.FieldTheory.OreStickelberger.discr_trinomial_general`: Swan's (1962, Theorem 2) general
  `d = gcd(n, k)` discriminant formula for `X ^ n + C a * X ^ k + C b` over any commutative ring.
* `Cslib.FieldTheory.OreStickelberger.discr_trinomial`: coprime (`Nat.Coprime n k`) specialization.
* `Cslib.FieldTheory.OreStickelberger.swan_trinomial_squarefree_iff`: squarefreeness of
  `X ^ n + X ^ k + 1 ∈ (ZMod 2)[X]` iff `¬ (n % 2 = 0 ∧ k % 2 = 0)`.
* `Cslib.FieldTheory.OreStickelberger.swan_trinomial_even_n_mod8` and
  `Cslib.FieldTheory.OreStickelberger.swan_trinomial_odd_n_mod8`: exact `mod 8` evaluation of the
  integer-lift discriminant in the even-`n` and odd-`n` regimes, consumed by
  `OreStickelbergerRabin.StickelbergerSwan`.

## Implementation notes

`discr_trinomial_general` is proved over the universal ring `R₀ = MvPolynomial (Fin 2) ℤ` by
embedding into `FractionRing R₀` (a `CharZero` field), reducing `Res(f, X * f')` via Euclidean
resultant steps (`resultant_trinomial_mul_X_deriv` and `resultant_X_pow_sub_C`), and specializing
the resulting polynomial identity to any commutative ring `R`.

## References

* [R. G. Swan, *Factorization of polynomials over finite fields*][Swan1962], Section 2 (pp.
  1101–1103), Theorem 2, and Section 5 (p. 1105), Corollary 5.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.FieldTheory.OreStickelberger

universe u v

/-! ### 1. Elementary modular arithmetic, parity, and trinomial degree helpers -/

/-- Every odd integer has square congruent to `1` modulo `8`. -/
theorem odd_int_sq_mod_eight {x : ℤ} (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  have hq : x = 2 * (x / 2) + 1 := by omega
  have h4 : (2 * (x / 2) + 1) ^ 2 = 4 * ((x / 2) * (x / 2 + 1)) + 1 := by ring
  have hev : 2 ∣ (x / 2) * (x / 2 + 1) := by
    rcases Int.even_or_odd (x / 2) with ⟨t, ht⟩ | ⟨t, ht⟩
    · refine ⟨t * (t + t + 1), ?_⟩
      rw [ht]
      ring
    · refine ⟨(2 * t + 1) * (t + 1), ?_⟩
      rw [ht]
      ring
  obtain ⟨t, ht⟩ := hev
  rw [hq, h4, ht]
  omega

private theorem neg_one_pow_eq_of_mod_two_eq {K : Type*} [Ring K] {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : K) ^ a = (-1 : K) ^ b := by
  rcases Nat.even_or_odd b with hev | hodd
  · have ha : Even a := Nat.even_iff.mpr (h.trans (Nat.even_iff.mp hev))
    rw [ha.neg_one_pow, hev.neg_one_pow]
  · have ha : Odd a := Nat.odd_iff.mpr (h.trans (Nat.odd_iff.mp hodd))
    rw [ha.neg_one_pow, hodd.neg_one_pow]

private theorem int_pow_emod (a : ℤ) (m : ℕ) (b : ℤ) : a ^ m % b = (a % b) ^ m % b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, Int.mul_emod, ih, Int.mul_emod ((a % b) ^ m), Int.emod_emod]

private theorem odd_int_pow_mod_two {a : ℤ} (ha : a % 2 = 1) (m : ℕ) : a ^ m % 2 = 1 := by
  rw [int_pow_emod, ha, one_pow]
  decide

private theorem int_neg_one_pow_mod_two (m : ℕ) : ((-1 : ℤ) ^ m) % 2 = 1 := by
  rcases Nat.even_or_odd m with h | h
  · rw [h.neg_one_pow]
    decide
  · rw [h.neg_one_pow]
    decide

private theorem odd_int_pow_mod_eight {x : ℤ} (hx : x % 2 = 1) {m : ℕ} (hm : m % 2 = 1) :
    x ^ m % 8 = x % 8 := by
  have hsq : x ^ 2 % 8 = 1 := odd_int_sq_mod_eight hx
  have hpow : x ^ m = (x ^ 2) ^ (m / 2) * x := by
    rw [← pow_mul, ← pow_succ]
    congr 1
    omega
  have h1 : ((x ^ 2) ^ (m / 2)) % 8 = 1 := by
    rw [int_pow_emod, hsq, one_pow]
    decide
  rw [hpow, Int.mul_emod, h1, one_mul, Int.emod_emod]

/-- Bundled divisibility and coprimality properties of `d = gcd(n, k)` and the reduced exponents
`n₁ = n / d`, `k₁ = k / d` for `1 ≤ k < n`. -/
private structure GcdDivSpec (n k : ℕ) : Prop where
  gcd_pos : 1 ≤ Nat.gcd n k
  gcd_mul_div_left : Nat.gcd n k * (n / Nat.gcd n k) = n
  gcd_mul_div_right : Nat.gcd n k * (k / Nat.gcd n k) = k
  div_lt : k / Nat.gcd n k < n / Nat.gcd n k
  one_le_div_right : 1 ≤ k / Nat.gcd n k
  coprime_div : Nat.Coprime (n / Nat.gcd n k) (k / Nat.gcd n k)

private theorem gcd_div_props {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) : GcdDivSpec n k := by
  have hd_pos : 1 ≤ Nat.gcd n k := Nat.gcd_pos_of_pos_left k (by omega)
  have hdn : Nat.gcd n k * (n / Nat.gcd n k) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  have hdk : Nat.gcd n k * (k / Nat.gcd n k) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)
  have hlt : k / Nat.gcd n k < n / Nat.gcd n k :=
    (Nat.mul_lt_mul_left hd_pos).mp (by
      rw [hdn, hdk]
      exact hkn)
  exact
    { gcd_pos := hd_pos
      gcd_mul_div_left := hdn
      gcd_mul_div_right := hdk
      div_lt := hlt
      one_le_div_right := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right n k)) hd_pos
      coprime_div := Nat.coprime_div_gcd_div_gcd hd_pos }

/-- Every trinomial `X ^ n + C a * X ^ k + C b` with `k < n` is monic. -/
theorem trinomial_monic {R : Type u} [CommRing R] {n k : ℕ} (hkn : k < n) (a b : R) :
    ((Polynomial.X : Polynomial R) ^ n + Polynomial.C a * Polynomial.X ^ k +
      Polynomial.C b).Monic := by
  by_cases hnt : Nontrivial R
  · have hfeq : (Polynomial.X : Polynomial R) ^ n + Polynomial.C a * Polynomial.X ^ k +
        Polynomial.C b =
        Polynomial.X ^ n + (Polynomial.C a * Polynomial.X ^ k + Polynomial.C b) := by ring
    rw [hfeq]
    refine (Polynomial.monic_X_pow n).add_of_left ?_
    have h1 : (Polynomial.C a * (Polynomial.X : Polynomial R) ^ k).degree ≤ k := by
      refine (Polynomial.degree_mul_le _ _).trans ?_
      have hc : (Polynomial.C a).degree ≤ 0 := Polynomial.degree_C_le
      have hx : ((Polynomial.X : Polynomial R) ^ k).degree ≤ k := Polynomial.degree_X_pow_le k
      simpa using add_le_add hc hx
    have h2 : (Polynomial.C b : Polynomial R).degree ≤ k :=
      Polynomial.degree_C_le.trans (by exact_mod_cast (Nat.zero_le k))
    rw [Polynomial.degree_X_pow n]
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (lt_of_le_of_lt (max_le h1 h2) (by exact_mod_cast hkn))
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Subsingleton.elim _ _

/-- Over a nontrivial commutative ring, `X ^ n + C a * X ^ k + C b` with `k < n` has degree `n`. -/
theorem trinomial_natDegree {R : Type u} [CommRing R] [Nontrivial R] {n k : ℕ}
    (hkn : k < n) (a b : R) :
    ((Polynomial.X : Polynomial R) ^ n + Polynomial.C a * Polynomial.X ^ k +
      Polynomial.C b).natDegree = n := by
  have h1 : (Polynomial.C a * (Polynomial.X : Polynomial R) ^ k +
      Polynomial.C b).natDegree < n := by
    have ha : (Polynomial.C a * (Polynomial.X : Polynomial R) ^ k).natDegree ≤ k :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hb : (Polynomial.C b : Polynomial R).natDegree ≤ k := by simp
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (by omega)
  have hfeq : (Polynomial.X : Polynomial R) ^ n + Polynomial.C a * Polynomial.X ^ k +
      Polynomial.C b =
      Polynomial.X ^ n + (Polynomial.C a * Polynomial.X ^ k + Polynomial.C b) := by ring
  rw [hfeq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using h1),
    Polynomial.natDegree_X_pow]

private theorem trinomial_derivative {K : Type v} [CommRing K] (n k : ℕ) (A B : K) :
    ((Polynomial.X : Polynomial K) ^ n + Polynomial.C A * Polynomial.X ^ k +
        Polynomial.C B).derivative =
      Polynomial.C (n : K) * Polynomial.X ^ (n - 1) +
        Polynomial.C ((k : K) * A) * Polynomial.X ^ (k - 1) := by
  rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_X_pow,
    Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Polynomial.derivative_C, add_zero,
    map_mul]
  ring

/-! ### 2. Euclidean resultant recursion and Swan's trinomial discriminant formula -/

private theorem X_pow_sub_C_natDegree_le {K : Type v} [CommRing K] (q : ℕ) (b : K) :
    ((Polynomial.X : Polynomial K) ^ q - Polynomial.C b).natDegree ≤ q := by
  compute_degree!

private theorem X_pow_sub_C_coeff_self {K : Type v} [CommRing K] {q : ℕ} (hq : 1 ≤ q) (b : K) :
    ((Polynomial.X : Polynomial K) ^ q - Polynomial.C b).coeff q = 1 := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_C,
    ite_eq_right (by omega : q ≠ 0), sub_zero]

private theorem resultant_X_pow_sub_C_step {K : Type v} [Field K] {p q : ℕ} (hq : 1 ≤ q)
    (hqp : q < p) (a b : K) :
    Polynomial.resultant ((Polynomial.X : Polynomial K) ^ p - Polynomial.C a)
        (Polynomial.X ^ q - Polynomial.C b) p q =
      (-1 : K) ^ (q * q) *
        Polynomial.resultant (Polynomial.C b * Polynomial.X ^ (p - q) - Polynomial.C a)
          (Polynomial.X ^ q - Polynomial.C b) (p - q) q := by
  have hdecomp : (Polynomial.X : Polynomial K) ^ p - Polynomial.C a =
      (Polynomial.C b * Polynomial.X ^ (p - q) - Polynomial.C a) +
        (Polynomial.X ^ q - Polynomial.C b) * Polynomial.X ^ (p - q) := by
    have hp_eq : (Polynomial.X : Polynomial K) ^ p = Polynomial.X ^ q * Polynomial.X ^ (p - q) := by
      rw [← pow_add, Nat.add_sub_cancel' hqp.le]
    rw [hp_eq]
    ring
  have hxp_le : ((Polynomial.X : Polynomial K) ^ (p - q)).natDegree + q ≤ p := by
    rw [Polynomial.natDegree_X_pow]
    omega
  rw [hdecomp, Polynomial.resultant_add_mul_left _ _ _ _ _ hxp_le (X_pow_sub_C_natDegree_le q b)]
  have hsub_le : (Polynomial.C b * (Polynomial.X : Polynomial K) ^ (p - q) -
      Polynomial.C a).natDegree ≤ p - q :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have hdeg_eq : p = (p - q) + q := by omega
  conv_lhs =>
    arg 3
    rw [hdeg_eq]
  rw [Polynomial.resultant_add_left_deg _ _ _ _ _ hsub_le, X_pow_sub_C_coeff_self hq b, one_pow,
    mul_one]

private theorem resultant_C_mul_X_pow_sub_C {K : Type v} [Field K] {m n : ℕ} {w c : K}
    (hw0 : w ≠ 0) (g : Polynomial K) :
    Polynomial.resultant (Polynomial.C w * (Polynomial.X : Polynomial K) ^ m - Polynomial.C c) g m
        n =
      w ^ n * Polynomial.resultant (Polynomial.X ^ m - Polynomial.C (c / w)) g m n := by
  have hfac : Polynomial.C w * (Polynomial.X : Polynomial K) ^ m - Polynomial.C c =
      Polynomial.C w * (Polynomial.X ^ m - Polynomial.C (c / w)) := by
    rw [mul_sub, ← map_mul, mul_div_cancel₀ c hw0]
  rw [hfac, Polynomial.resultant_C_mul_left]

private theorem pow_mul_sub_div_pow_cancel {K : Type v} [Field K] {d a b : ℕ} (hab : a ≤ b)
    {w c : K} (hw0 : w ≠ 0) :
    w ^ (d * a) * ((-1 : K) ^ (b - a - 1) * ((c / w) ^ a - w ^ (b - a))) ^ d =
      ((-1 : K) ^ (b - a - 1) * (c ^ a - w ^ b)) ^ d := by
  rw [mul_comm d a, pow_mul, ← mul_pow]
  congr 1
  rw [div_pow]
  have hsub : w ^ a * (c ^ a / w ^ a - w ^ (b - a)) = c ^ a - w ^ b := by
    rw [mul_sub, mul_div_cancel₀ _ (pow_ne_zero a hw0), ← pow_add, Nat.add_sub_cancel' hab]
  calc w ^ a * ((-1 : K) ^ (b - a - 1) * (c ^ a / w ^ a - w ^ (b - a)))
      = (-1 : K) ^ (b - a - 1) * (w ^ a * (c ^ a / w ^ a - w ^ (b - a))) := by ring
    _ = (-1 : K) ^ (b - a - 1) * (c ^ a - w ^ b) := by rw [hsub]

private theorem neg_one_pow_resultant_lt_parity {K : Type v} [Field K] {n k : ℕ} (hn : 1 ≤ n)
    (hlt : n < k) :
    (-1 : K) ^ (n * k + n * n + (k / Nat.gcd n k - n / Nat.gcd n k) * Nat.gcd n k) =
      (-1 : K) ^ ((n / Nat.gcd n k - 1) * Nat.gcd n k) := by
  set d := Nat.gcd n k
  set n₁ := n / d
  set k₁ := k / d
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left k (by omega)
  have hdn : d * n₁ = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  have hdk : d * k₁ = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)
  have hcop : Nat.Coprime n₁ k₁ := Nat.coprime_div_gcd_div_gcd hd_pos
  have hkgt : n₁ < k₁ := (Nat.mul_lt_mul_left hd_pos).mp (by
    rw [hdn, hdk]
    exact hlt)
  have hn₁_pos : 1 ≤ n₁ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left n k)) hd_pos
  -- Reduce to matching exponents modulo `2`.
  refine neg_one_pow_eq_of_mod_two_eq ?_
  have h1 : n * k + n * n = d * d * (n₁ * k₁ + n₁ * n₁) := by
    rw [← hdn, ← hdk]
    ring
  rw [h1, mul_comm (k₁ - n₁) d]
  rcases Nat.even_or_odd d with ⟨t, hdeq⟩ | ⟨t, hdeq⟩
  · rw [hdeq]
    have hL : ((t + t) * (t + t) * (n₁ * k₁ + n₁ * n₁) + (t + t) * (k₁ - n₁)) % 2 = 0 := by
      have : (t + t) * (t + t) * (n₁ * k₁ + n₁ * n₁) + (t + t) * (k₁ - n₁) =
          2 * (t * (t + t) * (n₁ * k₁ + n₁ * n₁) + t * (k₁ - n₁)) := by ring
      rw [this]
      omega
    have hR : ((n₁ - 1) * (t + t)) % 2 = 0 := by
      have : (n₁ - 1) * (t + t) = 2 * ((n₁ - 1) * t) := by ring
      rw [this]
      omega
    omega
  · rw [hdeq]
    have hnotboth : ¬ (n₁ % 2 = 0 ∧ k₁ % 2 = 0) := fun ⟨h1, h2⟩ => by
      have : 2 ∣ Nat.gcd n₁ k₁ := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h1)
        (Nat.dvd_of_mod_eq_zero h2)
      rw [hcop.gcd_eq_one] at this
      omega
    have hodd_d : (2 * t + 1) % 2 = 1 := by omega
    have hmod1 : (n₁ * k₁ + n₁ * n₁ + (k₁ - n₁)) % 2 = (n₁ - 1) % 2 := by
      rcases Nat.mod_two_eq_zero_or_one n₁ with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one k₁ with hb | hb
      · exact absurd ⟨ha, hb⟩ hnotboth
      · have hmul : (n₁ * k₁) % 2 = 0 := by
          rw [Nat.mul_mod, ha]
          simp
        have hsq : (n₁ * n₁) % 2 = 0 := by rw [Nat.mul_mod, ha]
        omega
      · have hmul : (n₁ * k₁) % 2 = 0 := by
          rw [Nat.mul_mod, hb]
          simp
        have hsq : (n₁ * n₁) % 2 = 1 := by rw [Nat.mul_mod, ha]
        omega
      · have hmul : (n₁ * k₁) % 2 = 1 := by rw [Nat.mul_mod, ha, hb]
        have hsq : (n₁ * n₁) % 2 = 1 := by rw [Nat.mul_mod, ha]
        omega
    have hA : ((2 * t + 1) * (2 * t + 1) * (n₁ * k₁ + n₁ * n₁) +
        (2 * t + 1) * (k₁ - n₁)) % 2 = (n₁ * k₁ + n₁ * n₁ + (k₁ - n₁)) % 2 := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod (2 * t + 1) (2 * t + 1), hodd_d,
        Nat.mul_mod (2 * t + 1) (k₁ - n₁), hodd_d]
      simp
    have hB : ((n₁ - 1) * (2 * t + 1)) % 2 = (n₁ - 1) % 2 := by
      rw [Nat.mul_mod, hodd_d]
      simp
    rw [hA, hB, hmod1]

private theorem resultant_X_pow_sub_C_lt_zero {K : Type v} [Field K] {n k : ℕ} (hn : 1 ≤ n)
    (hlt : n < k) (c : K) :
    (-1 : K) ^ (n * k) * ((-1 : K) ^ (n * n) *
      Polynomial.resultant (Polynomial.C (0 : K) * Polynomial.X ^ (k - n) - Polynomial.C c)
        (Polynomial.X ^ n - Polynomial.C 0) (k - n) n) =
      ((-1 : K) ^ (n / Nat.gcd n k - 1) * ((0 : K) ^ (k / Nat.gcd n k) - c ^ (n / Nat.gcd n k))) ^
        Nat.gcd n k := by
  set d := Nat.gcd n k
  set n₁ := n / d
  set k₁ := k / d
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left k (by omega)
  have hdn : d * n₁ = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  have hn₁_pos : 1 ≤ n₁ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left n k)) hd_pos
  have hk₁_pos : 1 ≤ k₁ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right n k)) hd_pos
  have hleft : Polynomial.C (0 : K) * (Polynomial.X : Polynomial K) ^ (k - n) - Polynomial.C c =
      Polynomial.C (-c) := by
    rw [map_zero, zero_mul, zero_sub, ← map_neg]
  rw [hleft, Polynomial.resultant_C_left, X_pow_sub_C_coeff_self hn 0, one_pow, mul_one,
    zero_pow (by omega : k₁ ≠ 0), zero_sub, neg_eq_neg_one_mul c, mul_pow]
  have hsign_eq : (-1 : K) ^ (n * k) *
      ((-1 : K) ^ (n * n) * ((-1 : K) ^ ((k - n) * n) * (-1 : K) ^ n)) =
      ((-1 : K) ^ n₁) ^ d := by
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, mul_comm n₁ d, hdn]
    refine neg_one_pow_eq_of_mod_two_eq ?_
    have h0 : n * k + (n * n + ((k - n) * n + n)) = n * k + (n * n + (k - n) * n) + n := by omega
    have h1 : n * n + (k - n) * n = n * k := by
      rw [← add_mul, Nat.add_sub_cancel' hlt.le, mul_comm]
    rw [h0, h1]
    omega
  have hneg_pow : -((-1 : K) ^ (n₁ - 1)) = (-1 : K) ^ n₁ := by
    rw [neg_eq_neg_one_mul, ← pow_succ', Nat.sub_add_cancel hn₁_pos]
  have hrhs : ((-1 : K) ^ (n₁ - 1) * -c ^ n₁) ^ d = ((-1 : K) ^ n₁) ^ d * c ^ n := by
    rw [mul_neg, ← neg_mul, hneg_pow, mul_pow]
    congr 1
    rw [← pow_mul, mul_comm n₁ d, hdn]
  rw [hrhs, ← hsign_eq]
  ring

private theorem resultant_X_pow_sub_C {K : Type v} [Field K] :
    ∀ (s n k : ℕ), n + k ≤ s → 1 ≤ n → 1 ≤ k → ∀ (w c : K), c ≠ 0 →
      Polynomial.resultant
          ((Polynomial.X : Polynomial K) ^ n - Polynomial.C w)
          ((Polynomial.X : Polynomial K) ^ k - Polynomial.C c) n k =
        ((-1 : K) ^ (n / Nat.gcd n k - 1) *
          (w ^ (k / Nat.gcd n k) - c ^ (n / Nat.gcd n k))) ^ Nat.gcd n k := by
  intro s
  induction s with
  | zero =>
    intro n k hle hn _
    omega
  | succ s ih =>
    intro n k hle hn hk w c hc0
    set d := Nat.gcd n k
    set n₁ := n / d
    set k₁ := k / d
    have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left k (by omega)
    have hdn : d * n₁ = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
    have hdk : d * k₁ = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)
    rcases lt_trichotomy n k with hlt | rfl | hgt
    · -- Case 1: `n < k`; swap via `resultant_comm` and reduce `k ↦ k - n`.
      rw [Polynomial.resultant_comm, resultant_X_pow_sub_C_step hn hlt c w]
      by_cases hw0 : w = 0
      · subst hw0
        exact resultant_X_pow_sub_C_lt_zero hn hlt c
      · rw [resultant_C_mul_X_pow_sub_C hw0]
        have hih := ih (k - n) n (by omega) (by omega) hn (c / w) w hw0
        have hgcd_eq : Nat.gcd (k - n) n = d := by
          rw [Nat.gcd_comm, Nat.gcd_sub_self_right hlt.le]
        have hkn_mul : k - n = d * (k₁ - n₁) := by
          rw [Nat.mul_sub, hdk, hdn]
        have hk₁'_eq : (k - n) / d = k₁ - n₁ := by
          rw [hkn_mul, Nat.mul_div_cancel_left _ hd_pos]
        rw [hgcd_eq, hk₁'_eq] at hih
        have hkgt : n₁ < k₁ := (Nat.mul_lt_mul_left hd_pos).mp (by
          rw [hdn, hdk]
          exact hlt)
        have hpow_w : w ^ n * ((-1 : K) ^ (k₁ - n₁ - 1) * ((c / w) ^ n₁ - w ^ (k₁ - n₁))) ^ d =
            ((-1 : K) ^ (k₁ - n₁ - 1) * (c ^ n₁ - w ^ k₁)) ^ d :=
          hdn ▸ pow_mul_sub_div_pow_cancel hkgt.le hw0
        have hswap_neg : (-1 : K) ^ (k₁ - n₁ - 1) * (c ^ n₁ - w ^ k₁) =
            (-1 : K) ^ (k₁ - n₁) * (w ^ k₁ - c ^ n₁) := by
          have hsucc : k₁ - n₁ = (k₁ - n₁ - 1) + 1 := by omega
          have h1 : (-1 : K) ^ (k₁ - n₁) = -((-1 : K) ^ (k₁ - n₁ - 1)) := by
            conv_lhs => rw [hsucc]
            rw [pow_succ]
            ring
          rw [h1]
          ring
        rw [hih, hpow_w, ← mul_assoc, ← pow_add, hswap_neg, mul_pow, mul_pow, ← mul_assoc,
          ← pow_mul, ← pow_add, ← pow_mul, neg_one_pow_resultant_lt_parity hn hlt]
    · -- Case 2: `n = k`; subtract the two polynomials directly.
      have hd_eq : d = n := Nat.gcd_self n
      have hn₁_eq : n₁ = 1 := by
        dsimp only [n₁]
        rw [hd_eq, Nat.div_self (by omega)]
      have hk₁_eq : k₁ = 1 := hn₁_eq
      have hdecomp : (Polynomial.X : Polynomial K) ^ n - Polynomial.C w =
          Polynomial.C (c - w) + (Polynomial.X ^ n - Polynomial.C c) * 1 := by
        rw [mul_one, map_sub]
        ring
      rw [hdecomp, Polynomial.resultant_add_mul_left _ _ _ _ _ (by simp)
          (X_pow_sub_C_natDegree_le n c), Polynomial.resultant_C_left,
        X_pow_sub_C_coeff_self hn c, one_pow, mul_one, hd_eq, hn₁_eq, hk₁_eq]
      simp only [Nat.sub_self, pow_zero, one_mul, pow_one]
      have hpar : (-1 : K) ^ (n * n) = (-1 : K) ^ n :=
        neg_one_pow_eq_of_mod_two_eq (by
          rw [Nat.mul_mod]
          rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h])
      rw [hpar, ← mul_pow]
      congr 1
      ring
    · -- Case 3: `k < n`; reduce `n ↦ n - k` directly.
      rw [resultant_X_pow_sub_C_step hk hgt w c, resultant_C_mul_X_pow_sub_C hc0]
      have hih := ih (n - k) k (by omega) (by omega) hk (w / c) c hc0
      have hgcd_eq : Nat.gcd (n - k) k = d := Nat.gcd_sub_self_left hgt.le
      have hnk_mul : n - k = d * (n₁ - k₁) := by
        rw [Nat.mul_sub, hdn, hdk]
      have hn₁'_eq : (n - k) / d = n₁ - k₁ := by
        rw [hnk_mul, Nat.mul_div_cancel_left _ hd_pos]
      have hk₁'_eq : k / d = k₁ := rfl
      rw [hgcd_eq, hn₁'_eq, hk₁'_eq] at hih
      have hngt : k₁ < n₁ := (Nat.mul_lt_mul_left hd_pos).mp (by
        rw [hdn, hdk]
        exact hgt)
      have hpow_c : c ^ k * ((-1 : K) ^ (n₁ - k₁ - 1) * ((w / c) ^ k₁ - c ^ (n₁ - k₁))) ^ d =
          ((-1 : K) ^ (n₁ - k₁ - 1) * (w ^ k₁ - c ^ n₁)) ^ d :=
        hdk ▸ pow_mul_sub_div_pow_cancel hngt.le hc0
      have hsign_kk : (-1 : K) ^ (k * k) = ((-1 : K) ^ k₁) ^ d := by
        rw [← pow_mul, mul_comm k₁ d, hdk]
        exact neg_one_pow_eq_of_mod_two_eq (by
          rw [Nat.mul_mod]
          rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h])
      have hexp : k₁ + (n₁ - k₁ - 1) = n₁ - 1 := by
        rw [← Nat.add_sub_assoc (Nat.sub_pos_of_lt hngt), Nat.add_sub_cancel' hngt.le]
      rw [hih, hpow_c, hsign_kk, ← mul_pow, ← mul_assoc, ← pow_add, hexp]

private theorem resultant_trinomial_X_mul_eq {K : Type v} [Field K] [CharZero K] {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (A B : K) :
    Polynomial.resultant
        ((Polynomial.X : Polynomial K) ^ n + Polynomial.C A * Polynomial.X ^ k + Polynomial.C B)
        (Polynomial.X *
          ((Polynomial.X : Polynomial K) ^ n + Polynomial.C A * Polynomial.X ^ k +
            Polynomial.C B).derivative) n n =
      (-1 : K) ^ n * B *
        Polynomial.resultant
          ((Polynomial.X : Polynomial K) ^ n + Polynomial.C A * Polynomial.X ^ k + Polynomial.C B)
          ((Polynomial.X : Polynomial K) ^ n + Polynomial.C A * Polynomial.X ^ k +
            Polynomial.C B).derivative n (n - 1) := by
  set fK : Polynomial K := Polynomial.X ^ n + Polynomial.C A * Polynomial.X ^ k + Polynomial.C B
  have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfK_deg : fK.natDegree = n := trinomial_natDegree hkn A B
  have hfK_deriv_deg : fK.derivative.natDegree = n - 1 := by
    rw [trinomial_derivative n k A B]
    have h1 : (Polynomial.C (n : K) * (Polynomial.X : Polynomial K) ^ (n - 1)).natDegree = n - 1 :=
      by rw [Polynomial.natDegree_C_mul hn_ne, Polynomial.natDegree_X_pow]
    have h2 : (Polynomial.C ((k : K) * A) * (Polynomial.X : Polynomial K) ^ (k - 1)).natDegree ≤
        k - 1 := (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow])
    have hlt : (Polynomial.C ((k : K) * A) * (Polynomial.X : Polynomial K) ^ (k - 1)).natDegree <
        (Polynomial.C (n : K) * (Polynomial.X : Polynomial K) ^ (n - 1)).natDegree := by
      rw [h1]
      omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, h1]
  rw [Polynomial.resultant_comm fK _ n n]
  have hml := Polynomial.resultant_mul_left Polynomial.X fK.derivative fK n (le_of_eq hfK_deg)
  have h1n : 1 + (n - 1) = n := by omega
  rw [Polynomial.natDegree_X, hfK_deriv_deg, h1n] at hml
  rw [hml]
  have hresX : Polynomial.resultant Polynomial.X fK 1 n = B := by
    have hX0 : (Polynomial.X : Polynomial K) = Polynomial.X - Polynomial.C 0 := by simp
    rw [hX0, Polynomial.resultant_X_sub_C_left fK n 0 (le_of_eq hfK_deg)]
    simp [fK, zero_pow (by omega : n ≠ 0), zero_pow (by omega : k ≠ 0)]
  rw [hresX, Polynomial.resultant_comm fK.derivative fK (n - 1) n]
  have hpar1 : (-1 : K) ^ (n * n) = (-1 : K) ^ n :=
    neg_one_pow_eq_of_mod_two_eq (by
      rw [Nat.mul_mod]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h])
  have hpar2 : (-1 : K) ^ ((n - 1) * n) = 1 := by
    have h := Nat.even_mul_pred_self n
    rw [mul_comm] at h
    exact h.neg_one_pow
  rw [hpar1, hpar2]
  ring

private theorem resultant_trinomial_mul_X_deriv {K : Type v} [Field K] [CharZero K] {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) {A B : K} (hA_ne : A ≠ 0) :
    (-1 : K) ^ n * B *
        Polynomial.resultant
          ((Polynomial.X : Polynomial K) ^ n + Polynomial.C A * Polynomial.X ^ k + Polynomial.C B)
          ((Polynomial.X : Polynomial K) ^ n + Polynomial.C A * Polynomial.X ^ k +
            Polynomial.C B).derivative n (n - 1) =
      (-(((n - k : ℕ) : K) * A)) ^ n *
        Polynomial.resultant
          (Polynomial.X ^ n - Polynomial.C (((k : K) * B) / ((n - k : ℕ) : K)))
          (Polynomial.X ^ k - Polynomial.C (-((n : K) * B) / (((n - k : ℕ) : K) * A))) n k := by
  set fK : Polynomial K := Polynomial.X ^ n + Polynomial.C A * Polynomial.X ^ k + Polynomial.C B
  set c : K := -((n : K) * B) / (((n - k : ℕ) : K) * A)
  set w : K := ((k : K) * B) / ((n - k : ℕ) : K)
  have hnk_ne : ((n - k : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfK_mon : fK.Monic := trinomial_monic hkn A B
  have hfK_deg : fK.natDegree = n := trinomial_natDegree hkn A B
  have hfK_coeff_n : fK.coeff n = 1 := by
    rw [← hfK_deg]
    exact hfK_mon.leadingCoeff
  rw [← resultant_trinomial_X_mul_eq hk hkn A B]
  -- Eliminate the `X ^ n` term from `X * fK'` modulo `fK`, then eliminate `X ^ k` from `fK`.
  have hcast_sub : ((n - k : ℕ) : K) = (n : K) - (k : K) := Nat.cast_sub hkn.le
  have hXf' : Polynomial.X * fK.derivative =
      Polynomial.C (-(((n - k : ℕ) : K) * A)) * (Polynomial.X ^ k - Polynomial.C c) +
        fK * Polynomial.C (n : K) := by
    rw [trinomial_derivative n k A B]
    dsimp only [fK]
    have hAc : (((n - k : ℕ) : K) * A) * c = -((n : K) * B) :=
      mul_div_cancel₀ _ (mul_ne_zero hnk_ne hA_ne)
    have hXp1 : (Polynomial.X : Polynomial K) * Polynomial.X ^ (n - 1) = Polynomial.X ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hXp2 : (Polynomial.X : Polynomial K) * Polynomial.X ^ (k - 1) = Polynomial.X ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    have hC_Ac : Polynomial.C (-(((n - k : ℕ) : K) * A)) * Polynomial.C c =
        Polynomial.C ((n : K) * B) := by
      rw [← map_mul, neg_mul, hAc, neg_neg]
    calc Polynomial.X * (Polynomial.C (n : K) * Polynomial.X ^ (n - 1) +
            Polynomial.C ((k : K) * A) * Polynomial.X ^ (k - 1))
        = Polynomial.C (n : K) * (Polynomial.X * Polynomial.X ^ (n - 1)) +
            Polynomial.C ((k : K) * A) * (Polynomial.X * Polynomial.X ^ (k - 1)) := by ring
      _ = Polynomial.C (n : K) * Polynomial.X ^ n +
            Polynomial.C ((k : K) * A) * Polynomial.X ^ k := by rw [hXp1, hXp2]
      _ = Polynomial.C (-(((n - k : ℕ) : K) * A)) * Polynomial.X ^ k -
            Polynomial.C (-(((n - k : ℕ) : K) * A)) * Polynomial.C c +
            (Polynomial.X ^ n + Polynomial.C A * Polynomial.X ^ k + Polynomial.C B) *
              Polynomial.C (n : K) := by
          rw [hC_Ac]
          simp only [hcast_sub, map_neg, map_mul, map_sub]
          ring
      _ = Polynomial.C (-(((n - k : ℕ) : K) * A)) * (Polynomial.X ^ k - Polynomial.C c) +
            (Polynomial.X ^ n + Polynomial.C A * Polynomial.X ^ k + Polynomial.C B) *
              Polynomial.C (n : K) := by ring
  rw [hXf', Polynomial.resultant_add_mul_right _ _ _ _ _ (by simp) (le_of_eq hfK_deg)]
  have hdeg_rhs : (Polynomial.C (-(((n - k : ℕ) : K) * A)) *
      ((Polynomial.X : Polynomial K) ^ k - Polynomial.C c)).natDegree ≤ k :=
    (Polynomial.natDegree_C_mul_le _ _).trans (X_pow_sub_C_natDegree_le k c)
  have hn_eq : n = k + (n - k) := by omega
  conv_lhs =>
    arg 4
    rw [hn_eq]
  rw [Polynomial.resultant_add_right_deg _ _ _ _ (n - k) hdeg_rhs, hfK_coeff_n, one_pow,
    one_mul, Polynomial.resultant_C_mul_right]
  congr 1
  have hfK_mod : fK = (Polynomial.X ^ n - Polynomial.C w) +
      (Polynomial.X ^ k - Polynomial.C c) * Polynomial.C A := by
    have hAw : A * c + B = -w := by
      dsimp only [c, w]
      field_simp [hnk_ne, hA_ne]
      rw [hcast_sub]
      ring
    dsimp only [fK]
    have hC_Aw : Polynomial.C B = -Polynomial.C w - Polynomial.C c * Polynomial.C A := by
      rw [← map_mul, ← map_neg, ← map_sub]
      congr 1
      linear_combination hAw
    rw [hC_Aw]
    ring
  rw [hfK_mod]
  have hCA_le : (Polynomial.C A : Polynomial K).natDegree + k ≤ n := by
    rw [Polynomial.natDegree_C]
    omega
  exact Polynomial.resultant_add_mul_left _ _ _ _ _ hCA_le (X_pow_sub_C_natDegree_le k c)

private theorem discr_trinomial_inner_alg {K : Type v} [Field K] {n k n₁ k₁ : ℕ}
    (hngt : k₁ < n₁) (hnk_ne : ((n - k : ℕ) : K) ≠ 0) {A B : K} (hA_ne : A ≠ 0) :
    (-(((n - k : ℕ) : K) * A)) ^ n₁ *
        ((-1 : K) ^ (n₁ - 1) *
          ((((k : K) * B) / ((n - k : ℕ) : K)) ^ k₁ -
            (-((n : K) * B) / (((n - k : ℕ) : K) * A)) ^ n₁)) =
      (-1 : K) ^ n₁ * B ^ k₁ *
        ((n : K) ^ n₁ * B ^ (n₁ - k₁) +
          (-1 : K) ^ (n₁ - 1) * ((n - k : ℕ) : K) ^ (n₁ - k₁) * (k : K) ^ k₁ * A ^ n₁) := by
  rw [div_pow, div_pow, neg_eq_neg_one_mul (((n - k : ℕ) : K) * A), mul_pow,
    neg_eq_neg_one_mul ((n : K) * B), mul_pow, mul_pow, mul_pow, mul_pow]
  have hnk_pow : ((n - k : ℕ) : K) ^ n₁ =
      ((n - k : ℕ) : K) ^ (n₁ - k₁) * ((n - k : ℕ) : K) ^ k₁ := by
    rw [← pow_add, Nat.sub_add_cancel hngt.le]
  have hB_pow : B ^ n₁ = B ^ k₁ * B ^ (n₁ - k₁) := by
    rw [← pow_add, Nat.add_sub_cancel' hngt.le]
  have hsign_2n : (-1 : K) ^ n₁ * (-1 : K) ^ (n₁ - 1) = -1 := by
    have : n₁ + (n₁ - 1) = 2 * (n₁ - 1) + 1 := by omega
    rw [← pow_add, this, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  have hterm1 : (((n - k : ℕ) : K) ^ n₁ * A ^ n₁) *
      ((k : K) ^ k₁ * B ^ k₁ / ((n - k : ℕ) : K) ^ k₁) =
      ((n - k : ℕ) : K) ^ (n₁ - k₁) * (k : K) ^ k₁ * A ^ n₁ * B ^ k₁ := by
    rw [hnk_pow]
    field_simp [pow_ne_zero k₁ hnk_ne]
  have hterm2 : (((n - k : ℕ) : K) ^ n₁ * A ^ n₁) *
      ((-1 : K) ^ n₁ * ((n : K) ^ n₁ * B ^ n₁) / (((n - k : ℕ) : K) ^ n₁ * A ^ n₁)) =
      (-1 : K) ^ n₁ * (n : K) ^ n₁ * B ^ k₁ * B ^ (n₁ - k₁) := by
    rw [mul_div_cancel₀ _ (mul_ne_zero (pow_ne_zero n₁ hnk_ne) (pow_ne_zero n₁ hA_ne)), hB_pow]
    ring
  calc (-1 : K) ^ n₁ * (((n - k : ℕ) : K) ^ n₁ * A ^ n₁) *
        ((-1 : K) ^ (n₁ - 1) * ((k : K) ^ k₁ * B ^ k₁ / ((n - k : ℕ) : K) ^ k₁ -
          (-1 : K) ^ n₁ * ((n : K) ^ n₁ * B ^ n₁) / (((n - k : ℕ) : K) ^ n₁ * A ^ n₁)))
      = ((-1 : K) ^ n₁ * (-1 : K) ^ (n₁ - 1)) *
          ((((n - k : ℕ) : K) ^ n₁ * A ^ n₁) *
              ((k : K) ^ k₁ * B ^ k₁ / ((n - k : ℕ) : K) ^ k₁) -
            (((n - k : ℕ) : K) ^ n₁ * A ^ n₁) *
              ((-1 : K) ^ n₁ * ((n : K) ^ n₁ * B ^ n₁) /
                (((n - k : ℕ) : K) ^ n₁ * A ^ n₁))) := by ring
    _ = (-1 : K) * (((n - k : ℕ) : K) ^ (n₁ - k₁) * (k : K) ^ k₁ * A ^ n₁ * B ^ k₁ -
          (-1 : K) ^ n₁ * (n : K) ^ n₁ * B ^ k₁ * B ^ (n₁ - k₁)) := by
        rw [hsign_2n, hterm1, hterm2]
    _ = (-1 : K) ^ n₁ * B ^ k₁ * ((n : K) ^ n₁ * B ^ (n₁ - k₁)) +
          ((-1 : K) ^ n₁ * (-1 : K) ^ (n₁ - 1)) * B ^ k₁ *
            (((n - k : ℕ) : K) ^ (n₁ - k₁) * (k : K) ^ k₁ * A ^ n₁) := by
        rw [hsign_2n]
        ring
    _ = (-1 : K) ^ n₁ * B ^ k₁ * ((n : K) ^ n₁ * B ^ (n₁ - k₁) +
          (-1 : K) ^ (n₁ - 1) * ((n - k : ℕ) : K) ^ (n₁ - k₁) * (k : K) ^ k₁ * A ^ n₁) := by ring

/-- R. G. Swan's (1962) exact all-`CommRing` general-`d = gcd(n, k)` trinomial discriminant formula
for `X ^ n + a X ^ k + b` (using Mathlib's `Polynomial.discr`). -/
theorem discr_trinomial_general {R : Type u} [CommRing R] {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (a b : R) :
    Polynomial.discr
        ((Polynomial.X : Polynomial R) ^ n + Polynomial.C a * Polynomial.X ^ k + Polynomial.C b) =
      (-1 : R) ^ (n * (n - 1) / 2) * b ^ (k - 1) *
        ((n : R) ^ (n / Nat.gcd n k) * b ^ (n / Nat.gcd n k - k / Nat.gcd n k) +
          (-1 : R) ^ (n / Nat.gcd n k - 1) *
            ((n - k : ℕ) : R) ^ (n / Nat.gcd n k - k / Nat.gcd n k) *
            (k : R) ^ (k / Nat.gcd n k) * a ^ (n / Nat.gcd n k)) ^ Nat.gcd n k := by
  set d := Nat.gcd n k
  set n₁ := n / d
  set k₁ := k / d
  have hgd := gcd_div_props hk hkn
  -- Step 1: prove the universal polynomial identity in `ℤ[A₀, B₀]` inside `FractionRing ℤ[A₀, B₀]`.
  let R₀ := MvPolynomial (Fin 2) ℤ
  let A₀ : R₀ := MvPolynomial.X 0
  let B₀ : R₀ := MvPolynomial.X 1
  let f₀ : Polynomial R₀ := Polynomial.X ^ n + Polynomial.C A₀ * Polynomial.X ^ k + Polynomial.C B₀
  have hf₀_mon : f₀.Monic := trinomial_monic hkn A₀ B₀
  have hf₀_deg : f₀.natDegree = n := trinomial_natDegree hkn A₀ B₀
  have hR₀_eq : f₀.discr =
      (-1 : R₀) ^ (n * (n - 1) / 2) * B₀ ^ (k - 1) *
        ((n : R₀) ^ n₁ * B₀ ^ (n₁ - k₁) +
          (-1 : R₀) ^ (n₁ - 1) * ((n - k : ℕ) : R₀) ^ (n₁ - k₁) *
            (k : R₀) ^ k₁ * A₀ ^ n₁) ^ d := by
    let K := FractionRing R₀
    let emb : R₀ →+* K := algebraMap R₀ K
    have hemb_inj : Function.Injective emb := IsFractionRing.injective R₀ K
    have : CharZero K := ⟨fun x y h => by
      have hR₀ : (x : R₀) = (y : R₀) := hemb_inj (by simpa using h)
      have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℤ))) hR₀
      simpa using h0⟩
    apply hemb_inj
    rw [← discr_map_of_monic emb hf₀_mon]
    set A : K := emb A₀
    set B : K := emb B₀
    have hA_ne : A ≠ 0 := fun h0 =>
      MvPolynomial.X_ne_zero 0 (hemb_inj (h0.trans (map_zero emb).symm))
    have hB_ne : B ≠ 0 := fun h0 =>
      MvPolynomial.X_ne_zero 1 (hemb_inj (h0.trans (map_zero emb).symm))
    have hnk_ne : ((n - k : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let fK : Polynomial K := Polynomial.X ^ n + Polynomial.C A * Polynomial.X ^ k + Polynomial.C B
    have hfK_eq : f₀.map emb = fK := by simp [f₀, fK, A, B]
    rw [hfK_eq]
    have hfK_mon : fK.Monic := hfK_eq ▸ hf₀_mon.map emb
    have hfK_deg : fK.natDegree = n := by rw [← hfK_eq, hf₀_mon.natDegree_map emb, hf₀_deg]
    set c : K := -((n : K) * B) / (((n - k : ℕ) : K) * A)
    set w : K := ((k : K) * B) / ((n - k : ℕ) : K)
    have hc_ne : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hn_ne hB_ne))
      (mul_ne_zero hnk_ne hA_ne)
    have hres_eq : (-1 : K) ^ n * B * Polynomial.resultant fK fK.derivative n (n - 1) =
        (-1 : K) ^ n * B * (B ^ (k - 1) *
          ((n : K) ^ n₁ * B ^ (n₁ - k₁) +
            (-1 : K) ^ (n₁ - 1) * ((n - k : ℕ) : K) ^ (n₁ - k₁) *
              (k : K) ^ k₁ * A ^ n₁) ^ d) := by
      have hstep := resultant_trinomial_mul_X_deriv hk hkn hA_ne (B := B)
      have hres_euclid := resultant_X_pow_sub_C (n + k) n k le_rfl (by omega) hk w c hc_ne
      have hApow : (-(((n - k : ℕ) : K) * A)) ^ n = ((-(((n - k : ℕ) : K) * A)) ^ n₁) ^ d := by
        rw [← pow_mul, mul_comm n₁ d, hgd.gcd_mul_div_left]
      have hBpow : B ^ k = B * B ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hk]
      rw [hstep, hres_euclid, hApow, ← mul_pow, discr_trinomial_inner_alg hgd.div_lt hnk_ne hA_ne,
        mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm n₁ d, hgd.gcd_mul_div_left,
        mul_comm k₁ d, hgd.gcd_mul_div_right, hBpow]
      ring
    have hfactor_ne : (-1 : K) ^ n * B ≠ 0 :=
      mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)) hB_ne
    rw [discr_eq_sign_mul_resultant hfK_mon (by omega), hfK_deg,
      mul_left_cancel₀ hfactor_ne hres_eq]
    simp only [map_mul, map_pow, map_neg, map_one, map_add, map_natCast, A, B]
    ring
  -- Step 2: specialize `(A₀, B₀) ↦ (a, b)` in the target commutative ring `R`.
  let evalR : R₀ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) ![a, b]
  have hevA : evalR A₀ = a := by
    dsimp only [evalR, A₀]
    rw [MvPolynomial.eval₂Hom_X']
    rfl
  have hevB : evalR B₀ = b := by
    dsimp only [evalR, B₀]
    rw [MvPolynomial.eval₂Hom_X']
    rfl
  have hf_map : f₀.map evalR =
      (Polynomial.X : Polynomial R) ^ n + Polynomial.C a * Polynomial.X ^ k + Polynomial.C b := by
    simp [f₀, hevA, hevB]
  have hspec := congrArg evalR hR₀_eq
  rw [← discr_map_of_monic evalR hf₀_mon, hf_map] at hspec
  simp only [map_mul, map_pow, map_neg, map_one, map_add, map_natCast, hevA, hevB] at hspec
  exact hspec

/-- Swan's (1962) coprime trinomial discriminant formula (`Nat.Coprime n k`, using Mathlib's
`Polynomial.discr`). -/
theorem discr_trinomial {R : Type u} [CommRing R] {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (hcop : Nat.Coprime n k) (a b : R) :
    Polynomial.discr
        ((Polynomial.X : Polynomial R) ^ n + Polynomial.C a * Polynomial.X ^ k + Polynomial.C b) =
      (-1 : R) ^ (n * (n - 1) / 2) * b ^ (k - 1) *
        ((n : R) ^ n * b ^ (n - k) +
          (-1 : R) ^ (n - 1) * ((n - k : ℕ) : R) ^ (n - k) * (k : R) ^ k * a ^ n) := by
  have h := discr_trinomial_general (R := R) hk hkn a b
  rw [hcop.gcd_eq_one, Nat.div_one, Nat.div_one, pow_one] at h
  exact h

/-! ### 3. Computable Swan parity classifier and binary trinomial `mod 8` evaluations -/

/-- Swan's (1962) 4-case computable boolean parity classifier for squarefree binary trinomials
`X ^ n + X ^ k + 1 ∈ (ZMod 2)[X]` with `1 ≤ k < n` and `¬ (n % 2 = 0 ∧ k % 2 = 0)`: returns `true`
iff the number of distinct monic irreducible factors is even. -/
@[expose] def swanSquarefreeEvenFactors (n k : ℕ) : Bool :=
  if n % 2 = 0 then
    if n = 2 * k then false
    else decide ((n * k / 2) % 4 = 0 ∨ (n * k / 2) % 4 = 1)
  else
    let ke := if k % 2 = 0 then k else n - k
    if 2 * n % ke ≠ 0 then decide (n % 8 = 3 ∨ n % 8 = 5)
    else decide (n % 8 = 1 ∨ n % 8 = 7)

private theorem squarefree_of_discr_ne_zero {F : Type u} [Field F] {f : Polynomial F}
    (hf : f.Monic) (hn : 1 ≤ f.natDegree) (hdisc : f.discr ≠ 0) : Squarefree f := by
  have hres_ne : Polynomial.resultant f f.derivative f.natDegree (f.natDegree - 1) ≠ 0 := by
    intro h0
    apply hdisc
    rw [discr_eq_sign_mul_resultant hf hn, h0, mul_zero]
  have hres_ne' : Polynomial.resultant f f.derivative f.natDegree f.derivative.natDegree ≠ 0 := by
    intro h0
    apply hres_ne
    have hle : f.derivative.natDegree ≤ f.natDegree - 1 := by
      have := Polynomial.natDegree_derivative_le f
      omega
    have hadd := Polynomial.resultant_add_right_deg (f := f) (g := f.derivative)
      (m := f.natDegree) (n := f.derivative.natDegree)
      (f.natDegree - 1 - f.derivative.natDegree) le_rfl
    rw [Nat.add_sub_cancel' hle, h0, mul_zero] at hadd
    exact hadd
  have hcop : IsCoprime f f.derivative :=
    (Polynomial.isUnit_resultant_iff_isCoprime hf).mp (isUnit_iff_ne_zero.mpr hres_ne')
  intro r ⟨q, hq⟩
  have hr_dvd_f : r ∣ f := ⟨r * q, by
    rw [hq]
    ring⟩
  have hr_dvd_f' : r ∣ f.derivative := by
    have hd := congrArg Polynomial.derivative hq
    rw [Polynomial.derivative_mul, Polynomial.derivative_mul] at hd
    refine ⟨(r.derivative + r.derivative) * q + r * q.derivative, ?_⟩
    rw [hd]
    ring
  obtain ⟨u, v, huv⟩ := hcop
  exact isUnit_of_dvd_one (by
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right hr_dvd_f u) (dvd_mul_of_dvd_right hr_dvd_f' v))

/-- A binary trinomial `X ^ n + X ^ k + 1 ∈ (ZMod 2)[X]` (`1 ≤ k < n`) is squarefree if and only
if `n` and `k` are not both even. -/
theorem swan_trinomial_squarefree_iff {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    Squarefree ((Polynomial.X : Polynomial (ZMod 2)) ^ n + Polynomial.X ^ k + 1) ↔
      ¬ (n % 2 = 0 ∧ k % 2 = 0) := by
  set f : Polynomial (ZMod 2) := Polynomial.X ^ n + Polynomial.X ^ k + 1
  let fZ : Polynomial ℤ := Polynomial.X ^ n + Polynomial.C 1 * Polynomial.X ^ k + Polynomial.C 1
  have hfZ_mon : fZ.Monic := trinomial_monic hkn (1 : ℤ) 1
  have hfZ_deg : fZ.natDegree = n := trinomial_natDegree hkn (1 : ℤ) 1
  have hfZ_map : fZ.map (Int.castRingHom (ZMod 2)) = f := by simp [fZ, f]
  constructor
  · -- If `n` and `k` are both even, `f = (X ^ (n / 2) + X ^ (k / 2) + 1) ^ 2` is not squarefree.
    rintro hsq ⟨hn2, hk2⟩
    let g : Polynomial (ZMod 2) := Polynomial.X ^ (n / 2) + Polynomial.X ^ (k / 2) + 1
    have hg_sq : g * g = f := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hn_mul : n / 2 * 2 = n := by omega
      have hk_mul : k / 2 * 2 = k := by omega
      have h2 : g ^ 2 = f := by
        dsimp only [g, f]
        rw [add_pow_char (R := Polynomial (ZMod 2)) (p := 2),
          add_pow_char (R := Polynomial (ZMod 2)) (p := 2),
          ← pow_mul, ← pow_mul, one_pow, hn_mul, hk_mul]
      rwa [sq] at h2
    have hg_unit : IsUnit g := hsq g ⟨1, by rw [hg_sq, mul_one]⟩
    have hg_eq1 : g = Polynomial.X ^ (n / 2) + Polynomial.C 1 * Polynomial.X ^ (k / 2) +
        Polynomial.C 1 := by simp [g]
    have hg_deg : g.natDegree = n / 2 := hg_eq1 ▸ trinomial_natDegree (by omega) (1 : ZMod 2) 1
    have hdeg0 := ((isUnit_poly_iff_natDegree_zero g).mp hg_unit).left
    omega
  · -- Otherwise `fZ.discr` is odd, so `f.discr ≠ 0` in `ZMod 2` and `f` is squarefree.
    intro hnot
    have hdisc_odd : fZ.discr % 2 = 1 := by
      have hdiscZ : fZ.discr = (-1 : ℤ) ^ (n * (n - 1) / 2) *
          ((n : ℤ) ^ (n / Nat.gcd n k) + (-1 : ℤ) ^ (n / Nat.gcd n k - 1) *
            ((n - k : ℕ) : ℤ) ^ (n / Nat.gcd n k - k / Nat.gcd n k) *
            (k : ℤ) ^ (k / Nat.gcd n k)) ^ Nat.gcd n k := by
        simpa [fZ] using discr_trinomial_general (R := ℤ) hk hkn 1 1
      rw [hdiscZ]
      obtain ⟨hd_pos, _, _, hngt, hk₁_pos, _⟩ := gcd_div_props hk hkn
      set d := Nat.gcd n k
      set n₁ := n / d
      set k₁ := k / d
      have hn₁_pos : 1 ≤ n₁ := by omega
      have hbase_odd : ((n : ℤ) ^ n₁ + (-1 : ℤ) ^ (n₁ - 1) *
          ((n - k : ℕ) : ℤ) ^ (n₁ - k₁) * (k : ℤ) ^ k₁) % 2 = 1 := by
        by_cases hn2 : n % 2 = 0
        · have h1 : ((n : ℤ) ^ n₁) % 2 = 0 := Int.emod_eq_zero_of_dvd
            (dvd_pow (Int.dvd_of_emod_eq_zero (by omega)) (by omega))
          have hp1 : (((n - k : ℕ) : ℤ) ^ (n₁ - k₁)) % 2 = 1 :=
            odd_int_pow_mod_two (by omega) (n₁ - k₁)
          have hp2 : ((k : ℤ) ^ k₁) % 2 = 1 := odd_int_pow_mod_two (by omega) k₁
          have hm1 : ((-1 : ℤ) ^ (n₁ - 1) * ((n - k : ℕ) : ℤ) ^ (n₁ - k₁)) % 2 = 1 := by
            rw [Int.mul_emod, int_neg_one_pow_mod_two, hp1]
            decide
          have hm2 : ((-1 : ℤ) ^ (n₁ - 1) * ((n - k : ℕ) : ℤ) ^ (n₁ - k₁) *
              (k : ℤ) ^ k₁) % 2 = 1 := by
            rw [Int.mul_emod, hm1, hp2]
            decide
          rw [Int.add_emod, h1, zero_add, hm2]
          decide
        · have hp_n : ((n : ℤ) ^ n₁) % 2 = 1 := odd_int_pow_mod_two (by omega) n₁
          have h2_term : (((n - k : ℕ) : ℤ) ^ (n₁ - k₁) * (k : ℤ) ^ k₁) % 2 = 0 := by
            by_cases hk2 : k % 2 = 0
            · exact Int.emod_eq_zero_of_dvd
                (dvd_mul_of_dvd_right (dvd_pow (Int.dvd_of_emod_eq_zero (by omega)) (by omega)) _)
            · exact Int.emod_eq_zero_of_dvd
                (dvd_mul_of_dvd_left (dvd_pow (Int.dvd_of_emod_eq_zero (by omega)) (by omega)) _)
          rw [Int.add_emod, hp_n, mul_assoc, Int.mul_emod, h2_term, mul_zero]
          decide
      rw [Int.mul_emod, int_neg_one_pow_mod_two, odd_int_pow_mod_two hbase_odd d]
      decide
    have hf_mon : f.Monic := hfZ_map ▸ hfZ_mon.map (Int.castRingHom (ZMod 2))
    have hf_deg : f.natDegree = n := hfZ_map ▸ hfZ_deg ▸ hfZ_mon.natDegree_map _
    refine squarefree_of_discr_ne_zero hf_mon (by omega) ?_
    rw [← hfZ_map, discr_map_of_monic (Int.castRingHom (ZMod 2)) hfZ_mon]
    intro h0
    have hd2 : (2 : ℤ) ∣ fZ.discr := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
    omega

private theorem swan_trinomial_even_n_two_k_mod8 {k : ℕ} (hk2 : k % 2 = 1) :
    ((Polynomial.X : Polynomial ℤ) ^ (2 * k) + Polynomial.C 1 * Polynomial.X ^ k +
      Polynomial.C 1).discr % 8 ≠ 1 := by
  have hk : 1 ≤ k := by omega
  have hdisc := discr_trinomial_general (R := ℤ) hk (by omega : k < 2 * k) 1 1
  have hd_eq : Nat.gcd (2 * k) k = k := Nat.gcd_eq_right (dvd_mul_left k 2)
  have hn₁_eq : 2 * k / k = 2 := Nat.mul_div_cancel 2 (by omega)
  have hk₁_eq : k / k = 1 := Nat.div_self (by omega)
  have htri_odd : (2 * k * (2 * k - 1) / 2) % 2 = 1 := by
    have h1 : 2 * k * (2 * k - 1) / 2 = k * (2 * k - 1) := by
      rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    rw [h1, Nat.mul_mod, hk2]
    omega
  have hsign_tri : (-1 : ℤ) ^ (2 * k * (2 * k - 1) / 2) = -1 :=
    (Nat.odd_iff.mpr htri_odd).neg_one_pow
  rw [hdisc, hd_eq, hn₁_eq, hk₁_eq, hsign_tri]
  simp only [one_pow, mul_one, Nat.reduceSub, pow_one]
  have h2k_sub : ((2 * k - k : ℕ) : ℤ) = (k : ℤ) := by omega
  have hbase_eq : ((2 * k : ℕ) : ℤ) ^ 2 + (-1 : ℤ) * ((2 * k - k : ℕ) : ℤ) * (k : ℤ) =
      3 * (k : ℤ) ^ 2 := by
    rw [h2k_sub]
    push_cast
    ring
  rw [hbase_eq]
  have h3k_mod8 : (3 * (k : ℤ) ^ 2) % 8 = 3 := by
    rw [Int.mul_emod, odd_int_sq_mod_eight (by omega)]
    decide
  have h3k_pow8 : ((3 * (k : ℤ) ^ 2) ^ k) % 8 = 3 := by
    rw [odd_int_pow_mod_eight (by omega) hk2, h3k_mod8]
  have hfin : ((-1 : ℤ) * (3 * (k : ℤ) ^ 2) ^ k) % 8 = 5 := by
    rw [Int.mul_emod, h3k_pow8]
    decide
  rw [hfin]
  decide

/-- Parity of `d = gcd(n, k)` and the reduced exponents `n / d`, `k / d` when `n` and `k` are not
both even. -/
private structure GcdOddModTwo (n k : ℕ) : Prop where
  gcd_odd : Nat.gcd n k % 2 = 1
  div_left_mod_two : (n / Nat.gcd n k) % 2 = n % 2
  div_right_mod_two : (k / Nat.gcd n k) % 2 = k % 2

private theorem gcd_odd_and_div_mod_two {n k : ℕ} (hnot : ¬ (n % 2 = 0 ∧ k % 2 = 0)) :
    GcdOddModTwo n k := by
  set d := Nat.gcd n k
  have hd_odd : d % 2 = 1 := by
    by_contra hev
    have hd2 : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
    exact hnot ⟨Nat.mod_eq_zero_of_dvd (dvd_trans hd2 (Nat.gcd_dvd_left n k)),
      Nat.mod_eq_zero_of_dvd (dvd_trans hd2 (Nat.gcd_dvd_right n k))⟩
  have hdn := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  have hdk := Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)
  refine ⟨hd_odd, ?_, ?_⟩
  · have h : (d * (n / d)) % 2 = n % 2 := by rw [hdn]
    rw [Nat.mul_mod, hd_odd, one_mul, Nat.mod_mod] at h
    exact h
  · have h : (d * (k / d)) % 2 = k % 2 := by rw [hdk]
    rw [Nat.mul_mod, hd_odd, one_mul, Nat.mod_mod] at h
    exact h

private theorem swan_even_n_base_pow_mod8 {n k : ℕ} (hkn : k < n) (hn2 : n % 2 = 0)
    (hk2 : k % 2 = 1) (h2k : n ≠ 2 * k) :
    (((n : ℤ) ^ (n / Nat.gcd n k) + (-1 : ℤ) ^ (n / Nat.gcd n k - 1) *
      ((n - k : ℕ) : ℤ) ^ (n / Nat.gcd n k - k / Nat.gcd n k) *
      (k : ℤ) ^ (k / Nat.gcd n k)) ^ Nat.gcd n k) % 8 = (1 - (n : ℤ) * (k : ℤ)) % 8 := by
  obtain ⟨_, hdn, hdk, hngt, _, _⟩ := gcd_div_props (by omega) hkn
  obtain ⟨hd_odd, hn₁_mod, hk₁_mod⟩ := gcd_odd_and_div_mod_two (n := n) (k := k) (by omega)
  set d := Nat.gcd n k
  set n₁ := n / d
  set k₁ := k / d
  have hn₁_even : n₁ % 2 = 0 := hn₁_mod.trans hn2
  have hk₁_odd : k₁ % 2 = 1 := hk₁_mod.trans hk2
  have hn₁_ge4 : 4 ≤ n₁ := by
    by_contra hlt
    have hn₁_2 : n₁ = 2 := by omega
    have hk₁_1 : k₁ = 1 := by omega
    apply h2k
    rw [← hdn, ← hdk, hn₁_2, hk₁_1]
    ring
  have hn_pow8 : ((n : ℤ) ^ n₁) % 8 = 0 := by
    have h2n : (2 : ℤ) ∣ (n : ℤ) := Int.dvd_of_emod_eq_zero (by omega)
    have h16 : (2 : ℤ) ^ 4 ∣ (n : ℤ) ^ n₁ :=
      dvd_trans (pow_dvd_pow (2 : ℤ) hn₁_ge4) (pow_dvd_pow_of_dvd h2n n₁)
    exact Int.emod_eq_zero_of_dvd (dvd_trans (by decide : (8 : ℤ) ∣ 2 ^ 4) h16)
  have hsign_n1 : (-1 : ℤ) ^ (n₁ - 1) = -1 :=
    (Nat.odd_iff.mpr (by omega : (n₁ - 1) % 2 = 1)).neg_one_pow
  have hbase_mod8 : ((n : ℤ) ^ n₁ + (-1 : ℤ) ^ (n₁ - 1) *
      ((n - k : ℕ) : ℤ) ^ (n₁ - k₁) * (k : ℤ) ^ k₁) % 8 = (1 - (n : ℤ) * (k : ℤ)) % 8 := by
    have hprod : -(((n - k : ℕ) : ℤ) * (k : ℤ)) = (k : ℤ) ^ 2 - (n : ℤ) * (k : ℤ) := by
      rw [Nat.cast_sub hkn.le]
      ring
    have hneg8 : ∀ u v : ℤ, u % 8 = v % 8 → (-u) % 8 = (-v) % 8 := fun u v h => by omega
    have hneg_prod : (-1 : ℤ) * ((n - k : ℕ) : ℤ) ^ (n₁ - k₁) * (k : ℤ) ^ k₁ =
        -(((n - k : ℕ) : ℤ) ^ (n₁ - k₁) * (k : ℤ) ^ k₁) := by ring
    have hmul8 : (((n - k : ℕ) : ℤ) ^ (n₁ - k₁) * (k : ℤ) ^ k₁) % 8 =
        (((n - k : ℕ) : ℤ) * (k : ℤ)) % 8 := by
      rw [Int.mul_emod, odd_int_pow_mod_eight (by omega) (by omega),
        odd_int_pow_mod_eight (by omega) hk₁_odd, ← Int.mul_emod]
    rw [hsign_n1, hneg_prod, Int.add_emod, hn_pow8, zero_add, Int.emod_emod,
      hneg8 _ _ hmul8, hprod, Int.sub_emod, odd_int_sq_mod_eight (by omega)]
    omega
  have hodd_b : ((n : ℤ) ^ n₁ + (-1 : ℤ) ^ (n₁ - 1) *
      ((n - k : ℕ) : ℤ) ^ (n₁ - k₁) * (k : ℤ) ^ k₁) % 2 = 1 := by
    have h28 : ∀ a : ℤ, a % 2 = (a % 8) % 2 := fun a => by omega
    have hn_z : (n : ℤ) % 2 = 0 := by omega
    have hnk_ev : ((n : ℤ) * (k : ℤ)) % 2 = 0 := by
      rw [Int.mul_emod, hn_z, zero_mul]
      decide
    rw [h28, hbase_mod8, ← h28]
    omega
  rw [odd_int_pow_mod_eight hodd_b hd_odd, hbase_mod8]

/-- Even-`n` discriminant `mod 8` evaluation for the integer lift `X ^ n + X ^ k + 1 ∈ ℤ[X]`. -/
theorem swan_trinomial_even_n_mod8 {n k : ℕ} (hkn : k < n) (hn2 : n % 2 = 0)
    (hk2 : k % 2 = 1) :
    ((Polynomial.X : Polynomial ℤ) ^ n + Polynomial.C 1 * Polynomial.X ^ k +
        Polynomial.C 1).discr % 8 = 1 ↔
      (if n = 2 * k then false else decide ((n * k / 2) % 4 = 0 ∨ (n * k / 2) % 4 = 1)) = true := by
  set fZ : Polynomial ℤ := Polynomial.X ^ n + Polynomial.C 1 * Polynomial.X ^ k + Polynomial.C 1
  by_cases h2k : n = 2 * k
  · subst h2k
    simp only [↓reduceIte, Bool.false_eq_true, iff_false]
    exact swan_trinomial_even_n_two_k_mod8 hk2
  · rw [ite_eq_right h2k, decide_eq_true_iff]
    set m := n / 2
    have hn_eq2m : n = 2 * m := by omega
    have hnk_half : n * k / 2 = m * k := by
      rw [hn_eq2m, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    have htri_par : (n * (n - 1) / 2) % 2 = m % 2 := by
      have h1 : n * (n - 1) / 2 = m * (2 * m - 1) := by
        rw [hn_eq2m, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
      have h2m1 : (2 * m - 1) % 2 = 1 := by omega
      rw [h1, Nat.mul_mod, h2m1, mul_one, Nat.mod_mod]
    have hdiscZ : fZ.discr = (-1 : ℤ) ^ (n * (n - 1) / 2) *
        ((n : ℤ) ^ (n / Nat.gcd n k) + (-1 : ℤ) ^ (n / Nat.gcd n k - 1) *
          ((n - k : ℕ) : ℤ) ^ (n / Nat.gcd n k - k / Nat.gcd n k) *
          (k : ℤ) ^ (k / Nat.gcd n k)) ^ Nat.gcd n k := by
      simpa [fZ] using discr_trinomial_general (R := ℤ) (by omega) hkn 1 1
    have hbase_pow8 := swan_even_n_base_pow_mod8 hkn hn2 hk2 h2k
    rw [hdiscZ, hnk_half]
    have hneg8 : ∀ u v : ℤ, u % 8 = v % 8 → (-u) % 8 = (-v) % 8 := fun u v h => by omega
    -- Split on the parity of `m = n / 2`, which determines the sign `(-1) ^ (n * (n - 1) / 2)`.
    rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
    · have htri_ev : Even (n * (n - 1) / 2) := Nat.even_iff.mpr <| by
        rw [htri_par, ht]
        omega
      have hk_odd : k = 2 * (k / 2) + 1 := by omega
      rw [htri_ev.neg_one_pow, one_mul, hbase_pow8, hn_eq2m, ht, hk_odd]
      have hL : (1 - ((2 * (t + t) : ℕ) : ℤ) * ((2 * (k / 2) + 1 : ℕ) : ℤ)) % 8 =
          (1 - 4 * (t : ℤ)) % 8 := by
        have : (1 : ℤ) - ((2 * (t + t) : ℕ) : ℤ) * ((2 * (k / 2) + 1 : ℕ) : ℤ) =
            (1 - 4 * (t : ℤ)) - 8 * ((t : ℤ) * ((k / 2 : ℕ) : ℤ)) := by
          push_cast
          ring
        rw [this]
        omega
      have hR : ((t + t) * (2 * (k / 2) + 1)) % 4 = (2 * t) % 4 := by
        have : (t + t) * (2 * (k / 2) + 1) = 4 * (t * (k / 2)) + 2 * t := by ring
        rw [this]
        omega
      rw [hL, hR]
      omega
    · have htri_odd : Odd (n * (n - 1) / 2) := Nat.odd_iff.mpr <| by
        rw [htri_par, ht]
        omega
      rw [htri_odd.neg_one_pow, neg_one_mul, hneg8 _ _ hbase_pow8, hn_eq2m, ht]
      have h1 : -((1 : ℤ) - ((2 * (2 * t + 1) : ℕ) : ℤ) * (k : ℤ)) =
          2 * (((2 * t + 1) * k : ℕ) : ℤ) - 1 := by
        push_cast
        ring
      rw [h1]
      have h2t1 : (2 * t + 1) % 2 = 1 := by omega
      have hmk_odd : ((2 * t + 1) * k) % 2 = 1 := by
        rw [Nat.mul_mod, h2t1, hk2]
      omega

private theorem tri_half_mod_two_of_odd {n : ℕ} (hn_odd : n % 2 = 1) :
    (n * (n - 1) / 2) % 2 = if n % 8 = 3 ∨ n % 8 = 7 then 1 else 0 := by
  set q8 := n / 8
  have h1 : n = 8 * q8 + n % 8 := (Nat.div_add_mod n 8).symm
  have hstep : ∀ r : ℕ, r % 2 = 1 → n % 8 = r → (n * (n - 1) / 2) % 2 = (r / 2) % 2 := by
    intro r hr hmod
    have hs : n - 1 = 2 * (4 * q8 + r / 2) := by omega
    have hprod : n * (n - 1) / 2 = (8 * q8 + r) * (4 * q8 + r / 2) := by
      rw [hs, ← mul_assoc, mul_comm n 2, mul_assoc, Nat.mul_div_cancel_left _ (by decide), h1, hmod]
    have h8q : (8 * q8 + r) % 2 = 1 := by omega
    have h4q : (4 * q8 + r / 2) % 2 = (r / 2) % 2 := by omega
    rw [hprod, Nat.mul_mod, h8q, h4q, one_mul, Nat.mod_mod]
  have hn_mod : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rcases hn_mod with h | h | h | h
  · rw [hstep 1 (by decide) h, h]
    decide
  · rw [hstep 3 (by decide) h, h]
    decide
  · rw [hstep 5 (by decide) h, h]
    decide
  · rw [hstep 7 (by decide) h, h]
    decide

private theorem swan_odd_n_second_term_mod8 {d ev od e_exp o_exp : ℕ} (hd_odd : d % 2 = 1)
    (hev : ev % 2 = 0) (hod : od % 2 = 1) (he_ev : e_exp % 2 = 0) (he2 : 2 ≤ e_exp)
    (heq : ev = d * e_exp) :
    ((ev : ℤ) ^ e_exp * (od : ℤ) ^ o_exp) % 8 = if e_exp = 2 then 4 else 0 := by
  by_cases h2 : e_exp = 2
  · rw [ite_eq_left h2, h2]
    have hev_eq : ev = 2 * d := by rw [heq, h2, mul_comm]
    have hsq4 : ((ev : ℤ) ^ 2) % 8 = 4 := by
      rw [hev_eq]
      have h4d : ((2 * d : ℕ) : ℤ) ^ 2 = 4 * (d : ℤ) ^ 2 := by
        push_cast
        ring
      rw [h4d, Int.mul_emod, odd_int_sq_mod_eight (by omega)]
      decide
    have hod_pow : ((od : ℤ) ^ o_exp) % 2 = 1 := odd_int_pow_mod_two (by omega) o_exp
    rw [Int.mul_emod, hsq4]
    omega
  · rw [ite_eq_right h2]
    have hge4 : 4 ≤ e_exp := by omega
    have h2ev : (2 : ℤ) ∣ (ev : ℤ) := Int.dvd_of_emod_eq_zero (by omega)
    have h16 : (2 : ℤ) ^ 4 ∣ (ev : ℤ) ^ e_exp :=
      dvd_trans (pow_dvd_pow (2 : ℤ) hge4) (pow_dvd_pow_of_dvd h2ev e_exp)
    exact Int.emod_eq_zero_of_dvd
      (dvd_mul_of_dvd_left (dvd_trans (by decide : (8 : ℤ) ∣ 2 ^ 4) h16) _)

/-- Odd-`n` discriminant `mod 8` evaluation for the integer lift `X ^ n + X ^ k + 1 ∈ ℤ[X]`. -/
theorem swan_trinomial_odd_n_mod8 {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hn_odd : n % 2 = 1) :
    ((Polynomial.X : Polynomial ℤ) ^ n + Polynomial.C 1 * Polynomial.X ^ k +
        Polynomial.C 1).discr % 8 = 5 ↔
      (if 2 * n % (if k % 2 = 0 then k else n - k) ≠ 0 then decide (n % 8 = 3 ∨ n % 8 = 5)
       else decide (n % 8 = 1 ∨ n % 8 = 7)) = true := by
  set fZ : Polynomial ℤ := Polynomial.X ^ n + Polynomial.C 1 * Polynomial.X ^ k + Polynomial.C 1
  set ke : ℕ := if k % 2 = 0 then k else n - k
  obtain ⟨hd_pos, hdn, hdk, hngt, hk₁_pos, hcop⟩ := gcd_div_props hk hkn
  obtain ⟨hd_odd, hn₁_mod, _⟩ := gcd_odd_and_div_mod_two (n := n) (k := k) (by omega)
  set d := Nat.gcd n k
  set n₁ := n / d
  set k₁ := k / d
  have hn₁_odd : n₁ % 2 = 1 := hn₁_mod.trans hn_odd
  -- Step 1: reduce the divisibility test `ke ∣ 2 * n` to `ke₁ = 2` on the coprime quotients.
  let ke₁ : ℕ := if k % 2 = 0 then k₁ else n₁ - k₁
  have hke_even : ke % 2 = 0 := by
    dsimp only [ke]
    split_ifs <;> omega
  have hke_eq : d * ke₁ = ke := by
    dsimp only [ke, ke₁]
    split_ifs
    · exact hdk
    · rw [Nat.mul_sub, hdn, hdk]
  have hke₁_even : ke₁ % 2 = 0 := by
    have hdke : (d * ke₁) % 2 = 0 := by
      rw [hke_eq]
      exact hke_even
    rw [Nat.mul_mod, hd_odd] at hdke
    omega
  have hke₁_ge2 : 2 ≤ ke₁ := by
    have hpos : 1 ≤ ke₁ := by
      dsimp only [ke₁]
      split_ifs <;> omega
    omega
  have hdiv_iff : 2 * n % ke = 0 ↔ ke₁ = 2 := by
    constructor
    · intro h0
      have hdvd : ke ∣ 2 * n := Nat.dvd_of_mod_eq_zero h0
      have h2dn : 2 * (d * n₁) = d * (2 * n₁) := by ring
      have hdvd₁ : ke₁ ∣ 2 * n₁ := by
        rw [← hke_eq, ← hdn, h2dn] at hdvd
        exact (Nat.mul_dvd_mul_iff_left hd_pos).mp hdvd
      have hcop_ke : Nat.Coprime ke₁ n₁ := by
        dsimp only [ke₁]
        split_ifs
        · exact hcop.symm
        · rw [Nat.coprime_comm]
          exact (Nat.coprime_self_sub_right hngt.le).mpr hcop
      have hle2 : ke₁ ≤ 2 := Nat.le_of_dvd (by decide) (hcop_ke.dvd_of_dvd_mul_right hdvd₁)
      omega
    · intro heq2
      refine Nat.mod_eq_zero_of_dvd ?_
      rw [← hke_eq, heq2, ← hdn]
      exact ⟨n₁, by ring⟩
  -- Step 2: evaluate the discriminant mod `8`; the second term contributes `4` iff `ke₁ = 2`.
  have hsecond_mod8 : (((n - k : ℕ) : ℤ) ^ (n₁ - k₁) * (k : ℤ) ^ k₁) % 8 =
      if ke₁ = 2 then 4 else 0 := by
    by_cases hk2 : k % 2 = 0
    · have hke₁_v : ke₁ = k₁ := by simp [ke₁, hk2]
      rw [mul_comm, hke₁_v]
      exact swan_odd_n_second_term_mod8 hd_odd hk2 (by omega) (hke₁_v ▸ hke₁_even)
        (hke₁_v ▸ hke₁_ge2) hdk.symm
    · have hke_v : ke = n - k := by simp [ke, hk2]
      have hke₁_v : ke₁ = n₁ - k₁ := by simp [ke₁, hk2]
      rw [hke₁_v]
      exact swan_odd_n_second_term_mod8 hd_odd (by omega) (by omega) (hke₁_v ▸ hke₁_even)
        (hke₁_v ▸ hke₁_ge2) (hke_v ▸ hke₁_v ▸ hke_eq.symm)
  have hdiscZ : fZ.discr = (-1 : ℤ) ^ (n * (n - 1) / 2) *
      ((n : ℤ) ^ n₁ + (-1 : ℤ) ^ (n₁ - 1) * ((n - k : ℕ) : ℤ) ^ (n₁ - k₁) * (k : ℤ) ^ k₁) ^ d := by
    simpa [fZ] using discr_trinomial_general (R := ℤ) hk hkn 1 1
  have hsign_n1 : (-1 : ℤ) ^ (n₁ - 1) = 1 :=
    (Nat.even_iff.mpr (by omega : (n₁ - 1) % 2 = 0)).neg_one_pow
  have hdisc_mod8 : fZ.discr % 8 =
      ((-1 : ℤ) ^ (n * (n - 1) / 2) * ((n : ℤ) + if ke₁ = 2 then 4 else 0)) % 8 := by
    rw [hdiscZ, hsign_n1, one_mul]
    have hbase_mod8 : ((n : ℤ) ^ n₁ + ((n - k : ℕ) : ℤ) ^ (n₁ - k₁) * (k : ℤ) ^ k₁) % 8 =
        ((n : ℤ) + if ke₁ = 2 then 4 else 0) % 8 := by
      rw [Int.add_emod, odd_int_pow_mod_eight (by omega) hn₁_odd, hsecond_mod8]
      split_ifs <;> omega
    have hbase_odd : ((n : ℤ) ^ n₁ + ((n - k : ℕ) : ℤ) ^ (n₁ - k₁) * (k : ℤ) ^ k₁) % 2 = 1 := by
      have h28 : ∀ a : ℤ, a % 2 = (a % 8) % 2 := fun a => by omega
      rw [h28, hbase_mod8]
      split_ifs <;> omega
    rw [Int.mul_emod, odd_int_pow_mod_eight hbase_odd hd_odd, hbase_mod8, ← Int.mul_emod]
  have hsign_tri : (-1 : ℤ) ^ (n * (n - 1) / 2) = if n % 8 = 3 ∨ n % 8 = 7 then -1 else 1 := by
    split_ifs with h
    · exact (Nat.odd_iff.mpr (by rw [tri_half_mod_two_of_odd hn_odd, ite_eq_left h])).neg_one_pow
    · exact (Nat.even_iff.mpr (by rw [tri_half_mod_two_of_odd hn_odd, ite_eq_right h])).neg_one_pow
  rw [hdisc_mod8, hsign_tri]
  by_cases hke2 : 2 * n % ke ≠ 0
  · have hne2 : ke₁ ≠ 2 := fun h => hke2 (hdiv_iff.mpr h)
    rw [ite_eq_left hke2, ite_eq_right hne2, add_zero, decide_eq_true_iff]
    split_ifs <;> omega
  · have heq2 : ke₁ = 2 := hdiv_iff.mp (not_not.mp hke2)
    rw [ite_eq_right hke2, ite_eq_left heq2, decide_eq_true_iff]
    split_ifs <;> omega

end Cslib.FieldTheory.OreStickelberger
