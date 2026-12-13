/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.MinimalAxioms
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Data.Fintype.Card

import CslibFrontier.Foundations.Algebra.HurwitzRadon.PfisterForms
import CslibFrontier.Tactic.SumRing
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Pfister's Power-of-Two Stufe Theorem and Concrete Field Classifications

This module formalizes A. Pfister's (1965) Stufe (level) theorem proving that in every field `K`,
the least `s₀` for which `-1` is a sum of `s₀` squares is always a power of `2`, together with
complete Stufe classifications for all finite fields (`1` or `2`), all linearly ordered fields and
`ℚ` (`∞`), and the explicit imaginary quadratic field `ℚ(√(-7))` realizing exact Stufe `4 = 2 ^ 2`.

## Main definitions

* `Cslib.Algebra.HurwitzRadonPfister.IsNegOneSumOfSquares`: predicate stating that `-1` is a sum of
  `s` squares in a commutative ring.
* `Cslib.Algebra.HurwitzRadonPfister.RatSqrtNegSeven`,
  `Cslib.Algebra.HurwitzRadonPfister.instFieldRatSqrtNegSeven`: computable field model of
  `ℚ(√(-7))` represented as `(re, im) : ℚ × ℚ` with `ω² = -7`.

## Main results

* `Cslib.Algebra.HurwitzRadonPfister.pfister_stufe_eq_two_pow`: Pfister's (1965) power-of-`2` Stufe
  theorem over every field `K`.
* `Cslib.Algebra.HurwitzRadonPfister.stufe_finiteField_classification`: complete finite-field Stufe
  classification (`1` when `ringChar F = 2 ∨ |F| % 4 = 1`, `2` when `|F| % 4 = 3`).
* `Cslib.Algebra.HurwitzRadonPfister.not_exists_isNegOneSumOfSquares_ordered_and_rat`: infinite
  Stufe in every linearly ordered field and in `ℚ`.
* `Cslib.Algebra.HurwitzRadonPfister.ratSqrtNegSeven_field_laws`: public field-operation equations
  for `instFieldRatSqrtNegSeven`.
* `Cslib.Algebra.HurwitzRadonPfister.stufe_ratSqrtNegSeven_eq_four`: exact Stufe `4 = 2 ^ 2` for
  `ℚ(√(-7))`, proved via `2`-adic Hensel lifting of `√(-7)` and `2`-adic descent on sums of three
  squares.

## Implementation notes

* `stufe_finiteField_classification` reuses Mathlib's `FiniteField.isSquare_neg_one_iff` for the
  `s₀ = 1` vs `s₀ > 1` split and `CharP.sq_add_sq` for the `s₀ = 2` representation when
  `|F| % 4 = 3`.
* `RatSqrtNegSeven` is defined directly as a concrete `ℚ × ℚ` structure so it remains computable
  and `[Fact]`-free; `ratSqrtNegSeven_field_laws` exposes its basic field equations to external
  `module` clients.

## References

* A. Pfister, *Zur Darstellung von `-1` als Summe von Quadraten in einem Körper*,
  J. London Math. Soc. 40 (1965), 159–165.
* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Graduate Studies in Mathematics 67,
  Amer. Math. Soc., 2005 (Ch. XI).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.HurwitzRadonPfister

open scoped BigOperators

universe u

/-! ### 1. Pfister's (1965) power-of-`2` Stufe theorem and finite/ordered classifications -/

/-- Predicate stating that `-1` is a sum of `s` squares in `K`. -/
@[expose] def IsNegOneSumOfSquares (K : Type u) [CommRing K] (s : ℕ) : Prop :=
  ∃ a : Fin s → K, ∑ i : Fin s, a i ^ 2 = -1

private theorem not_isNegOneSumOfSquares_zero (K : Type u) [CommRing K] [Nontrivial K] :
    ¬ IsNegOneSumOfSquares K 0 := by
  rintro ⟨a, ha⟩
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at ha
  exact zero_ne_one (neg_eq_zero.mp ha.symm).symm

/-- A. Pfister's (1965) Stufe (level) theorem: in every field `K`, if `s₀` is the least number of
squares summing to `-1`, then `1 ≤ s₀` and `s₀ = 2 ^ m` for some `m : ℕ`. -/
theorem pfister_stufe_eq_two_pow {K : Type u} [Field K] {s₀ : ℕ}
    (hs : IsNegOneSumOfSquares K s₀)
    (hmin : ∀ t : ℕ, t < s₀ → ¬ IsNegOneSumOfSquares K t) :
    1 ≤ s₀ ∧ ∃ m : ℕ, s₀ = 2 ^ m := by
  have hs_pos : 1 ≤ s₀ := by
    by_contra h0
    have hs0 : s₀ = 0 := by omega
    subst hs0
    exact not_isNegOneSumOfSquares_zero K hs
  refine ⟨hs_pos, Nat.log 2 s₀, ?_⟩
  set m := Nat.log 2 s₀
  have hle : 2 ^ m ≤ s₀ := Nat.pow_log_le_self 2 (by omega)
  have hlt : s₀ < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) s₀
  by_contra hne
  have hstrict : 2 ^ m < s₀ := by omega
  have hpow_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  obtain ⟨a, ha⟩ := hs
  -- Split `1 + ∑_{i < s₀} a_i² = 0` into two sums `X, Y` of `2 ^ m` squares
  let k := 2 ^ m - 1
  have hk1 : k + 1 = 2 ^ m := by omega
  have hrem_le : s₀ - k ≤ 2 ^ m := by
    rw [pow_succ, mul_two] at hlt
    omega
  have hv_split : (s₀ - k) + (2 ^ m - (s₀ - k)) = 2 ^ m := by omega
  let eU : Fin (k + 1) ≃ Fin (2 ^ m) := finCongr hk1
  let eV : Fin ((s₀ - k) + (2 ^ m - (s₀ - k))) ≃ Fin (2 ^ m) := finCongr hv_split
  let u : Fin (2 ^ m) → K :=
    fun i => Fin.cases (1 : K) (fun t : Fin k => a ⟨t.val, by omega⟩) (eU.symm i)
  let v : Fin (2 ^ m) → K :=
    fun j => Fin.addCases (fun t : Fin (s₀ - k) => a ⟨k + t.val, by omega⟩) (fun _ => (0 : K))
      (eV.symm j)
  set X : K := ∑ i : Fin (2 ^ m), u i ^ 2
  set Y : K := ∑ j : Fin (2 ^ m), v j ^ 2
  have hX_eq : X = 1 + ∑ t : Fin k, a ⟨t.val, by omega⟩ ^ 2 := by
    change (∑ i : Fin (2 ^ m), u i ^ 2) = _
    rw [← Equiv.sum_comp eU]
    simp [u, Fin.sum_univ_succ]
  have hY_eq : Y = ∑ t : Fin (s₀ - k), a ⟨k + t.val, by omega⟩ ^ 2 := by
    change (∑ j : Fin (2 ^ m), v j ^ 2) = _
    rw [← Equiv.sum_comp eV]
    simp [v, Fin.sum_univ_add]
  have hsplit_a : (∑ t : Fin k, a ⟨t.val, by omega⟩ ^ 2) +
      (∑ t : Fin (s₀ - k), a ⟨k + t.val, by omega⟩ ^ 2) = ∑ i : Fin s₀, a i ^ 2 := by
    have hs_eq : k + (s₀ - k) = s₀ := by omega
    rw [← Equiv.sum_comp (finCongr hs_eq), Fin.sum_univ_add]
    rfl
  have hXY : X + Y = 0 := by
    rw [hX_eq, hY_eq, add_assoc, hsplit_a, ha, add_neg_cancel]
  have hXne : X ≠ 0 := by
    intro hX0
    rw [hX_eq] at hX0
    exact hmin k (by omega) ⟨fun t => a ⟨t.val, by omega⟩, eq_neg_of_add_eq_zero_right hX0⟩
  -- Apply `2 ^ m`-square product closure to `X` and `Y = -X` to contradict minimality of `s₀`
  obtain ⟨c, hc⟩ := pfister_two_pow_sum_sq_mul m u v
  have hY_neg : Y = -X := eq_neg_of_add_eq_zero_right hXY
  have hcsum : (∑ j : Fin (2 ^ m), (c j * X⁻¹) ^ 2) = -1 := by
    have hpull : (∑ j : Fin (2 ^ m), (c j * X⁻¹) ^ 2) =
        (∑ j : Fin (2 ^ m), c j ^ 2) * (X⁻¹) ^ 2 := by sum_ring [mul_pow]
    rw [hpull, ← hc]
    change (X * Y) * (X⁻¹) ^ 2 = -1
    rw [hY_neg]
    field_simp
  exact hmin (2 ^ m) hstrict ⟨fun j => c j * X⁻¹, hcsum⟩

/-- Complete finite-field Stufe classification: in every finite field `F`, the minimal `s₀` with
`IsNegOneSumOfSquares F s₀` equals `1` if `ringChar F = 2 ∨ |F| % 4 = 1`, and equals `2` if
`|F| % 4 = 3` (exhausting all finite fields). -/
theorem stufe_finiteField_classification {F : Type u} [Field F] [Fintype F] :
    (ringChar F = 2 ∨ Fintype.card F % 4 = 1 ∨ Fintype.card F % 4 = 3) ∧
    (ringChar F = 2 ∨ Fintype.card F % 4 = 1 →
      IsNegOneSumOfSquares F 1 ∧ ¬ IsNegOneSumOfSquares F 0) ∧
    (Fintype.card F % 4 = 3 →
      IsNegOneSumOfSquares F 2 ∧ ∀ t : ℕ, t < 2 → ¬ IsNegOneSumOfSquares F t) := by
  have hnot0 : ¬ IsNegOneSumOfSquares F 0 := not_isNegOneSumOfSquares_zero F
  obtain ⟨n, hp, hn⟩ := FiniteField.card F (ringChar F)
  have hcases : ringChar F = 2 ∨ Fintype.card F % 4 = 1 ∨ Fintype.card F % 4 = 3 := by
    by_cases h2 : ringChar F = 2
    · exact Or.inl h2
    · have hodd_p : ringChar F % 2 = 1 := (Nat.Prime.eq_two_or_odd hp).resolve_left h2
      have hodd_q : Fintype.card F % 2 = 1 := by
        rw [hn, Nat.pow_mod, hodd_p, one_pow]
        decide
      omega
  refine ⟨hcases, fun h => ⟨?_, hnot0⟩, fun hmod3 => ⟨?_, ?_⟩⟩
  · have hne3 : Fintype.card F % 4 ≠ 3 := by
      rcases h with h2 | hmod1
      · rw [h2] at hn
        have heven : Fintype.card F % 2 = 0 := by
          rw [hn]
          exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 n.ne_zero)
        omega
      · omega
    obtain ⟨x, hx⟩ := FiniteField.isSquare_neg_one_iff.mpr hne3
    refine ⟨fun _ => x, ?_⟩
    simp [sq, hx.symm]
  · have : NeZero (ringChar F) := ⟨hp.ne_zero⟩
    have : CharP F (ringChar F) := ringChar.charP F
    obtain ⟨x, y, hxy⟩ := CharP.sq_add_sq F (ringChar F) (-1)
    refine ⟨![(x : F), (y : F)], ?_⟩
    simpa [Fin.sum_univ_two] using hxy
  · intro t ht
    have ht01 : t = 0 ∨ t = 1 := by omega
    rcases ht01 with rfl | rfl
    · exact hnot0
    · rintro ⟨a, ha⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, sq] at ha
      exact (FiniteField.isSquare_neg_one_iff.mp ⟨a 0, ha.symm⟩) hmod3

private theorem not_exists_isNegOneSumOfSquares_ordered (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : ¬ ∃ s : ℕ, IsNegOneSumOfSquares K s := by
  rintro ⟨s, a, ha⟩
  have hnn : (0 : K) ≤ ∑ i : Fin s, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (a i)
  rw [ha] at hnn
  exact not_lt_of_ge hnn (neg_lt_zero.mpr zero_lt_one)

/-- Formally real / linearly ordered field contrast: `-1` is never a sum of squares in any
linearly ordered field, and in particular `¬ ∃ s, IsNegOneSumOfSquares ℚ s`. -/
theorem not_exists_isNegOneSumOfSquares_ordered_and_rat :
    (∀ (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      ¬ ∃ s : ℕ, IsNegOneSumOfSquares K s) ∧
    ¬ ∃ s : ℕ, IsNegOneSumOfSquares ℚ s :=
  ⟨fun K _ _ _ => not_exists_isNegOneSumOfSquares_ordered K,
   not_exists_isNegOneSumOfSquares_ordered ℚ⟩

/-! ### 2. Concrete Stufe-`4` realization: the imaginary quadratic field `ℚ(√(-7))` -/

/-- The imaginary quadratic field `ℚ(√(-7))` represented explicitly as pairs `(re, im) : ℚ × ℚ`
with `(a + b ω)(c + d ω) = (a c - 7 b d) + (a d + b c) ω` (`ω² = -7`). -/
structure RatSqrtNegSeven where
  /-- Rational part. -/
  re : ℚ
  /-- Coefficient of `√(-7)`. -/
  im : ℚ
  deriving DecidableEq

/-- Field structure on `RatSqrtNegSeven` (`ℚ(√(-7))`),
since `re² + 7 im² > 0` for `(re, im) ≠ 0`. -/
instance instFieldRatSqrtNegSeven : Field RatSqrtNegSeven :=
  letI : Zero RatSqrtNegSeven := ⟨⟨0, 0⟩⟩
  letI : One RatSqrtNegSeven := ⟨⟨1, 0⟩⟩
  letI : Add RatSqrtNegSeven := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
  letI : Neg RatSqrtNegSeven := ⟨fun x => ⟨-x.re, -x.im⟩⟩
  letI : Mul RatSqrtNegSeven :=
    ⟨fun x y => ⟨x.re * y.re - 7 * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
  letI : Inv RatSqrtNegSeven := ⟨fun x =>
    let d := x.re ^ 2 + 7 * x.im ^ 2
    ⟨x.re / d, -x.im / d⟩⟩
  have hzero : (0 : RatSqrtNegSeven) = ⟨0, 0⟩ := rfl
  have hone : (1 : RatSqrtNegSeven) = ⟨1, 0⟩ := rfl
  have hadd : ∀ x y : RatSqrtNegSeven, x + y = ⟨x.re + y.re, x.im + y.im⟩ := fun _ _ => rfl
  have hneg : ∀ x : RatSqrtNegSeven, -x = ⟨-x.re, -x.im⟩ := fun _ => rfl
  have hmul : ∀ x y : RatSqrtNegSeven,
      x * y = ⟨x.re * y.re - 7 * x.im * y.im, x.re * y.im + x.im * y.re⟩ := fun _ _ => rfl
  have hinv : ∀ x : RatSqrtNegSeven,
      x⁻¹ = ⟨x.re / (x.re ^ 2 + 7 * x.im ^ 2), -x.im / (x.re ^ 2 + 7 * x.im ^ 2)⟩ := fun _ => rfl
  Field.ofMinimalAxioms RatSqrtNegSeven
    (add_assoc := fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ => by
      simp only [hadd]
      exact congrArg₂ RatSqrtNegSeven.mk (by ring) (by ring))
    (zero_add := fun ⟨_, _⟩ => by
      simp only [hzero, hadd]
      exact congrArg₂ RatSqrtNegSeven.mk (by ring) (by ring))
    (neg_add_cancel := fun ⟨_, _⟩ => by
      simp only [hneg, hadd, hzero]
      exact congrArg₂ RatSqrtNegSeven.mk (by ring) (by ring))
    (mul_assoc := fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ => by
      simp only [hmul]
      exact congrArg₂ RatSqrtNegSeven.mk (by ring) (by ring))
    (mul_comm := fun ⟨_, _⟩ ⟨_, _⟩ => by
      simp only [hmul]
      exact congrArg₂ RatSqrtNegSeven.mk (by ring) (by ring))
    (one_mul := fun ⟨_, _⟩ => by
      simp only [hone, hmul]
      exact congrArg₂ RatSqrtNegSeven.mk (by ring) (by ring))
    (mul_inv_cancel := fun ⟨ar, ai⟩ ha => by
      have hd : ar ^ 2 + 7 * ai ^ 2 ≠ 0 := by
        intro h0
        have har : 0 ≤ ar ^ 2 := sq_nonneg ar
        have hai : 0 ≤ ai ^ 2 := sq_nonneg ai
        have hr0 : ar = 0 := sq_eq_zero_iff.mp (by linarith)
        have hi0 : ai = 0 := sq_eq_zero_iff.mp (by linarith)
        subst hr0
        subst hi0
        exact ha rfl
      simp only [hinv, hmul, hone]
      apply congrArg₂ RatSqrtNegSeven.mk
      · field_simp
        ring
      · field_simp
        ring)
    (inv_zero := by
      simp only [hzero, hinv]
      exact congrArg₂ RatSqrtNegSeven.mk (by norm_num) (by norm_num))
    (left_distrib := fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ => by
      simp only [hadd, hmul]
      exact congrArg₂ RatSqrtNegSeven.mk (by ring) (by ring))
    (exists_pair_ne := ⟨⟨0, 0⟩, ⟨1, 0⟩, by decide⟩)

/-- Public field-operation laws pinning `instFieldRatSqrtNegSeven` (`ℚ(√(-7))`, `ω² = -7`). -/
theorem ratSqrtNegSeven_field_laws (x y : RatSqrtNegSeven) :
    (0 : RatSqrtNegSeven) = ⟨0, 0⟩ ∧
    (1 : RatSqrtNegSeven) = ⟨1, 0⟩ ∧
    x + y = ⟨x.re + y.re, x.im + y.im⟩ ∧
    x * y = ⟨x.re * y.re - 7 * x.im * y.im, x.re * y.im + x.im * y.re⟩ ∧
    (⟨0, 1⟩ : RatSqrtNegSeven) ^ 2 = -7 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  have h1 : (1 : RatSqrtNegSeven) = ⟨1, 0⟩ := rfl
  have hadd : ∀ a b : RatSqrtNegSeven, a + b = ⟨a.re + b.re, a.im + b.im⟩ := fun _ _ => rfl
  have hmul : ∀ a b : RatSqrtNegSeven,
      a * b = ⟨a.re * b.re - 7 * a.im * b.im, a.re * b.im + a.im * b.re⟩ := fun _ _ => rfl
  have h7 : (7 : RatSqrtNegSeven) = ⟨7, 0⟩ := by
    have h : (7 : RatSqrtNegSeven) = 1 + 1 + 1 + 1 + 1 + 1 + 1 := by norm_num
    rw [h, h1]
    simp only [hadd]
    exact congrArg₂ RatSqrtNegSeven.mk (by norm_num) (by norm_num)
  have hsq : (⟨0, 1⟩ : RatSqrtNegSeven) ^ 2 = ⟨-7, 0⟩ := by
    rw [sq, hmul]
    exact congrArg₂ RatSqrtNegSeven.mk (by norm_num) (by norm_num)
  rw [hsq, h7]
  apply eq_neg_of_add_eq_zero_left
  rw [hadd]
  exact congrArg₂ RatSqrtNegSeven.mk (by norm_num) (by norm_num)

private theorem hensel_sqrt_neg_seven :
    ∀ k : ℕ, ∃ r : ℤ, (2 ^ (k + 3) : ℤ) ∣ r ^ 2 + 7 ∧ r % 2 = 1 := by
  intro k
  induction k with
  | zero => exact ⟨3, ⟨2, by norm_num⟩, by decide⟩
  | succ k ih =>
    obtain ⟨r, ⟨q, hq⟩, hr_odd⟩ := ih
    by_cases hq_even : q % 2 = 0
    · refine ⟨r, ⟨q / 2, ?_⟩, hr_odd⟩
      have h2q : 2 * (q / 2) = q := by omega
      have hexp : k + 1 + 3 = (k + 3) + 1 := by omega
      calc
        r ^ 2 + 7 = 2 ^ (k + 3) * (2 * (q / 2)) := by rw [h2q, hq]
        _ = 2 ^ (k + 1 + 3) * (q / 2) := by
          rw [hexp, pow_succ]
          ring
    · refine ⟨r + 2 ^ (k + 2), ?_, ?_⟩
      · refine ⟨(q + r) / 2 + 2 ^ k, ?_⟩
        have h1 : (2 : ℤ) ^ (k + 2) * 2 = 2 ^ (k + 3) := (pow_succ (2 : ℤ) (k + 2)).symm
        have h2 : (2 : ℤ) ^ (k + 2) * 2 ^ (k + 2) = 2 ^ (k + 4) * 2 ^ k := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        have hexp : k + 1 + 3 = k + 4 := by omega
        have h2qr : 2 * ((q + r) / 2) = q + r := by omega
        have hp : (2 : ℤ) ^ (k + 4) = 2 ^ (k + 3) * 2 := by rw [pow_succ]
        rw [hexp]
        calc
          (r + 2 ^ (k + 2)) ^ 2 + 7 =
              (r ^ 2 + 7) + ((2 : ℤ) ^ (k + 2) * 2) * r + (2 : ℤ) ^ (k + 2) * 2 ^ (k + 2) := by
            ring
          _ = 2 ^ (k + 3) * q + 2 ^ (k + 3) * r + 2 ^ (k + 4) * 2 ^ k := by rw [hq, h1, h2]
          _ = 2 ^ (k + 3) * (2 * ((q + r) / 2)) + 2 ^ (k + 4) * 2 ^ k := by
            rw [h2qr]
            ring
          _ = 2 ^ (k + 4) * ((q + r) / 2 + 2 ^ k) := by
            rw [hp]
            ring
      · have hpow_even : (2 ^ (k + 2) : ℤ) % 2 = 0 := by
          rw [pow_succ]
          omega
        omega

private theorem two_dvd_of_eight_dvd_sum_three_sq {u v w : ℤ}
    (h : (8 : ℤ) ∣ u ^ 2 + v ^ 2 + w ^ 2) :
    (2 : ℤ) ∣ u ∧ (2 : ℤ) ∣ v ∧ (2 : ℤ) ∣ w := by
  have hsq : ∀ x : ℤ,
      (x % 2 = 0 → x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 4) ∧ (x % 2 = 1 → x ^ 2 % 8 = 1) := fun x => by
    have hdiv : x = 4 * (x / 4) + x % 4 := (Int.mul_ediv_add_emod x 4).symm
    have hge : 0 ≤ x % 4 := Int.emod_nonneg x (by decide)
    have hlt : x % 4 < 4 := Int.emod_lt_of_pos x (by decide)
    have hexp : x ^ 2 = 8 * (2 * (x / 4) ^ 2 + (x / 4) * (x % 4)) + (x % 4) ^ 2 := by
      calc
        x ^ 2 = (4 * (x / 4) + x % 4) ^ 2 := by rw [← hdiv]
        _ = 8 * (2 * (x / 4) ^ 2 + (x / 4) * (x % 4)) + (x % 4) ^ 2 := by ring
    have hcases : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases hcases with hx | hx | hx | hx <;>
      · rw [hx] at hexp
        constructor <;> intro hm <;> omega
  have hmod : (u ^ 2 + v ^ 2 + w ^ 2) % 8 = 0 := Int.emod_eq_zero_of_dvd h
  have hu2 : u % 2 = 0 ∨ u % 2 = 1 := by omega
  have hv2 : v % 2 = 0 ∨ v % 2 = 1 := by omega
  have hw2 : w % 2 = 0 ∨ w % 2 = 1 := by omega
  rcases hu2 with hu0 | hu1 <;> rcases hv2 with hv0 | hv1 <;> rcases hw2 with hw0 | hw1
  · exact ⟨Int.dvd_of_emod_eq_zero hu0, Int.dvd_of_emod_eq_zero hv0, Int.dvd_of_emod_eq_zero hw0⟩
  · have h3 := (hsq w).right hw1
    rcases (hsq u).left hu0 with h1 | h1 <;> rcases (hsq v).left hv0 with h2 | h2 <;> omega
  · have h2 := (hsq v).right hv1
    rcases (hsq u).left hu0 with h1 | h1 <;> rcases (hsq w).left hw0 with h3 | h3 <;> omega
  · have h2 := (hsq v).right hv1
    have h3 := (hsq w).right hw1
    rcases (hsq u).left hu0 with h1 | h1 <;> omega
  · have h1 := (hsq u).right hu1
    rcases (hsq v).left hv0 with h2 | h2 <;> rcases (hsq w).left hw0 with h3 | h3 <;> omega
  · have h1 := (hsq u).right hu1
    have h3 := (hsq w).right hw1
    rcases (hsq v).left hv0 with h2 | h2 <;> omega
  · have h1 := (hsq u).right hu1
    have h2 := (hsq v).right hv1
    rcases (hsq w).left hw0 with h3 | h3 <;> omega
  · have h1 := (hsq u).right hu1
    have h2 := (hsq v).right hv1
    have h3 := (hsq w).right hw1
    omega

private theorem two_pow_dvd_of_sum_three_sq :
    ∀ (k : ℕ) (u v w : ℤ),
      (2 ^ (2 * k + 3) : ℤ) ∣ u ^ 2 + v ^ 2 + w ^ 2 → (2 ^ (k + 1) : ℤ) ∣ w := by
  intro k
  induction k with
  | zero =>
    intro u v w h
    obtain ⟨_, _, hw⟩ := two_dvd_of_eight_dvd_sum_three_sq h
    exact hw
  | succ k ih =>
    intro u v w h
    have h8 : (8 : ℤ) ∣ u ^ 2 + v ^ 2 + w ^ 2 :=
      dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : 3 ≤ 2 * (k + 1) + 3)) h
    obtain ⟨⟨u', rfl⟩, ⟨v', rfl⟩, ⟨w', rfl⟩⟩ := two_dvd_of_eight_dvd_sum_three_sq h8
    have h4 : (2 ^ (2 * k + 3) : ℤ) ∣ u' ^ 2 + v' ^ 2 + w' ^ 2 := by
      have hfactor : (2 * u') ^ 2 + (2 * v') ^ 2 + (2 * w') ^ 2 =
          4 * (u' ^ 2 + v' ^ 2 + w' ^ 2) := by ring
      have hexp : 2 * (k + 1) + 3 = (2 * k + 3) + 2 := by omega
      have hpow : (2 ^ (2 * (k + 1) + 3) : ℤ) = 4 * 2 ^ (2 * k + 3) := by
        rw [hexp, pow_add]
        ring
      rw [hfactor, hpow] at h
      exact (mul_dvd_mul_iff_left (by decide : (4 : ℤ) ≠ 0)).mp h
    obtain ⟨q, hq⟩ := ih u' v' w' h4
    refine ⟨q, ?_⟩
    rw [hq, pow_succ']
    ring

/-- Concrete Stufe-`4` field realization: `ℚ(√(-7))` has exact Stufe `s₀ = 4 = 2 ^ 2`
(`(ω/7)² + (ω/7)² + (2 ω/7)² + (ω/7)² = -1`, while `-1` is not a sum of `≤ 3` squares). -/
theorem stufe_ratSqrtNegSeven_eq_four :
    IsNegOneSumOfSquares RatSqrtNegSeven 4 ∧
    ∀ t : ℕ, t < 4 → ¬ IsNegOneSumOfSquares RatSqrtNegSeven t := by
  have hadd : ∀ a b : RatSqrtNegSeven, a + b = ⟨a.re + b.re, a.im + b.im⟩ := fun _ _ => rfl
  have hmul : ∀ a b : RatSqrtNegSeven,
      a * b = ⟨a.re * b.re - 7 * a.im * b.im, a.re * b.im + a.im * b.re⟩ := fun _ _ => rfl
  have hneg1 : (-1 : RatSqrtNegSeven) = ⟨-1, 0⟩ := rfl
  refine ⟨?_, ?_⟩
  -- Explicit 4-square witness for `-1` in `ℚ(√(-7))`
  · refine ⟨![⟨0, 1 / 7⟩, ⟨0, 1 / 7⟩, ⟨0, 2 / 7⟩, ⟨0, 1 / 7⟩], ?_⟩
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sq, hmul, hadd, hneg1]
    exact congrArg₂ RatSqrtNegSeven.mk (by norm_num) (by norm_num)
  -- Rule out sums of `2` squares by `2`-adic Hensel lifting and descent on 3 integer squares
  · have hno2 : ¬ IsNegOneSumOfSquares RatSqrtNegSeven 2 := by
      rintro ⟨x, hx⟩
      rw [Fin.sum_univ_two] at hx
      let x0 := x 0
      let x1 := x 1
      let dNat : ℕ := x0.re.den * x0.im.den * x1.re.den * x1.im.den
      have hd_pos : 1 ≤ dNat :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos x0.re.den_pos x0.im.den_pos) x1.re.den_pos)
          x1.im.den_pos
      let a : ℤ := x0.re.num * (x0.im.den * x1.re.den * x1.im.den : ℕ)
      let b : ℤ := x0.im.num * (x0.re.den * x1.re.den * x1.im.den : ℕ)
      let c : ℤ := x1.re.num * (x0.re.den * x0.im.den * x1.im.den : ℕ)
      let e : ℤ := x1.im.num * (x0.re.den * x0.im.den * x1.re.den : ℕ)
      let d : ℤ := (dNat : ℤ)
      have hclr : ∀ (q : ℚ) (m : ℕ), q.den * m = dNat →
          ((q.num * (m : ℤ) : ℤ) : ℚ) = q * (d : ℚ) := fun q m hdm => by
        have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        calc
          ((q.num * (m : ℤ) : ℤ) : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) * ((q.den : ℚ) * (m : ℚ)) := by
            push_cast
            field_simp
          _ = q * ((q.den * m : ℕ) : ℚ) := by
            rw [Rat.num_div_den]
            push_cast
            rfl
          _ = q * (d : ℚ) := by
            rw [hdm]
            simp [d]
      have ha_q : (a : ℚ) = x0.re * (d : ℚ) := hclr x0.re _ (by ring)
      have hb_q : (b : ℚ) = x0.im * (d : ℚ) := hclr x0.im _ (by ring)
      have hc_q : (c : ℚ) = x1.re * (d : ℚ) := hclr x1.re _ (by ring)
      have he_q : (e : ℚ) = x1.im * (d : ℚ) := hclr x1.im _ (by ring)
      have hre_q : (x0.re * x0.re - 7 * x0.im * x0.im) + (x1.re * x1.re - 7 * x1.im * x1.im) =
          -1 := by
        simpa only [sq, hmul, hadd, hneg1] using congrArg RatSqrtNegSeven.re hx
      have him_q : (x0.re * x0.im + x0.im * x0.re) + (x1.re * x1.im + x1.im * x1.re) = 0 := by
        simpa only [sq, hmul, hadd, hneg1] using congrArg RatSqrtNegSeven.im hx
      have hre_int : a ^ 2 + c ^ 2 - 7 * (b ^ 2 + e ^ 2) + d ^ 2 = 0 := by
        apply Int.cast_injective (α := ℚ)
        push_cast
        rw [ha_q, hb_q, hc_q, he_q]
        linear_combination (d : ℚ) ^ 2 * hre_q
      have him_int : a * b + c * e = 0 := by
        apply Int.cast_injective (α := ℚ)
        push_cast
        rw [ha_q, hb_q, hc_q, he_q]
        linear_combination ((d : ℚ) ^ 2 / 2) * him_q
      have hdvd_all : ∀ k : ℕ, (2 ^ (k + 1) : ℤ) ∣ d := by
        intro k
        obtain ⟨r, ⟨q, hq⟩, _⟩ := hensel_sqrt_neg_seven (2 * k)
        have hsum3 : (2 ^ (2 * k + 3) : ℤ) ∣ (a + b * r) ^ 2 + (c + e * r) ^ 2 + d ^ 2 := by
          refine ⟨(b ^ 2 + e ^ 2) * q, ?_⟩
          linear_combination hre_int + 2 * r * him_int + (b ^ 2 + e ^ 2) * hq
        exact two_pow_dvd_of_sum_three_sq k (a + b * r) (c + e * r) d hsum3
      have hle_big : (2 ^ (dNat + 1) : ℤ) ≤ d := Int.le_of_dvd (by positivity) (hdvd_all dNat)
      have hlt_int : (dNat : ℤ) < (2 ^ (dNat + 1) : ℤ) := by
        exact_mod_cast lt_trans Nat.lt_two_pow_self
          (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self dNat))
      omega
    -- Deduce `t < 4 → ¬ IsNegOneSumOfSquares RatSqrtNegSeven t` via Pfister's power-of-`2` theorem
    have hno0 : ¬ IsNegOneSumOfSquares RatSqrtNegSeven 0 :=
      not_isNegOneSumOfSquares_zero RatSqrtNegSeven
    have hno1 : ¬ IsNegOneSumOfSquares RatSqrtNegSeven 1 := by
      rintro ⟨a, ha⟩
      refine hno2 ⟨![a 0, 0], ?_⟩
      simpa [Fin.sum_univ_two] using ha
    have hno3 : ¬ IsNegOneSumOfSquares RatSqrtNegSeven 3 := by
      intro h3
      have hmin : ∀ u : ℕ, u < 3 → ¬ IsNegOneSumOfSquares RatSqrtNegSeven u := by
        intro u hu
        have hu_cases : u = 0 ∨ u = 1 ∨ u = 2 := by omega
        rcases hu_cases with rfl | rfl | rfl
        · exact hno0
        · exact hno1
        · exact hno2
      obtain ⟨_, m, hm⟩ := pfister_stufe_eq_two_pow h3 hmin
      have hm_lt : m < 2 := by
        by_contra hge
        have h4 : 4 ≤ 2 ^ m :=
          le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
        omega
      have hm_cases : m = 0 ∨ m = 1 := by omega
      rcases hm_cases with rfl | rfl <;> omega
    intro t ht
    have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases ht_cases with rfl | rfl | rfl | rfl
    · exact hno0
    · exact hno1
    · exact hno2
    · exact hno3

end Cslib.Algebra.HurwitzRadonPfister
