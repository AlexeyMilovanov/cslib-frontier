/-
Copyright (c) 2026 OpenAI, Aviv Bar Natan, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Aviv Bar Natan, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Order.SemiringSpectrum.Extension
import CslibFrontier.Foundations.Analysis.SpecificLimits.TensorPower
import Mathlib.Basic.NNReal.Basic

/-!
# Asymptotic comparison by the spectrum

Let `S` be an ordered commutative semiring in which every element is nonnegative and below a
natural number, and every nonzero element is at least `1`. For `y ≠ 0`, the inequality
`f x ≤ f y` holds at every point `f` of the spectrum exactly when the powers of `x` are below
those of `y` up to subexponential factors: for every `k` there is a constant `C` with
`x ^ (k * r) ≤ C * 2 ^ r * y ^ (k * r)` for all `r`
(`Cslib.SemiringSpectrum.forall_le_iff_pow_le_mul_pow`). Since `k` is arbitrary, the factor
`C * 2 ^ r` is `2 ^ (n / k + O(1))` at the power `n = k * r`. This is the comparison part of
Strassen's spectral characterization of the asymptotic preorder [Strassen1988, Corollary 2.6,
pp. 114–115, eqs. (2.17) and (2.19); the preorder is (2.7)–(2.10), pp. 109–110], stated by the
fixed-`k` power bound instead of Strassen's asymptotic preorder and without his topological
conclusion. It is derived from strict comparison
(`Cslib.SemiringSpectrum.exists_pow_le_mul_pow_of_lt`) applied to `x ^ k` and `2 * y ^ k`.

## Main results

* `Cslib.SemiringSpectrum.forall_le_iff_pow_le_mul_pow`.
* `Cslib.SemiringSpectrum.exists_le_apply_iff_pow_le`: a single spectral point witnesses
  an exponential lower bound with base greater than one on all powers.

## References

* [Strassen1988], Corollary 2.6, pp. 114–115, and (2.7)–(2.10), pp. 109–110
* [OpenAI2026EuclideanSpectrum], §2.4, Lemma 2.2 (strict comparison)
-/

public section

namespace Cslib.SemiringSpectrum

open scoped NNReal

variable {S : Type*} [CommSemiring S] [PartialOrder S] [IsOrderedRing S]

/-- **Spectral characterization of asymptotic comparison.** Let `S` be an ordered commutative
semiring in which every element is nonnegative and below a natural number, and every nonzero
element is at least `1`. For `y ≠ 0`, every point `f` of the spectrum has `f x ≤ f y` exactly
when for every `k` some constant `C` has `x ^ (k * r) ≤ C * 2 ^ r * y ^ (k * r)` for all `r`. -/
theorem forall_le_iff_pow_le_mul_pow (hzero : ∀ a : S, 0 ≤ a)
    (hunit : ∀ a : S, a ≠ 0 → 1 ≤ a) (hbound : ∀ a : S, ∃ n : ℕ, a ≤ n) {x y : S} (hy : y ≠ 0) :
    (∀ f : S →+* ℝ≥0, Monotone f → f x ≤ f y) ↔
      ∀ k : ℕ, ∃ C : ℕ, ∀ r : ℕ, x ^ (k * r) ≤ C * 2 ^ r * y ^ (k * r) := by
  constructor
  · intro h k
    have hy1 : 1 ≤ y := hunit y hy
    have h2 : 2 * y ^ k ≠ 0 := by
      intro h0
      have h1 : (1 : S) ≤ 2 * y ^ k := (one_le_pow₀ hy1).trans <| by
        rw [two_mul]
        exact le_add_of_nonneg_left (hzero _)
      rw [h0] at h1
      exact hy (by simpa using congrArg (y * ·) (le_antisymm h1 (hzero 1)))
    obtain ⟨C, hC⟩ := exists_pow_le_mul_pow_of_lt (x := x ^ k) hzero hunit hbound h2
      fun f hf => by
        have hfy : 1 ≤ f y := by simpa using hf hy1
        simp only [map_pow, map_mul, map_ofNat]
        calc f x ^ k ≤ f y ^ k := pow_le_pow_left₀ zero_le (h f hf) k
          _ < 2 * f y ^ k := lt_two_mul_self (pow_pos (one_pos.trans_le hfy) k)
    refine ⟨C, fun r => ?_⟩
    rw [pow_mul, pow_mul, mul_assoc, ← mul_pow]
    exact hC r
  · intro h f hf
    refine le_of_forall_pow_le_mul_pow (C := 2) fun k => ?_
    obtain ⟨C, hC⟩ := h k
    have hk : ∀ r : ℕ, (f x ^ k) ^ r ≤ C * (2 * f y ^ k) ^ r := fun r => by
      simpa [pow_mul, mul_pow, mul_assoc, map_ofNat] using hf (hC r)
    exact_mod_cast le_of_forall_pow_le_mul_pow hk

/-- An exponential lower bound on the natural numbers dominating powers of `x` is
witnessed by a single point of the spectrum. The threshold must exceed one because the
spectrum may be empty (for instance, addition may be idempotent).

This form of Strassen duality follows from compactness and strict comparison. Rounding the
maximum value up to the next integer costs at most a factor of two on each power. -/
theorem exists_le_apply_iff_pow_le (hzero : ∀ a : S, 0 ≤ a)
    (hunit : ∀ a : S, a ≠ 0 → 1 ≤ a) (hbound : ∀ a : S, ∃ n : ℕ, a ≤ n)
    {x : S} {a : ℝ≥0} (ha : 1 < a) :
    (∃ f : S →+* ℝ≥0, Monotone f ∧ a ≤ f x) ↔
      ∀ n m : ℕ, x ^ n ≤ m → a ^ n ≤ m := by
  constructor
  · rintro ⟨f, hf, h⟩ n m hnm
    exact (pow_le_pow_left₀ zero_le h n).trans (by simpa using hf hnm)
  intro h
  -- Strict comparison on a fixed power loses only a constant on further powers.
  have bound (n m : ℕ) (hm : 0 < m)
      (hlt : ∀ f : S →+* ℝ≥0, Monotone f → f (x ^ n) < f m) : a ^ n ≤ m := by
    have hne : (m : S) ≠ 0 := by
      intro he
      have h1 : (1 : S) ≤ m := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
        rw [Nat.cast_succ]
        exact le_add_of_nonneg_left (hzero _)
      have := h 0 0 (by simpa [he] using h1)
      simp at this
    obtain ⟨C, hC⟩ := exists_pow_le_mul_pow_of_lt hzero hunit hbound hne hlt
    refine le_of_forall_pow_le_mul_pow (C := C) fun r => ?_
    rw [← pow_mul]
    exact_mod_cast h (n * r) (C * m ^ r) (by simpa [pow_mul] using hC r)
  have hne : (points S).Nonempty := by
    by_contra he
    apply ha.not_ge
    simpa using bound 1 1 one_pos fun f hf => (he ⟨f, f, hf, rfl⟩).elim
  obtain ⟨_, ⟨f, hf, rfl⟩, hmax⟩ :=
    (isCompact_points hbound).exists_isMaxOn hne (continuous_apply x).continuousOn
  refine ⟨f, hf, ?_⟩
  let b := max 1 (f x)
  suffices a ≤ b from (le_max_iff.mp this).resolve_left ha.not_ge
  refine le_of_forall_pow_le_mul_pow (C := 2) fun n => ?_
  refine (bound n (⌊b ^ n⌋₊ + 1) (Nat.succ_pos _) ?_).trans ?_
  · intro g hg
    rw [map_pow, map_natCast, Nat.cast_add, Nat.cast_one]
    have hgx : g x ≤ b := (hmax (show ⇑g ∈ points S from ⟨g, hg, rfl⟩)).trans (le_max_right _ _)
    exact (pow_le_pow_left₀ zero_le hgx n).trans_lt (Nat.lt_floor_add_one _)
  · rw [Nat.cast_add, Nat.cast_one, two_mul]
    exact add_le_add (Nat.floor_le zero_le) (one_le_pow₀ (le_max_left _ _))

end Cslib.SemiringSpectrum
