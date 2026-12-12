/-
Copyright (c) 2026 OpenAI, Aviv Bar Natan, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Aviv Bar Natan, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Order.SemiringSpectrum.Extension
import CslibFrontier.Foundations.Analysis.SpecificLimits.TensorPower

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

end Cslib.SemiringSpectrum
