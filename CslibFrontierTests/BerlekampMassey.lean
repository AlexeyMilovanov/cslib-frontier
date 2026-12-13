/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Algebra.Polynomial.BerlekampMassey
public import CslibFrontier.Foundations.FieldTheory.Finite.LinearComplexity
public import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for the Berlekamp–Massey algorithm

Two shift-register sequences over `𝔽₂` of period `127`, with the irreducible characteristic
polynomials `X ^ 7 + X ^ 6 + 1` and `X ^ 7 + X + 1` and first terms `1, 0, 0, 0, 0, 0, 0` (the
sequences `u₁` and `u₂` of `CslibFrontierTests.LinearComplexity`, given here by the same period
words), get their linear complexities from the verified Berlekamp–Massey algorithm run by the
kernel on their first `2 * 127 = 254` terms, with no certificate: `7` for the first, with minimal
polynomial `X ^ 7 + X ^ 6 + 1`, and `14` for their sum. These are the values that the Hankel
certificates of `CslibFrontierTests.LinearComplexity` give. The full linear-complexity profile of
the first `28` terms of the sum comes from the algorithm too; it contains the values `10` at `20`
and `14` at `28` that the prefix certificates there give. Over `ZMod 5`, the algorithm finds the
recurrence of the Fibonacci numbers.

The words are restated here rather than imported because the kernel cannot unfold definitions
of another test module that are not exposed.

Kernel times (`decide +kernel`, one thread, each declaration checked on its own): 1.2 s for the run
on the `254` terms of the first sequence and 3.4 s for the sum, against 77 ms and 198 ms for the
Hankel certificate checks of the same sequences; 61 ms for the profile of `28` terms, 48 ms for
the algorithm on the first `28` terms of the sum (the prefix certificate check takes 109 ms), and
6 ms for the Fibonacci example.
-/

public section

namespace CslibFrontierTests.BerlekampMassey

open Cslib Cslib.LinearRecurringSeq Polynomial

/-- One period of the sequence with characteristic polynomial `X ^ 7 + X ^ 6 + 1` and first terms
`1, 0, 0, 0, 0, 0, 0`. -/
def w₁ : ℕ := 4040834931373573182622934195791118209

/-- One period of the sequence with characteristic polynomial `X ^ 7 + X + 1` and first terms
`1, 0, 0, 0, 0, 0, 0`. -/
def w₂ : ℕ := 168363426675789975674233829124643250305

/-- The first sequence. -/
abbrev u₁ : ℕ → ZMod 2 := periodicSeq 127 w₁

/-- The second sequence. -/
abbrev u₂ : ℕ → ZMod 2 := periodicSeq 127 w₂

/-! ### Periodic binary sequences, without certificates -/

/-- The algorithm on the first `254` terms of `u₁`. -/
theorem berlekampMassey_u₁ :
    berlekampMassey ((List.range (2 * 127)).map u₁) = ([1, 0, 0, 0, 0, 0, 1, 1], 7) := by
  decide +kernel

/-- **The linear complexity of `u₁` is `7`**, by the algorithm on its first `254` terms. -/
theorem linearComplexity_u₁ : linearComplexity u₁ = 7 := by
  rw [← (berlekampMassey_eq_minpoly_of_periodic (N := 127) (by decide)
    (periodicSeq_periodic 127 w₁)).2, berlekampMassey_u₁]

/-- **The minimal polynomial of `u₁` is `X ^ 7 + X ^ 6 + 1`** (code `0b11000001`), by the
algorithm. -/
theorem minpoly_u₁ : minpoly u₁ = polyOfCode 0b11000001 := by
  rw [← (berlekampMassey_eq_minpoly_of_periodic (N := 127) (by decide)
    (periodicSeq_periodic 127 w₁)).1, berlekampMassey_u₁]
  ext i
  rw [coeff_ofCoeffList, coeff_polyOfCode]
  rcases Nat.lt_or_ge i 8 with hi | hi
  · interval_cases i <;> rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right two_pos hi))]
    rfl

/-- **The linear complexity of `u₁ + u₂` is `14`**, by the algorithm on the first `254` terms of
the sum, whose period word is `w₁ ^^^ w₂`. -/
theorem linearComplexity_u₁_add_u₂ : linearComplexity (u₁ + u₂) = 14 := by
  rw [periodicSeq_add, ← (berlekampMassey_eq_minpoly_of_periodic (N := 127) (by decide)
    (periodicSeq_periodic 127 (w₁ ^^^ w₂))).2]
  decide +kernel

/-! ### A linear-complexity profile -/

/-- **The linear-complexity profile of the first `28` terms of `u₁ + u₂`**, by the algorithm. The
first nonzero term is at index `8`, where the linear complexity jumps from `0` to `9`; the jump
from `11` to `13` at length `24` is another case of the length-change rule. -/
theorem profile_u₁_add_u₂ :
    (List.range 29).map (fun n => prefixLinearComplexity n (u₁ + u₂)) =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 11, 11, 11, 13, 13,
        13, 14, 14] := by
  rw [linearComplexityProfile_map_range, periodicSeq_add]
  decide +kernel

/-- Entry `n` of the profile is the linear complexity of the first `n` terms. -/
theorem prefixLinearComplexity_of_profile {n : ℕ} (hn : n < 29) {L : ℕ}
    (h : [0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 11, 11, 11, 13, 13,
        13, 14, 14][n]? = some L) : prefixLinearComplexity n (u₁ + u₂) = L := by
  have e := congrArg (·[n]?) profile_u₁_add_u₂
  simp only [List.getElem?_map, List.getElem?_range hn, Option.map_some, h] at e
  exact Option.some_injective _ e

/-- The profile gives the linear complexities `10` and `14` of the prefixes of lengths `20` and
`28`, which the prefix certificates of `CslibFrontierTests.LinearComplexity` also give. -/
example : prefixLinearComplexity 20 (u₁ + u₂) = 10 ∧ prefixLinearComplexity 28 (u₁ + u₂) = 14 :=
  ⟨prefixLinearComplexity_of_profile (by decide) rfl,
    prefixLinearComplexity_of_profile (by decide) rfl⟩

/-! ### A sequence over `ZMod 5` -/

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The Fibonacci numbers modulo `5`. -/
abbrev fib : ℕ → ZMod 5 := fun n => (Nat.fib n : ZMod 5)

/-- The Fibonacci numbers modulo `5` satisfy the recurrence of `X ^ 2 - X - 1`. -/
theorem aeval_fib : aeval shift (X ^ 2 - X - 1 : (ZMod 5)[X]) fib = 0 := by
  funext n
  have h2 := shift_pow_apply (K := ZMod 5) 2 fib n
  have h1 := shift_pow_apply (K := ZMod 5) 1 fib n
  rw [pow_one] at h1
  simp only [map_sub, map_pow, aeval_X, map_one, LinearMap.sub_apply, Pi.sub_apply, h2, h1,
    one_apply_eq_self, Pi.zero_apply]
  change (Nat.fib (n + 2) : ZMod 5) - Nat.fib (n + 1) - Nat.fib n = 0
  rw [Nat.fib_add_two, Nat.cast_add]
  ring

/-- **The minimal polynomial of the Fibonacci numbers modulo `5` is `X ^ 2 - X - 1`**: the
recurrence bounds the linear complexity by `2`, so the algorithm run by the kernel on the first
`4` terms returns the minimal polynomial. -/
theorem minpoly_fib : minpoly fib = X ^ 2 - X - 1 ∧ linearComplexity fib = 2 := by
  have hm : (X ^ 2 - X - 1 : (ZMod 5)[X]).Monic := by monicity!
  have hdeg : (X ^ 2 - X - 1 : (ZMod 5)[X]).natDegree = 2 := by compute_degree!
  have h0 := minpoly_ne_zero hm.ne_zero aeval_fib
  have hle : linearComplexity fib ≤ 2 :=
    hdeg ▸ natDegree_le_of_dvd (minpoly_dvd_iff.2 aeval_fib) hm.ne_zero
  obtain ⟨h1, h2⟩ := berlekampMassey_eq_minpoly h0 (n := 4) (by omega)
  have hbm : berlekampMassey ((List.range 4).map fib) = ([-1, -1, 1], 2) := by decide +kernel
  rw [hbm] at h1 h2
  refine ⟨h1.symm.trans ?_, h2.symm⟩
  simp only [ofCoeffList_cons, ofCoeffList_nil, map_neg, map_one]
  ring

end CslibFrontierTests.BerlekampMassey
