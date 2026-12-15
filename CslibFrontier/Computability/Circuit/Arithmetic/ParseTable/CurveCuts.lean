/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PrimeDescent
public import Mathlib.Data.Nat.Digits.Defs
import CslibFrontier.Foundations.Data.Nat.Radix

/-!
# One-parameter cuts of the parse-table graph

Section 17 of [OpenAI2026HamiltonianPermanent] combines the coefficient equations
and the chart hyperplanes using distinct powers of one scalar. Their large sum
of coefficient values can be obtained by evaluating the parse table once.

## Main definitions

* `curveCode` encodes a monomial. `cutExponent` also reserves powers for chart equations.

## Main results

* `cutExponent_injective` separates equations, and `eval_table_curveCode` evaluates
  the encoded coefficient sum.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 17][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Finset MvPolynomial

variable {m n : ℕ}

/-- The base-`n+1` index of a degree-`n` monomial. -/
@[expose] def curveCode (v : DegreeIndex m n) : ℕ := Nat.ofDigits (n + 1) (List.ofFn v.val)

private theorem digit_lt (v : DegreeIndex m n) (i : Fin m) : v.val i < n + 1 :=
  Nat.lt_succ_of_le ((Finsupp.le_degree _ _).trans_eq v.prop)

/-- The encoded exponents are all below the first chart exponent. -/
theorem curveCode_lt (v : DegreeIndex m n) : curveCode v < (n + 1) ^ m :=
  Nat.ofDigits_ofFn_lt _ (digit_lt v)

/-- Different degree-`n` monomials give different powers of the cut parameter. -/
theorem curveCode_injective : Function.Injective (@curveCode m n) :=
  fun v w h => Subtype.ext (DFunLike.ext' (Nat.ofDigits_ofFn_inj (digit_lt v) (digit_lt w) h))

/-- Each table entry is homogeneous of its designated degree in the output variables. -/
theorem isHomogeneous_table (m s n d : ℕ) (g : Fin (s + 1)) :
    (table m s n d g).IsHomogeneous d := by
  induction d using Nat.strong_induction_on generalizing g with
  | ind d ih =>
    match d with
    | 0 => simpa only [table] using isHomogeneous_zero (Fin m) (MvPolynomial (Param m s n) ℤ) 0
    | 1 =>
      rw [table_one]
      exact IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
    | k + 2 =>
      rw [table_add_two]
      apply IsHomogeneous.sum
      intro e _
      apply IsHomogeneous.sum
      intro a _
      apply IsHomogeneous.sum
      intro b _
      have he := e.isLt
      have hmul := ((ih ((e : ℕ) + 1) (by omega) a).C_mul
        (X (Sum.inr (g, deg n (k + 2), deg n (e + 1), a, b)))).mul
          (ih (k + 1 - e) (by omega) b)
      rwa [show (e : ℕ) + 1 + (k + 1 - e) = k + 2 by omega] at hmul

/-- Evaluating the table at the powers of one scalar gives the full weighted
sum of its specialized degree-`n` coefficients. -/
theorem eval_table_curveCode {K : Type*} [CommRing K] (s : ℕ) (x : Param m s n → K) (a : K)
    [Fintype (DegreeIndex m n)] :
    eval₂Hom (spec x) (fun j : Fin m => a ^ ((n + 1) ^ (j : ℕ))) (table m s n n (Fin.last s)) =
      ∑ v : DegreeIndex m n, spec x (coord m s n v.val) * a ^ curveCode v := by
  classical
  let T := table m s n n (Fin.last s)
  let S := univ.image (fun v : DegreeIndex m n => v.val)
  have hS : T.support ⊆ S := by
    intro v hv
    have hd : v.degree = n := by
      by_contra hn
      exact mem_support_iff.mp hv ((isHomogeneous_table m s n n _).coeff_eq_zero hn)
    exact mem_image.mpr ⟨⟨v, hd⟩, mem_univ _, rfl⟩
  let term (v : Fin m →₀ ℕ) := spec x (T.coeff v) * ∏ j : Fin m, (a ^ ((n + 1) ^ (j : ℕ))) ^ v j
  change eval₂ (spec x) _ T = _
  rw [eval₂_eq']
  change ∑ v ∈ T.support, term v = _
  rw [sum_subset hS (fun v _ hv => by simp [term, notMem_support_iff.mp hv]),
    show S = _ from rfl, sum_image (fun _ _ _ _ h => Subtype.ext h)]
  apply sum_congr rfl
  intro v _
  simp only [term, coord, T, curveCode, Nat.ofDigits_ofFn_eq_sum, ← pow_mul, prod_pow_eq_pow_sum]
  simp [Nat.mul_comm]

variable {b : ℕ}

/-- The chart equations occupy the exponents above the encoded table coefficients. -/
@[expose] def cutExponent : DegreeIndex m n ⊕ Fin b → ℕ
  | .inl v => curveCode v
  | .inr j => (n + 1) ^ m + (j.val + 1)

/-- The table and chart coordinates receive pairwise distinct exponents. -/
theorem cutExponent_injective :
    Function.Injective (@cutExponent m n b) := by
  rintro (v | i) (w | j) h
  · exact congrArg Sum.inl (curveCode_injective h)
  · change curveCode v = (n + 1) ^ m + (j.val + 1) at h
    have := curveCode_lt v; omega
  · change (n + 1) ^ m + (i.val + 1) = curveCode w at h
    have := curveCode_lt w; omega
  · change _ + (i.val + 1) = _ + (j.val + 1) at h
    exact congrArg Sum.inr (Fin.ext (by omega))

/-- All exponents used by the one-parameter cut satisfy the chart degree bound. -/
theorem cutExponent_le (i : DegreeIndex m n ⊕ Fin b) :
    cutExponent i ≤ (n + 1) ^ m + b := by
  cases i with
  | inl v => exact (curveCode_lt v).le.trans (Nat.le_add_right _ _)
  | inr j => exact Nat.add_le_add_left j.isLt _

end Cslib.Circuits.Arithmetic.ParseTable
