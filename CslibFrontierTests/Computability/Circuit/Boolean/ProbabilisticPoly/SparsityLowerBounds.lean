/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.ProbabilisticPoly.SparsityLowerBounds
import Mathlib.Algebra.Field.ZMod -- shake: keep
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests and non-vacuity / boundary witnesses for probabilistic polynomial sparsity lower bounds

Checks concrete non-vacuity and boundary witnesses for all main results in
`CslibFrontier.Computability.Circuit.Boolean.ProbabilisticPoly.SparsityLowerBounds`:
1. Exact deterministic `AND_m` monomial witness (`sparsity = 1`, `degree = m`, `error = 0`),
   non-vacuous application of `andBool_degree_error_lb` over `ZMod 6` (arbitrary basis `{1, 4}`
   with zero-divisor gap `4 - 1 = 3`), and a negative-`d` boundary witness for
   `not_exists_probPoly_andBool`.
2. Boundary witnesses for `compBool_sparsity_error_tradeoff` with cutoffs `D = 3 > n = 2` and
   `D = 0 < k = 1`, plus the `n = 0` counterexample showing `k ≤ n` is needed.
3. Concrete instantiation of Theorem 7 (`exists_probPoly_compBool_pmOne` over `ℚ` and `ZMod 3`)
   and its integer obstruction (`compBool_two_int_pmOne_error_ge_quarter` over `ℤ`).
4. Concrete super-constant instantiations of `majority_probPoly_sparsity_exp_lb` over `ZMod 2`
   (`n = 4095`, `16 ≤ S`) and `ZMod 3` (`n = 16383`, `16 ≤ S`).
-/

namespace CslibFrontierTests.ProbabilisticPolySparsityLowerBounds

open Cslib Cslib.BitString Cslib.Circuits.Boolean.ProbabilisticPoly Finset MvPolynomial

/-- Exact 1-monomial deterministic witness for `AND_3` over `{0, 1}` in `ZMod 6`:
`p = X 0 * X 1 * X 2` has sparsity `1`, total degree `3`, and error `0`. -/
example :
    let exactAnd3Poly : ProbPoly (ZMod 6) (Fin 3) :=
      ProbPoly.uniform Unit fun _ => X 0 * X 1 * X 2
    exactAnd3Poly.SparsityLe 1 ∧
    exactAnd3Poly.DegreeLe 3 ∧
    exactAnd3Poly.ComputesWithError 0 1 (andBool 3) 0 := by
  intro exactAnd3Poly
  have hmono : (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) (ZMod 6)) =
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) 1 := by
    simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  refine ⟨fun _ _ => ?_, fun _ _ => ?_, fun x => ?_⟩
  · change (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) (ZMod 6)).support.card ≤ 1
    rw [hmono]
    exact Finset.card_le_one.2 fun a ha b hb => by
      have ha' := MvPolynomial.support_monomial_subset ha
      have hb' := MvPolynomial.support_monomial_subset hb
      simp only [Finset.mem_singleton] at ha' hb'
      exact ha'.trans hb'.symm
  · change (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) (ZMod 6)).totalDegree ≤ 3
    have hX (i : Fin 3) : (X i : MvPolynomial (Fin 3) (ZMod 6)).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_monomial_le _ (1 : ZMod 6)).trans_eq
        (by rw [Finsupp.sum_single_index rfl]; rfl)
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add
        ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hX 0) (hX 1)))
        (hX 2))
  · have heval :
        MvPolynomial.eval (encodeBits (0 : ZMod 6) 1 x) (X 0 * X 1 * X 2) =
          encodeBit (0 : ZMod 6) 1 (andBool 3 x) := by
      simp only [map_mul, MvPolynomial.eval_X, encodeBits, encodeBit_zero_one, andBool]
      have hall : (∀ i : Fin 3, x i = true) ↔ (x 0 = true ∧ x 1 = true ∧ x 2 = true) := by
        constructor
        · intro h; exact ⟨h 0, h 1, h 2⟩
        · rintro ⟨h0', h1', h2'⟩ i; fin_cases i <;> assumption
      have hdec : decide (∀ i : Fin 3, x i = true) =
          decide (x 0 = true ∧ x 1 = true ∧ x 2 = true) := decide_eq_decide.2 hall
      rw [hdec]
      have hbool : ∀ a b c : Bool,
          bitVal (ZMod 6) a * bitVal (ZMod 6) b * bitVal (ZMod 6) c =
            bitVal (ZMod 6) (decide (a = true ∧ b = true ∧ c = true)) := by decide
      exact hbool (x 0) (x 1) (x 2)
    have hzero : exactAnd3Poly.errorProb 0 1 (andBool 3) x = 0 := by
      simp only [ProbPoly.errorProb, exactAnd3Poly, ProbPoly.uniform]
      exact Finset.sum_eq_zero fun _ _ => ite_eq_left heval
    exact hzero.le

/-- Non-vacuous check of `andBool_degree_error_lb` over a non-domain ring `ZMod 6` with non-standard
zero-divisor basis `{a, b} = {1, 4}` (`4 - 1 = 3` is a zero divisor): any degree-`≤ 1` probabilistic
polynomial for `andBool 3` has error `≥ 1 / 5`. -/
example {ε : ℝ} (P : ProbPoly (ZMod 6) (Fin 3))
    (hD : P.DegreeLe 1)
    (herr : P.ComputesWithError (1 : ZMod 6) 4 (andBool 3) ε) :
    1 / 5 ≤ ε := by
  have h := andBool_degree_error_lb (show (1 : ZMod 6) ≠ 4 by decide) P hD herr (by decide)
  norm_num at h
  linarith

/-- The tradeoff accepts cutoffs above `n` and below `k`: here `n = 2`, `r = k = 1`. -/
example {S : ℕ} {ε : ℝ} (P : ProbPoly ℚ (Fin 2 ⊕ Fin 2)) (hS : P.SparsityLe S)
    (herr : P.ComputesWithError 0 1 (compBool 2) ε) :
    (1 ≤ 3 * ε + (7 / 4 : ℝ) * S) ∧ (1 ≤ 3 * ε + S) := by
  have bound (D : ℕ) := compBool_sparsity_error_tradeoff (b := (1 : ℚ)) (by norm_num)
    (D := D) (k := 1) (r := 1) P hS herr (by decide) (by decide) (by decide)
  constructor
  · have h := bound 3
    norm_num at h
    linarith
  · have h := bound 0
    norm_num at h
    linarith

/-- For `n = 0`, `COMP₀` is true and the constant-one polynomial has error zero and sparsity one.
Ignoring `k ≤ n` with `r = k = 1` and `D = 2` would yield the false inequality `1 ≤ 1 / 2`. -/
example :
    let P : ProbPoly ℚ (Fin 0 ⊕ Fin 0) := ProbPoly.uniform Unit (fun _ => 1)
    P.SparsityLe 1 ∧ P.ComputesWithError 0 1 (compBool 0) 0 ∧
      ¬(1 : ℝ) ≤ ((2 : ℝ) ^ 1 + 1) * 0 + 1 / (2 : ℝ) ^ (2 - 1 : ℕ) +
        1 * (Nat.choose 2 1 : ℝ) * ((1 : ℝ) / 0) ^ 1 := by
  intro P
  refine ⟨?_, ?_, by norm_num⟩
  · intro ω _
    change (1 : MvPolynomial (Fin 0 ⊕ Fin 0) ℚ).support.card ≤ 1
    simp
  · intro z
    have hz : compBool 0 z = true := by simp [compBool]
    change P.errorProb 0 1 (compBool 0) z ≤ 0
    simp [ProbPoly.errorProb, P, ProbPoly.uniform, hz, encodeBit]

/-- Concrete non-vacuity check of Theorem 7 (`exists_probPoly_compBool_pmOne`) over `ℚ` and
`ZMod 3`, yielding sparsity `≤ 8` and error `≤ 1 / 8` for `compBool 5`. -/
example :
    ∃ P : ProbPoly ℚ (Fin 5 ⊕ Fin 5),
      P.SparsityLe 8 ∧ P.ComputesWithError (-1) 1 (compBool 5) (1 / 8) := by
  have h2 : IsUnit (2 : ℚ) := isUnit_iff_ne_zero.2 (by norm_num)
  have h := exists_probPoly_compBool_pmOne h2 5 3
  norm_num at h
  exact h

example :
    ∃ P : ProbPoly (ZMod 3) (Fin 5 ⊕ Fin 5),
      P.SparsityLe 8 ∧ P.ComputesWithError (-1) 1 (compBool 5) (1 / 8) := by
  have h2 : IsUnit (2 : ZMod 3) := isUnit_iff_ne_zero.2 (by decide)
  have h := exists_probPoly_compBool_pmOne h2 5 3
  norm_num at h
  exact h

/-- Concrete check of the integer obstruction `compBool_two_int_pmOne_error_ge_quarter`. -/
example (P : ProbPoly ℤ (Fin 2 ⊕ Fin 2)) :
    ¬ P.ComputesWithError (-1) 1 (compBool 2) (1 / 5) := fun h => by
  have hge := compBool_two_int_pmOne_error_ge_quarter P h
  linarith

/-- Super-constant lower bound witness (`n = 16383`, `ZMod 3`): `Nat.sqrt 16384 = 128`,
`((128 / 8 - 1) / 2) = 7`, hence `128 ≤ 8 * S`, i.e., `16 ≤ S`. -/
example {S : ℕ} (P : ProbPoly (ZMod 3) (Fin 16383)) (hS : P.SparsityLe S)
    (herr : P.ComputesWithError 0 1 (majority 16383) (1 / 4)) :
    16 ≤ S := by
  have h := majority_probPoly_sparsity_exp_lb (p := 3) (le_refl _) P hS herr
  have hsq : Nat.sqrt (16383 + 1) = 128 := by
    rw [show 16383 + 1 = 128 * 128 by norm_num, Nat.sqrt_eq]
  rw [hsq] at h
  norm_num at h
  omega

/-- Super-constant lower bound witness (`n = 4095`, `ZMod 2`): `128 ≤ 8 * S`, i.e., `16 ≤ S`. -/
example {S : ℕ} (P : ProbPoly (ZMod 2) (Fin 4095)) (hS : P.SparsityLe S)
    (herr : P.ComputesWithError 0 1 (majority 4095) (1 / 4)) :
    16 ≤ S := by
  have h := majority_probPoly_sparsity_exp_lb (p := 2) (le_refl _) P hS herr
  have hsq : Nat.sqrt (4095 + 1) = 64 := by
    rw [show 4095 + 1 = 64 * 64 by norm_num, Nat.sqrt_eq]
  rw [hsq] at h
  norm_num at h
  omega

/-- Negative-`d` boundary witness (`d = -1 ≤ 0`) for `not_exists_probPoly_andBool`. -/
example :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∀ {S D : ℕ} {ε : ℝ} (P : ProbPoly (ZMod 2) (Fin m)),
        (S : ℝ) ≤ (2 : ℝ) ^ ((-1 : ℝ) * (m : ℝ) / c) →
        (D : ℝ) ≤ (m : ℝ) / c →
        ε ≤ (2 : ℝ) ^ (-((1 : ℝ) * (m : ℝ) / c)) →
        P.SparsityLe S →
        P.DegreeLe D →
        ¬ P.ComputesWithError (0 : ZMod 2) 1 (andBool m) ε :=
  not_exists_probPoly_andBool (R := ZMod 2) (by decide) (d := -1) (e := 1) (by norm_num)

end CslibFrontierTests.ProbabilisticPolySparsityLowerBounds
