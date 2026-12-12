/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.Hierarchy
import Cslib.Foundations.Data.Nat.Asymptotics

/-!
# Choosing block lengths and a horizon for a clocked oracle machine

Evaluate all lengths at an even input length `2 * l`. The total target length, candidate
block length, and machine clock are polynomially bounded in `l`. A fixed power `l ^ d`
therefore dominates them for large `l`, while the remaining polynomial factors fit below
`2 ^ l`.

## Main results

* `Cslib.Complexity.PasswordOracle.widths_sum_bounds` controls the combined target widths.
* `Cslib.Complexity.PasswordOracle.exists_parameters` simultaneously chooses the input
  length, computation horizon, and number of rank intervals.
-/

public section

namespace Cslib.Complexity.PasswordOracle

open Filter Polynomial

/-- Block lengths in the universally starting target. -/
@[expose] noncomputable def lengths (k b : ℕ) := (widths k).map fun p => p.eval b

/-- The first block has the input length. -/
@[simp] theorem lengths_zero (b : ℕ) : lengths 0 b = [b] := by
  simp [lengths, widths, List.range_succ]

/-- Moving to the next level appends a block of width `4 ^ (k + 1) * b`. -/
theorem lengths_succ (k b : ℕ) :
    lengths (k + 1) b = lengths k b ++ [4 ^ (k + 1) * b] := by
  unfold lengths widths
  rw [List.range_succ]
  simp

/-- The sum of the block lengths is at least the input length, and leaves room for
twice the input length inside the width of the following block. -/
theorem widths_sum_bounds (k b : ℕ) :
    b ≤ (lengths k b).sum ∧
      (lengths k b).sum + 2 * b ≤ 4 ^ (k + 1) * b := by
  induction k with
  | zero =>
    rw [lengths_zero]
    simp
    omega
  | succ k ih =>
    rw [lengths_succ, List.sum_append, List.sum_singleton, pow_succ' 4 (k + 1), mul_assoc]
    omega

private theorem poly_block_length (ps : List (Polynomial ℕ)) :
    PolynomiallyBounded (fun l => (ps.map fun p => p.eval (2 * l)).sum) := by
  induction ps with
  | nil => exact PolynomiallyBounded.const 0
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((PolynomiallyBounded.polynomial_eval p).comp (by fun_prop)).add ih

/-- For any finite prefix and candidate, choose a longer even input, a horizon covering
all relevant lengths and the clock, and a number of repeated squarings reaching the
horizon. The final two bounds reserve room for thinning and its accumulated errors. -/
theorem exists_parameters (M : ClockedOracleMachine) (ps : List (Polynomial ℕ)) (old : ℕ) :
    ∃ l m d : ℕ,
      let b := 2 * l
      let n := (lengths ps.length b).sum + 1
      let c := (ps.map fun p => p.eval b).sum
      2 ≤ l ∧ old < b ∧ n ≤ m ∧ m ≤ 2 ^ n ∧ m ≤ n ^ (2 ^ d) ∧ c ≤ m ∧
        M.clock (2 * b + 1 + c) ≤ m ∧ 16 * (m ^ 60) ^ (d + 1) ≤ 2 ^ l ∧
        4 * (d + 1) ≤ 2 ^ m := by
  let c (l : ℕ) := (ps.map fun p => p.eval (2 * l)).sum
  let n (l : ℕ) := (lengths ps.length (2 * l)).sum + 1
  have hc : PolynomiallyBounded c := poly_block_length ps
  have hn : PolynomiallyBounded n := (poly_block_length (widths ps.length)).add (.const 1)
  have hp : PolynomiallyBounded (fun l => n l + c l + M.clock (2 * (2 * l) + 1 + c l)) := by
    fun_prop
  obtain ⟨d, hd⟩ := hp
  obtain ⟨l, hfit, hpow, hexp, hlarge⟩ :=
    (hd.and ((Nat.eventually_mul_pow_le_pow 16 (d * (60 * (d + 1))) one_lt_two).and
      ((Nat.eventually_mul_pow_le_pow 1 d one_lt_two).and
        (eventually_ge_atTop (4 * (d + 1) + old))))).exists
  change n l + c l + M.clock (2 * (2 * l) + 1 + c l) ≤ l ^ d at hfit
  have hln : 2 * l < n l := Nat.lt_succ_of_le (widths_sum_bounds ps.length (2 * l)).1
  have hle : l ≤ n l := by omega
  refine ⟨l, l ^ d, d, ?_⟩
  change 2 ≤ l ∧ old < 2 * l ∧ n l ≤ l ^ d ∧ l ^ d ≤ 2 ^ n l ∧
    l ^ d ≤ n l ^ (2 ^ d) ∧ c l ≤ l ^ d ∧ M.clock (2 * (2 * l) + 1 + c l) ≤ l ^ d ∧
    16 * ((l ^ d) ^ 60) ^ (d + 1) ≤ 2 ^ l ∧ 4 * (d + 1) ≤ 2 ^ (l ^ d)
  refine ⟨by omega, by omega, by omega, ?_, ?_, by omega, by omega, ?_, ?_⟩
  · rw [one_mul] at hexp
    exact hexp.trans (Nat.pow_le_pow_right (by decide) hle)
  · exact (Nat.pow_le_pow_left hle d).trans
      (Nat.pow_le_pow_right (by omega) Nat.lt_two_pow_self.le)
  · rw [← pow_mul, ← pow_mul]
    exact hpow
  · exact le_trans (by omega : 4 * (d + 1) ≤ l ^ d) Nat.lt_two_pow_self.le

end Cslib.Complexity.PasswordOracle
