/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.Hierarchy
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.FiniteModel
import Cslib.Foundations.Data.Nat.Asymptotics

/-!
# Choosing block lengths and a horizon for a clocked oracle machine

Evaluate all lengths at an even input length `2 * l`. The total target length, candidate
block length, and machine clock are polynomially bounded in `l`. A fixed power `l ^ d`
therefore dominates `u` for large `l`, giving a constant number `d + 1` of layers, a
polynomial tree-depth bound `m = (2 * u) ^ (d + 2)`, and enough room `2 * m^(10*(d+1)) ≤ 2^l`.

## Main results

* `Cslib.Complexity.PasswordOracle.widths_sum_bounds` controls the combined target widths.
* `Cslib.Complexity.PasswordOracle.exists_parameters` simultaneously chooses the input
  length, computation horizon `u`, restriction parameter `m`, and layer count `d`.
-/

public section

namespace Cslib.Complexity.PasswordOracle

open Filter Polynomial HiddenValues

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

private theorem widthSum_le_two_mul_pow (u d : ℕ) (hu : 1 ≤ u) :
    widthSum u d ≤ (2 * u) ^ (d + 2) := by
  induction d with
  | zero =>
    simp only [widthSum, zero_add]
    have h1 : u ≤ (2 * u) ^ 1 := by rw [pow_one]; omega
    have h2 : (2 * u) ^ 1 ≤ (2 * u) ^ 2 := Nat.pow_le_pow_right (by omega) (by decide)
    exact h1.trans h2
  | succ k ih =>
    simp only [widthSum]
    have h1 : u ≤ u * (2 * u) ^ (k + 2) := Nat.le_mul_of_pos_right u (by positivity)
    have h2 : u * widthSum u k ≤ u * (2 * u) ^ (k + 2) := Nat.mul_le_mul_left u ih
    have h3 : u + u * widthSum u k ≤ (2 * u) * (2 * u) ^ (k + 2) := by
      have : u + u * (2 * u) ^ (k + 2) ≤ (2 * u) * (2 * u) ^ (k + 2) := by
        rw [Nat.mul_assoc, Nat.two_mul (u * (2 * u) ^ (k + 2))]
        exact Nat.add_le_add_right h1 _
      omega
    exact h3.trans_eq (pow_succ' (2 * u) (k + 2)).symm

/-- For any finite prefix and candidate, choose a longer even input `2 * l`, a horizon `u`
covering all relevant lengths and the clock, a layer count `d` with `u < n ^ (2 ^ d)`,
and a polynomial parameter `m` satisfying all hypotheses of Lemma 4.2. -/
theorem exists_parameters (M : ClockedOracleMachine) (ps : List (Polynomial ℕ)) (old : ℕ) :
    ∃ l u m d : ℕ,
      let b := 2 * l
      let n := (lengths ps.length b).sum + 1
      let c := (ps.map fun p => p.eval b).sum
      2 ≤ l ∧ old < b ∧ n ≤ u ∧ u + 2 ≤ m ∧ widthSum u d ≤ m ∧ m ≤ 2 ^ n ∧
        u < n ^ (2 ^ d) ∧ c ≤ u ∧ M.clock (2 * b + 1 + c) ≤ u ∧
        2 * m ^ (10 * (d + 1)) ≤ 2 ^ l := by
  let c (l : ℕ) := (ps.map fun p => p.eval (2 * l)).sum
  let n (l : ℕ) := (lengths ps.length (2 * l)).sum + 1
  have hc : PolynomiallyBounded c := poly_block_length ps
  have hn : PolynomiallyBounded n := (poly_block_length (widths ps.length)).add (.const 1)
  have hp : PolynomiallyBounded (fun l => n l + c l + M.clock (2 * (2 * l) + 1 + c l) + 2) := by
    fun_prop
  obtain ⟨d, hd⟩ := hp
  let E := (d + 1) * (d + 2) * (10 * (d + 1))
  let C := 2 * (2 ^ (d + 2)) ^ (10 * (d + 1))
  obtain ⟨l, hfit, hpow1, hpow2, hlarge⟩ :=
    (hd.and ((Nat.eventually_mul_pow_le_pow C E one_lt_two).and
      ((Nat.eventually_mul_pow_le_pow (2 ^ (d + 2)) ((d + 1) * (d + 2)) one_lt_two).and
        (eventually_ge_atTop (old + 4))))).exists
  change n l + c l + M.clock (2 * (2 * l) + 1 + c l) + 2 ≤ l ^ d at hfit
  have hl2 : 2 ≤ l := by omega
  have hln : 2 * l < n l := Nat.lt_succ_of_le (widths_sum_bounds ps.length (2 * l)).1
  have hle : l ≤ n l := by omega
  let u := l ^ d
  let m := (2 * u) ^ (d + 2)
  have hu_ge : 2 ≤ u := by
    have : 2 ≤ n l + c l + M.clock (2 * (2 * l) + 1 + c l) + 2 := by omega
    exact this.trans hfit
  have hm_eq : m = 2 ^ (d + 2) * l ^ (d * (d + 2)) := by
    simp only [m, u, Nat.mul_pow, ← pow_mul]
  have hm_le_pow : m ≤ 2 ^ (d + 2) * l ^ ((d + 1) * (d + 2)) := by
    rw [hm_eq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_right _ (Nat.le_succ d)))
  refine ⟨l, u, m, d, ?_⟩
  change 2 ≤ l ∧ old < 2 * l ∧ n l ≤ u ∧ u + 2 ≤ m ∧ widthSum u d ≤ m ∧ m ≤ 2 ^ n l ∧
    u < n l ^ (2 ^ d) ∧ c l ≤ u ∧ M.clock (2 * (2 * l) + 1 + c l) ≤ u ∧
    2 * m ^ (10 * (d + 1)) ≤ 2 ^ l
  refine ⟨hl2, by omega, by omega, ?_, widthSum_le_two_mul_pow u d (by omega),
    ?_, ?_, by omega, by omega, ?_⟩
  · have h1 : 2 * u ≤ (2 * u) ^ (d + 2) := Nat.le_self_pow (by omega) (2 * u)
    omega
  · exact hm_le_pow.trans (hpow2.trans (Nat.pow_le_pow_right (by decide) hle))
  · have h1 : l ^ d ≤ (n l) ^ d := Nat.pow_le_pow_left hle d
    have h2 : d < 2 ^ d := Nat.lt_two_pow_self
    exact h1.trans_lt (Nat.pow_lt_pow_right (by omega) h2)
  · have hm_pow : 2 * m ^ (10 * (d + 1)) ≤ C * l ^ E := by
      dsimp only [C, E]
      rw [hm_eq, Nat.mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc]
      refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < l) ?_)
      have hle_exp : d * (d + 2) ≤ (d + 1) * (d + 2) :=
        Nat.mul_le_mul_right _ (Nat.le_succ d)
      exact Nat.mul_le_mul_right _ hle_exp
    exact hm_pow.trans hpow1

end Cslib.Complexity.PasswordOracle
