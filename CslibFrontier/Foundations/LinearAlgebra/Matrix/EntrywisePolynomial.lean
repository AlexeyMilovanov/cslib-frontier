/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.AlonPerturbedIdentityAndXorSplitting
import CslibFrontier.Foundations.LinearAlgebra.Matrix.HadamardRank

/-!
# Rank after applying a polynomial to each entry

The space of monomials in `r` variables of degree **at most** `d` has size
`(r + d).choose d`. For a rank-`r` matrix, sum the homogeneous Hadamard-power bounds
to get the same bound on the rank after polynomial evaluation. Coefficients can vary by
row because scaling the rows of each Hadamard power acts linearly on its column space.

## Main results

* `Matrix.rank_row_eval_le_choose`: row-dependent polynomial evaluation of degree at most `d`
  produces a matrix of rank at most `(M.rank + d).choose d`.
-/

namespace Matrix

/-- Applying a polynomial of degree at most `d` to each row of a rank-`r` matrix gives rank
at most `(r + d).choose d`. The polynomial may depend arbitrarily on the row, including
when the row index type is infinite. -/
public theorem rank_row_eval_le_choose {K α β : Type*} [Field K] [Finite β]
    (M : Matrix α β K) (p : α → Polynomial K) {d : ℕ} (hp : ∀ i, (p i).natDegree ≤ d) :
    (Matrix.of fun i j => (p i).eval (M i j)).rank ≤ (M.rank + d).choose d := by
  let T (k : ℕ) : (α → K) →ₗ[K] (α → K) :=
    LinearMap.pi fun i => (p i).coeff k • LinearMap.proj i
  let A (k : ℕ) := M.map fun x => x ^ k
  let B (k : ℕ) := Matrix.of fun i j => T k ((A k).col j) i
  have h : (Matrix.of fun i j => (p i).eval (M i j)) =
      ∑ k ∈ Finset.range (d + 1), B k := by
    ext i j
    rw [Matrix.sum_apply]
    exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hp i)) _
  rw [h]
  refine (rank_finset_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range (d + 1), M.rank.multichoose k := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hk : (B k).rank ≤ (A k).rank := by
        have := Module.Finite.span_of_finite K (Set.finite_range (A k).col)
        have hm := Submodule.finrank_map_le (T k) (Submodule.span K (Set.range (A k).col))
        rw [Submodule.map_span, ← Set.range_comp] at hm
        exact hm
      rw [Nat.multichoose_eq]
      exact hk.trans (rank_hadamardPow_le_choose M)
    _ = (M.rank + d).choose d := by
      rw [Nat.sum_range_multichoose, Nat.add_comm d M.rank]
      exact Nat.choose_symm_of_eq_add rfl

end Matrix
