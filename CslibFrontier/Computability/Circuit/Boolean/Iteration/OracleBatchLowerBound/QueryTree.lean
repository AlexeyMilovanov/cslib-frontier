/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import CslibFrontier.Computability.Circuit.Boolean.Iteration.Permutation

/-!
# Deterministic oracle query trees and permutation-iteration identities

This module provides the deterministic adaptive oracle decision-tree model (`QueryTree`) and
elementary permutation-iteration identities used by the batched permutation-inversion lower bounds
in `OracleBatchLowerBound`.

## Main definitions

* `Cslib.Circuits.Boolean.Iteration.QueryTree`: deterministic adaptive oracle decision trees making
  at most `q` queries to an oracle `π : Fin N → Fin N`, together with `QueryTree.eval`,
  `QueryTree.queries`, and `QueryTree.weaken`.
* `Cslib.Circuits.Boolean.Iteration.bitFlipPerm`: the bitwise-complement involution `x ↦ !x` on
  `BitString n`.

## Main results

* `Cslib.Circuits.Boolean.Iteration.QueryTree.card_queries_le`: a depth-`q` query tree makes at
  most `q` distinct oracle queries on every oracle.
* `Cslib.Circuits.Boolean.Iteration.QueryTree.eval_weaken`: weakening the query budget of a query
  tree preserves its evaluation.
* `Cslib.Circuits.Boolean.Iteration.perm_iterate_factorial_sub_one`: iterating a permutation of
  `Fin N` `N! - 1` times yields its inverse.
* `Cslib.Circuits.Boolean.Iteration.perm_bitString_iterate_factorial_sub_one`: iterating a
  permutation of `BitString n` `(2 ^ n)! - 1` times yields its inverse.

## Implementation notes

`QueryTree` is indexed by an upper bound `q : ℕ` on query depth so that `ret` is available at any
remaining budget and `weaken` embeds trees into larger budgets without runtime cost. Both
factorial-iteration identities reuse `iterate_factorial_pred_eq_symm`.
-/

public section

namespace Cslib.Circuits.Boolean.Iteration

/-- A deterministic adaptive oracle decision tree making at most `q` queries to an oracle
`π : Fin N → Fin N` and returning a value of type `α`. -/
inductive QueryTree (N : ℕ) (α : Type) : ℕ → Type where
  | ret {q : ℕ} (val : α) : QueryTree N α q
  | query {q : ℕ} (x : Fin N) (next : Fin N → QueryTree N α q) : QueryTree N α (q + 1)

section QueryTreeOps

variable {N : ℕ} {α : Type}

/-- Evaluate a deterministic oracle decision tree against an oracle `π : Fin N → Fin N`. -/
@[expose] def QueryTree.eval : {q : ℕ} → QueryTree N α q → (Fin N → Fin N) → α
  | _, .ret val, _ => val
  | _, .query x next, π => (next (π x)).eval π

/-- The finite set of oracle inputs queried while evaluating `t` against `π`. -/
@[expose] def QueryTree.queries : {q : ℕ} → QueryTree N α q → (Fin N → Fin N) → Finset (Fin N)
  | _, .ret _, _ => ∅
  | _, .query x next, π => insert x ((next (π x)).queries π)

/-- A depth-`q` query tree makes at most `q` distinct oracle queries on every oracle. -/
theorem QueryTree.card_queries_le {q : ℕ} (t : QueryTree N α q) (π : Fin N → Fin N) :
    (t.queries π).card ≤ q := by
  induction t with
  | ret _ => simp only [QueryTree.queries, Finset.card_empty, Nat.zero_le]
  | query x next ih =>
      simp only [QueryTree.queries]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (ih (π x)) 1)

/-- Embed a query tree of depth `q₁` into any larger query budget `q₂ ≥ q₁`. -/
@[expose] def QueryTree.weaken : {q₁ q₂ : ℕ} → QueryTree N α q₁ → q₁ ≤ q₂ → QueryTree N α q₂
  | _, _, .ret val, _ => .ret val
  | _ + 1, _ + 1, .query x next, h =>
      .query x fun y => (next y).weaken (Nat.le_of_succ_le_succ h)

/-- Weakening the query budget of a query tree does not change its evaluation. -/
@[simp] theorem QueryTree.eval_weaken {q₁ q₂ : ℕ} (t : QueryTree N α q₁) (h : q₁ ≤ q₂)
    (π : Fin N → Fin N) :
    (t.weaken h).eval π = t.eval π := by
  induction t generalizing q₂ with
  | ret _ => simp only [QueryTree.weaken, QueryTree.eval]
  | query x next ih =>
      cases q₂ with
      | zero => omega
      | succ q₂ => exact ih (π x) (Nat.le_of_succ_le_succ h)

end QueryTreeOps

/-- Iterating a permutation `π` of `Fin N` `N! - 1` times yields its inverse `π.symm`. -/
theorem perm_iterate_factorial_sub_one {N : ℕ} (π : Equiv.Perm (Fin N)) :
    (π : Fin N → Fin N)^[N.factorial - 1] = π.symm := by
  simpa only [Fintype.card_fin] using iterate_factorial_pred_eq_symm π

/-- Iterating a permutation `π` of `BitString n` `(2^n)! - 1` times yields its inverse `π.symm`. -/
theorem perm_bitString_iterate_factorial_sub_one {n : ℕ} (π : Equiv.Perm (BitString n)) :
    (π : BitString n → BitString n)^[(2 ^ n).factorial - 1] = π.symm := by
  simpa only [BitString.card] using iterate_factorial_pred_eq_symm π

/-- Bitwise complement `x ↦ !x` as an involution in `Equiv.Perm (BitString n)`. -/
@[expose] def bitFlipPerm (n : ℕ) : Equiv.Perm (BitString n) where
  toFun x i := !x i
  invFun x i := !x i
  left_inv x := funext fun i => Bool.not_not (x i)
  right_inv x := funext fun i => Bool.not_not (x i)

end Cslib.Circuits.Boolean.Iteration
