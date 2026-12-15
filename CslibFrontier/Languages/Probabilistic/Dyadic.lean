/-
Copyright (c) 2026 Peter Rindal, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.QueryCount

/-!
# Power-of-two draws in probabilistic programs

`IsDyadicDraw` restricts one draw to a power-of-two range. `AreDyadicDraws` checks every
private draw on every path of a program, irrespective of the answers to external queries.
-/

public section

namespace Cslib.Probability

/-- A private query with index `n` draws from `Fin (n + 1)`. Its size must be a power of two. -/
@[expose] def IsDyadicDraw (n : ℕ) : Prop := ∃ b : ℕ, n + 1 = 2 ^ b

@[simp]
theorem isDyadicDraw_zero : IsDyadicDraw 0 :=
  ⟨0, rfl⟩

@[simp]
theorem isDyadicDraw_one : IsDyadicDraw 1 :=
  ⟨1, rfl⟩

theorem isDyadicDraw_two_pow_sub_one (k : ℕ) : IsDyadicDraw (2 ^ k - 1) :=
  ⟨k, Nat.sub_add_cancel (Nat.one_le_two_pow (n := k))⟩

/-- Every private draw is dyadic. External calls are unrestricted by this predicate. -/
@[expose] def AreDyadicDraws {ι : Type*} {S : ι → Type} {α : Type}
    (program : ProbOracleComp S α) : Prop :=
  OracleComp.QueriesSatisfy (Sum.elim IsDyadicDraw (fun _ => True)) program

end Cslib.Probability
