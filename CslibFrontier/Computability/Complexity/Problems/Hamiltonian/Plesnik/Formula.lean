/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Truth assignments and clause gadget states

Adapted from Luka Uljaj's rolling-die-np, commit
e66bec0db4b21567cfb6b5411a1b718ccc0cec54, DiceReduction/PlesnikFormula.lean.
-/

public section

namespace Cslib.Complexity.Plesnik

variable {n : ℕ}

/-- The Boolean sign is true for a positive occurrence. Repeated literals and
    repeated clauses are allowed. Clause indices distinguish every occurrence. -/
abbrev Literal (n : Nat) := Fin n × Bool
/-- A clause with three literal positions. -/
abbrev Clause (n : Nat) := Fin 3 → Literal n
/-- A width-three CNF formula over `n` available variables. -/
abbrev Formula (n : Nat) := List (Clause n)

/-- Every clause has a literal whose sign agrees with the variable assignment. -/
@[expose] def satisfies {n} (v : Fin n → Bool) (F : Formula n) : Prop :=
  ∀ C ∈ F, ∃ i, v (C i).1 = (C i).2

end Cslib.Complexity.Plesnik
