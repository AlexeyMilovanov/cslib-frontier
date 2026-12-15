/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Unification

/-!
# A fixed signature for unification

The reduction from monotone circuit value and the translation to simple DAGs
use the same grammar. A zero in the prefix traversal has two arguments.
All other symbols are leaves.

## Main definitions

* `language` has two constants and a binary constructor. `Term` uses natural
  numbers for variables.
* `symbolCode` numbers these symbols for `encUnificationInstance`.

## Main results

* `termCode_pair` describes the traversal at a binary constructor.
-/

public section

open FirstOrder

namespace Cslib.Complexity.Unification

/-- The fixed signature's symbols: two constants and one binary constructor. -/
inductive Symbol : ℕ → Type
  /-- The first constant. -/
  | zero : Symbol 0
  /-- The second constant. -/
  | one : Symbol 0
  /-- The binary constructor. -/
  | pair : Symbol 2
  deriving DecidableEq

/-- The fixed signature. -/
@[expose] def language : FirstOrder.Language := ⟨Symbol, fun _ => Empty⟩

instance (n : ℕ) : DecidableEq (language.Functions n) :=
  inferInstanceAs (DecidableEq (Symbol n))

/-- Finite terms over the fixed signature, with natural-number variables. -/
abbrev Term := language.Term ℕ

/-- Prefix symbols numbered from zero. The constructor has number 0, the constants
have numbers 1 and 2, and a variable `v` has number `v + 3`. -/
@[expose] def symbolCode : ℕ ⊕ (Σ n, language.Functions n) ↪ ℕ where
  toFun
    | .inl v => v + 3
    | .inr ⟨_, Symbol.pair⟩ => 0
    | .inr ⟨_, Symbol.zero⟩ => 1
    | .inr ⟨_, Symbol.one⟩ => 2
  inj' := by
    rintro (a | ⟨_, _ | _ | _⟩) (b | ⟨_, _ | _ | _⟩) h <;> simp at h ⊢
    omega

/-- A variable is a leaf with number at least three. -/
theorem termCode_var (v : ℕ) : termCode symbolCode (.var v) = [v + 3] := rfl

/-- The first constant is encoded by one. -/
theorem termCode_zero (args : Fin 0 → Term) :
    termCode symbolCode (.func Symbol.zero args) = [1] := rfl

/-- The second constant is encoded by two. -/
theorem termCode_one (args : Fin 0 → Term) :
    termCode symbolCode (.func Symbol.one args) = [2] := rfl

/-- The prefix traversal of a pair visits the left subtree before the right subtree. -/
theorem termCode_pair (args : Fin 2 → Term) :
    termCode symbolCode (.func Symbol.pair args) =
      0 :: (termCode symbolCode (args 0) ++ termCode symbolCode (args 1)) := by
  simp [termCode, Language.Term.listEncode, List.finRange_succ, symbolCode]

end Cslib.Complexity.Unification
