/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Conversion
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.LambdaCube
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.TypingScoping
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Universes

/-! Boundary and witness checks for Pure Type Systems: capture-avoiding substitution, empty
contexts and empty specifications, lambda cube impredicativity boundary, non-injective sort
morphisms, scoping exclusions, typing uniqueness vs non-functional ambiguity, and predicative
universe hierarchy. -/

set_option linter.privateModule false

open Cslib.LambdaCalculus.PureTypeSystem

/-! ### Core substitution, reduction, and empty-specification boundaries -/

example : Term.subst (fun _ => .bvar 2)
    (.lam (.bvar 0) (.bvar 1) : Term Unit) = .lam (.bvar 2) (.bvar 3) := rfl

example : Term.instantiate (.lam (.sort ()) (.bvar 1) : Term Unit) (.bvar 0) =
    .lam (.sort ()) (.bvar 1) := rfl

example {S : Type} {n : Nat} {A : Term S} (h : Lookup [] n A) : False := by cases h

private def emptySpecification : Specification Unit where
  axioms _ _ := False
  rule _ _ _ := False

example {Γ : List (Term Unit)} {t A : Term Unit} (h : Typing emptySpecification Γ t A) :
    False := by
  induction h <;> assumption

/-! ### Lambda cube, sort morphisms, scoping, uniqueness, and universes -/

example : ¬ Cube.lambdaArrow.specification.rule .box .star .star := by
  simp [Cube.specification, Cube.lambdaArrow]

private def allSorts (S : Type) : Specification S where
  axioms _ _ := True
  rule _ _ _ := True

-- Non-injective sort translation collapsing `Bool` to `Unit`.
example : Typing (allSorts Unit) [] (.sort ()) (.sort ()) :=
  (Typing.sort (P := allSorts Bool) (s := false) (t := true) trivial).map
    { sortMap := fun _ => ()
      map_axioms := fun _ => trivial
      map_rule := fun _ => trivial }

example : ¬ Term.Scoped 0 (.lam (.bvar 0) (.bvar 0) : Term Unit) := fun h =>
  Nat.not_lt_zero 0 h.1

example {S : Type} (P : Specification S) (n : Nat) (A : Term S) :
    ¬ Typing P [] (.bvar n) A := fun h =>
  Nat.not_lt_zero n h.scoped.1

private def ambiguous : Specification Bool where
  axioms _ _ := True
  rule _ _ _ := False

-- Functionality is necessary for typing uniqueness: `ambiguous` assigns two non-convertible types.
example : Typing ambiguous [] (.sort false) (.sort false) ∧
    Typing ambiguous [] (.sort false) (.sort true) ∧
    ¬ Conv (Term.sort false) (.sort true) :=
  ⟨.sort trivial, .sort trivial, by rw [conv_sort_iff]; decide⟩

-- Strict predicativity: no type-in-type axiom.
example (i : Nat) : ¬ Universes.specification.axioms i i := by
  simp [Universes.specification]
