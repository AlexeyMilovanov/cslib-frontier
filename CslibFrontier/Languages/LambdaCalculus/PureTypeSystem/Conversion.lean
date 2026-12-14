/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Reduction
public import Cslib.Foundations.Relation.Defs
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Confluence
import Cslib.Foundations.Relation.Confluence
import Cslib.Foundations.Relation.Termination

/-!
# Injectivity and discrimination for beta conversion

Confluence turns conversion questions about rigid heads into componentwise conversion questions.
Dependent products and annotated abstractions are injective modulo beta conversion. Distinct sorts
remain distinct, and no sort is convertible to a dependent product.

These statements concern raw terms. They require no typing assumptions and therefore apply to
every specification of sorts, axioms, and product rules.

## Main results

* `conv_pi_iff`: beta-convertible products have beta-convertible domains and codomains.
* `conv_lam_iff`: beta-convertible annotated lambdas have convertible annotations and bodies.
* `conv_sort_iff`: sort constants are rigid under beta conversion.
* `not_conv_sort_pi`: a sort and a dependent product cannot be beta-convertible.
-/

public section

namespace Cslib.LambdaCalculus.PureTypeSystem

universe u

variable {S : Type u} {A A' B B' t t' : Term S}

/-- Sort constants are beta normal forms. -/
theorem normal_sort (s : S) : Relation.Normal Beta (Term.sort s) := by
  rintro ⟨u, h⟩
  cases h

/-- Variable occurrences are beta normal forms. -/
theorem normal_bvar (n : Nat) : Relation.Normal (@Beta S) (.bvar n) := by
  rintro ⟨u, h⟩
  cases h

/-- Every reduct of a dependent product has the same outer constructor, with reduced components. -/
theorem Red.pi_inv (h : Red (.pi A B) t) :
    ∃ A' B', t = .pi A' B' ∧ Red A A' ∧ Red B B' := by
  induction h with
  | refl => exact ⟨A, B, rfl, .refl, .refl⟩
  | tail _ h ih =>
    obtain ⟨C, D, rfl, hA, hB⟩ := ih
    cases h with
    | piDomain h => exact ⟨_, _, rfl, hA.tail h, hB⟩
    | piBody h => exact ⟨_, _, rfl, hA, hB.tail h⟩

/-- Every reduct of an annotated lambda has reduced annotation and body. -/
theorem Red.lam_inv (h : Red (.lam A t) t') :
    ∃ A' u, t' = .lam A' u ∧ Red A A' ∧ Red t u := by
  induction h with
  | refl => exact ⟨A, t, rfl, .refl, .refl⟩
  | tail _ h ih =>
    obtain ⟨C, u, rfl, hA, ht⟩ := ih
    cases h with
    | lamDomain h => exact ⟨_, _, rfl, hA.tail h, ht⟩
    | lamBody h => exact ⟨_, _, rfl, hA, ht.tail h⟩

/-- Dependent products are injective modulo beta conversion. -/
theorem conv_pi_iff : Conv (.pi A B) (.pi A' B') ↔ Conv A A' ∧ Conv B B' := by
  constructor
  · intro h
    obtain ⟨c, h₁, h₂⟩ := beta_confluent.to_churchRosser h
    obtain ⟨C, D, rfl, hAC, hBD⟩ := Red.pi_inv h₁
    obtain ⟨C', D', heq, hA'C', hB'D'⟩ := Red.pi_inv h₂
    cases heq
    exact ⟨.trans _ _ _ hAC.to_eqvGen (.symm _ _ hA'C'.to_eqvGen),
      .trans _ _ _ hBD.to_eqvGen (.symm _ _ hB'D'.to_eqvGen)⟩
  · rintro ⟨hA, hB⟩
    exact Conv.pi hA hB

/-- Annotated abstractions are injective modulo beta conversion. -/
theorem conv_lam_iff : Conv (.lam A t) (.lam A' t') ↔ Conv A A' ∧ Conv t t' := by
  constructor
  · intro h
    obtain ⟨c, h₁, h₂⟩ := beta_confluent.to_churchRosser h
    obtain ⟨C, u, rfl, hAC, htu⟩ := Red.lam_inv h₁
    obtain ⟨C', u', heq, hA'C', ht'u'⟩ := Red.lam_inv h₂
    cases heq
    exact ⟨.trans _ _ _ hAC.to_eqvGen (.symm _ _ hA'C'.to_eqvGen),
      .trans _ _ _ htu.to_eqvGen (.symm _ _ ht'u'.to_eqvGen)⟩
  · rintro ⟨hA, ht⟩
    exact Conv.lam hA ht

/-- Beta conversion between sort constants is literal equality of their sort labels. -/
theorem conv_sort_iff {s s' : S} : Conv (.sort s) (.sort s') ↔ s = s' := by
  constructor
  · intro h
    exact Term.sort.inj <|
      Relation.ChurchRosser.normal_eq beta_confluent.to_churchRosser
        (normal_sort s) (normal_sort s') h
  · rintro rfl
    exact .refl _

/-- A sort constant cannot be beta-convertible to a dependent product. -/
theorem not_conv_sort_pi (s : S) (A B : Term S) : ¬ Conv (.sort s) (.pi A B) := by
  intro h
  obtain ⟨c, hs, hp⟩ := beta_confluent.to_churchRosser h
  obtain ⟨C, D, rfl, _, _⟩ := Red.pi_inv hp
  have heq := (normal_sort s).reflTransGen_eq hs
  cases heq

end Cslib.LambdaCalculus.PureTypeSystem
