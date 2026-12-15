/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.TermRewriting.Unification
public import Mathlib.ModelTheory.Encoding

/-!
# Unifiability of finite first-order terms

An equation is solvable if a substitution makes its two sides syntactically equal.
Only variables occurring in the equation need to move, so total substitutions give the same
decision problem as the finitely supported substitutions in [DworkKanellakisMitchell1984], §2.2.

## Main definitions

* `Cslib.Complexity.UnificationInstance` and `Cslib.Complexity.Unifiable` give the input and
  the decision problem over any first-order language.
* `Cslib.Complexity.Unification.termCode` and `Cslib.Complexity.Unification.encTerm` encode
  a term in prefix order using a supplied numbering of variables and function symbols.
* `Cslib.Complexity.encUnificationInstance` encodes an equation as two binary prefix traversals.

## Main results

* `Cslib.Complexity.mem_unifiable_of_isUnifier` accepts a unifier over another variable type.
* `Cslib.Complexity.mem_unifiable_iff_finite_support` shows that finite support suffices.
* `Cslib.Complexity.mem_unifiable_iff_unify` relates membership to the library unifier.
-/

public section

open Cslib.TermRewriting FirstOrder Turing.MultiTapeTM

namespace Cslib.Complexity

/-- A finite first-order equation over a language `L`, with variables in `α`. -/
structure UnificationInstance (L : FirstOrder.Language) (α : Type*) where
  /-- Left side of the equation. -/
  lhs : L.Term α
  /-- Right side of the equation. -/
  rhs : L.Term α

/-- Equations whose two sides become equal under a substitution by finite terms. -/
@[expose] def Unifiable (L : FirstOrder.Language) (α : Type*) : Set (UnificationInstance L α) :=
  {p | ∃ σ : α → L.Term α, IsUnifier σ p.lhs p.rhs}

section

variable {L : FirstOrder.Language} {α : Type*}

/-- A unifier may use a different variable type in its images. A most general unifier
witnesses solvability over the original variables. -/
theorem mem_unifiable_of_isUnifier {β : Type*} {s t : L.Term α}
    {σ : α → L.Term β} (h : IsUnifier σ s t) :
    ⟨s, t⟩ ∈ Unifiable L α := by
  obtain ⟨μ, hm, _⟩ := exists_isMGU_of_isUnifier h
  exact ⟨μ, hm.1⟩

/-- Solvability is unchanged if a substitution must fix all but finitely many variables. -/
theorem mem_unifiable_iff_finite_support (p : UnificationInstance L α) :
    p ∈ Unifiable L α ↔ ∃ σ : α → L.Term α, IsUnifier σ p.lhs p.rhs ∧
      Set.Finite {x | σ x ≠ Language.Term.var x} := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩
    let vars := p.lhs.varFinset ∪ p.rhs.varFinset
    let τ := fun x => if x ∈ vars then σ x else Language.Term.var x
    refine ⟨τ, ?_, vars.finite_toSet.subset ?_⟩
    · have agree (t : L.Term α) (ht : t.varFinset ⊆ vars) : t.subst τ = t.subst σ :=
        subst_eq_of_eq_on_termVars fun x hx =>
          ite_eq_left (ht ((mem_termVars_iff_mem_varFinset t x).mp hx))
      rw [IsUnifier, agree _ Finset.subset_union_left, agree _ Finset.subset_union_right]
      exact hσ
    · intro x hx
      by_contra h
      exact hx (ite_eq_right h)
  · rintro ⟨σ, hσ, _⟩
    exact ⟨σ, hσ⟩

variable [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]

/-- The unification algorithm succeeds exactly on the solvable equations. -/
theorem mem_unifiable_iff_unify (p : UnificationInstance L α) :
    p ∈ Unifiable L α ↔ (unify p.lhs p.rhs).isSome := by
  simp [Unifiable, Option.isSome_iff_ne_none, unify_eq_none_iff]

instance (p : UnificationInstance L α) : Decidable (p ∈ Unifiable L α) :=
  decidable_of_iff _ (mem_unifiable_iff_unify p).symm

end

namespace Unification

variable {L : FirstOrder.Language} {α : Type*}

/-- Number the variables and function symbols in a term's prefix traversal. -/
@[expose] def termCode (code : α ⊕ (Σ n, L.Functions n) ↪ ℕ) (t : L.Term α) : List ℕ :=
  t.listEncode.map code

/-- Prefix traversal with each symbol number framed in little-endian binary. -/
@[expose] def encTerm (code : α ⊕ (Σ n, L.Functions n) ↪ ℕ) : L.Term α ↪ List Bool :=
  ⟨fun t => encList encNat (termCode code t), fun _ _ h =>
    Language.Term.listEncode_injective (code.injective.list_map
      ((encList encNat).injective h))⟩

end Unification

/-- Binary prefix encoding of an equation. Frame the left term and append the right. -/
enc_structure encUnificationInstance (L : FirstOrder.Language.{0, _}) (α : Type)
    (code : α ⊕ (Σ n, L.Functions n) ↪ ℕ) : UnificationInstance L α where
  lhs : (Unification.encTerm code), rhs : (Unification.encTerm code)

end Cslib.Complexity
