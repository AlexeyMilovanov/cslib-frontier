/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Reduction
public import Cslib.Foundations.Relation.Defs
import Cslib.Foundations.Relation.Basic
import Cslib.Foundations.Relation.Confluence

/-!
# Confluence of annotated beta reduction

Parallel reduction contracts any collection of redexes in one step. Every parallel reduct of a
term reduces in parallel to its complete development. This gives the diamond property; the
existing abstract relation library then gives confluence of full beta reduction.

The statement is about arbitrary raw annotated terms over arbitrary sorts, so it applies to every
pure type system regardless of its sort axioms and product rules. No normalization premise is used.

## Main definitions

* `Parallel`: parallel beta reduction under applications, annotations and binders.
* `Term.develop`: complete development of all redexes already present in a term.

## Main results

* `Parallel.complete`: every parallel reduct reduces to the complete development.
* `parallel_diamond`: parallel reduction has the diamond property.
* `beta_confluent`: full beta reduction is confluent.

## References

* [Barendregt1991], Theorem 2.3(i), printed page 131, states confluence on the raw syntax of
  Definition 2.1. The formal syntax uses de Bruijn binders and an arbitrary type of constant labels.
* [Selinger2013], Lemma 4.8, printed pages 30–31, supplies the complete-development argument.
  The proof adapts its beta-reduction part to annotated abstractions and dependent products.
-/

public section

namespace Cslib.LambdaCalculus.PureTypeSystem

universe u

variable {S : Type u}

/-- Parallel beta reduction of annotated dependent lambda terms. -/
inductive Parallel : Term S → Term S → Prop
  /-- Sorts reduce to themselves. -/
  | sort (s : S) : Parallel (.sort s) (.sort s)
  /-- Variables reduce to themselves. -/
  | bvar (n : ℕ) : Parallel (.bvar n) (.bvar n)
  /-- Reduce both components of an application. -/
  | app {f f' a a' : Term S} :
      Parallel f f' → Parallel a a' → Parallel (.app f a) (.app f' a')
  /-- Reduce a lambda's annotation and body. -/
  | lam {A A' t t' : Term S} :
      Parallel A A' → Parallel t t' → Parallel (.lam A t) (.lam A' t')
  /-- Reduce both components of a dependent product. -/
  | pi {A A' B B' : Term S} :
      Parallel A A' → Parallel B B' → Parallel (.pi A B) (.pi A' B')
  /-- Contract a redex after reducing its body and argument. -/
  | beta {A t t' a a' : Term S} :
      Parallel t t' → Parallel a a' → Parallel (.app (.lam A t) a) (t'.instantiate a')

/-- Contract all redexes already present in a term, recursively, in one complete development. -/
@[expose] def Term.develop : Term S → Term S
  | .sort s => .sort s
  | .bvar n => .bvar n
  | .app (.lam _ t) a => (develop t).instantiate (develop a)
  | .app f a => .app (develop f) (develop a)
  | .lam A t => .lam (develop A) (develop t)
  | .pi A B => .pi (develop A) (develop B)

/-- Parallel reduction is reflexive on all raw terms. -/
theorem Parallel.refl (t : Term S) : Parallel t t := by
  induction t with
  | sort => exact .sort _
  | bvar => exact .bvar _
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | lam _ _ ih₁ ih₂ => exact .lam ih₁ ih₂
  | pi _ _ ih₁ ih₂ => exact .pi ih₁ ih₂

variable {t t' a a' : Term S}

/-- Parallel reduction respects arbitrary variable renamings. -/
theorem Parallel.rename (h : Parallel t t') (ρ : Nat → Nat) :
    Parallel (t.rename ρ) (t'.rename ρ) := by
  induction h generalizing ρ with
  | sort => exact .sort _
  | bvar => exact .bvar _
  | app _ _ ihf iha => exact .app (ihf ρ) (iha ρ)
  | lam _ _ ihA iht => exact .lam (ihA ρ) (iht (Term.liftRen ρ))
  | pi _ _ ihA ihB => exact .pi (ihA ρ) (ihB (Term.liftRen ρ))
  | beta _ _ iht iha =>
    simp only [Term.rename, Term.rename_instantiate]
    exact .beta (iht (Term.liftRen ρ)) (iha ρ)

/-- Simultaneous substitution preserves parallel reduction in terms and arguments together. -/
theorem Parallel.subst (h : Parallel t t') {σ τ : Nat → Term S}
    (hστ : ∀ n, Parallel (σ n) (τ n)) :
    Parallel (t.subst σ) (t'.subst τ) := by
  have hlift : ∀ {σ τ : Nat → Term S}, (∀ n, Parallel (σ n) (τ n)) →
      ∀ n, Parallel (Term.liftSub σ n) (Term.liftSub τ n) := by
    intro σ τ h n
    cases n with
    | zero => exact .bvar _
    | succ n => exact (h n).rename Nat.succ
  induction h generalizing σ τ with
  | sort => exact .sort _
  | bvar n => exact hστ n
  | app _ _ ihf iha => exact .app (ihf hστ) (iha hστ)
  | lam _ _ ihA iht => exact .lam (ihA hστ) (iht (hlift hστ))
  | pi _ _ ihA ihB => exact .pi (ihA hστ) (ihB (hlift hστ))
  | beta _ _ iht iha =>
    simp only [Term.subst, Term.subst_instantiate]
    exact .beta (iht (hlift hστ)) (iha hστ)

/-- Parallel reduction is compatible with beta instantiation. -/
theorem Parallel.instantiate (ht : Parallel t t') (ha : Parallel a a') :
    Parallel (t.instantiate a) (t'.instantiate a') :=
  ht.subst fun
    | 0 => ha
    | n + 1 => .bvar n

/-- A single beta step is a parallel step. -/
theorem Beta.to_parallel (h : Beta t t') : Parallel t t' := by
  induction h with
  | beta => exact .beta (.refl _) (.refl _)
  | appLeft _ ih => exact .app ih (.refl _)
  | appRight _ ih => exact .app (.refl _) ih
  | lamDomain _ ih => exact .lam ih (.refl _)
  | lamBody _ ih => exact .lam (.refl _) ih
  | piDomain _ ih => exact .pi ih (.refl _)
  | piBody _ ih => exact .pi (.refl _) ih

/-- A parallel step can be serialized into finitely many full beta steps. -/
theorem Parallel.to_red (h : Parallel t t') : Red t t' := by
  induction h with
  | sort | bvar => exact .refl
  | app _ _ ihf iha => exact Red.app ihf iha
  | lam _ _ ihA iht => exact Red.lam ihA iht
  | pi _ _ ihA ihB => exact Red.pi ihA ihB
  | beta _ _ iht iha =>
    exact (Red.app (Red.lam .refl iht) iha).tail (.beta _ _ _)

/-- Every parallel reduct reduces in parallel to the source's complete development. -/
theorem Parallel.complete (h : Parallel t t') : Parallel t' t.develop := by
  induction h with
  | sort => exact .sort _
  | bvar => exact .bvar _
  | lam _ _ ihA iht => exact .lam ihA iht
  | pi _ _ ihA ihB => exact .pi ihA ihB
  | beta _ _ iht iha => exact iht.instantiate iha
  | @app f f' a a' hf _ ihf iha =>
    cases f with
    | sort | bvar | app | pi => exact .app ihf iha
    | lam A t =>
      cases hf with
      | lam hA ht =>
        cases ihf with
        | lam _ iht => exact .beta iht iha

/-- Parallel beta reduction has the diamond property. -/
theorem parallel_diamond : Relation.Diamond (@Parallel S) :=
  fun h₁ h₂ => ⟨_, h₁.complete, h₂.complete⟩

/-- Parallel and ordinary beta reduction have the same reflexive transitive closure. -/
theorem parallel_reflTransGen : Relation.ReflTransGen (@Parallel S) = Red :=
  (Relation.reflTransGen_mono_closed (r₁ := @Beta S) (r₂ := @Parallel S)
    (fun _ _ h => h.to_parallel) (fun _ _ h => h.to_red)).symm

/-- Full beta reduction is confluent on all annotated terms over any sort type. -/
theorem beta_confluent : Relation.Confluent (@Beta S) := by
  change Relation.Diamond Red
  rw [← parallel_reflTransGen]
  exact parallel_diamond.to_confluent

end Cslib.LambdaCalculus.PureTypeSystem
