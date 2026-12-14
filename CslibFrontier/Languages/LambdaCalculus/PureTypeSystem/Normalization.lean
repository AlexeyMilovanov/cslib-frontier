/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Reduction
public import Cslib.Foundations.Relation.Defs
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Conversion
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Confluence
import Cslib.Foundations.Relation.Basic
import Cslib.Foundations.Relation.Confluence

/-!
# Certified beta normalization of strongly normalizing terms

`Term.step?` computes a full beta step together with its reduction certificate, choosing a root
redex first and otherwise searching left to right. It returns `none` exactly at beta-normal terms.
`Term.normalize` follows this strategy using an accessibility proof to justify termination.

This is an executable normalizer for terms supplied with strong-normalization evidence. It does not
assert that every raw term, or every term of every pure type system, is strongly normalizing.

## Main definitions

* `Term.StepResult`: a computed one-step beta reduct paired with its `Beta` certificate.
* `Term.step?`: a deterministic full-beta step selector returning `none` at normal forms.
* `Term.NormalForm`: a beta-normal term paired with its `Red` and `Relation.Normal` certificates.
* `Term.normalize`: full beta normalization from caller-supplied strong-normalization evidence.
* `Term.decideConv`: a beta-conversion decision procedure when sort equality is decidable.

## Main results

* `Term.step?_eq_none_iff`: the reduction strategy stops exactly at normal forms.
* `Term.normalize_eq_iff`: normal forms decide beta conversion of strongly normalizing terms.
-/

public section

namespace Cslib.LambdaCalculus.PureTypeSystem

universe u

variable {S : Type u} {A B f a t : Term S}

/-- An application is normal precisely when both components are normal and its head is not
a lambda. -/
private theorem normal_app_iff :
    Relation.Normal Beta (.app f a) ↔
      Relation.Normal Beta f ∧ Relation.Normal Beta a ∧ ∀ A t, f ≠ .lam A t := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨u, hu⟩
      exact h ⟨_, .appLeft hu⟩
    · rintro ⟨u, hu⟩
      exact h ⟨_, .appRight hu⟩
    · rintro A t rfl
      exact h ⟨_, .beta A t a⟩
  · rintro ⟨hf, ha, hn⟩ ⟨u, hu⟩
    cases hu with
    | beta => exact hn _ _ rfl
    | appLeft h => exact hf ⟨_, h⟩
    | appRight h => exact ha ⟨_, h⟩

/-- A lambda is normal exactly when its annotation and body are normal. -/
private theorem normal_lam_iff :
    Relation.Normal Beta (.lam A t) ↔ Relation.Normal Beta A ∧ Relation.Normal Beta t := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu⟩
      exact h ⟨_, .lamDomain hu⟩
    · rintro ⟨u, hu⟩
      exact h ⟨_, .lamBody hu⟩
  · rintro ⟨hA, ht⟩ ⟨u, hu⟩
    cases hu with
    | lamDomain h => exact hA ⟨_, h⟩
    | lamBody h => exact ht ⟨_, h⟩

/-- A dependent product is normal exactly when its domain and codomain are normal. -/
private theorem normal_pi_iff :
    Relation.Normal Beta (.pi A B) ↔ Relation.Normal Beta A ∧ Relation.Normal Beta B := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu⟩
      exact h ⟨_, .piDomain hu⟩
    · rintro ⟨u, hu⟩
      exact h ⟨_, .piBody hu⟩
  · rintro ⟨hA, hB⟩ ⟨u, hu⟩
    cases hu with
    | piDomain h => exact hA ⟨_, h⟩
    | piBody h => exact hB ⟨_, h⟩

namespace Term

/-- A computed beta reduct with a certificate for its single reduction step. -/
structure StepResult (t : Term S) where
  /-- The term reached after the step. -/
  term : Term S
  /-- The certified beta-reduction step. -/
  reduction : Beta t term

/-- A deterministic beta step with its certificate, or `none` if no step is possible. -/
@[expose] def step? : (t : Term S) → Option (StepResult t)
  | .sort _ => none
  | .bvar _ => none
  | .app (.lam A t) a => some ⟨t.instantiate a, .beta A t a⟩
  | .app f a =>
    ((step? f).map fun u => ⟨.app u.term a, .appLeft u.reduction⟩).or
      ((step? a).map fun u => ⟨.app f u.term, .appRight u.reduction⟩)
  | .lam A t =>
    ((step? A).map fun u => ⟨.lam u.term t, .lamDomain u.reduction⟩).or
      ((step? t).map fun u => ⟨.lam A u.term, .lamBody u.reduction⟩)
  | .pi A B =>
    ((step? A).map fun u => ⟨.pi u.term B, .piDomain u.reduction⟩).or
      ((step? B).map fun u => ⟨.pi A u.term, .piBody u.reduction⟩)

/-- The certified strategy returns no step exactly at beta-normal forms. -/
theorem step?_eq_none_iff (t : Term S) : t.step? = none ↔ Relation.Normal Beta t := by
  induction t with
  | sort s => exact ⟨fun _ => normal_sort s, fun _ => rfl⟩
  | bvar n => exact ⟨fun _ => normal_bvar n, fun _ => rfl⟩
  | lam A t ihA iht =>
    rw [normal_lam_iff, ← ihA, ← iht]
    simp only [step?, Option.or_eq_none_iff, Option.map_eq_none_iff]
  | pi A B ihA ihB =>
    rw [normal_pi_iff, ← ihA, ← ihB]
    simp only [step?, Option.or_eq_none_iff, Option.map_eq_none_iff]
  | app f a ihf iha =>
    rw [normal_app_iff, ← ihf, ← iha]
    cases f with
    | sort | bvar | app | pi =>
      simp only [step?, Option.or_eq_none_iff, Option.map_eq_none_iff]
      exact ⟨fun h => ⟨h.1, h.2, by intro A t h; cases h⟩,
        fun h => ⟨h.1, h.2.1⟩⟩
    | lam A t =>
      constructor
      · intro h
        cases h
      · rintro ⟨_, _, h⟩
        exact (h A t rfl).elim

/-- A normal form accompanied by a reduction from the original term. -/
structure NormalForm (t : Term S) where
  /-- The normal term produced by reduction. -/
  term : Term S
  /-- The input reduces to the output. -/
  reduction : Red t term
  /-- No beta step is available from the output. -/
  normal : Relation.Normal Beta term

/-- Execute full beta reduction to a normal form, given strong-normalization evidence. -/
def normalize (t : Term S) (h : Relation.SN Beta t) : NormalForm t :=
  Acc.recOn' h fun t _ ih =>
    match hs : t.step? with
    | none => ⟨t, .refl, (step?_eq_none_iff t).mp hs⟩
    | some u =>
      let result := ih u.term u.reduction
      ⟨result.term, result.reduction.head u.reduction, result.normal⟩

/-- Two strongly normalizing terms are beta-convertible exactly when their computed
normal forms agree. -/
theorem normalize_eq_iff {t u : Term S} (ht : Relation.SN Beta t) (hu : Relation.SN Beta u) :
    (t.normalize ht).term = (u.normalize hu).term ↔ Conv t u := by
  constructor
  · intro h
    have hr₁ := (t.normalize ht).reduction.to_eqvGen
    have hr₂ := (u.normalize hu).reduction.to_eqvGen
    rw [h] at hr₁
    exact .trans _ _ _ hr₁ (.symm _ _ hr₂)
  · intro h
    apply Relation.ChurchRosser.normal_eq beta_confluent.to_churchRosser
      (t.normalize ht).normal (u.normalize hu).normal
    exact .trans _ _ _ (.symm _ _ (t.normalize ht).reduction.to_eqvGen)
      (.trans _ _ _ h (u.normalize hu).reduction.to_eqvGen)

/-- Decide beta convertibility of two strongly normalizing terms by normalizing them. -/
def decideConv [DecidableEq S] (t u : Term S)
    (ht : Relation.SN Beta t) (hu : Relation.SN Beta u) : Decidable (Conv t u) :=
  decidable_of_iff ((t.normalize ht).term = (u.normalize hu).term) (normalize_eq_iff ht hu)

end Term

end Cslib.LambdaCalculus.PureTypeSystem
