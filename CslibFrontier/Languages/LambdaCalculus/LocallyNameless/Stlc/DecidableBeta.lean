/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Untyped.Normalization
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.Basic
import Cslib.Foundations.Relation.Confluence
import Cslib.Foundations.Relation.Preserves
import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.Safety
import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.StrongNorm
import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.FullBetaConfluence

/-!
# Decidable beta equivalence for the simply typed lambda calculus

Upstream strong normalization supplies the termination proof for the executable full-beta
normalizer. Upstream confluence makes its output canonical, so syntactic equality of the
computed normal forms decides beta equivalence. The two input terms may be open and may have
different types or typing contexts; each typing derivation supplies its own normalization
guarantee.

This module proves decidability of beta equivalence for already typed terms. It does not
claim decidability for arbitrary untyped terms or implement type inference.

## Main definitions

* `Typing.normalForm`: compute a normal form from a typing derivation.
* `Typing.betaEquivalent`: decide beta equivalence of two typed terms as a Boolean.
* `Typing.decidableBetaEquivalence`: construct a `Decidable` proof for beta equivalence of two
  typed terms.

## Main results

* `Typing.normalForm_typing`: normalization preserves the input type.
* `Typing.eqvGen_iff_normalForm_eq`: two typed terms are beta equivalent iff their computed normal
  forms agree.
* `Typing.betaEquivalent_iff`: the computed Boolean decides beta equivalence.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc

open Untyped Term

universe u v w

variable {Var : Type u} [DecidableEq Var] [HasFresh Var]
variable {Base : Type v} {Base' : Type w}
variable {Γ : Context Var (Ty Base)} {Δ : Context Var (Ty Base')}
variable {M N : Term Var} {σ : Ty Base} {τ : Ty Base'}

/-- Compute a full beta-normal form of a simply typed term. -/
def Typing.normalForm (h : Typing Γ M σ) : Term Var :=
  (FullBeta.normalize M h.lc (strong_norm h)).term

/-- The computed normal form is reachable by full beta reduction. -/
theorem Typing.reduces_normalForm (h : Typing Γ M σ) :
    Relation.ReflTransGen FullBeta M h.normalForm :=
  (FullBeta.normalize M h.lc (strong_norm h)).reduces

/-- The computed term has no full beta successors. -/
theorem Typing.normalForm_normal (h : Typing Γ M σ) :
    Relation.Normal FullBeta h.normalForm :=
  (FullBeta.normalize M h.lc (strong_norm h)).normal

/-- Full normalization preserves the type and context of the input derivation. -/
theorem Typing.normalForm_typing (h : Typing Γ M σ) : Typing Γ h.normalForm σ :=
  (Relation.preserves_reflTransGen_iff.mpr
    (show Relation.Preserves FullBeta (fun K => Typing Γ K σ) from
      fun _ _ hstep ht => FullBeta.preservation hstep ht)) h.reduces_normalForm h

/-- Two typed terms are beta equivalent exactly when their computed normal forms agree. -/
theorem Typing.eqvGen_iff_normalForm_eq (hM : Typing Γ M σ) (hN : Typing Δ N τ) :
    Relation.EqvGen FullBeta M N ↔ hM.normalForm = hN.normalForm := by
  have hm := hM.reduces_normalForm.to_eqvGen
  have hn := hN.reduces_normalForm.to_eqvGen
  constructor
  · intro h
    exact Relation.ChurchRosser.normal_eq confluent_fullBeta.to_churchRosser
      hM.normalForm_normal hN.normalForm_normal
      (.trans _ _ _ (.symm _ _ hm) (.trans _ _ _ h hn))
  · intro heq
    rw [heq] at hm
    exact .trans _ _ _ hm (.symm _ _ hn)

/-- Decide beta equivalence by comparing computed normal forms. -/
def Typing.betaEquivalent (hM : Typing Γ M σ) (hN : Typing Δ N τ) : Bool :=
  decide (hM.normalForm = hN.normalForm)

/-- The executable Boolean test is sound and complete for beta equivalence. -/
theorem Typing.betaEquivalent_iff (hM : Typing Γ M σ) (hN : Typing Δ N τ) :
    hM.betaEquivalent hN = true ↔ Relation.EqvGen FullBeta M N := by
  simp only [betaEquivalent, decide_eq_true_eq]
  exact (hM.eqvGen_iff_normalForm_eq hN).symm

/-- A decidable proposition version of the same normalization algorithm. -/
def Typing.decidableBetaEquivalence (hM : Typing Γ M σ) (hN : Typing Δ N τ) :
    Decidable (Relation.EqvGen FullBeta M N) :=
  decidable_of_iff (hM.normalForm = hN.normalForm) (hM.eqvGen_iff_normalForm_eq hN).symm

end Cslib.LambdaCalculus.LocallyNameless.Stlc
