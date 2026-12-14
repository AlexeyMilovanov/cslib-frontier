/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Untyped.FixedPoint
public import Cslib.Foundations.Relation.Defs
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.Basic
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.FullBeta
import Cslib.Foundations.Relation.Confluence
import Cslib.Foundations.Relation.Termination
import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.StrongNorm
import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.FullBetaConfluence

/-!
# Divergence and the distinction between normalization notions

The explicit closed term `omega = (λx. x x) (λx. x x)` reduces only to itself. It is therefore
neither normalizable nor strongly normalizing, and the existing strong normalization theorem
excludes a simple typing for it in every context.

More generally, by confluence of full beta reduction, no term satisfying the fixed-point
conversion `F x =β x (F x)` on free variables has a beta-normal form. Applying this to `curry` and
`turing` shows both are non-normalizable and untypable in STLC.

Erasing `omega` with a constant function yields a weakly normalizing term which still admits an
infinite reduction. This witnesses the strict distinction between weak and strong normalization
using the library's full beta-reduction relation.

## Main definitions

* `omega`: the self-application loop `(λx. x x) (λx. x x)`.

## Main results

* `omega_step_iff`: `omega` is the unique one-step full beta reduct of `omega`.
* `not_normalizable_omega`: `omega` has no beta-normal form.
* `not_sn_omega`: self-application has an infinite beta-reduction.
* `not_typing_omega`: no simple type can be assigned to `omega`, even in an open context.
* `not_normalizable_of_fixedPoint`: no fixed-point combinator has a beta-normal form.
* `not_normalizable_curry`, `not_normalizable_turing`: `curry` and `turing` have no normal form.
* `not_typing_curry`, `not_typing_turing`: `curry` and `turing` have no simple typing.
* `exists_normalizable_not_sn`: weak normalization does not imply strong normalization.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

universe u v

variable {Var : Type u}

/-- The looping term `(λx. x x) (λx. x x)`. -/
@[expose] def omega : Term Var :=
  let selfApp : Term Var := (app (bvar 0) (bvar 0)).abs
  app selfApp selfApp

private theorem selfApp_lc : ((app (bvar 0) (bvar 0)).abs : Term Var).LC :=
  .abs ∅ _ fun x _ => .app (.fvar x) (.fvar x)

/-- The looping term has no dangling bound indices. -/
theorem omega_lc : (omega : Term Var).LC := .app selfApp_lc selfApp_lc

/-- A beta contraction of `omega` returns exactly the same term. -/
theorem omega_step : FullBeta (omega : Term Var) omega := by
  simpa [omega, open', openRec] using
    Xi.base (Beta.beta (selfApp_lc (Var := Var)) (selfApp_lc (Var := Var)))

private theorem normal_fvar (x : Var) : Relation.Normal FullBeta (fvar x) := by
  rintro ⟨_, h⟩
  cases h with
  | base h => cases h

private theorem normal_app_fvar_left (x : Var) {u : Term Var}
    (hu : Relation.Normal FullBeta u) : Relation.Normal FullBeta ((fvar x).app u) := by
  rintro ⟨_, h⟩
  cases h with
  | base h => cases h
  | appL _ hs => exact hu ⟨_, hs⟩
  | appR _ hs => exact normal_fvar x ⟨_, hs⟩

private theorem normal_selfApp [HasFresh Var] :
    Relation.Normal FullBeta ((app (bvar 0) (bvar 0)).abs : Term Var) := by
  rintro ⟨_, h⟩
  cases h with
  | base h => cases h
  | abs L hs =>
    obtain ⟨x, hx⟩ := fresh_exists L
    exact normal_app_fvar_left x (normal_fvar x) ⟨_, hs x hx⟩

/-- Under a fresh-variable supply, `omega` is its own unique one-step full beta reduct. -/
theorem omega_step_iff [HasFresh Var] {t : Term Var} :
    FullBeta (omega : Term Var) t ↔ t = omega := by
  refine ⟨fun h => ?_, ?_⟩
  · cases h with
    | base h =>
      cases h
      rfl
    | appL _ hs => exact (normal_selfApp ⟨_, hs⟩).elim
    | appR _ hs => exact (normal_selfApp ⟨_, hs⟩).elim
  · rintro rfl
    exact omega_step

/-- The looping term `omega` has no full beta-normal form. -/
theorem not_normalizable_omega [HasFresh Var] :
    ¬ Relation.Normalizable FullBeta (omega : Term Var) := by
  rintro ⟨nf, hstar, hnf⟩
  have heq : nf = omega := by
    clear hnf
    induction hstar with
    | refl => rfl
    | tail _ hstep ih =>
      subst ih
      exact omega_step_iff.mp hstep
  exact hnf (heq ▸ ⟨omega, omega_step⟩)

/-- The explicit self-application loop is not strongly normalizing. -/
theorem not_sn_omega : ¬ Relation.SN FullBeta (omega : Term Var) :=
  fun h => (Relation.SN.iff_isEmpty_chain.mp h).false ⟨fun _ => omega, rfl, fun _ => omega_step⟩

/-- The looping term has no simple typing in any context. -/
theorem not_typing_omega [HasFresh Var] {Base : Type v}
    (Γ : Context Var (Stlc.Ty Base)) (τ : Stlc.Ty Base) : ¬ Stlc.Typing Γ omega τ := by
  classical
  intro h
  exact not_sn_omega (Stlc.strong_norm h)

private theorem ne_app_right : ∀ (b a : Term Var), b ≠ a.app b
  | .bvar _, _, h => by cases h
  | .fvar _, _, h => by cases h
  | .abs _, _, h => by cases h
  | .app _ r, _, h => ne_app_right r _ (Term.app.inj h).2

/-- No term satisfying the fixed-point conversion `F x =β x (F x)` on free variables has a
full beta-normal form. -/
theorem not_normalizable_of_fixedPoint [HasFresh Var] {F : Term Var}
    (hfix : ∀ x : Var,
      Relation.EqvGen FullBeta (F.app (fvar x)) ((fvar x).app (F.app (fvar x)))) :
    ¬ Relation.Normalizable FullBeta F := by
  classical
  rintro ⟨N, hFN, hN⟩
  obtain ⟨x, hx⟩ := fresh_exists N.fv
  have hstep : Relation.ReflTransGen FullBeta (F.app (fvar x)) (N.app (fvar x)) :=
    FullBeta.redex_app_l_cong hFN (.fvar x)
  have hu : ∃ u : Term Var,
      Relation.ReflTransGen FullBeta (F.app (fvar x)) u ∧ Relation.Normal FullBeta u := by
    by_cases hbeta : ∃ M : Term Var, N = M.abs ∧ M.abs.LC
    · rcases hbeta with ⟨M, rfl, hMlc⟩
      refine ⟨M ^ fvar x, hstep.tail (.base (.beta hMlc (.fvar x))), ?_⟩
      rintro ⟨R, hR⟩
      have habs : FullBeta (M⟦0 ↝ fvar x⟧⟦0 ↜ x⟧.abs) (R⟦0 ↜ x⟧.abs) :=
        FullBeta.step_abs_close hR
      rw [← open_close x M 0 hx] at habs
      exact hN ⟨_, habs⟩
    · refine ⟨N.app (fvar x), hstep, ?_⟩
      rintro ⟨R, hR⟩
      cases hR with
      | base hb =>
        cases hb with
        | beta hlc _ => exact hbeta ⟨_, rfl, hlc⟩
      | appL _ hs => exact normal_fvar x ⟨_, hs⟩
      | appR _ hs => exact hN ⟨_, hs⟩
  obtain ⟨u, hFu, hunorm⟩ := hu
  have hxFu : Relation.ReflTransGen FullBeta ((fvar x).app (F.app (fvar x))) ((fvar x).app u) :=
    FullBeta.redex_app_r_cong hFu (.fvar x)
  have heqv : Relation.EqvGen FullBeta u ((fvar x).app u) :=
    .trans _ _ _ (.symm _ _ hFu.to_eqvGen) (.trans _ _ _ (hfix x) hxFu.to_eqvGen)
  have heq : u = (fvar x).app u :=
    Relation.ChurchRosser.normal_eq
      (Relation.Confluent.to_churchRosser (confluent_fullBeta (Var := Var)))
      hunorm (normal_app_fvar_left x hunorm) heqv
  exact ne_app_right u (fvar x) heq

/-- Curry's fixed-point combinator has no full beta-normal form. -/
theorem not_normalizable_curry [HasFresh Var] :
    ¬ Relation.Normalizable FullBeta (curry : Term Var) :=
  not_normalizable_of_fixedPoint fun x =>
    Relation.join_reflTransGen_le_eqvGen _ _ (curry_join (fvar x) (.fvar x))

/-- Turing's fixed-point combinator has no full beta-normal form. -/
theorem not_normalizable_turing [HasFresh Var] :
    ¬ Relation.Normalizable FullBeta (turing : Term Var) :=
  not_normalizable_of_fixedPoint fun x => (turing_unfold (fvar x) (.fvar x)).to_eqvGen

/-- Curry's fixed-point combinator has no simple typing in any context. -/
theorem not_typing_curry [HasFresh Var] {Base : Type v}
    (Γ : Context Var (Stlc.Ty Base)) (τ : Stlc.Ty Base) : ¬ Stlc.Typing Γ curry τ := by
  classical
  exact fun h => not_normalizable_curry (Stlc.strong_norm h).normalizable

/-- Turing's fixed-point combinator has no simple typing in any context. -/
theorem not_typing_turing [HasFresh Var] {Base : Type v}
    (Γ : Context Var (Stlc.Ty Base)) (τ : Stlc.Ty Base) : ¬ Stlc.Typing Γ turing τ := by
  classical
  exact fun h => not_normalizable_turing (Stlc.strong_norm h).normalizable

/-- A term can have a beta-normal form while admitting infinite beta reductions. -/
theorem exists_normalizable_not_sn [Nonempty Var] :
    ∃ t : Term Var, Relation.Normalizable FullBeta t ∧ ¬ Relation.SN FullBeta t := by
  obtain ⟨x⟩ := ‹Nonempty Var›
  have hconst : ((fvar x).abs : Term Var).LC := .abs ∅ _ fun _ _ => .fvar x
  refine ⟨(fvar x).abs.app omega, ⟨fvar x, ?_, normal_fvar x⟩, ?_⟩
  · simpa [open', openRec] using
      Relation.ReflTransGen.single (Xi.base (Beta.beta hconst omega_lc))
  · exact fun h => not_sn_omega (sn_app_right (fvar x).abs omega hconst h)

end Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
