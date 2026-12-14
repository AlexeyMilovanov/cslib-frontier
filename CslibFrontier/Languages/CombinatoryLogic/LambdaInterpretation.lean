/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Relation.Defs
public import Cslib.Languages.CombinatoryLogic.Defs
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.FullBeta
import Cslib.Foundations.Relation.Termination

/-!
# Interpreting SKI combinators as lambda terms

`SKI.toLambda` interprets the existing SKI syntax in the existing locally nameless untyped lambda
calculus. The primitive combinators denote `λx. x`, `λx y. x`, and `λx y z. x z (y z)`.
The interpretation is closed, preserves application, and simulates every SKI reduction by a
nonempty sequence of beta reductions. Consequently, strong beta normalization of an interpretation
implies strong normalization of the original SKI term.

The interpretations of `S` and `K` follow [Selinger2013], §5.5, printed page 41, with de Bruijn
indices in place of named binders and the identity combinator added as a primitive. The operational
simulation is a library integration proof connecting the two existing reduction relations.

## Main definitions

* `SKI.toLambda`: interpretation into locally nameless lambda terms.

## Main results

* `Red.toLambda`: each SKI step has a nonempty beta-reduction simulation.
* `MRed.toLambda`: finite SKI reductions are preserved by interpretation.
* `sn_of_toLambda`: strong normalization is reflected by the interpretation.

## References

* [Selinger2013], §5.5, Definition (Translations between combinatory logic and lambda calculus).
-/

public section

namespace Cslib.SKI

open LambdaCalculus.LocallyNameless.Untyped

universe u

variable {Var : Type u}

/-- The lambda interpretation of an SKI term, using de Bruijn indices for its bound variables. -/
@[expose] def toLambda : SKI → Term Var
  | .S => .abs (.abs (.abs (.app (.app (.bvar 2) (.bvar 0)) (.app (.bvar 1) (.bvar 0)))))
  | .K => .abs (.abs (.bvar 1))
  | .I => .abs (.bvar 0)
  | .app f a => .app f.toLambda a.toLambda

/-- Lambda interpretations have no dangling bound indices. -/
theorem toLambda_lc (t : SKI) : (t.toLambda : Term Var).LC := by
  induction t with
  | S =>
    exact .abs ∅ _ fun x _ => .abs ∅ _ fun y _ => .abs ∅ _ fun z _ =>
      .app (.app (.fvar x) (.fvar z)) (.app (.fvar y) (.fvar z))
  | K => exact .abs ∅ _ fun x _ => .abs ∅ _ fun _ _ => .fvar x
  | I => exact .abs ∅ _ fun x _ => .fvar x
  | app f a ihf iha => exact .app ihf iha

/-- Lambda interpretations contain no free variables. -/
@[simp] theorem toLambda_fv [DecidableEq Var] (t : SKI) : (t.toLambda : Term Var).fv = ∅ := by
  induction t <;> simp_all [toLambda]

open Term

private theorem toLambda_lcAt (t : SKI) : LcAt 0 (t.toLambda : Term Var) := by
  induction t <;> simp_all [toLambda]

/-- Interpreted `I` acts as the identity on every locally closed lambda term. -/
theorem toLambda_I_app (M : Term Var) (hM : M.LC) :
    FullBeta ((I.toLambda : Term Var).app M) M :=
  .base (.beta (toLambda_lc I) hM)

private theorem toLambda_K_app_lcAt (M N : Term Var) (hM : M.LC) (hN : N.LC)
    (hM₀ : LcAt 0 M) : Relation.TransGen FullBeta (((K.toLambda : Term Var).app M).app N) M := by
  have hMopen (k : Nat) (T : Term Var) : openRec k T M = M :=
    lcAt_openRec_above_lcAt M T 0 k (Nat.zero_le k) hM₀
  have hlam : M.abs.LC := by
    refine .abs ∅ _ fun x _ => ?_
    simpa only [open', hMopen] using hM
  have first : FullBeta ((K.toLambda : Term Var).app M) M.abs :=
    .base (.beta (toLambda_lc K) hM)
  have second : FullBeta (M.abs.app N) M := by
    simpa only [open', hMopen] using Xi.base (Beta.beta hlam hN)
  exact (Relation.TransGen.single (.appR hN first)).tail second

/-- Interpreted `K` discards its second argument by beta reduction. -/
theorem toLambda_K_app [HasFresh Var] (M N : Term Var) (hM : M.LC) (hN : N.LC) :
    Relation.TransGen FullBeta (((K.toLambda : Term Var).app M).app N) M :=
  toLambda_K_app_lcAt M N hM hN ((lcAt_iff_LC M).mpr hM)

private theorem toLambda_S_app_two_lcAt (M N : Term Var) (hM : M.LC) (hN : N.LC)
    (hM₀ : LcAt 0 M) :
    Relation.TransGen FullBeta (((S.toLambda : Term Var).app M).app N)
      (.abs (.app (.app M (.bvar 0)) (.app N (.bvar 0)))) := by
  let firstBody : Term Var :=
    .abs (.abs (.app (.app M (.bvar 0)) (.app (.bvar 1) (.bvar 0))))
  let secondBody : Term Var := .abs (.app (.app M (.bvar 0)) (.app N (.bvar 0)))
  have hMopen (k : Nat) (T : Term Var) : openRec k T M = M :=
    lcAt_openRec_above_lcAt M T 0 k (Nat.zero_le k) hM₀
  have hfirst : firstBody.LC := by
    refine .abs ∅ _ fun y _ => ?_
    change LC (.abs (.app (.app (openRec 1 (.fvar y) M) (.bvar 0))
      (.app (.fvar y) (.bvar 0))))
    rw [hMopen]
    refine .abs ∅ _ fun z _ => ?_
    change LC (.app (.app (openRec 0 (.fvar z) M) (.fvar z)) (.app (.fvar y) (.fvar z)))
    rw [hMopen]
    exact .app (.app hM (.fvar z)) (.app (.fvar y) (.fvar z))
  have first : FullBeta ((S.toLambda : Term Var).app M) firstBody :=
    .base (.beta (toLambda_lc S) hM)
  have second : FullBeta (firstBody.app N) secondBody := by
    simpa [firstBody, secondBody, open', openRec, hMopen] using
      Xi.base (Beta.beta hfirst hN)
  exact (Relation.TransGen.single (.appR hN first)).tail second

/-- Applying interpreted `S` to two locally closed terms reduces to `λz. (M z) (N z)`. -/
theorem toLambda_S_app_two [HasFresh Var] (M N : Term Var) (hM : M.LC) (hN : N.LC) :
    Relation.TransGen FullBeta (((S.toLambda : Term Var).app M).app N)
      (.abs (.app (.app M (.bvar 0)) (.app N (.bvar 0)))) :=
  toLambda_S_app_two_lcAt M N hM hN ((lcAt_iff_LC M).mpr hM)

private theorem toLambda_S_app_lcAt (M N P : Term Var) (hM : M.LC) (hN : N.LC) (hP : P.LC)
    (hM₀ : LcAt 0 M) (hN₀ : LcAt 0 N) :
    Relation.TransGen FullBeta ((((S.toLambda : Term Var).app M).app N).app P)
      ((M.app P).app (N.app P)) := by
  let secondBody : Term Var := .abs (.app (.app M (.bvar 0)) (.app N (.bvar 0)))
  have hMopen (k : Nat) (T : Term Var) : openRec k T M = M :=
    lcAt_openRec_above_lcAt M T 0 k (Nat.zero_le k) hM₀
  have hNopen (k : Nat) (T : Term Var) : openRec k T N = N :=
    lcAt_openRec_above_lcAt N T 0 k (Nat.zero_le k) hN₀
  have hsecond : secondBody.LC := by
    refine .abs ∅ _ fun z _ => ?_
    change LC (.app (.app (openRec 0 (.fvar z) M) (.fvar z))
      (.app (openRec 0 (.fvar z) N) (.fvar z)))
    rw [hMopen, hNopen]
    exact .app (.app hM (.fvar z)) (.app hN (.fvar z))
  have h12 := (toLambda_S_app_two_lcAt M N hM hN hM₀).lift (p := @FullBeta Var)
    (fun T => T.app P) fun _ _ step => .appR hP step
  have third : FullBeta (secondBody.app P) ((M.app P).app (N.app P)) := by
    simpa [secondBody, open', openRec, hMopen, hNopen] using
      Xi.base (Beta.beta hsecond hP)
  exact h12.tail third

/-- Interpreted `S` distributes its third argument by beta reduction. -/
theorem toLambda_S_app [HasFresh Var] (M N P : Term Var) (hM : M.LC) (hN : N.LC) (hP : P.LC) :
    Relation.TransGen FullBeta ((((S.toLambda : Term Var).app M).app N).app P)
      ((M.app P).app (N.app P)) :=
  toLambda_S_app_lcAt M N P hM hN hP ((lcAt_iff_LC M).mpr hM) ((lcAt_iff_LC N).mpr hN)

/-- Every SKI reduction is simulated by a nonempty sequence of full beta reductions. -/
theorem Red.toLambda {t u : SKI} (h : Red t u) :
    Relation.TransGen FullBeta (t.toLambda : Term Var) u.toLambda := by
  induction h with
  | red_S x y z =>
    exact toLambda_S_app_lcAt _ _ _ (toLambda_lc x) (toLambda_lc y) (toLambda_lc z)
      (toLambda_lcAt x) (toLambda_lcAt y)
  | red_K x y => exact toLambda_K_app_lcAt _ _ (toLambda_lc x) (toLambda_lc y) (toLambda_lcAt x)
  | red_I x => exact .single (toLambda_I_app _ (toLambda_lc x))
  | red_head x x' y _ ih =>
    exact ih.lift (p := @FullBeta Var) (fun M => M.app y.toLambda)
      fun _ _ step => Xi.appR (toLambda_lc y) step
  | red_tail x y y' _ ih =>
    exact ih.lift (p := @FullBeta Var) (fun N => x.toLambda.app N)
      fun _ _ step => Xi.appL (toLambda_lc x) step

/-- Finite SKI reduction sequences are preserved by the lambda interpretation. -/
theorem MRed.toLambda {t u : SKI} (h : Relation.ReflTransGen Red t u) :
    Relation.ReflTransGen FullBeta (t.toLambda : Term Var) u.toLambda :=
  h.lift' (p := @FullBeta Var) (SKI.toLambda (Var := Var))
    fun _ _ step => step.toLambda.to_reflTransGen

/-- Strong beta normalization of the interpretation implies strong normalization in SKI. -/
theorem sn_of_toLambda {t : SKI} (h : Relation.SN FullBeta (t.toLambda : Term Var)) :
    Relation.SN Red t :=
  h.transGen.onFun_of_image.of_le fun _ _ step => step.toLambda

end Cslib.SKI
