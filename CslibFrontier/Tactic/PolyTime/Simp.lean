/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public meta import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Tactic.PolyTime.Init
public meta import CslibFrontier.Tactic.CertificatePreparation

/-!
# Definition-preserving `simp_all` rules for `polytime` and `ppt`

Provides the `PolyTime` Aesop normalization and fallback `simp_all` tactics, together with the
shared goal-head walker `Internal.hasGoalHead` used by both `PolyTime` and `PPT`.

## Main definitions

* `Cslib.Tactic.PolyTime.Internal.hasGoalHead`: check whether a goal (under binders, `let`s, and
  conjunctions) has a head constant satisfying a predicate.
* `Cslib.Tactic.PolyTime.Internal.polytimeNormSimp`: norm-priority `simp_all` rule that preserves
  reducible wrappers and folded encodings on efficiency goals.
* `Cslib.Tactic.PolyTime.Internal.polytimeSimpFallback`: low-priority fallback full `simp_all` on
  efficiency goals.
-/

public section

attribute [aesop safe apply (rule_sets := [PolyTime])] Nat.le_refl

attribute [aesop norm simp (rule_sets := [PolyTime])] forall_and

end

public meta section

namespace Cslib.Tactic.PolyTime

open Turing.MultiTapeTM Lean Meta Elab Tactic

/-- Whether `type` (peeling binders, `let`s, metadata, and `And` conjunctions) contains a
subgoal whose head constant satisfies `pred`. -/
partial def Internal.hasGoalHead (pred : Name → Bool) (type : Expr) : Bool :=
  match type.consumeMData with
  | .forallE _ _ body _ => Internal.hasGoalHead pred body
  | .letE _ _ _ body _ => Internal.hasGoalHead pred body
  | e =>
    if e.isAppOfArity ``And 2 then
      Internal.hasGoalHead pred e.getAppArgs[0]! || Internal.hasGoalHead pred e.getAppArgs[1]!
    else
      match e.getAppFn.constName? with
      | some name => pred name
      | none => false

/-- Whether `type` is an efficiency goal (possibly under binders or conjunctions) whose program
body must stay un-normalized until named certificates, local calls and `fun_prop` have tried. -/
private def isEfficiencyGoal (type : Expr) : Bool :=
  Internal.hasGoalHead (fun n =>
    n == ``ComputableInPolyTime ||
    n == `Turing.MultiTapeTM.ComputableInLogSpace ||
    n == `Cslib.Probability.IsPPTOn ||
    n == `Cslib.Probability.IsPPT ||
    n == `Cslib.Probability.IsOraclePPTOn ||
    n == `Cslib.Probability.IsOraclePPT) type

/-- Whether `type` is a closed PPT goal (possibly under binders or conjunctions) whose encoded
samplers `enc _ <$> sample _` must not be fused by monad-map `@[simp]` lemmas. -/
private def hasClosedPPTGoal (type : Expr) : Bool :=
  Internal.hasGoalHead (fun n =>
    n == `Cslib.Probability.IsPPTOn || n == `Cslib.Probability.IsPPT) type

/-- Collect all expression metavariables occurring in `goalType` or non-implementation local
declarations of `goal`. -/
private def collectGoalMVars (goal : MVarId) (goalType : Expr) :
    MetaM (Std.HashSet MVarId) :=
  goal.withContext do
    let mut goalMVars : Std.HashSet MVarId := {}
    if goalType.hasExprMVar then
      for m in ← getMVars goalType do goalMVars := goalMVars.insert m
    for decl in ← getLCtx do
      unless decl.isImplementationDetail do
        let dt ← instantiateMVars decl.type
        if dt.hasExprMVar then
          for m in ← getMVars dt do goalMVars := goalMVars.insert m
    return goalMVars

/-- Monad-map fusion lemmas erased during closed-PPT normalization so encoded samplers
(`enc _ <$> sample _`) stay intact. -/
private def closedPPTErasedSimpLemmas : Array Name := #[
  `bind_map_left, `LawfulMonad.bind_pure_comp,
  `Functor.map_map, `LawfulMonad.map_map, `map_bind,
  `PFunctor.FreeM.bind_pure_comp, `PFunctor.FreeM.map_bind]

/-- Build the `Simp.Context` for `polytimeSimpAll`, configuring definition preservation, local
`let` unfolding, and erased simp lemmas for closed PPT and folded encodings. -/
private def buildPolyTimeSimpContext (goal : MVarId) (goalType : Expr) (simpExt : SimpExtension)
    (preserveDefinitions closedPPT : Bool) : MetaM Simp.Context := goal.withContext do
  let config : Simp.Config :=
    if preserveDefinitions then
      if closedPPT then
        { zetaDelta := false }
      else
        { dsimp := false, proj := false, iota := false, zeta := false, zetaDelta := false }
    else
      {}
  let ctx ← Simp.mkContext
    (config := config)
    (simpTheorems := #[← simpExt.getTheorems, ← getSimpTheorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let ctx := ctx.setFailIfUnchanged false
  let ctx ← if ctx.config.zetaDelta || preserveDefinitions then pure ctx else do
    let mut thms := ctx.simpTheorems
    if thms.isEmpty then thms := #[{}]
    for decl in ← getLCtx do
      if decl.hasValue && !decl.isImplementationDetail then
        thms := thms.modify 0 (·.addLetDeclToUnfold decl.fvarId)
    pure (ctx.setSimpTheorems thms)
  let mut erased : Array Name := if closedPPT then closedPPTErasedSimpLemmas else #[]
  if isEfficiencyGoal goalType then
    if (goalType.find? (·.isConstOf ``List.headD)).isSome then
      erased := erased.push `List.headD_eq_head?_getD
    if (goalType.find? (·.isConstOf ``List.all)).isSome then
      erased := erased.push `List.all_eq_true
  if preserveDefinitions then
    erased := erased ++ #[`List.isEmpty_iff] ++ (← Cslib.Tactic.foldedEncodingSimpLemmas goal)
  if erased.isEmpty then
    return ctx
  -- Note: `eraseCore` silently ignores names that are not in the simp theorem set.
  let thms := ctx.simpTheorems.map fun t =>
    erased.foldl (init := t) fun acc nm => acc.eraseCore (.decl nm)
  return ctx.setSimpTheorems thms

/-- Collect non-implementation local declarations `(fvarId, type, value?)` of `m`. -/
private def collectLocalDeclSnapshots (m : MVarId) :
    MetaM (Array (FVarId × Expr × Option Expr)) :=
  m.withContext do
    let mut out := #[]
    for d in ← getLCtx do
      unless d.isImplementationDetail do
        let t ← instantiateMVars d.type
        let v ← d.value?.mapM instantiateMVars
        out := out.push (d.fvarId, t, v)
    return out

/-- Drop duplicate hypotheses appended by `Lean.Meta.simpAll` when an fvar sits inside an
unassigned metavariable's local context, and fail if the resulting goal is unchanged. -/
private def dedupAndVerifyChanged (goal newGoal : MVarId) (goalType : Expr)
    (preState : Tactic.SavedState) : TacticM MVarId := do
  let oldDecls ← collectLocalDeclSnapshots goal
  let mut oldCounts : Std.HashMap (Expr × Option Expr) Nat := {}
  for (_, t, v) in oldDecls do
    let pair := (t, v)
    oldCounts := oldCounts.insert pair (oldCounts.getD pair 0 + 1)
  let mut cleanedGoal := newGoal
  let mut seenCounts : Std.HashMap (Expr × Option Expr) Nat := {}
  let mut dupIds : Array FVarId := #[]
  for (fid, t, v) in ← collectLocalDeclSnapshots newGoal do
    let pair := (t, v)
    let oldCount := oldCounts.getD pair 0
    let seenCount := seenCounts.getD pair 0
    if seenCount < max 1 oldCount then
      seenCounts := seenCounts.insert pair (seenCount + 1)
    else
      dupIds := dupIds.push fid
  for fid in dupIds.reverse do
    cleanedGoal ← cleanedGoal.tryClear fid
  let newType ← cleanedGoal.withContext do instantiateMVars (← cleanedGoal.getType)
  if goalType == newType then
    let newDecls ← collectLocalDeclSnapshots cleanedGoal
    let mut newSet : Std.HashSet (Expr × Option Expr) := {}
    for (_, t, v) in newDecls do
      newSet := newSet.insert (t, v)
    let sameSet :=
      newSet.size == oldCounts.size &&
      oldCounts.fold (init := true) fun ok p _ => ok && newSet.contains p
    if sameSet then
      preState.restore
      throwError "polytime simp left goal unchanged"
  return cleanedGoal

/-- Run Aesop-style `simp_all` with the default and `PolyTime` simp sets, failing when nothing
changes or when a metavariable from the goal or context would be dropped. When
`preserveDefinitions` is true, `dsimp`, projection reduction, and `iota`/`zeta` reductions are
disabled so reducible `abbrev` wrappers and projections stay intact while `@[simp]` rewrite lemmas
still normalize associative/structural syntax. -/
private def polytimeSimpAll (preserveDefinitions : Bool) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let goalType ← instantiateMVars (← goal.getType)
  let goalMVars ← collectGoalMVars goal goalType
  let (_, _, simpExt, _, simprocExt) ← Aesop.Frontend.getGlobalRuleSetData `PolyTime
  let closedPPT := hasClosedPPTGoal goalType
  let ctx ← buildPolyTimeSimpContext goal goalType simpExt preserveDefinitions closedPPT
  let simprocs := #[← simprocExt.getSimprocs, ← Simp.getSimprocs]
  let preState ← saveState
  let simpResult ←
    if preserveDefinitions then
      Lean.Meta.simpAll goal ctx simprocs
    else
      Cslib.Tactic.withoutEncodingGuard (Lean.Meta.simpAll goal ctx simprocs)
  match simpResult with
  | (none, _) =>
    if ← goalMVars.toList.anyM fun m => not <$> m.isAssignedOrDelayedAssigned then
      preState.restore
      throwError "polytime simp dropped goal metavariables"
    replaceMainGoal []
  | (some newGoal, _) =>
    if newGoal == goal then
      throwError "polytime simp left goal unchanged"
    if closedPPT || !goalMVars.isEmpty then
      let cleanedGoal ← dedupAndVerifyChanged goal newGoal goalType preState
      replaceMainGoal [cleanedGoal]
    else
      replaceMainGoal [newGoal]

/-- Normalize side goals with full `simp_all`, while preserving reducible wrappers, projections,
and `match`/`let` terms on efficiency goals until certificates and composition have tried. -/
@[aesop norm 10 tactic (rule_sets := [PolyTime])]
def Internal.polytimeNormSimp : TacticM Unit := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  polytimeSimpAll (isEfficiencyGoal target)

/-- Fallback full `simp_all` on an efficiency goal only after un-normalized certificates, local
calls, `fun_prop`, and structural rules have failed. -/
@[aesop unsafe 10% tactic (rule_sets := [PolyTime])]
def Internal.polytimeSimpFallback : TacticM Unit := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  unless isEfficiencyGoal target do throwError "expected an efficiency goal"
  polytimeSimpAll false

end Cslib.Tactic.PolyTime
