/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Tactic.Realize.Core

/-!
# Entry-goal presentation, projection normalization, and domain closing for `realize`

Presents synthesized realization domain obligations cleanly in the entry context: splits
conjunctions and `if`-branches (with optional hoisting of branch-invariant conditions), normalizes
projections (`projNf` and the `proj_nf` tactic), deduplicates identical goals, closes ground
numeral and domain-conjunct goals (`closeNumeral`, `closeFromDomain`, `realize_close_domain`), and
provides the shared domain-closing tail `finishDomainGoals` used by both `Realize` and
`RealizeRand`.

## Main definitions

* `Cslib.Tactic.Realize.splitDomain` / `dedupDomainGoals`: split and share domain subgoals.
* `Cslib.Tactic.Realize.projNf` / `proj_nf`: omega-facing projection normal form and tactic.
* `Cslib.Tactic.Realize.entryGoal` / `finishDomainGoals`: entry context setup and closing tail.
* `Cslib.Tactic.Realize.closeNumeral` / `closeFromDomain` / `realize_close_domain`: trivial goal
  closers.
-/

public meta section

namespace Cslib.Tactic.Realize

open Lean Meta Elab Tactic Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- Split the conjunctions and `if`s of a synthesized domain into separate goals. With `hoist`, a
condition required identically in both alternatives of an `if` is one goal, stated without the
branch hypothesis. -/
partial def splitDomain (g : MVarId) (hoist : Bool := false) : MetaM (List MVarId) :=
  g.withContext do
  let t ← instantiateMVars (← g.getType)
  if t.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return []
  if t.isAppOfArity ``And 2 then
    let [g₁, g₂] ← g.apply (mkConst ``And.intro) | throwError "realize: internal split error"
    return (← splitDomain g₁ hoist) ++ (← splitDomain g₂ hoist)
  if t.isAppOfArity ``ite 5 then
    let c := t.getArg! 1
    let lctx ← getLCtx
    let (gpos, gneg) ← g.byCases c `hc
    let pos ← gpos.mvarId.withContext do
      let eq ← mkAppOptM ``ite_eq_left
        #[c, t.getArg! 2, mkFVar gpos.fvarId, t.getArg! 0, t.getArg! 3, t.getArg! 4]
      gpos.mvarId.replaceTargetEq (t.getArg! 3) eq
    let neg ← gneg.mvarId.withContext do
      let eq ← mkAppOptM ``ite_eq_right
        #[c, t.getArg! 2, mkFVar gneg.fvarId, t.getArg! 0, t.getArg! 3, t.getArg! 4]
      gneg.mvarId.replaceTargetEq (t.getArg! 4) eq
    let pos ← splitDomain pos hoist
    let neg ← splitDomain neg hoist
    unless hoist do return pos ++ neg
    -- A condition of both alternatives that does not mention a branch hypothesis is stated once.
    let mut common : List MVarId := []
    let mut negLeft := neg
    let mut posLeft : List MVarId := []
    for g₁ in pos do
      let t₁ ← instantiateMVars (← g₁.getType)
      let closed := !t₁.hasMVar && (Lean.collectFVars {} t₁).fvarIds.all lctx.contains
      let match? ← if closed then negLeft.findM? fun g₂ => do
          return (← instantiateMVars (← g₂.getType)) == t₁
        else pure none
      match match? with
      | some g₂ =>
        let shared ← mkFreshExprSyntheticOpaqueMVar t₁ (← g₁.getTag)
        g₁.assign shared
        g₂.assign shared
        negLeft := negLeft.filter (· != g₂)
        common := common ++ [shared.mvarId!]
      | none => posLeft := posLeft ++ [g₁]
    return common ++ posLeft ++ negLeft
  return [g]

/-- The normal form of `proj_nf` and of `realize`'s entry goals: `let`s and let-bound locals are
unfolded, `match`es on tuples and structures are reduced to projections, projections of
constructor, tuple and vector literals are reduced, and the remaining projections are stated by
their projection functions (`e.2` as `e.replicas`), as user hypotheses are elaborated. Structure
literals of projections of one value contract to that value. Linear arithmetic (`omega`) then
sees the same atoms in the goal and in the user's hypotheses. -/
def projNf (e : Expr) : MetaM Expr := do
  let e ← zetaReduce (← instantiateMVars e)
  let e ← Meta.transform e (pre := fun sub => do
    if let .letE _ _ v b _ := sub then return .visit (b.instantiate1 v)
    -- a `match` destructuring a tuple or structure variable (a domain by pattern matching)
    if let ReduceMatcherResult.reduced r ← reduceMatcher? sub then return .visit r.headBeta
    return .continue)
  etaContractStructures (← reduceProjections (← Core.betaReduce e))

/-- Share goals with identical types in the same local context. -/
def dedupDomainGoals (gs : List MVarId) : MetaM (Array MVarId) := do
  let mut kept : Array MVarId := #[]
  for g in gs do
    let t ← instantiateMVars (← g.getType)
    let lctx := (← g.getDecl).lctx
    let dup? ← kept.findM? fun g' => do
      return (← g'.getDecl).lctx.getFVarIds == lctx.getFVarIds &&
        (← instantiateMVars (← g'.getType)) == t
    match dup? with
    | some g' => g.assign (mkMVar g')
    | none => kept := kept.push g
  return kept

/-- Normalize an entry expression according to the named-projection option. -/
def normalizeEntryExpr (e : Expr) : MetaM Expr := do
  if ← realizeOption realize.namedProjections then projNf e else Core.betaReduce e

/-- Present an entry obligation in the same source context as its domain and work budget. -/
def entryGoal (g : MVarId) (historyName? : Option Name) : MetaM MVarId := do
  let (xs, g) ← g.introN 7 [`w, `d, `s, `hwords, `hmem, historyName?.getD `hv, `h]
  let g ← if historyName?.isSome then pure g else g.clear xs[5]!
  g.withContext do
    let g ← g.replaceTargetDefEq (← normalizeEntryExpr (← g.getType))
    let hdecl := (← getLCtx).lastDecl.get!
    g.replaceLocalDeclDefEq hdecl.fvarId (← normalizeEntryExpr hdecl.type)

/-- Close a goal that mentions no local hypothesis or variable by `decide`, when it reduces. -/
def closeNumeral (g : MVarId) : MetaM Bool := do
  let t ← instantiateMVars (← g.getType)
  if t.hasFVar || t.hasMVar then return false
  let some inst ← synthInstance? (← mkAppM ``Decidable #[t]) | return false
  let some pf ← tryBacktrack? (do
      let d := mkApp2 (mkConst ``Decidable.decide) t inst
      let r ← withAtLeastTransparency .default <| whnf d
      unless r.isConstOf ``Bool.true do return none
      return some (← mkAppOptM ``of_decide_eq_true #[t, inst, ← mkEqRefl (mkConst ``Bool.true)]))
    | return false
  g.assign pf
  return true

/-- Close a goal that is, up to reducible unfolding, a conjunct of a local hypothesis named
`h` (the requested domain), unfolding definitions of `h` to expose its conjunctions. -/
def closeFromDomain (g : MVarId) : MetaM Bool := g.withContext do
  let some decl := (← getLCtx).findFromUserName? `h | return false
  let t ← instantiateMVars (← g.getType)
  let rec go (pf ty : Expr) : Nat → MetaM Bool
  | 0 => return false
  | fuel + 1 => do
    if ← withReducible (withNewMCtxDepth (isDefEq ty t)) then
      g.assign pf
      return true
    let ty ← whnfD ty
    if ty.isAppOfArity ``And 2 then
      if ← go (← mkAppM ``And.left #[pf]) ty.appFn!.appArg! fuel then return true
      return ← go (← mkAppM ``And.right #[pf]) ty.appArg! fuel
    return false
  go decl.toExpr (← instantiateMVars decl.type) 16

/-- Split, optionally normalize/close trivial goals (`closeTrivial`, `fromDomain`, and
support-quantified `∀ …, True` when `closeForallTrue`), and deduplicate the active domain goals. -/
def finishDomainGoals (hoist closeTrivial fromDomain : Bool)
    (normalizeTargets : Bool := false) (closeForallTrue : Bool := false) :
    TacticM (Array MVarId) := do
  let domain ← (← getGoals).flatMapM fun g => liftMetaM (splitDomain g hoist)
  let domain ← if normalizeTargets then
      domain.mapM fun g => g.withContext do
        g.replaceTargetDefEq (← normalizeEntryExpr (← g.getType))
    else pure domain
  let domain ← if closeForallTrue && closeTrivial then
      domain.filterM fun g => g.withContext do
        let t ← instantiateMVars (← g.getType)
        if t.isForall && t.getForallBody.isConstOf ``True then
          let pf ← forallTelescope t fun xs _ => mkLambdaFVars xs (mkConst ``True.intro)
          g.assign pf
          return false
        return true
    else pure domain
  let domain ← domain.filterM fun g => do
    -- (a nested `←` would run the closers unconditionally)
    if closeTrivial then if ← liftMetaM (closeNumeral g) then return false
    if fromDomain then if ← liftMetaM (closeFromDomain g) then return false
    return true
  dedupDomainGoals domain

open Lean Elab Tactic in
/-- Close the main goal when it is a conjunct of the domain hypothesis `h` (`closeFromDomain`). -/
elab (name := evalRealizeCloseDomain) "realize_close_domain" : tactic => do
  unless ← closeFromDomain (← getMainGoal) do throwError "realize_close_domain: no conjunct"
  replaceMainGoal []

open Lean Elab Tactic in
/-- `proj_nf at loc` restates the goal and hypotheses in the normal form `projNf`: `let`-bound
locals unfolded, projections of literals (`(a, b).2`, `{ x := a, .. }.x`, `![a, b] 1`) reduced and
numeric projections stated by name (`e.2` as `e.replicas`), so that `omega` and `linarith` treat
equal projections as one atom. It changes statements up to definitional equality only and never
fails; `proj_nf at *` also covers the hypotheses. -/
elab "proj_nf" loc:(ppSpace Lean.Parser.Tactic.location)? : tactic => do
  let loc := (loc.map expandLocation).getD (.targets #[] true)
  withLocation loc
    (atLocal := fun fvar => liftMetaTactic1 fun g => g.withContext do
      let decl ← fvar.getDecl
      if decl.isImplementationDetail then return g
      let t ← instantiateMVars decl.type
      let t' ← projNf t
      if t' == t then return g
      g.replaceLocalDeclDefEq fvar t')
    (atTarget := liftMetaTactic1 fun g => g.withContext do
      let t ← instantiateMVars (← g.getType)
      let t' ← projNf t
      if t' == t then return g
      g.replaceTargetDefEq t')
    (failed := fun _ => pure ())

end Cslib.Tactic.Realize

end
