/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Tactic.StrideOmega
public import CslibFrontier.Tactic.UpdateSimp.Peel
public meta import CslibFrontier.Tactic.UpdateSimp.Safety

/-!
# Linear-time simplification for chained and conditional `Function.update`

Word-RAM specifications frequently evaluate deep chains of `Function.update` (and conditional
updates `if p then Function.update f a v else f`) at a query address `k`. Simplifying such terms
with `split_ifs <;> repeat rw [Function.update_of_ne (by omega)]` triggers an exponential `2^n`
case split on unrelated conditional writes and generates dozens of redundant `omega` proofs.

`update_simp` peels both unconditional and conditional `Function.update` layers **in a single
linear top-down pass without splitting `if` branches**:

* `Function.update f a v k`: rewrites to `v` if `k = a` holds, and to `f k` if `k ≠ a` holds.
* `(if p then Function.update f a v else f) k`: under the branch assumption `hp : p`, checks
  `k ≠ a` and collapses directly to `f k` without splitting on `p` (essential when `p` guards
  an in-bounds address check such as `q_b < dirSlabsPerBucket n_max`).
* `(if p then Function.update f a v else g) k`: drops the update inside the `then` branch when
  `p → k ≠ a` (leaving `(if p then f else g) k`), or simplifies directly when `p` is provably
  true/false, or collapses `if p then f else f` to `f`. Symmetric rule handles the `else` branch.
* Preserves `let`-sharing for nested maps (`let gm₁ := ...; let gm₂ := ...`) by peeling one head
  binding at a time instead of eagerly zeta-reducing, keeping proof and term sizes `O(depth)`.
* Silently discharges index equality/disequality and guard truth/falsity via local hypotheses,
  `isDefEq`, verified ground `decide`, `omega` with `@[wram_arith]` unfolding, `StrideOmega.prove?`
  (strided 2D bounds and injectivity `b' * S + s ≠ b * S + q₀`), and `Fin.ne_of_val_ne` value
  reduction (`Fin.mk`, `Fin.castAdd`, `Fin` numerals, unfolded definitions), without triggering
  `linter.unnecessaryWramOmega`.
* Supports `Data.write` / `Data.set` / `Data.havoc` projections (`(d.write a v).mem`,
  `(d.set i v).regs`, `(d.write a v).regs`, `(d.set i v).mem`, `(Data.havoc c x v m).mem`),
  general structure projections (`{ s with f := ... }.f k`, `(let x := ...; s).f k`,
  `(if p then s₁ else s₂).f k`), equation-theorem unfolding of recursive definitions, and
  local/global function or structure equality rewrites passed in `[h₁, h₂, ...]`.

## Main definitions

* `update_simp`: tactic simplifying chained/conditional `Function.update` applications in the goal,
  specified hypotheses (`at loc`), or closing via `update_simp [...] using e`.
* `Cslib.Tactic.UpdateSimp.reduceUpdate`: `simp` procedure simplifying `Function.update f a v k`.
-/

public meta section

namespace Cslib.Tactic.UpdateSimp

open Lean Meta Elab Tactic

/-- Parse the bracket arguments `update_simp [x₁, x₂, ...]` into constant definitions to unfold,
non-arithmetic function/structure equality rewrites, and extra arithmetic hints. -/
private def parseArgs (args : Array Term) :
    TacticM (NameSet × Array (Expr ⊕ Name) × Array Expr) := do
  let mut defs : NameSet := {}
  let mut eqRws : Array (Expr ⊕ Name) := #[]
  let mut hints : Array Expr := #[]
  for stx in args do
    if stx.raw.isIdent then
      let isLocal ← withMainContext do
        return ((← getLCtx).findFromUserName? stx.raw.getId).any (!·.isImplementationDetail)
      if !isLocal then
        let name? ← try some <$> realizeGlobalConstNoOverload stx catch _ => pure none
        if let some name := name? then
          if let some info := (← getEnv).find? name then
            if info.isDef then defs := defs.insert name; continue
            if ← isMapOrStructEqType info.type then eqRws := eqRws.push (.inr name); continue
    let (e, isEqRw) ← withMainContext do
      let e ← elabTerm stx none
      return (e, ← isMapOrStructEqType (← inferType e))
    if isEqRw then eqRws := eqRws.push (.inl e) else hints := hints.push e
  return (defs, eqRws, hints)

/-- Simplify chained and conditional `Function.update` applications without splitting `if` guards.

* `update_simp` peels `Function.update f a v k` and `(if p then Function.update f a v else g) k`
  in the goal using local facts, `decide`, `omega` (with `@[wram_arith]` unfolding), and
  `stride_omega` (strided injectivity and bounds), automatically closing trivial equalities
  `lhs = rhs` when `lhs` and `rhs` become definitionally equal.
* `update_simp [d₁, h_eq, h₁]` additionally unfolds head definitions `d₁`, rewrites head maps or
  projected structures using function/structure equalities `h_eq` (e.g. `ym : y.mem = ...` or
  `step_mem : ∀ x, (stepData x).mem = ...`), and supplies arithmetic hints `h₁` to `StrideOmega`.
* `update_simp [...] at h₁ h₂ ⊢` rewrites in the named hypotheses and/or the goal.
* `update_simp [...] using e` simplifies both the goal and `e`'s type and closes the goal with
  `e`, exposing any explicit `?_` holes in `e` as subgoals. -/
syntax (name := updateSimp)
  "update_simp" (" [" term,* "]")? (ppSpace Lean.Parser.Tactic.location)? (" using " term)? : tactic

private def mkConfig (args : Option (Syntax.TSepArray `term ",")) : TacticM Config := do
  recordExtraModUse (isMeta := false) `Init.Omega
  recordExtraModUse (isMeta := false) `CslibFrontier.Tactic.StrideOmega.Facts
  recordExtraModUse (isMeta := false) `CslibFrontier.Tactic.StrideOmega
  recordExtraModUse (isMeta := false) `CslibFrontier.Tactic.UpdateSimp.Peel
  recordExtraModUse (isMeta := false) `CslibFrontier.Tactic.UpdateSimp
  let rawArgs := (args.map (·.getElems)).getD #[]
  let (unfoldDefs, eqRewrites, extraHints) ← parseArgs rawArgs
  return { unfoldDefs, eqRewrites, extraHints }

/-- Elaborate and discharge `update_simp [...] using e`, simplifying both target and `e`'s type. -/
private def runUpdateSimpUsing (cfg : Config) (e : Term) : TacticM Unit := focus do
  let g ← getMainGoal
  g.withContext do
    let target ← instantiateMVars (← g.getType)
    let r ← simpProp cfg target
    let g' ← if r.expr != target then applySimpResultToTarget g target r else pure g
    replaceMainGoal [g']
    g'.withContext do
      let target' ← instantiateMVars (← g'.getType)
      let mvarCounterSaved := (← getMCtx).mvarCounter
      let runElab (expected? : Option Expr) : TacticM Expr := do
        let savedMsgs ← Core.getMessageLog
        Core.resetMessageLog
        let v ← try
          let v ← withoutRecover <| Term.withoutErrToSorry <|
            match expected? with | none => elabTerm e none | some ty => elabTermEnsuringType e ty
          withoutRecover <| Term.synthesizeSyntheticMVarsNoPostponing
          instantiateMVars v
        catch ex => Core.setMessageLog savedMsgs; throw ex
        let newMsgs ← Core.getMessageLog
        Core.setMessageLog savedMsgs
        if newMsgs.hasErrors then
          throwError ((newMsgs.toList.find? (·.severity == .error)).map (·.data)
            |>.getD m!"update_simp using: failed to elaborate term")
        Core.setMessageLog (savedMsgs ++ newMsgs)
        return v
      let saved ← saveState
      let eVal ← try runElab none catch _ => saved.restore; runElab (some target')
      let eTy ← instantiateMVars (← inferType eVal)
      let rE ← simpProp cfg eTy
      let eVal' ← match rE.proof? with | some h => mkEqMP h eVal | none => pure eVal
      let eTy' ← instantiateMVars (← inferType eVal')
      let ok ← if eTy' == target' then pure true
        else if (← hasHugePowOrShift cfg.unfoldDefs eTy') ||
            (← hasHugePowOrShift cfg.unfoldDefs target') then pure false
        else pure (← runSilentProbe? do
          if ← isDefEq eTy' target' then return some () else return none).isSome
      unless ok do
        throwError "update_simp using: term has simplified type{indentExpr eTy'}\n\
          expected{indentExpr target'}"
      let eVal' ← instantiateMVars eVal'
      let fresh ← (← filterOldMVars (← getMVars eVal') mvarCounterSaved).toList.filterM fun m =>
        return !(← m.isAssigned) && !(← Term.isLetRecAuxMVar m)
      if ← fresh.anyM fun m => return (← m.getKind).isNatural then
        throwError "update_simp using: term has unassigned placeholder(s)"
      tagUntaggedGoals (← g'.getTag) `update_simp fresh
      unless (← g'.checkedAssign eVal') do
        throwTacticEx `update_simp g' m!"attempting to close the goal using{indentExpr eVal'}"
      replaceMainGoal fresh

@[inherit_doc updateSimp]
elab_rules : tactic
  | `(tactic| update_simp $[[$_args,*]]? $_loc:location using $_e) =>
    throwError "update_simp: `at` and `using` cannot be combined"
  | `(tactic| update_simp $[[$args,*]]? using $e) => do
    let cfg ← mkConfig args
    runUpdateSimpUsing cfg e
  | `(tactic| update_simp $[[$args,*]]? $(loc)?) => do
    let cfg ← mkConfig args
    let loc := expandOptLocation (Lean.mkNullNode (loc.toArray.map (·.raw)))
    withLocation loc
      (atLocal := fun fvarId => do
        let g ← getMainGoal
        g.withContext do
          let decl ← fvarId.getDecl
          let ty ← instantiateMVars decl.type
          let r ← simpProp cfg ty
          if r.expr != ty then
            let some (_, g') ← applySimpResultToLocalDecl g fvarId r (mayCloseGoal := true)
              | setGoals []; return
            replaceMainGoal [g'])
      (atTarget := do
        let g ← getMainGoal
        g.withContext do
          let target ← instantiateMVars (← g.getType)
          let r ← simpProp cfg target
          let g' ← if r.expr != target then applySimpResultToTarget g target r else pure g
          let closed ← g'.withContext do
            let ty' ← instantiateMVars (← g'.getType)
            if let some (_, lhs, rhs) := ty'.eq? then
              if lhs == rhs then g'.assign (← mkEqRefl lhs); return true
            if ← hasHugePowOrShift cfg.unfoldDefs ty' then return false
            return (← runSilentProbe? (do g'.refl; return some ())).isSome
          if closed then replaceMainGoal []
          else if r.expr == target then throwError "update_simp: made no progress on target"
          else replaceMainGoal [g'])
      (failed := fun mvarId =>
        throwError "update_simp: made no progress in {mvarId}")

end Cslib.Tactic.UpdateSimp

end

public section

namespace Cslib.Tactic.UpdateSimp

/-- `simp` procedure reducing chained/conditional `Function.update f a v k` applications via
`update_simp`. -/
simproc_decl reduceUpdate (Function.update _ _ _ _) := reduceUpdateStep

end Cslib.Tactic.UpdateSimp

end
