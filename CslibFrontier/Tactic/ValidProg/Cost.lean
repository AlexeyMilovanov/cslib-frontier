/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
public meta import CslibFrontier.Tactic.ValidProg.Core
public meta import Lean.Elab.Tactic.Omega

/-!
# The `prog_cost` tactic for `Memory.Prog` cost bounds

Evaluates and bounds `memoryCost p s` across monadic binds, conditionals, primitive memory
operations, and user-supplied `StateTransitionSpec.clientState` / `clientResult` equations.
Separated from `ValidProg.Walk` so `prog_cost` depends only on `ValidProg.Core`.

## Main definitions

* `prog_cost`: simplify and close `memoryCost` equality or upper-bound goals.
-/

public meta section

namespace Cslib.Tactic.ValidProg

open Lean Meta Elab Tactic
open Cslib.DataStructure
open Cslib.WordRAM.Realization

/-- Alternate `simpStep` and `applyProgRewrites` (needed for `StateTransitionSpec.clientState` and
`StateTransitionSpec.clientResult`, which are `@[reducible]` and can miss `simp` discrimination
trees) until fixpoint. -/
private def runProgCostStep (simpStep : TSyntax `tactic) (csRws : Array Expr) :
    TacticM Unit := do
  for _ in [0:6] do
    if (← getGoals).isEmpty then break
    let before ← (← getMainGoal).getType
    evalTactic simpStep
    if (← getGoals).isEmpty then break
    let g1 ← getMainGoal
    let g2 ← applyProgRewrites g1 csRws #[]
    replaceMainGoal [g2]
    if (← g2.getType) == before then break

/-- Check whether `e` is a (possibly quantified) equality headed by
`StateTransitionSpec.clientState` or `StateTransitionSpec.clientResult`. -/
private def isClientStateOrResultEq (e : Expr) : MetaM Bool :=
  withNewMCtxDepth do
    forallTelescopeReducing (← inferType e) fun _ body =>
      pure (match body.eq? with
        | some (_, lhs, _) =>
          let h := lhs.consumeMData
          h.isAppOf ``StateTransitionSpec.clientState ||
            h.isAppOf ``StateTransitionSpec.clientResult
        | none => false)

/-- Collect forward `clientState`/`clientResult`-headed equality lemmas from `prog_cost` arguments
for `applyProgRewrites` fallback (keeping all arguments in `simp only` as well). -/
private def collectClientStateRws
    (args : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM (Array Expr) :=
  withMainContext do
    let mut csRws : Array Expr := #[mkConst ``clientState_read []]
    for arg in args do
      match arg with
      | `(Lean.Parser.Tactic.simpLemma| $t:term) =>
        let saved ← saveState
        try
          let e ← instantiateMVars (← elabTerm t none)
          if ← isClientStateOrResultEq e then
            let e ← if e.hasExprMVar then pure (← abstractMVars e (levels := false)).expr
              else pure e
            csRws := csRws.push e
          else
            saved.restore
        catch _ =>
          saved.restore
      | _ => pure ()
    return csRws

/-- Build the `simp only` step for `prog_cost`, combining core `memoryCost` equations with any
user-supplied simp lemmas. -/
private def mkProgCostSimpStep
    (extra : Option (Syntax.TSepArray ``Lean.Parser.Tactic.simpLemma ",")) :
    TacticM (TSyntax `tactic) :=
  match extra with
  | none => `(tactic|
      try simp only [pure_bind, memoryCost_pure, memoryCost_bind, memoryCost_bind',
        memoryCost_ite, memoryCost_read, memoryCost_write, memoryCost_alloc,
        memoryCost_allocDirty, StateTransitionSpec.clientState_pure,
        StateTransitionSpec.clientResult_pure, clientResult_read, clientResult_write,
        clientResult_allocDirty, ↓reduceIte, PFunctor.FreeM.bind_eq_bind])
  | some ex => `(tactic|
      try simp only [$ex,*, pure_bind, memoryCost_pure, memoryCost_bind, memoryCost_bind',
        memoryCost_ite, memoryCost_read, memoryCost_write, memoryCost_alloc,
        memoryCost_allocDirty, StateTransitionSpec.clientState_pure,
        StateTransitionSpec.clientResult_pure, clientResult_read, clientResult_write,
        clientResult_allocDirty, ↓reduceIte, PFunctor.FreeM.bind_eq_bind])

/-- Simplify and close `memoryCost` equality or upper-bound goals across monadic binds,
conditionals (including nested `if`-branches), primitive `read`/`write`/`allocDirty` reductions,
and user-supplied rewrite lemmas (including `StateTransitionSpec.clientState` and
`StateTransitionSpec.clientResult` equalities). -/
syntax (name := progCost) "prog_cost" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| prog_cost $[[$extra,*]]?) => focus do
    let rawArgs := extra.map (·.getElems) |>.getD #[]
    let csRws ← collectClientStateRws rawArgs
    let simpStep ← mkProgCostSimpStep extra
    runProgCostStep simpStep csRws
    for _ in [0:8] do
      if (← getGoals).isEmpty then break
      let closedByOmega ← try
        evalTactic (← `(tactic| omega))
        pure true
      catch _ => pure false
      if !closedByOmega then
        let before ← getGoals
        let splitOk ← try
          evalTactic (← `(tactic| split_ifs))
          allGoals (runProgCostStep simpStep csRws)
          pure true
        catch _ => pure false
        if !splitOk || (← getGoals) == before then break
    if !(← getGoals).isEmpty then
      evalTactic (← `(tactic| all_goals try omega))

end Cslib.Tactic.ValidProg

end
