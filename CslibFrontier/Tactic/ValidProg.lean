/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
public import CslibFrontier.Tactic.ValidProg.Init
public import CslibFrontier.Tactic.ValidProg.Cost
public meta import CslibFrontier.Tactic.ValidProg.Core
public meta import CslibFrontier.Tactic.ValidProg.Walk

/-!
# Automation tactics for monadic `Memory.Prog` programs

Provides structural tactics over the `Memory.Prog` (`PFunctor.FreeM`) free monad:

* `valid_prog`: decomposes memory-history admissibility goals — either raw
  `(Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p)` or wrapper predicates
  (such as `ValidProg w F s p`) with registered `pure`/`bind`/`ite` combinators — across `pure`,
  `bind`, `Memory.read`/`write`/`alloc`/`allocDirty`, `ite`/`dite`, `iterate`, and `boundedWhile`.
  Applies explicit and `@[valid_prog]` lemmas without unfolding opaque subprograms, propagates
  `MonotoneMemInv` invariants across state updates, rewrites intermediate
  `clientState`/`clientResult` terms using `with [...]`, and leaves only genuine arithmetic or
  domain obligations.
* `prog_cost` (defined in `CslibFrontier.Tactic.ValidProg.Cost`): evaluates and bounds
  `memoryCost p s` across monadic binds and conditionals.

## Main definitions

* `valid_prog`: admissibility walker tactic.
* `prog_cost`: `memoryCost` evaluator/bound tactic.
-/

public meta section

namespace Cslib.Tactic.ValidProg

open Lean Meta Elab Tactic

/-- Classify a candidate rule's conclusion shape without instantiating heavy terms. -/
private def ruleConclusionShape (ruleExpr : Expr) :
    MetaM (Option (Option Name × Option Name)) := do
  let ty ← instantiateMVars (← inferType ruleExpr)
  forallTelescope ty fun _ body => do
    match ← classifyGoal body with
    | some (.validHistory _ _ _ p) => return some (none, headProgConst? p)
    | some (.wrapper pn p) => return some (some pn, headProgConst? p)
    | none => return none

/-- Partition a user/attribute list into indexed `ValidProg`/`ValidHistory` rules vs hint terms. -/
private def indexRules (rules : Array (Expr × Bool)) : MetaM (Array RuleEntry × Array Expr) := do
  let mut validRules : Array RuleEntry := #[]
  let mut hints : Array Expr := #[]
  for (e, isGlobal) in rules do
    if let some (pn?, ph?) ← ruleConclusionShape e then
      validRules := validRules.push { expr := e, predName? := pn?, progHead? := ph?, isGlobal }
    else
      hints := hints.push e
  return (validRules, hints)

/-- Collect `Expr`s for all currently scoped entries of a `SimpleScopedEnvExtension`. -/
private def envExtExprs (ext : SimpleScopedEnvExtension Name (Array Name)) :
    MetaM (Array (Expr × Bool)) := do
  let names := ext.getState (← getEnv)
  names.mapM fun n => return (← mkConstFresh n, true)

/-- Elaborate a tactic term argument and abstract any lingering expression metavariables. -/
private def elabRuleTerm (stx : Term) : TacticM Expr := do
  let e ← instantiateMVars (← elabTerm stx none)
  if e.hasExprMVar then pure (← abstractMVars e (levels := false)).expr else pure e

/-- Core entry point for `valid_prog`. -/
def runValidProg (extraTerms : Array Term) (rwTerms : Array Term) : TacticM Unit :=
  withMainContext do
    let extraExprs ← extraTerms.mapM fun stx => return (← elabRuleTerm stx, false)
    let rwExprs ← rwTerms.mapM elabRuleTerm
    let envValid ← envExtExprs validProgExt
    let (rules, hints) ← indexRules (extraExprs ++ envValid)
    let cache ← IO.mkRef #[]
    let g ← getMainGoal
    let rem ← walkValidProg cache g rules hints rwExprs
    replaceMainGoal rem

/-- Walk a `Memory.Prog` admissibility goal (`ValidHistory` or a custom `ValidProg` predicate)
across `pure`, `bind`, `ite`, `dite`, and memory operations, applying explicit and `@[valid_prog]`
certificates and rewriting continuations with `with [...]` lemmas. -/
syntax (name := validProg) "valid_prog" ("[" term,* "]")? (" with " "[" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| valid_prog $[[$cs,*]]? $[with [$rws,*]]?) => do
    let csArr := cs.map (·.getElems) |>.getD #[]
    let rwsArr := rws.map (·.getElems) |>.getD #[]
    runValidProg csArr rwsArr

end Cslib.Tactic.ValidProg

end
