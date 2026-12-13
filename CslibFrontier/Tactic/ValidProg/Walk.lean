/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
public meta import CslibFrontier.Tactic.ValidProg.Core

/-!
# Admissibility walker and invariant propagation for `valid_prog`

Implements invariant propagation across `Memory.Prog` steps (`propagateMemInvs`,
`findMonotoneMemInv?`), head-indexed certificate rule application (`applyMatchingRule?`), and the
structural walker `walkValidProg` decomposing `pure`, `bind`, primitive memory ops, `ite`/`dite`,
`iterate`/`boundedWhile`, and custom wrapper predicates.

## Main definitions

* `Cslib.Tactic.ValidProg.InvCache`: per-invocation cache of `MonotoneMemInv` instances.
* `Cslib.Tactic.ValidProg.walkValidProg`: structural admissibility walker returning unclosed leaf
  side goals.
-/

public meta section

namespace Cslib.Tactic.ValidProg

open Lean Meta
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-- Cached `MonotoneMemInv w inv` synthesis table for one tactic invocation. -/
abbrev InvCache := IO.Ref (Array (Expr × Option Expr))

private def lookupMonotoneMemInv? (cache : InvCache) (w inv : Expr) : MetaM (Option Expr) := do
  let entries ← cache.get
  for (k, v) in entries do
    if k == inv then return v
  let saved ← saveState
  let res ← try
    synthInstance? (← mkAppM ``MonotoneMemInv #[w, inv])
  catch _ =>
    saved.restore
    pure none
  if res.isNone then saved.restore
  cache.modify fun arr => arr.push (inv, res)
  return res

/-- Compare two `Memory.State` expressions without unfolding `StateTransitionSpec.clientState`
(an `abbrev` for `runClient` that would symbolically execute nested programs on mismatch). -/
private def sameStateExpr (a b : Expr) : MetaM Bool := do
  let a := a.consumeMData
  let b := b.consumeMData
  if a == b then return true
  if a.isAppOf ``StateTransitionSpec.clientState ||
      b.isAppOf ``StateTransitionSpec.clientState then
    return false
  withReducible (isDefEq a b)

/-- Assert a propagated invariant `newTy` proved by `pf`, optionally clearing stale `oldFVar`. -/
private def assertAndMaybeClear (cur : MVarId) (userName : Name) (newTy pf : Expr)
    (oldFVar : FVarId) (dropOld : Bool) : MetaM MVarId := do
  let (_, nextG) ← (← cur.assert userName newTy pf).intro1P
  if dropOld then nextG.tryClear oldFVar else pure nextG

/-- Propagate a `Memory.WellFormed w s` hypothesis across `m` to `nextState`. -/
private def tryPropagateWellFormed (cur : MVarId) (decl : LocalDecl) (ty w s m nextState
    hpProof : Expr) (dropOld : Bool) : MetaM MVarId := do
  unless ← sameStateExpr (ty.getArg! 1) s do return cur
  unless (ty.getArg! 0 == w) || (← withReducible (isDefEq (ty.getArg! 0) w)) do return cur
  let ok ← saveState
  try
    let pf := mkAppN (mkConst ``wellFormed_clientState [])
      #[← inferType m >>= fun t => pure (t.appArg!), w, s, decl.toExpr, m, hpProof]
    let newTy := mkApp2 (mkConst ``Memory.WellFormed []) w nextState
    let pf ← mkExpectedTypeHint pf newTy
    assertAndMaybeClear cur decl.userName newTy pf decl.fvarId dropOld
  catch _ =>
    ok.restore
    return cur

/-- Propagate a `F ≤ s.frontier` or `F < s.frontier` hypothesis across `m` to `nextState`. -/
private def tryPropagateFrontierBound (cur : MVarId) (decl : LocalDecl) (ty s m nextState : Expr)
    (isStrict dropOld : Bool) : MetaM MVarId := do
  let rhs := ty.getArg! 3
  unless rhs.isAppOfArity ``Memory.State.frontier 1 do return cur
  unless ← sameStateExpr rhs.appArg! s do return cur
  let ok ← saveState
  try
    let lhs := ty.getArg! 2
    let step ← mkAppOptM ``Memory.frontier_le_clientState #[mkNatLit 0, none, s, m]
    let (transLem, relConst) :=
      if isStrict then (``lt_of_lt_of_le, ``LT.lt) else (``le_trans, ``LE.le)
    let pf ← mkAppM transLem #[decl.toExpr, step]
    let newTy ← mkAppM relConst #[lhs, mkApp (mkConst ``Memory.State.frontier []) nextState]
    if ← withReducible (isDefEq (← inferType pf) newTy) then
      return ← assertAndMaybeClear cur decl.userName newTy pf decl.fvarId dropOld
    ok.restore
    return cur
  catch _ =>
    ok.restore
    return cur

/-- Propagate an arbitrary `Inv s` hypothesis having a `MonotoneMemInv w Inv` instance. -/
private def tryPropagateGenericInv (cache : InvCache) (cur : MVarId) (decl : LocalDecl)
    (ty w s m nextState hpProof : Expr) (dropOld : Bool) : MetaM MVarId := do
  let arg := ty.appArg!
  let sameArg ←
    if arg.consumeMData == s.consumeMData then pure true
    else if (← inferType arg).isConstOf ``Memory.State then sameStateExpr arg s
    else pure false
  unless sameArg do return cur
  let inv := ty.appFn!
  let some inst ← lookupMonotoneMemInv? cache w inv | return cur
  let ok ← saveState
  try
    let pf ← mkAppOptM ``MonotoneMemInv.pres
      #[w, inv, inst, none, s, m, decl.toExpr, hpProof]
    let newTy := mkApp inv nextState
    let pf ← mkExpectedTypeHint pf newTy
    assertAndMaybeClear cur decl.userName newTy pf decl.fvarId dropOld
  catch _ =>
    ok.restore
    return cur

/-- Add inferred `MonotoneMemInv` facts about `nextState` into `gRight`'s local context whenever
`s` holds the corresponding invariant in the parent context, clearing stale intermediate hypotheses
when `s` is not a local variable. -/
private def propagateMemInvs (cache : InvCache) (gRight : MVarId) (w s m nextState : Expr)
    (hpProof : Expr) : MetaM MVarId := gRight.withContext do
  if ← sameStateExpr s nextState then return gRight
  let dropOld := !s.isFVar
  let mut cur := gRight
  let decls ← cur.withContext do return (← getLCtx).decls.toArray
  for d? in decls do
    let some decl := d? | continue
    if decl.isImplementationDetail || decl.isLet then continue
    let ty ← instantiateMVars decl.type
    if ty.isAppOfArity ``Memory.WellFormed 2 then
      cur ← tryPropagateWellFormed cur decl ty w s m nextState hpProof dropOld
    else if ty.isAppOfArity ``LE.le 4 && (ty.getArg! 0).isConstOf ``Nat then
      cur ← tryPropagateFrontierBound cur decl ty s m nextState false dropOld
    else if ty.isAppOfArity ``LT.lt 4 && (ty.getArg! 0).isConstOf ``Nat then
      cur ← tryPropagateFrontierBound cur decl ty s m nextState true dropOld
    else if ty.isApp && !ty.isAppOf ``Eq && !ty.isAppOf ``Not && !ty.isAppOf ``And &&
        !ty.isAppOf ``LT.lt && !ty.isAppOf ``LE.le &&
        !ty.isAppOf ``StateTransitionSpec.ValidHistory then
      cur ← tryPropagateGenericInv cache cur decl ty w s m nextState hpProof dropOld
  return cur

/-- Find an explicit `Inv s` hypothesis in `g`'s context with a `MonotoneMemInv w Inv` instance. -/
private def findMonotoneMemInv? (cache : InvCache) (g : MVarId) (w s : Expr) :
    MetaM (Option (Expr × Expr × Expr)) :=
  g.withContext do
    for decl in ← getLCtx do
      if decl.isImplementationDetail || decl.isLet then continue
      let ty ← instantiateMVars decl.type
      if ty.isApp && !ty.isAppOf ``Eq && !ty.isAppOf ``Not && !ty.isAppOf ``And &&
          !ty.isAppOf ``LT.lt && !ty.isAppOf ``LE.le then
        let arg := ty.appArg!
        let sameArg ←
          if arg.consumeMData == s.consumeMData then pure true
          else if (← inferType arg).isConstOf ``Memory.State then sameStateExpr arg s
          else pure false
        if sameArg then
          let inv := ty.appFn!
          if inv.isAppOf ``Memory.WellFormed then continue
          if let some inst ← lookupMonotoneMemInv? cache w inv then
            return some (inv, inst, decl.toExpr)
    return none

/-- Check if `rule` is a structural rule for head `progHead`. -/
private def findWrapperRule? (rules : Array RuleEntry) (predName : Name) (progHead : Name) :
    Option Expr :=
  rules.findSome? fun r =>
    if r.predName? == some predName && r.progHead? == some progHead then some r.expr
    else none

/-- Try applying `rule` at reducible transparency. -/
private def tryApplyRule (g : MVarId) (rule : Expr) (hints : Array Expr) :
    MetaM (Option (List MVarId)) := do
  let saved ← saveState
  try
    let sub ← g.withContext do withReducible (g.apply rule)
    let mut rem : List MVarId := []
    for sg in sub do
      if !(← tryCloseLeaf sg hints 2) then
        rem := rem ++ [sg]
    return some rem
  catch _ =>
    saved.restore
    return none

/-- Check whether `g`'s target and `rule`'s conclusion have defeq program arguments when their
program head constants match, avoiding default-transparency unfolding of opaque `Memory.Prog`
definitions on mismatched sibling certificates. -/
private def ruleArgsDefEq (g : MVarId) (rule : Expr) : MetaM Bool :=
  g.withContext do
    withNewMCtxDepth do
      let tgt ← instantiateMVars (← g.getType)
      let some gShape ← classifyGoal tgt | return true
      let gProg := match gShape with | .validHistory _ _ _ p | .wrapper _ p => p.consumeMData
      let some gHead := gProg.getAppFn.constName? | return true
      let (_, _, rBody) ← forallMetaTelescopeReducing (← instantiateMVars (← inferType rule))
      let some rShape ← classifyGoal rBody | return true
      let rProg := match rShape with | .validHistory _ _ _ p | .wrapper _ p => p.consumeMData
      if rProg.getAppFn.constName? != some gHead then return true
      let gArgs := gProg.getAppArgs
      let rArgs := rProg.getAppArgs
      if gArgs.size != rArgs.size then return false
      for i in [0:gArgs.size] do
        if !(← isDefEq gArgs[i]! rArgs[i]!) then return false
      return true

/-- Try applying `rule` with default transparency fallback when the head constant matches. -/
private def tryApplyRuleFlex (g : MVarId) (rule : Expr) (hints : Array Expr) :
    MetaM (Option (List MVarId)) := do
  if let some rem ← tryApplyRule g rule hints then return some rem
  let saved ← saveState
  try
    if !(← ruleArgsDefEq g rule) then
      saved.restore
      return none
    let sub ← g.apply rule
    let mut rem : List MVarId := []
    for sg in sub do
      if !(← tryCloseLeaf sg hints 2) then
        rem := rem ++ [sg]
    return some rem
  catch _ =>
    saved.restore
    return none

/-- Apply a matching subprogram rule for `(predName?, ph)`: prefer a candidate that closes all leaf
side conditions (`rem.isEmpty`), falling back to the first matching candidate if none closes all. -/
private def applyMatchingRule? (g : MVarId) (rules : Array RuleEntry) (predName? : Option Name)
    (ph : Name) (hints : Array Expr) : MetaM (Option (List MVarId)) := do
  let candidates := rules.filter fun r => r.predName? == predName? && r.progHead? == some ph
  let mut hasIncomplete := false
  for r in candidates do
    let saved ← saveState
    if let some rem ← tryApplyRuleFlex g (← instantiateRuleExpr r.expr) hints then
      if rem.isEmpty then return some []
      hasIncomplete := true
    saved.restore
  if !hasIncomplete then return none
  for r in candidates do
    if let some rem ← tryApplyRuleFlex g (← instantiateRuleExpr r.expr) hints then
      return some rem
  return none

/-- Decompose terminal primitive memory operations (`read`, `write`, `alloc`, `allocDirty`) for
raw `ValidHistory`. -/
private def walkValidHistoryPrim (g : MVarId) (w s : Expr) (prim : MemPrimOp)
    (hints : Array Expr) : MetaM (List MVarId) := do
  match prim with
  | .read addr =>
    let (mvAddr, addrGoals) ← g.withContext do mkCheckedLeaf (mkAddrLtFrontier addr s) hints
    g.assign (mkAppN (mkConst ``validHistory_read []) #[w, s, addr, mvAddr])
    return addrGoals
  | .write addr val =>
    let (mvAddr, addrGoals) ← g.withContext do mkCheckedLeaf (mkAddrLtFrontier addr s) hints
    let (mvFit, fitGoals) ← g.withContext do mkCheckedLeaf (mkApp2 (mkConst ``Fits []) w val) hints
    g.assign (mkAppN (mkConst ``validHistory_write []) #[w, s, addr, val, mvAddr, mvFit])
    return addrGoals ++ fitGoals
  | .alloc count =>
    let (mvFit, fitGoals) ← g.withContext do
      let sum ← mkAppM ``HAdd.hAdd #[mkApp (mkConst ``Memory.State.frontier []) s, count]
      mkCheckedLeaf (mkApp2 (mkConst ``Fits []) w sum) hints
    g.assign (mkAppN (mkConst ``validHistory_alloc []) #[w, s, count, mvFit])
    return fitGoals
  | .allocDirty count =>
    let (mvFit, fitGoals) ← g.withContext do
      let sum ← mkAppM ``HAdd.hAdd #[mkApp (mkConst ``Memory.State.frontier []) s, count]
      mkCheckedLeaf (mkApp2 (mkConst ``Fits []) w sum) hints
    g.assign (mkAppN (mkConst ``validHistory_allocDirty []) #[w, s, count, mvFit])
    return fitGoals

/-- Decompose `ite` and `dite` for raw `ValidHistory`. -/
private def walkValidHistoryCond (g : MVarId) (t w α s p : Expr)
    (recurse : MVarId → MetaM (List MVarId)) : MetaM (Option (List MVarId)) := do
  if p.isAppOfArity ``ite 5 then
    let (c, dec, p₁, p₂) := (p.getArg! 1, p.getArg! 2, p.getArg! 3, p.getArg! 4)
    let (mv1, mv2) ← g.withContext do
      let t1 ← mkArrow c (rebuildValidHistory t α s p₁)
      let t2 ← mkArrow (mkNot c) (rebuildValidHistory t α s p₂)
      return (← mkFreshExprSyntheticOpaqueMVar t1, ← mkFreshExprSyntheticOpaqueMVar t2)
    g.assign (mkAppN (mkConst ``validHistory_ite []) #[α, w, s, c, dec, p₁, p₂, mv1, mv2])
    let (_, g1) ← mv1.mvarId!.intro1
    let (_, g2) ← mv2.mvarId!.intro1
    return some ((← recurse g1) ++ (← recurse g2))
  if p.isAppOfArity ``dite 5 then
    let (c, dec, p₁, p₂) := (p.getArg! 1, p.getArg! 2, p.getArg! 3, p.getArg! 4)
    let (mv1, mv2) ← g.withContext do
      let t1 ← withLocalDeclD `hc c fun hc =>
        mkForallFVars #[hc] (rebuildValidHistory t α s (mkApp p₁ hc).headBeta)
      let t2 ← withLocalDeclD `hc (mkNot c) fun hc =>
        mkForallFVars #[hc] (rebuildValidHistory t α s (mkApp p₂ hc).headBeta)
      return (← mkFreshExprSyntheticOpaqueMVar t1, ← mkFreshExprSyntheticOpaqueMVar t2)
    g.assign (mkAppN (mkConst ``validHistory_dite []) #[α, w, s, c, dec, p₁, p₂, mv1, mv2])
    let (_, g1) ← mv1.mvarId!.intro1
    let (_, g2) ← mv2.mvarId!.intro1
    return some ((← recurse g1) ++ (← recurse g2))
  return none

/-- Decompose `Realization.iterate` and `Realization.boundedWhile` via a `MonotoneMemInv` in
context. -/
private def walkValidHistoryLoop (cache : InvCache) (g : MVarId) (t w s p : Expr)
    (recurse : MVarId → MetaM (List MVarId)) : MetaM (Option (List MVarId)) := do
  if p.isAppOfArity ``Realization.iterate 6 then
    if let some (inv, inst, hinv) ← findMonotoneMemInv? cache g w s then
      let saved ← saveState
      try
        let pArgs := p.getAppArgs
        let stepTy ← g.withContext do
          withLocalDeclD `a pArgs[1]! fun a =>
            withLocalDeclD `tState (mkConst ``Memory.State) fun tState => do
              let bodyApp := (mkApp pArgs[2]! (← mkAppM ``Prod.mk #[pArgs[3]!, a])).headBeta
              let concl := rebuildValidHistory t pArgs[1]! tState bodyApp
              mkForallFVars #[a, tState] (← mkArrow (mkApp inv tState) concl)
        let stepMv ← g.withContext do mkFreshExprSyntheticOpaqueMVar stepTy
        let pf := mkAppN (mkConst ``validHistory_iterate_inv [])
          #[pArgs[0]!, pArgs[1]!, w, inv, inst, pArgs[2]!, pArgs[3]!, stepMv,
            pArgs[4]!, pArgs[5]!, s, hinv]
        g.assign pf
        let (_, gStep') ← stepMv.mvarId!.introN 3
        return some (← recurse gStep')
      catch _ => saved.restore
  if p.isAppOfArity ``Realization.boundedWhile 8 then
    if let some (inv, inst, hinv) ← findMonotoneMemInv? cache g w s then
      let saved ← saveState
      try
        let pArgs := p.getAppArgs
        let stepTy ← g.withContext do
          withLocalDeclD `a pArgs[1]! fun a =>
            withLocalDeclD `tState (mkConst ``Memory.State) fun tState => do
              let bodyApp := (mkApp pArgs[4]! (← mkAppM ``Prod.mk #[pArgs[5]!, a])).headBeta
              let concl := rebuildValidHistory t pArgs[1]! tState bodyApp
              let gd := mkApp2 pArgs[2]! pArgs[5]! a
              mkForallFVars #[a, tState] (← mkArrow (mkApp inv tState) (← mkArrow gd concl))
        let stepMv ← g.withContext do mkFreshExprSyntheticOpaqueMVar stepTy
        let pf := mkAppN (mkConst ``validHistory_boundedWhile_inv [])
          #[pArgs[0]!, pArgs[1]!, w, inv, inst, pArgs[2]!, pArgs[3]!, pArgs[4]!, pArgs[5]!,
            stepMv, pArgs[6]!, pArgs[7]!, s, hinv]
        g.assign pf
        let (_, gStep') ← stepMv.mvarId!.introN 4
        return some (← recurse gStep')
      catch _ => saved.restore
  return none

/-- Decompose `m >>= k` for raw `ValidHistory`, handling peeled `m`, `pure >>= k`, primitive
`read`/`write` binds, `bind_assoc`, and general `validHistory_bind_step`. -/
private def walkValidHistoryBind (cache : InvCache) (g : MVarId) (t w α s mRaw k : Expr)
    (hints rwExprs : Array Expr) (recurse : MVarId → MetaM (List MVarId)) :
    MetaM (List MVarId) := do
  if let some mPeeled ← g.withContext (peelProgHead? mRaw) then
    let pNew ← g.withContext (mkAppM ``Bind.bind #[mPeeled, k])
    let g' ← g.replaceTargetDefEq (rebuildValidHistory t α s pNew)
    return ← recurse g'
  let m := mRaw.consumeMData
  if let some a := splitPure? m then
    let pNew := (k.beta #[a]).headBeta
    let g' ← g.replaceTargetDefEq (rebuildValidHistory t α s pNew)
    return ← recurse g'
  if let some prim ← g.withContext (matchMemPrimOp? m) then
    match prim with
    | .read addr =>
      let (mvAddr, addrGoals) ← g.withContext do mkCheckedLeaf (mkAddrLtFrontier addr s) hints
      let memVal := mkApp2 (mkConst ``Memory.State.mem []) s addr
      let pNext := (k.beta #[memVal]).headBeta
      let mvCont ← g.withContext do
        mkFreshExprSyntheticOpaqueMVar (rebuildValidHistory t α s pNext)
      g.assign (mkAppN (mkConst ``validHistory_read_bind [])
        #[α, w, s, addr, k, mvAddr, mvCont])
      return addrGoals ++ (← recurse mvCont.mvarId!)
    | .write addr val =>
      let (mvAddr, addrGoals) ← g.withContext do mkCheckedLeaf (mkAddrLtFrontier addr s) hints
      let (mvFit, fitGoals) ← g.withContext do
        mkCheckedLeaf (mkApp2 (mkConst ``Fits []) w val) hints
      let (sNext, writeProg) ← g.withContext do
        let memUpd ← mkAppM ``Function.update
          #[mkApp (mkConst ``Memory.State.mem []) s, addr, val]
        let sn := mkApp2 (mkConst ``Memory.State.mk []) memUpd
          (mkApp (mkConst ``Memory.State.frontier []) s)
        pure (sn, mkApp2 (mkConst ``Memory.write []) addr val)
      let pNext := (k.beta #[mkConst ``Unit.unit []]).headBeta
      let mvCont ← g.withContext do
        mkFreshExprSyntheticOpaqueMVar (rebuildValidHistory t α sNext pNext)
      g.assign (mkAppN (mkConst ``validHistory_write_bind [])
        #[α, w, s, addr, val, k, mvAddr, mvFit, mvCont])
      let hpWrite := mkAppN (mkConst ``validHistory_write []) #[w, s, addr, val, mvAddr, mvFit]
      let gCont ← propagateMemInvs cache mvCont.mvarId! w s writeProg sNext hpWrite
      return addrGoals ++ fitGoals ++ (← recurse gCont)
    | _ => pure ()
  if (← g.withContext (splitBind? m)).isSome then
    let saved ← saveState
    try
      let g' ← g.withContext do
        let r ← g.rewrite t (← mkConstFresh ``bind_assoc)
        g.replaceTargetEq r.eNew r.eqProof
      return ← recurse g'
    catch _ => saved.restore
  let β ← g.withContext do
    match k with
    | .lam _ dom _ _ => pure dom
    | _ => pure (← whnf (← inferType k)).bindingDomain!
  let mvLeft ← g.withContext do mkFreshExprSyntheticOpaqueMVar (rebuildValidHistory t β s m)
  let (sNext, rNext) ← g.withContext do
    let spec0 := mkApp (mkConst ``Memory.spec []) (mkNatLit 0)
    return (← mkAppM ``StateTransitionSpec.clientState #[spec0, s, m],
      ← mkAppM ``StateTransitionSpec.clientResult #[spec0, s, m])
  let pNext := (k.beta #[rNext]).headBeta
  let mvRight ← g.withContext do
    mkFreshExprSyntheticOpaqueMVar (rebuildValidHistory t α sNext pNext)
  g.assign (mkAppN (mkConst ``validHistory_bind_step []) #[β, α, w, s, m, k, mvLeft, mvRight])
  let leftGoals ← recurse mvLeft.mvarId!
  let gRight1 ← applyProgRewrites mvRight.mvarId! rwExprs hints
  let stateAfter ← gRight1.withContext do
    let t1 ← instantiateMVars (← gRight1.getType)
    match ← classifyGoal t1 with
    | some (.validHistory _ _ s' _) => pure s'
    | _ => pure sNext
  let gRight2 ← propagateMemInvs cache gRight1 w s m stateAfter mvLeft
  return leftGoals ++ (← recurse gRight2)

/-- Decompose a custom wrapper predicate `predName … p` using registered wrapper rules. -/
private def walkWrapper (g : MVarId) (t : Expr) (predName : Name) (p : Expr)
    (rules : Array RuleEntry) (hints rwExprs : Array Expr)
    (recurse : MVarId → MetaM (List MVarId)) : MetaM (List MVarId) := do
  let p := p.consumeMData
  if let some pNew ← g.withContext (peelProgHead? p) then
    let args := t.getAppArgs
    let g' ← g.replaceTargetDefEq (mkAppN t.getAppFn (args.set! (args.size - 1) pNew))
    return ← recurse g'
  if (splitPure? p).isSome then
    if let some pureRule := findWrapperRule? rules predName ``Pure.pure
        <|> findWrapperRule? rules predName ``PFunctor.FreeM.pure then
      if let some rem ← tryApplyRuleFlex g (← instantiateRuleExpr pureRule) hints then
        return rem
  if let some (m, k) ← g.withContext (splitBind? p) then
    let m := m.consumeMData
    if let some a := splitPure? m then
      let pNew := (k.beta #[a]).headBeta
      let args := t.getAppArgs
      let g' ← g.replaceTargetDefEq (mkAppN t.getAppFn (args.set! (args.size - 1) pNew))
      return ← recurse g'
    if (← g.withContext (splitBind? m)).isSome then
      let saved ← saveState
      try
        let g' ← g.withContext do
          let r ← g.rewrite t (← mkConstFresh ``bind_assoc)
          g.replaceTargetEq r.eNew r.eqProof
        return ← recurse g'
      catch _ => saved.restore
    if let some bindRule := findWrapperRule? rules predName ``Bind.bind
        <|> findWrapperRule? rules predName ``PFunctor.FreeM.bind then
      let saved ← saveState
      try
        let sub ← g.apply (← instantiateRuleExpr bindRule)
        if let [gLeft, gRight] := sub then
          let leftGoals ← recurse gLeft
          let rwAll ← if (← g.withContext (matchMemPrimOp? m)).isSome then
              pure (rwExprs ++ #[mkConst ``clientState_read [], mkConst ``clientResult_read []])
            else pure rwExprs
          let gRight' ← applyProgRewrites gRight rwAll hints
          return leftGoals ++ (← recurse gRight')
        saved.restore
      catch _ => saved.restore
  if p.isAppOfArity ``ite 5 then
    if let some iteRule := findWrapperRule? rules predName ``ite then
      let saved ← saveState
      try
        let sub ← g.apply (← instantiateRuleExpr iteRule)
        if let [g1, g2] := sub then
          let (_, g1') ← g1.intro1
          let (_, g2') ← g2.intro1
          return (← recurse g1') ++ (← recurse g2')
        saved.restore
      catch _ => saved.restore
  if let some ph := headProgConst? p then
    if let some rem ← applyMatchingRule? g rules (some predName) ph hints then
      return rem
  if ← tryCloseLeaf g hints 2 then return []
  return [g]

/-- Core structural recursion for `valid_prog`. Returns all unclosed leaf side goals. -/
partial def walkValidProg (cache : InvCache) (g : MVarId) (rules : Array RuleEntry)
    (hints : Array Expr) (rwExprs : Array Expr) (fuel : Nat := 192) : MetaM (List MVarId) := do
  if fuel == 0 then return [g]
  if ← g.isAssigned then return []
  let t ← g.withContext do instantiateMVars (← g.getType)
  let some shape ← g.withContext do classifyGoal t
    | do
      if ← tryCloseLeaf g hints 2 then return []
      return [g]
  let recurse (next : MVarId) := walkValidProg cache next rules hints rwExprs (fuel - 1)
  match shape with
  | .validHistory w α s p =>
    let p := p.consumeMData
    if let some pNew ← g.withContext (peelProgHead? p) then
      let g' ← g.replaceTargetDefEq (rebuildValidHistory t α s pNew)
      return ← recurse g'
    if (splitPure? p).isSome then
      g.assign (mkConst ``True.intro [])
      return []
    if let some (mRaw, k) ← g.withContext (splitBind? p) then
      return ← walkValidHistoryBind cache g t w α s mRaw k hints rwExprs recurse
    if let some rem ← walkValidHistoryCond g t w α s p recurse then
      return rem
    if let some prim ← g.withContext (matchMemPrimOp? p) then
      return ← walkValidHistoryPrim g w s prim hints
    if let some ph := headProgConst? p then
      if let some rem ← applyMatchingRule? g rules none ph hints then
        return rem
    if let some rem ← walkValidHistoryLoop cache g t w s p recurse then
      return rem
    if ← tryCloseLeaf g hints 2 then return []
    return [g]
  | .wrapper predName p =>
    walkWrapper g t predName p rules hints rwExprs recurse

end Cslib.Tactic.ValidProg

end
