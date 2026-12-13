/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.ProgFrame

/-!
# Core term classifiers, leaf closing, and `clientState` rewriting for `valid_prog` and `prog_cost`

Shared low-level metaprogramming primitives used by both `ValidProg.Walk` and `ValidProg.Cost`:
recognizing `Memory.Prog` combinators (`splitBind?`, `splitPure?`, `matchMemPrimOp?`,
`peelProgHead?`), classifying `ValidHistory` vs wrapper goals (`classifyGoal`,
`rebuildValidHistory`), closing lightweight side-condition leaves (`tryCloseLeaf`,
`mkCheckedLeaf`), and rewriting intermediate `clientState`/`clientResult` expressions
(`applyProgRewrites`).

## Main definitions

* `Cslib.Tactic.ValidProg.GoalShape` / `classifyGoal`: recognize raw `ValidHistory` and wrapper
  admissibility goals.
* `Cslib.Tactic.ValidProg.tryCloseLeaf`: lightweight non-divergent side-goal closer.
* `Cslib.Tactic.ValidProg.applyProgRewrites`: iteratively rewrite target `clientState` /
  `clientResult` subterms using supplied equations.
-/

public meta section

namespace Cslib.Tactic.ValidProg

open Lean Meta
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-- Unwrap `Bind.bind`, `PFunctor.FreeM.bind`, and `PFunctor.FreeM.liftBind` heads. -/
def splitBind? (p : Expr) : MetaM (Option (Expr × Expr)) := do
  let p := p.consumeMData
  if p.isAppOfArity ``Bind.bind 6 then
    return some (p.getArg! 4, p.getArg! 5)
  if p.isAppOfArity ``PFunctor.FreeM.bind 5 then
    return some (p.getArg! 3, p.getArg! 4)
  if p.isAppOfArity ``PFunctor.FreeM.liftBind 4 then
    let m ← mkAppOptM ``PFunctor.FreeM.lift #[p.getArg! 0, p.getArg! 2]
    return some (m, p.getArg! 3)
  return none

/-- Recognize `Pure.pure a` or `PFunctor.FreeM.pure a`. -/
def splitPure? (p : Expr) : Option Expr :=
  let p := p.consumeMData
  if p.isAppOfArity ``Pure.pure 4 then some p.appArg!
  else if p.isAppOfArity ``PFunctor.FreeM.pure 3 then some p.appArg!
  else none

/-- Recognize a primitive memory operation (`Memory.read`, `write`, `alloc`, `allocDirty`, or
`PFunctor.FreeM.lift` of `Memory.Op.*`). -/
inductive MemPrimOp where
  /-- Memory read at `addr`. -/
  | read (addr : Expr)
  /-- Memory write of `val` at `addr`. -/
  | write (addr val : Expr)
  /-- Zero-initialized allocation of `count` words. -/
  | alloc (count : Expr)
  /-- Uninitialized allocation of `count` words. -/
  | allocDirty (count : Expr)

/-- Match a primitive memory operation in `e`. -/
def matchMemPrimOp? (e : Expr) : MetaM (Option MemPrimOp) := do
  let e := e.consumeMData
  if e.isAppOfArity ``Memory.read 1 then return some (.read e.appArg!)
  if e.isAppOfArity ``Memory.write 2 then return some (.write (e.getArg! 0) (e.getArg! 1))
  if e.isAppOfArity ``Memory.alloc 1 then return some (.alloc e.appArg!)
  if e.isAppOfArity ``Memory.allocDirty 1 then return some (.allocDirty e.appArg!)
  if e.isAppOfArity ``PFunctor.FreeM.lift 2 then
    let op ← whnfR e.appArg!
    if op.isAppOfArity ``Memory.Op.read 1 then return some (.read op.appArg!)
    if op.isAppOfArity ``Memory.Op.write 2 then
      return some (.write (op.getArg! 0) (op.getArg! 1))
    if op.isAppOfArity ``Memory.Op.alloc 1 then return some (.alloc op.appArg!)
    if op.isAppOfArity ``Memory.Op.allocDirty 1 then return some (.allocDirty op.appArg!)
  return none

/-- Recognize a `Memory.Prog` type (`PFunctor.FreeM _ _`). -/
private def isMemoryProgType (ty : Expr) : MetaM Bool := do
  let ty ← whnfR (← instantiateMVars ty)
  return ty.isAppOfArity ``PFunctor.FreeM 2

/-- Head constant name of an expression (peeling metadata). -/
def headProgConst? (e : Expr) : Option Name :=
  e.consumeMData.getAppFn.constName?

/-- Fast head analysis of a goal target: either raw `ValidHistory` or a custom wrapper predicate
whose last `Memory.Prog` argument is extracted. -/
inductive GoalShape where
  /-- Raw `(Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog)`. -/
  | validHistory (w α s prog : Expr)
  /-- Wrapper predicate `predName … prog`. -/
  | wrapper (predName : Name) (prog : Expr)

/-- Extract the `Memory.Prog` client from a `ValidHistory` or wrapper predicate goal. -/
def classifyGoal (target : Expr) : MetaM (Option GoalShape) := do
  let t ← instantiateMVars target.consumeMData
  if t.isAppOf ``StateTransitionSpec.ValidHistory then
    let args := t.getAppArgs
    if args.size ≥ 5 then
      let hist := args[args.size - 1]!.consumeMData
      if hist.isAppOf ``StateTransitionSpec.clientHistory then
        let hargs := hist.getAppArgs
        if hargs.size ≥ 6 then
          let spec := args[0]!.consumeMData
          let w? := if spec.isAppOf ``Memory.spec && spec.getAppNumArgs ≥ 1 then
            some (spec.getArg! 0)
          else none
          let w ← match w? with
            | some w => pure w
            | none => do
              let specR ← whnfR spec
              if specR.isAppOf ``Memory.spec then pure (specR.getArg! 0)
              else return none
          let α := hargs[hargs.size - 3]!
          let s := args[args.size - 2]!
          let p := hargs[hargs.size - 1]!
          return some (.validHistory w α s p)
    return none
  let some predName := t.getAppFn.constName? | return none
  let args := t.getAppArgs
  if args.isEmpty then return none
  let last := args[args.size - 1]!
  if ← isMemoryProgType (← inferType last) then
    return some (.wrapper predName last)
  return none

/-- Rebuild a `ValidHistory` expression from an existing template `t` with updated answer type
`α'`, state `s'`, and program `p'` in O(1) without typeclass synthesis. -/
def rebuildValidHistory (t α' s' p' : Expr) : Expr :=
  let tArgs := t.consumeMData.getAppArgs
  let hist := tArgs[tArgs.size - 1]!.consumeMData
  let hArgs := hist.getAppArgs
  let hArgs' := ((hArgs.set! (hArgs.size - 3) α').set! (hArgs.size - 2) s').set!
    (hArgs.size - 1) p'
  let hist' := mkAppN hist.getAppFn hArgs'
  mkAppN t.consumeMData.getAppFn ((tArgs.set! (tArgs.size - 2) s').set! (tArgs.size - 1) hist')

/-- A pre-indexed admissibility rule or hint term. -/
structure RuleEntry where
  /-- Elaborated rule expression. -/
  expr : Expr
  /-- Wrapper predicate name, or `none` for raw `ValidHistory`. -/
  predName? : Option Name
  /-- Head constant of the rule's program argument, if any. -/
  progHead? : Option Name
  /-- Whether the rule originated from `@[valid_prog]`. -/
  isGlobal : Bool

/-- Instantiate universe levels for a constant and return an `Expr`. -/
def mkConstFresh (n : Name) : MetaM Expr :=
  mkConstWithFreshMVarLevels n

/-- Instantiate fresh universe levels if `e` is a constant, otherwise return `e`. -/
def instantiateRuleExpr (e : Expr) : MetaM Expr :=
  match e.constName? with
  | some cn => mkConstFresh cn
  | none => pure e

/-- Build `a < s.frontier` directly without `mkAppM`. -/
def mkAddrLtFrontier (addr s : Expr) : Expr :=
  mkAppN (mkConst ``LT.lt [Level.zero])
    #[mkConst ``Nat [], mkConst ``instLTNat [], addr,
      mkApp (mkConst ``Memory.State.frontier []) s]

/-- Peel top-level `let` bindings, auxiliary `match`ers on tuples, and `Prod.casesOn` tuple
destructuring (`let (a, b, c) := x`) definitionally in O(1). -/
partial def peelProgHead? (p : Expr) : MetaM (Option Expr) := do
  let p := p.consumeMData
  if p.isHeadBetaTarget then
    let p' := p.headBeta
    return some ((← peelProgHead? p').getD p')
  if let .letE _ _ v b _ := p then
    let p' := (b.instantiate1 v).headBeta
    return some ((← peelProgHead? p').getD p')
  if let some fn := p.getAppFn.constName? then
    if ← isMatcher fn then
      if let some pUnf ← delta? p (fun _ => true) then
        let p' := pUnf.headBeta
        if let some p'' ← peelProgHead? p' then
          return some p''
  if p.isAppOfArity ``Prod.casesOn 5 then
    let α := p.getArg! 0
    let β := p.getArg! 1
    let scrut := (p.getArg! 3).consumeMData
    let mkCase := p.getArg! 4
    let (fst, snd) ← if scrut.isAppOfArity ``Prod.mk 4 then
        pure (scrut.getArg! 2, scrut.getArg! 3)
      else
        pure (← mkAppOptM ``Prod.fst #[α, β, scrut], ← mkAppOptM ``Prod.snd #[α, β, scrut])
    let p' := (mkApp2 mkCase fst snd).headBeta
    return some ((← peelProgHead? p').getD p')
  return none

/-- Try closing `g` by `of_decide_eq_true` when `Decidable tgt` reduces to `true`. -/
private def tryCloseDecide (g : MVarId) (tgt : Expr) : MetaM Bool := do
  let s1 ← saveState
  try
    let inst ← synthInstance (← mkAppM ``Decidable #[tgt])
    let pf ← mkAppOptM ``of_decide_eq_true #[tgt, inst, ← mkEqRefl (mkConst ``Bool.true)]
    if ← isTypeCorrect pf then
      g.assign pf
      return true
    s1.restore
    return false
  catch _ =>
    s1.restore
    return false

/-- Try closing `g` directly from a matching local hypothesis (or `Nat.le_of_lt` of one). -/
private def tryCloseDirectHyp (g : MVarId) (tgt : Expr) (tgtHead? : Option Name)
    (revDecls : Array (Option LocalDecl)) : MetaM Bool := do
  let s ← saveState
  for d? in revDecls do
    let some decl := d? | continue
    if decl.isImplementationDetail || decl.isLet then continue
    let declTy := decl.type
    let headMatch := match tgtHead?, declTy.getAppFn.constName? with
      | some a, some b => a == b
      | _, _ => true
    if headMatch then
      if ← withReducible (isDefEq declTy tgt) then
        g.assign decl.toExpr
        return true
    if tgt.isAppOfArity ``LE.le 4 && (tgt.getArg! 0).isConstOf ``Nat then
      let declTy ← instantiateMVars decl.type
      if declTy.isAppOfArity ``LT.lt 4 && (declTy.getArg! 0).isConstOf ``Nat then
        if ← withReducible (isDefEq (declTy.getArg! 2) (tgt.getArg! 2)) then
          if ← withReducible (isDefEq (declTy.getArg! 3) (tgt.getArg! 3)) then
            g.assign (← mkAppM ``Nat.le_of_lt #[decl.toExpr])
            return true
  s.restore
  return false

/-- Try closing simple `Nat` literal `<`, `0 ≤ x`, ground `decide`, and `x < 2` from `x ≤ 1`. -/
private def tryCloseNatLeaf (g : MVarId) (tgt : Expr) (revDecls : Array (Option LocalDecl))
    (hints : Array Expr) : MetaM Bool := do
  -- Handle `<` whose LHS/RHS reduce via `whnfR` (e.g. tuple projections `(x, 0).2 < 2`).
  if tgt.isAppOfArity ``LT.lt 4 && (tgt.getArg! 0).isConstOf ``Nat then
    if let some a := (← whnfR (tgt.getArg! 2)).nat? then
      if let some b := (← whnfR (tgt.getArg! 3)).nat? then
        if a < b then
          if ← tryCloseDecide g tgt then return true
  if !tgt.hasFVar && !tgt.hasMVar then
    if ← tryCloseDecide g tgt then return true
  if tgt.isAppOfArity ``LE.le 4 && (tgt.getArg! 0).isConstOf ``Nat then
    if let some 0 := (← whnfR (tgt.getArg! 2)).nat? then
      g.assign (← mkExpectedTypeHint (mkApp (mkConst ``Nat.zero_le) (tgt.getArg! 3)) tgt)
      return true
  if tgt.isAppOfArity ``LT.lt 4 && (tgt.getArg! 0).isConstOf ``Nat then
    if let some 2 := (← whnfR (tgt.getArg! 3)).nat? then
      let lhs := tgt.getArg! 2
      for d? in revDecls do
        let some decl := d? | continue
        if decl.isImplementationDetail then continue
        let declTy ← instantiateMVars decl.type
        if declTy.isAppOfArity ``LE.le 4 && (declTy.getArg! 0).isConstOf ``Nat then
          if let some 1 := (declTy.getArg! 3).nat? then
            if ← withReducible (isDefEq (declTy.getArg! 2) lhs) then
              g.assign (← mkAppM ``Nat.lt_succ_of_le #[decl.toExpr])
              return true
      for h in hints do
        let s1 ← saveState
        try
          let sub ← g.apply (mkConst ``Nat.lt_succ_of_le)
          if let [gLe] := sub then
            let sub2 ← withReducible (gLe.apply h)
            if sub2.isEmpty then return true
          s1.restore
        catch _ => s1.restore
  return false

/-- Light-weight side-goal closer: never diverges or unfolds opaque programs. -/
partial def tryCloseLeaf (g : MVarId) (hints : Array Expr) (depth : Nat := 2) :
    MetaM Bool := do
  if ← g.isAssigned then return true
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    if tgt.isConstOf ``True then
      g.assign (mkConst ``True.intro)
      return true
    if let some (_, lhs, rhs) := tgt.eq? then
      let s ← saveState
      if ← withReducible (isDefEq lhs rhs) then
        g.assign (← mkEqRefl lhs)
        return true
      s.restore
    let tgtHead? := tgt.getAppFn.constName?
    let revDecls := (← getLCtx).decls.toArray.reverse
    if ← tryCloseDirectHyp g tgt tgtHead? revDecls then return true
    if depth > 0 then
      for d? in revDecls do
        let some decl := d? | continue
        if decl.isImplementationDetail then continue
        let ty ← instantiateMVars decl.type
        if ty.isArrow then
          let bodyHead? := ty.bindingBody!.getAppFn.constName?
          if tgtHead?.isSome && bodyHead?.isSome && tgtHead? != bodyHead? then continue
          let s1 ← saveState
          try
            let sub ← withReducible (g.apply decl.toExpr)
            if ← sub.allM fun sg => tryCloseLeaf sg hints (depth - 1) then return true
            s1.restore
          catch _ => s1.restore
    for h in hints do
      let s1 ← saveState
      try
        let sub ← withReducible (g.apply h)
        if sub.isEmpty then return true
        if depth > 0 then
          if ← sub.allM fun sg => tryCloseLeaf sg hints (depth - 1) then return true
        s1.restore
      catch _ => s1.restore
    tryCloseNatLeaf g tgt revDecls hints

/-- Create a synthetic opaque mvar for a leaf obligation and return `[id]` only if not closed by
`tryCloseLeaf`. -/
def mkCheckedLeaf (ty : Expr) (hints : Array Expr) : MetaM (Expr × List MVarId) := do
  let mv ← mkFreshExprSyntheticOpaqueMVar ty
  if ← tryCloseLeaf mv.mvarId! hints 2 then
    return (mv, [])
  return (mv, [mv.mvarId!])

/-- Try applying a concrete rewrite theorem `rwExpr` once in `g`'s target, discharging any simple
side conditions with `tryCloseLeaf`. -/
private def tryRewriteTargetWith (g : MVarId) (rwExpr : Expr) (hints : Array Expr) :
    MetaM (Option MVarId) := g.withContext do
  let saved ← saveState
  try
    let rwTy ← instantiateMVars (← inferType rwExpr)
    let (mvars, _, concl) ← forallMetaTelescopeReducing rwTy
    let eqPf := mkAppN rwExpr mvars
    let some (_, lhs, _) := concl.eq? | do saved.restore; return none
    if lhs.getAppFn.isMVar then saved.restore; return none
    let target ← instantiateMVars (← g.getType)
    if let some lhsHead := lhs.getAppFn.constName? then
      if !target.containsConst (· == lhsHead) then
        saved.restore
        return none
      if lhsHead == ``StateTransitionSpec.clientState ||
          lhsHead == ``StateTransitionSpec.clientResult then
        let lhsArgs := lhs.getAppArgs
        if !lhsArgs.isEmpty then
          if let some progHead := lhsArgs.back!.consumeMData.getAppFn.constName? then
            if !target.containsConst (· == progHead) then
              saved.restore
              return none
    let res ← g.rewrite target eqPf (symm := false)
    let g' ← g.replaceTargetEq res.eNew res.eqProof
    let mut ok := true
    for mv in mvars do
      let id := mv.mvarId!
      if !(← id.isAssigned) then
        if !(← isProp (← id.getType)) || !(← tryCloseLeaf id hints 2) then
          ok := false
          break
    if !ok then
      saved.restore
      return none
    for sg in res.mvarIds do
      if !(← sg.isAssigned) then
        if !(← tryCloseLeaf sg hints 1) then
          saved.restore
          return none
    return some g'
  catch _ =>
    saved.restore
    return none

/-- Rewrite the target of `g` repeatedly with the given `clientState`/`clientResult` lemmas. -/
def applyProgRewrites (g : MVarId) (rwExprs : Array Expr) (hints : Array Expr) :
    MetaM MVarId := do
  if rwExprs.isEmpty then return g
  let mut cur := g
  for _ in [0:12] do
    let mut changed := false
    for rw in rwExprs do
      if let some next ← tryRewriteTargetWith cur rw hints then
        cur := next
        changed := true
    if !changed then break
  return cur

end Cslib.Tactic.ValidProg

end
