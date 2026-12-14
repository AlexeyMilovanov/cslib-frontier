/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Tactic.Realize.Core
public meta import CslibFrontier.Tactic.Realize.Glue

/-!
# Branch, guard, map, selection, and query-payment normalization for `realize`

Provides the syntax normalization and analysis passes invoked by `Realize.Engine` and
`RealizeRand`: native word-condition parsing and lowering (`cond?`, `parseCond`,
`normalizeBranch?`, `parseGuard`, `rebuildCond`), client-form classification (`isClientMap`,
`isPrimitiveClientForm`, `isClientForm`), scalar/operation normalization (`normInterpOp`),
optional-discriminant splitting (`optionDiscr?`, `proveSplit`), query-paid loop detection
(`queryPayment?`), selection lifting (`unfoldSelections`, `normalizePure?`), and result-map
pushdown (`pushMap?`).

## Main definitions

* `Cslib.Tactic.Realize.cond?` / `parseCond` / `normalizeBranch?` / `parseGuard` / `rebuildCond`:
  branch and loop guard lowering.
* `Cslib.Tactic.Realize.normInterpOp`: reduce interpreted lower-interface ops to word arithmetic.
* `Cslib.Tactic.Realize.queryPayment?`: certify `1 ≤ memoryCost (body x) s` for query-paid loops.
* `Cslib.Tactic.Realize.normalizePure?` / `pushMap?`: lift returned selections and push `map`s.
-/

public meta section

namespace Cslib.Tactic.Realize

open Lean Meta Elab Tactic Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- The native comparison of a word condition, equality or `<`, with its operands. -/
def cond? (c : Expr) : MetaM (Option (Name × Expr × Expr)) := do
  if let some (ty, a, b) := c.eq? then
    if (← whnfR ty).isConstOf ``Nat then return some (``Cond.eq, a, b)
  if c.isAppOfArity ``LT.lt 4 && (c.getArg! 0).isConstOf ``Nat then
    return some (``Cond.lt, c.getArg! 2, c.getArg! 3)
  if c.isAppOfArity ``GT.gt 4 && (c.getArg! 0).isConstOf ``Nat then
    return some (``Cond.lt, c.getArg! 3, c.getArg! 2)
  return none

/-- The comparison of a branch condition: equality or `<`, with its operands. -/
def parseCond (c : Expr) : MetaM (Name × Expr × Expr) := do
  if let some r ← cond? c then return r
  throwError "realize: a branch condition must combine word comparisons \
    (`=`, `≠`, `<`, `≤`, `>` or `≥`) using `¬`, `∧` or `∨`, \
    got{indentExpr c}"

/-- Expose named predicates throughout the logical guard while leaving word comparisons intact. -/
private partial def unfoldGuard (c : Expr) (fuel : Nat := 64) : MetaM Expr := do
  if let some name := c.getAppFn.constName? then
    if [``Eq, ``Ne, ``LT.lt, ``LE.le, ``GT.gt, ``GE.ge].contains name then
      return c
  if fuel == 0 then throwError "realize: branch guard unfolding exceeded its limit at{indentExpr c}"
  if c.isAppOfArity ``And 2 || c.isAppOfArity ``Or 2 then
    return mkApp2 c.getAppFn (← unfoldGuard (c.getArg! 0) (fuel - 1))
      (← unfoldGuard (c.getArg! 1) (fuel - 1))
  if c.isAppOfArity ``Not 1 then
    return mkApp c.getAppFn (← unfoldGuard c.appArg! (fuel - 1))
  let c' ← whnfR c
  if c' != c then return ← unfoldGuard c' (fuel - 1)
  if let some c' ← withTransparency .default (unfoldDefinition? c) then
    return ← unfoldGuard c' (fuel - 1)
  return c

/-- Lower a compound word test to native comparisons. Leave word operands and alternatives
untouched so their own rules retain live values, fit and selected-path safety. -/
def normalizeBranch? (body : Expr) : MetaM (Option Simp.Result) := do
  let guard ← unfoldGuard (body.getArg! 1)
  let mut guardThms : SimpTheorems := {}
  guardThms ← guardThms.addConst ``ne_eq
  guardThms ← guardThms.addConst ``not_lt (inv := true)
  let ctx ← Simp.mkContext
    (config := { dsimp := false, zeta := false, proj := false, iota := false })
    (simpTheorems := #[guardThms]) (congrTheorems := ← getSimpCongrTheorems)
  let defaults := Simp.mkDefaultMethodsCore #[]
  let guardMethods : Simp.Methods := { defaults with
    pre := fun e => do
      if (← whnfR (← inferType e)).isConstOf ``Nat then return .done { expr := e }
      if e != guard && (← isProp e) then return .done { expr := e }
      defaults.pre e }
  let (condition, _) ← Simp.main guard ctx (methods := guardMethods)
  -- Rebuild decidability from the exposed formula. Its original instance can be hidden
  -- behind a named guard; conditional congruence checks the bridge for either instance.
  let h ← mkAppOptM ``ite_cond_congr #[some (body.getArg! 0), some (body.getArg! 1),
    some condition.expr, some (body.getArg! 2), none, some (body.getArg! 3),
    some (body.getArg! 4), some (← condition.getProof)]
  let some (_, _, canonical) := (← inferType h).eq?
    | throwError "realize: internal error rebuilding a branch condition"
  let mut thms : SimpTheorems := {}
  for name in [``ite_not, ``ite_and, ``ite_or] do
    thms ← thms.addConst name
  let methods : Simp.Methods := { defaults with
    pre := fun e => do
      if e == body.getArg! 3 || e == body.getArg! 4 then return .done { expr := e }
      if ← isProp e then return .done { expr := e }
      defaults.pre e }
  let (normalized, _) ← Simp.main canonical (ctx.setSimpTheorems #[thms]) (methods := methods)
  -- Each recursive call exposes an alias or simplifies the outer condition. Do not
  -- recurse merely because an unsupported condition acquired a different instance.
  if normalized.expr.isAppOfArity ``ite 5 &&
      normalized.expr.getArg! 1 != body.getArg! 1 then
    return some { normalized with proof? := some (← mkEqTrans h (← normalized.getProof)) }
  return none

/-- The comparison of a loop guard, with a checked equivalence to its native test.
Successor lower bounds use the predecessor directly, without computing a successor word. -/
partial def parseGuard (g : Expr) (orig : Expr := g.headBeta) (fuel : Nat := 64) :
    MetaM (Name × Expr × Expr × Expr) := do
  let g := g.headBeta
  if let some (kind, a, b) ← cond? g then
    return (kind, a, b, ← mkAppM ``Iff.refl #[g])
  if let some (ty, a, z) := g.ne?.orElse fun _ => g.not?.bind Expr.eq? then
    if (← whnfR ty).isConstOf ``Nat && (← withNewMCtxDepth (isDefEq z (mkNatLit 0))) then
      return (``Cond.lt, z, a,
        ← mkAppM ``Iff.symm #[← mkAppOptM ``Nat.pos_iff_ne_zero #[a]])
  if (g.isAppOfArity ``LE.le 4 || g.isAppOfArity ``GE.ge 4) &&
      (g.getArg! 0).isConstOf ``Nat then
    let (a, b) := if g.isAppOfArity ``GE.ge 4 then (g.getArg! 3, g.getArg! 2)
      else (g.getArg! 2, g.getArg! 3)
    let a ← whnfR a
    let literal? ← getNatValue? a
    let add? := if let some (.add, p, q) := binOp? a then some (p, q)
      else if a.isAppOfArity ``Nat.add 2 then some (a.getArg! 0, a.getArg! 1) else none
    let pred? ← if let some (p, q) := add? then do
        let one ← withNewMCtxDepth (isDefEq q (mkNatLit 1))
        pure (if one then some p else none)
      else pure <| if a.isAppOfArity ``Nat.succ 1 then some (a.getArg! 0)
        else literal?.bind fun n => if n == 0 then none else some (mkNatLit (n - 1))
    if let some pred := pred? then
      return (``Cond.lt, pred, b, ← mkAppOptM ``Nat.succ_le_iff #[pred, b])
  if fuel != 0 then
    let g' ← whnfR g
    if g' != g then return ← parseGuard g' orig (fuel - 1)
    if let some g' ← unfoldDefinition? g then return ← parseGuard g' orig (fuel - 1)
  throwError "realize: a loop guard must be `a = b`, `a < b`, `a > b`, `a ≠ 0` \
    or `a + 1 ≤ b` on words, \
    got{indentExpr orig}"

/-- Rebuild a branch condition with new operands. -/
def rebuildCond (c a b : Expr) : MetaM Expr := do
  if c.isEq then mkEq a b
  else if c.isAppOfArity ``LT.lt 4 then mkAppM ``LT.lt #[a, b]
  else mkAppM ``GT.gt #[b, a]

/-- Both spellings of a result map on a memory program. -/
def isClientMap (e : Expr) : Bool :=
  e.isAppOfArity ``Functor.map 6 || e.isAppOfArity ``PFunctor.FreeM.map 5

/-- Primitive syntax forms on which local method certificates are never queried. A result map is
not one: a certificate may cover a whole mapped client. -/
def isPrimitiveClientForm (e : Expr) : Bool :=
  e.isAppOfArity ``Bind.bind 6 || e.isAppOfArity ``PFunctor.FreeM.bind 5 ||
  e.isAppOfArity ``Pure.pure 4 || e.isAppOfArity ``PFunctor.FreeM.pure 3 ||
  e.isAppOfArity ``PFunctor.FreeM.lift 2 || e.isAppOfArity ``PFunctor.FreeM.liftBind 4 ||
  e.isAppOfArity ``ite 5

/-- Whether the head is a client form `realize` handles directly without unfolding. -/
def isClientForm (e : Expr) : Bool :=
  isPrimitiveClientForm e || isClientMap e || e.isAppOfArity ``PFunctor.FreeM.liftM 7 ||
  e.isAppOfArity ``boundedWhile 8 || e.isAppOfArity ``iterate 6

/-- Reduce a layout/projection scalar address to word arithmetic by pure definitional steps,
stopping at a live word, numeral, word-arithmetic operator or certified scalar call. -/
private def normScalar (B d : Expr) (atoms : Array Expr) (e : Expr)
    (sims : Array (Expr × Expr) := #[]) : MetaM Expr := do
  let isStop (x : Expr) : Bool :=
    if x.isFVar || x.isLit || x.isBVar || x.isMVar then true
    else if let some c := x.getAppFn.constName? then
      [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod,
       ``HAnd.hAnd, ``HOr.hOr, ``HXor.hXor, ``HShiftLeft.hShiftLeft, ``HShiftRight.hShiftRight,
       ``OfNat.ofNat, ``Nat.zero, ``Nat.succ, ``DFunLike.coe,
       ``Memory.State.mem, ``Memory.State.frontier,
       ``StateTransitionSpec.clientResult, ``StateTransitionSpec.clientState].contains c
    else false
  let env ← getEnv
  let mut cur := e
  for _ in [0:32] do
    if isStop cur then break
    if (← findAtom atoms cur).isSome then break
    if (← findGlue B d cur sims).isSome then break
    let head := cur.getAppFn
    let args := cur.getAppArgs
    if let .proj s idx sv := head then
      let svR ← whnfR sv
      if isStructure env s then
        if let some field := ctorField? env (getStructureCtor env s).name idx svR then
          cur := (mkAppN field args).headBeta
          continue
      if let some next ← unfoldDefinition? svR then
        cur := mkAppN (.proj s idx next.headBeta) args
        continue
      break
    if let some next ← unfoldDefinition? cur then
      cur := next.headBeta
      continue
    let next ← whnfR cur
    if next != cur then
      cur := next
      continue
    break
  return cur

/-- Normalize an interpreted lower-interface operation `interp op` to a client form or primitive
memory query with reduced scalar operands while preserving definitional (`rfl`) equality. -/
def normInterpOp (B d : Expr) (atoms : Array Expr) (e : Expr)
    (sims : Array (Expr × Expr) := #[]) : MetaM Expr := do
  let mut cur := e.headBeta
  for _ in [0:32] do
    if isClientForm cur then break
    if let some next ← unfoldDefinition? cur then
      cur := next.headBeta
      continue
    let next ← whnfR cur
    if next != cur then
      cur := next
      continue
    break
  if cur.isAppOfArity ``PFunctor.FreeM.lift 2 then
    let op ← whnfR cur.appArg!
    if let some opFn := op.getAppFn.constName? then
      if [``Memory.Op.read, ``Memory.Op.write, ``Memory.Op.alloc,
          ``Memory.Op.allocDirty].contains opFn then
        let opArgs ← op.getAppArgs.mapM fun a => normScalar B d atoms a sims
        return mkApp2 cur.getAppFn (cur.getArg! 0) (mkAppN op.getAppFn opArgs)
  return cur

/-- An optional answer that a `match` in the client inspects: a discriminant of an `Option` type
that depends on the environment variable `d`. -/
def optionDiscr? (d body : Expr) : MetaM (Option Expr) := do
  let lctx ← getLCtx
  let found ← IO.mkRef (none : Option Expr)
  let _ ← Meta.transform body (pre := fun e => do
    if (← found.get).isSome then return .done e
    if let some app ← matchMatcherApp? e (alsoCasesOn := true) then
      for r in app.discrs do
        if r.containsFVar d.fvarId! &&
            (r.find? fun x => x.isFVar && !lctx.contains x.fvarId!).isNone then
          if (← whnfR (← inferType r)).isAppOfArity ``Option 1 then
            found.set (some r)
            return .done e
    return .continue)
  found.get

/-- Prove `∀ d, rhs = body` by a case split on the optional answer `r`. -/
def proveSplit (d r ty : Expr) : MetaM Expr := do
  let mvar ← mkFreshExprMVar ty
  let (dfv, g) ← mvar.mvarId!.intro1
  let r' := r.replaceFVar d (mkFVar dfv)
  let (zs, g) ← g.generalize #[{ expr := r', xName? := `z }]
  for sg in ← g.cases zs[0]! do sg.mvarId.refl
  instantiateMVars mvar

/-- Match a local `1 ≤ memoryCost prog s` or `0 < memoryCost prog s` hypothesis against `goal`. -/
private def matchLocalMemoryCost (prog s goal : Expr) : MetaM (Option Expr) := do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let body := (← instantiateMVars decl.type).getForallBody
    unless (body.isAppOfArity ``LE.le 4 || body.isAppOfArity ``LT.lt 4) &&
        (body.getArg! 3).isAppOfArity ``memoryCost 3 do continue
    if let some pf ← tryBacktrack? (do
        let (params, _, ty) ← forallMetaTelescope (← instantiateMVars decl.type)
        let mc := ty.getArg! 3
        unless (← whnfR (ty.getArg! 0)).isConstOf ``Nat &&
            (← isDefEq (mc.getArg! 2) s) && (← withReducible (isDefEq (mc.getArg! 1) prog)) do
          return none
        let pf ← instantiateMVars (mkAppN decl.toExpr params)
        if pf.hasMVar then return none
        unless ← withNewMCtxDepth (isDefEq (← inferType pf) goal) do return none
        return some (← mkExpectedTypeHint pf goal)) then
      return some pf
  return none

/-- Prove `1 ≤ memoryCost prog s` from the client syntax: a query, a local `1 ≤ memoryCost` fact
for a certified call, a sequence one of whose parts queries (the continuation on every outcome),
a mapped client, or a conditional both of whose branches query. Definitions are unfolded. -/
private partial def queryPaidProof? (prog s : Expr) (fuel : Nat := 48) : MetaM (Option Expr) := do
  if fuel == 0 then return none
  let goal ← mkAppM ``LE.le #[mkNatLit 1, ← mkAppM ``memoryCost #[prog, s]]
  let hint (pf : Expr) : MetaM (Option Expr) := do
    return some (← mkExpectedTypeHint pf goal)
  if let some pf ← matchLocalMemoryCost prog s goal then return some pf
  if prog.isAppOfArity ``PFunctor.FreeM.liftBind 4 then
    if let some pf ← tryBacktrack? (do
        hint (← mkAppM ``one_le_memoryCost_liftBind #[prog.getArg! 2, prog.getArg! 3, s])) then
      return some pf
  if let some (_, m, f) := bindArgs? prog then
    if let some h ← queryPaidProof? m.headBeta s (fuel - 1) then
      if let some pf ← tryBacktrack? (do
          hint (← mkAppOptM ``one_le_memoryCost_bind_left
            #[none, none, m, f, s, h])) then
        return some pf
    let α ← inferType (← mkAppM ``memoryCost #[m, s]) -- forces `m` to be a client
    let _ := α
    let mTy ← whnfR (← inferType m)
    let some h ← withLocalDeclD `a mTy.appArg! fun a =>
        withLocalDeclD `t (mkConst ``Memory.State) fun t => do
          let some h ← queryPaidProof? (mkApp f a).headBeta t (fuel - 1) | return none
          return some (← mkLambdaFVars #[a, t] h)
      | return none
    return ← tryBacktrack? (do
      hint (← mkAppOptM ``one_le_memoryCost_bind_right #[none, none, m, f, s, h]))
  if isClientMap prog then
    let some h ← queryPaidProof? prog.appArg!.headBeta s (fuel - 1) | return none
    return ← tryBacktrack? (do
      hint (← mkAppOptM ``one_le_memoryCost_map #[none, none, prog.appFn!.appArg!, none, s, h]))
  if prog.isAppOfArity ``ite 5 then
    let c := prog.getArg! 1
    let branch (alt : Expr) (hc : Expr) : MetaM (Option Expr) :=
      withLocalDeclD `hc hc fun h => do
        let some pf ← queryPaidProof? alt s (fuel - 1) | return none
        return some (← mkLambdaFVars #[h] pf)
    let some hp ← branch (prog.getArg! 3) c | return none
    let some hq ← branch (prog.getArg! 4) (mkNot c) | return none
    return ← tryBacktrack? (do
      hint (← mkAppOptM ``one_le_memoryCost_ite
        #[none, c, prog.getArg! 2, prog.getArg! 3, prog.getArg! 4, s, hp, hq]))
  let progR ← whnfR prog
  if progR != prog then return ← queryPaidProof? progR s (fuel - 1)
  if let some next ← unfoldDefinition? prog then
    return ← queryPaidProof? next.headBeta s (fuel - 1)
  return none

/-- Keep query-paid loop control (`∀ x s, 1 ≤ memoryCost (body x) s`) when the body has zero local
work and issues a memory query on every path (`queryPaidProof?`), including through certified
calls that have a local `1 ≤ memoryCost` / `0 < memoryCost` fact. -/
def queryPayment? (body ty work : Expr) : MetaM (Option Expr) := do
  unless ← isZeroWork ty work do return none
  withLocalDeclD `x ty fun x => withLocalDeclD `s (mkConst ``Memory.State) fun s => do
    let prog := mkApp body x
    let goal ← mkAppM ``LE.le #[mkNatLit 1, ← mkAppM ``memoryCost #[prog, s]]
    let b ← whnf prog
    if b.isAppOfArity ``PFunctor.FreeM.liftBind 4 then
      if let some pf ← tryBacktrack? (do
          let pf ← mkAppM ``one_le_memoryCost_liftBind #[b.getArg! 2, b.getArg! 3, s]
          return some (← mkLambdaFVars #[x, s] (← mkExpectedTypeHint pf goal))) then
        return some pf
    if let some pf ← matchLocalMemoryCost prog.headBeta s goal then
      return some (← mkLambdaFVars #[x, s] pf)
    unless ← realizeOption realize.queryPaidCalls do return none
    if let some pf ← tryBacktrack? (queryPaidProof? prog.headBeta s) then
      return some (← mkLambdaFVars #[x, s] (← mkExpectedTypeHint pf goal))
    return none

/-- Unfold the definitions in `e` whose bodies expose a selection (`if`), where they depend on the
environment `d`: instances, projections, matchers and constructors are kept. Literal projections
are then reduced. -/
def unfoldSelections (d e : Expr) : MetaM Expr := do
  let env ← getEnv
  let e' ← Meta.transform e (pre := fun s => do
    let some c := s.getAppFn.constName? | return .continue
    unless s.containsFVar d.fvarId! do return .continue
    if env.isProjectionFn c || isInstanceCore env c || Meta.isMatcherCore env c ||
        (env.find? c matches some (.ctorInfo _)) then
      return .continue
    let some s' ← withTransparency .default (unfoldDefinition? s) | return .continue
    let s' := s'.headBeta
    if (s'.find? (·.isAppOfArity ``ite 5)).isSome then return .visit s'
    return .continue)
  if e' == e then return e
  etaContractStructures (← reduceProjections e')

/-- Lift returned selections through their constructor/application context. Only the listed
equalities are used: arithmetic and method definitions are left for their existing rules. -/
def normalizePure? (d : Expr) (atoms : Array Expr) (body : Expr) :
    TermElabM (Option Simp.Result) := do
  let interesting (e : Expr) : Bool :=
    e.isAppOfArity ``ite 5 || e.isAppOfArity ``decide 2 ||
      e.isAppOfArity ``Nat.min 2 || e.isAppOfArity ``Nat.max 2 ||
      ((e.isAppOfArity ``Min.min 4 || e.isAppOfArity ``Max.max 4) &&
        (e.getArg! 0).isConstOf ``Nat)
  -- A value computed by a definition with a selection inside (R12, `c.dest d` with an `if`),
  -- when no selection is visible.
  let body ← if (body.appArg!.find? interesting).isSome then pure body
    else pure (mkApp body.appFn! (← unfoldSelections d body.appArg!))
  if (body.appArg!.find? interesting).isNone then return none
  -- Constants and already encoded words remain glue values, including inside a mixed result.
  -- Expanding their selections would introduce comparisons and stronger fit obligations.
  let fixedOrLive (e : Expr) : MetaM Bool := do
    if !e.containsFVar d.fvarId! then return true
    -- Simp traverses reducibly; use the same transparency as the existing glue analysis.
    return (e.find? interesting).isSome &&
      (← withTransparency .default (findAtom atoms e)).isSome
  let mut thms : SimpTheorems := {}
  for name in [``Nat.min_def, ``Nat.max_def, ``ite_not] do
    thms ← thms.addConst name
  thms ← thms.addConst ``not_lt (inv := true)
  if (body.appArg!.find? (·.isAppOfArity ``decide 2)).isSome then
    let decideRule ← Term.elabTerm (← `(fun (p : Prop) [Decidable p] =>
      (show decide p = if p then true else false from by
        by_cases h : p
        · exact (decide_eq_true h).trans (ite_eq_left h).symm
        · exact (decide_eq_false h).trans (ite_eq_right h).symm))) none
    Term.synthesizeSyntheticMVarsNoPostponing
    thms ← thms.add (.other `realize_decide) #[] (← instantiateMVars decideRule)
  let ctx ← Simp.mkContext
    (config := { dsimp := false, zeta := false, proj := false, iota := false })
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let defaults := Simp.mkDefaultMethodsCore #[]
  let normalizeMethods : Simp.Methods := { defaults with
    pre := fun e => do
      if ← fixedOrLive e then return .done { expr := e }
      defaults.pre e }
  let (normalized, _) ← Simp.main body ctx (methods := normalizeMethods)
  let liftCtx := ctx.setSimpTheorems #[{}]
  let liftArgument (e : Expr) : MetaM (Option Simp.Result) := do
    let args := e.getAppArgs
    for h : i in [0:args.size] do
      let choice := args[i]
      unless choice.isAppOfArity ``ite 5 do continue
      if ← fixedOrLive choice then continue
      let f ← withLocalDeclD `selected (← inferType choice) fun selected => do
        mkLambdaFVars #[selected] (mkAppN e.getAppFn (args.set i selected))
      let proof ← mkAppOptM ``apply_ite #[none, none, f, choice.getArg! 1,
        choice.getArg! 2, choice.getArg! 3, choice.getArg! 4]
      let some (_, _, rhs) := (← inferType proof).eq?
        | throwError "realize: internal error lifting a conditional result"
      return some { expr := rhs, proof? := some proof }
    return none
  -- Stop at the first lifted choice. Traversing it would distribute one branch across
  -- another; its alternatives are instead certified recursively by the branch rule.
  let methods : Simp.Methods := { defaults with
    pre := fun e => do
      if e.isAppOfArity ``ite 5 || (← fixedOrLive e) then return .done { expr := e }
      defaults.pre e
    post := fun e => do
      if let some result ← liftArgument e then return .visit result
      defaults.post e }
  let (lifted, _) ← Simp.main normalized.expr liftCtx (methods := methods)
  if lifted.expr.isAppOfArity ``ite 5 then
    return some {
      expr := lifted.expr
      proof? := some (← mkEqTrans (← normalized.getProof) (← lifted.getProof)) }
  return none

/-- Simplify a mapped value for `pure`: apply `Option.map` to `some`, `none` and an optional
answer chosen by a (dependent) `if`, and drop the proof of a constructed `Fin`, so that a dependent
`if` whose branches no longer use its hypothesis becomes an ordinary one. -/
private def simpMappedValue (e : Expr) : MetaM Simp.Result := do
  let mut thms : SimpTheorems := {}
  for name in [``Option.map_some, ``Option.map_none, ``Option.map_ite, ``Option.map_dite,
      ``dite_eq_ite, ``Fin.val_mk] do
    thms ← thms.addConst name
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  return (← Simp.main (← Core.betaReduce e) ctx (methods := Simp.mkDefaultMethodsCore #[])).1

/-- Push the result map `lhs = f <$> m` one step into `m`, whose client form is `mR`, in the free
monad `M`: over a bind by `PFunctor.FreeM.map_bind`, over `pure` by `PFunctor.FreeM.map_pure` (by
`rfl`, then `simpMappedValue`), over an `if` by `apply_ite` and over another map by
`PFunctor.FreeM.comp_map`. Returns a proof of `lhs = rhs`, or `none` for any other form. The same
step serves a memory client and the source of a linked client. -/
def pushMap? (M lhs f mR : Expr) : MetaM (Option Expr) := do
  let mapOf (g x : Expr) : MetaM Expr := mkAppM ``PFunctor.FreeM.map #[g, x]
  if let some (_, x, k) := bindArgs? mR then
    return some (← mkAppM ``PFunctor.FreeM.map_bind #[f, x, k])
  if let some a := pureArg? mR then
    let value ← simpMappedValue (mkApp f a)
    let pureOf (v : Expr) : MetaM Expr := mkAppOptM ``Pure.pure #[M, none, none, v]
    let rhs ← pureOf value.expr
    let eq ← match value.proof? with
      | none => mkEqRefl rhs
      | some pf => do
        let pureFn ← withLocalDeclD `v (← inferType value.expr) fun v => do
          mkLambdaFVars #[v] (← pureOf v)
        mkCongrArg pureFn pf
    return some (← mkExpectedTypeHint eq (← mkEq lhs rhs))
  if mR.isAppOfArity ``ite 5 then
    let mapFn ← withLocalDeclD `p (mR.getArg! 0) fun p => do
      mkLambdaFVars #[p] (← mapOf f p)
    return some (← mkAppOptM ``apply_ite
      #[none, none, mapFn, mR.getArg! 1, mR.getArg! 2, mR.getArg! 3, mR.getArg! 4])
  if isClientMap mR then
    let g := mR.appFn!.appArg!
    let x := mR.appArg!
    let eq ← mkEqSymm (← mkAppM ``PFunctor.FreeM.comp_map #[f, g, x])
    -- State the composite as a lambda, so that the mapped values beta-reduce.
    let fg ← withLocalDeclD `a (← resultType x) fun a => do
      mkLambdaFVars #[a] (mkApp f (mkApp g a).headBeta).headBeta
    let some (_, lhs', _) := (← inferType eq).eq? | throwError "realize: internal error"
    return some (← mkExpectedTypeHint eq (← mkEq lhs' (← mapOf fg x)))
  return none

end Cslib.Tactic.Realize

end
