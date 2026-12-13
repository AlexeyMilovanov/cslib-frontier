/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Tactic.StrideOmega
public meta import CslibFrontier.Tactic.UpdateSimp.Safety

/-!
# Linear-time `Function.update` peeling engine and helper lemmas for `update_simp`

Defines the six kernel conditional-update peeling lemmas (`ite_update_*`) and the top-down peeling
engine (`peelApplied`, `simpPreStep`, `reduceUpdateStep`, `simpProp`) that collapses unconditional
and conditional `Function.update` chains, structure/data projections, and `let`-bound maps without
splitting `if` branches.

## Main definitions

* `Cslib.Tactic.UpdateSimp.ite_update_of_ne` (and sibling `ite_update_*` lemmas): branch-local
  conditional `Function.update` simplification theorems.
* `Cslib.Tactic.UpdateSimp.reduceUpdateStep`: core `Simp.Simproc` backing `reduceUpdate`.
* `Cslib.Tactic.UpdateSimp.simpProp`: run `update_simp` simplification over a proposition.
-/

public section

namespace Cslib.Tactic.UpdateSimp

universe u v

/-- Collapse `(if p then Function.update f a v else f) k` to `f k` when `p → k ≠ a`,
without splitting on `p`. -/
protected theorem ite_update_of_ne {α : Sort u} {β : Sort v} [DecidableEq α]
    {p : Prop} [Decidable p] (f : α → β) (a : α) (v : β) (k : α) (h : p → k ≠ a) :
    (if p then Function.update f a v else f) k = f k := by
  by_cases hp : p
  · rw [ite_eq_left hp]
    exact Function.update_of_ne (h hp) v f
  · rw [ite_eq_right hp]

/-- Collapse `(if p then f else Function.update f a v) k` to `f k` when `¬p → k ≠ a`,
without splitting on `p`. -/
protected theorem ite_update_else_same_of_ne {α : Sort u} {β : Sort v} [DecidableEq α]
    {p : Prop} [Decidable p] (f : α → β) (a : α) (v : β) (k : α) (h : ¬p → k ≠ a) :
    (if p then f else Function.update f a v) k = f k := by
  by_cases hp : p
  · rw [ite_eq_left hp]
  · rw [ite_eq_right hp]
    exact Function.update_of_ne (h hp) v f

/-- Peel `Function.update` in the `then` branch of `(if p then ... else g) k`
when `p → k ≠ a`. -/
protected theorem ite_update_then_of_ne {α : Sort u} {β : Sort v} [DecidableEq α]
    {p : Prop} [Decidable p] (f g : α → β) (a : α) (v : β) (k : α) (h : p → k ≠ a) :
    (if p then Function.update f a v else g) k = (if p then f else g) k := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left hp]
    exact Function.update_of_ne (h hp) v f
  · rw [ite_eq_right hp, ite_eq_right hp]

/-- Peel `Function.update` in the `else` branch of `(if p then f else ...) k`
when `¬p → k ≠ a`. -/
protected theorem ite_update_else_of_ne {α : Sort u} {β : Sort v} [DecidableEq α]
    {p : Prop} [Decidable p] (f g : α → β) (a : α) (v : β) (k : α) (h : ¬p → k ≠ a) :
    (if p then f else Function.update g a v) k = (if p then f else g) k := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left hp]
  · rw [ite_eq_right hp, ite_eq_right hp]
    exact Function.update_of_ne (h hp) v g

/-- Reduce `(if p then Function.update f a v else g) k` to `if p then v else g k`
when `p → k = a`. -/
protected theorem ite_update_then_of_eq {α : Sort u} {β : Sort v} [DecidableEq α]
    {p : Prop} [Decidable p] (f g : α → β) (a : α) (v : β) (k : α) (h : p → k = a) :
    (if p then Function.update f a v else g) k = if p then v else g k := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left hp, h hp, Function.update_self]
  · rw [ite_eq_right hp, ite_eq_right hp]

/-- Reduce `(if p then f else Function.update g a v) k` to `if p then f k else v`
when `¬p → k = a`. -/
protected theorem ite_update_else_of_eq {α : Sort u} {β : Sort v} [DecidableEq α]
    {p : Prop} [Decidable p] (f g : α → β) (a : α) (v : β) (k : α) (h : ¬p → k = a) :
    (if p then f else Function.update g a v) k = if p then f k else v := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left hp]
  · rw [ite_eq_right hp, ite_eq_right hp, h hp, Function.update_self]

end Cslib.Tactic.UpdateSimp

end

public meta section

namespace Cslib.Tactic.UpdateSimp

open Lean Meta

/-- Maximum consecutive peeling steps on a single update expression (guards against cycles). -/
private def maxPeelSteps : Nat := 128

/-- Non-dependent `Function.update f a v` parts when `fn` has arity 6:
`@Function.update α (fun _ => β) inst f a v`. -/
private structure UpdateApp where
  α : Expr
  motive : Expr
  β : Expr
  inst : Expr
  f : Expr
  a : Expr
  v : Expr

private def matchNondepUpdate? (fn : Expr) : Option UpdateApp :=
  if !fn.isAppOfArity ``Function.update 6 then none else
    let args := fn.getAppArgs
    match args[1]! with
    | .lam _ _ body _ => if body.hasLooseBVars then none else
      some { α := args[0]!, motive := args[1]!, β := body, inst := args[2]!,
             f := args[3]!, a := args[4]!, v := args[5]! }
    | _ => none

/-- Match an `ite` expression `@ite γ p dec t e`. -/
private structure IteApp where
  γ : Expr
  p : Expr
  dec : Expr
  tBranch : Expr
  eBranch : Expr

private def matchIte? (e : Expr) : Option IteApp :=
  if !e.isAppOfArity ``ite 5 then none else
    let a := e.getAppArgs
    some { γ := a[0]!, p := a[1]!, dec := a[2]!, tBranch := a[3]!, eBranch := a[4]! }

/-- Try rewriting `target` using a single equality proof `pf0` (possibly universally quantified). -/
private def tryRewriteWith (pf0 target : Expr) : MetaM (Option Simp.Result) :=
  runSilentProbe? do
    let pfTy ← instantiateMVars (← inferType pf0)
    let (mvars, _, body) ← forallMetaTelescopeReducing pfTy
    let body ← instantiateMVars body
    let some (_, lhs, rhs) := splitLetEq? body | return none
    unless ← withReducible <| isDefEq lhs target do return none
    unless ← mvars.allM fun m => return (← m.mvarId!.isAssigned) do return none
    let pf ← instantiateMVars (mkAppN pf0 mvars)
    let rhs' ← instantiateMVars rhs
    if rhs' == target || pf.hasMVar || pf.hasLevelMVar || rhs'.hasMVar then return none
    let pf ← if body.consumeMData.isLet then mkExpectedTypeHint pf (← mkEq target rhs') else pure pf
    return some { expr := rhs', proof? := some pf }

/-- Try rewriting `target` using one of the user-supplied function/structure equalities in
`cfg.eqRewrites`. -/
private def rewriteExpr? (cfg : Config) (target : Expr) : MetaM (Option Simp.Result) := do
  for item in cfg.eqRewrites do
    let pf0 ← match item with | .inl e => pure e | .inr name => mkConstWithFreshMVarLevels name
    if let some r ← tryRewriteWith pf0 target then return some r
  return none

/-- Unfold one head step of `e` when `e` is a `let`-bound `fvar` or a constant in `cfg.unfoldDefs`,
or rewrite `e` via `cfg.eqRewrites`. Recursive definitions unfold via their equation theorems
(`getEqnsFor?`) rather than raw kernel `brecOn` bodies. -/
private def unwrapHead? (cfg : Config) (e : Expr) (allow : Expr → MetaM Bool) :
    MetaM (Option Simp.Result) := do
  if let some r ← rewriteExpr? cfg e then return some r
  match e.getAppFn with
  | .fvar fvarId =>
    let some val ← fvarId.getValue? | return none
    let expanded := (← instantiateMVars val).betaRev e.getAppRevArgs
    return if ← allow expanded then some { expr := expanded, proof? := none } else none
  | .const name us =>
    unless cfg.unfoldDefs.contains name do return none
    if let some eqns ← getEqnsFor? name then
      for eqn in eqns do
        if let some r ← tryRewriteWith (← mkConstWithFreshMVarLevels eqn) e then return some r
      if ← isRecursiveDefinition name then return none
    let info ← getConstInfo name
    unless info.hasValue && info.levelParams.length == us.length do return none
    let rhs := (← instantiateValueLevelParams info us).betaRev e.getAppRevArgs (useZeta := false)
    return some { expr := rhs, proof? := some (← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e rhs)) }
  | _ => return none

/-- Test whether `e` is an application of a structure projection function or `Expr.proj`. -/
private def isStructProjApp (e : Expr) : MetaM Bool := do
  if e.isProj then return true
  let .const name _ := e.getAppFn | return false
  let some info ← getProjectionFnInfo? name | return false
  return !info.fromClass

/-- Reduce `Data.mem` / `Data.regs` projections on `Data.write` / `Data.set` / `Data.havoc` / `ite`,
or any non-class structure projection on a constructor / `ite` / unfolded-or-rewritten struct. -/
private def reduceProj? (cfg : Config) (fn : Expr) : MetaM (Option (Simp.Result × Bool)) := do
  if let .proj _ idx d := fn then
    if let some field ← projectCore? d idx then
      return some ({ expr := field, proof? := none }, false)
    return none
  let .const projName _ := fn.getAppFn | return none
  let some info ← getProjectionFnInfo? projName | return none
  if info.fromClass then return none
  let args := fn.getAppArgs
  let some d := args[info.numParams]? | return none
  let extra := args.extract (info.numParams + 1) args.size
  let isData := (projName == `Cslib.WordRAM.Data.mem || projName == `Cslib.WordRAM.Data.regs) &&
    args.size == 2
  let isMem := projName == `Cslib.WordRAM.Data.mem
  let dataRule? : Option (Name × Array Expr) :=
    if !isData then none
    else if isMem && d.isAppOfArity `Cslib.WordRAM.Data.havoc 6 then
      let a := d.getAppArgs; some (`Cslib.WordRAM.Data.havoc_mem, #[a[2]!, a[3]!, a[4]!, a[5]!])
    else if d.isAppOfArity `Cslib.WordRAM.Data.write 4 then
      let a := d.getAppArgs
      some (if isMem then `Cslib.WordRAM.Data.write_mem else `Cslib.WordRAM.Data.write_regs,
        #[a[1]!, a[2]!, a[3]!])
    else if d.isAppOfArity `Cslib.WordRAM.Data.set 4 then
      let a := d.getAppArgs
      some (if isMem then `Cslib.WordRAM.Data.set_mem else `Cslib.WordRAM.Data.set_regs,
        #[a[1]!, a[2]!, a[3]!])
    else none
  if let some (thm, thmArgs) := dataRule? then
    if (← getEnv).contains thm then
      let pf ← mkAppM thm thmArgs
      let some (_, _, rhs) := (← inferType pf).eq? | return none
      return some ({ expr := rhs, proof? := some pf }, true)
  if let some field ← projectCore? d info.i then
    return some ({ expr := mkAppN field extra, proof? := none }, false)
  if extra.isEmpty then
    let projFn := mkAppN fn.getAppFn (args.extract 0 info.numParams)
    let .forallE _ dom cod _ ← whnf (← inferType projFn) | return none
    if cod.hasLooseBVars then return none
    if let .letE n ty val body _ := d then
      let res := Expr.letE n ty val (mkApp (projFn.liftLooseBVars 0 1) body) false
      return some ({ expr := res, proof? := none }, isData)
    if let some it := matchIte? d then
      return ← runSilentProbe? (α := Simp.Result × Bool) do
        let res ← mkAppOptM ``ite
          #[some cod, some it.p, some it.dec, some (mkApp projFn it.tBranch),
            some (mkApp projFn it.eBranch)]
        let pf ← withDefault do
          let p ← mkAppOptM ``apply_ite
            #[some dom, some cod, some projFn, some it.p, some it.dec,
              some it.tBranch, some it.eBranch]
          mkExpectedTypeHint p (← mkEq fn res)
        return some ({ expr := res, proof? := some pf }, isData)
    let allowStruct (e : Expr) : MetaM Bool := do
      if e.isAppOfArity ``ite 5 || e.isLet then return true
      if isData && (e.isAppOfArity `Cslib.WordRAM.Data.write 4 ||
          e.isAppOfArity `Cslib.WordRAM.Data.set 4 ||
          (projName == `Cslib.WordRAM.Data.mem &&
            e.isAppOfArity `Cslib.WordRAM.Data.havoc 6)) then
        return true
      if let .const n _ := e.getAppFn then
        if cfg.unfoldDefs.contains n then return true
      return (← projectCore? e info.i).isSome
    if let some rd ← unwrapHead? cfg d allowStruct then
      return ← runSilentProbe? (α := Simp.Result × Bool) do
        let nextFn := mkApp projFn rd.expr
        let pf? ← rd.proof?.mapM fun p => withDefault do
          mkExpectedTypeHint (← mkCongrArg projFn p) (← mkEq fn nextFn)
        return some ({ expr := nextFn, proof? := pf? }, false)
  return none

/-- Unfold one head step of `fn` if `fn` is a local `let`-bound `fvar`, a constant in
`cfg.unfoldDefs`, or matches `cfg.eqRewrites`. -/
private def unfoldHeadMap? (cfg : Config) (fn : Expr) : MetaM (Option Simp.Result) :=
  unwrapHead? cfg fn fun e => do
    if e.isAppOfArity ``Function.update 6 || e.isAppOfArity ``ite 5 || e.isLet || e.isLambda then
      return true
    if let .const n _ := e.getAppFn then if cfg.unfoldDefs.contains n then return true
    if ← isStructProjApp e then return true
    return (← rewriteExpr? cfg e).isSome

/-- Reduce a plain `ite` when both branches match syntactically or the condition is provably
true/false, preserving `it.dec`. -/
private def reduceIte? (cfg : Config) (it : IteApp) : MetaM (Option Simp.Result) := do
  if it.tBranch == it.eBranch then
    let pf ← mkAppOptM ``ite_self #[some it.γ, some it.p, some it.dec, some it.tBranch]
    return some { expr := it.tBranch, proof? := some pf }
  if let some hp ← proveProp? cfg it.p then
    let pf ← mkAppOptM ``ite_eq_left
      #[some it.p, some it.dec, some hp, some it.γ, some it.tBranch, some it.eBranch]
    return some { expr := it.tBranch, proof? := some pf }
  if let some hnp ← proveProp? cfg (mkApp (mkConst ``Not) it.p) then
    let pf ← mkAppOptM ``ite_eq_right
      #[some it.p, some it.dec, some hnp, some it.γ, some it.tBranch, some it.eBranch]
    return some { expr := it.eBranch, proof? := some pf }
  return none

/-- Try a conditional proof `p → Q` by opening a local assumption `hp : p`. -/
private def proveUnderHyp? (p : Expr) (build : MetaM (Option Expr)) : MetaM (Option Expr) :=
  withLocalDeclD `hp p fun hp => do
    (← build).mapM fun pf => mkLambdaFVars #[hp] pf

/-- Build `(Function.update f a v) k = v` from `heq : k = a` using core `Function.update_self`. -/
private def mkUpdateEqProof (fn : Expr) (u : UpdateApp) (k heq : Expr) : MetaM Expr := do
  let pSelf ← mkAppOptM ``Function.update_self
    #[some u.α, some u.motive, some u.inst, some u.a, some u.v, some u.f]
  if u.a == k then return pSelf
  mkEqTrans (← mkCongrArg fn heq) pSelf

/-- Peel under a `let`/`have` binder `let x := val; ...`, preserving sharing if `x` still occurs
in the simplified result and attaching a proof whose syntactic type matches `orig`. -/
private def peelUnderLet (orig : Expr) (n : Name) (ty val : Expr)
    (peelBody : Expr → MetaM (Option Simp.Result)) : MetaM (Option Simp.Result) :=
  withLetDecl n ty val (nondep := false) fun x => do
    let some r ← peelBody x | return none
    let e' := r.expr
    let finalE := if e'.containsFVar x.fvarId! then .letE n ty val (e'.abstract #[x]) false else e'
    let rawPf ← r.proof?.getDM (mkEqRefl e')
    let pf ← mkExpectedTypeHint (.letE n ty val (rawPf.abstract #[x]) false) (← mkEq orig finalE)
    return some { expr := finalE, proof? := some pf }

/-- Peel a direct `Function.update f a v k` application and continue peeling `f k` on
disequality. -/
private def peelDirectUpdate (cfg : Config) (fn k : Expr) (u : UpdateApp)
    (continuePeel : Expr → Simp.Result → MetaM (Option Simp.Result)) :
    MetaM (Option Simp.Result) := do
  if u.a == k then
    let pf ← mkUpdateEqProof fn u k (← mkEqRefl k)
    return some { expr := u.v, proof? := some pf }
  if let some hne ← proveNe? cfg u.α k u.a then
    let pf ← mkAppOptM ``Function.update_of_ne
      #[some u.α, some u.motive, some u.inst, some k, some u.a, some hne, some u.v, some u.f]
    return ← continuePeel u.f { expr := mkApp u.f k, proof? := some pf }
  if let some heq ← proveEq? cfg u.α k u.a then
    let pf ← mkUpdateEqProof fn u k heq
    return some { expr := u.v, proof? := some pf }
  return none

/-- Reduce a projection inside the `then` or `else` branch of `(if p then t else e) k`. -/
private def peelIteBranchProj (cfg : Config) (fn k : Expr) (it : IteApp) (inThen : Bool)
    (peelNext : Expr → MetaM (Option Simp.Result)) : MetaM (Option Simp.Result) := do
  let brExpr := if inThen then it.tBranch else it.eBranch
  let some (pr, isDataProj) ← reduceProj? cfg brExpr | return none
  let mkIte (br : Expr) := if inThen then
    mkApp5 fn.getAppFn it.γ it.p it.dec br it.eBranch
  else
    mkApp5 fn.getAppFn it.γ it.p it.dec it.tBranch br
  let pf? ← pr.proof?.mapM fun p => do
    let lam ← withLocalDeclD `br it.γ fun br => mkLambdaFVars #[br] (mkIte br)
    mkCongrFun (← mkCongrArg lam p) k
  let fn' := mkIte pr.expr
  let step : Simp.Result := { expr := mkApp fn' k, proof? := pf? }
  match ← peelNext fn' with
  | some r₂ => return some (← step.mkEqTrans r₂)
  | none => return if isDataProj then some step else none

/-- Collapse `Function.update` inside the `then` or `else` branch of `(if p then t else e) k`
without splitting on `it.p`. -/
private def peelIteBranchUpdate (cfg : Config) (fn k : Expr) (it : IteApp) (inThen : Bool)
    (continuePeel : Expr → Simp.Result → MetaM (Option Simp.Result)) :
    MetaM (Option Simp.Result) := do
  let (hyp, br, other) := if inThen then (it.p, it.tBranch, it.eBranch)
    else (mkApp (mkConst ``Not) it.p, it.eBranch, it.tBranch)
  let some u := matchNondepUpdate? br | return none
  let (t', e') := if inThen then (u.f, other) else (other, u.f)
  if let some hfun ← proveUnderHyp? hyp (proveNe? cfg u.α k u.a) then
    if u.f == other then
      let thm := if inThen then ``UpdateSimp.ite_update_of_ne
        else ``UpdateSimp.ite_update_else_same_of_ne
      let pf ← mkAppOptM thm #[some u.α, some u.β, some u.inst, some it.p, some it.dec,
        some u.f, some u.a, some u.v, some k, some hfun]
      return ← continuePeel u.f { expr := mkApp u.f k, proof? := some pf }
    let thm := if inThen then ``UpdateSimp.ite_update_then_of_ne
      else ``UpdateSimp.ite_update_else_of_ne
    let pf ← mkAppOptM thm #[some u.α, some u.β, some u.inst, some it.p, some it.dec,
      some t', some e', some u.a, some u.v, some k, some hfun]
    let fn' := mkApp5 fn.getAppFn it.γ it.p it.dec t' e'
    return ← continuePeel fn' { expr := mkApp fn' k, proof? := some pf }
  if let some hfun ← proveUnderHyp? hyp (proveEq? cfg u.α k u.a) then
    let thm := if inThen then ``UpdateSimp.ite_update_then_of_eq
      else ``UpdateSimp.ite_update_else_of_eq
    let pf ← mkAppOptM thm #[some u.α, some u.β, some u.inst, some it.p, some it.dec,
      some t', some e', some u.a, some u.v, some k, some hfun]
    let some (_, _, rhs) := (← inferType pf).eq? | return none
    return some { expr := rhs, proof? := some pf }
  return none

/-- Try a single peeling step on `(fn k)`, preserving local `let` structure to avoid exponential
term duplication on chains like `let gm₁ := if ...; let gm₂ := if ...; ...`. -/
private partial def peelApplied (cfg : Config) (fn k : Expr) (fuel : Nat) :
    MetaM (Option Simp.Result) := do
  if fuel == 0 then return none
  let fn := fn.cleanupAnnotations
  -- 1. Head `let`: `((let x := val; body) k)` is defeq to `let x := val; (body k)`.
  if let .letE n ty val body _ := fn then
    return ← peelUnderLet (mkApp fn k) n ty val fun x =>
      peelApplied cfg (body.instantiate1 x) k (fuel - 1)
  -- 2. Head `lambda`: `((fun x => body) k)` beta-reduces cleanly (peeling nested `let`s too).
  if let .lam _ _ body _ := fn then
    let reduced := body.instantiate1 k
    let rec peelReduced (e : Expr) (f : Nat) : MetaM (Option Simp.Result) := do
      if f == 0 then return none
      match e with
      | .app fn' k' => peelApplied cfg fn' k' (f - 1)
      | .letE n ty val b _ =>
        peelUnderLet e n ty val fun x => peelReduced (b.instantiate1 x) (f - 1)
      | _ => return none
    match ← peelReduced reduced fuel with
    | some r => return some r
    | none => return some { expr := reduced, proof? := none }
  -- 3. `Data.mem`/`Data.regs` and general structure projections (constructors, `ite`, `let`s).
  if let some (pr, isDataProj) ← reduceProj? cfg fn then
    let stepRes ← pr.addExtraArgs #[k]
    match ← peelApplied cfg pr.expr k (fuel - 1) with
    | some r₂ => return some (← stepRes.mkEqTrans r₂)
    | none => if isDataProj then return some stepRes else return none
  let continuePeel (fn' : Expr) (step : Simp.Result) : MetaM (Option Simp.Result) := do
    match ← peelApplied cfg fn' k (fuel - 1) with
    | some r₂ => return some (← step.mkEqTrans r₂)
    | none => return some step
  -- 4. Direct `Function.update f a v k`.
  if let some u := matchNondepUpdate? fn then
    return ← peelDirectUpdate cfg fn k u continuePeel
  -- 5. Conditional `(if p then t else e) k`.
  if let some it := matchIte? fn then
    if let some r ← reduceIte? cfg it then
      return ← continuePeel r.expr (← r.addExtraArgs #[k])
    let peelNext (fn' : Expr) := peelApplied cfg fn' k (fuel - 1)
    if let some r ← peelIteBranchProj cfg fn k it true peelNext then return some r
    if let some r ← peelIteBranchProj cfg fn k it false peelNext then return some r
    if let some r ← peelIteBranchUpdate cfg fn k it true continuePeel then return some r
    if let some r ← peelIteBranchUpdate cfg fn k it false continuePeel then return some r
    return none
  -- 6. Single-step unfold of a `let`-bound `fvar` / user-named `def`, or `eqRewrites` rewrite.
  if let some pr ← unfoldHeadMap? cfg fn then
    let stepRes ← pr.addExtraArgs #[k]
    match ← peelApplied cfg pr.expr k (fuel - 1) with
    | some r => return some (← stepRes.mkEqTrans r)
    | none => return none
  return none

/-- Single `Simp.pre` step invoked inside `update_simp`. -/
private def simpPreStep (cfg : Config) (e : Expr) : SimpM Simp.Step := do
  if let .app fn k := e then
    if let some r ← peelApplied cfg fn k maxPeelSteps then return .visit r
    if let some (r, true) ← reduceProj? cfg e then return .visit r
    -- Lean's default congruence skips the index argument of `Function.update` because its
    -- declared codomain `(fun _ => β) a` has an unreduced beta-redex mentioning `a`. When `fn`
    -- has non-dependent codomain after `headBeta`, simplify `k` first and then peel `fn k'`.
    if k.isApp then
      if let .forallE _ α β _ ← whnfD (← inferType fn) then
        let β' := β.headBeta
        if !β'.hasLooseBVars then
          let kr ← Simp.simp k
          if kr.expr != k then
            let pf₁ ← mkAppOptM ``congrArg
              #[some α, some β', some k, some kr.expr, some fn, some (← kr.getProof)]
            let step₁ : Simp.Result := { expr := mkApp fn kr.expr, proof? := some pf₁ }
            match ← peelApplied cfg fn kr.expr maxPeelSteps with
            | some r₂ => return .visit (← step₁.mkEqTrans r₂)
            | none => return .visit step₁
  if cfg.reduceIteVals then
    if let some it := matchIte? e then
      if let some r ← reduceIte? cfg it then return .visit r
  return .continue

/-- Under non-contextual memoizing `simp`, clear binder-local hypotheses not referenced by `e`
so `Simp.State.cache` cannot capture an escaping `dite`/`∀` fvar (`+contextual` isolates cache). -/
private def withSimpSafeLCtx {α : Type} (e : Expr) (k : MetaM α) : SimpM α := do
  let ctx ← Simp.getContext
  if !ctx.config.memoize || ctx.config.contextual then return ← k
  let lctx ← getLCtx
  if lctx.numIndices ≤ ctx.lctxInitIndices then return ← k
  let mut toClear : Array FVarId := #[]
  for d in lctx do
    if d.index ≥ ctx.lctxInitIndices then toClear := toClear.push d.fvarId
  if toClear.isEmpty then return ← k
  let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq e e)
  (← m.mvarId!.tryClearMany toClear).withContext k

/-- Reduce a single `Function.update f a v k` expression as a `simp` procedure. -/
def reduceUpdateStep : Simp.Simproc := fun e => do
  let .app fn k := e | return .continue
  let some r ← withSimpSafeLCtx e (peelApplied { reduceIteVals := false } fn k maxPeelSteps)
    | return .continue
  return .visit r

/-- Run `update_simp` over a single proposition `e`, returning the `Simp.Result`. -/
def simpProp (cfg : Config) (e : Expr) : MetaM Simp.Result := do
  let ctx ← Simp.mkContext
    (config := { zeta := false, beta := true, eta := false, decide := false })
  let methods : Simp.Methods := { pre := simpPreStep cfg, wellBehavedDischarge := false }
  return (← Simp.main e ctx (methods := methods)).1

end Cslib.Tactic.UpdateSimp

end
