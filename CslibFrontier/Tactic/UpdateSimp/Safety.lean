/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Tactic.StrideOmega

/-!
# Safety guards, ground-power bounds, and proposition provers for `update_simp`

Provides the speculative-proving and safety infrastructure behind `update_simp`: `Config`,
leading-`let` equality splitting (`splitLetEq?`), silent probe isolation (`runSilentProbe?`),
oversized power/shift detection (`hasHugePowOrShift`) preventing Lean crashes during `decide`,
`isDefEq`, or `omega`, exact/reducible hypothesis matching (`findExactProof?`), `Fin.ne_of_val_ne`
reduction (`tryFinValNe?`), and `proveProp?`.

## Main definitions

* `Cslib.Tactic.UpdateSimp.Config`: configuration for an `update_simp` traversal.
* `Cslib.Tactic.UpdateSimp.hasHugePowOrShift`: detect ground powers or shifts exceeding Lean's
  safe evaluation threshold (`256`).
* `Cslib.Tactic.UpdateSimp.proveProp?`: silent prover combining `decide`, exact/reducible lookup,
  `StrideOmega.prove?`, and `Fin.ne_of_val_ne`.
-/

public meta section

namespace Cslib.Tactic.UpdateSimp

open Lean Meta
open Cslib.Tactic.WramOmega (isNumberType)

/-- Configuration for a single `update_simp` traversal. -/
structure Config where
  /-- Constants unfolded on sight at the head of an applied function or `ite`. -/
  unfoldDefs : NameSet := {}
  /-- Non-arithmetic function/structure equality proofs (`h : y.mem = ...`,
  `step_mem : ∀ x, (stepData x).mem = ...`, `hs : s' = ⟨...⟩`) used to rewrite heads. -/
  eqRewrites : Array (Expr ⊕ Name) := #[]
  /-- Extra arithmetic hint terms passed to `StrideOmega.prove?`. -/
  extraHints : Array Expr := #[]
  /-- Per-check internal heartbeat cap (`1000` per option unit) for arithmetic probes. -/
  heartbeatCap : Nat := 15_000_000
  /-- Also reduce plain `if p then x else y` values when `p` or `¬p` is provable. -/
  reduceIteVals : Bool := true

/-- Split leading `let` binders `let x₁ := v₁; ...; lhs = rhs` into `(α, lhs', rhs')`,
substituting the `let` values into `α` and `lhs` while preserving `let` sharing around `rhs`. -/
def splitLetEq? (e : Expr) : Option (Expr × Expr × Expr) := Id.run do
  let mut cur := e.consumeMData
  let mut lets : Array (Name × Expr × Expr) := #[]
  while cur.isLet do
    lets := lets.push (cur.letName!, cur.letType!, cur.letValue!)
    cur := cur.letBody!.consumeMData
  let some (α, lhs, rhs) := cur.eq? | return none
  if lets.isEmpty then return some (α, lhs, rhs)
  let rhsWrapped := lets.foldr (fun (n, ty, val) acc => .letE n ty val acc false) rhs
  if !α.hasLooseBVars && !lhs.hasLooseBVars then return some (α, lhs, rhsWrapped)
  let vals := lets.foldl (init := #[]) fun acc (_, _, val) => acc.push (val.instantiateRev acc)
  return some (α.instantiateRev vals, lhs.instantiateRev vals, rhsWrapped)

/-- Check whether `ty` is a function or structure equality (possibly universally quantified). -/
def isMapOrStructEqType (ty : Expr) : MetaM Bool := do
  forallTelescopeReducing (← instantiateMVars ty) fun _ body => do
    let some (α, _, _) := splitLetEq? (← instantiateMVars body) | return false
    let α ← whnf α
    if isNumberType α then return false
    if α.isForall then return true
    let env ← getEnv
    return match α.getAppFn with | .const n _ => isStructure env n | _ => false

/-- Run a speculative probe silently, restoring both `Meta` state and `Core.State.messages` if it
returns `none`, throws, or emits any error or warning. -/
def runSilentProbe? {α : Type} (act : MetaM (Option α)) : MetaM (Option α) := do
  let saved ← saveState
  let savedMsgs ← Core.getMessageLog
  Core.resetMessageLog
  let restore : MetaM (Option α) := do Core.setMessageLog savedMsgs; saved.restore; return none
  tryCatchRuntimeEx (do
    let res? ← act
    let newMsgs ← Core.getMessageLog
    if res?.isNone || newMsgs.hasErrors || newMsgs.toList.any (·.severity == .warning) then
      restore
    else
      Core.setMessageLog (savedMsgs ++ newMsgs)
      return res?) (fun _ => restore)

/-- Extract `(isShift, base, exp)` from `HPow`/`Nat.pow`/`Int.pow`/`HShiftLeft`/`Nat.shiftLeft`/
`Int.shiftLeft` applications. -/
private def powOrShiftArgs? (e : Expr) : Option (Bool × Expr × Expr) :=
  match e.getAppFn, e.getAppArgs with
  | .const ``HPow.hPow _, #[_, _, _, _, b, k]
  | .const ``Nat.pow _, #[b, k] | .const ``Int.pow _, #[b, k] => some (false, b, k)
  | .const ``HShiftLeft.hShiftLeft _, #[_, _, _, _, b, k]
  | .const ``Nat.shiftLeft _, #[b, k] | .const ``Int.shiftLeft _, #[b, k] => some (true, b, k)
  | _, _ => none

/-- Approximate `(min val 257, min ceilLog2 257)` for ground-through-`let` integer/nat expressions
(`257` marks values or bit-widths exceeding Lean's `256` exponentiation threshold). -/
private partial def natBoundGo (memo : IO.Ref (Std.HashMap Expr (Option (Nat × Nat))))
    (e : Expr) (fuel : Nat) : MetaM (Option (Nat × Nat)) := do
  if fuel == 0 then return none
  let e := e.consumeMData
  if let some r := (← memo.get)[e]? then return r
  let ofNat (n : Nat) : Nat × Nat :=
    (min n 257, if n ≤ 1 then 0 else min ((n - 1).log2 + 1) 257)
  let go (x : Expr) := natBoundGo memo x (fuel - 1)
  let bin (op fb : Nat → Nat → Nat) (a b : Expr) : MetaM (Option (Nat × Nat)) := do
    let (some (v1, b1), some (v2, b2)) := (← go a, ← go b) | return none
    return some (if v1 < 257 && v2 < 257 then ofNat (op v1 v2) else (257, min (fb b1 b2) 257))
  let compute : MetaM (Option (Nat × Nat)) := do
    if let some n := e.nat? then return some (ofNat n)
    if e.isAppOfArity ``OfNat.ofNat 3 then
      if let some n := e.getAppArgs[1]!.rawNatLit? then return some (ofNat n)
    if let .fvar fid := e then return ← (← fid.getValue?).bindM go
    if let .letE n ty val body _ := e then
      return ← withLetDecl n ty val (nondep := false) fun x => go (body.instantiate1 x)
    if e.isAppOfArity ``Nat.succ 1 then
      let some (v, b) ← go e.appArg! | return none
      return some (if v < 257 then ofNat (v + 1) else (257, min (b + 1) 257))
    if e.isAppOfArity ``Neg.neg 3 || e.isAppOfArity ``Int.ofNat 1 ||
        e.isAppOfArity ``Int.negOfNat 1 then return ← go e.appArg!
    if let some (isShift, base, exp) := powOrShiftArgs? e then
      let some (ve, _) ← go exp | return none
      if ve > 256 then return some (257, 257)
      let some (vb, bb) ← go base | return none
      if !isShift && ve == 0 then return some (1, 0)
      if (isShift && vb == 0) || (!isShift && vb ≤ 1) then return some (vb, 0)
      let bits := if isShift then bb + ve else bb * ve
      if bits > 256 then return some (257, 257)
      return some (if bits ≤ 8 then ofNat (if isShift then vb <<< ve else vb ^ ve) else (257, bits))
    match e.getAppFn, e.getAppArgs with
    | .const ``HAdd.hAdd _, #[_, _, _, _, a, b] | .const ``Nat.add _, #[a, b]
    | .const ``Int.add _, #[a, b] | .const ``Int.sub _, #[a, b] => bin (· + ·) (max · · + 1) a b
    | .const ``HSub.hSub _, #[α, _, _, _, a, b] =>
      bin (if α.isConstOf ``Int then (· + ·) else (· - ·)) (max · · + 1) a b
    | .const ``Nat.sub _, #[a, b] => bin (· - ·) (max · · + 1) a b
    | .const ``HMul.hMul _, #[_, _, _, _, a, b] | .const ``Nat.mul _, #[a, b]
    | .const ``Int.mul _, #[a, b] => bin (· * ·) (· + ·) a b
    | _, _ => return none
  let res ← compute
  memo.modify (·.insert e res)
  return res

/-- True when `e` references a non-`let` free variable (after chasing local `let` values). -/
private partial def hasFreeNonLetFVarGo (seen : IO.Ref ExprSet) (cur : Expr) : MetaM Bool := do
  if !cur.hasFVar || (← seen.get).contains cur then return false
  seen.modify (·.insert cur)
  let go := hasFreeNonLetFVarGo seen
  match cur with
  | .fvar fid => if let some v ← fid.getValue? then go v else return true
  | .app f a | .lam _ f a _ | .forallE _ f a _ => return (← go f) || (← go a)
  | .letE _ t v b _ => return (← go t) || (← go v) || (← go b)
  | .mdata _ b | .proj _ _ b => go b
  | _ => return false

/-- Guard `decide`, `StrideOmega.prove?`, `isDefEq`, and `rfl` against huge single-level, nested,
or `let`-bound powers/shifts whose evaluation stalls, warns, or crashes Lean. -/
private partial def hasHugePowOrShiftGo (unfoldDefs : NameSet) (seen : IO.Ref ExprSet)
    (memo : IO.Ref (Std.HashMap Expr (Option (Nat × Nat)))) (cur : Expr) : MetaM Bool := do
  if (← seen.get).contains cur then return false
  seen.modify (·.insert cur)
  let go := hasHugePowOrShiftGo unfoldDefs seen memo
  if let some (_, _, exp) := powOrShiftArgs? cur then
    match ← natBoundGo memo exp 64 with
    | some (ve, _) => if ve > 256 then return true
    | none => if !(← hasFreeNonLetFVarGo (← IO.mkRef {}) exp) then return true
    if let some (_, bits) ← natBoundGo memo cur 64 then
      if bits > 256 then return true
  if let .const name us := cur.getAppFn then
    if unfoldDefs.contains name && !(← isRecursiveDefinition name) then
      let info ← getConstInfo name
      if info.hasValue && info.levelParams.length == us.length then
        if ← go ((← instantiateValueLevelParams info us).betaRev cur.getAppRevArgs false) then
          return true
  match cur with
  | .fvar fid => if let some v ← fid.getValue? then go v else return false
  | .app f a => return (← go f) || (← go a)
  | .lam n t b bi | .forallE n t b bi =>
    if ← go t then return true
    if !b.hasLooseBVars then go b else withLocalDecl n bi t fun x => go (b.instantiate1 x)
  | .letE n t v b _ =>
    if (← go t) || (← go v) then return true
    if !b.hasLooseBVars then go b
    else withLetDecl n t v (nondep := false) fun x => go (b.instantiate1 x)
  | .mdata _ b | .proj _ _ b => go b
  | _ => return false

/-- Check whether `e` contains any oversized ground power/shift exceeding Lean's safe threshold. -/
def hasHugePowOrShift (unfoldDefs : NameSet) (e : Expr) : MetaM Bool := do
  hasHugePowOrShiftGo unfoldDefs (← IO.mkRef {}) (← IO.mkRef {}) e

/-- Match a `(pf, ty)` candidate against `prop` (including symmetric `Eq`/`Ne`, `¬ (a = b)` /
`a = b → False` ↔ `a ≠ b`, quantified hints, and reducible `isDefEq` inside a fresh metavariable
depth), rejecting proofs with unassigned expression or universe level metavariables. -/
private def matchExactCandidate? (unfoldDefs : NameSet) (pf ty prop : Expr) (tryDefEq : Bool)
    (allowQuant : Bool := false) : MetaM (Option Expr) := do
  let checkPf (e : Expr) : MetaM (Option Expr) := do
    let e ← instantiateMVars e
    if e.hasMVar || e.hasLevelMVar then return none else return some e
  let normNe (e : Expr) : MetaM Expr := do
    let e := if e.isForall && !e.bindingBody!.hasLooseBVars && e.bindingBody!.isConstOf ``False
      then mkApp (mkConst ``Not) e.bindingDomain! else e
    if e.isAppOfArity ``Not 1 && e.appArg!.isAppOfArity ``Eq 3 then
      let a := e.appArg!.getAppArgs
      return ← mkAppOptM ``Ne #[some a[0]!, some a[1]!, some a[2]!]
    return e
  let ty ← normNe ty
  let prop' ← normNe prop
  if ty == prop' then return ← checkPf pf
  if prop'.isAppOfArity ``Eq 3 then
    let a := prop'.getAppArgs
    if ty == mkApp3 prop'.getAppFn a[0]! a[2]! a[1]! then return ← checkPf (← mkEqSymm pf)
  if prop'.isAppOfArity ``Ne 3 then
    let a := prop'.getAppArgs
    if ty == mkApp3 prop'.getAppFn a[0]! a[2]! a[1]! then
      return ← checkPf (← mkAppM ``Ne.symm #[pf])
  if !tryDefEq || prop'.hasMVar || ty.hasMVar ||
      (← hasHugePowOrShift unfoldDefs prop') || (← hasHugePowOrShift unfoldDefs ty) then
    return none
  runSilentProbe? <| withNewMCtxDepth do
    let (mvars, _, body) ← if allowQuant && ty.isForall && !ty.isAppOfArity ``Not 1 then
      forallMetaTelescopeReducing ty else pure (#[], #[], ty)
    let body ← normNe body
    let mkPf := do
      unless ← mvars.allM fun m => return (← m.mvarId!.isAssigned) do return none
      checkPf (mkAppN pf mvars)
    if ← withReducible <| isDefEq body prop' then
      if let some pf' ← mkPf then return some (← mkExpectedTypeHint pf' prop)
    if prop'.isAppOfArity ``Ne 3 then
      let a := prop'.getAppArgs
      if ← withReducible <| isDefEq body (mkApp3 prop'.getAppFn a[0]! a[2]! a[1]!) then
        if let some pf' ← mkPf then
          return some (← mkExpectedTypeHint (← mkAppM ``Ne.symm #[pf']) prop)
    return none

/-- Look up a proof of `prop` in `cfg.extraHints` or the local context (including symmetric
equality/disequality, `¬ (a = b)` / `a = b → False` ↔ `a ≠ b`, and quantified/reducible extra
hints). -/
def findExactProof? (cfg : Config) (prop : Expr) : MetaM (Option Expr) := do
  let prop ← instantiateMVars prop
  for h in cfg.extraHints do
    let ty ← instantiateMVars (← inferType h)
    if let some pf ← matchExactCandidate? cfg.unfoldDefs h ty prop true true then return some pf
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if let some pf ← matchExactCandidate? cfg.unfoldDefs d.toExpr ty prop false then return some pf
  return none

/-- Try to decide a ground proposition via `decide`, verifying that `decide prop` reduces to
`true` under default transparency inside a fresh metavariable depth and tight heartbeat cap so
false propositions, huge powers, non-reducing instances, and outer mvars are never affected. -/
private def tryDecide? (unfoldDefs : NameSet) (prop : Expr) : MetaM (Option Expr) := do
  if prop.hasFVar || prop.hasMVar || prop.hasLevelMVar || (← hasHugePowOrShift unfoldDefs prop) then
    return none
  runSilentProbe? <| withCurrHeartbeats <|
    withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 2_000_000 }) <|
      withNewMCtxDepth do
        let dec ← mkDecide prop
        unless dec.isAppOfArity ``decide 2 && (← withDefault <| whnf dec).isConstOf ``Bool.true do
          return none
        let rflTrue ← mkAppOptM ``Eq.refl #[some (mkConst ``Bool), some (mkConst ``Bool.true)]
        let eqPf ← mkExpectedTypeHint rflTrue (← mkEq dec (mkConst ``Bool.true))
        let pf ← instantiateMVars (mkApp3 (mkConst ``of_decide_eq_true) prop dec.appArg! eqPf)
        return if pf.hasMVar || pf.hasLevelMVar then none else some pf

/-- Invoke `StrideOmega.prove?` after stripping huge powers/shifts from `prop`, `cfg.extraHints`,
and the local context so `Omega` cannot crash on oversized ground `Nat.pow`/`Nat.shiftLeft`. -/
private def proveStrideOmegaSafe? (cfg : Config) (prop : Expr) : MetaM (Option Expr) := do
  let memo ← IO.mkRef {}
  let huge e := do hasHugePowOrShiftGo cfg.unfoldDefs (← IO.mkRef {}) memo e
  if ← huge prop then return none
  let safeHints ← cfg.extraHints.filterM fun h =>
    return !(← huge (← instantiateMVars (← inferType h)))
  let mut bad : Array FVarId := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let badVal ← match d.value? with | some v => huge (← instantiateMVars v) | none => pure false
    if (← huge (← instantiateMVars d.type)) || badVal then bad := bad.push d.fvarId
  runSilentProbe? do
    let call := Cslib.Tactic.StrideOmega.prove? prop cfg.unfoldDefs safeHints cfg.heartbeatCap
    if bad.isEmpty then call
    else
      let m' ← (← mkFreshExprSyntheticOpaqueMVar prop).mvarId!.tryClearMany bad
      m'.withContext do if bad.any (← getLCtx).contains then return none else call

/-- Reduce `e.val` for `e : Fin n` structurally through `cfg.unfoldDefs`, `Fin.castAdd`, `Fin.mk`,
and `Fin n` numerals (`k % n`) so `StrideOmega` sees plain `ℕ` atoms (keeping `Fin.val x`). -/
private def finValExpr (cfg : Config) (n e : Expr) : MetaM Expr := do
  let mut cur := e
  let mut curN := n
  for _ in [:8] do
    if cur.isAppOfArity ``Fin.mk 3 then return cur.getAppArgs[1]!
    if let some k := cur.nat? then return ← mkAppM ``HMod.hMod #[mkNatLit k, curN]
    if cur.isAppOfArity ``Fin.castAdd 3 then
      curN := cur.getAppArgs[0]!; cur := cur.appArg!; continue
    if let .const name us := cur.getAppFn then
      if cfg.unfoldDefs.contains name then
        let info ← getConstInfo name
        if info.hasValue && info.levelParams.length == us.length then
          cur := (← instantiateValueLevelParams info us).betaRev cur.getAppRevArgs false
          continue
    break
  mkAppM ``Fin.val #[cur]

/-- Prove `a ≠ b` on `Fin n` via `Fin.ne_of_val_ne` when reducing `.val` through `Fin.mk`,
`Fin.castAdd`, `Fin n` numerals, or `cfg.unfoldDefs` exposes an underlying `ℕ` disequality. -/
private def tryFinValNe? (cfg : Config) (n a b : Expr) : MetaM (Option Expr) := do
  if a.hasMVar || b.hasMVar || n.hasMVar then return none
  runSilentProbe? <| withNewMCtxDepth do
    let finAVal ← mkAppM ``Fin.val #[a]
    let finBVal ← mkAppM ``Fin.val #[b]
    let aVal ← finValExpr cfg n a
    let bVal ← finValExpr cfg n b
    if aVal == finAVal && bVal == finBVal then return none
    let valNe ← mkAppM ``Ne #[aVal, bVal]
    let expectedValNe ← mkAppM ``Ne #[finAVal, finBVal]
    let some hVal ← proveStrideOmegaSafe? cfg valNe | return none
    unless ← withDefault <| isDefEq valNe expectedValNe do return none
    let hVal ← instantiateMVars (← mkExpectedTypeHint hVal expectedValNe)
    if hVal.hasMVar || hVal.hasLevelMVar then return none
    return some (← mkAppOptM ``Fin.ne_of_val_ne #[none, some a, some b, some hVal])

/-- Silently attempt to prove an arithmetic/boolean proposition `prop` using `decide`, exact lookup,
`StrideOmega.prove?`, or `Fin.ne_of_val_ne` value reduction. -/
def proveProp? (cfg : Config) (prop : Expr) : MetaM (Option Expr) := do
  let prop ← instantiateMVars prop
  if let some h ← tryDecide? cfg.unfoldDefs prop then return some h
  if let some h ← findExactProof? cfg prop then return some h
  if prop.isAppOfArity ``Eq 3 then
    let args := prop.getAppArgs
    if args[1]! == args[2]! then return some (← mkEqRefl args[1]!)
    if args[0]!.isConstOf ``Nat then
      if let (some m, some n) := (args[1]!.nat?, args[2]!.nat?) then
        if m == n then return some (← mkEqRefl args[1]!) else return none
  if prop.isAppOfArity ``Ne 3 then
    let args := prop.getAppArgs
    if args[1]! == args[2]! then return none
    if args[0]!.isConstOf ``Nat then
      if let (some m, some n) := (args[1]!.nat?, args[2]!.nat?) then
        if m == n then return none
  if let some h ← proveStrideOmegaSafe? cfg prop then return some h
  if prop.isAppOfArity ``Ne 3 then
    let args := prop.getAppArgs
    let ty ← whnfR args[0]!
    if ty.isAppOfArity ``Fin 1 then
      if let some h ← tryFinValNe? cfg ty.appArg! args[1]! args[2]! then return some h
  return none

/-- Try proving `k ≠ a` via exact/reducible-defeq lookup, `decide`, or `StrideOmega.prove?`
(for arithmetic types). -/
def proveNe? (cfg : Config) (α k a : Expr) : MetaM (Option Expr) := do
  if k == a then return none
  let neProp ← mkAppOptM ``Ne #[some α, some k, some a]
  if let some h ← findExactProof? cfg neProp then return some h
  if !isNumberType (← whnfR α) then return none
  proveProp? cfg neProp

/-- Try proving `k = a` via exact/reducible-defeq lookup, `decide`, or `StrideOmega.prove?`
(for arithmetic types). -/
def proveEq? (cfg : Config) (α k a : Expr) : MetaM (Option Expr) := do
  if k == a then return some (← mkEqRefl k)
  let eqProp ← mkEq k a
  if let some h ← findExactProof? cfg eqProp then return some h
  if !isNumberType (← whnfR α) then return none
  proveProp? cfg eqProp

end Cslib.Tactic.UpdateSimp

end
