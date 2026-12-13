/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public meta import CslibFrontier.Tactic.Fits.Core
public meta import CslibFrontier.Tactic.WramOmega.Arith
public meta import Lean.Elab.Tactic.Omega

/-!
# Stage-3 nonlinear product dominance and cleaned `grind` fallback for `fits`

When Stage 2 cannot close a word-size bound involving nonlinear `ℕ` products or small powers
(`^ 2`..`^ 4`), Stage 3 injects self-dominance, positive-factor projections, and pairwise
factor-list monotonicity facts (`∏ fᵢ ≤ ∏ gⱼ` with strict-stride tightening), and falls back to
a heartbeat-bounded `grind only` on the cleaned arithmetic context.

## Main definitions

* `Cslib.Tactic.Fits.mulDominanceFacts?`: generate Stage-3 `ℕ` product-dominance hypotheses when
  nonlinear arithmetic appears in the goal or arithmetic context.
* `Cslib.Tactic.Fits.tryCleanGrindOnly`: run a heartbeat-bounded `grind only` after clearing
  unrelated non-arithmetic hypotheses.
-/

public meta section

namespace Cslib.Tactic.Fits

open Lean Meta Elab Tactic
open Cslib.Tactic.WramOmega (natLit? natMulArgs?)

/-- Extract `(a, k)` from `a ^ k` on `ℕ` when `k` is a closed literal in `{2, 3, 4}` and `a` is
non-literal. -/
private def natPowLitArgs? (t : Expr) : Option (Expr × ℕ) :=
  let pair? := match_expr t with
    | HPow.hPow α β _ _ a k => if α.isConstOf ``Nat && β.isConstOf ``Nat then some (a, k) else none
    | Nat.pow a k => some (a, k)
    | _ => none
  match pair? with
  | some (a, k) =>
    if (natLit? a).isSome then none
    else match natLit? k with
      | some n => if 2 ≤ n && n ≤ 4 then some (a, n) else none
      | none => none
  | none => none

/-- Whether `e` contains a nonlinear `ℕ` product (`a * b` with two non-literal factors) or small
non-power-of-two power `a ^ k` (`2 ≤ k ≤ 4`). -/
private def hasNonlinearArith (e : Expr) : Bool :=
  (e.find? fun t =>
    if let some (a, b) := natMulArgs? t then (natLit? a).isNone && (natLit? b).isNone
    else (natPowLitArgs? t).isSome).isSome

/-- Flatten a `ℕ` product or small power into its non-literal factors (capped at 4). -/
private partial def flattenNatMul (t : Expr) : Array Expr :=
  go t #[]
where
  go (e : Expr) (acc : Array Expr) : Array Expr :=
    if acc.size ≥ 4 then acc
    else if (natLit? e).isSome then acc
    else if let some (a, b) := natMulArgs? e then go b (go a acc)
    else if let some (a, k) := natPowLitArgs? e then
      acc ++ Array.replicate (min k (4 - acc.size)) a
    else acc.push e

/-- Build a left-associated `ℕ` product expression `f₀ * f₁ * …` for a non-empty array `fs`. -/
private def mkNatProd (fs : Array Expr) : MetaM Expr :=
  fs.foldlM (start := 1) (init := fs[0]!) fun acc f => mkAppM ``HMul.hMul #[acc, f]

/-- Collect distinct non-literal factor arrays of `ℕ` products/powers occurring in `roots`.
When `includeConstMul` is true, also records `#[c, x]` for constant multiples `c * x` (`c ≥ 2`). -/
private def collectMulFactors (roots : Array Expr) (includeConstMul : Bool)
    (limit : ℕ := 16) : MetaM (Array (Array Expr)) := do
  let out ← IO.mkRef (#[] : Array (Array Expr))
  let push (fs : Array Expr) : MetaM Unit := do
    let cur ← out.get
    if cur.size < limit && !cur.contains fs then out.modify (·.push fs)
  for r in roots do
    forEachExpr r fun t => do
      if t.hasLooseBVars || (← out.get).size ≥ limit then return
      if (natMulArgs? t).isSome || (natPowLitArgs? t).isSome then
        let fs := flattenNatMul t
        if 2 ≤ fs.size then
          push fs
        else if includeConstMul then
          if let some (a, b) := natMulArgs? t then
            if (natLit? a).any (· ≥ 2) && (natLit? b).isNone then push #[a, b]
            else if (natLit? b).any (· ≥ 2) && (natLit? a).isNone then push #[b, a]
  out.get

/-- Match each factor in `fs` to a distinct factor in `gs` via `proveNatLe?`, trying exact syntactic
matches first to minimize `omega` queries. -/
private partial def matchFactors (startHb : ℕ) (linProofs : List Expr)
    (fs gs : Array Expr) : MetaM (Option (Array (Expr × Expr × Expr) × Array Expr)) :=
  go 0 (Array.replicate gs.size false) #[]
where
  go (idx : ℕ) (used : Array Bool) (acc : Array (Expr × Expr × Expr)) :
      MetaM (Option (Array (Expr × Expr × Expr) × Array Expr)) := do
    if idx ≥ fs.size then
      let mut rest : Array Expr := #[]
      for j in [:gs.size] do
        if !used[j]! then rest := rest.push gs[j]!
      return some (acc, rest)
    unless ← underBudget startHb do return none
    let f := fs[idx]!
    for j in [:gs.size] do
      if !used[j]! && f == gs[j]! then
        let h := mkApp (mkConst ``Nat.le_refl) f
        if let some r ← go (idx + 1) (used.set! j true) (acc.push (f, gs[j]!, h)) then
          return some r
    for j in [:gs.size] do
      if !used[j]! && f != gs[j]! then
        if let some h ← proveNatLe? startHb linProofs f gs[j]! then
          if let some r ← go (idx + 1) (used.set! j true) (acc.push (f, gs[j]!, h)) then
            return some r
    return none

/-- Chain `acc : lhs ≤ curRhs` with `Nat.le_mul_of_pos_right` for each `(u, hu : 1 ≤ u)`. -/
private def chainPosMul (acc curRhs : Expr) (factors : Array (Expr × Expr)) : MetaM Expr :=
  (·.1) <$> factors.foldlM (init := (acc, curRhs)) fun (prf, rhs) (u, hu) => do
    let prf' ← mkAppM ``Nat.le_trans #[prf, ← mkAppM ``Nat.le_mul_of_pos_right #[rhs, hu]]
    return (prf', ← mkAppM ``HMul.hMul #[rhs, u])

/-- Build a proof of `∏ lhs ≤ ∏ rhs` from factorwise `≤` proofs and positivity proofs for any
unmatched RHS factors. -/
private def mkMatchedProdLe (matched : Array (Expr × Expr × Expr))
    (unmatched : Array (Expr × Expr)) : MetaM Expr := do
  let acc ← matched.foldlM (start := 1) (init := matched[0]!.2.2) fun acc m =>
    mkAppM ``Nat.mul_le_mul #[acc, m.2.2]
  if unmatched.isEmpty then return acc
  chainPosMul acc (← mkNatProd (matched.map (·.2.1))) unmatched

/-- Stage 3 heartbeat cap (in thousands) for `grind only` on the cleaned arithmetic context. -/
private def stage3GrindBudget : ℕ := 40000

/-- Add self-dominance (`Nat.le_mul_self`) and positive-factor projections for hypothesis
products. -/
private def addHypMulFacts (startHb : ℕ) (pool : IO.Ref FactPool)
    (hypFactors : Array (Array Expr)) (linList : List Expr) : MetaM Unit := do
  for gs in hypFactors do
    if (← pool.get).facts.size ≥ 48 then break
    unless ← underBudget startHb do break
    if gs.size == 2 && gs[0]! == gs[1]! then
      try pushFact pool (mkApp (mkConst ``Nat.le_mul_self) gs[0]!) catch _ => pure ()
    for i in [:gs.size] do
      let g := gs[i]!
      let prodRest ← mkNatProd (gs.eraseIdx! i)
      let binRight := i == 1 && gs.size == 2
      if let some h2 ← proveNatLe? startHb linList (mkNatLit 2) g then
        try
          let lem := if binRight then ``Nat.mul_le_mul_left else ``Nat.mul_le_mul_right
          pushFact pool (← mkAppM lem #[prodRest, h2])
        catch _ => pure ()
      else if let some h1 ← proveNatLe? startHb linList (mkNatLit 1) g then
        try
          let lem := if binRight then ``Nat.le_mul_of_pos_right else ``Nat.le_mul_of_pos_left
          pushFact pool (← mkAppM lem #[prodRest, h1])
        catch _ => pure ()
    if gs.size ≥ 3 then
      let posProofs ← gs.mapM fun g => proveNatLe? startHb linList (mkNatLit 1) g
      for i in [:gs.size] do
        let mut restPos : Array (Expr × Expr) := #[]
        let mut allPos := true
        for j in [:gs.size] do
          if j == i then continue
          let some hj := posProofs[j]! | allPos := false; break
          restPos := restPos.push (gs[j]!, hj)
        if allPos then
          try pushFact pool (← chainPosMul (mkApp (mkConst ``Nat.le_refl) gs[i]!) gs[i]! restPos)
          catch _ => pure ()

/-- Add pairwise factor-list monotonicity `∏ fs ≤ ∏ gs` with strict-stride upgrades. -/
private def addPairwiseMulBounds (startHb : ℕ) (pool : IO.Ref FactPool)
    (lhsFactors hypFactors : Array (Array Expr)) (linList : List Expr) : MetaM Unit := do
  for fs in lhsFactors do
    for gs in hypFactors do
      if (← pool.get).facts.size ≥ 48 then break
      unless ← underBudget startHb do break
      if fs.size > gs.size then continue
      let some (matched, rest) ← matchFactors startHb linList fs gs | continue
      unless matched.any (fun (f, g, _) => f != g) || !rest.isEmpty do continue
      let mut unmatchedProofs : Array (Expr × Expr) := #[]
      let mut ok := true
      for u in rest do
        let some hu ← proveNatLe? startHb linList (mkNatLit 1) u | ok := false; break
        unmatchedProofs := unmatchedProofs.push (u, hu)
      unless ok do continue
      try
        pushFact pool (← mkMatchedProdLe matched unmatchedProofs)
        -- Strict-stride upgrade: if some `fᵢ + 1 ≤ gᵢ`, emit `(fᵢ + 1) * … ≤ ∏ g` (and for
        -- binary products with `i = 0`, also `f₀ * f₁ + f₁ ≤ g₀ * g₁` directly for `omega`).
        if unmatchedProofs.isEmpty then
          for k in [:matched.size] do
            let (f, g, _) := matched[k]!
            if f == g then continue
            let fSucc ← natAdd2 f (mkNatLit 1)
            if let some hstrict ← proveNatLe? startHb linList fSucc g then
              let hup ← mkMatchedProdLe (matched.set! k (fSucc, g, hstrict)) #[]
              pushFact pool hup
              if matched.size == 2 && k == 0 then
                let eqAdd := mkApp2 (mkConst ``Nat.add_one_mul) f matched[1]!.1
                let hlin ← mkAppM ``Nat.le_trans
                  #[← mkAppM ``Nat.le_of_eq #[← mkAppM ``Eq.symm #[eqAdd]], hup]
                pushFact pool hlin
              break
      catch _ => pure ()

/-- Build Stage 3 `ℕ` product-dominance facts from `target` and the current arithmetic context, or
return `none` when no nonlinear arithmetic term appears in the goal or arithmetic context. -/
def mulDominanceFacts? (baseHyps domHyps : Array Hypothesis) (target : Expr) :
    MetaM (Option (Array Hypothesis)) := do
  let mut targetRoots : Array Expr := #[target]
  let mut hypRoots : Array Expr := #[]
  let mut linProofs : Array Expr := #[]
  for h in baseHyps ++ domHyps do
    hypRoots := hypRoots.push h.type
    if !h.type.isForall then
      linProofs := linProofs.push (← mkExpectedTypeHint h.value h.type)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if let some v := d.value? then
      let v ← instantiateMVars v
      if exprSmall v 128 then
        if (target.find? (· == d.toExpr)).isSome then targetRoots := targetRoots.push v
        if hypRoots.any (fun r => (r.find? (· == d.toExpr)).isSome) then
          hypRoots := hypRoots.push v
    if ← isProp ty then
      if isSimpleArithProp ty && exprSmall ty 160 && !baseHyps.any (·.value == d.toExpr) then
        hypRoots := hypRoots.push ty
        linProofs := linProofs.push d.toExpr
  unless targetRoots.any hasNonlinearArith || hypRoots.any hasNonlinearArith do
    return none
  let startHb ← IO.getNumHeartbeats
  let pool ← IO.mkRef ({} : FactPool)
  let linList := linProofs.toList
  let lhsFactors ← collectMulFactors targetRoots (includeConstMul := true)
  let hypFactors ← collectMulFactors hypRoots (includeConstMul := false)
  addHypMulFacts startHb pool hypFactors linList
  addPairwiseMulBounds startHb pool lhsFactors hypFactors linList
  return some (← pool.get).facts

/-- Run `grind only` on `g` after clearing unrelated non-arithmetic `Prop` hypotheses, bounded by
`stage3GrindBudget` heartbeats and catching runtime/heartbeat exceptions cleanly. -/
def tryCleanGrindOnly (g : MVarId) (keepFVars : Array FVarId) : TacticM Bool := do
  let saved ← saveState
  let restore : TacticM Bool := do saved.restore; return false
  let attempt : TacticM Bool := g.withContext do
    let mut toClear : Array FVarId := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail || d.isLet || keepFVars.contains d.fvarId then continue
      if ← isProp d.type then
        let ty ← instantiateMVars d.type
        if !(isSimpleArithProp ty && exprSmall ty 160) then
          toClear := toClear.push d.fvarId
    let gClean ← g.tryClearMany toClear
    withCurrHeartbeats <| withTheReader Core.Context
      (fun ctx => { ctx with maxHeartbeats := stage3GrindBudget * 1000 }) do
        let gs ← withoutRecover (evalTacticAt (← `(tactic| grind only)) gClean)
        return gs.isEmpty
  let ok ← tryCatchRuntimeEx (try attempt catch _ => restore) fun _ => restore
  unless ok do saved.restore
  return ok

end Cslib.Tactic.Fits

end
