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

/-!
# Stage-2 bounded dominance preprocessing for `fits`

Builds the Stage-2 dominance facts injected when direct linear arithmetic cannot close a word-size
bound: `div`/`mod`/`and`/`shiftRight` dominance, `Bool.toNat` and `Fin.val` bounds, `Data.Bounded`
and `Memory.WellFormed` read bounds, pairwise power-of-two monotonicity, and bottom-up closure over
target `^^^`, `|||`, `<<<`, and `*` subterms.

## Main definitions

* `Cslib.Tactic.Fits.dominanceFacts`: collect bounded Stage-2 dominance hypotheses under a strict
  heartbeat cap.
-/

public meta section

namespace Cslib.Tactic.Fits

open Lean Meta
open Cslib.Tactic.WramOmega
  (isPowerOfTwo natLit? natDivArgs? natModArgs? natAndArgs? natOrArgs? natXorArgs?
    natShiftRightArgs? natShiftLeftArgs? natMulArgs?)

/-- Post-order composite operation tag for Stage 2 target closure. -/
private inductive TargetOp
  | xor | or | shl | mul

/-- Context gathered before scanning subterms in Stage 2. -/
private structure DominanceCtx where
  roots : Array Expr
  linProofs : Array Expr
  expProofs : Array Expr
  wellFormed : Array (Expr × Expr × Expr)
  bounded : Array (Expr × Expr × Expr)

/-- Gather scan roots, linear/exponent proofs, `Memory.WellFormed`, and `Data.Bounded`
hypotheses. -/
private def collectDominanceCtx (baseHyps : Array Hypothesis) (target : Expr) :
    MetaM DominanceCtx := do
  let mut roots : Array Expr := #[target]
  let mut linProofs : Array Expr := #[]
  let mut expProofs : Array Expr := #[]
  let mut wellFormed : Array (Expr × Expr × Expr) := #[]
  for h in baseHyps do
    roots := roots.push h.type
    if !h.type.isForall then
      let hprf ← mkExpectedTypeHint h.value h.type
      linProofs := linProofs.push hprf
      if !hasPowTwo h.type && exprSmall h.type 128 then
        expProofs := expProofs.push hprf
      else if h.type.isAppOfArity ``And 2 then
        let p := h.type.getArg! 0
        if !hasPowTwo p && exprSmall p 128 then
          try
            expProofs := expProofs.push (← mkAppM ``And.left #[hprf])
          catch _ => pure ()
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let tyClean := ty.cleanupAnnotations
    if tyClean.isAppOfArity wellFormedName 2 then
      wellFormed := wellFormed.push (d.toExpr, tyClean.getArg! 0, tyClean.getArg! 1)
    if let some v := d.value? then
      let v ← instantiateMVars v
      if (target.find? (· == d.toExpr)).isSome && exprSmall v 128 then
        roots := roots.push v
    if ← isProp ty then
      if isSimpleArithProp ty && exprSmall ty 160 then
        roots := roots.push ty
        linProofs := linProofs.push d.toExpr
        if !hasPowTwo ty then
          expProofs := expProofs.push d.toExpr
  let bounded ← collectBoundedHyps
  return { roots, linProofs, expProofs, wellFormed, bounded }

/-- Push an unfolded `Fits` proof and its width exponent into `pool` and `natExps`. -/
private def pushFitsFact (pool : IO.Ref FactPool) (natExps : IO.Ref (Array Expr))
    (prf w : Expr) : MetaM Unit := do
  try
    let ty ← unfoldFits (← inferType prf)
    pushFact pool (← mkExpectedTypeHint prf ty) (some ty)
    unless w.hasLooseBVars || w.hasExprMVar do
      let cur ← natExps.get
      if cur.size < maxPowExps && !cur.contains w then
        natExps.modify (·.push w)
  catch _ => pure ()

/-- Scan `roots` for subterm-level dominance facts, power-of-two exponents, and non-power `mod`
divisors. -/
private def scanDominanceSubterms (ctx : DominanceCtx) (pool : IO.Ref FactPool)
    (natExps : IO.Ref (Array Expr)) (modDivisors : IO.Ref (Array (Expr × Expr))) :
    MetaM Unit := do
  let env ← getEnv
  let pushExp (k : Expr) : MetaM Unit := do
    if k.hasLooseBVars || k.hasExprMVar then return
    let cur ← natExps.get
    if cur.size < maxPowExps && !cur.contains k then
      natExps.modify (·.push k)
  if env.contains wellFormedFrontierFitsName then
    for (hb, w, sb) in ctx.wellFormed do
      pushFitsFact pool natExps (mkApp3 (mkConst wellFormedFrontierFitsName) w sb hb) w
  let rec visit (inTarget : Bool) (t : Expr) (visited : IO.Ref (Std.HashSet Expr)) :
      MetaM Unit := do
    if t.hasLooseBVars then return
    if (← visited.get).contains t then return
    visited.modify (·.insert t)
    match t with
    | .app fn arg => visit inTarget fn visited; visit inTarget arg visited
    | .mdata _ b => visit inTarget b visited
    | .proj _ _ s => visit inTarget s visited
    | .letE _ _ v b _ => visit inTarget v visited; visit inTarget b visited
    | _ => pure ()
    if (← pool.get).facts.size ≥ maxDominanceFacts then return
    if isPowerOfTwo t then
      let_expr HPow.hPow _ _ _ _ _ k := t | pure ()
      pushExp k
    if let some k := intPowerExp? t then
      pushExp k
      if let some h ← mkIntPowBridge? t k then
        pushFact pool h.value (some h.type)
    if let some (a, b) := natDivArgs? t then
      try pushFact pool (← mkAppM ``Nat.div_le_self #[a, b]) catch _ => pure ()
    if let some (a, b) := natModArgs? t then
      try pushFact pool (← mkAppM ``Nat.mod_le #[a, b]) catch _ => pure ()
      if isPowerOfTwo b then
        try
          let_expr HPow.hPow _ _ _ _ _ k := b | pure ()
          pushFact pool (← mkAppM ``Nat.mod_lt #[a, mkApp (mkConst ``Nat.two_pow_pos) k])
        catch _ => pure ()
      else
        modDivisors.modify (·.push (a, b))
    if let some (a, b) := natAndArgs? t then
      try
        pushFact pool (← mkAppOptM ``Nat.and_le_left #[some a, some b])
        pushFact pool (← mkAppOptM ``Nat.and_le_right #[some a, some b])
      catch _ => pure ()
    if let some (a, k) := natShiftRightArgs? t then
      try pushFact pool (← mkAppM ``Nat.shiftRight_le #[a, k]) catch _ => pure ()
    if inTarget then
      if let some (a, k) := natShiftLeftArgs? t then
        if natLit? a == some 1 then
          try
            pushFact pool (mkApp (mkConst ``Nat.one_shiftLeft) k)
            pushExp k
          catch _ => pure ()
    if t.isAppOfArity ``Bool.toNat 1 then
      try
        pushFact pool (mkApp (mkConst ``Bool.toNat_le) (t.getArg! 0))
        if inTarget then pushExp (mkNatLit 1)
      catch _ => pure ()
    if t.isAppOfArity ``Fin.val 2 then
      let n := t.getArg! 0
      let i := t.getArg! 1
      try
        pushFact pool (mkApp2 (mkConst ``Fin.isLt) n i)
        if isPowerOfTwo n then
          let_expr HPow.hPow _ _ _ _ _ k := n | pure ()
          pushExp k
      catch _ => pure ()
    else if let .proj ``Fin 0 i := t then
      try
        let ity ← whnfR (← inferType i)
        match_expr ity with
        | Fin n =>
          pushFact pool (mkApp2 (mkConst ``Fin.isLt) n i)
          if isPowerOfTwo n then
            let_expr HPow.hPow _ _ _ _ _ k := n | pure ()
            pushExp k
        | _ => pure ()
      catch _ => pure ()
    unless ctx.bounded.isEmpty do
      match_expr t with
      | Cslib.WordRAM.Data.regs _ x i =>
        for (hb, w, xb) in ctx.bounded do
          if x == xb then
            try pushFitsFact pool natExps (mkApp (← mkAppM ``And.left #[hb]) i) w catch _ => pure ()
      | Cslib.WordRAM.Data.mem _ x a =>
        for (hb, w, xb) in ctx.bounded do
          if x == xb then
            try
              pushFitsFact pool natExps (mkApp (← mkAppM ``And.right #[hb]) a) w
            catch _ => pure ()
      | _ => pure ()
    unless ctx.wellFormed.isEmpty do
      let memRead? :=
        if t.isAppOfArity memStateMemName 2 then some (t.getArg! 0, t.getArg! 1)
        else match t with
          | .app (.proj n 0 s) a => if n == memStateName then some (s, a) else none
          | _ => none
      if let some (s, a) := memRead? then
        if env.contains wellFormedMemFitsName then
          for (hb, w, sb) in ctx.wellFormed do
            if s == sb then
              pushFitsFact pool natExps (mkApp4 (mkConst wellFormedMemFitsName) w s hb a) w
  let visited ← IO.mkRef ({} : Std.HashSet Expr)
  visit true ctx.roots[0]! visited
  for r in ctx.roots.extract 1 ctx.roots.size do
    visit false r visited

/-- Add `Nat.mod_lt` for non-power divisors, literal exponent bounds, and pairwise power-of-two
monotonicity `(2 ^ d) * 2 ^ k₁ ≤ 2 ^ k₂` (`d ∈ {0, 1, 2, 3}`). -/
private def addModAndPowerMonoFacts (startHb : ℕ) (pool : IO.Ref FactPool)
    (exps : Array Expr) (modDivisors : Array (Expr × Expr)) (expList : List Expr)
    (target : Expr) : MetaM Unit := do
  for k in exps do
    try
      pushFact pool (mkApp (mkConst ``Nat.two_pow_pos) k)
      pushFact pool (← mkAppOptM ``Nat.lt_two_pow_self #[some k])
    catch _ => pure ()
  for (a, b) in modDivisors do
    if (← pool.get).facts.size ≥ maxDominanceFacts then break
    let posProp ← natLt (mkNatLit 0) b
    if let some c := natLit? b then
      if c > 0 then
        try pushFact pool (← mkAppM ``Nat.mod_lt #[a, ← mkDecideProof posProp]) catch _ => pure ()
    else
      let hpos? ← match ← findExactProof? (← pool.get).facts posProp with
        | some p => pure (some p)
        | none => tryOmegaQuick startHb expList posProp
      if let some hpos := hpos? then
        try pushFact pool (← mkAppM ``Nat.mod_lt #[a, hpos]) catch _ => pure ()
  match_expr target with
  | LT.lt α _ lhs rhs =>
    if α.isConstOf ``Nat && isPowerOfTwo rhs then
      let_expr HPow.hPow _ _ _ _ _ w := rhs | pure ()
      if let some c := natLit? lhs then
        if c > 0 then
          let m := c.log2 + 1
          if m ≤ 64 then
            let mExpr := mkNatLit m
            if let some hle ← proveNatLe? startHb expList mExpr w then
              try pushFact pool (← mkTwoPowGapLe 0 mExpr w hle) catch _ => pure ()
  | _ => pure ()
  for i in [:exps.size] do
    for j in [:exps.size] do
      if i == j then continue
      if (← pool.get).facts.size ≥ maxDominanceFacts then break
      unless ← underBudget startHb do break
      let k₁ := exps[i]!
      let k₂ := exps[j]!
      if let some hle0 ← proveNatLe? startHb expList k₁ k₂ then
        let (d, hle) ← do
          if let some hle2 ← proveNatLe? startHb expList (← natAdd2 (mkNatLit 2) k₁) k₂ then
            if let some hle3 ← proveNatLe? startHb expList (← natAdd2 (mkNatLit 3) k₁) k₂ then
              pure (3, hle3)
            else
              pure (2, hle2)
          else if let some hle1 ← proveNatLe? startHb expList (← natAdd2 (mkNatLit 1) k₁) k₂ then
            pure (1, hle1)
          else
            pure (0, hle0)
        try pushFact pool (← mkTwoPowGapLe d k₁ k₂ hle) catch _ => pure ()

/-- Collect post-order `^^^`/`|||`, `<<<`, and `*` subterms inside `target` (and small local `let`
values referenced by `target`). -/
private def collectTargetOps (target : Expr) :
    MetaM (Array (TargetOp × Expr × Expr × Expr)) := do
  let targetOps ← IO.mkRef (#[] : Array (TargetOp × Expr × Expr × Expr))
  let bwCount ← IO.mkRef (0 : ℕ)
  let shlCount ← IO.mkRef (0 : ℕ)
  let mulCount ← IO.mkRef (0 : ℕ)
  let rec visitTarget (t : Expr) (seen : IO.Ref (Std.HashSet Expr)) : MetaM Unit := do
    if t.hasLooseBVars then return
    if (← seen.get).contains t then return
    seen.modify (·.insert t)
    match t with
    | .app fn arg => visitTarget fn seen; visitTarget arg seen
    | .mdata _ b => visitTarget b seen
    | .proj _ _ s => visitTarget s seen
    | .letE _ _ v b _ => visitTarget v seen; visitTarget b seen
    | _ => pure ()
    if let some (a, b) := natXorArgs? t then
      if (← bwCount.get) < 16 then
        bwCount.modify (· + 1)
        targetOps.modify (·.push (.xor, t, a, b))
    else if let some (a, b) := natOrArgs? t then
      if (← bwCount.get) < 16 then
        bwCount.modify (· + 1)
        targetOps.modify (·.push (.or, t, a, b))
    else if let some (a, s) := natShiftLeftArgs? t then
      if natLit? a != some 1 && (← shlCount.get) < 6 then
        shlCount.modify (· + 1)
        targetOps.modify (·.push (.shl, t, a, s))
    else if let some (a, b) := natMulArgs? t then
      if (natLit? a).isNone && (natLit? b).isNone && (← mulCount.get) < 6 then
        mulCount.modify (· + 1)
        targetOps.modify (·.push (.mul, t, a, b))
  let targetSeen ← IO.mkRef ({} : Std.HashSet Expr)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some v := d.value? then
      let v ← instantiateMVars v
      if (target.find? (· == d.toExpr)).isSome && exprSmall v 64 then
        visitTarget v targetSeen
  visitTarget target targetSeen
  targetOps.get

/-- Close collected post-order `^^^`/`|||`, `<<<`, and `*` target subterms against `exps`. -/
private def closeTargetOps (startHb : ℕ) (pool : IO.Ref FactPool)
    (ops : Array (TargetOp × Expr × Expr × Expr)) (exps : Array Expr)
    (linProofs : Array Expr) (expList : List Expr) (target : Expr) : MetaM Unit := do
  if ops.isEmpty || exps.isEmpty then return
  let targetWs := match targetPowExp? target with
    | some (false, w) => #[w]
    | _ => exps
  -- Prefer narrower (non-target) exponents before the outer target width so inner `^^^`/`|||`
  -- bounds stay tight enough for enclosing `<<<` terms.
  let orderedExps := exps.filter (!targetWs.contains ·) ++ exps.filter (targetWs.contains ·)
  let poolToList : MetaM (List Expr) := do
    let cur := (← pool.get).facts
    let ps ← cur.mapM fun h => mkExpectedTypeHint h.value h.type
    return (linProofs ++ ps).toList
  let proveLtPow (curFacts : Array Hypothesis) (curProofs : List Expr) (x k : Expr) :
      MetaM (Option Expr) := do
    let p ← natLt x (← natPow2 k)
    match ← findExactProof? curFacts p with
    | some h => pure (some h)
    | none => tryOmegaQuick startHb curProofs p
  for (op, t, a, b) in ops do
    if (← pool.get).facts.size ≥ maxDominanceFacts then break
    unless ← underBudget startHb do break
    let curFacts := (← pool.get).facts
    let curProofs ← poolToList
    match op with
    | .shl =>
      for w in targetWs do
        let mut found := false
        for i in orderedExps do
          if found then break
          let some hle ← proveNatLe? startHb expList (← natAdd2 i b) w | continue
          let some ha ← proveLtPow curFacts curProofs a i | continue
          try
            let hsum ← mkShiftLeftAddTwoPowLe a b i w ha hle
            let hpos := mkApp (mkConst ``Nat.two_pow_pos) b
            pushFact pool hpos
            pushFact pool hsum
            pushFact pool (← mkAppM ``Nat.lt_of_lt_of_le
              #[← mkAppOptM ``Nat.lt_add_of_pos_right #[some t, none, some hpos], hsum])
            found := true
          catch _ => pure ()
    | .mul =>
      let mut goodA : Array (Expr × Expr) := #[]
      let mut goodB : Array (Expr × Expr) := #[]
      for i in orderedExps do
        if let some ha ← proveLtPow curFacts curProofs a i then goodA := goodA.push (i, ha)
        if let some hb ← proveLtPow curFacts curProofs b i then goodB := goodB.push (i, hb)
      for w in targetWs do
        let mut found := false
        for (i, ha) in goodA do
          if found then break
          for (j, hb) in goodB do
            if found then break
            let some hle ← proveNatLe? startHb expList (← natAdd2 i j) w | continue
            try
              pushFact pool (← mkMulLtTwoPow i j w ha hb hle)
              found := true
            catch _ => pure ()
    | .xor | .or =>
      let lem := match op with | .xor => ``Nat.xor_lt_two_pow | _ => ``Nat.or_lt_two_pow
      let mut done := false
      for k in orderedExps do
        if done then break
        let pow ← natPow2 k
        let some ha ← findExactProof? curFacts (← natLt a pow) | continue
        let some hb ← findExactProof? curFacts (← natLt b pow) | continue
        try
          pushFact pool (← mkAppOptM lem #[some a, some b, some k, some ha, some hb])
          done := true
        catch _ => pure ()
      unless done do
        for k in orderedExps do
          if done then break
          unless ← underBudget startHb do break
          let some ha ← proveLtPow curFacts curProofs a k | continue
          let some hb ← proveLtPow curFacts curProofs b k | continue
          try
            pushFact pool (← mkAppOptM lem #[some a, some b, some k, some ha, some hb])
            done := true
          catch _ => pure ()

/-- Build `fits`'s Stage 2 dominance facts from `roots` (unfolded goal, unfolded `Fits` hyps, user
terms, and small local arithmetic hyps), with bottom-up `^^^`/`|||`/`<<<`/`*` closure scoped to
`target` and a strict total heartbeat budget. -/
def dominanceFacts (baseHyps : Array Hypothesis) (target : Expr) :
    MetaM (Array Hypothesis) := do
  let startHb ← IO.getNumHeartbeats
  let pool ← IO.mkRef ({} : FactPool)
  let ctx ← collectDominanceCtx baseHyps target
  let natExps ← IO.mkRef (#[] : Array Expr)
  let modDivisors ← IO.mkRef (#[] : Array (Expr × Expr))
  scanDominanceSubterms ctx pool natExps modDivisors
  let exps ← natExps.get
  let expList := ctx.expProofs.toList
  addModAndPowerMonoFacts startHb pool exps (← modDivisors.get) expList target
  let ops ← collectTargetOps target
  closeTargetOps startHb pool ops exps ctx.linProofs expList target
  return (← pool.get).facts

end Cslib.Tactic.Fits

end
