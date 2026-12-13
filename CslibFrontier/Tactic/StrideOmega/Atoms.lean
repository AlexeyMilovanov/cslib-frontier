/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Tactic.WramOmega.Init
public meta import CslibFrontier.Tactic.WramOmega.Arith
public meta import Lean.Elab.Tactic.Omega

/-!
# Syntactic atom collection and linear probes for `stride_omega`

Extracts nonlinear `Nat` atoms (products, powers, variable-divisor `div`/`mod`, `Fin.val`, and
quotient comparisons) from a goal and its arithmetic context, groups products by shared factors,
unfolds `@[wram_arith]` and local definitions, and provides heartbeat-bounded `omega` probes.

## Main definitions

* `Cslib.Tactic.StrideOmega.Atoms` / `collectAtoms`: collect bounded nonlinear syntactic atoms.
* `Cslib.Tactic.StrideOmega.groupByFactor`: index product occurrences by shared non-literal factor.
* `Cslib.Tactic.StrideOmega.omegaClose?` / `probeLt?` / `probeLe?` / `probeEq?`: bounded linear
  prover and side-condition probes.
-/

public meta section

namespace Cslib.Tactic.StrideOmega

open Lean Meta Elab.Tactic
open Cslib.Tactic.WramOmega
  (Kind isPowerOfTwo reduceField? natAddArgs? natMulArgs? natDivArgs? natModArgs? natPowArgs?)

/-- Maximum distinct syntactic product occurrences inspected per shared factor. -/
private def maxPerFactor : Nat := 8

/-- Maximum distinct shared factors processed. -/
private def maxFactors : Nat := 12

/-- Maximum distinct `2 ^ e` atoms collected. -/
private def maxPow2 : Nat := 24

/-- Maximum distinct same-exponent `a ^ k` atoms collected. -/
private def maxPowOther : Nat := 10

/-- Maximum distinct `a / s` or `a % s` atoms collected. -/
private def maxDivMod : Nat := 16

/-- Maximum `omega` probe calls per preprocessing category (`div`, `mul`, `pow2`). -/
private def maxProbes : Nat := 32

/-- Maximum trichotomy facts added in the branching fallback phase. -/
def maxTrichotomies : Nat := 4

/-- Internal heartbeat limit (`1000` per option unit) for each side-condition probe. -/
private def probeMaxHeartbeats : Nat := 2_500_000

/-- Check if `e` mentions a definition in `defs` or a local binding in `locals`. -/
def mentionsAny (defs : NameSet) (locals : FVarIdSet) (e : Expr) : Bool :=
  e.getUsedConstants.any defs.contains ||
    (!locals.isEmpty && e.hasAnyFVar locals.contains)

/-- Unfold tagged `@[wram_arith]` definitions, extra user-specified defs, and local definitions,
returning the transformed expression and whether anything changed. -/
def unfoldDefs (defs : NameSet) (locals : FVarIdSet) (e : Expr) :
    MetaM (Expr × Bool) := do
  let changed ← IO.mkRef false
  let e ← Core.transform e
    (post := fun t => do
      let some t' ← reduceField? t | return .continue
      changed.set true
      return .visit t')
    (pre := fun t => do
      match t.getAppFn with
      | .fvar fvarId =>
        if locals.contains fvarId then
          if let some value ← fvarId.getValue? then
            changed.set true
            return .visit ((← instantiateMVars value).betaRev t.getAppRevArgs)
        return .continue
      | .const name us =>
        unless defs.contains name do return .continue
        let info ← getConstInfo name
        unless info.hasValue && info.levelParams.length == us.length do return .continue
        changed.set true
        let value ← instantiateValueLevelParams info us
        return .visit (value.betaRev t.getAppRevArgs (useZeta := true))
      | _ => return .continue)
  if (e.find? (·.isLet)).isSome then
    changed.set true
    return (← zetaReduce e (zetaDelta := false), true)
  return (e, ← changed.get)

/-- Match a `Nat` literal `OfNat.ofNat Nat n _` or `Nat.lit`. -/
def isNatLit (e : Expr) : Bool :=
  e.nat?.isSome

/-- Match `Fin.val x` where `x : Fin n`. -/
private def matchFinVal? (e : Expr) : Option Expr :=
  match_expr e with
  | Fin.val _ x => some x
  | _ => none

/-- A `Nat` product indexed relative to a candidate shared factor `factor`. If `onRight` is `true`,
the original term is `coeff * factor`; otherwise `factor * coeff`. -/
structure MulOcc where
  /-- Original product expression. -/
  orig : Expr
  /-- Complementary factor paired with the indexed shared factor. -/
  coeff : Expr
  /-- `true` when the shared factor appears on the right (`coeff * factor`). -/
  onRight : Bool

instance : Inhabited MulOcc :=
  ⟨{ orig := default, coeff := default, onRight := false }⟩

/-- Syntactic atoms extracted from the goal and arithmetic hypotheses. -/
structure Atoms where
  /-- Products `(e, a, b)` where not both factors are numerals. -/
  muls : Array (Expr × Expr × Expr) := #[]
  /-- Exponents `e` for `2 ^ e` terms. -/
  pow2s : Array Expr := #[]
  /-- Other `(b, k)` pairs for `b ^ k` (`b ≠ 2`, non-literal `b`). -/
  powOthers : Array (Expr × Expr) := #[]
  /-- Variable-divisor divisions `(a, s)` where `s` is not a literal numeral. -/
  divs : Array (Expr × Expr) := #[]
  /-- Variable-divisor remainders `(a, s)` where `s` is not a literal numeral. -/
  mods : Array (Expr × Expr) := #[]
  /-- `x : Fin n` values occurring inside `Fin.val x`. -/
  fins : Array Expr := #[]
  /-- Standalone expressions compared with `a / s`. -/
  divCmps : Array (Expr × Expr × Expr) := #[]

/-- Append `x` to `arr` if not already present. -/
def pushUniq (arr : Array Expr) (x : Expr) : Array Expr :=
  if arr.contains x then arr else arr.push x

/-- Append pair `p` to `arr` if not already present. -/
private def pushUniq2 (arr : Array (Expr × Expr)) (p : Expr × Expr) : Array (Expr × Expr) :=
  let (a, b) := p
  if arr.any (fun (x, y) => x == a && y == b) then arr else arr.push p

/-- Append triple `p` to `arr` if not already present. -/
def pushUniq3 (arr : Array (Expr × Expr × Expr)) (p : Expr × Expr × Expr) :
    Array (Expr × Expr × Expr) :=
  let (a, b, c) := p
  if arr.any (fun (x, y, z) => x == a && y == b && z == c) then arr else arr.push p

/-- Walk `es` in order (`es[0]` visited first so target atoms precede background hypotheses),
collecting closed product, power, div, mod, and `Fin.val` subterms. -/
def collectAtoms (es : Array Expr) : Atoms := Id.run do
  let mut st : Atoms := {}
  let mut seen : Std.HashSet Expr := {}
  let mut work : Array Expr := es.reverse
  while !work.isEmpty do
    let e := work.back!
    work := work.pop
    if e.hasLooseBVars || seen.contains e then continue
    seen := seen.insert e
    if let some (a, b) := natMulArgs? e then
      if !(isNatLit a && isNatLit b) then
        if st.muls.size < 40 then
          st := { st with muls := pushUniq3 st.muls (e, a, b) }
    else if isPowerOfTwo e then
      if st.pow2s.size < maxPow2 then
        let k := e.appArg!
        if !k.hasLooseBVars then
          st := { st with pow2s := pushUniq st.pow2s k }
    else if let some (b, k) := natPowArgs? e then
      if b.nat? != some 2 && !isNatLit b && st.powOthers.size < maxPowOther then
        st := { st with powOthers := pushUniq2 st.powOthers (b, k) }
    else if let some (a, s) := natDivArgs? e then
      if !isNatLit s && st.divs.size < maxDivMod then
        st := { st with divs := pushUniq2 st.divs (a, s) }
    else if let some (a, s) := natModArgs? e then
      if !isNatLit s && st.mods.size < maxDivMod then
        st := { st with mods := pushUniq2 st.mods (a, s) }
    else if let some x := matchFinVal? e then
      if !x.hasLooseBVars && st.fins.size < 32 then
        st := { st with fins := pushUniq st.fins x }
    -- Detect comparisons like `a / s < m` or `m ≤ a / s` for `Nat.div_lt_iff_lt_mul`.
    if e.isAppOfArity ``LT.lt 4 then
      let args := e.getAppArgs
      if args[0]!.isConstOf ``Nat then
        if let some (a, s) := natDivArgs? args[2]! then
          if !isNatLit s && st.divCmps.size < maxDivMod then
            st := { st with divCmps := pushUniq3 st.divCmps (a, s, args[3]!) }
        if let some (a, s) := natDivArgs? args[3]! then
          if !isNatLit s && st.divCmps.size < maxDivMod then
            st := { st with divCmps := pushUniq3 st.divCmps (a, s, args[2]!) }
    else if e.isAppOfArity ``LE.le 4 then
      let args := e.getAppArgs
      if args[0]!.isConstOf ``Nat then
        if let some (a, s) := natDivArgs? args[3]! then
          if !isNatLit s && st.divCmps.size < maxDivMod then
            st := { st with divCmps := pushUniq3 st.divCmps (a, s, args[2]!) }
    match e with
    | .app f a =>
      if !a.hasLooseBVars then work := work.push a
      if !f.hasLooseBVars then work := work.push f
    | .lam _ _ b _ =>
      if !b.hasLooseBVars then work := work.push b
    | .forallE _ d b _ =>
      if !d.hasLooseBVars then work := work.push d
      if !b.hasLooseBVars then work := work.push b
    | .letE _ _ v b _ =>
      if !v.hasLooseBVars then work := work.push v
      if !b.hasLooseBVars then work := work.push b
    | .mdata _ b =>
      if !b.hasLooseBVars then work := work.push b
    | .proj _ _ b =>
      if !b.hasLooseBVars then work := work.push b
    | _ => pure ()
  return st

/-- Group products by shared non-literal factor `s`, storing how each occurrence appears. -/
def groupByFactor (muls : Array (Expr × Expr × Expr)) :
    Array (Expr × Array MulOcc) := Id.run do
  let mut groups : Array (Expr × Array MulOcc) := #[]
  let addOcc (gs : Array (Expr × Array MulOcc)) (factor : Expr) (occ : MulOcc) :
      Array (Expr × Array MulOcc) :=
    if isNatLit factor then gs
    else
      match gs.findIdx? (fun g => g.1 == factor) with
      | some idx =>
        let (f, occs) := gs[idx]!
        let already := occs.any (fun o => o.orig == occ.orig && o.onRight == occ.onRight)
        if occs.size ≥ maxPerFactor || already then
          gs
        else
          gs.set! idx (f, occs.push occ)
      | none =>
        if gs.size ≥ maxFactors then gs else gs.push (factor, #[occ])
  for (orig, a, b) in muls do
    groups := addOcc groups b { orig, coeff := a, onRight := true }
    if a != b then
      groups := addOcc groups a { orig, coeff := b, onRight := false }
  return groups

/-- Make a `Nat` `<` expression `a < b`. -/
private def mkNatLt (a b : Expr) : MetaM Expr :=
  mkAppM ``LT.lt #[a, b]

/-- Make a `Nat` `≤` expression `a ≤ b`. -/
private def mkNatLe (a b : Expr) : MetaM Expr :=
  mkAppM ``LE.le #[a, b]

/-- Ground proof of `0 < (2 : ℕ)`. -/
def mkTwoPos : MetaM Expr := do
  mkDecideProof (← mkNatLt (mkNatLit 0) (mkNatLit 2))

/-- Build `congrArg (· * s) h` for `h : a = b` on `ℕ`. -/
def mkMulCongrLeft (s h : Expr) : MetaM Expr := do
  let f ← withLocalDeclD `x (mkConst ``Nat) fun x => do
    mkLambdaFVars #[x] (← mkAppM ``HMul.hMul #[x, s])
  mkCongrArg f h

/-- Build `congrArg (· / s) h` for `h : a = b` on `ℕ`. -/
def mkDivCongrLeft (s h : Expr) : MetaM Expr := do
  let f ← withLocalDeclD `x (mkConst ``Nat) fun x => do
    mkLambdaFVars #[x] (← mkAppM ``HDiv.hDiv #[x, s])
  mkCongrArg f h

/-- Build `congrArg (· % s) h` for `h : a = b` on `ℕ`. -/
def mkModCongrLeft (s h : Expr) : MetaM Expr := do
  let f ← withLocalDeclD `x (mkConst ``Nat) fun x => do
    mkLambdaFVars #[x] (← mkAppM ``HMod.hMod #[x, s])
  mkCongrArg f h

/-- Close `g` using `Omega.omega` with explicit `hyps`, wrapped in `mkAuxTheorem` (optional
heartbeat cap). Returns `none` on success, `some ex` on failure. -/
def omegaClose? (g : MVarId) (hyps : Array Expr) (heartbeatCap? : Option Nat := none) :
    MetaM (Option Exception) := do
  let saved ← saveState
  let run : MetaM (Option Exception) := do
    let some g ← g.falseOrByContra | return none
    g.withContext do
      let type ← g.getType
      let proof ← mkFreshExprSyntheticOpaqueMVar type
      let some neg := (← getLCtx).lastDecl | throwError "stride_omega: missing negated goal"
      let allHyps := (hyps.push neg.toExpr).toList
      Omega.omega allHyps proof.mvarId!
      g.assign (← mkAuxTheorem type (← instantiateMVars proof) (zetaDelta := true))
    return none
  tryCatchRuntimeEx
    (match heartbeatCap? with
     | some cap =>
       withCurrHeartbeats <|
         withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := cap }) run
     | none => run)
    (fun ex => do
      saved.restore
      return some ex)

/-- Try to prove `prop : Prop` using `Omega.omega` from `baseHyps` under a strict heartbeat cap. -/
private def probeLinear? (baseHyps : Array Expr) (prop : Expr)
    (probes : IO.Ref Nat) : MetaM (Option Expr) := do
  if (← probes.get) ≥ maxProbes then return none
  probes.modify (· + 1)
  let saved ← saveState
  let attempt : MetaM (Option Expr) := do
    let m ← mkFreshExprSyntheticOpaqueMVar prop
    let some g ← m.mvarId!.falseOrByContra | return some (← instantiateMVars m)
    g.withContext do
      let some neg := (← getLCtx).lastDecl | throwError "stride_omega: missing negated goal"
      let type ← g.getType
      let proof ← mkFreshExprSyntheticOpaqueMVar type
      Omega.omega (baseHyps.push neg.toExpr).toList proof.mvarId!
      g.assign (← instantiateMVars proof)
    return some (← instantiateMVars m)
  tryCatchRuntimeEx
    (withCurrHeartbeats <|
      withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := probeMaxHeartbeats })
        attempt)
    (fun _ => do
      saved.restore
      return none)

/-- Direct lookup for `prop` in precomputed `(expr, type)` pairs before running `omega`. -/
private def findDirect? (hypsWithType : Array (Expr × Expr)) (prop : Expr) : Option Expr :=
  (hypsWithType.find? fun (_, t) => t == prop).map (·.1)

/-- Cheap literal / direct-hypothesis `<` probe before invoking `omega`. -/
def probeLt? (baseHyps : Array Expr) (hypTypes : Array (Expr × Expr))
    (a b : Expr) (probes : IO.Ref Nat) : MetaM (Option Expr) := do
  if a == b then return none
  if let (some m, some n) := (a.nat?, b.nat?) then
    if m < n then
      return some (← mkDecideProof (← mkNatLt a b))
    else
      return none
  let p ← mkNatLt a b
  if let some h := findDirect? hypTypes p then return some h
  probeLinear? baseHyps p probes

/-- Cheap literal / direct-hypothesis `≤` probe before invoking `omega`. -/
def probeLe? (baseHyps : Array Expr) (hypTypes : Array (Expr × Expr))
    (a b : Expr) (probes : IO.Ref Nat) : MetaM (Option Expr) := do
  if a == b then
    return some (← mkAppM ``Nat.le_refl #[a])
  if let (some m, some n) := (a.nat?, b.nat?) then
    if m ≤ n then
      return some (← mkDecideProof (← mkNatLe a b))
    else
      return none
  let p ← mkNatLe a b
  if let some h := findDirect? hypTypes p then return some h
  probeLinear? baseHyps p probes

/-- Cheap literal / direct-hypothesis `=` probe before invoking `omega`. -/
def probeEq? (baseHyps : Array Expr) (hypTypes : Array (Expr × Expr))
    (a b : Expr) (probes : IO.Ref Nat) : MetaM (Option Expr) := do
  if a == b then return some (← mkEqRefl a)
  if let (some m, some n) := (a.nat?, b.nat?) then
    if m == n then return some (← mkEqRefl a) else return none
  let p ← mkEq a b
  if let some h := findDirect? hypTypes p then return some h
  probeLinear? baseHyps p probes

/-- Safe proof-term builder wrapper that suppresses type mismatch exceptions. -/
def tryMkProof (build : MetaM Expr) : MetaM (Option Expr) := do
  try
    return some (← build)
  catch _ =>
    return none

/-- Build `(expr, type)` lookup table for fast syntactic hypothesis matching before `omega`. -/
def annotateTypes (hyps : Array Expr) : MetaM (Array (Expr × Expr)) :=
  hyps.mapM fun h => do return (h, ← instantiateMVars (← inferType h))

end Cslib.Tactic.StrideOmega

end
