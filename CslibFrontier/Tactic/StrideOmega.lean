/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Tactic.WramOmega.Init
public import CslibFrontier.Tactic.StrideOmega.Facts
public meta import CslibFrontier.Tactic.WramOmega.Arith
public meta import CslibFrontier.Tactic.StrideOmega.Atoms

/-!
# Strided product, division, and power-of-two arithmetic for Word-RAM proofs

`omega` treats nonlinear products `a * s`, variable-divisor quotients/remainders `a / s` and
`a % s`, and powers `2 ^ e` as opaque atoms. Word-RAM developments constantly discharge local
nonlinear inequalities from the linear facts already in context:

* **2D / strided bounds** across a shared factor `s`: from `a < b`, deduce `a * s + s ≤ b * s`
  (covering both `a * s` and `s * a`), and from `a ≤ b`, deduce `a * s ≤ b * s`.
* **Strided injectivity / distinctness** across a shared factor `s`: when Phase 1 (non-branching)
  does not close the goal, add the three-way trichotomy on `(a, b)` for unordered pairs sharing a
  factor `s`, allowing `omega` to prove `a * s + r = b * s + r' → a = b ∧ r = r'` and
  `a * s + r ≠ b * s + r'` whenever `r < s` and `r' < s`.
* **Monotone powers of two `2 ^ e`** (and same-exponent powers `a ^ k`): for every `2 ^ e`, add
  `0 < 2 ^ e` and `e < 2 ^ e`; for pairs `(2 ^ e₁, 2 ^ e₂)`, compare `e₁` vs `e₂` linearly
  (including product facts just derived) and add `2 * 2 ^ e₁ ≤ 2 ^ e₂`, `2 ^ e₁ ≤ 2 ^ e₂`, or
  `2 ^ e₁ = 2 ^ e₂`.
* **Variable-divisor `div`/`mod` bounds**: `s * (a / s) + a % s = a`, `(a / s) * s + a % s = a`
  (with `(a / s) * s` joined into the strided-product graph for quotient equality, monotonicity,
  and trichotomy), `a / s ≤ a`, `a % s ≤ a`, `0 < s → a % s < s`, `(a * s + r) / s = a` and
  `(a * s + r) % s = r` when `r < s`, and comparison bridges `a / s < m ↔ a < m * s` and
  `m ≤ a / s ↔ m * s ≤ a`.

All candidate pairs are drawn strictly from the syntactic atoms present in the goal and arithmetic
hypotheses, with hard caps on atom/probe count and tight per-probe heartbeat budgets to avoid
quadratic blowups on large contexts. The tactic first tries unfolding `@[wram_arith]` definitions as
in `wram_omega`.

## Main definitions

* `stride_omega`: close a `ℕ`/`ℤ` arithmetic goal using linear arithmetic augmented with bounded
  strided-product, `div`/`mod`, and monotone `2 ^ k` preprocessing.
* `Cslib.Tactic.StrideOmega.prove?`: silent `MetaM` entry point returning `Option Expr` (no linter
  warnings, bounded heartbeats), used by `update_simp`.
-/

public meta section

namespace Cslib.Tactic.StrideOmega

open Lean Meta Elab Tactic
open Cslib.Tactic.WramOmega (Kind wramArithExt readByOmega)

/-- Compute active arithmetic hypotheses and local definitions in context. -/
private def collectContextArith (tagged : NameMap Kind) (defs : NameSet)
    (unfoldLocals : Bool) : MetaM (Array Expr × Array Expr × Bool) := do
  let mut locals : FVarIdSet := {}
  if unfoldLocals then
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if d.value?.isSome then locals := locals.insert d.fvarId
  let mut hyps : Array Expr := #[]
  let mut types : Array Expr := #[]
  let mut anyUnfolded := false
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let type ← instantiateMVars d.type
    unless ← readByOmega tagged type do continue
    if mentionsAny defs locals type then
      let (uType, ch) ← unfoldDefs defs locals type
      if ch then anyUnfolded := true
      hyps := hyps.push (← mkExpectedTypeHint d.toExpr uType)
      types := types.push uType
    else
      hyps := hyps.push d.toExpr
      types := types.push type
  return (hyps, types, anyUnfolded)

/-- Core solver: attempt to close `g` using `stride_omega`.
`extraTerms` are additional proof terms passed in `[h₁, h₂]`.
`extraDefs` are extra constant names to unfold alongside `@[wram_arith]`.
When `heartbeatCap?` is set, caps the internal `omega` calls (for speculative callers like
`update_simp`). Returns `none` on success or an error message on failure. -/
def runOnGoal (g : MVarId) (extraTerms : Array Expr := #[]) (extraDefs : NameSet := {})
    (heartbeatCap? : Option Nat := none) (allowBroad : Bool := true) :
    MetaM (Option Exception) := g.withContext do
  let tagged := wramArithExt.getState (← getEnv)
  let mut defs : NameSet := extraDefs
  for (n, _) in tagged do
    defs := defs.insert n
  let origTarget ← instantiateMVars (← g.getType)
  let mut rawArithHyps : Array Expr := #[]
  let mut rawTypes : Array Expr := #[origTarget]
  for h in extraTerms do
    let t ← instantiateMVars (← inferType h)
    rawArithHyps := rawArithHyps.push h
    rawTypes := rawTypes.push t
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if ← readByOmega tagged t then
      rawArithHyps := rawArithHyps.push d.toExpr
      rawTypes := rawTypes.push t
  let tryTarget (tgt : Expr) (hyps : Array Expr) : MetaM (Option Exception) := do
    let saved ← saveState
    let m ← mkFreshExprSyntheticOpaqueMVar tgt
    match ← omegaClose? m.mvarId! hyps heartbeatCap? with
    | none =>
      g.assign (← mkExpectedTypeHint (← instantiateMVars m) origTarget)
      return none
    | some ex =>
      saved.restore
      return some ex
  -- Pass 0: plain `omega` as-is (fastest possible case; zero nonlinear work).
  if (← tryTarget origTarget rawArithHyps).isNone then
    return none
  -- Unfold `@[wram_arith]` + `extraDefs` + local `let` bindings into target, hints, and arith hyps.
  let mut allLocals : FVarIdSet := {}
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if d.value?.isSome then allLocals := allLocals.insert d.fvarId
  let (uTarget, tCh) ← unfoldDefs defs allLocals origTarget
  let mut uHints : Array Expr := #[]
  let mut uHintTypes : Array Expr := #[]
  for h in extraTerms do
    let t ← instantiateMVars (← inferType h)
    let (ut, _) ← unfoldDefs defs allLocals t
    uHints := uHints.push (← mkExpectedTypeHint h ut)
    uHintTypes := uHintTypes.push ut
  let (uCtxHyps, uCtxTypes, hCh) ← collectContextArith tagged defs (unfoldLocals := true)
  let hasUnfolded := tCh || hCh || !extraDefs.isEmpty
  -- Pass 1 (unfolded `omega` alone, including `2 ^ e` positivity, like `wram_omega`).
  let uHyps := uHints ++ uCtxHyps
  let uTypes := #[uTarget] ++ uHintTypes ++ uCtxTypes
  let uAtoms := collectAtoms uTypes
  if hasUnfolded then
    let mut basicFacts : Array Expr := #[]
    for e in uAtoms.pow2s do
      basicFacts := basicFacts.push (mkApp (mkConst ``Nat.two_pow_pos) e)
    if (← tryTarget uTarget (uHyps ++ basicFacts)).isNone then
      return none
  -- Pass 2a: fast goal-anchored nonlinear facts (avoids quadratic probes on huge contexts).
  let tgt := if hasUnfolded then uTarget else origTarget
  let goalAtoms := collectAtoms (#[tgt] ++ uHintTypes)
  let (fastFacts, fastBr) ← buildNonlinearFacts uAtoms goalAtoms uHyps (goalOnly := true)
  if !fastFacts.isEmpty then
    if (← tryTarget tgt (uHyps ++ fastFacts)).isNone then
      return none
  if !fastBr.isEmpty then
    if (← tryTarget tgt (uHyps ++ fastFacts ++ fastBr)).isNone then
      return none
  -- Pass 2b: broader nonlinear facts across context pairs (transitive bridges).
  -- Skipped on oversized speculative contexts (`!allowBroad && uAtoms.muls.size > 16`).
  if allowBroad || uAtoms.muls.size ≤ 16 then
    let (nlFacts, brFacts) ← buildNonlinearFacts uAtoms goalAtoms uHyps (goalOnly := false)
    if !nlFacts.isEmpty then
      if (← tryTarget tgt (uHyps ++ nlFacts)).isNone then
        return none
    if !brFacts.isEmpty then
      if (← tryTarget tgt (uHyps ++ nlFacts ++ brFacts)).isNone then
        return none
  -- Fallback: folded atoms (preserves folded `@[wram_arith]` definitions, e.g. variable divisors).
  if hasUnfolded && (allowBroad || rawTypes.size ≤ 20) then
    let rAtoms := collectAtoms rawTypes
    let rGoalAtoms := collectAtoms #[origTarget]
    let (rNl, rBr) ← buildNonlinearFacts rAtoms rGoalAtoms rawArithHyps (goalOnly := false)
    if !rNl.isEmpty then
      if (← tryTarget origTarget (rawArithHyps ++ rNl)).isNone then
        return none
    if !rBr.isEmpty then
      if (← tryTarget origTarget (rawArithHyps ++ rNl ++ rBr)).isNone then
        return none
  -- Final failing call for an informative diagnostic message.
  let some ex ← tryTarget (if hasUnfolded then uTarget else origTarget) uHyps | return none
  return some ex

/-- Silent `MetaM` prover for arithmetic goals, used by `update_simp`. Does not emit linter
warnings and bounds every internal `omega` run by `heartbeatCap`. -/
def prove? (target : Expr) (extraDefs : NameSet := {})
    (extraHyps : Array Expr := #[]) (heartbeatCap : Nat := 15_000_000) :
    MetaM (Option Expr) := do
  let target ← instantiateMVars target
  let saved ← saveState
  let attempt : MetaM (Option Expr) := do
    let m ← mkFreshExprSyntheticOpaqueMVar target
    match ← runOnGoal m.mvarId! extraHyps extraDefs
        (some heartbeatCap) (allowBroad := false) with
    | none => return some (← instantiateMVars m)
    | some _ =>
      saved.restore
      return none
  tryCatchRuntimeEx attempt fun _ => do
    saved.restore
    return none

/-- Prove an arithmetic goal by linear arithmetic augmented with bounded nonlinear preprocessing:
unfolds `@[wram_arith]` definitions and local bindings (like `wram_omega`), derives monotone
strided-product facts `a * s + s ≤ b * s` / `a * s ≤ b * s` / `mul_trichotomy` across shared
factors `s`, variable-divisor `div`/`mod` identities, and monotone `2 ^ e` / `a ^ k` bounds
strictly from syntactic atoms present in the goal and arithmetic hypotheses.

Optional `[h₁, h₂]` supplies extra hypothesis terms (like `wram_omega [h₁, h₂]`). -/
syntax (name := strideOmega) "stride_omega" (" [" term,* "]")? : tactic

@[inherit_doc strideOmega]
elab_rules : tactic
  | `(tactic| stride_omega $[[$args,*]]?) => do
    recordExtraModUse (isMeta := false) `Init.Omega
    recordExtraModUse (isMeta := false) `CslibFrontier.Tactic.StrideOmega.Facts
    recordExtraModUse (isMeta := false) `CslibFrontier.Tactic.StrideOmega
    let terms ← ((args.map (·.getElems)).getD #[]).mapM fun t =>
      withMainContext <| elabTerm t none
    liftMetaFinishingTactic fun g => do
      match ← runOnGoal g terms with
      | none => return
      | some ex =>
        throwError "stride_omega: could not close goal with `omega` after strided-product, \
          `div`/`mod`, and `2 ^ k` preprocessing.\n{ex.toMessageData}"

end Cslib.Tactic.StrideOmega

end
