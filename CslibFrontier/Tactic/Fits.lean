/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Defs
public import CslibFrontier.Tactic.WramOmega.Init
public meta import CslibFrontier.Tactic.WramOmega.Prove
public meta import Lean.Elab.Tactic.Omega
public meta import CslibFrontier.Tactic.WramOmega.Arith
public meta import CslibFrontier.Tactic.Fits.Core
public meta import CslibFrontier.Tactic.Fits.Dominance
public meta import CslibFrontier.Tactic.Fits.Nonlinear

/-!
# Closing word-size bounds

`Cslib.WordRAM.Fits w v` states `v < 2 ^ w`, and word-RAM proofs need many such side conditions,
one per value an instruction writes. `fits` proves them by linear arithmetic: it unfolds `Fits` in
the goal and in every hypothesis that mentions it, then runs `omega`. The hypotheses are found by
their statements, not by their names, so a bound follows from whichever word-size facts are in
context, without first choosing the fact to weaken with `Fits.of_le`. `Cslib.GenericRAM.Signed.Fits`
is unfolded in the same way when in scope.

Only hypotheses whose statements contain `Fits` are unfolded: they are added to the context in
unfolded form, and the others are left to `omega` as they are. Each power of two `2 ^ e` among
them is added as positive, which `omega` does not know by itself. `fits [h₁, h₂]` also adds the
statements of the given terms, such as a product bound that `omega` cannot derive.

When the direct linear attempt cannot close the bound, `fits` injects bounded dominance facts for
subexpressions actually appearing in the goal and arithmetic context (`Fits.Dominance`), then runs
`omega` again. When multiplication or small powers (`^ 2`..`^ 4`) appear and Stage 2 still cannot
close the bound, Stage 3 (`Fits.Nonlinear`) injects `ℕ` product-monotonicity facts, retries
`omega`, and finally tries a heartbeat-bounded `grind only` on the cleaned arithmetic context.

The fast linear path runs first, so simple linear word-size bounds incur no extra preprocessing.

The simplification procedure `Cslib.WordRAM.reduceFits` rewrites `Fits w v` to `True` when `omega`
proves it from the hypotheses that mention `Fits` and target-only dominance facts (`div`, `mod`,
`and`, `shiftRight`, `Bool.toNat`), so that `ram_eval` and `ram_exact_eval` decide whether written
values fit a word without named `Fits` lemmas while keeping cost independent of context length.

## Main definitions

* `fits`: prove `Fits w v`, `v < 2 ^ w`, or `GenericRAM.Signed.Fits w z`, by `omega` with
  bounded dominance preprocessing.
* `Cslib.WordRAM.reduceFits`: target-local `Fits` simplification procedure for `ram_eval`.
-/

public meta section

namespace Cslib.Tactic.Fits

open Lean Meta Elab Tactic
open Cslib.Tactic.WramOmega (proveOmega? quickDomFacts)

/-- Lightweight dominance facts extracted solely from `target` for the `reduceFits` simproc. -/
private def quickTargetFacts (target : Expr) : MetaM (Array Expr) := do
  let_expr Cslib.WordRAM.Fits w v := target | return #[]
  let mut acc ← quickDomFacts v
  if v == w then
    try acc := acc.push (← mkAppOptM ``Nat.lt_two_pow_self #[some w]) catch _ => pure ()
  if v.isAppOfArity ``Bool.toNat 1 then
    try acc := acc.push (mkApp (mkConst ``Bool.toNat_le) (v.getArg! 0)) catch _ => pure ()
  return acc

/-- The most hypotheses that mention `Fits` for which `prove?` tries `omega`. Beyond it, as in
proofs that state one generated fact per written value, `prove?` only looks for a hypothesis of the
same statement: `omega` over many large facts, once per value written, would cost more than the
statements save. -/
private def maxFacts : ℕ := 16

/-- The heartbeats `prove?` may spend on one bound, in thousands, as for `maxHeartbeats`: a bound
that `omega` does not settle quickly, for instance through case splits on divisions, is left to
the given simp lemmas rather than slowing every evaluation, which may try hundreds of bounds. -/
private def maxHeartbeats : ℕ := 200

/-- A proof of the word-size bound `target` by `omega` from the hypotheses that mention `Fits`
and target-only dominance facts, or `none`. Helper submodules (`Fits.Core`, `Fits.Dominance`,
`Fits.Nonlinear`) are loaded via `public meta import`, keeping them out of non-meta kernel
interfaces. -/
def prove? (target : Expr) : MetaM (Option Expr) := do
  let target ← instantiateMVars target
  unless isWordBound target.cleanupAnnotations do return none
  let target' := target.cleanupAnnotations
  let exact? ← (← getLCtx).findDeclRevM? fun d => do
    if d.isImplementationDetail then return none
    let eq := (← instantiateMVars d.type).cleanupAnnotations == target'
    return if eq then some d.toExpr else none
  if exact?.isSome then return exact?
  match_expr target' with
  | Cslib.WordRAM.Fits w v =>
    match_expr v with
    | Cslib.WordRAM.Data.regs _ x i =>
      for (hb, w', xb) in ← collectBoundedHyps do
        if w' == w && xb == x then
          return some (mkApp (← mkAppM ``And.left #[hb]) i)
    | Cslib.WordRAM.Data.mem _ x a =>
      for (hb, w', xb) in ← collectBoundedHyps do
        if w' == w && xb == x then
          return some (mkApp (← mkAppM ``And.right #[hb]) a)
    | _ => pure ()
  | _ => pure ()
  let count ← (← getLCtx).foldlM (init := 0) fun n d =>
    return if !d.isImplementationDetail && mentionsWordFits d.type then n + 1 else n
  let extra ← quickTargetFacts target'
  if (count == 0 && extra.isEmpty) || count > maxFacts then return none
  let facts ← fitsHypotheses (includeSigned := false)
  let unfolded ← unfoldFits target
  let proofs ← facts.mapM fun h => mkExpectedTypeHint h.value h.type
  let some prf ← proveOmega? maxHeartbeats (proofs ++ extra).toList unfolded | return none
  return some (← mkExpectedTypeHint prf target)

/-- Rewrite a word-size bound `Fits w v` to `True` when `prove?` proves it. -/
private def reduceFitsStep : Simp.Simproc := fun e => do
  unless e.isAppOfArity ``Cslib.WordRAM.Fits 2 do return .continue
  let some h ← prove? e | return .continue
  return .done { expr := mkConst ``True, proof? := some (← mkEqTrue h) }

/-- `fits` proves a word-size bound `Fits w v`, `v < 2 ^ w`, or `GenericRAM.Signed.Fits w z`, by
linear arithmetic. It unfolds `Fits` in the goal and in each hypothesis that mentions it, and runs
`omega`; hypotheses are found by their statements, whatever their names.

When the direct linear attempt cannot close the bound, `fits` injects bounded dominance facts for
subexpressions present in the goal and arithmetic context (`Nat.div_le_self`, `Nat.mod_le`,
`Nat.mod_lt`, `Nat.and_le_left`/`right`, `Nat.shiftRight_le`, `Nat.one_shiftLeft`, bottom-up
`^^^`/`|||`/`<<<`/`*` bounds including `a <<< s + 2 ^ s ≤ 2 ^ w`, `Nat.lt_two_pow_self`,
power-of-two monotonicity, `Bool.toNat_le`, `Fin.isLt`, `Data.Bounded` reads, and
`Memory.WellFormed` frontier/read bounds), then retries `omega`. When multiplication or small powers
(`^ 2`..`^ 4`) appear and Stage 2 still cannot close the bound, a third stage adds `ℕ`
product-monotonicity facts (`Nat.le_mul_self`, positive-factor projections, and pairwise
factor-list bounds with strict-stride tightening), retries `omega`, and finally tries a
heartbeat-bounded `grind only` on the cleaned arithmetic context.

* `fits [h₁, h₂]` also uses the statements of the terms `h₁` and `h₂`, unfolded likewise, for
  facts `omega` cannot derive, such as bounds on products.

It fails on a goal that is not a word-size bound, for which plain `omega` is the right call.

`fits` unfolds `Fits` only. Use `wram_omega` for a word-size bound that needs definitions tagged
`@[wram_arith]` unfolded, such as `Fits w (keysBase base n + i)` from `Fits w (base + space n)`,
and for a goal of another shape that follows from hypotheses `Fits w v`. -/
syntax (name := fits) "fits" (" [" term,* "]")? : tactic

/-- Implementation of `fits` delegating to `Fits.Core`, `Fits.Dominance`, and `Fits.Nonlinear`
loaded via `public meta import` (keeping them out of non-meta kernel interfaces). -/
private def runFits (terms : Option (Syntax.TSepArray `term ",")) : TacticM Unit :=
  focus <| withMainContext do
    let g ← getMainGoal
    let target ← instantiateMVars (← g.getType)
    unless isWordBound target.cleanupAnnotations do
      throwError "fits: the goal is not a word-size bound `Fits w v` or `v < 2 ^ w`; use \
        `omega` for other arithmetic.{indentExpr target}"
    let mut baseFacts ← fitsHypotheses
    let found := baseFacts.size
    for t in (terms.map (·.getElems)).getD #[] do
      let e ← elabTerm t none
      let type ← unfoldFits (← instantiateMVars (← inferType e))
      baseFacts := baseFacts.push { userName := `this, type, value := e }
    let targetUnfolded ← unfoldFits target
    -- Stage 1: fast linear path (zero preprocessing overhead on simple bounds).
    let s1 ← saveState
    let fastFacts := baseFacts ++ (← powerFacts (baseFacts.map (·.type) |>.push targetUnfolded))
    let g1 ← g.replaceTargetDefEq targetUnfolded
    let (_, g1) ← g1.assertHypotheses fastFacts
    replaceMainGoal [g1]
    try
      evalTactic (← `(tactic| omega))
      return
    catch _ =>
      s1.restore
    -- Stage 2: inject targeted dominance facts for subexpressions in the goal and context.
    let domFacts ← dominanceFacts baseFacts targetUnfolded
    let allFacts := baseFacts ++ domFacts
    let g2 ← g.replaceTargetDefEq targetUnfolded
    let (allFVars, g2) ← g2.assertHypotheses allFacts
    replaceMainGoal [g2]
    try
      evalTactic (← `(tactic| omega))
    catch ex =>
      -- Stage 3: nonlinear `ℕ` product dominance + `omega` / cleaned `grind only` fallback.
      let s3 ← saveState
      if let some mulFacts ← g.withContext <|
          mulDominanceFacts? baseFacts domFacts targetUnfolded then
        let (mulFVars, g3) ←
          if mulFacts.isEmpty then pure (#[], g2) else g2.assertHypotheses mulFacts
        replaceMainGoal [g3]
        if !mulFacts.isEmpty then
          if (← try evalTactic (← `(tactic| omega)); pure true catch _ => pure false) then return
        if ← tryCleanGrindOnly g3 (allFVars ++ mulFVars) then return
        s3.restore
      let foundMsg := if found == 0 then m!"There is no hypothesis `Fits w v` in context."
        else m!"Hypotheses that mention `Fits`: {found}."
      throwError "fits: `omega` could not prove the bound. {foundMsg} Products are atoms, so give \
        bounds on them with `fits [h]`.\n{g2}\n{ex.toMessageData}"

elab_rules : tactic
  | `(tactic| fits $[[$terms,*]]?) => runFits terms

end Cslib.Tactic.Fits

end

public section

namespace Cslib.WordRAM

/-- `simp` procedure that rewrites a word-size bound `Fits w v` to `True` when `omega` proves it
from the hypotheses `Fits w' v'` in context and target-only dominance facts. `ram_eval` and
`ram_exact_eval` use it to decide which written values fit a word. -/
simproc_decl reduceFits (Fits _ _) := Cslib.Tactic.Fits.reduceFitsStep

end Cslib.WordRAM

end
