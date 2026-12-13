/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Tactic.PPT.Init
public import CslibFrontier.Tactic.PolyTime
public import CslibFrontier.Computability.Probabilistic.PPT.Capture
public import CslibFrontier.Computability.Probabilistic.Sampling
public import CslibFrontier.Computability.Probabilistic.Adaptive
public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Computability.Probabilistic.Memoize
public import CslibFrontier.Computability.Probabilistic.Oracle.Composition

/-!
# Certifying functional probabilistic programs

`ppt` combines the proved closed and oracle PPT rules with deterministic `polytime` automation.
Programs use ordinary `do` notation, captured inputs and conditionals with plain
`ComputableInPolyTime` guards (`cond`/`ite`). Named and local certificates are reused, and
tuple arguments are prepared with the shared routine-call matcher. Closed proofs supply the
uniform strict fair-coin machine contract of `IsPPTOn`; `IsPPT` goals and local certificates
expose the standard unary-parameter/word encoding automatically.

Unknown algorithms need certificates. Fair bits, uniform words with efficiently computed unary
lengths, memoized closed samplers and bounded loops with additive state growth polynomial in the
original input are certified here. General loop invariants use `IsPPTOn.iterate_spec`.

Strict oracle PPT goals (`IsOraclePPTOn`, `IsOraclePPT`) search with the `OraclePPT`, `PPT` and
`PolyTime` Aesop rule sets while keeping `simp` disabled on oracle goals so charged reply prefixes
(`List.take _ <$> ProbOracleComp.query _`) are never fused into surrounding maps or binds. Closed
PPT goals (`IsPPTOn`, `IsPPT`) likewise disable Aesop's built-in `norm simp`, while `PolyTime`'s
`simp_all` rules turn `dsimp`, `proj`, `iota`, and `zeta` back on for closed PPT goals (only
`zetaDelta` stays off, whereas all five were off before — needed so `CslibFrontierTests.MemoizePPT`
does not time out at `whnf`) and erase the monad-map fusion lemmas (`bind_map_left`,
`LawfulMonad.bind_pure_comp`, `Functor.map_map`, `LawfulMonad.map_map`, `map_bind`,
`PFunctor.FreeM.bind_pure_comp`, `PFunctor.FreeM.map_bind`) as well as core, custom, and
structure encoding-unfolding `@[simp]` lemmas so encoded samplers (`enc _ <$> sample _`) and
encoded arguments stay intact under `withEncodingGuard`. Before booting Aesop, `ppt`
keeps primitive encodings irreducible and tries bounded `fun_prop` directly
on eligible `IsPPTOn`/`IsOraclePPTOn` goals, falling back to Aesop without duplicating the root
search. Local
and structure-field oracle routine calls prepare tuple arguments with `IsOraclePPTOn.preprocess`;
`pure`, `ProbOracleComp.sample` and `IsOraclePPTOn.query_take` bridge to deterministic `PolyTime`,
closed `PPT`
and plain request/limit bounds; sequencing, captured maps, plain conditionals and bounded-growth
`OracleComp.iterate` loops search jointly. Handler substitution and general adaptive loop
invariants keep their explicit theorems (`IsOraclePPT.run_interpret_preprocess`,
`IsOraclePPTOn.iterate_spec`, `IsOraclePPTOn.iterateWith_spec`).

Before searching, `ppt [f, g]` unfolds the hinted definitions in the goal and inlines the `let`s
they expose. Every form also unfolds local encoding `let`s and adds the certificates stored in
fields of local structures as local facts, as `polytime` does.
On ordinary failure, `ppt` includes one failed compositional attempt when the backend has
reported one, as `polytime` does.

## Main definitions

* `ppt`: prove a closed or oracle encoded PPT certificate, searching with `[PPT, PolyTime]` on
  closed goals and `[OraclePPT, PPT, PolyTime]` (without `simp` on oracle goals) on oracle goals.

## References

Adapted from Cslib/Tactic/PPT.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`, using the common machine realization and tidy calculus.
-/

public section

namespace Cslib.Tactic.PPT

open Lean Meta Elab Tactic Probability

/-- Iteration of a strict oracle PPT step that never increases its encoded state needs no
additive growth constant. -/
theorem Internal.oracleIterate_of_length_le {Operation α σ : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {stateEncoding : σ ↪ List Bool}
    {initial : α → σ} {count : α → ℕ} {step : σ → FunctionOracleComp Operation σ}
    (hcount : Turing.MultiTapeTM.ComputableInPolyTime count input Turing.MultiTapeTM.encUnary)
    (hinitial : Turing.MultiTapeTM.ComputableInPolyTime initial input stateEncoding)
    (hstep : IsOraclePPTOn stateEncoding stateEncoding step)
    (hshrink : ∀ state, ∀ next ∈ OracleComp.support (step state),
      (stateEncoding next).length ≤ (stateEncoding state).length) :
    IsOraclePPTOn input stateEncoding
      (fun a => OracleComp.iterate (count a) step (initial a)) :=
  IsOraclePPTOn.iterate_of_bounded_growth hcount hinitial hstep (growth := 0)
    (by simpa only [Nat.add_zero] using hshrink)

attribute [aesop norm unfold (rule_sets := [PPT])] IsPPT

/-- Prepare local probabilistic routine calls through the same matcher as deterministic calls. -/
@[aesop unsafe 99% tactic (rule_sets := [PPT])]
private meta def pptKnownCall : Aesop.RuleTac :=
  Cslib.Tactic.applyKnownCall {
    predicate := ``IsPPTOn
    compositionRule := ``IsPPTOn.preprocess
    argumentBinder := `prepare
    certificateBinder := `hprogram
  }

/-- Expose named probabilistic certificates as search alternatives. -/
@[aesop unsafe 99% tactic (rule_sets := [PPT])]
private meta def pptCertificate : Aesop.RuleTac :=
  Cslib.Tactic.applyCertificates ``IsPPTOn

/-- Prepare local strict oracle PPT routine calls through `IsOraclePPTOn.preprocess`, sharing
the typed statement parser and local-call matcher with `polytime`, `logspace`, and closed `ppt`. -/
@[aesop unsafe 99% tactic (rule_sets := [OraclePPT])]
private meta def oraclePptKnownCall : Aesop.RuleTac :=
  Cslib.Tactic.applyKnownCall {
    predicate := ``IsOraclePPTOn
    compositionRule := ``IsOraclePPTOn.preprocess
    argumentBinder := `prepare
    certificateBinder := `hprogram
  }

/-- Whether `fn` is `List.take n` or `fun r => List.take n r`. -/
private meta def isListTakeFn (fn : Expr) : MetaM Bool := do
  if fn.isAppOf ``List.take then return true
  lambdaTelescope fn fun xs body =>
    return xs.size == 1 && body.isAppOfArity ``List.take 3 && body.getAppArgs[2]! == xs[0]!

/-- Select the primitive oracle bridge matching a syntactic or reducible program body. -/
private meta def oracleCertificateForBody? (body : Expr) : MetaM (Option Name) := do
  if body.isAppOf ``Pure.pure then
    return some ``Turing.MultiTapeTM.ComputableInPolyTime.isOraclePPTOn
  if body.isAppOf ``ProbOracleComp.sample then
    return some ``Cslib.Probability.IsPPTOn.isOraclePPTOn
  if body.isAppOfArity ``Functor.map 6 && body.getAppArgs[5]!.isAppOf ``ProbOracleComp.query then
    if ← isListTakeFn body.getAppArgs[4]! then
      return some ``Cslib.Probability.IsOraclePPTOn.query_take
  return none

/-- Bridge pure values, sampled closed programs and charged `List.take` oracle queries to their
plain subgoals so surrounding `PolyTime` and `PPT` rules can discharge them. -/
@[aesop unsafe 99% tactic (rule_sets := [OraclePPT])]
private meta def oraclePptCertificate : Aesop.RuleTac := fun input =>
  input.goal.withContext do
    let target := (← instantiateMVars (← input.goal.getType)).consumeMData
    let some stmt := Cslib.Tactic.parseEfficiencyStatement? target
      | throwError "expected an encoded-input oracle PPT goal"
    unless stmt.predicate == ``IsOraclePPTOn do
      throwError "expected an encoded-input oracle PPT goal"
    let program := stmt.program
    if program.hasExprMVar then throwError "the oracle program is not determined"
    let rule ← lambdaTelescope (← Core.betaReduce (← etaExpand program)) fun _ body => do
      if let some rule ← oracleCertificateForBody? body then return rule
      if let some rule ← oracleCertificateForBody? (← whnfR body) then return rule
      throwError "no primitive oracle PPT certificate for program head"
    let initial ← saveState
    try
      let goals ← (Lean.Elab.Tactic.run input.goal <|
          Term.withoutErrToSorry <| withoutRecover do
        liftMetaTactic fun goal => goal.applyConst rule).run'
      if ← goals.anyM fun g => return !(← isProp (← g.getType)) then
        throwError "oracle certificate left an undetermined data parameter"
      if ← Aesop.hasSorry (mkMVar input.goal) then
        throwError "certificate application contains an admitted premise"
      let subgoals ← goals.toArray.mapM (Aesop.mvarIdToSubgoal input.goal)
      let app : Aesop.RuleApplication := {
        goals := subgoals
        postState := ← saveState
        scriptSteps? := none
        successProbability? := none }
      initial.restore
      return ⟨#[app]⟩
    catch e =>
      initial.restore
      throw e

/-- Let compositional rules finish a closed PPT goal before exposing individual monadic binds. -/
@[aesop safe -20 tactic (rule_sets := [PPT])]
private meta def pptFunProp : TacticM Unit :=
  withMainContext <| Term.withoutErrToSorry <| withoutRecover do
    let target := (← instantiateMVars (← getMainTarget)).consumeMData
    let some stmt := Cslib.Tactic.parseEfficiencyStatement? target
      | throwError "expected an encoded-input PPT goal"
    unless stmt.predicate == ``IsPPTOn do throwError "expected an encoded-input PPT goal"
    if stmt.inputEncoding?.any (·.hasExprMVar) then
      throwError "input encoding is not yet determined"
    if ← Cslib.Tactic.isFailedFastPath then
      throwError "root goal already failed compositional fast path"
    Cslib.Tactic.PolyTime.Internal.funPropWithPlainBoundary 128

/-- Let plain compositional rules finish an oracle PPT goal before splitting binds, while
delegating top-level conditionals and `OracleComp.iterate` loops directly to their rules. -/
@[aesop safe -20 tactic (rule_sets := [OraclePPT])]
private meta def oraclePptFunProp : TacticM Unit :=
  withMainContext <| Term.withoutErrToSorry <| withoutRecover do
    let target := (← instantiateMVars (← getMainTarget)).consumeMData
    let some stmt := Cslib.Tactic.parseEfficiencyStatement? target
      | throwError "expected an encoded-input oracle PPT goal"
    unless stmt.predicate == ``IsOraclePPTOn do
      throwError "expected an encoded-input oracle PPT goal"
    if stmt.inputEncoding?.any (·.hasExprMVar) then
      throwError "input encoding is not yet determined"
    let program := stmt.program
    if (program.find? (·.isConstOf ``OracleComp.iterate)).isSome then
      throwError "oracle iterations use explicit loop rules"
    if (← Cslib.Tactic.withConditionalBody? program fun _ => pure true).isSome then
      throwError "conditional alternatives precede generic composition"
    if ← Cslib.Tactic.isFailedFastPath then
      throwError "root goal already failed compositional fast path"
    Cslib.Tactic.PolyTime.Internal.funPropWithPlainBoundary 128

attribute [program_certificate]
  Turing.MultiTapeTM.ComputableInPolyTime.isPPTOn
  isPPTOn_sampleList
  Turing.MultiTapeTM.ComputableInPolyTime.sampleList
  isPPTOn_uniform_bool
  IsPPTOn.memoize

/-- Expose monadic sequencing and captured maps to Aesop's joint search, retaining alternatives for
the intermediate encoding until both stages have been proved. -/
private meta def applyCaptured (predicate bindRule mapRule : Name) : TacticM Unit :=
  withMainContext <| Term.withoutErrToSorry <| withoutRecover do
    let target := (← Core.betaReduce (← instantiateMVars (← getMainTarget))).consumeMData
    let some stmt := Cslib.Tactic.parseEfficiencyStatement? target
      | throwError "expected an encoded-input {predicate} goal"
    unless stmt.predicate == predicate do
      throwError "expected an encoded-input {predicate} goal"
    let rule ← lambdaTelescope stmt.program fun _ body => do
      if body.isAppOf ``Bind.bind then return bindRule
      if body.isAppOf ``Functor.map then return mapRule
      throwError "expected probabilistic sequencing"
    liftMetaTactic fun goal => goal.applyConst rule

/-- Expose closed probabilistic sequencing and captured maps. -/
@[aesop unsafe 80% tactic (rule_sets := [PPT])]
private meta def pptCaptured : TacticM Unit :=
  applyCaptured ``IsPPTOn ``IsPPTOn.bind_with ``IsPPTOn.map_with

/-- Expose strict oracle probabilistic sequencing and plain captured maps. -/
@[aesop unsafe 80% tactic (rule_sets := [OraclePPT])]
private meta def oraclePptCaptured : TacticM Unit :=
  applyCaptured ``IsOraclePPTOn ``IsOraclePPTOn.bind_with ``IsOraclePPTOn.map_with

/-- Only a syntactic conditional can use branch selection. Trying these theorems on arbitrary
named programs can unfold their implementations during unification before certificate children
are explored. Named calls retain their existing alternative search. -/
private meta def applyConditional (predicate rule : Name) : TacticM Unit :=
  withMainContext <| Term.withoutErrToSorry <| withoutRecover do
    let target := (← instantiateMVars (← getMainTarget)).consumeMData
    let some stmt := Cslib.Tactic.parseEfficiencyStatement? target
      | throwError "expected an encoded-input {predicate} goal"
    unless stmt.predicate == predicate do
      throwError "expected an encoded-input {predicate} goal"
    let conditional? ← Cslib.Tactic.withConditionalBody? stmt.program
      fun _ => pure true
    unless conditional?.isSome do throwError "expected a conditional program"
    liftMetaTactic fun goal => goal.applyConst rule

/-- Closed Boolean branch selection with a plain polynomial-time condition. -/
@[aesop unsafe 80% tactic (rule_sets := [PPT])]
private meta def pptCond : TacticM Unit :=
  applyConditional ``IsPPTOn ``IsPPTOn.cond

/-- Closed proposition branch selection with a plain polynomial-time decision. -/
@[aesop unsafe 80% tactic (rule_sets := [PPT])]
private meta def pptIte : TacticM Unit :=
  applyConditional ``IsPPTOn ``IsPPTOn.ite

/-- Strict oracle Boolean branch selection with a plain polynomial-time condition. -/
@[aesop unsafe 80% tactic (rule_sets := [OraclePPT])]
private meta def oraclePptCond : TacticM Unit :=
  applyConditional ``IsOraclePPTOn ``IsOraclePPTOn.cond

/-- Strict oracle proposition branch selection with a plain polynomial-time decision. -/
@[aesop unsafe 80% tactic (rule_sets := [OraclePPT])]
private meta def oraclePptIte : TacticM Unit :=
  applyConditional ``IsOraclePPTOn ``IsOraclePPTOn.ite

/-- Loop rules inspect only an actual iteration, including reducible wrappers. Arbitrary named
programs must not unfold during loop-rule unification before their certificate children run. -/
private meta def applyIterate (predicate rule : Name) : TacticM Unit :=
  withMainContext <| Term.withoutErrToSorry <| withoutRecover do
    let target := (← instantiateMVars (← getMainTarget)).consumeMData
    let some stmt := Cslib.Tactic.parseEfficiencyStatement? target
      | throwError "expected an encoded-input {predicate} goal"
    unless stmt.predicate == predicate do
      throwError "expected an encoded-input {predicate} goal"
    let program ← Core.betaReduce (← etaExpand stmt.program)
    let iteration ← lambdaTelescope program fun _ body => do
      if body.isAppOf ``OracleComp.iterate then return true
      return (← whnfR body).isAppOf ``OracleComp.iterate
    unless iteration do throwError "expected a probabilistic iteration"
    liftMetaTactic fun goal => goal.applyConst rule

/-- Retain the nonincreasing-state closed iteration alternative at its original priority. -/
@[aesop unsafe 80% tactic (rule_sets := [PPT])]
private meta def pptIterateLength : TacticM Unit :=
  applyIterate ``IsPPTOn ``IsPPTOn.iterate_of_length_le

/-- Retain the fixed additive growth closed iteration alternative. -/
@[aesop unsafe 80% tactic (rule_sets := [PPT])]
private meta def pptIterateGrowth : TacticM Unit :=
  applyIterate ``IsPPTOn ``IsPPTOn.iterate_of_bounded_growth

/-- Retain captured closed iteration with its polynomial input-dependent growth obligation. -/
@[aesop unsafe 80% tactic (rule_sets := [PPT])]
private meta def pptIterateCaptured : TacticM Unit :=
  applyIterate ``IsPPTOn ``IsPPTOn.iterateWith_of_bounded_growth

/-- Nonincreasing-state strict oracle iteration. -/
@[aesop unsafe 80% tactic (rule_sets := [OraclePPT])]
private meta def oraclePptIterateLength : TacticM Unit :=
  applyIterate ``IsOraclePPTOn ``Internal.oracleIterate_of_length_le

/-- Constant additive-growth strict oracle iteration. -/
@[aesop unsafe 80% tactic (rule_sets := [OraclePPT])]
private meta def oraclePptIterateGrowth : TacticM Unit :=
  applyIterate ``IsOraclePPTOn ``IsOraclePPTOn.iterate_of_bounded_growth

/-- Captured strict oracle iteration with a polynomially bounded input-dependent growth
allowance. -/
@[aesop unsafe 80% tactic (rule_sets := [OraclePPT])]
private meta def oraclePptIterateCaptured : TacticM Unit :=
  applyIterate ``IsOraclePPTOn ``IsOraclePPTOn.iterateWith_of_bounded_growth

/-- Unfold parameterized PPT (`IsPPT`, `IsOraclePPT`) to its encoded-input form in the goal and
the hypotheses, and expose bundled `Finite Operation` facts from local `IsOraclePPTOn`
certificates when typeclass synthesis does not already find one. -/
private meta def unfoldOracleParameter : TacticM Unit := withMainContext do
  let parameterized := fun n => n == `Cslib.Probability.IsOraclePPT || n == `Cslib.Probability.IsPPT
  let mut goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let expanded ← deltaExpand target parameterized
  if expanded != target then goal ← goal.replaceTargetDefEq expanded
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type ← instantiateMVars decl.type
    let expanded ← deltaExpand type parameterized
    if expanded != type then goal ← goal.replaceLocalDeclDefEq decl.fvarId expanded
  let ops ← goal.withContext do
    let mut ops : Array Expr := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail || decl.isLet then continue
      let type ← instantiateMVars decl.type
      if type.isAppOfArity ``IsOraclePPTOn 7 then
        let opType := type.getAppArgs[0]!
        let finType ← mkAppM ``Finite #[opType]
        if (← synthInstance? finType).isNone then
          ops := ops.push (← mkAppM ``IsOraclePPTOn.finite_operations #[decl.toExpr])
    pure ops
  for proof in ops do
    let finType ← inferType proof
    let hasNow ← goal.withContext do pure (← synthInstance? finType).isSome
    unless hasNow do
      let (_, next) ← goal.note (← mkFreshUserName `finiteOp) proof
      goal := next
  replaceMainGoal [goal]

/-- Whether `type` is an oracle PPT goal (possibly under binders or conjunctions) whose `List.take`
reply prefixes must not be rewritten by `@[simp]` lemmas such as `Functor.map_map` or
`bind_map_left`. -/
private meta def hasOraclePPTGoal (type : Expr) : Bool :=
  Cslib.Tactic.PolyTime.Internal.hasGoalHead (fun n =>
    n == ``IsOraclePPTOn || n == `Cslib.Probability.IsOraclePPT) type

/-- Delegate a non-oracle subgoal to the `PolyTime` `TacticM Unit` rule `decl`. -/
private meta def runNonOraclePolyTimeSimp (decl : Name) : Aesop.RuleTac := fun input =>
  input.goal.withContext do
    if hasOraclePPTGoal (← instantiateMVars (← input.goal.getType)) then
      throwError "oracle PPT goals preserve query structure"
    Aesop.RuleTac.tacticM decl input

/-- `PolyTime` normalization simp skipped on oracle PPT goals so charged queries stay intact. -/
meta def Internal.nonOracleNormSimp : Aesop.RuleTac :=
  runNonOraclePolyTimeSimp ``Cslib.Tactic.PolyTime.Internal.polytimeNormSimp

/-- `PolyTime` fallback simp skipped on oracle PPT goals so charged queries stay intact. -/
meta def Internal.nonOracleSimpFallback : Aesop.RuleTac :=
  runNonOraclePolyTimeSimp ``Cslib.Tactic.PolyTime.Internal.polytimeSimpFallback

/-- Guard `PolyTime`'s custom simp rules against rewriting oracle PPT goals during oracle search,
while keeping full normalization on deterministic, closed PPT and arithmetic side goals. -/
private meta def oraclePolyTimeEnvironment (env : Environment) : MetaM Environment := do
  let (ext, _, _, _, _) ← Aesop.Frontend.getGlobalRuleSetData `PolyTime
  let state := ext.getState env
  let normRules ← Cslib.Tactic.PolyTime.Internal.patchUniqueRuleTac state.normRules
    (fun rule => rule.name.name == ``Cslib.Tactic.PolyTime.Internal.polytimeNormSimp)
    ``Internal.nonOracleNormSimp
    "expected one PolyTime norm simp rule"
  let unsafeRules ← Cslib.Tactic.PolyTime.Internal.patchUniqueRuleTac state.unsafeRules
    (fun rule => rule.name.name == ``Cslib.Tactic.PolyTime.Internal.polytimeSimpFallback)
    ``Internal.nonOracleSimpFallback
    "expected one PolyTime fallback simp rule"
  return Cslib.Tactic.modifyLocalScopedState ext env fun state =>
    { state with normRules, unsafeRules }

/-- PPT predicates kept irreducible during search so unification does not unfold machine
realizations when a rule, certificate, or hypothesis fails to match on its arguments. -/
private meta def foldedPPTPredicates : Array Name := #[``IsPPTOn, ``IsOraclePPTOn]

/-- Certify a closed or oracle probabilistic program using proved sampling, composition and
deterministic rules. Goals may be `IsPPTOn`, `IsPPT`, `IsOraclePPTOn` or `IsOraclePPT`.

`ppt [f, g]` first unfolds the definitions `f` and `g` in the goal. Like `polytime`, every form
replaces local encoding `let`s by their values and adds the certificates stored in fields of local
structures (`S.encrypt_ppt`, `hA.guess`, …) as local facts. -/
syntax (name := pptTactic) "ppt" (" [" ident,* "]")? : tactic

/-- Whether a prepared PPT goal can try `fun_prop` directly before booting `aesop`, matching the
eligibility guards of `pptFunProp` and `oraclePptFunProp`. -/
private meta def pptFastEligible (goal : MVarId) : MetaM Bool := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let some stmt := Cslib.Tactic.parseEfficiencyStatement? target | return false
  if stmt.predicate == ``IsPPTOn then
    return !stmt.inputEncoding?.any (·.hasExprMVar)
  if stmt.predicate == ``IsOraclePPTOn then
    if stmt.inputEncoding?.any (·.hasExprMVar) then return false
    if (stmt.program.find? (·.isConstOf ``OracleComp.iterate)).isSome then return false
    return (← Cslib.Tactic.withConditionalBody? stmt.program fun _ => pure true).isNone
  return false

/-- Elaborate `ppt`: prepare the goal and unfold `IsPPT`/`IsOraclePPT` before and after exposing
structure fields, try a bounded compositional fast path, and fall back to `[OraclePPT, PPT,
PolyTime]` (preserving query syntax) on oracle goals or `[PPT, PolyTime]` on closed goals (with
built-in `norm simp` disabled so monad-map fusion does not rewrite encoded samplers). -/
@[tactic pptTactic] meta def evalPPT : Tactic := fun stx => do
  let hints := match stx with
    | `(tactic| ppt [$hints,*]) => hints.getElems
    | _ => #[]
  unfoldOracleParameter
  Cslib.Tactic.prepareCertificateGoal hints
  unfoldOracleParameter
  let oracle := hasOraclePPTGoal (← instantiateMVars (← getMainTarget))
  Cslib.Tactic.PolyTime.Internal.withFailureHint "ppt" <|
      Cslib.Tactic.PolyTime.Internal.withPlainRuleMemo <|
      Cslib.Tactic.withIrreducibleConsts foldedPPTPredicates <|
      Cslib.Tactic.withEncodingGuard <|
      Cslib.Tactic.PolyTime.Internal.withFunPropFastPath pptFastEligible
          (fun ranRoot => do
            ranRoot.set true
            Cslib.Tactic.PolyTime.Internal.funPropWithPlainBoundary 128) do
      Cslib.Tactic.PolyTime.Internal.withPlainRuleCache do
        if oracle then
          let env ← oraclePolyTimeEnvironment (← getEnv)
          withEnv env do
            evalTactic (← `(tactic| solve |
              aesop
                (config :=
                  { terminal := true
                    enableSimp := false
                    assumptionTransparency := .reducible })
                (rule_sets := [OraclePPT, PPT, PolyTime])))
        else
          evalTactic (← `(tactic| solve |
            aesop
              (config :=
                { terminal := true
                  enableSimp := false
                  assumptionTransparency := .reducible })
              (rule_sets := [PPT, PolyTime])))

end Cslib.Tactic.PPT

end
