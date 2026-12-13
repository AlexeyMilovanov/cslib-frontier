/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Tactic.FunProp

/-!
# Preparing goals for certificate composition

The efficiency tactics `polytime`, `ppt`, `logspace`, `space` and `degree` share this preparation
before proof search: unfold only the program names supplied by the caller, inline literal `let`s in
the goal and local encoding `let`s, and expose the `fun_prop` certificates stored in local
structures and conjunctions. Program values and resource invariants stay explicit; preparation does
not add a computation rule or change a bound.

`withEncodingGuard` and `withoutEncodingGuard` provide the scoped `reducibilityExtraExt` encoding
guard shared by all five tactics, keeping primitive encodings `⟨fun a => …, _⟩ : α ↪ List Bool`
(and optional extra constants) folded during proof search without `withCanUnfoldPred` interpreter
overhead. `foldedEncodingSimpLemmas` and `withFunPropFastPath` provide encoding-aware `simp`
erasure and the pre-Aesop compositional fast path shared by `polytime`, `ppt`, and `logspace`.

## Main definitions

* `Cslib.Tactic.prepareCertificateGoal`: prepare a certificate goal and its local facts.
* `Cslib.Tactic.modifyLocalScopedState`: modify a scoped environment extension only in the current
  local search copy without logging to `Environment.declChangeLog`.
* `Cslib.Tactic.withEncodingGuard` / `Cslib.Tactic.withoutEncodingGuard`: mark primitive encodings
  (and optional extra constants) irreducible in the local search environment and restore standard
  unfolding for side-goal dischargers.
* `Cslib.Tactic.withIrreducibleConsts`: mark constants irreducible in the local search environment
  while isolating `Environment.synthCache`.
* `Cslib.Tactic.stripLets`: peel leading `let` bindings and metadata wrappers from an expression.
* `Cslib.Tactic.foldedEncodingSimpLemmas`: `@[simp]` lemmas unfolding encodings kept folded by
  `withEncodingGuard`.
* `Cslib.Tactic.matchLocalCertificate`: match a local certificate fact without leaving unassigned
  argument metavariables.
* `Cslib.Tactic.returnsEncoding` / `Cslib.Tactic.conclusionHeadName?`: syntactic predicates for
  encoding declarations and declaration conclusion heads.
* `Cslib.Tactic.withFunPropFastPath` / `Cslib.Tactic.isFailedFastPath`: try local certificates and
  bounded `fun_prop` before booting Aesop without repeating an unchanged root search on fallback.
-/

public section

namespace Cslib.Tactic

open Lean Meta in
/-- Whether a type is an encoding `α ↪ List Bool`, looking through reducible aliases. -/
private meta def isEncodingType (type : Expr) : MetaM Bool := do
  let type ← whnfR (← instantiateMVars type)
  unless type.isAppOfArity ``Function.Embedding 2 do return false
  let target ← whnfR type.getAppArgs[1]!
  unless target.isAppOfArity ``List 1 do return false
  return (← whnfR target.appArg!).isConstOf ``Bool

open Lean in
/-- Strip leading `let` bindings and metadata wrappers to inspect the underlying expression. -/
meta def stripLets : Expr → Expr
  | .letE _ _ _ b _ => stripLets b
  | .mdata _ e => stripLets e
  | e => e

open Lean Meta Elab Tactic in
/-- Replace local encoding `let`s by their values in the goal and in the hypotheses that mention
them, so that the spelled-out encodings of certificates and rules match. Other local definitions
keep their names. -/
private meta def unfoldEncodingLets : TacticM Unit := withMainContext do
  let mut lets : Array FVarId := #[]
  for decl in ← getLCtx do
    if decl.isLet && !decl.isImplementationDetail && (← isEncodingType decl.type) then
      lets := lets.push decl.fvarId
  if lets.isEmpty then return
  let mut goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  if target.hasAnyFVar lets.contains then
    goal ← goal.replaceTargetDefEq (← zetaDeltaFVars target lets)
  for decl in ← getLCtx do
    if decl.isImplementationDetail || decl.isLet then continue
    let type ← instantiateMVars decl.type
    if type.hasAnyFVar lets.contains then
      goal ← goal.replaceLocalDeclDefEq decl.fvarId (← zetaDeltaFVars type lets)
  replaceMainGoal [goal]

open Lean Meta in
/-- Whether a proposition, under its universal binders, is a `fun_prop` function property such
as a polynomial-time or PPT certificate. -/
private meta def isCertificateFact (type : Expr) : MetaM Bool :=
  forallTelescopeReducing type fun _ body => do
    return (← Mathlib.Meta.FunProp.getFunProp? (← instantiateMVars body)).isSome

open Lean Meta in
/-- The certificates stored in the fields of a structure value or proof, such as the `IsPPTOn`
fields of a scheme or of an admissibility structure, searching nested structures to `depth`. -/
private meta def fieldCertificates : Expr → Nat → MetaM (Array Expr)
  | _, 0 => return #[]
  | e, depth + 1 => do
    let type ← whnfR (← instantiateMVars (← inferType e))
    let some name := type.getAppFn.constName? | return #[]
    let env ← getEnv
    unless isStructure env name do return #[]
    let mut found := #[]
    for field in getStructureFieldsFlattened env name (includeSubobjectFields := false) do
      let some projection ← observing? (mkProjection e field) | continue
      let fieldType ← inferType projection
      if ← isProp fieldType then
        if ← isCertificateFact fieldType then
          found := found.push projection
          continue
      found := found ++ (← fieldCertificates projection depth)
    return found

open Lean Meta Elab Tactic in
/-- Add the certificates stored in fields of local structures (schemes, admissibility
structures, conjunctions) as local facts that composition can use directly. Facts already in
the context are not repeated. -/
private meta def exposeFieldCertificates : TacticM Unit := withMainContext do
  let mut goal ← getMainGoal
  for decl in ← getLCtx do
    if decl.isImplementationDetail || decl.isLet then continue
    for proof in ← fieldCertificates decl.toExpr 2 do
      let type ← inferType proof
      let known ← goal.withContext do
        (← getLCtx).anyM fun other => do
          if other.isImplementationDetail then return false
          withReducible <| isDefEq other.type type
      unless known do
        let (_, next) ← goal.note (← mkFreshUserName `field) proof
        goal := next
  replaceMainGoal [goal]

open Lean Meta in
/-- Whether `e`, under binders, `let`s and metadata, is an embedding `⟨_, _⟩ : α ↪ List Bool`. -/
private meta partial def isEncodingBody (e : Expr) : Bool :=
  match e.consumeMData with
  | .lam _ _ b _ | .letE _ _ _ b _ => isEncodingBody b
  | e => e.isAppOfArity ``Function.Embedding.mk 4 &&
      (e.getArg! 1).isAppOfArity ``List 1 && (e.getArg! 1).appArg!.isConstOf ``Bool

open Lean in
/-- Whether `type`, under universal binders, returns an encoding `α ↪ List Bool`. -/
meta partial def returnsEncoding (type : Expr) : Bool :=
  match type.consumeMData with
  | .forallE _ _ b _ => returnsEncoding b
  | e => e.isAppOfArity ``Function.Embedding 2 &&
      (e.getArg! 1).isAppOfArity ``List 1 && (e.getArg! 1).appArg!.isConstOf ``Bool

open Lean in
/-- Modify only the search's environment copy of a scoped extension, including during asynchronous
proof elaboration, without appending to `Environment.declChangeLog` (`log := .unlogged`).
Callers must restore the extension locally (via `withEnv` or `try`/`finally`); when `ext` has
`logWrites := true` (such as `reducibilityExtraExt`), callers must also isolate
`Environment.synthCache` across the temporary modification (or log the changed declarations) so
cached typeclass synthesis results cannot cross the unlogged state change in either direction. -/
meta def modifyLocalScopedState {α β σ : Type} (ext : ScopedEnvExtension α β σ)
    (env : Environment) (f : σ → σ) : Environment :=
  ext.ext.modifyState (asyncMode := .local) (log := .unlogged) env fun s =>
    match s.stateStack with
    | top :: stack =>
      { s with stateStack := { top with state := f top.state } :: stack }
    | [] => s

open Lean in
/-- Core primitive encodings kept folded during certificate search. Augmented dynamically with
primitive encodings referenced by the goal or local context (including through encoding aliases).
`Decidable.decide` is intentionally not folded: `isDefEq` must unfold it to unify compound `BEq`
instances such as `instBEqProd` with `instBEqOfDecidableEq`. -/
private meta def coreFoldedEncodings : Array Name := #[
  `Cslib.Encoding.encDelimited, `Cslib.Encoding.encBool, `Cslib.Encoding.encBits,
  `Cslib.Encoding.encNat, `Cslib.Encoding.encFin, `Cslib.Encoding.encFintype,
  `Cslib.Encoding.encSubsingleton, `Cslib.Encoding.encProd, `Cslib.Encoding.encSigma,
  `Cslib.Encoding.encSum, `Cslib.Encoding.encOption, `Cslib.Encoding.encList,
  `Turing.MultiTapeTM.encUnary, `Turing.MultiTapeTM.encSilentOption,
  `Turing.MultiTapeTM.encFinEnum, `Turing.MultiTapeTM.encFinite,
  `Turing.MultiTapeTM.encPi, `Turing.MultiTapeTM.encDPi, `Turing.MultiTapeTM.encOfEquiv,
  `Turing.MultiTapeTM.encBitString, `Turing.MultiTapeTM.encIntBin, `Turing.MultiTapeTM.encRat,
  `Turing.MultiTapeTM.encSign]

open Lean in
/-- `@[simp]` lemmas that unfold encodings kept irreducible by `coreFoldedEncodings` (plus
`Cslib.Encoding.length_encList`, which `Encodings.List` marks `simp low` beneath `encList_cons` so
erasing `encList_cons` alone must not let `length_encList` rewrite hypotheses into an incompatible
normal form on efficiency goals). Erased during definition-preserving normalization so `simp_all`
never rewrites a folded encoding into its body while `withEncodingGuard` prevents `isDefEq` from
re-unifying the two forms (for instance when one copy sits behind a local `let`). -/
private meta def coreFoldedEncodingSimpLemmas : Array Name := #[
  `Cslib.Encoding.encDelimited_apply, `Cslib.Encoding.encBool_apply,
  `Cslib.Encoding.encBits_apply, `Cslib.Encoding.encNat_apply,
  `Cslib.Encoding.encFin_eq_nil, `Cslib.Encoding.encFintype_eq_nil,
  `Cslib.Encoding.encSubsingleton_apply, `Cslib.Encoding.encProd_apply,
  `Cslib.Encoding.encSigma_apply, `Cslib.Encoding.encSum_inl, `Cslib.Encoding.encSum_inr,
  `Cslib.Encoding.encOption_none, `Cslib.Encoding.encOption_some,
  `Cslib.Encoding.encList_nil, `Cslib.Encoding.encList_cons, `Cslib.Encoding.encList_append,
  `Cslib.Encoding.length_encList,
  `Turing.MultiTapeTM.encDelimited_apply, `Turing.MultiTapeTM.encBool_apply,
  `Turing.MultiTapeTM.encUnit_apply, `Turing.MultiTapeTM.encBits_apply,
  `Turing.MultiTapeTM.coe_encBits,
  `Turing.MultiTapeTM.encNat_apply, `Turing.MultiTapeTM.encProd_apply,
  `Turing.MultiTapeTM.encSigma_apply, `Turing.MultiTapeTM.encUnary_apply,
  `Turing.MultiTapeTM.encSilentOption_none,
  `Turing.MultiTapeTM.encSilentOption_some,
  `Turing.MultiTapeTM.encPi_apply, `Turing.MultiTapeTM.encDPi_apply,
  `Turing.MultiTapeTM.encFinFn_apply, `Turing.MultiTapeTM.encOfEquiv_apply,
  `Turing.MultiTapeTM.encBitString_apply, `Turing.MultiTapeTM.encIntBin_apply,
  `Turing.MultiTapeTM.encRat_apply, `Turing.MultiTapeTM.encFinEnum_fin_apply]

open Lean Meta in
/-- Walk constants referenced by `target` or the local context (including local `let` values),
following encoding aliases (definitions returning `α ↪ List Bool` whose body is not itself
`Function.Embedding.mk`) up to 3 hops. Returns `(primitiveEncodings, nonCoreEncodings)`, where
`primitiveEncodings` have `Function.Embedding.mk` bodies and `nonCoreEncodings` are all non-core
definitions returning `α ↪ List Bool` (including `enc_structure`, `enc_inductive`, and custom
encodings). -/
private meta def collectGoalEncodings (target : Expr) : MetaM (Array Name × Array Name) := do
  let env ← getEnv
  let mut seen : Std.HashSet Name := {}
  let mut work : Array (Name × Nat) := #[]
  let pushConsts (e : Expr) (seen : Std.HashSet Name) (work : Array (Name × Nat)) :=
    e.foldConsts (seen, work) fun name (seen, work) =>
      if seen.contains name then (seen, work) else (seen.insert name, work.push (name, 3))
  (seen, work) := pushConsts (← instantiateMVars target) seen work
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      (seen, work) := pushConsts (← instantiateMVars decl.type) seen work
      if let some val := decl.value? then
        (seen, work) := pushConsts (← instantiateMVars val) seen work
  let mut primitive : Array Name := #[]
  let mut nonCore : Array Name := #[]
  let mut i := 0
  while i < work.size do
    let (name, depth) := work[i]!
    i := i + 1
    if let some (.defnInfo d) := env.find? name then
      if returnsEncoding d.type && !coreFoldedEncodings.contains name then
        nonCore := nonCore.push name
      if isEncodingBody d.value then
        primitive := primitive.push name
      else if depth > 0 && returnsEncoding d.type then
        (seen, work) := d.value.foldConsts (seen, work) fun c (seen, work) =>
          if seen.contains c then (seen, work) else (seen.insert c, work.push (c, depth - 1))
  return (primitive, nonCore)

open Lean Meta in
/-- Saved reducibility state from before `withEncodingGuard`, so side-goal dischargers can restore
standard unfolding in O(1). -/
private meta initialize unguardedReducibility :
    EnvExtension (Option (SMap Name ReducibilityStatus)) ←
  registerEnvExtension (pure none) (asyncMode := .local)

open Lean Meta in
/-- Mark `names` irreducible in the search's local environment copy. Because unfolding stays on
Lean's native `canUnfoldDefault` path (`customCanUnfoldPredicate? := none`), there is zero
interpreter overhead per `whnf`/`isDefEq` step and Lean's `whnf`/`isDefEq` caches remain active,
while aliases naming an encoding still unfold. -/
private meta def markIrreducible (env : Environment) (names : Array Name) : Environment :=
  modifyLocalScopedState reducibilityExtraExt env fun status =>
    names.foldl (init := status) fun status name =>
      if env.contains name then status.insert name .irreducible else status

open Lean Meta in
/-- Temporarily update `reducibilityExtraExt` and `unguardedReducibility` while isolating
`Environment.synthCache` across the transition: `action` runs with an empty persistent typeclass
cache (so pre-entry hits cannot cross the unlogged reducibility change), and exit restores the
saved reducibility state and persistent cache (rolling the cache back if `action` rolled the
environment back) while preserving auxiliary declarations added during `action`. -/
private meta def withLocalReducibility {m : Type → Type} [Monad m] [MonadEnv m] [MonadFinally m]
    {α : Type} (update : Environment → Environment) (action : m α) : m α := do
  let env ← getEnv
  let saved := reducibilityExtraExt.getState env
  let savedUnguarded := unguardedReducibility.getState env
  let savedSynthCache := env.synthCache
  try
    modifyEnv fun cur => (update cur).setSynthCache {}
    action
  finally
    modifyEnv fun cur =>
      let cur := cur.raiseRecordingConstGen env.recordingConstGen
      let restoredCache :=
        if cur.trackedGen < env.trackedGen ||
            cur.declChangeLog.size < env.declChangeLog.size ||
            cur.constGen < env.constGen then
          savedSynthCache.rollBack cur
        else
          savedSynthCache
      (unguardedReducibility.setState
        (modifyLocalScopedState reducibilityExtraExt cur fun _ => saved) savedUnguarded)
        |>.setSynthCache restoredCache

open Lean Meta in
/-- Run `action` with `names` marked irreducible in the local search environment, isolating
`Environment.synthCache` across the temporary reducibility change. -/
meta def withIrreducibleConsts {m : Type → Type} [Monad m] [MonadEnv m] [MonadFinally m]
    {α : Type} (names : Array Name) (action : m α) : m α :=
  withLocalReducibility (markIrreducible · names) action

open Lean Meta Elab Tactic in
/-- Run `action` without unfolding primitive encodings (and any additional constants in
`extraBlocked`). Idempotent when already active with no additional blocked constants. -/
meta def withEncodingGuard {α : Type} (action : TacticM α)
    (extraBlocked : Array Name := #[]) : TacticM α := do
  let env ← getEnv
  if (unguardedReducibility.getState env).isSome then
    if extraBlocked.isEmpty then action
    else withLocalReducibility (markIrreducible · extraBlocked) action
  else
    withMainContext do
      let saved := reducibilityExtraExt.getState env
      let names := coreFoldedEncodings ++ (← collectGoalEncodings (← getMainTarget)).1 ++
        extraBlocked
      withLocalReducibility
        (fun e => unguardedReducibility.setState (markIrreducible e names) (some saved)) action

open Lean Meta in
/-- Restore standard unfolding for side-goal dischargers (such as arithmetic, reflexivity/hypothesis
matching, and fallback `simp_all`). -/
meta def withoutEncodingGuard {m : Type → Type} [Monad m] [MonadEnv m] [MonadFinally m]
    {α : Type} (action : m α) : m α := do
  let some saved := unguardedReducibility.getState (← getEnv) | action
  withLocalReducibility
    (fun e => unguardedReducibility.setState
      (modifyLocalScopedState reducibilityExtraExt e fun _ => saved) none) action

open Lean Meta in
/-- `@[simp]` lemmas that unfold encodings kept irreducible by `withEncodingGuard` for `goal`:
both `coreFoldedEncodingSimpLemmas` and non-reducible `<enc>_apply` lemmas for non-core encodings
referenced in `goal`'s target or local context. -/
meta def foldedEncodingSimpLemmas (goal : MVarId) : MetaM (Array Name) := goal.withContext do
  let env ← getEnv
  let mut erased := coreFoldedEncodingSimpLemmas
  for enc in (← collectGoalEncodings (← goal.getType)).2 do
    if !(← isReducible enc) then
      let applyName := enc.appendAfter "_apply"
      if env.contains applyName then
        erased := erased.push applyName
  return erased

open Lean Meta in
/-- Apply an existing fact only when matching its conclusion determines every argument. -/
meta def matchLocalCertificate (fact : Expr) (target : Expr) : MetaM (Option Expr) := do
  let (xs, _, conclusion) ← forallMetaTelescope (← inferType fact)
  unless ← isDefEq conclusion target do return none
  let args ← xs.mapM instantiateMVars
  if args.any Expr.hasExprMVar then return none
  return some (mkAppN fact args)

open Lean in
/-- Strip leading universal binders to inspect the head constant of a declaration's conclusion. -/
meta partial def conclusionHeadName? (type : Expr) : Option Name :=
  match type.consumeMData with
  | .forallE _ _ b _ => conclusionHeadName? b
  | e => e.getAppFn.constName?

open Lean Meta in
/-- Try closing `goal` directly from a local hypothesis or local implication whose premises are
satisfied by local facts, using reducible transparency only. Preserves Aesop's preference for
local assumptions and implications before global `fun_prop` theorems. -/
private meta def tryLocalCertificate (goal : MVarId) : MetaM Bool := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let some targetHead := target.getAppFn.constName? | return false
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    unless conclusionHeadName? decl.type == some targetHead do continue
    let saved ← saveState
    let ok ← withReducible do
      let (xs, _, conclusion) ← forallMetaTelescope decl.type
      unless ← isDefEq conclusion target do return false
      for x in xs do
        let x' ← instantiateMVars x
        if x'.isMVar then
          let xType ← instantiateMVars (← inferType x')
          unless ← isProp xType do return false
          let mut found := false
          for other in lctx do
            if other.isImplementationDetail || other.fvarId == decl.fvarId then continue
            let savedInner ← saveState
            if let some proof ← matchLocalCertificate other.toExpr xType then
              if ← isDefEq x' proof then
                found := true
                break
            savedInner.restore
          unless found do return false
      let args ← xs.mapM instantiateMVars
      if args.any Expr.hasExprMVar then return false
      goal.assign (mkAppN decl.toExpr args)
      return true
    if ok then return true
    saved.restore
  return false

open Lean Meta in
/-- Snapshot `(target, local decl types and let-values)` of a root goal whose pre-Aesop `fun_prop`
fast path ran directly on the root and failed, so Aesop's `fun_prop` rule skips repeating the
identical search on an unchanged root. -/
private meta initialize failedFastPathSnapshot :
    EnvExtension (Option (Expr × Array (Expr × Option Expr))) ←
  registerEnvExtension (pure none) (asyncMode := .local)

open Lean Meta in
/-- Capture `(target, local decl types and let-values)` of `goal` for fast-path deduplication. -/
private meta def captureGoalSnapshot (goal : MVarId) :
    MetaM (Expr × Array (Expr × Option Expr)) :=
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let mut decls : Array (Expr × Option Expr) := #[]
    for decl in ← getLCtx do
      unless decl.isImplementationDetail do
        decls := decls.push (← instantiateMVars decl.type, ← decl.value?.mapM instantiateMVars)
    return (target, decls)

open Lean Meta Elab Tactic in
/-- Whether the current goal matches the snapshot of a just-failed pre-Aesop fast path. -/
meta def isFailedFastPath : TacticM Bool := withMainContext do
  let some (savedTarget, savedDecls) := failedFastPathSnapshot.getState (← getEnv)
    | return false
  let (target, decls) ← captureGoalSnapshot (← getMainGoal)
  return target == savedTarget && decls == savedDecls

open Lean Meta in
/-- Whether `goal`'s target or local context contains any unassigned expression metavariable.
Skipping the pre-Aesop fast path on such goals preserves Aesop's local-certificate priority for
encoding metavariables and Aesop's dropped-metavariable handling for local-context metavariables. -/
private meta def goalHasExprMVar (goal : MVarId) : MetaM Bool := goal.withContext do
  if (← instantiateMVars (← goal.getType)).hasExprMVar then return true
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      if (← instantiateMVars decl.type).hasExprMVar then return true
      if let some val := decl.value? then
        if (← instantiateMVars val).hasExprMVar then return true
  return false

open Lean Meta Elab Tactic in
/-- Try local certificates and `attempt` on the main goal (leaving sibling goals untouched) before
booting `aesop`. `attempt` sets `ranRootFunProp` to `true` only when it invokes `fun_prop` directly
on the unmodified root goal. On success, return immediately without running `fallback`. On failure,
restore tactic state and run `fallback` (suppressing duplicate root `fun_prop` only when
`ranRootFunProp` was set). When `hintExt` is supplied, fast-path diagnostic hints are isolated in a
separate reference and propagated only if `fallback` fails without recording a more specific
subterm hint. -/
meta def withFunPropFastPath (eligible : MVarId → MetaM Bool)
    (attempt : IO.Ref Bool → TacticM Unit) (fallback : TacticM Unit)
    (hintExt : Option (EnvExtension (Option (IO.Ref (Option String)))) := none) :
    TacticM Unit := do
  let goal ← getMainGoal
  if (← goalHasExprMVar goal) || !(← eligible goal) then
    fallback
    return
  let saved ← saveState
  let fastHint ← IO.mkRef (none : Option String)
  let ranRootFunProp ← IO.mkRef false
  let env ← getEnv
  let attemptEnv := match hintExt with
    | some ext => ext.setState env (some fastHint)
    | none => env
  let ok ←
    try
      withEnv attemptEnv <|
        Term.withoutErrToSorry <| withoutRecover <| focus do
          if ← tryLocalCertificate (← getMainGoal) then
            replaceMainGoal []
          else
            attempt ranRootFunProp
      pure true
    catch _ =>
      saved.restore
      pure false
  if ok then return
  let env ← getEnv
  let fallbackEnv ←
    if ← ranRootFunProp.get then
      let snap ← captureGoalSnapshot goal
      pure (failedFastPathSnapshot.setState env (some snap))
    else
      pure env
  try
    withEnv fallbackEnv fallback
  catch ex =>
    if let some ext := hintExt then
      if let some outerHint := ext.getState (← getEnv) then
        if (← outerHint.get).isNone then
          if let some msg ← fastHint.get then
            outerHint.set (some msg)
    throw ex

open Lean Meta Elab Tactic in
/-- Prepare a certificate goal: unfold the hinted definitions in order (as `unfold` does, so an
outer definition precedes any inner one it exposes and a name not occurring at its turn fails),
optionally inline literal `let`s in the goal when `zetaReduceGoal` is `true`, unfold local
encoding `let`s, and expose certificates stored in fields of local structures. Inlining does not
unfold named programs or change their certificate lookup. -/
meta def prepareCertificateGoal (hints : Array Ident) (zetaReduceGoal : Bool := true) :
    TacticM Unit := do
  unless hints.isEmpty do
    evalTactic (← `(tactic| unfold $hints*))
  if zetaReduceGoal then
    liftMetaTactic1 fun goal => do
      goal.replaceTargetDefEq (← zetaReduce (← instantiateMVars (← goal.getType))
        (zetaDelta := !hints.isEmpty))
  unfoldEncodingLets
  exposeFieldCertificates

end Cslib.Tactic
