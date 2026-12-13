/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Aesop
public import Mathlib.Tactic.FunProp

/-!
# Shared rule sets and named efficiency certificates

`polytime` searches the Aesop rule set `PolyTime`. A certificate for a named program is registered
with `@[program_certificate]`. Certificates are indexed by their efficiency predicate and by the
constant at the head of the program, looking through an output encoding. A goal's certificates
are looked up using its own program head, so similarly implemented algorithms do not unfold into
each other's rules.
Certificates are also registered with `fun_prop`, reusing any existing global registration, so the
same annotation supports calls inside larger functional programs without duplicating search rules.
Parameterized `IsPPT` certificates are uncurried to the definitionally equal `IsPPTOn` statement
before registration, keeping both tactic interfaces on the same encoded-input contract.

The certificate index is adapted from the cslib `crypto` branch. The computation predicates use
separate input and output encodings. `Tactic.PPT` combines the `PPT` and `PolyTime`
rule sets for closed probabilistic programs; machine witnesses remain behind their certificates.

## Main definitions

* `program_certificate`: register a named efficiency theorem before its implementation unfolds.
* `Cslib.Tactic.EfficiencyKey`: the named predicate/program/encoding lookup key.
* `Cslib.Tactic.EfficiencyStatement`: typed view of a supported efficiency goal or hypothesis.

Aesop's index cannot see inside the program, which is a function, so the lookup is a single tactic
rule for each efficiency predicate rather than one `apply` rule for each certificate. The runtime
Aesop rule matchers live in `CslibFrontier.Tactic.PolyTime.CertificateRules` so attribute
registration stays independent of `CslibFrontier.Tactic.LogSpace.Init`.

## References

Adapted from Cslib/Tactic/PolyTime/Init.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`, sharing routine-call matching between both tactics.
-/

public section

declare_aesop_rule_sets [PolyTime, PPT]

end

public meta section

open Lean Meta Elab Tactic

namespace Cslib.Tactic

/-- Inspect an ordinary conditional under its function binders, including reducible aliases.
The callback runs while those binders are in scope; no expression with escaped fvars is returned
by the recognizer itself. Named opaque programs are not unfolded. -/
def withConditionalBody? {α : Type} (program : Expr)
    (inspect : Expr → MetaM α) : MetaM (Option α) := do
  let program ← Core.betaReduce (← etaExpand program)
  lambdaTelescope program fun _ body => do
    let body ← if body.isAppOf ``ite then pure body else whnfR body
    if body.isAppOf ``ite then return some (← inspect body)
    return none

/-- The constant naming a program body, and whether it was found under an output encoding. An
application of an encoding is looked through, and so is `List.replicate n true`, the simp-normal
form of a unary encoding. -/
def programHead? (body : Expr) : Option (Name × Bool) :=
  let body := body.consumeMData
  if body.isAppOf `DFunLike.coe then
    body.getAppArgs.back!.consumeMData.getAppFn.constName?.map (·, true)
  else if body.isAppOfArity ``List.replicate 3 && body.getAppArgs.back!.isConstOf ``Bool.true then
    body.getAppArgs[1]!.consumeMData.getAppFn.constName?.map (·, true)
  else
    body.getAppFn.constName?.map (·, false)

/-- The lookup key for a named efficiency certificate. -/
structure EfficiencyKey where
  /-- The efficiency predicate, with `IsPPT` canonicalized to `IsPPTOn`. -/
  predicate : Name
  /-- The constant at the head of the certified program. -/
  program : Name
  /-- Whether the program result is immediately passed through its output encoding. -/
  encoded : Bool
  deriving Inhabited, BEq, Hashable, Repr

/-- Typed view of a supported efficiency statement (`ComputableInPolyTime`,
`ComputableInLogSpace`, `IsPPTOn`, `IsPPT`, or `IsOraclePPTOn`). Positional argument extraction is
confined to `parseEfficiencyStatement?` so certificate indexing, local-call matching, and tactic
dispatch share one checked representation. -/
structure EfficiencyStatement where
  /-- The head constant of the statement as written. -/
  predicate : Name
  /-- The canonical certificate-table predicate (`IsPPT` canonicalizes to `IsPPTOn`), or `none`
  for predicates not indexed in `certificateExt` (such as `IsOraclePPTOn`). -/
  keyPredicate? : Option Name
  /-- The encoded input domain type, when the predicate carries an explicit input encoding. -/
  domain? : Option Expr
  /-- The input encoding `α ↪ List Bool`, when explicit. -/
  inputEncoding? : Option Expr
  /-- The output encoding `β ↪ List Bool`. -/
  outputEncoding : Expr
  /-- The program expression being certified. -/
  program : Expr

/-- Expected full application arity of each supported efficiency predicate. -/
private def expectedEfficiencyArity? (predicate : Name) : Option Nat :=
  if predicate == `Turing.MultiTapeTM.ComputableInPolyTime ||
      predicate == `Turing.MultiTapeTM.ComputableInLogSpace ||
      predicate == `Cslib.Probability.IsPPTOn then
    some 5
  else if predicate == `Cslib.Probability.IsPPT then
    some 3
  else if predicate == `Cslib.Probability.IsOraclePPTOn then
    some 7
  else
    none

/-- Parse a supported efficiency statement into its named components, confining raw argument
positions to one place. Returns `none` when `statement` is not a fully applied supported
predicate. -/
def parseEfficiencyStatement? (statement : Expr) : Option EfficiencyStatement := do
  let statement := statement.consumeMData
  let predicate ← statement.getAppFn.constName?
  let args := statement.getAppArgs
  if predicate == `Turing.MultiTapeTM.ComputableInPolyTime ||
      predicate == `Turing.MultiTapeTM.ComputableInLogSpace then
    guard (args.size == 5)
    return {
      predicate
      keyPredicate? := some predicate
      domain? := some args[0]!
      inputEncoding? := some args[3]!
      outputEncoding := args[4]!
      program := args[2]! }
  if predicate == `Cslib.Probability.IsPPTOn then
    guard (args.size == 5)
    return {
      predicate
      keyPredicate? := some predicate
      domain? := some args[0]!
      inputEncoding? := some args[2]!
      outputEncoding := args[3]!
      program := args[4]! }
  if predicate == `Cslib.Probability.IsPPT then
    guard (args.size == 3)
    return {
      predicate
      keyPredicate? := some `Cslib.Probability.IsPPTOn
      domain? := none
      inputEncoding? := none
      outputEncoding := args[1]!
      program := args[2]! }
  if predicate == `Cslib.Probability.IsOraclePPTOn then
    guard (args.size == 7)
    return {
      predicate
      keyPredicate? := none
      domain? := some args[1]!
      inputEncoding? := some args[4]!
      outputEncoding := args[5]!
      program := args[6]! }
  none

/-- Parse a supported efficiency statement, throwing a diagnostic if the predicate is unsupported or
applied to the wrong number of arguments. -/
def parseEfficiencyStatement (statement : Expr) : MetaM EfficiencyStatement := do
  let statement := statement.consumeMData
  let some predicate := statement.getAppFn.constName?
    | throwError "expected an efficiency statement"
  if let some parsed := parseEfficiencyStatement? statement then
    return parsed
  if let some expectedArity := expectedEfficiencyArity? predicate then
    throwError "malformed `{predicate}` efficiency statement: expected {expectedArity} \
      arguments, got {statement.getAppArgs.size}"
  throwError "unsupported efficiency predicate `{predicate}` for `program_certificate`; \
    expected TM polynomial time or logarithmic space, or PPT"

/-- The efficiency predicate and program head of an efficiency statement, and whether the program
returns its result under an encoding. `IsPPT` statements are indexed under `IsPPTOn`, which they
unfold to. A certificate stated under an encoding only applies to goals stated the same way. -/
def efficiencyKey (statement : Expr) : MetaM EfficiencyKey := do
  let statement ← parseEfficiencyStatement statement
  let some keyPredicate := statement.keyPredicate?
    | throwError "unsupported efficiency predicate `{statement.predicate}` for \
        `program_certificate`; expected TM polynomial time or logarithmic space, or PPT"
  let program ← Core.betaReduce (← etaExpand statement.program)
  let some (head, encoded) ← lambdaTelescope program fun _ body => pure (programHead? body)
    | throwError "the program body is not an application of a constant"
  return { predicate := keyPredicate, program := head, encoded }

/-- Expose parameterized PPT in a certificate's premises and conclusion for encoded-input
automation. The generated theorem is definitionally the original proof. -/
private def encodedCertificate (declName : Name) : MetaM Name := do
  let info ← getConstInfo declName
  let type ← deltaExpand info.type (· == `Cslib.Probability.IsPPT)
  if type == info.type then return declName
  let name ← mkFreshUserName (declName ++ `_pptOn)
  addDecl <| .thmDecl {
    name
    levelParams := info.levelParams
    type
    value := mkConst declName (info.levelParams.map Level.param) }
  return name

/-- Registered certificates, indexed by efficiency predicate and program head. Each certificate
carries the hypotheses to solve as soon as it is applied. -/
initialize certificateExt : SimpleScopedEnvExtension (EfficiencyKey × Name × Array Name)
    (Std.HashMap EfficiencyKey (Array (Name × Array Name))) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun certificates (key, entry) =>
      certificates.insert key ((certificates.getD key #[]).push entry)
    initial := {}
  }

/-- Check persistent entries rather than the active index: a local or scoped registration must
not suppress a registration that remains available after leaving its scope. -/
private def hasGlobalEntry {α σ : Type} (ext : SimpleScopedEnvExtension α σ)
    (name : α → Name) (decl : Name) : CoreM Bool := do
  let state := ext.ext.toEnvExtension.getState (← getEnv)
  let isEntry : ScopedEnvExtension.Entry α → Bool
    | .global entry => name entry == decl
    | .scoped _ _ => false
  return state.state.newEntries.any isEntry || state.importedEntries.any (·.any isEntry)

open Mathlib.Meta.FunProp in
/-- Preserve an existing `fun_prop` entry, including its priority. Distinct certificates for the
same function are still registered independently. -/
private def hasGlobalFunProp (decl : Name) : CoreM Bool := do
  return (← hasGlobalEntry functionTheoremsExt (·.thmOrigin.name) decl) ||
    (← hasGlobalEntry lambdaTheoremsExt (·.thmName) decl) ||
    (← hasGlobalEntry morTheoremsExt (·.thmName) decl) ||
    (← hasGlobalEntry transitionTheoremsExt (·.thmName) decl)

/-- `@[program_certificate]` registers an efficiency certificate for `polytime`, `logspace`
and `ppt`. Its conclusion must be a `ComputableInPolyTime`,
`ComputableInLogSpace`, `IsPPTOn` or `IsPPT` statement. The indexed argument must apply
a constant, possibly under an output encoding. Other predicates are rejected rather than indexed
by an unrelated final argument. Word-RAM efficiency statements are `fun_prop` predicates; tag
their certificates `@[fun_prop]` instead.
Certificates are also registered with `fun_prop` for use in larger compositions, unless the same
declaration already has a global registration.

`@[program_certificate h₁ … hₙ]` additionally solves the hypotheses `h₁ … hₙ` immediately after the
certificate is applied. This is needed when such a hypothesis determines an encoding that other
hypotheses mention, so that proof search does not reach those goals with the encoding unknown.
Each `hᵢ` must match a distinct hypothesis binder name of the certificate; unknown, non-hypothesis
or duplicate names are rejected at registration time. -/
syntax (name := programCertificate) "program_certificate" (ppSpace ident)* : attr

/-- Validate eager premise names against a certificate's `Prop` hypotheses at registration time,
so a misspelt, non-hypothesis or duplicate name fails immediately instead of silently disabling
the certificate at every application. -/
private def validateEagerPremises (declName : Name) (xs : Array Expr) (eager : Array Name) :
    MetaM Unit := do
  if eager.isEmpty then return
  let mut propBinders : Array Name := #[]
  let mut allBinders : Array Name := #[]
  for x in xs do
    let decl ← x.fvarId!.getDecl
    let userName := decl.userName
    allBinders := allBinders.push userName
    if ← isProp decl.type then
      propBinders := propBinders.push userName
  let namedProps := propBinders.filter fun n => !n.isAnonymous && !n.hasMacroScopes
  let availMsg : MessageData :=
    if namedProps.isEmpty then m!"none"
    else MessageData.joinSep (namedProps.toList.map fun n => m!"`{n}`") ", "
  let shownDecl := privateToUserName declName
  let mut seen : Array Name := #[]
  for name in eager do
    if seen.contains name then
      throwError "duplicate eager premise `{name}` for `program_certificate` on `{shownDecl}`"
    seen := seen.push name
    unless propBinders.contains name do
      if allBinders.contains name then
        throwError "eager premise `{name}` for `program_certificate` on `{shownDecl}` is not a \
          hypothesis; available hypotheses: {availMsg}"
      else
        throwError "unknown eager premise `{name}` for `program_certificate` on `{shownDecl}`; \
          available hypotheses: {availMsg}"

initialize registerBuiltinAttribute {
  name := `programCertificate
  descr := "an efficiency certificate indexed by predicate and program head"
  applicationTime := .afterCompilation
  add := fun declName stx kind => do
    unless stx.isOfKind ``programCertificate do throwUnsupportedSyntax
    let eager := stx[1].getArgs.map (·.getId)
    let (certificate, key) ← MetaM.run' do
      let certificate ← encodedCertificate declName
      let key ← forallTelescope (← getConstInfo certificate).type fun xs conclusion => do
        let key ← efficiencyKey conclusion
        validateEagerPremises declName xs eager
        return key
      return (certificate, key)
    if key.predicate == `Turing.MultiTapeTM.ComputableInPolyTime ||
        key.predicate == `Turing.MultiTapeTM.ComputableInLogSpace ||
        key.predicate == `Cslib.Probability.IsPPTOn then
      unless ← hasGlobalFunProp certificate do
        Attribute.add certificate `fun_prop .missing kind
    certificateExt.add (key, certificate, eager) kind
}

end Cslib.Tactic
