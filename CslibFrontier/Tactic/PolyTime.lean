/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
public meta import CslibFrontier.Tactic.PolyTime.CertificateRules
public meta import CslibFrontier.Tactic.PolyTime.PlainBoundary
public import CslibFrontier.Tactic.PolyTime.Simp
public import CslibFrontier.Tactic.PolyTime.ControlFlow
public meta import CslibFrontier.Tactic.CertificatePreparation

/-!
# Synthesizing polynomial-time certificates

Adapted from the cslib `crypto` branch: named certificates are tried before their implementations
are unfolded. `fun_prop` handles composition; Aesop chooses loop rules and uses local growth
contracts. Certificates use fixed machines and independent polynomial resource
bounds across all encoded inputs. Plain search applies plain statements directly; it does not
lower a goal or restate its hypotheses tidily. Unknown algorithms still require certificates.
On ordinary failure, `polytime` includes one failed compositional attempt when the backend has
reported one. This is a search hint, not a claim that the subterm is uncomputable. Resource-limit
and interrupt exceptions are unchanged.

Plain search excludes rules that would start search in the internal tidy calculus. Whether an
imported rule is excluded is decided once per file and shared by later calls (#1155); rules of
the current module are classified by each call. Filtered `fun_prop` theorem and property tables
are cached once per invocation (recomputing only if declarations or `fun_prop` tables change
mid-tactic) and reused across constructor leaves, fast-path fallback, and Aesop nodes (#5976).
During search, primitive encodings (`⟨_, _⟩ : α ↪ List Bool`) and certified non-upstream program
definitions stay irreducible in the local environment copy so failed unifications never unfold
enumerations, encoding bodies, or already-certified programs; arithmetic and fallback `simp_all`
side-goal dischargers restore standard unfolding. On plain goals without top-level conditionals,
loops, or uncertified projections of conditionals or constructors, `polytime` first peels top-level
constructors (`++`, `::`, `Prod.mk`) and tries `fun_prop` directly (reusing its cache across
sibling leaves) before booting Aesop, falling back to Aesop without repeating an unchanged root
`fun_prop` call.

Goal preparation, shared with `ppt`, `logspace` and `space`, runs before the search.
`polytime [f, g]` unfolds the hinted definitions in the goal and inlines the `let`s they expose.
Every form replaces local encoding
`let`s (`let E := encProd encUnary encBits`) by their values in the goal and the hypotheses, and
adds the certificates stored in fields of local structures (a scheme's `S.decrypt_polyTime`, an
admissibility hypothesis's `h.guess`, a conjunction's components) as local facts.

## Main definitions

* `polytime`: prove a polynomial-time certificate using the `PolyTime` Aesop rule set.
* `Cslib.Tactic.prepareCertificateGoal`: the preparation shared by efficiency tactics.

## References

Adapted from Cslib/Tactic/PolyTime.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`; deterministic search consumes the canonical
plain calculus.
-/

public section

namespace Cslib.Tactic.PolyTime

open Turing.MultiTapeTM

@[aesop safe apply (rule_sets := [PolyTime])]
private theorem plainBoolNot {α : Type} {encIn : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) :
    ComputableInPolyTime (fun a => !(f a)) encIn encBool :=
  ComputableInPolyTime.bool_not.comp hf

-- Fix the pair-valued function before selecting its component encoding conversion.
attribute [aesop unsafe 80% apply (rule_sets := [PolyTime])]
  ComputableInPolyTime.fstWithEncoding ComputableInPolyTime.sndWithEncoding

attribute [aesop safe apply (rule_sets := [PolyTime])] ComputableInPolyTime.of_finite

-- A range fixes its element and list encodings before a joint fold certificate checks the
-- callback and the list interfaces. Keep this assignment as a backtrackable alternative.
attribute [aesop unsafe 95% apply (rule_sets := [PolyTime])] ComputableInPolyTime.range

-- Boolean scans hide the element encoding in their result. Resolve the list certificate before
-- searching for a joint callback certificate, including when the callback captures local values.
attribute [program_certificate hlist]
  ComputableInPolyTime.anyWithInput ComputableInPolyTime.allWithInput
  ComputableInPolyTime.findWithInput
  ComputableInPolyTime.filterWithInput
  ComputableInPolyTime.mapWithInput ComputableInPolyTime.flatMapWithInput
  ComputableInPolyTime.countPWithInput
  ComputableInPolyTime.bitsGetElem?
  ComputableInPolyTime.mapToBitsWithInput
  ComputableInPolyTime.bitsFoldlWithInput
attribute [program_certificate] ComputableInPolyTime.bitsStrictMajorityWithInput

-- Binary combinators (`&&`, binary `*`, `decide (_ = _)`) are decomposed only by the low-priority
-- `polytimeCombinator` fallback below so `fun_prop` and named certificates stay primary and the
-- `@[fun_prop]` scopes of `PolyTime.Captured` and `PolyTime.Nat.Binary` are preserved.

-- Option eliminators, defaults, and maps hide the payload encoding in their result. Resolve the
-- option subterm first so Aesop can handle conditionals, loops, or nested eliminators inside their
-- branches.
attribute [program_certificate hvalue]
  ComputableInPolyTime.optionElimWithInput
  ComputableInPolyTime.optionGetDWithInput
  ComputableInPolyTime.optionMapWithInput

-- Expose inner table and loop obligations to Aesop when composition alone cannot finish them.
attribute [program_certificate hvalues] ComputableInPolyTime.pi_update'
attribute [program_certificate]
  ComputableInPolyTime.bitsReverseWithInput ComputableInPolyTime.listReverseWithInput

-- Joint computation resolves the list and accumulator encodings before the growth contract
-- uses them. Each conjunction retains the evidence that must agree on those choices.
attribute [program_certificate hcompute hbound]
  ComputableInPolyTime.foldlWithInput_of_bounded_growth
attribute [program_certificate hbound]
  ComputableInPolyTime.iterateWithInput_of_bounded_growth

-- Computed finite tables use the ordinary application rule. Its function-valued head cannot
-- be registered as a `fun_prop` theorem, so Aesop supplies this closure step.
attribute [aesop unsafe 75% apply (rule_sets := [PolyTime])]
  ComputableInPolyTime.pi_apply'

namespace Internal

/-- Convert a unary natural certificate into a binary `encNat` certificate via `unary_to_binary`. -/
theorem plain_unary_to_binary {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime f encIn encNat :=
  ComputableInPolyTime.unary_to_binary.comp hf

/-- Unary lookup on a framed list, registered in `certificateExt` without adding a duplicate
`fun_prop` rule (`fun_prop` already has polymorphic `ComputableInPolyTime.getElem?` and
`bitsGetElem?`), so Aesop resolves `hlist` (and therefore `encA`) before certifying option
eliminators without shadowing `bitsGetElem?` in `fun_prop`. -/
theorem plain_getElem?_list {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {list : γ → List α} {index : γ → ℕ}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hindex : ComputableInPolyTime index encIn encUnary) :
    ComputableInPolyTime (fun x => (list x)[index x]?) encIn (encSilentOption encA) :=
  ComputableInPolyTime.getElem? hlist hindex

open Lean Meta Elab Command in
local elab "register_plain_getElem?_list" : command => do
  let key ← liftTermElabM do
    forallTelescope (← getConstInfo ``plain_getElem?_list).type fun _ conclusion =>
      Cslib.Tactic.efficiencyKey conclusion
  Cslib.Tactic.certificateExt.add (key, ``plain_getElem?_list, #[`hlist]) .global

register_plain_getElem?_list

end Internal

open Lean Meta in
/-- Whether `encOut` is concretely the encoding constant `expected` (or a reducible constant alias
of it), without assigning encoding metavariables. -/
private meta def isConcreteEncoding (encOut : Expr) (expected : Name) : MetaM Bool := do
  let encOut := (← instantiateMVars encOut).consumeMData
  if encOut.isConstOf expected then
    return true
  if encOut.isConst && !encOut.isConstOf ``encNat && !encOut.isConstOf ``encUnary &&
      !encOut.isConstOf ``encBool && !encOut.isConstOf ``encBits then
    return (← whnfR encOut).isConstOf expected
  return false

open Lean Meta Elab Tactic in
/-- Low-priority fallback decomposing binary `*` and `decide (_ = _)` only after `fun_prop`
(`90%`), `PPT`/`fstWithEncoding` (`80%`), and `pi_apply'` (`75%`) cannot close the compound
expression directly, without altering global `@[fun_prop]` tables or intercepting unrelated
`decide` predicates. -/
@[aesop unsafe 70% tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeCombinator : TacticM Unit := withMainContext <|
    Term.withoutErrToSorry <| withoutRecover do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let some stmt := Internal.parsePolyTimeStatement? target
    | throwError "expected a polynomial-time goal"
  let rule? ← Internal.withProgramBody stmt.program fun body => do
    if body.isAppOfArity ``HMul.hMul 6 then
      if ← isConcreteEncoding stmt.outputEncoding ``encNat then
        return some (``ComputableInPolyTime.binary_mul', false)
    else if body.isAppOfArity ``Decidable.decide 2 &&
        (body.getAppArgs[0]!).consumeMData.headBeta.isAppOfArity ``Eq 3 then
      return some (``ComputableInPolyTime.decide_eq', true)
    return none
  let some (rule, eagerLeft) := rule? | throwError "not a supported binary combinator"
  liftMetaTactic fun g => g.applyConst rule
  if eagerLeft then
    Cslib.Tactic.solveTagged `hleft
  if ← Aesop.hasSorry (mkMVar goal) then
    throwError "combinator decomposition admitted a premise"

open Lean Meta Elab Tactic in
/-- Fallback splitting a `&&` conjunction spine via `bool_and'` in one step, strictly below
`polytimeSimpFallback` (`10%`) so `let`/`!=` normalization and `fun_prop` run once at the root
before decomposing conjunctions that contain loops, conditionals, or `binary_mod'`. -/
@[aesop unsafe 9% tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeBoolAnd : TacticM Unit := withMainContext <|
    Term.withoutErrToSorry <| withoutRecover do
  let isBoolAnd (g : MVarId) : MetaM Bool := g.withContext do
    let target := (← instantiateMVars (← g.getType)).consumeMData
    let some stmt := Internal.parsePolyTimeStatement? target | return false
    Internal.withProgramBody stmt.program fun body => pure (body.isAppOfArity ``Bool.and 2)
  let root ← getMainGoal
  unless ← isBoolAnd root do throwError "expected a Boolean conjunction"
  let mut queue : List MVarId := [root]
  let mut leaves : List MVarId := []
  while let g :: rest := queue do
    queue := rest
    if ← isBoolAnd g then
      let subgoals ← g.applyConst ``ComputableInPolyTime.bool_and'
      queue := subgoals ++ queue
    else
      leaves := g :: leaves
  replaceMainGoal leaves.reverse

open Lean Meta Elab Tactic in
/-- Fall back from concrete binary `encNat` output to `encUnary` through `unary_to_binary`, never
guessing `encNat` on an unassigned encoding metavariable. -/
@[aesop unsafe 30% tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeUnaryToBinary : TacticM Unit := withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  let some stmt := Internal.parsePolyTimeStatement? target
    | throwError "expected a polynomial-time goal"
  unless ← isConcreteEncoding stmt.outputEncoding ``encNat do
    throwError "expected a binary natural output encoding"
  liftMetaTactic fun goal => goal.applyConst ``Internal.plain_unary_to_binary

/-- Expose local routine certificates and their argument obligations as search alternatives. -/
-- Equal priority lets argument goals run before expensive alternatives at the parent goal.
@[aesop unsafe 100% tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeKnownCall : Aesop.RuleTac :=
  Cslib.Tactic.applyKnownCall Internal.polytimeCallSpec

/-- Expose named deterministic certificates as search alternatives. -/
@[aesop unsafe 99% tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeCertificate : Aesop.RuleTac := fun input => do
  let predicate ← input.goal.withContext do Internal.polytimePredicate (← input.goal.getType)
  Cslib.Tactic.applyCertificates predicate input

open Lean Meta in
/-- A supplied scan callback may constrain compatible encodings before the eager list proof.
The ordinary named-certificate rule retains the complete list-first alternative. -/
@[aesop unsafe 100% tactic (rule_sets := [PolyTime])
  (index := [target ComputableInPolyTime _ _ _])]
private meta def polytimeScanKnownCallback : Aesop.RuleTac := fun input => input.goal.withContext do
  let target := (← instantiateMVars (← input.goal.getType)).consumeMData
  unless target.isAppOf ``ComputableInPolyTime do throwError "expected a plain scan goal"
  let key ← Cslib.Tactic.efficiencyKey target
  unless key.program == ``List.any do throwError "expected a Boolean list scan"
  Cslib.Tactic.applyScanWithLocalCallback Internal.polytimeCallSpec
    ``ComputableInPolyTime.anyWithInput input

/-- Prove a polynomial-time certificate from known routines and controlled loop rules.

`polytime [f, g]` first unfolds the definitions `f` and `g` in the goal. Before searching, every
form also replaces local encoding `let`s (`let E := encProd encUnary encBits`) by their values
and adds the certificates stored in fields of local structures, such as `S.encrypt_ppt` for a
scheme `S` or `h.guess` for an admissibility hypothesis `h`, as local facts. -/
-- Unfold only reducible aliases when comparing assumptions. Ordinary program definitions may
-- contain large fixed enumerations; their named certificates should be tried before unfolding.
syntax (name := polytimeTactic) "polytime" (" [" ident,* "]")? : tactic

open Lean Meta in
/-- Plain deterministic goals without top-level conditionals, loops, or uncertified projections
of conditionals/constructors can attempt `fun_prop` directly before booting `aesop`. -/
private meta def polytimeFastEligible (goal : MVarId) : MetaM Bool := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let some stmt := Internal.parsePolyTimeStatement? target | return false
  if (← Internal.plainConditionalRules? target).isSome then return false
  let env ← getEnv
  Internal.withProgramInputAndBody stmt.program fun inputs body =>
    return !(body.isAppOf ``List.foldl || body.isAppOf ``Nat.iterate ||
      Internal.isUncertifiedProjOfCondOrCtor env inputs body)

open Lean Meta Elab Tactic in
/-- Peel top-level constructors (`++`, `::`, `Prod.mk`) on the main goal via `polytimeConstruct`
before calling `fun_prop` on each leaf, avoiding overloaded `++`/`::` encoding guesses in
`fun_prop` and reusing the `fun_prop` proof cache across sibling leaves. Marks `ranRoot` only
when no constructor was peeled and `fun_prop` ran directly on the unmodified root goal. -/
private meta def polytimeFastAttempt (ranRoot : IO.Ref Bool) : TacticM Unit := do
  let main ← getMainGoal
  let mut queue : List MVarId := [main]
  let mut leaves : List MVarId := []
  let mut listGoals : List MVarId := []
  let mut peeled := false
  while let goal :: rest := queue do
    queue := rest
    let target ← goal.withContext do instantiateMVars (← goal.getType)
    if target.isAppOf ``ListEncoding || target.isAppOf ``SizedListEncoding then
      listGoals := goal :: listGoals
      continue
    setGoals [goal]
    let beforeConstruct ← saveState
    let split? ←
      try
        Internal.polytimeConstruct id
        pure (some (← getGoals))
      catch _ =>
        beforeConstruct.restore
        pure none
    match split? with
    | some subgoals =>
      peeled := true
      queue := subgoals ++ queue
    | none => leaves := goal :: leaves
  if !peeled then
    ranRoot.set true
  let mut fpCache : Simp.Cache := {}
  for goal in leaves.reverse do
    unless ← goal.isAssigned do
      setGoals [goal]
      fpCache ← Internal.funPropWithPlainBoundaryCore 256 fpCache
  for goal in listGoals.reverse do
    unless ← goal.isAssigned do
      Internal.synthListInterface goal
  setGoals []

open Lean Meta Elab Tactic in
/-- Elaborate `polytime`: prepare the goal, try a bounded compositional fast path on plain goals,
and fall back to the `PolyTime` Aesop rule set. If certified-program folding took effect and search
fails (for instance on a parametric definition whose registered certificate applies only to one
specialization), retry once with only primitive encodings folded. -/
@[tactic polytimeTactic] meta def evalPolytime : Tactic := fun stx => do
  let hints := match stx with
    | `(tactic| polytime [$hints,*]) => hints.getElems
    | _ => #[]
  withMainContext do prepareCertificateGoal hints
  let runAttempt (guardPrograms : Bool) (blockedRef? : Option (IO.Ref Bool)) : TacticM Unit :=
    Internal.withFailureHint "polytime" do
      let localCalls ← IO.mkRef {}
      let env ← getEnv
      let env := match rawPremiseCache.getState env with
        | some state =>
          rawPremiseCache.setState env (some { state with
            localCalls := some localCalls
            guardCertifiedPrograms := guardPrograms
            blockedAnyProgram := blockedRef? })
        | none => env
      withEnv env do
        let blocked ← withMainContext do
          Internal.certifiedProgramConstants (← instantiateMVars (← getMainTarget))
        Cslib.Tactic.withEncodingGuard (extraBlocked := blocked) do
          Internal.withFunPropFastPath polytimeFastEligible polytimeFastAttempt do
            Internal.withPlainRuleCache do
              evalTactic (← `(tactic| solve |
                aesop
                  (config :=
                    { terminal := true
                      enableSimp := false
                      assumptionTransparency := .reducible })
                  (rule_sets := [PolyTime])))
  Internal.withPlainRuleMemo do
    let saved ← saveState
    let blockedRef ← IO.mkRef false
    try
      runAttempt true (some blockedRef)
    catch ex =>
      if ex.isInterrupt || ex.isRuntime then throw ex
      if ← blockedRef.get then
        saved.restore
        runAttempt false none
      else
        throw ex

end Cslib.Tactic.PolyTime
