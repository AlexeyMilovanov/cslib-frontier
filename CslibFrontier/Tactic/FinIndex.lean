/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Tactic.FinIndex.Init
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.SplitIfs
public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic.Simp
public meta import Lean.Linter.Util

/-!
# Comparing `Fin` indices by value

Registers, tape indices, vertices and layout slots are `Fin` values built from numbers:
`⟨6 * q + r, _⟩`, `Fin.castAdd m i`, a definition that returns one of these. That two of them are
equal, distinct or ordered is a linear fact about the numbers. `fin_index` proves it: it turns each
comparison of `Fin` values into the comparison of the numbers, moves `Fin.val` through
constructors and casts, and calls `omega`.

`omega` alone already compares `Fin` variables (it reads `i = j`, `i ≠ j`, `i < j` and `i ≤ j` in
`Fin n`, and knows `i.val < n`), so a goal with only variables and numerals needs no more than
`omega`. It does not look inside `Fin.val ⟨e, h⟩`, `Fin.val (Fin.castAdd m i)` or
`Fin.val (f i)` for a definition `f`: each is an unknown number to it. Mathlib's `fin_omega`
rewrites comparisons and `Fin` arithmetic to values but leaves the same terms opaque. `fin_index`
is the step in between: the simp set `fin_index_simps` of `Fin` lemmas for the constructors and
casts, and the definitions to unfold given at the call, as in
`fin_index [stageLeft, stageRight]`.

The rewriting is `simp only … at *`, so facts in context are used in whatever form they have:
`h : f i = f j`, `hne : i ≠ j` and `h : ¬ i < j` all become facts about values. `simp` skips a
hypothesis that the goal or another hypothesis depends on, and the dependency can be invisible:
the proof in an index `⟨e, by omega⟩` built after `h` may mention `h`. `fin_index` rewrites a
copy of each such hypothesis. A goal `Function.Injective f` is introduced first.

When a definition branches on an `if` with numeric branches, `omega` cannot use it; `fin_index`
then splits every `if` in the goal and the context and calls `omega` on each case. This second
attempt runs only after `omega` has failed, and its cost doubles with each `if` in the goal and
the context.

`fin_index` is a finishing tactic: it closes the goal or fails and leaves it as it was. It is not
a way to rewrite a goal to values and continue.

The list holds what exposes the numbers: the definitions that build the indices, facts about
their values, local `let` variables. It is checked like a `simp only` list: an entry that the
rewriting never used at a call is reported under `linter.unusedSimpArgs`. A goal that needs
set-membership or logic lemmas before it is a comparison of indices is a `simp only [⋯]; omega`
goal; keep it that way.

## Main definitions

* `fin_index`: prove an equality, disequality or order fact between `Fin` values from the
  numbers.
* `fin_index_simps`: the simp set that `fin_index` rewrites with, declared in
  `CslibFrontier.Tactic.FinIndex.Init` and filled here. It holds value lemmas of core and Mathlib
  `Fin` constructors and casts whose value is linear and unbranched (its docstring has the rule);
  a lemma that branches and the definitions of one development go in the list of the call.
-/

public section

/- The members of `fin_index_simps`. Each one is needed: without it a call in the library fails.
`Fin.val ⟨a, h⟩` needs no lemma, since `simp` reduces the projection. `Fin.ite_val` is the lemma
for a dependent `if` and `Fin.dite_val` the one for a plain `if`. -/
attribute [fin_index_simps] ne_eq Fin.append_left Fin.append_right Fin.val_castAdd Fin.val_natAdd
  Fin.val_addNat Fin.val_castSucc Fin.coe_castPred Fin.val_succ Fin.val_pred Fin.val_last
  Fin.val_cast Fin.val_castLE Fin.val_rev Fin.val_zero Fin.val_one Fin.ite_val Fin.dite_val

/- A comparison is rewritten before its sides are (`↓`). A definition in the list of a call may
be the bound of the `Fin` type, as in `k : Fin (chainLen p v)`; once it is unfolded there, these
lemmas no longer apply to `k = ⟨_, _⟩`. -/
attribute [fin_index_simps ↓] Fin.ext_iff Fin.lt_def Fin.le_def

namespace Cslib.Tactic.FinIndex

open Lean Parser.Tactic Elab Tactic Meta

/-- `fin_index` proves a fact about `Fin` values from the underlying numbers: `a = b`, `a ≠ b`,
`a < b`, `a ≤ b`, a conjunction of these, `Function.Injective f`, or `False` from such a
hypothesis.

It introduces the hypotheses of the goal, rewrites every comparison of `Fin` values in the goal
and the context to a comparison of numbers, reduces `Fin.append` on `Fin.castAdd` and
`Fin.natAdd`, moves `Fin.val` through `⟨_, _⟩`, `Fin.castAdd`, `Fin.natAdd`, `Fin.addNat`,
`Fin.castSucc`, `Fin.castPred`, `Fin.succ`, `Fin.pred`, `Fin.last`, `Fin.cast`, `Fin.castLE`,
`Fin.rev`, the numerals `0` and `1`, and `if` (the simp set `fin_index_simps`), and calls
`omega`.

* `fin_index [f, g, h]` also unfolds the definitions `f` and `g` and rewrites with the fact `h`.
  The list is a `simp only` list: definitions, local `let` variables, lemmas such as
  `(hf : ∀ i, (f i).val = i.val + 7)`, and `Prod.mk.injEq` for index pairs all go there.
* If `omega` fails and an `if` remains, every `if` in the goal and the context is split and
  `omega` runs on each case. This is a second attempt; its cost doubles with each `if`. The
  split simplifies a branch that compares two numerals, such as `7 = 0`; a case left as `¬False`
  is closed too.

`fin_index` closes the goal or fails; it never leaves a rewritten goal behind. On failure the
error of `omega` ends with a note showing the rewritten goal: a term in its `where` list such as
`↑(f i)` names a definition missing from the list. An entry that is never used is reported under
`linter.unusedSimpArgs`. Without constructors, casts or definitions, use `omega`. -/
syntax (name := finIndex) "fin_index" (" [" simpLemma,* "]")? : tactic

meta section

/-- The use mask that `simp` recorded for its argument list, if this info tree holds one. -/
private partial def simpArgsMask? : InfoTree → Option (Array Bool)
  | .context _ t => simpArgsMask? t
  | .node i ts =>
    let here := match i with
      | .ofCustomInfo ci => (ci.value.get? UnusedSimpArgsInfo).map (·.mask)
      | _ => none
    here <|> ts.findSome? simpArgsMask?
  | .hole _ => none

/-- Returns true when a command syntax contains a `fin_index [...]` call with an explicit list. -/
private def hasFinIndexArgs (stx : Syntax) : Bool :=
  (stx.find? fun s => s.isOfKind ``finIndex && !s[1].isNone).isSome

/-- Byte ranges of macro-expanded `fin_index [...]` calls in the current module, stored per
environment so `unusedListEntries` still lints macro-generated `fin_index` calls without walking
`InfoTree`s on commands that never invoke `fin_index [...]` and without cross-file or LSP-reload
leakage. When the state is `none` (during self-compilation of this module), `unusedListEntries`
conservatively scans the command's info trees. -/
private initialize macroFinIndexRangesExt :
    PersistentEnvExtension Empty Empty (Option (IO.Ref (Std.HashSet (Nat × Nat)))) ←
  registerPersistentEnvExtension {
    mkInitial := pure none
    addImportedFn := fun _ => some <$> IO.mkRef {}
    addEntryFn := fun cache _ => cache
    exportEntriesFn := fun _ => #[] }

/-- The runs of `fin_index` calls with non-empty lists in an info tree: the syntax of the call,
and the use mask of its rewriting step, which is the first `simp` call inside the tactic's info
node. -/
private partial def callRuns (runs : Array (Syntax × Array Bool)) :
    InfoTree → Array (Syntax × Array Bool)
  | .context _ t => callRuns runs t
  | .node i ts =>
    let runs := match i with
      | .ofTacticInfo ti =>
        if ti.stx.isOfKind ``finIndex && !ti.stx[1].isNone then
          (ts.findSome? simpArgsMask?).elim runs fun mask => runs.push (ti.stx, mask)
        else runs
      | _ => runs
    ts.foldl callRuns runs
  | .hole _ => runs

/-- Reports the entries of a `fin_index` list that no run of that call used. The runs of a call
are combined, since `t <;> fin_index [f, g]` may need `f` in one goal and `g` in another. -/
private def unusedListEntries : Linter where
  run stx := do
    unless Linter.getLinterValue linter.unusedSimpArgs (← Linter.getLinterOptions) do return
    let needsScan ←
      if hasFinIndexArgs stx then
        pure true
      else
        match macroFinIndexRangesExt.getState (← getEnv) with
        | none => pure true
        | some ref =>
          let recorded ← ref.get
          if recorded.isEmpty then
            pure false
          else
            match stx.getRange? with
            | none => pure true
            | some cmdRange =>
              pure <| recorded.any fun (s, e) =>
                cmdRange.start.byteIdx ≤ s && e ≤ cmdRange.stop.byteIdx
    unless needsScan do return
    let mut uses : Std.HashMap Syntax.Range (Syntax × Array Bool) := {}
    for tree in (← get).infoState.trees do
      for (stx, mask) in callRuns #[] tree do
        let some range := stx.getRange? | continue
        -- The entries of the list are the last arguments of the `simp` call.
        let mask := mask.extract (mask.size - stx[1][1].getSepArgs.size)
        let mask := match uses[range]? with
          | some (_, seen) => Array.zipWith (· || ·) mask seen
          | none => mask
        uses := uses.insert range (stx, mask)
    for (_, stx, mask) in uses.toArray.qsort (·.1.start < ·.1.start) do
      for entry in stx[1][1].getSepArgs, used in mask do
        unless used do
          Linter.logLint linter.unusedSimpArgs entry
            m!"This `fin_index` list entry is unused:{indentD entry}"

initialize addLinter unusedListEntries

/-- Returns true for interrupts and heartbeat limits, which speculative backtracking must never
swallow. -/
private def isFatalException (ex : Exception) : Bool :=
  ex.isInterrupt || ex.isMaxHeartbeat

/-- Returns true when `g`'s target or any non-implementation-detail local declaration contains an
unassigned metavariable, so speculative fast paths are bypassed to preserve exact fallback
behavior. -/
private def goalOrCtxHasMVar (g : MVarId) : MetaM Bool := g.withContext do
  if (← instantiateMVars (← g.getType)).hasMVar then return true
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← instantiateMVars d.type).hasMVar then return true
    if let some v := d.value? then
      if (← instantiateMVars v).hasMVar then return true
  return false

/-- Verifies that a speculative fast path left no unsolved goals and assigned `g` a closed proof
term free of metavariables. -/
private def isClosedGoal (g : MVarId) : TacticM Bool := do
  if !(← getUnsolvedGoals).isEmpty then return false
  return (← getMVars (← instantiateMVars (mkMVar g))).isEmpty

/-- Returns the condition of an innermost `ite`/`dite` in `e` whose condition contains no nested
`ite`/`dite`, no loose bound variables, and no metavariables. Skips type and `Decidable` instance
arguments so internal `ite`s inside `Decidable` combinators are never split. -/
private partial def findInnermostIfCond? (e : Expr) : Option Expr :=
  let e := e.consumeMData
  match e with
  | .app .. =>
    let fn := e.getAppFn.consumeMData
    let args := e.getAppArgs
    if (fn.isConstOf ``ite || fn.isConstOf ``dite) && args.size >= 5 then
      let c := args[1]!
      findInnermostIfCond? c <|>
        (if !c.hasLooseBVars && !c.hasMVar then some c else none) <|>
        findInnermostIfCond? args[3]! <|>
        findInnermostIfCond? args[4]! <|>
        (args.extract 5).findSome? findInnermostIfCond?
    else
      findInnermostIfCond? fn <|> args.findSome? findInnermostIfCond?
  | .lam _ d b _ => findInnermostIfCond? d <|> findInnermostIfCond? b
  | .forallE _ d b _ => findInnermostIfCond? d <|> findInnermostIfCond? b
  | .letE _ t v b _ => findInnermostIfCond? t <|> findInnermostIfCond? v <|> findInnermostIfCond? b
  | .proj _ _ b => findInnermostIfCond? b
  | _ => none

/-- Finds an innermost `ite`/`dite` condition in `g`'s target or (when non-empty) in `locIdents`. -/
private def findIfCond? (g : MVarId) (locIdents : Array Ident) : MetaM (Option Expr) :=
  g.withContext do
    if let some c := findInnermostIfCond? (← instantiateMVars (← g.getType)) then
      return some c
    if !locIdents.isEmpty then
      let lctx ← getLCtx
      for id in locIdents do
        if let some decl := lctx.findFromUserName? id.getId then
          if let some c := findInnermostIfCond? (← instantiateMVars decl.type) then
            return some c
    return none

/-- Closes a numeric goal via `omega`, or `exact not_false` when an `if` branch simplified to
`¬False`. -/
private def closeWithOmega : TacticM Unit := do
  let saved ← saveState
  try
    evalTactic (← `(tactic| omega))
  catch ex =>
    if isFatalException ex then throw ex
    saved.restore (restoreInfo := true)
    evalTactic (← `(tactic| exact not_false))

/-- Incrementally splits `if`/`dite` conditions in the goal (and optionally in `locIdents`),
pruning contradictory branches via `exfalso; omega` (ignoring the goal so disjunctions in the
goal never explode `omega`), and running `closeWithOmega` at leaves. Tracks per-branch depth
`fuel`, a shared total-split `budget`, and `seen` conditions along each branch so deep or
non-reducible `ite`/`dite` trees bail out cleanly before exhausting heartbeats. -/
private partial def splitIfAndOmega (fuel : Nat) (budget : IO.Ref Nat) (locIdents : Array Ident)
    (seen : Array Expr := #[]) (firstCond? : Option Expr := none) : TacticM Unit := do
  if (← getUnsolvedGoals).isEmpty then return
  let g ← getMainGoal
  let cond? ← match firstCond? with
    | some c => pure (some c)
    | none => findIfCond? g locIdents
  let some c := cond? | closeWithOmega; return
  let rem ← budget.get
  if fuel == 0 || rem == 0 || seen.any (· == c) then
    throwError "fin_index: split budget exceeded or condition did not reduce"
  budget.set (rem - 1)
  let seen' := seen.push c
  let hName ← mkFreshUserName `h
  let (posSub, negSub) ← g.byCases c hName
  for (sub, isPos) in [(posSub, true), (negSub, false)] do
    setGoals [sub.mvarId]
    -- Prune contradictory branches via `exfalso; omega` (pure hypothesis contradiction, avoiding
    -- splitting disjunctive goals or synthesizing `Decidable` on unsplit `if` goals).
    let savedPrune ← saveState
    let pruned ← try
      evalTactic (← `(tactic| exfalso; omega))
      pure true
    catch ex =>
      if isFatalException ex then throw ex
      savedPrune.restore (restoreInfo := true)
      pure false
    if pruned then continue
    let (hIdent, activeLocs) ← sub.mvarId.withContext do
      let lctx ← getLCtx
      let hIdent := mkIdent (← sub.fvarId.getUserName)
      let activeLocs := locIdents.filter fun id => (lctx.findFromUserName? id.getId).isSome
      return (hIdent, activeLocs)
    let rwArgs : Array (TSyntax `Lean.Parser.Tactic.simpLemma) ←
      if isPos then
        pure #[← `(Lean.Parser.Tactic.simpLemma| ite_eq_left $hIdent:ident),
               ← `(Lean.Parser.Tactic.simpLemma| dite_eq_left $hIdent:ident)]
      else
        pure #[← `(Lean.Parser.Tactic.simpLemma| ite_eq_right $hIdent:ident),
               ← `(Lean.Parser.Tactic.simpLemma| dite_eq_right $hIdent:ident)]
    let simpStx ←
      if activeLocs.isEmpty then
        `(tactic| simp -failIfUnchanged only [$rwArgs,*, true_or, or_true, and_true, true_and,
          not_false_eq_true])
      else
        `(tactic| simp -failIfUnchanged only [$rwArgs,*, true_or, or_true, and_true, true_and,
          not_false_eq_true] at $activeLocs:ident* ⊢)
    evalTactic simpStx
    splitIfAndOmega (fuel - 1) budget activeLocs seen'

/-- Returns true if `e` mentions any constant whose root or leaf name appears in `argNames`. -/
private def mentionsArgName (argNames : Std.HashSet Name) (e : Expr) : Bool :=
  if argNames.isEmpty then false
  else
    (e.find? fun sub =>
      match sub with
      | .const nm _ =>
        argNames.contains nm || argNames.contains nm.getRoot ||
          match nm with
          | .str _ s => argNames.contains (.mkSimple s)
          | _ => false
      | _ => false).isSome

/-- Returns true if a local hypothesis type `e` is a quantifier-free arithmetic/Fin/ite
proposition (or mentions one of `argNames`) that `fin_index` rewriting can expose to `omega`. -/
private partial def hypIsRelevant (argNames : Std.HashSet Name) (e : Expr) : Bool :=
  let e := e.consumeMData
  match e with
  | .forallE .. => false
  | .app .. =>
    let fn := e.getAppFn.consumeMData
    let args := e.getAppArgs
    if fn.isConstOf ``Not && args.size == 1 then
      hypIsRelevant argNames args[0]!
    else if (fn.isConstOf ``And || fn.isConstOf ``Or || fn.isConstOf ``Iff) && args.size == 2 then
      hypIsRelevant argNames args[0]! || hypIsRelevant argNames args[1]!
    else if (fn.isConstOf ``Eq || fn.isConstOf ``Ne) && args.size == 3 then
      let tyFn := args[0]!.consumeMData.getAppFn.consumeMData
      tyFn.isConstOf ``Fin || tyFn.isConstOf ``Nat || tyFn.isConstOf ``Int ||
        tyFn.isConstOf ``Prod || tyFn.isConstOf ``Bool ||
        mentionsArgName argNames e ||
        (e.find? fun s => s.isConstOf ``Fin.val || s.isConstOf ``ite || s.isConstOf ``dite).isSome
    else if (fn.isConstOf ``LT.lt || fn.isConstOf ``LE.le ||
        fn.isConstOf ``GT.gt || fn.isConstOf ``GE.ge) && args.size >= 4 then
      let tyFn := args[0]!.consumeMData.getAppFn.consumeMData
      tyFn.isConstOf ``Fin || tyFn.isConstOf ``Nat || tyFn.isConstOf ``Int ||
        mentionsArgName argNames e
    else
      mentionsArgName argNames e ||
        (e.find? fun s => s.isConstOf ``ite || s.isConstOf ``dite).isSome
  | _ => false

/-- Collects identifier names mentioned in a `fin_index [...]` argument list. -/
private def collectArgNames (args : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) :
    Std.HashSet Name := Id.run do
  let mut s : Std.HashSet Name := {}
  for a in args do
    let mut stack : List Syntax := [a.raw]
    while !stack.isEmpty do
      match stack with
      | [] => break
      | .ident _ _ val _ :: rest =>
        s := s.insert val
        if let .str _ leaf := val then
          s := s.insert (.mkSimple leaf)
        stack := rest
      | .node _ _ children :: rest =>
        stack := children.toList ++ rest
      | _ :: rest => stack := rest
  return s

/-- Attempts to close the remaining goal after `simp` via `omega`, falling back to incremental
`if`/`dite` splitting when an `if` is present. -/
private def tryCloseAfterSimp (locIdents : Array Ident) : TacticM Bool := do
  if (← getUnsolvedGoals).isEmpty then
    return true
  let savedBeforeOmega ← saveState
  try
    evalTactic (← `(tactic| omega))
    return true
  catch ex =>
    if isFatalException ex then throw ex
    savedBeforeOmega.restore (restoreInfo := true)
    let g1 ← getMainGoal
    let some firstCond ← findIfCond? g1 locIdents | return false
    try
      let budget ← IO.mkRef 64
      splitIfAndOmega 24 budget locIdents (firstCond? := some firstCond)
      return true
    catch ex2 =>
      if isFatalException ex2 then throw ex2
      return false

/-- A `fin_index [...]` entry classified as either a bare non-proof local `let` binding or a bare
non-proof global definition. Anything else (theorems, `Prop` hypotheses, `←` entries, compound
terms) is not represented and triggers conservative fallback in `unusedArgsSafe`. -/
private inductive BareSimpArg where
  | localLet (fvarId : FVarId)
  | globalDef (name : Name)

/-- Classifies a `simpLemma` entry as a bare non-proof local `let` or bare non-proof global
definition, returning `none` for rewrite lemmas, `Prop` hypotheses, `←` entries, and compound
terms. -/
private def classifyBareDefOrLet? (env : Environment) (lctx : LocalContext)
    (a : TSyntax `Lean.Parser.Tactic.simpLemma) : TacticM (Option BareSimpArg) := do
  -- `syntax simpLemma := (simpPre <|> simpPost)? ("← " | "<- ")? term`
  if a.raw.getNumArgs != 3 || !a.raw[1].isNone || !a.raw[2].isIdent then
    return none
  let idStx := a.raw[2]
  if let some fvar ← Term.isLocalIdent? idStx then
    let some d := lctx.find? fvar.fvarId! | return none
    if !d.isLet || (← isProp d.type) then return none
    return some (.localLet fvar.fvarId!)
  else
    let cs ← try
      resolveGlobalConst idStx
    catch ex =>
      if isFatalException ex then throw ex
      pure []
    let [c] := cs | return none
    let some (.defnInfo info) := env.find? c | return none
    if ← isProp info.type then return none
    return some (.globalDef c)

/-- Checks (up to `fuel` reducible-definition hops, conservatively returning `true` if a reducible
chain exceeds `fuel`) whether unfolding constant `nm` can expose any constant in `targets`,
caching visited safe constants in state. -/
private def reducibleMentionsAny (env : Environment) (targets : Std.HashSet Name) :
    Nat → Name → StateT (Std.HashSet Name) MetaM Bool
  | 0, nm => do return targets.contains nm || (← isReducible nm)
  | fuel + 1, nm => do
    if targets.contains nm then return true
    if (← get).contains nm then return false
    if !(← isReducible nm) then
      modify (·.insert nm)
      return false
    let some (.defnInfo d) := env.find? nm | return false
    for subNm in d.value.getUsedConstants do
      if ← reducibleMentionsAny env targets fuel subNm then
        return true
    modify (·.insert nm)
    return false

/-- Returns true if every explicit entry of `args` that `simp` (recorded since `savedTreeCount`)
left unused cannot rewrite any skipped `Prop` hypothesis of `g`. Both `used` and `unused` entries
are classified symmetrically: any rewrite lemma (theorem, `Prop` hypothesis, `←` entry, or
compound term) in either set conservatively triggers fallback whenever a `Prop` hypothesis was
skipped, while bare non-proof definitions and local `let` bindings are resolved and checked
against every skipped `Prop` hypothesis (including through reducible `abbrev` chains). -/
private def unusedArgsSafe (g : MVarId) (included? : Option (Std.HashSet FVarId))
    (args : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) (savedTreeCount : Nat) :
    TacticM Bool := do
  if args.isEmpty then return true
  unless Linter.getLinterValue linter.unusedSimpArgs (← Linter.getLinterOptions) do return true
  let trees := (← getInfoState).trees
  let mut mask? : Option (Array Bool) := none
  for i in [savedTreeCount:trees.size] do
    if let some mask := simpArgsMask? trees[i]! then
      if mask.size < args.size then return false
      mask? := some (mask.extract (mask.size - args.size))
      break
  let some mask := mask? | return true
  let mut hasUnused := false
  for isUsed in mask do
    if !isUsed then
      hasUnused := true
      break
  if !hasUnused then return true
  g.withContext do
    let lctx ← getLCtx
    let mut skippedHyps : Array Expr := #[]
    for d in lctx do
      if d.isImplementationDetail then continue
      if let some inc := included? then
        if inc.contains d.fvarId then continue
      if !(← isProp d.type) then continue
      skippedHyps := skippedHyps.push (← instantiateMVars d.type)
    if skippedHyps.isEmpty then return true
    let env ← getEnv
    let mut targetConsts : Std.HashSet Name := {}
    let mut targetFVars : Std.HashSet FVarId := {}
    for a in args do
      match ← classifyBareDefOrLet? env lctx a with
      | none => return false
      | some (.localLet fid) => targetFVars := targetFVars.insert fid
      | some (.globalDef c) => targetConsts := targetConsts.insert c
    let checkHyps : StateT (Std.HashSet Name) MetaM Bool := do
      for ty in skippedHyps do
        if !targetFVars.isEmpty &&
            (ty.find? fun | .fvar fid => targetFVars.contains fid | _ => false).isSome then
          return true
        if !targetConsts.isEmpty then
          for nm in ty.getUsedConstants do
            if ← reducibleMentionsAny env targetConsts 8 nm then
              return true
      return false
    let (anyHit, _) ← checkHyps.run {}
    return !anyHit

end

elab_rules : tactic
  | `(tactic| fin_index%$tk $[[$args,*]]?) => Tactic.focus do
    let args := (args.map (·.getElems)).getD #[]
    if !args.isEmpty && !(tk.getHeadInfo matches .original ..) then
      if let some ref := macroFinIndexRangesExt.getState (← getEnv) then
        if let some range := tk.getRange? <|> args.findSome? (·.raw.getRange?) then
          let span := (range.start.byteIdx, range.stop.byteIdx)
          ref.modify fun s => s.insert span
    let g ← getMainGoal
    let (_, g) ← g.intros
    let wasInjective ← g.withContext do
      return (← whnfR (← g.getType)).isAppOf ``Function.Injective
    let g ← if wasInjective then
      pure (← g.introNP 3).2
    else
      pure g
    replaceMainGoal [g]
    let hasMVar ← goalOrCtxHasMVar g
    if !hasMVar then
      -- Fast path 1: simplify only the goal (no hypothesis copying, no `at *` scan over unrelated
      -- context hypotheses). Skipped on `Function.Injective`, `False`, and goals with outer
      -- metavariables. Restore state, messages, and `infoState` on failure.
      let tryGoalOnly ← g.withContext do
        if wasInjective then return false
        let ty ← instantiateMVars (← g.getType)
        return !ty.isConstOf ``False
      if tryGoalOnly then
        let savedBeforeGoal ← saveState
        let savedTreeCountGoal := (← getInfoState).trees.size
        let goalClosed ← tryCatchRuntimeEx (do
          withoutRecover <| evalTactic
            (← `(tactic| simp -failIfUnchanged only [fin_index_simps, $args,*]))
          if !(← unusedArgsSafe g none args savedTreeCountGoal) then
            pure false
          else if !(← tryCloseAfterSimp #[]) then
            pure false
          else
            isClosedGoal g) fun ex => do
          if isFatalException ex then throw ex
          pure false
        if goalClosed then return
        savedBeforeGoal.restore (restoreInfo := true)
      -- Fast path 2: copy and simplify only relevant hypotheses plus the goal.
      let savedBeforeFiltered ← saveState
      let savedTreeCountFiltered := (← getInfoState).trees.size
      let argNames := collectArgNames args
      let free ← g.getNondepPropHyps
      let (copies, relNames, included) ← g.withContext do
        let lctx ← getLCtx
        let mut copies : Array Hypothesis := #[]
        let mut rel : Array Name := #[]
        let mut inc : Std.HashSet FVarId := {}
        let mut idx : Nat := 0
        for d in lctx do
          if d.isImplementationDetail || d.isLet then continue
          if !(← isProp d.type) then continue
          let ty ← instantiateMVars d.type
          if !hypIsRelevant argNames ty then continue
          inc := inc.insert d.fvarId
          let accessible := !d.userName.isAnonymous && d.userName.isAtomic &&
            !d.userName.hasMacroScopes &&
            (lctx.findFromUserName? d.userName).map (·.fvarId) == some d.fvarId
          if free.contains d.fvarId && accessible then
            rel := rel.push d.userName
          else
            let mut nm := Name.mkSimple s!"_fin_index_h{idx}"
            idx := idx + 1
            while (lctx.findFromUserName? nm).isSome do
              nm := Name.mkSimple s!"_fin_index_h{idx}"
              idx := idx + 1
            copies := copies.push { userName := nm, type := d.type, value := d.toExpr }
            rel := rel.push nm
        return (copies, rel, inc)
      if !relNames.isEmpty then
        let (_, g2) ← g.assertHypotheses copies
        replaceMainGoal [g2]
        let locIdents : Array Ident := relNames.map mkIdent
        let simpStx ← `(tactic|
          simp -failIfUnchanged only [fin_index_simps, $args,*] at $locIdents:ident* ⊢)
        let filteredClosed ← tryCatchRuntimeEx (do
          withoutRecover <| evalTactic simpStx
          if !(← unusedArgsSafe g (some included) args savedTreeCountFiltered) then
            pure false
          else if !(← tryCloseAfterSimp locIdents) then
            pure false
          else
            isClosedGoal g) fun ex => do
          if isFatalException ex then throw ex
          pure false
        if filteredClosed then return
        savedBeforeFiltered.restore (restoreInfo := true)
    -- Full fallback: copy every dependent `Prop` hypothesis, simplify `at *`, try `omega`, and
    -- fall back to `split_ifs at *`, preserving exact error diagnostics on failure.
    let g ← getMainGoal
    let free ← g.getNondepPropHyps
    let copies ← g.withContext do
      (← getLCtx).foldlM (init := #[]) fun acc d => do
        if d.isImplementationDetail || free.contains d.fvarId || !(← isProp d.type) then
          return acc
        return acc.push { userName := d.userName, type := d.type, value := d.toExpr }
    let (_, g) ← g.assertHypotheses copies
    replaceMainGoal [g]
    withoutRecover <| evalTactic
      (← `(tactic| simp -failIfUnchanged only [fin_index_simps, $args,*] at *))
    if (← getUnsolvedGoals).isEmpty then return
    let goal ← getMainGoal
    let savedBeforeOmega ← saveState
    -- Keep the error of `omega` and append what `fin_index` did and what it needs.
    mapError (f := (· ++ .note m!"fin_index rewrote the goal and the hypotheses to comparisons \
        of numbers, and `omega` could not close the result, also not after splitting each `if`:\
        {indentD goal}\nA term in the `where` list of `omega`, such as `↑(f i)`, names a \
        definition to unfold: `fin_index [f]`.")) do
      try
        evalTactic (← `(tactic| omega))
      catch ex =>
        if isFatalException ex then throw ex
        savedBeforeOmega.restore (restoreInfo := true)
        try
          -- `split_ifs` simplifies a comparison of two numerals in a branch, such as `7 = 0`, and
          -- can leave the goal `¬False`, which `omega` does not read.
          evalTactic (← `(tactic| split_ifs at * <;> first | omega | exact not_false))
        catch ex2 =>
          if isFatalException ex2 then throw ex2
          savedBeforeOmega.restore (restoreInfo := true)
          throw ex

end Cslib.Tactic.FinIndex

end
