/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
public import CslibFrontier.Tactic.Realize.Goals
public meta import CslibFrontier.Tactic.Realize.Call
public meta import CslibFrontier.Tactic.Realize.Normalize
public meta import CslibFrontier.Tactic.Realize.Engine

/-!
# The `realize` tactic

The tactic is available inside `Cslib.WordRAM`, or after `open Cslib.WordRAM` or
`open scoped Cslib.WordRAM`. Importing this module alone does not activate its syntax.

`realize` proves a goal `Realizes B p input output safe work` for a memory client `p`. Its core
lowering engine (`Cslib.Tactic.Realize.elabRealize`) is parameterized by a `Combinators` record so
`CslibFrontier.Computability.WordRAM.Realization.BoundedTactic` synthesizes `RealizesBounded`
certificates directly in one pass without post-hoc proof translation. It walks the client syntax,
unfolding definitions, with one rule per form:

* `bind`: compose the component work at the actual reply and next memory, absorbing fixed
  control work. After each bind the live words are the previous ones followed by the answer's
  encoding (`WordEncoding`); `realize` keeps this layout itself.
* `f <$> p` or `p.map f`: over a `bind`, `pure`, `if` or another map, the map is pushed into
  the client (`PFunctor.FreeM.map_bind`), so that only returned values are mapped and the answer
  of `p` needs no word encoding. Over a linked client it moves into the source
  (`PFunctor.FreeM.liftM_map`), where the same rules apply. Over any other client (a certified
  method, a query, a loop) it is certified as `do let a ← p; return f a`, reusing the certificate
  for `p`.
* `pure`: `Realizes.pure₀`, with each result word certified by a `GlueComputable` proof assembled
  from the closure rules of `CslibFrontier.Computability.WordRAM.Glue`: projections, constants, and
  the exact- or standard-basis arithmetic and bitwise operations. Local `GlueComputable` facts
  and registered `fun_prop` certificates are reused before unfolding scalar functions, retaining
  their domains and envelopes; other definitions in a value (`keys m`, `(Params.mk m r).keys`)
  are unfolded to their bodies. Conditional values, natural minima/maxima and Boolean decisions
  are lifted to paid branches, including inside returned
  constructors; only the selected alternative contributes fit and definedness conditions.
* the four memory queries: `Realizes.read`, `write`, `alloc` and `allocDirty`.
* `DataStructure.link` / `PFunctor.FreeM.liftM`: lowers linked free-monad source programs
  incrementally, matching local certificates on linked sub-calls before unfolding them, distributing
  monadic binds, result maps and conditional branches, and reducing record layout addresses to word
  arithmetic. A map in the source is pushed into it like a map of a memory client; over a
  certified sub-call, a source operation or an opaque source it moves out of the link
  (`PFunctor.FreeM.liftM_map`) and is certified as a bind.
* a method with a local certificate: `Realizes.reindex`, selecting its arguments from live words
  before unfolding its implementation (across tuples, data structures, and finite word vectors).
  Non-live scalar coordinates inside composite arguments are staged individually by certified glue;
  other computed arguments fall back to whole-argument staging in the method's input encoding,
  retaining the method's work. A staged call `pure a >>= f` is restated as the call `f a` by
  `pure_bind` (`pureBindEq`), so the kernel compares it with the client's call argument by
  argument and never unfolds the method. A returned value whose definition selects
  by an `if` is unfolded and the selection is lifted to a paid branch (`unfoldSelections`).
* `if` on natural `=`, `≠`, `<`, `≤`, `>` or `≥`, combined with `¬`, `∧` and `∨`:
  `Realizes.branch` (`branch₀` for zero component work), retaining short-circuiting.
  Named guards unfold to these forms.
* `match` on an optional word or word pair: the client equals the branch on its presence tag
  (`Realizes.congr`, proved by cases).
* `iterate step D n a`: `Realizes.iterateRuntime`, after adapting `D` and any captured live words
  to the whole environment. A loop environment `D` that is not made of live words (such as
  `(totals, n / 2)`) is computed once, before the loop (`realize.stageLoopEnv`), so its glue
  and domain are stated once. The reached-state domain and `iterationWork` are transported back to
  the client's loop (`realize.clientLoopDomains`): the domain is `iterationSafe step safe w D n a s`
  with `safe` the domain of `step` itself when `step` has a certificate, ready for the step's own
  spec, also when `D` is not the whole environment.
* `boundedWhile G step D n a`: `Realizes.whileBounded`. The guard `G D r` may be `a = b`, `a < b`,
  `a > b`, `a ≠ 0` (tested as `0 < a`), or `a + 1 ≤ b` (tested as `a < b`), with any decidability
  instance, over the live words and the state's words. An operand independent of the state is
  computed before the loop. The cutoff `n` is a ghost bound and is not computed.
  A loop environment `D` that is not made of live words is computed once, before the loop
  (`realize.stageLoopEnv`), as for `iterate`.
  The certificate is transported to the client's guard, step and `D` (`boundedWhile_congr`,
  `whileSafe_imp`), so the loop's domain is `whileSafe G step …` in the client's terms, under
  the loop's valid history (`Realizes.consequence_valid`), ready for `whileSafe_of_measure`.

Operands are located among the live words by definitional equality. An operand that is not a
live word is first computed by an inserted `pure`, preserving the program by a checked equality.

Exact subtraction, division and remainder add their definedness conditions to the visible
domain. The common glue envelope is the maximum (a balanced tree of `max`) of the primitive
intermediates and the reused scalar certificates' envelopes; `realize` proves that it fits from
the fit of the live words, from the domain, and from the fit of the values it cannot derive,
which become the visible fit conditions. A value is derived when another fitting
value dominates it, for example `a - b` and `b` by `a`, or the summands by a sum.

Fixed glue and finite control work is absorbed (`Realizes.mono_mul`). Called methods retain
their work; binds sum it and branches select only the reached alternative's work. Loops retain
`iterationWork` or `whileWork`, including one control unit per reached iteration. A zero-work
body that begins with a query, or matches a local `1 ≤ memoryCost` / `0 < memoryCost` hypothesis,
keeps the query-paid rule (`iterate₀` or `while₀`). A query on every path is also found later in
the body (`realize.queryPaidCalls`), through sequencing, maps and both branches of an
`if`, and certified calls count through local `1 ≤ memoryCost` facts (`QueryPaid`).
Intermediate domains and grades are stated in the client's own terms, with the replies of
earlier queries written as `s.mem a`, `s.frontier`, updated memories, or the interpreter's result
of a called method; a loop contributes its `iterationSafe` or `whileSafe` domain.

After composition, `realize` introduces `w d s hwords hmem h`: the word width, the environment,
memory, input fits, memory well-formedness and the goal's domain. Nonzero generated work also
adds the client's valid history as `hv`; `realize with <name>` retains the client's valid history
under `<name>` for zero-work goals as well. It splits conjunctions and `if`s of the domain, then
leaves the generated work's comparison with the requested budget under the same entry assumptions.
Entry goals and `h` are stated in the normal form `projNf` (`realize.namedProjections`): `let`s
and `match`es on tuples are reduced, projections of literals are reduced and the remaining ones
are named projections (`d.1.2`, `e.replicas`), as user hypotheses are, so that `omega` sees the
same atoms: unfolding a client's `match` yields raw projections, which print like the
projection functions of user terms (`d.2.1`) but are different `omega` atoms (so are the costs
`memoryCost (c (d.2.1, d.2.2)) s` of the randomized time grades built from them). `proj_nf at *`
puts user hypotheses (such as those obtained by destructuring a domain defined with
`let (a, b) := x`) in the same form.

Loop setup staging is opt-in. Eagerly computing the loop environment can introduce side
conditions even when the loop takes zero steps. Use `set_option realize.stageLoopEnv true in`
when the setup itself meets those conditions. The other refinements above are on by default.
Three options for closing or merging side conditions are off by default. Both
`set_option realize.tidy true` and `realize … cases pat` turn all refinements on:

* `realize.hoistBranchGoals`: a condition required identically by both alternatives of an `if`
  is one goal, without the branch hypothesis. Proofs that need the branch (a domain guarded by the
  condition, or the valid history through the `if`) must then split again.
* `realize.closeNumerals`: conditions about numerals only (`2 ≠ 0`) are closed by `decide`.
* `realize.closeFromDomain`: a condition that is a conjunct of the requested domain `h` (after
  unfolding its definitions) is closed.

`realize … cases pat` then destructures the environment `d` by the `rcases`
pattern `pat` in every remaining goal, reduces the tuple projections and closes the conditions
that are now conjuncts of `h`, so goals name the environment's components as
the client's `match` does. Domains written as definitions by pattern matching
(`| ((row, col), j), s => …`) unfold to such names; definitions with projections (`d.1.2`) keep
them.
Zero work and definitionally matching budgets close automatically. Local method certificates
are tried in context order; the remaining rule selection follows the client syntax, without
searching for bounds. An unsupported form is reported with its subterm.

`realize [certificate₁, …] using I₁, …` then proves the loop domains, in order, from
invariants `Iᵢ j a s` indexed by the number of iterations done (`realize_using`). The rule
`iterationSafe_of_invariant` leaves initialization and preservation obligations.

`realize [certificate₁, …]` first adds the supplied proof terms as local facts in list order,
then runs the same tactic. Existing local certificates retain priority. Scalar theorem parameters
are inferred from the call and must be fixed before the runtime inputs; varying scalar arguments
are computed and paid through `GlueComputable.comp_many`.

When targeting a basis `B` other than `Basis.exact`, `realize` also collects local
`Basis.Simulates B₀ B` and `Basis.Hom B₀ B` witnesses (including those passed in
`realize [φ, …]`, wrapping `Basis.Hom` with `Basis.Simulates.ofHom`). A `Basis.standard.Simulates B`
witness enables total standard-basis word arithmetic and automatically composes with
`Basis.Simulates.exactStandard` to supply a `Basis.exact.Simulates B` witness when none is given
directly; a `Basis.exact.Simulates B` witness alone enables exact-basis word arithmetic (retaining
`sub`/`div`/`mod` definedness), `alloc`/`allocDirty` (lifted via `mapSimulates`), and `iterate`
loops (`iterateRuntime_of_simulates` / `iterate₀_of_simulates`). Local method and scalar
`GlueComputable` certificates in a simulated basis `B₀` are automatically lifted via `mapSimulates`
after all native `B`-basis certificates have been tried. Bare `Basis.standard` goals do not inject
`Basis.Simulates.exactStandard` implicitly; pass `realize [Basis.Simulates.exactStandard]` to lift
allocation, `iterate`, or `Basis.exact` certificates into `Basis.standard`.

Each certificate is stated for the client form as written, with its domain in the client's terms
(`certify`), so certificates compose syntactically. A bind's continuation domain is stated at the
first client's reply and next memory in closed form (`Realizes.bind₀_of_run`), not at the
interpreter's run. The kernel checks, locally at each form, that the rule's statement agrees.

## Main definitions

* `Cslib.Tactic.Realize.Combinators`: proof-combinator bundle for a realization judgment.
* `Cslib.Tactic.Realize.elabRealize`: judgment-parametric elaboration entry point.
* `Cslib.Tactic.Realize.projNf` and the tactic `proj_nf`: the omega-facing normal form of
  projections, `let`s and tuple `match`es.
* the options `realize.tidy`, `realize.stageLoopEnv`, `realize.clientLoopDomains`,
  `realize.queryPaidCalls`,
  `realize.namedProjections`, `realize.hoistBranchGoals`, `realize.closeNumerals`,
  `realize.closeFromDomain`.
* `realize`: the tactic; `realize_using`: loop domains from invariants.
-/

public meta section

namespace Cslib.Tactic.Realize

open Lean Meta Elab Tactic Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- Prove a goal matching `comb.cert B p input output safe work`, leaving genuine fit, domain and
budget conditions in the entry context, with valid history available for nonzero generated work or
when `historyName?` is provided (`realize with <name>`). -/
def elabRealize (comb : Combinators) (historyName? : Option Name := none) :
    TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← whnfR (← goal.getType))
  unless target.isAppOfArity comb.cert 10 do
    throwError "realize: the goal is not a `{comb.label}` certificate:{indentExpr target}"
  let args := target.getAppArgs
  let δ := args[2]!
  let B := args[4]!
  let p := args[5]!
  let input := args[6]!
  let output := args[7]!
  let (env, ctx) ← mkInitialEnvCtx comb δ B input
  -- `realizeProg` states the certificate for `p` itself, with the domain `out.safe`
  let out ← realizeProg ctx env p (some output)
  let cons ← mkAppOptM comb.consequenceWork
    #[B, δ, args[3]!, args[0]!, args[1]!, p, input, output, out.safe, args[8]!,
      out.work, args[9]!, out.proof]
  let [hsafe, hwork] ← goal.apply cons | throwError "realize: internal error in `consequence`"
  setGoals [hwork]
  let zero ← isZeroWork δ out.work
  if zero then
    evalTactic (← `(tactic| exact fun _ _ _ _ _ _ _ => Nat.zero_le _))
  else
    evalTactic (← `(tactic| try exact fun _ _ _ _ _ _ _ => le_rfl))
  let workGoals ← (← getGoals).mapM fun g => liftMetaM (entryGoal g (some (historyName?.getD `hv)))
  let g ← entryGoal hsafe (historyName?.orElse fun _ => if zero then none else some `hv)
  setGoals [g]
  evalTactic (← `(tactic|
    try simp only [true_and, and_true, and_self, Nat.add_zero, iterationSafe_true]))
  let hoist ← realizeOption realize.hoistBranchGoals
  let numerals ← realizeOption realize.closeNumerals
  let fromDomain ← realizeOption realize.closeFromDomain
  let kept ← finishDomainGoals hoist numerals fromDomain
  setGoals (kept.toList ++ workGoals)

end Cslib.Tactic.Realize

namespace Cslib.WordRAM

/-- Prove `Realizes B p input output safe work`, leaving genuine fit, domain and budget
conditions in the entry context. Nonzero generated work exposes the client's valid history as `hv`;
pass `with <name>` to retain the valid history in zero-work goals as well. -/
scoped syntax "realize" (" with " ident)? : tactic

open Lean Elab Tactic Cslib.Tactic.Realize in
elab_rules : tactic
  | `(tactic| realize $[with $hv:ident]?) => withMainContext do
    -- Other judgments (`RealizesBounded`, `RealizesRand`) extend this syntax.
    let target ← instantiateMVars (← Meta.whnfR (← (← getMainGoal).getType))
    if target.isAppOfArity ``Cslib.WordRAM.Realization.RealizesBounded 10 ||
        target.isAppOfArity `Cslib.WordRAM.Realization.RealizesRand 11 then
      throwUnsupportedSyntax
    elabRealize unboundedCombinators (hv.map (·.getId))

/-- Supply method, scalar-glue, basis-simulation (`Basis.Simulates` / `Basis.Hom`) or
`1 ≤ memoryCost` facts before running `realize`. -/
scoped syntax "realize" " [" term,* "]" (" with " ident)? : tactic

macro_rules
  | `(tactic| realize [$certificates,*] $[with $hv:ident]?) => do
    let mut script ← `(tactic| realize $[with $hv:ident]?)
    for certificate in certificates.getElems.reverse do
      script ← `(tactic| (have hcert := $certificate; $script))
    return script

/-- `realize_using I₁, …` proves loop domains left by `realize` from invariants indexed by the
number of iterations done. Each `iterationSafe` goal is reduced to initialization and preservation
by `iterationSafe_of_invariant`. -/
scoped syntax "realize_using " term,+ : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| realize_using $invs,*) => do
    for inv in invs.getElems do
      let gs ← getGoals
      let mut done := false
      for g in gs do
        let attempt (tac : TacticM Unit) : TacticM Bool := do
          let saved ← saveState
          try
            setGoals [g]
            withoutRecover tac
            let new ← getGoals
            setGoals (gs.flatMap fun g' => if g' == g then new else [g'])
            return true
          catch ex =>
            if ex.isInterrupt then throw ex
            saved.restore
            return false
        if (← instantiateMVars (← g.getType)).isAppOf ``Cslib.WordRAM.Realization.iterationSafe then
          if ← attempt (evalTactic (← `(tactic|
              refine Cslib.WordRAM.Realization.iterationSafe_of_invariant $inv ?_ ?_))) then
            done := true
            break
      unless done do
        throwError "realize: no loop domain left that the invariant{indentD inv} proves"

/-- `realize [c₁, …] using I₁, …` runs `realize [c₁, …]`, then `realize_using I₁, …`: the loop
domains, in order, from the invariants `Iᵢ : ℕ → σ → Memory.State → Prop` (iterations done,
state, memory), which may mention the entry variables `w d s`. -/
scoped syntax "realize" (" [" term,* "]")? " using " term,+ : tactic

macro_rules
  | `(tactic| realize $[[$certificates,*]]? using $invs,*) => do
    let certificates := certificates.map (·.getElems) |>.getD #[]
    `(tactic| (realize [$certificates,*]; realize_using $invs,*))

/-- `realize [c₁, …] rewriting [r₁, …]` first rewrites the client, under its environment binder,
with `simp only [r₁, …]`, and then runs `realize [c₁, …]`; the certificate list may be omitted.
It stages a client whose syntax must be restated before it can be certified: a recursion replaced
by its loop, definitions unfolded with a repeated subterm folded, or a client equation proved
beforehand. Only the client is rewritten, not the domain or the work. -/
scoped syntax "realize" (" [" term,* "]")? " rewriting " "[" Lean.Parser.Tactic.simpLemma,* "]"
    (" with " ident)? : tactic

macro_rules
  | `(tactic| realize $[[$certificates,*]]? rewriting [$rules,*] $[with $hv:ident]?) => do
    let certificates := certificates.map (·.getElems) |>.getD #[]
    `(tactic| (conv => arg 2; ext d; simp only [$rules,*]);
      realize [$certificates,*] $[with $hv:ident]?)

/-- `realize [c₁, …] rewriting [r₁, …] cases pat` runs `realize` with `realize.tidy` (both lists
are optional), then destructures the environment `d` by the `rcases` pattern `pat` in every
remaining goal and reduces the projections of the resulting tuples, so that goals and the domain
hypothesis `h` name the environment's components as the client's own `match` does. -/
scoped syntax (name := realizeCases) "realize" (" [" term,* "]")?
    (" rewriting " "[" Lean.Parser.Tactic.simpLemma,* "]")? " cases "
    Lean.Parser.Tactic.rcasesPatMed : tactic

macro_rules
  | `(tactic| realize $[[$certificates,*]]? $[rewriting [$rules,*]]? cases $pat) => do
    let certificates := certificates.map (·.getElems) |>.getD #[]
    let base ← match rules with
      | some rules => `(tactic| realize [$certificates,*] rewriting [$rules,*])
      | none => `(tactic| realize [$certificates,*])
    let dId := Lean.mkIdent `d
    let destruct ← `(tactic| obtain $pat:rcasesPatMed := $dId:ident)
    let reduce ← `(tactic| try dsimp only at *)
    `(tactic| set_option realize.tidy true in
      ($base; all_goals ($destruct; $reduce); all_goals try realize_close_domain))

end Cslib.WordRAM

end
