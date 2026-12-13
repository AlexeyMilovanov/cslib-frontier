/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public meta import Lean.Elab.Tactic.Omega.Frontend
public meta import Lean.Elab.Tactic.Simp

/-!
# Closing bounds on encoded lengths

`enc_len` expands encoded lengths into the lengths of their fields, then counts with `omega`.

The expansion is `simp only` with a fixed list of lemmas for the standard encodings (including
`nil` and `cons` of `encList`), followed by the lemmas given at the call. Local encodings stay
visible there: `enc_len [eFoo_apply]`. The location works as for `simp`, so hypotheses are expanded
only when requested, as in `enc_len at h ⊢`.

`omega` treats a product of two lengths as an atom, which it can match only when both sides
expanded to the same term. Bound a product by a fact in its own step, and bound each component by
one context length in its own step, so that the last `enc_len` only adds. Expanding everything at
once costs more: `omega` slows sharply with the number of atoms and facts.

The tactic fails when nothing expands, naming the plain `omega` that is then the right call, and
when `omega` cannot close the expanded goal, showing that goal.

## Main definitions

* `enc_len`: expand encoded lengths into their fields and close the bound with `omega`.
-/

public section

namespace Cslib.Tactic.EncLen

open Lean Parser.Tactic Elab Tactic Turing.MultiTapeTM

/-- Per-environment cache for the fixed `enc_len` `SimpTheorems` table, populated on first use and
shared across invocations in the same file (including parallel proofs). All 17 constants in
`encLenFixedTheorems` are closed imported `Prop` theorems whose LHS heads are semireducible or
inductive constants imported by this module, so indexing them via `SimpTheorems.addConst` (at
`.reducible` transparency) is invariant within a module (including under `withEncodingGuard`'s
`.irreducible` marking). Parallel proofs computing the same table concurrently race idempotently,
and the extension exports no entries. -/
private meta initialize encLenBaseThmsExt :
    PersistentEnvExtension Empty Empty (Option (IO.Ref (Option Meta.SimpTheorems))) ←
  registerPersistentEnvExtension {
    mkInitial := pure none
    addImportedFn := fun _ => some <$> IO.mkRef none
    addEntryFn := fun cache _ => cache
    exportEntriesFn := fun _ => #[] }

/-- `simpOnlyBuiltins` (`eq_self`, `iff_self`) followed by the 15 fixed encoding-length lemmas. -/
private meta def encLenFixedTheorems : Array Name := #[
  ``eq_self, ``iff_self,
  ``Turing.MultiTapeTM.length_encProd,
  ``Turing.MultiTapeTM.length_delimit,
  ``Turing.MultiTapeTM.encUnary_apply,
  ``List.length_replicate,
  ``Turing.MultiTapeTM.encBits_apply,
  ``Turing.MultiTapeTM.encBool_apply,
  ``Turing.MultiTapeTM.encSilentOption_none,
  ``Turing.MultiTapeTM.encSilentOption_some,
  ``Turing.MultiTapeTM.encSum_inl,
  ``Turing.MultiTapeTM.encSum_inr,
  ``Turing.MultiTapeTM.encList_nil,
  ``Turing.MultiTapeTM.encList_cons,
  ``List.length_nil,
  ``List.length_cons,
  ``List.length_append
]

private meta def getEncLenBaseTheorems : MetaM Meta.SimpTheorems := do
  let cache? := encLenBaseThmsExt.getState (← getEnv)
  if let some ref := cache? then
    if let some thms ← ref.get then
      return thms
  let thms ← encLenFixedTheorems.foldlM (init := ({} : Meta.SimpTheorems)) fun s decl =>
    s.addConst decl
  if let some ref := cache? then
    ref.set (some thms)
  return thms

/-- `enc_len` closes a linear bound on encoded lengths: it expands standard encodings (pairs,
frames, unary numbers, raw bit lists, Booleans, options, sums, and `nil`/`cons` of framed lists)
into the lengths of their fields with `simp only`, then runs `omega`.

* `enc_len [eFoo_apply]` also unfolds the local encoding `eFoo`.
* `enc_len at h ⊢` also expands the hypothesis `h`; without a location only the goal is expanded.

Products of lengths are atoms for `omega`. Bound them by facts in context first. -/
syntax (name := encLen) "enc_len" (" [" (simpStar <|> simpErase <|> simpLemma),* "]")?
  (location)? : tactic

elab_rules : tactic
  | `(tactic| enc_len%$tk $[[$args,*]]? $[$loc]?) => focus do
    withMainContext do
      let baseThms ← getEncLenBaseTheorems
      let congrTheorems ← Meta.getSimpCongrTheorems
      let mut ctx ← Meta.Simp.mkContext
        (config := {})
        (simpTheorems := #[baseThms])
        congrTheorems
      let mut simprocs : Meta.Simp.SimprocsArray := #[{}]
      if let some args := args then
        let argsStx := Syntax.node .none nullKind
          #[Syntax.missing, Syntax.node .none nullKind args.elemsAndSeps, Syntax.missing]
        let r ← elabSimpArgs argsStx ctx simprocs (eraseLocal := false) (kind := .simp)
        ctx := r.ctx
        simprocs := r.simprocs
      let loc := expandOptLocation (mkOptionalNode loc)
      try
        let stats ← simpLocation ctx simprocs (discharge? := none) loc
        Meta.Simp.reportDiag stats.diag
      catch ex =>
        throwError "enc_len: the expansion failed: {ex.toMessageData}\n\
          If there is no encoded length to expand, use `omega`."
    if (← getUnsolvedGoals).isEmpty then return
    let goal ← getMainGoal
    try
      Meta.withReducibleAndInstances (evalAssumption tk) <|> Omega.omegaDefault
    catch ex =>
      throwError "enc_len: `omega` could not close the expanded goal. Products are atoms, so \
        bound them by facts in context, and unfold local encodings with `enc_len [eFoo_apply]`.\n\
        {goal}\n{ex.toMessageData}"

end Cslib.Tactic.EncLen

end
