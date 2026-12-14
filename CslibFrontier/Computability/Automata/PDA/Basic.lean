/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.MPDA.Basic
public import Cslib.Computability.Automata.EpsilonNA.Basic
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.List.ReduceOption

/-!
# Nondeterministic pushdown automata with ε-transitions

This module builds a common one-stack nondeterministic pushdown automaton model directly on top of
`Cslib.Automata.MPDA` with `Option Symbol` labels (`none` is an ε-transition, `some a` reads `a`)
and reuses CSLib's `LTS.SMTr` / `HasTau (Option Symbol)` silent-step machinery and `Acceptor`
interface.

Following [Autebert, Berstel, and Boasson, Section 5.1][AutebertBerstelBoasson1997] and
[Hopcroft, Motwani, and Ullman, Section 6.2][Hopcroft2006], we provide all three standard
acceptance modes on the same underlying one-stack transition system:

* `Cslib.Automata.PDA`: acceptance by final state and empty stack (starting from the empty stack).
* `Cslib.Automata.PDA.FinalState`: acceptance by final state with arbitrary final stack.
* `Cslib.Automata.PDA.EmptyStack`: acceptance by empty stack in any control state, starting from
  a designated initial stack symbol `bottom`.

All three acceptance modes are shown to recognize the same class of languages while preserving
finiteness of the control state space, stack alphabet, and transition relation.

We also provide `PushdownRule` and `PushdownRule.compileMPDA`, a shared compiler from classical
single-step stack-replacement transitions (popping one symbol and pushing a word) into primitive
one-stack `MPDA` operations (`nop`, `push`, `pop`), used both by the translation from `DPDA` and by
the translation from Mathlib's `ContextFreeGrammar`.

## Main definitions

* `Cslib.Automata.MPDA.prependPush`: prepend a fresh start state that pushes an initial stack
  symbol onto the empty stack.
* `Cslib.Automata.PDA`, `Cslib.Automata.PDA.FinalState`, `Cslib.Automata.PDA.EmptyStack`:
  nondeterministic pushdown automata under the three acceptance modes, each with an `Acceptor`
  instance.
* `Cslib.Automata.PDA.toFinalState`, `Cslib.Automata.PDA.FinalState.toPDA`,
  `Cslib.Automata.PDA.toEmptyStack`, `Cslib.Automata.PDA.EmptyStack.toPDA`: acceptance-mode
  translations.
* `Cslib.Automata.PushdownRule`, `Cslib.Automata.PushdownRule.replaceLTS`,
  `Cslib.Automata.PushdownRule.compileMPDA`: stack-replacement rules and their compilation into
  primitive one-stack `MPDA` transitions.

## Main results

* `Cslib.LTS.sMTr_map_some_iff`: saturated runs along `xs.map some` in an `Option Symbol`-labelled
  `LTS` correspond to raw multistep runs whose labels reduce to `xs`.
* `Cslib.Automata.MPDA.inputLTS_sMTr_iff`: saturated runs of `M.inputLTS` on `xs.map some`
  correspond to configuration runs whose non-ε input labels are `xs`.
* `Cslib.Automata.PDA.language_toFinalState`, `Cslib.Automata.PDA.FinalState.language_toPDA`,
  `Cslib.Automata.PDA.language_toEmptyStack`, `Cslib.Automata.PDA.EmptyStack.language_toPDA`:
  exact language preservation across all three acceptance modes.
* `Cslib.Automata.PushdownRule.compileMPDA_sMTr_iff`: exact simulation of stack-replacement runs by
  primitive one-stack `MPDA` runs, together with `compileMPDA_configLTS_step` giving the exact
  `1 + r.push.length` primitive-step trace of each rule.

## References

* [J.-M. Autebert, J. Berstel, L. Boasson, *Context-Free Languages and Pushdown Automata*]
  [AutebertBerstelBoasson1997]
* [J. E. Hopcroft, R. Motwani, J. D. Ullman, *Introduction to Automata Theory, Languages, and
  Computation*][Hopcroft2006]
-/

public section

namespace Cslib.LTS

/-- A saturated multistep transition along `xs.map some` in an `LTS` over `Option Symbol` (where
`none` is `HasTau.τ`) holds if and only if there is a raw multistep trace whose non-`none` labels
reduce to `xs`. -/
theorem sMTr_map_some_iff {State Symbol : Type*} {lts : LTS State (Option Symbol)}
    {s s' : State} {xs : List Symbol} :
    lts.SMTr s (xs.map some) s' ↔
      ∃ νs : List (Option Symbol), νs.reduceOption = xs ∧ lts.MTr s νs s' := by
  have hvis : ∀ μ ∈ xs.map some, μ ≠ (HasTau.τ : Option Symbol) := by
    intro μ hμ
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hμ
    exact Option.some_ne_none x
  rw [LTS.sMTr_iff_exists_mTr_filter hvis]
  constructor
  · rintro ⟨νs, hνs, hmtr⟩
    rw [Automata.εNA.filter_ne_τ_eq_map_some] at hνs
    exact ⟨νs, List.map_injective_iff.mpr (fun _ _ => Option.some.inj) hνs, hmtr⟩
  · rintro ⟨νs, hred, hmtr⟩
    exact ⟨νs, by rw [Automata.εNA.filter_ne_τ_eq_map_some, hred], hmtr⟩

end Cslib.LTS

namespace Cslib.Automata

namespace MPDA

variable {n : ℕ} {State Symbol Γ : Type*}

/-- A saturated run of `M.inputLTS` along `xs.map some` (treating `none` as `HasTau.τ`) is a
configuration run whose input labels reduce to `xs` after dropping ε-transitions. -/
theorem inputLTS_sMTr_iff {M : MPDA n State (Option Symbol) Γ}
    {c c' : Config n State Γ} {xs : List Symbol} :
    M.inputLTS.SMTr c (xs.map some) c' ↔
      ∃ μs : List (Option Symbol × Op n Γ),
        (μs.map Prod.fst).reduceOption = xs ∧ M.configLTS.MTr c μs c' := by
  rw [LTS.sMTr_map_some_iff]
  constructor
  · rintro ⟨νs, rfl, hmtr⟩
    obtain ⟨μs, rfl, hrun⟩ := inputLTS_mTr_iff.mp hmtr
    exact ⟨μs, rfl, hrun⟩
  · rintro ⟨μs, hμs, hrun⟩
    exact ⟨μs.map Prod.fst, hμs, inputLTS_mTr_iff.mpr ⟨μs, rfl, hrun⟩⟩

/-! ### Prepending an initial stack push -/

/-- Add a fresh initial state `none` that pushes `bottom` onto the empty stack by an ε-transition
and moves into `M.start`, then runs `M` unchanged on `some q` states. -/
@[expose] def prependPush (M : MPDA 1 State (Option Symbol) Γ) (bottom : Γ) :
    MPDA 1 (Option State) (Option Symbol) Γ where
  Tr
    | none, (none, .push 0 γ), some s => γ = bottom ∧ s ∈ M.start
    | some q, μ, some q' => M.Tr q μ q'
    | _, _, _ => False
  start := {none}
  accept := some '' M.accept

/-- The initial state set of `M.prependPush bottom` is `{none}`. -/
@[simp]
theorem prependPush_start (M : MPDA 1 State (Option Symbol) Γ) (bottom : Γ) :
    (M.prependPush bottom).start = {none} := rfl

/-- The accepting states of `M.prependPush bottom` are `some '' M.accept`. -/
@[simp]
theorem prependPush_accept (M : MPDA 1 State (Option Symbol) Γ) (bottom : Γ) :
    (M.prependPush bottom).accept = some '' M.accept := rfl

private theorem prependPush_configLTS_mTr_some {M : MPDA 1 State (Option Symbol) Γ} {bottom : Γ}
    {q : State} {σ : Stacks 1 Γ} {μs : List (Option Symbol × Op 1 Γ)}
    {c' : Config 1 (Option State) Γ}
    (h : (M.prependPush bottom).configLTS.MTr ⟨some q, σ⟩ μs c') :
    ∃ q', c'.state = some q' ∧ M.configLTS.MTr ⟨q, σ⟩ μs ⟨q', c'.contents⟩ := by
  generalize hc : (⟨some q, σ⟩ : Config 1 (Option State) Γ) = c at h
  induction h generalizing q σ with
  | refl =>
    subst hc
    exact ⟨q, rfl, .refl⟩
  | @stepL c₁ μ c₂ μs c₃ htr _ ih =>
    subst hc
    obtain ⟨hctr, happ⟩ := configLTS_tr.mp htr
    cases hs₂ : c₂.state with
    | none => simp [prependPush, hs₂] at hctr
    | some q₂ =>
      simp only [prependPush, hs₂] at hctr
      obtain ⟨q', hq', hrest⟩ := ih (q := q₂) (σ := c₂.contents) (Config.ext hs₂.symm rfl)
      exact ⟨q', hq', .stepL (configLTS_tr.mpr ⟨hctr, happ⟩) hrest⟩

/-- Every `configLTS` run of `M` lifts verbatim to the `some`-state copy inside `M.prependPush`. -/
theorem prependPush_configLTS_mTr_lift {M : MPDA 1 State (Option Symbol) Γ} {bottom : Γ}
    {c c' : Config 1 State Γ} {μs : List (Option Symbol × Op 1 Γ)}
    (h : M.configLTS.MTr c μs c') :
    (M.prependPush bottom).configLTS.MTr ⟨some c.state, c.contents⟩ μs
      ⟨some c'.state, c'.contents⟩ := by
  induction h with
  | refl => exact .refl
  | @stepL c₁ μ c₂ _ _ htr _ ih =>
    obtain ⟨hctr, happ⟩ := configLTS_tr.mp htr
    have hstep : (M.prependPush bottom).configLTS.Tr ⟨some c₁.state, c₁.contents⟩ μ
        ⟨some c₂.state, c₂.contents⟩ := configLTS_tr.mpr ⟨hctr, happ⟩
    exact .stepL hstep ih

/-- Runs of `M.prependPush bottom` from `⟨none, Stacks.empty⟩` to `⟨some q', σ'⟩` start by pushing
`bottom` into `M.start` and then follow a run of `M`. -/
theorem prependPush_configLTS_mTr_iff {M : MPDA 1 State (Option Symbol) Γ} {bottom : Γ}
    {q' : State} {σ' : Stacks 1 Γ} {μs : List (Option Symbol × Op 1 Γ)} :
    (M.prependPush bottom).configLTS.MTr ⟨none, Stacks.empty⟩ μs ⟨some q', σ'⟩ ↔
      ∃ s ∈ M.start, ∃ μs', μs = (none, .push 0 bottom) :: μs' ∧
        M.configLTS.MTr ⟨s, Stacks.single [bottom]⟩ μs' ⟨q', σ'⟩ := by
  constructor
  · intro h
    cases h with
    | @stepL _ μ c₂ μs' _ htr hrest =>
      obtain ⟨hctr, happ⟩ := configLTS_tr.mp htr
      rcases μ with ⟨a, op⟩
      cases a with
      | some _ => simp [prependPush] at hctr
      | none =>
        cases op with
        | nop | pop _ _ => simp [prependPush] at hctr
        | push i γ =>
          obtain rfl : i = 0 := Subsingleton.elim i 0
          cases hs₂ : c₂.state with
          | none => simp [prependPush, hs₂] at hctr
          | some s =>
            simp only [prependPush, hs₂] at hctr
            obtain ⟨hγ, hs⟩ := hctr
            subst hγ
            rw [Stacks.empty_eq_single, Op.apply_push_single] at happ
            have hc₂ : c₂ = ⟨some s, Stacks.single [γ]⟩ := Config.ext hs₂ happ
            have hrest' : (M.prependPush γ).configLTS.MTr
                ⟨some s, Stacks.single [γ]⟩ μs' ⟨some q', σ'⟩ := hc₂ ▸ hrest
            obtain ⟨q'', hq'', hm⟩ := prependPush_configLTS_mTr_some hrest'
            obtain rfl := Option.some.inj hq''
            exact ⟨s, hs, μs', rfl, hm⟩
  · rintro ⟨s, hs, μs', rfl, hrun⟩
    have hstep : (M.prependPush bottom).configLTS.Tr ⟨none, Stacks.empty⟩ (none, .push 0 bottom)
        ⟨some s, Stacks.single [bottom]⟩ := by
      refine configLTS_tr.mpr ⟨⟨rfl, hs⟩, ?_⟩
      rw [Stacks.empty_eq_single, Op.apply_push_single]
    exact .stepL hstep (prependPush_configLTS_mTr_lift hrun)

/-- Saturated input runs of `M.prependPush bottom` from `⟨none, Stacks.empty⟩` to `⟨some q', σ'⟩`
are exactly the saturated input runs of `M` from `M.start` with stack `[bottom]`. -/
theorem prependPush_inputLTS_sMTr_iff {M : MPDA 1 State (Option Symbol) Γ} {bottom : Γ}
    {q' : State} {σ' : Stacks 1 Γ} {xs : List Symbol} :
    (M.prependPush bottom).inputLTS.SMTr ⟨none, Stacks.empty⟩ (xs.map some) ⟨some q', σ'⟩ ↔
      ∃ s ∈ M.start, M.inputLTS.SMTr ⟨s, Stacks.single [bottom]⟩ (xs.map some) ⟨q', σ'⟩ := by
  simp only [inputLTS_sMTr_iff, prependPush_configLTS_mTr_iff]
  constructor
  · rintro ⟨_, rfl, s, hs, μs', rfl, hrun⟩
    exact ⟨s, hs, μs', rfl, hrun⟩
  · rintro ⟨s, hs, μs', rfl, hrun⟩
    exact ⟨(none, .push 0 bottom) :: μs', rfl, s, hs, μs', rfl, hrun⟩

/-- `prependPush` preserves finiteness of transitions when `M.start` is finite. -/
theorem prependPush_finiteTransitions {M : MPDA 1 State (Option Symbol) Γ} {bottom : Γ}
    (hstart : M.start.Finite) (hfin : M.FiniteTransitions) :
    (M.prependPush bottom).FiniteTransitions := by
  refine (Set.Finite.union (hstart.image fun s => ⟨none, none, .push 0 bottom, some s⟩)
    (hfin.image fun t => ⟨some t.src, t.symbol, t.op, some t.dst⟩)).subset ?_
  rintro ⟨src, sym, op, dst⟩ ht
  cases src with
  | none =>
    cases sym with
    | some _ => simp [prependPush] at ht
    | none =>
      cases op with
      | nop | pop _ _ => simp [prependPush] at ht
      | push i γ =>
        obtain rfl : i = 0 := Subsingleton.elim i 0
        cases dst with
        | none => simp [prependPush] at ht
        | some s =>
          obtain ⟨rfl, hs⟩ := ht
          exact Or.inl ⟨s, hs, rfl⟩
  | some q =>
    cases dst with
    | none => simp [prependPush] at ht
    | some q' => exact Or.inr ⟨⟨q, sym, op, q'⟩, ht, rfl⟩

end MPDA

/-! ### Pushdown automata and acceptance modes -/

/-- A nondeterministic pushdown automaton with ε-transitions, realized as a one-stack `MPDA`
over `Option Symbol` labels (`none` is ε). Its `Acceptor` instance accepts by final state and
empty stack starting from the empty stack. -/
structure PDA (State Symbol Γ : Type*) extends MPDA 1 State (Option Symbol) Γ

namespace PDA

variable {State Symbol Γ : Type*}

/-- A `PDA` accepts a word `xs` if a saturated run of its `inputLTS` takes an initial state with
empty stack to an accepting state with empty stack while reading `xs`. -/
@[scoped grind =]
instance : Acceptor (PDA State Symbol Γ) Symbol where
  Accepts M xs := ∃ s ∈ M.start, ∃ s' ∈ M.accept,
    M.inputLTS.SMTr ⟨s, MPDA.Stacks.empty⟩ (xs.map some) ⟨s', MPDA.Stacks.empty⟩

/-- Trace characterization of `PDA` acceptance via `configLTS.MTr` and `List.reduceOption`. -/
theorem accepts_iff (M : PDA State Symbol Γ) (xs : List Symbol) :
    Acceptor.Accepts M xs ↔ ∃ s ∈ M.start, ∃ s' ∈ M.accept,
      ∃ μs : List (Option Symbol × MPDA.Op 1 Γ),
        (μs.map Prod.fst).reduceOption = xs ∧
          M.configLTS.MTr ⟨s, MPDA.Stacks.empty⟩ μs ⟨s', MPDA.Stacks.empty⟩ := by
  simp only [Acceptor.Accepts, MPDA.inputLTS_sMTr_iff]

/-- A pushdown automaton with acceptance by final state (arbitrary final stack), starting from
the empty stack. -/
structure FinalState (State Symbol Γ : Type*) extends MPDA 1 State (Option Symbol) Γ

namespace FinalState

/-- A `PDA.FinalState` accepts a word `xs` if a saturated run from an initial state with empty
stack reaches an accepting state with any stack contents. -/
@[scoped grind =]
instance : Acceptor (FinalState State Symbol Γ) Symbol where
  Accepts M xs := ∃ s ∈ M.start, ∃ s' ∈ M.accept, ∃ σ : MPDA.Stacks 1 Γ,
    M.inputLTS.SMTr ⟨s, MPDA.Stacks.empty⟩ (xs.map some) ⟨s', σ⟩

/-- Trace characterization of `PDA.FinalState` acceptance. -/
theorem accepts_iff (M : FinalState State Symbol Γ) (xs : List Symbol) :
    Acceptor.Accepts M xs ↔ ∃ s ∈ M.start, ∃ s' ∈ M.accept, ∃ σ : MPDA.Stacks 1 Γ,
      ∃ μs : List (Option Symbol × MPDA.Op 1 Γ),
        (μs.map Prod.fst).reduceOption = xs ∧
          M.configLTS.MTr ⟨s, MPDA.Stacks.empty⟩ μs ⟨s', σ⟩ := by
  simp only [Acceptor.Accepts, MPDA.inputLTS_sMTr_iff]

end FinalState

/-- A pushdown automaton with an initial stack symbol `bottom`, accepting by empty stack in any
control state, as in [AutebertBerstelBoasson1997, Section 5.1] and [Hopcroft2006, Section 6.2]. -/
structure EmptyStack (State Symbol Γ : Type*) extends LTS State (Option Symbol × MPDA.Op 1 Γ) where
  /-- The set of initial states. -/
  start : Set State
  /-- The initial stack symbol placed on the stack at the start of every run. -/
  bottom : Γ

namespace EmptyStack

/-- View an `EmptyStack` automaton as a one-stack `MPDA` whose accepting states are all states. -/
@[expose] def toMPDA (M : EmptyStack State Symbol Γ) : MPDA 1 State (Option Symbol) Γ where
  toLTS := M.toLTS
  start := M.start
  accept := Set.univ

/-- Finiteness of the transition relation of an empty-stack pushdown automaton. -/
@[expose] def FiniteTransitions (M : EmptyStack State Symbol Γ) : Prop :=
  M.toMPDA.FiniteTransitions

/-- Every `PDA.EmptyStack` over finite control states, alphabet and stack alphabet has finitely
many transitions. -/
theorem FiniteTransitions.of_finite [Finite State] [Finite Symbol] [Finite Γ]
    (M : EmptyStack State Symbol Γ) : M.FiniteTransitions :=
  MPDA.FiniteTransitions.of_finite M.toMPDA

/-- A `PDA.EmptyStack` accepts a word `xs` if a saturated run starting from an initial state with
stack `[M.bottom]` empties the stack in some control state. -/
@[scoped grind =]
instance : Acceptor (EmptyStack State Symbol Γ) Symbol where
  Accepts M xs := ∃ s ∈ M.start, ∃ q : State,
    M.toMPDA.inputLTS.SMTr ⟨s, MPDA.Stacks.single [M.bottom]⟩ (xs.map some)
      ⟨q, MPDA.Stacks.empty⟩

/-- Trace characterization of `PDA.EmptyStack` acceptance. -/
theorem accepts_iff (M : EmptyStack State Symbol Γ) (xs : List Symbol) :
    Acceptor.Accepts M xs ↔ ∃ s ∈ M.start, ∃ q : State,
      ∃ μs : List (Option Symbol × MPDA.Op 1 Γ),
        (μs.map Prod.fst).reduceOption = xs ∧
          M.toMPDA.configLTS.MTr ⟨s, MPDA.Stacks.single [M.bottom]⟩ μs ⟨q, MPDA.Stacks.empty⟩ := by
  simp only [Acceptor.Accepts, MPDA.inputLTS_sMTr_iff]

/-- Convert an empty-stack pushdown automaton to a `PDA` (final state and empty stack) by adding
a fresh start state that pushes `M.bottom` onto the empty stack. -/
@[expose] def toPDA (M : EmptyStack State Symbol Γ) : PDA (Option State) Symbol Γ :=
  ⟨M.toMPDA.prependPush M.bottom⟩

/-- `EmptyStack.toPDA` preserves the accepted language exactly. -/
theorem language_toPDA (M : EmptyStack State Symbol Γ) :
    Acceptor.language M.toPDA = Acceptor.language M := by
  ext xs
  simp only [Acceptor.mem_language, Acceptor.Accepts, toPDA, MPDA.prependPush]
  constructor
  · rintro ⟨_, rfl, _, ⟨q, -, rfl⟩, hrun⟩
    obtain ⟨s, hs, h⟩ := MPDA.prependPush_inputLTS_sMTr_iff.mp hrun
    exact ⟨s, hs, q, h⟩
  · rintro ⟨s, hs, q, hrun⟩
    exact ⟨none, rfl, some q, ⟨q, trivial, rfl⟩,
      MPDA.prependPush_inputLTS_sMTr_iff.mpr ⟨s, hs, hrun⟩⟩

/-- `EmptyStack.toPDA` preserves finiteness of transitions when `M.start` is finite. -/
theorem toPDA_finiteTransitions (M : EmptyStack State Symbol Γ) (hstart : M.start.Finite)
    (hfin : M.FiniteTransitions) : M.toPDA.FiniteTransitions :=
  MPDA.prependPush_finiteTransitions hstart hfin

end EmptyStack

/-! ### Acceptance-mode conversions from `PDA` -/

section BottomMarker

/-- Lift a one-stack operation on `Γ` to `Option Γ` (leaving the bottom marker `none` untouched). -/
private def liftOp : MPDA.Op 1 Γ → MPDA.Op 1 (Option Γ)
  | .nop => .nop
  | .push i γ => .push i (some γ)
  | .pop i γ => .pop i (some γ)

private theorem liftOp_apply {op : MPDA.Op 1 Γ} {s : List Γ} {σ' : MPDA.Stacks 1 (Option Γ)} :
    (liftOp op).Apply (MPDA.Stacks.single (s.map some ++ [none])) σ' ↔
      ∃ s', σ' = MPDA.Stacks.single (s'.map some ++ [none]) ∧
        op.Apply (MPDA.Stacks.single s) (MPDA.Stacks.single s') := by
  cases op with
  | nop =>
    simp only [liftOp, MPDA.Op.apply_nop, MPDA.Stacks.eq_single_iff, MPDA.Stacks.single]
    exact ⟨fun h => ⟨s, h, rfl⟩, by rintro ⟨s', h, rfl⟩; exact h⟩
  | push i γ =>
    simp only [liftOp, MPDA.Op.apply_push_single, MPDA.Stacks.eq_single_iff, MPDA.Stacks.single]
    exact ⟨fun h => ⟨γ :: s, by simpa using h, rfl⟩, by rintro ⟨s', h, rfl⟩; simpa using h⟩
  | pop i γ =>
    simp only [liftOp, MPDA.Op.apply_pop_single, MPDA.Stacks.eq_single_iff, MPDA.Stacks.single]
    constructor
    · rintro ⟨t, ht, hσ'⟩
      cases s with
      | nil => simp at ht
      | cons x xs =>
        simp only [List.map_cons, List.cons_append, List.cons.injEq, Option.some.injEq] at ht
        exact ⟨xs, ht.2 ▸ hσ', xs, congrArg (· :: xs) ht.1, rfl⟩
    · rintro ⟨s', hσ', _, hs, rfl⟩
      exact ⟨s'.map some ++ [none], by rw [hs]; rfl, hσ'⟩

/-- Augment `M` with a fresh bottom marker `none : Option Γ` and a terminal state `none : Option
State` entered by popping `none` from an accepting state of `M`. -/
private def withBottom (M : PDA State Symbol Γ) :
    MPDA 1 (Option State) (Option Symbol) (Option Γ) where
  Tr
    | some q, (a, .nop), some q' => M.Tr q (a, .nop) q'
    | some q, (a, .push i (some γ)), some q' => M.Tr q (a, .push i γ) q'
    | some q, (a, .pop i (some γ)), some q' => M.Tr q (a, .pop i γ) q'
    | some s', (none, .pop 0 none), none => s' ∈ M.accept
    | _, _, _ => False
  start := some '' M.start
  accept := {none}

private theorem withBottom_tr_lift {M : PDA State Symbol Γ} {q q' : State}
    {a : Option Symbol} {op : MPDA.Op 1 Γ} (h : M.Tr q (a, op) q') :
    (withBottom M).Tr (some q) (a, liftOp op) (some q') := by
  cases op <;> exact h

private theorem withBottom_mTr_lift {M : PDA State Symbol Γ} {q q' : State}
    {s s' : List Γ} {μs : List (Option Symbol × MPDA.Op 1 Γ)}
    (h : M.configLTS.MTr ⟨q, MPDA.Stacks.single s⟩ μs ⟨q', MPDA.Stacks.single s'⟩) :
    (withBottom M).configLTS.MTr
      ⟨some q, MPDA.Stacks.single (s.map some ++ [none])⟩
      (μs.map fun μ => (μ.1, liftOp μ.2))
      ⟨some q', MPDA.Stacks.single (s'.map some ++ [none])⟩ := by
  generalize hc₁ : (⟨q, MPDA.Stacks.single s⟩ : MPDA.Config 1 State Γ) = c₁ at h
  generalize hc₂ : (⟨q', MPDA.Stacks.single s'⟩ : MPDA.Config 1 State Γ) = c₂ at h
  induction h generalizing q s with
  | refl =>
    have hEq := hc₁.trans hc₂.symm
    obtain rfl : q = q' := congrArg MPDA.Config.state hEq
    obtain rfl : s = s' := congrFun (congrArg MPDA.Config.contents hEq) 0
    exact .refl
  | @stepL c₁ μ c₂ μs c₃ htr _ ih =>
    subst hc₁
    obtain ⟨hctr, happ⟩ := MPDA.configLTS_tr.mp htr
    have hσ₂ : c₂.contents = MPDA.Stacks.single (c₂.contents 0) := MPDA.Stacks.eq_single_iff.mpr rfl
    exact .stepL (MPDA.configLTS_tr.mpr ⟨withBottom_tr_lift hctr,
      liftOp_apply.mpr ⟨c₂.contents 0, rfl, hσ₂ ▸ happ⟩⟩)
      (ih (MPDA.Config.ext rfl hσ₂.symm) hc₂)

private theorem withBottom_tr_inv {M : PDA State Symbol Γ} {q : State} {s : List Γ}
    {a : Option Symbol} {op : MPDA.Op 1 (Option Γ)} {c₂ : MPDA.Config 1 (Option State) (Option Γ)}
    (htr : (withBottom M).configLTS.Tr
      ⟨some q, MPDA.Stacks.single (s.map some ++ [none])⟩ (a, op) c₂) :
    (a = none ∧ op = .pop 0 none ∧ s = [] ∧ q ∈ M.accept ∧ c₂ = ⟨none, MPDA.Stacks.empty⟩) ∨
    (∃ q₂ s₂ op', op = liftOp op' ∧
      c₂ = ⟨some q₂, MPDA.Stacks.single (s₂.map some ++ [none])⟩ ∧
      M.configLTS.Tr ⟨q, MPDA.Stacks.single s⟩ (a, op') ⟨q₂, MPDA.Stacks.single s₂⟩) := by
  obtain ⟨hctr, happ⟩ := MPDA.configLTS_tr.mp htr
  rcases c₂ with ⟨_ | q₂, σ₂⟩
  · rcases a, op with ⟨_ | _, _ | ⟨_, _⟩ | ⟨i, _ | γ⟩⟩
    · simp [withBottom] at hctr
    · simp [withBottom] at hctr
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain ⟨t, ht, hσ₂⟩ := MPDA.Op.apply_pop_single.mp happ
      cases s with
      | cons _ _ => simp at ht
      | nil =>
        obtain rfl : t = [] := by simpa using ht
        exact Or.inl ⟨rfl, rfl, rfl, hctr, MPDA.Config.ext rfl
          (hσ₂.trans MPDA.Stacks.empty_eq_single.symm)⟩
    all_goals simp [withBottom] at hctr
  · obtain ⟨op', rfl, hM⟩ : ∃ op', op = liftOp op' ∧ M.Tr q (a, op') q₂ := by
      rcases op with _ | ⟨i, _ | γ⟩ | ⟨i, _ | γ⟩
      · exact ⟨.nop, rfl, hctr⟩
      · simp [withBottom] at hctr
      · exact ⟨.push i γ, rfl, hctr⟩
      · simp [withBottom] at hctr
      · exact ⟨.pop i γ, rfl, hctr⟩
    obtain ⟨s₂, rfl, happ'⟩ := liftOp_apply.mp happ
    exact Or.inr ⟨q₂, s₂, op', rfl, rfl, MPDA.configLTS_tr.mpr ⟨hM, happ'⟩⟩

private theorem withBottom_mTr_inv {M : PDA State Symbol Γ} {q : State} {s : List Γ}
    {μs : List (Option Symbol × MPDA.Op 1 (Option Γ))}
    {c' : MPDA.Config 1 (Option State) (Option Γ)}
    (h : (withBottom M).configLTS.MTr ⟨some q, MPDA.Stacks.single (s.map some ++ [none])⟩ μs c') :
    (∃ q' s' νs, c' = ⟨some q', MPDA.Stacks.single (s'.map some ++ [none])⟩ ∧
      μs.map Prod.fst = νs.map Prod.fst ∧
      M.configLTS.MTr ⟨q, MPDA.Stacks.single s⟩ νs ⟨q', MPDA.Stacks.single s'⟩) ∨
    (∃ s' ∈ M.accept, ∃ νs, c' = ⟨none, MPDA.Stacks.empty⟩ ∧
      (μs.map Prod.fst).reduceOption = (νs.map Prod.fst).reduceOption ∧
      M.configLTS.MTr ⟨q, MPDA.Stacks.single s⟩ νs ⟨s', MPDA.Stacks.empty⟩) := by
  generalize hc : (⟨some q, MPDA.Stacks.single (s.map some ++ [none])⟩ :
    MPDA.Config 1 (Option State) (Option Γ)) = c at h
  induction h generalizing q s with
  | refl =>
    subst hc
    exact Or.inl ⟨q, s, [], rfl, rfl, .refl⟩
  | @stepL c₁ μ c₂ μs c₃ htr hrest ih =>
    subst hc
    rcases μ with ⟨a, op⟩
    rcases withBottom_tr_inv htr with ⟨rfl, rfl, rfl, hq, rfl⟩ | ⟨q₂, s₂, op', rfl, rfl, hstep⟩
    · cases hrest with
      | refl => exact Or.inr ⟨q, hq, [], rfl, rfl, by rw [MPDA.Stacks.empty_eq_single]; exact .refl⟩
      | stepL htr' _ => exact False.elim (MPDA.configLTS_tr.mp htr').1
    · rcases ih rfl with ⟨q', s', νs, rfl, hmap, hm⟩ | ⟨s', hs', νs, rfl, hred, hm⟩
      · exact Or.inl ⟨q', s', (a, op') :: νs, rfl, by simp [hmap], .stepL hstep hm⟩
      · exact Or.inr ⟨s', hs', (a, op') :: νs, rfl, by cases a <;> simp [hred], .stepL hstep hm⟩

private theorem withBottom_accept_run {M : PDA State Symbol Γ} {s s' : State}
    {μs : List (Option Symbol × MPDA.Op 1 Γ)} {xs : List Symbol}
    (hs' : s' ∈ M.accept) (hred : (μs.map Prod.fst).reduceOption = xs)
    (hrun : M.configLTS.MTr ⟨s, MPDA.Stacks.empty⟩ μs ⟨s', MPDA.Stacks.empty⟩) :
    ∃ νs : List (Option Symbol × MPDA.Op 1 (Option Γ)),
      (νs.map Prod.fst).reduceOption = xs ∧
      (withBottom M).configLTS.MTr ⟨some s, MPDA.Stacks.single [none]⟩ νs
        ⟨none, MPDA.Stacks.empty⟩ := by
  rw [MPDA.Stacks.empty_eq_single] at hrun
  have hlifted : (withBottom M).configLTS.MTr ⟨some s, MPDA.Stacks.single [none]⟩
      (μs.map fun μ => (μ.1, liftOp μ.2)) ⟨some s', MPDA.Stacks.single [none]⟩ := by
    simpa using withBottom_mTr_lift hrun
  have hpop : (withBottom M).configLTS.Tr
      ⟨some s', MPDA.Stacks.single ([none] : List (Option Γ))⟩
      (none, .pop 0 none) ⟨none, MPDA.Stacks.empty⟩ :=
    MPDA.configLTS_tr.mpr ⟨hs', MPDA.Op.apply_pop_single.mpr
      ⟨[], rfl, MPDA.Stacks.empty_eq_single.symm⟩⟩
  refine ⟨(μs.map fun μ => (μ.1, liftOp μ.2)) ++ [(none, .pop 0 none)], ?_,
    hlifted.comp _ (LTS.MTr.single _ hpop)⟩
  simpa [List.map_append, List.reduceOption_append, Function.comp_def] using hred

private theorem withBottom_finiteTransitions (M : PDA State Symbol Γ)
    (hacc : M.accept.Finite) (hfin : M.FiniteTransitions) : (withBottom M).FiniteTransitions := by
  refine (Set.Finite.union
    (hfin.image fun t => ⟨some t.src, t.symbol, liftOp t.op, some t.dst⟩)
    (hacc.image fun s' => ⟨some s', none, .pop 0 none, none⟩)).subset ?_
  rintro ⟨src, sym, op, dst⟩ ht
  cases src with
  | none => simp [withBottom] at ht
  | some q =>
    cases dst with
    | none =>
      cases sym with
      | some _ => simp [withBottom] at ht
      | none =>
        cases op with
        | nop | push _ _ => simp [withBottom] at ht
        | pop i γ =>
          obtain rfl : i = 0 := Subsingleton.elim i 0
          cases γ with
          | some _ => simp [withBottom] at ht
          | none => exact Or.inr ⟨q, ht, rfl⟩
    | some q' =>
      cases op with
      | nop => exact Or.inl ⟨⟨q, sym, .nop, q'⟩, ht, rfl⟩
      | push i γ =>
        cases γ with
        | none => simp [withBottom] at ht
        | some γ => exact Or.inl ⟨⟨q, sym, .push i γ, q'⟩, ht, rfl⟩
      | pop i γ =>
        cases γ with
        | none => simp [withBottom] at ht
        | some γ => exact Or.inl ⟨⟨q, sym, .pop i γ, q'⟩, ht, rfl⟩

/-- Convert a `PDA` (final state and empty stack) to a `PDA.EmptyStack` by placing a fresh bottom
marker `none` beneath `M`'s stack and popping it upon reaching `M.accept`. -/
def toEmptyStack (M : PDA State Symbol Γ) :
    EmptyStack (Option State) Symbol (Option Γ) where
  toLTS := (withBottom M).toLTS
  start := (withBottom M).start
  bottom := none

/-- The initial states of `M.toEmptyStack` are `some '' M.start`. -/
@[simp]
theorem toEmptyStack_start (M : PDA State Symbol Γ) : M.toEmptyStack.start = some '' M.start := by
  rfl

/-- The initial stack symbol of `M.toEmptyStack` is the fresh bottom marker `none`. -/
@[simp]
theorem toEmptyStack_bottom (M : PDA State Symbol Γ) : M.toEmptyStack.bottom = none := by rfl

/-- `PDA.toEmptyStack` preserves the accepted language exactly. -/
theorem language_toEmptyStack (M : PDA State Symbol Γ) :
    Acceptor.language M.toEmptyStack = Acceptor.language M := by
  have hlts : M.toEmptyStack.toMPDA.configLTS = (withBottom M).configLTS :=
    MPDA.configLTS_eq_of_toLTS_eq rfl
  ext xs
  rw [Acceptor.mem_language, Acceptor.mem_language, EmptyStack.accepts_iff, PDA.accepts_iff, hlts]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, q, μs, hred, hrun⟩
    have hrun' : (withBottom M).configLTS.MTr
        ⟨some s, MPDA.Stacks.single (([] : List Γ).map some ++ [none])⟩ μs
        ⟨q, MPDA.Stacks.empty⟩ := hrun
    rcases withBottom_mTr_inv hrun' with ⟨q', s', _, heq, -, -⟩ | ⟨s', hs', νs, -, hνs, hm⟩
    · have hσ := congrArg (fun c => c.contents 0) heq
      simp [MPDA.Stacks.empty, MPDA.Stacks.single] at hσ
    · exact ⟨s, hs, s', hs', νs, hνs.symm.trans hred, by rwa [← MPDA.Stacks.empty_eq_single] at hm⟩
  · rintro ⟨s, hs, s', hs', μs, hred, hrun⟩
    obtain ⟨νs, hνs, hwb⟩ := withBottom_accept_run hs' hred hrun
    exact ⟨some s, ⟨s, hs, rfl⟩, none, νs, hνs, hwb⟩

/-- `PDA.toEmptyStack` preserves finiteness of transitions when `M.accept` is finite. -/
theorem toEmptyStack_finiteTransitions (M : PDA State Symbol Γ) (hacc : M.accept.Finite)
    (hfin : M.FiniteTransitions) : M.toEmptyStack.FiniteTransitions :=
  withBottom_finiteTransitions M hacc hfin

/-- Convert a `PDA` (final state and empty stack) to a `PDA.FinalState` (final state with
arbitrary final stack) by pushing a fresh bottom marker and accepting only after popping it. -/
def toFinalState (M : PDA State Symbol Γ) :
    FinalState (Option (Option State)) Symbol (Option Γ) :=
  ⟨(withBottom M).prependPush none⟩

/-- The initial state set of `M.toFinalState` is `{none}`. -/
@[simp]
theorem toFinalState_start (M : PDA State Symbol Γ) : M.toFinalState.start = {none} := by rfl

/-- The accepting state set of `M.toFinalState` is `{some none}`. -/
@[simp]
theorem toFinalState_accept (M : PDA State Symbol Γ) : M.toFinalState.accept = {some none} := by
  simp [toFinalState, MPDA.prependPush, withBottom]

/-- `PDA.toFinalState` preserves the accepted language exactly. -/
theorem language_toFinalState (M : PDA State Symbol Γ) :
    Acceptor.language M.toFinalState = Acceptor.language M := by
  ext xs
  rw [Acceptor.mem_language, Acceptor.mem_language, FinalState.accepts_iff, PDA.accepts_iff]
  constructor
  · rintro ⟨_, hst, _, hacc, σ, μs, hred, hrun⟩
    simp only [toFinalState, MPDA.prependPush, Set.mem_singleton_iff, Set.mem_image,
      withBottom] at hst hacc
    subst hst
    obtain ⟨_, rfl, rfl⟩ := hacc
    obtain ⟨_, ⟨s, hs, rfl⟩, μs', rfl, hrun'⟩ := MPDA.prependPush_configLTS_mTr_iff.mp hrun
    have hrun'' : (withBottom M).configLTS.MTr
        ⟨some s, MPDA.Stacks.single (([] : List Γ).map some ++ [none])⟩ μs' ⟨none, σ⟩ := hrun'
    rcases withBottom_mTr_inv hrun'' with ⟨_, _, _, heq, -, -⟩ | ⟨s', hs', νs, -, hνs, hm⟩
    · simp at heq
    · refine ⟨s, hs, s', hs', νs, ?_, by rwa [← MPDA.Stacks.empty_eq_single] at hm⟩
      simpa [List.reduceOption] using hνs.symm.trans hred
  · rintro ⟨s, hs, s', hs', μs, hred, hrun⟩
    obtain ⟨νs, hνs, hwb⟩ := withBottom_accept_run hs' hred hrun
    refine ⟨none, rfl, some none, ⟨none, rfl, rfl⟩, MPDA.Stacks.empty,
      (none, .push 0 none) :: νs, by simpa [List.reduceOption] using hνs,
      MPDA.prependPush_configLTS_mTr_iff.mpr ⟨some s, ⟨s, hs, rfl⟩, νs, rfl, hwb⟩⟩

/-- `PDA.toFinalState` preserves finiteness of transitions when `M.start` and `M.accept` are
finite. -/
theorem toFinalState_finiteTransitions (M : PDA State Symbol Γ)
    (hstart : M.start.Finite) (hacc : M.accept.Finite) (hfin : M.FiniteTransitions) :
    M.toFinalState.FiniteTransitions :=
  MPDA.prependPush_finiteTransitions (hstart.image _) (withBottom_finiteTransitions M hacc hfin)

end BottomMarker

/-! ### Converting `PDA.FinalState` to `PDA` -/

namespace FinalState

/-- Predicate recording stack symbols that some transition of `M` pushes onto stack `0`. -/
private def PushedBy (M : FinalState State Symbol Γ) (γ : Γ) : Prop :=
  ∃ q a q', M.Tr q (a, .push 0 γ) q'

/-- Convert a `PDA.FinalState` (arbitrary final stack) to a `PDA` (final state and empty stack) by
adding a draining state `none` reachable from `M.accept` that ε-pops any symbol pushed by `M`. -/
def toPDA (M : FinalState State Symbol Γ) : PDA (Option State) Symbol Γ where
  Tr
    | some q, μ, some q' => M.Tr q μ q'
    | some s', (none, .nop), none => s' ∈ M.accept
    | none, (none, .pop 0 γ), none => PushedBy M γ
    | _, _, _ => False
  start := some '' M.start
  accept := {none}

/-- The initial states of `M.toPDA` are `some '' M.start`. -/
@[simp]
theorem toPDA_start (M : FinalState State Symbol Γ) : M.toPDA.start = some '' M.start := by rfl

/-- The accepting state set of `M.toPDA` is `{none}`. -/
@[simp]
theorem toPDA_accept (M : FinalState State Symbol Γ) : M.toPDA.accept = {none} := by rfl

private theorem pushedBy_of_configLTS_mTr {M : FinalState State Symbol Γ}
    {c c' : MPDA.Config 1 State Γ} {μs : List (Option Symbol × MPDA.Op 1 Γ)}
    (h : M.configLTS.MTr c μs c') (hc : ∀ γ ∈ c.contents 0, PushedBy M γ) :
    ∀ γ ∈ c'.contents 0, PushedBy M γ := by
  induction h with
  | refl => exact hc
  | @stepL c₁ μ c₂ _ _ htr _ ih =>
    apply ih
    obtain ⟨hctr, happ⟩ := MPDA.configLTS_tr.mp htr
    rcases μ with ⟨a, _ | ⟨i, γ⟩ | ⟨i, γ⟩⟩
    · exact MPDA.Op.apply_nop.mp happ ▸ hc
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [MPDA.Op.apply_push.mp happ, Function.update_self]
      rintro δ hδ
      rcases List.mem_cons.mp hδ with rfl | hδ
      · exact ⟨c₁.state, a, c₂.state, hctr⟩
      · exact hc δ hδ
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      have htop := congrFun (MPDA.Op.apply_pop.mp happ) 0
      rw [Function.update_self] at htop
      exact fun δ hδ => hc δ (htop ▸ List.mem_cons_of_mem γ hδ)

private theorem toPDA_drain {M : FinalState State Symbol Γ} :
    ∀ (s : List Γ), (∀ γ ∈ s, PushedBy M γ) →
      M.toPDA.configLTS.MTr ⟨none, MPDA.Stacks.single s⟩
        (s.map fun γ => (none, MPDA.Op.pop 0 γ)) ⟨none, MPDA.Stacks.empty⟩
  | [], _ => by
    rw [MPDA.Stacks.empty_eq_single]
    exact .refl
  | γ :: s, hs =>
    have hstep : M.toPDA.configLTS.Tr ⟨none, MPDA.Stacks.single (γ :: s)⟩
        (none, MPDA.Op.pop 0 γ) ⟨none, MPDA.Stacks.single s⟩ :=
      MPDA.configLTS_tr.mpr ⟨hs γ List.mem_cons_self, MPDA.Op.apply_pop_single.mpr ⟨s, rfl, rfl⟩⟩
    .stepL hstep (toPDA_drain s fun δ hδ => hs δ (List.mem_cons_of_mem γ hδ))

private theorem toPDA_lift {M : FinalState State Symbol Γ} {c c' : MPDA.Config 1 State Γ}
    {μs : List (Option Symbol × MPDA.Op 1 Γ)} (h : M.configLTS.MTr c μs c') :
    M.toPDA.configLTS.MTr ⟨some c.state, c.contents⟩ μs ⟨some c'.state, c'.contents⟩ := by
  induction h with
  | refl => exact .refl
  | @stepL c₁ μ c₂ μs c₃ htr _ ih =>
    obtain ⟨hctr, happ⟩ := MPDA.configLTS_tr.mp htr
    have hstep : M.toPDA.configLTS.Tr ⟨some c₁.state, c₁.contents⟩ μ
        ⟨some c₂.state, c₂.contents⟩ :=
      MPDA.configLTS_tr.mpr ⟨hctr, happ⟩
    exact .stepL hstep ih

private theorem toPDA_from_none {M : FinalState State Symbol Γ}
    {σ : MPDA.Stacks 1 Γ} {μs : List (Option Symbol × MPDA.Op 1 Γ)}
    {c' : MPDA.Config 1 (Option State) Γ}
    (h : M.toPDA.configLTS.MTr ⟨none, σ⟩ μs c') :
    (μs.map Prod.fst).reduceOption = [] := by
  generalize hc : (⟨none, σ⟩ : MPDA.Config 1 (Option State) Γ) = c at h
  induction h generalizing σ with
  | refl => rfl
  | @stepL c₁ μ c₂ μs c₃ htr _ ih =>
    subst hc
    obtain ⟨hctr, -⟩ := MPDA.configLTS_tr.mp htr
    rcases μ with ⟨a, op⟩
    cases hs₂ : c₂.state with
    | some _ => simp [toPDA, hs₂] at hctr
    | none =>
      cases a with
      | some _ => simp [toPDA, hs₂] at hctr
      | none =>
        simpa [List.reduceOption] using ih (σ := c₂.contents) (MPDA.Config.ext hs₂.symm rfl)

private theorem toPDA_split {M : FinalState State Symbol Γ} {q : State} {σ : MPDA.Stacks 1 Γ}
    {μs : List (Option Symbol × MPDA.Op 1 Γ)} {σ' : MPDA.Stacks 1 Γ}
    (h : M.toPDA.configLTS.MTr ⟨some q, σ⟩ μs ⟨none, σ'⟩) :
    ∃ s' ∈ M.accept, ∃ σ₁ νs, (νs.map Prod.fst).reduceOption = (μs.map Prod.fst).reduceOption ∧
      M.configLTS.MTr ⟨q, σ⟩ νs ⟨s', σ₁⟩ := by
  generalize hc₁ : (⟨some q, σ⟩ : MPDA.Config 1 (Option State) Γ) = c₁ at h
  generalize hc₂ : (⟨none, σ'⟩ : MPDA.Config 1 (Option State) Γ) = c₂ at h
  induction h generalizing q σ with
  | refl => cases congrArg MPDA.Config.state (hc₁.trans hc₂.symm)
  | @stepL c₁ μ c₂ μs c₃ htr hrest ih =>
    subst hc₁
    obtain ⟨hctr, happ⟩ := MPDA.configLTS_tr.mp htr
    rcases c₂ with ⟨_ | q₂, σ₂⟩
    · rcases μ with ⟨_ | _, _ | ⟨_, _⟩ | ⟨_, _⟩⟩
      · exact ⟨q, hctr, σ, [], by simpa [List.map_cons] using (toPDA_from_none hrest).symm, .refl⟩
      all_goals exact False.elim hctr
    · simp only [toPDA] at hctr
      obtain ⟨s', hs', σ₁, νs, hred, hm⟩ := ih rfl hc₂
      refine ⟨s', hs', σ₁, μ :: νs, ?_, .stepL (MPDA.configLTS_tr.mpr ⟨hctr, happ⟩) hm⟩
      rcases μ with ⟨a, op⟩
      rw [List.map_cons, List.map_cons]
      cases a <;> simp [hred]

/-- `FinalState.toPDA` preserves the accepted language exactly. -/
theorem language_toPDA (M : FinalState State Symbol Γ) :
    Acceptor.language M.toPDA = Acceptor.language M := by
  ext xs
  rw [Acceptor.mem_language, Acceptor.mem_language, PDA.accepts_iff, FinalState.accepts_iff]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, _, rfl, μs, hred, hrun⟩
    obtain ⟨s', hs', σ₁, νs, hνs, hm⟩ := toPDA_split hrun
    exact ⟨s, hs, s', hs', σ₁, νs, hνs.trans hred, hm⟩
  · rintro ⟨s, hs, s', hs', σ, μs, hred, hrun⟩
    have hpushed : ∀ γ ∈ σ 0, PushedBy M γ :=
      pushedBy_of_configLTS_mTr hrun (by simp [MPDA.Stacks.empty])
    have hσ : σ = MPDA.Stacks.single (σ 0) := MPDA.Stacks.eq_single_iff.mpr rfl
    have hswitch : M.toPDA.configLTS.Tr ⟨some s', σ⟩ (none, .nop) ⟨none, σ⟩ :=
      MPDA.configLTS_tr.mpr ⟨hs', MPDA.Op.apply_nop.mpr rfl⟩
    refine ⟨some s, ⟨s, hs, rfl⟩, none, rfl,
      μs ++ (none, .nop) :: ((σ 0).map fun γ => (none, MPDA.Op.pop 0 γ)), ?_,
      (toPDA_lift hrun).comp _ (.stepL hswitch (hσ ▸ toPDA_drain (σ 0) hpushed))⟩
    simpa [List.map_append, List.reduceOption_append, List.map_map, Function.comp_def,
      List.reduceOption_eq_nil_iff] using hred

/-- `FinalState.toPDA` preserves finiteness of transitions when `M.accept` is finite. -/
theorem toPDA_finiteTransitions (M : FinalState State Symbol Γ) (hacc : M.accept.Finite)
    (hfin : M.FiniteTransitions) : M.toPDA.FiniteTransitions := by
  have hP : {γ : Γ | PushedBy M γ}.Finite := by
    let proj : MPDA.Transition 1 State (Option Symbol) Γ → Option Γ :=
      fun t => match t.op with | .push 0 γ => some γ | _ => none
    have hsub : some '' {γ : Γ | PushedBy M γ} ⊆
        proj '' {t : MPDA.Transition 1 State (Option Symbol) Γ |
          M.Tr t.src (t.symbol, t.op) t.dst} := by
      rintro _ ⟨γ, ⟨q, a, q', htr⟩, rfl⟩
      exact ⟨⟨q, a, .push 0 γ, q'⟩, htr, rfl⟩
    exact Set.Finite.of_finite_image ((hfin.image proj).subset hsub)
      (fun _ _ _ _ h => Option.some.inj h)
  refine (Set.Finite.union
    (Set.Finite.union
      (hfin.image fun t => ⟨some t.src, t.symbol, t.op, some t.dst⟩)
      (hacc.image fun s' => ⟨some s', none, .nop, none⟩))
    (hP.image fun γ => ⟨none, none, .pop 0 γ, none⟩)).subset ?_
  rintro ⟨src, sym, op, dst⟩ ht
  cases src with
  | none =>
    cases dst with
    | some _ => simp [toPDA] at ht
    | none =>
      cases sym with
      | some _ => simp [toPDA] at ht
      | none =>
        cases op with
        | nop | push _ _ => simp [toPDA] at ht
        | pop i γ =>
          obtain rfl : i = 0 := Subsingleton.elim i 0
          exact Or.inr ⟨γ, ht, rfl⟩
  | some q =>
    cases dst with
    | some q' => exact Or.inl (Or.inl ⟨⟨q, sym, op, q'⟩, ht, rfl⟩)
    | none =>
      cases sym with
      | some _ => simp [toPDA] at ht
      | none =>
        cases op with
        | push _ _ | pop _ _ => simp [toPDA] at ht
        | nop => exact Or.inl (Or.inr ⟨q, ht, rfl⟩)

end FinalState

end PDA

/-! ### Shared stack-replacement rule compiler -/

/-- A single-step stack-replacement transition of a one-stack pushdown automaton: from control
state `src`, consuming optional input `label` and popping `pop` from the top of the stack, move to
`dst` and push `push` (head becomes the new stack top). -/
@[ext]
structure PushdownRule (State Symbol Γ : Type*) where
  /-- Source control state. -/
  src : State
  /-- Input symbol consumed, or `none` for an ε-transition. -/
  label : Option Symbol
  /-- Stack symbol popped from the top of the stack. -/
  pop : Γ
  /-- Destination control state. -/
  dst : State
  /-- Sequence of stack symbols pushed in place of `pop`, with the new stack top first. -/
  push : List Γ
  deriving DecidableEq

namespace PushdownRule

variable {State Symbol Γ : Type*}

/-- Direct one-step stack-replacement LTS on one-stack configurations. -/
def replaceLTS (rules : Set (PushdownRule State Symbol Γ)) :
    LTS (MPDA.Config 1 State Γ) (Option Symbol) where
  Tr c a c' := ∃ r ∈ rules, r.src = c.state ∧ r.label = a ∧ r.dst = c'.state ∧
    ∃ tail, c.contents 0 = r.pop :: tail ∧ c'.contents 0 = r.push ++ tail

/-- Characterization of a single step in `replaceLTS rules`. -/
@[simp]
theorem replaceLTS_tr {rules : Set (PushdownRule State Symbol Γ)}
    {c c' : MPDA.Config 1 State Γ} {a : Option Symbol} :
    (replaceLTS rules).Tr c a c' ↔
      ∃ r ∈ rules, r.src = c.state ∧ r.label = a ∧ r.dst = c'.state ∧
        ∃ tail, c.contents 0 = r.pop :: tail ∧ c'.contents 0 = r.push ++ tail :=
  Iff.rfl

/-- Control states of the primitive one-stack `MPDA` compiling `rules`: either ready to execute a
rule in state `q`, or mid-push at countdown index `idx` of a rule `r ∈ rules`. -/
inductive SimState (rules : Set (PushdownRule State Symbol Γ)) where
  /-- Ready at control state `q`. -/
  | ready (q : State)
  /-- Pushing remaining symbols `r.push[idx]`, …, `r.push[0]` of rule `r`. -/
  | pushing (r : PushdownRule State Symbol Γ) (hr : r ∈ rules) (idx : Fin r.push.length)

/-- `SimState rules` is finite whenever `State` and `rules` are finite. -/
instance [Finite State] {rules : Set (PushdownRule State Symbol Γ)} [Finite rules] :
    Finite (SimState rules) := by
  let f : SimState rules → State ⊕ (Σ r : rules, Fin r.val.push.length)
    | .ready q => .inl q
    | .pushing r hr idx => .inr ⟨⟨r, hr⟩, idx⟩
  refine Finite.of_injective f fun x y h => ?_
  cases x <;> cases y
  · simp only [f, Sum.inl.injEq] at h
    rw [h]
  · simp [f] at h
  · simp [f] at h
  · simp only [f, Sum.inr.injEq, Sigma.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨hr, hidx⟩ := h
    subst hr
    cases hidx
    rfl

/-- Compile a set of stack-replacement rules into a primitive one-stack `MPDA`. Each rule `r`
executes by popping `r.pop` on `r.label` and then pushing `r.push` from back to front on ε-steps. -/
def compileMPDA (rules : Set (PushdownRule State Symbol Γ))
    (start accept : Set State) : MPDA 1 (SimState rules) (Option Symbol) Γ where
  Tr
    | .ready q, (a, .pop 0 γ), .ready q' =>
        ∃ r ∈ rules, r.src = q ∧ r.label = a ∧ r.pop = γ ∧ r.dst = q' ∧ r.push = []
    | .ready q, (a, .pop 0 γ), .pushing r _ idx =>
        r.src = q ∧ r.label = a ∧ r.pop = γ ∧ idx.val + 1 = r.push.length
    | .pushing r _ idx, (none, .push 0 γ), .ready q' =>
        idx.val = 0 ∧ γ = r.push[idx.val]'idx.isLt ∧ q' = r.dst
    | .pushing r₁ _ idx₁, (none, .push 0 γ), .pushing r₂ _ idx₂ =>
        r₁ = r₂ ∧ idx₂.val + 1 = idx₁.val ∧ γ = r₁.push[idx₁.val]'idx₁.isLt
    | _, _, _ => False
  start := .ready '' start
  accept := .ready '' accept

/-- The initial states of `compileMPDA rules start accept` are `SimState.ready '' start`. -/
@[simp]
theorem compileMPDA_start (rules : Set (PushdownRule State Symbol Γ))
    (start accept : Set State) :
    (compileMPDA rules start accept).start = SimState.ready '' start := by rfl

/-- The accepting states of `compileMPDA rules start accept` are `SimState.ready '' accept`. -/
@[simp]
theorem compileMPDA_accept (rules : Set (PushdownRule State Symbol Γ))
    (start accept : Set State) :
    (compileMPDA rules start accept).accept = SimState.ready '' accept := by rfl

/-- The primitive ε-push trace produced when finishing a rule `r` from countdown index `j` down to
`0`. -/
private def pushTrace (r : PushdownRule State Symbol Γ) :
    (j : ℕ) → j < r.push.length → List (Option Symbol × MPDA.Op 1 Γ)
  | 0, hj => [(none, .push 0 (r.push[0]'hj))]
  | j + 1, hj => (none, .push 0 (r.push[j + 1]'hj)) :: pushTrace r j (Nat.lt_of_succ_lt hj)

private theorem length_pushTrace (r : PushdownRule State Symbol Γ) :
    ∀ (j : ℕ) (hj : j < r.push.length), (pushTrace r j hj).length = j + 1
  | 0, _ => rfl
  | j + 1, hj => by simp [pushTrace, length_pushTrace r j (Nat.lt_of_succ_lt hj)]

private theorem reduceOption_pushTrace (r : PushdownRule State Symbol Γ) :
    ∀ (j : ℕ) (hj : j < r.push.length), ((pushTrace r j hj).map Prod.fst).reduceOption = []
  | 0, _ => rfl
  | j + 1, hj => by
    simp only [pushTrace, List.map_cons, List.reduceOption]
    exact reduceOption_pushTrace r j (Nat.lt_of_succ_lt hj)

private theorem compileMPDA_push_chain {rules : Set (PushdownRule State Symbol Γ)}
    {start accept : Set State} {r : PushdownRule State Symbol Γ} (hr : r ∈ rules) :
    ∀ (j : ℕ) (hj : j < r.push.length) (tail : List Γ),
      (compileMPDA rules start accept).configLTS.MTr
        ⟨.pushing r hr ⟨j, hj⟩, MPDA.Stacks.single (r.push.drop (j + 1) ++ tail)⟩
        (pushTrace r j hj)
        ⟨.ready r.dst, MPDA.Stacks.single (r.push ++ tail)⟩
  | 0, hj, tail => by
    have hstep : (compileMPDA rules start accept).configLTS.Tr
        ⟨.pushing r hr ⟨0, hj⟩, MPDA.Stacks.single (r.push.drop 1 ++ tail)⟩
        (none, .push 0 (r.push[0]'hj))
        ⟨.ready r.dst, MPDA.Stacks.single (r.push ++ tail)⟩ := by
      refine MPDA.configLTS_tr.mpr ⟨⟨rfl, rfl, rfl⟩, ?_⟩
      rw [MPDA.Op.apply_push_single, MPDA.Stacks.eq_single_iff]
      simp only [MPDA.Stacks.single, ← List.cons_append, List.cons_getElem_drop_succ,
        List.drop_zero]
    exact LTS.MTr.single _ hstep
  | j + 1, hj, tail => by
    have hj' : j < r.push.length := Nat.lt_of_succ_lt hj
    have hstep : (compileMPDA rules start accept).configLTS.Tr
        ⟨.pushing r hr ⟨j + 1, hj⟩, MPDA.Stacks.single (r.push.drop (j + 2) ++ tail)⟩
        (none, .push 0 (r.push[j + 1]'hj))
        ⟨.pushing r hr ⟨j, hj'⟩, MPDA.Stacks.single (r.push.drop (j + 1) ++ tail)⟩ := by
      refine MPDA.configLTS_tr.mpr ⟨⟨rfl, rfl, rfl⟩, ?_⟩
      rw [MPDA.Op.apply_push_single, MPDA.Stacks.eq_single_iff]
      simp only [MPDA.Stacks.single, ← List.cons_append, List.cons_getElem_drop_succ]
    exact .stepL hstep (compileMPDA_push_chain hr j hj' tail)

/-- Executing a single rule `r ∈ rules` in `compileMPDA` takes exactly `1 + r.push.length`
primitive `MPDA` steps (one pop followed by `r.push.length` ε-pushes). -/
theorem compileMPDA_configLTS_step {rules : Set (PushdownRule State Symbol Γ)}
    {start accept : Set State} {r : PushdownRule State Symbol Γ} (hr : r ∈ rules) (tail : List Γ) :
    ∃ μs : List (Option Symbol × MPDA.Op 1 Γ),
      μs.length = 1 + r.push.length ∧
      (μs.map Prod.fst).reduceOption = Option.toList r.label ∧
      (compileMPDA rules start accept).configLTS.MTr
        ⟨.ready r.src, MPDA.Stacks.single (r.pop :: tail)⟩ μs
        ⟨.ready r.dst, MPDA.Stacks.single (r.push ++ tail)⟩ := by
  by_cases hpush : r.push = []
  · have hstep : (compileMPDA rules start accept).configLTS.Tr
        ⟨.ready r.src, MPDA.Stacks.single (r.pop :: tail)⟩ (r.label, .pop 0 r.pop)
        ⟨.ready r.dst, MPDA.Stacks.single (r.push ++ tail)⟩ :=
      MPDA.configLTS_tr.mpr ⟨⟨r, hr, rfl, rfl, rfl, rfl, hpush⟩,
        MPDA.Op.apply_pop_single.mpr ⟨tail, rfl, by simp [hpush]⟩⟩
    refine ⟨[(r.label, .pop 0 r.pop)], by simp [hpush], ?_, LTS.MTr.single _ hstep⟩
    cases r.label <;> rfl
  · have hpos : 0 < r.push.length := List.length_pos_of_ne_nil hpush
    have hlt : r.push.length - 1 < r.push.length := Nat.sub_lt hpos Nat.zero_lt_one
    have hfirst : (compileMPDA rules start accept).configLTS.Tr
        ⟨.ready r.src, MPDA.Stacks.single (r.pop :: tail)⟩ (r.label, .pop 0 r.pop)
        ⟨.pushing r hr ⟨r.push.length - 1, hlt⟩, MPDA.Stacks.single tail⟩ :=
      MPDA.configLTS_tr.mpr ⟨⟨rfl, rfl, rfl, Nat.sub_add_cancel hpos⟩,
        MPDA.Op.apply_pop_single.mpr ⟨tail, rfl, rfl⟩⟩
    have hchain := compileMPDA_push_chain (start := start) (accept := accept) hr
      (r.push.length - 1) hlt tail
    rw [Nat.sub_add_cancel hpos, List.drop_length, List.nil_append] at hchain
    refine ⟨(r.label, .pop 0 r.pop) :: pushTrace r (r.push.length - 1) hlt, ?_, ?_,
      .stepL hfirst hchain⟩
    · simp only [List.length_cons, length_pushTrace]
      omega
    · have hred := reduceOption_pushTrace r (r.push.length - 1) hlt
      rw [List.map_cons]
      cases hlab : r.label <;> simp [hred]

/-- Project a `compileMPDA` configuration to the target configuration of `replaceLTS` that it is
about to reach once any in-flight rule pushes finish. -/
private def targetConfig {rules : Set (PushdownRule State Symbol Γ)} :
    MPDA.Config 1 (SimState rules) Γ → MPDA.Config 1 State Γ
  | ⟨.ready q, σ⟩ => ⟨q, σ⟩
  | ⟨.pushing r _ idx, σ⟩ => ⟨r.dst, MPDA.Stacks.single (r.push.take (idx.val + 1) ++ σ 0)⟩

private theorem compileMPDA_tr_target {rules : Set (PushdownRule State Symbol Γ)}
    {start accept : Set State} {c₁ c₂ : MPDA.Config 1 (SimState rules) Γ}
    {a : Option Symbol} {op : MPDA.Op 1 Γ}
    (htr : (compileMPDA rules start accept).configLTS.Tr c₁ (a, op) c₂) :
    (replaceLTS rules).Tr (targetConfig c₁) a (targetConfig c₂) ∨
      (a = none ∧ targetConfig c₁ = targetConfig c₂) := by
  rcases c₁, c₂ with ⟨⟨st₁, σ₁⟩, ⟨st₂, σ₂⟩⟩
  obtain ⟨hctr, happ⟩ := MPDA.configLTS_tr.mp htr
  obtain ⟨s₁, rfl⟩ : ∃ s₁, σ₁ = MPDA.Stacks.single s₁ := ⟨σ₁ 0, MPDA.Stacks.eq_single_iff.mpr rfl⟩
  rcases st₁ with q | ⟨r₁, hr₁, idx₁⟩
  · cases op with
    | pop i γ =>
      obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain ⟨tail, htail, rfl⟩ := MPDA.Op.apply_pop_single.mp happ
      rcases st₂ with _ | ⟨r, hr, idx⟩
      · obtain ⟨r, hr, rfl, rfl, rfl, rfl, hpush⟩ := hctr
        exact Or.inl ⟨r, hr, rfl, rfl, rfl, tail, htail, hpush ▸ rfl⟩
      · obtain ⟨rfl, rfl, rfl, hidx⟩ := hctr
        exact Or.inl ⟨r, hr, rfl, rfl, rfl, tail, htail,
          congrArg (· ++ tail) (by rw [hidx, List.take_length])⟩
    | _ => cases st₂ <;> exact False.elim hctr
  · cases a with
    | some _ => cases st₂ <;> exact False.elim hctr
    | none =>
      cases op with
      | push i γ =>
        obtain rfl : i = 0 := Subsingleton.elim i 0
        obtain rfl := MPDA.Op.apply_push_single.mp happ
        have htake := congrArg (· ++ s₁) (List.take_succ_eq_append_getElem idx₁.isLt)
        rcases st₂ with _ | ⟨r₂, hr₂, idx₂⟩
        · obtain ⟨h0, rfl, rfl⟩ := hctr
          exact Or.inr ⟨rfl, MPDA.Config.ext rfl (congrArg MPDA.Stacks.single (by
            simpa [show r₁.push.take idx₁.val = [] by simp [h0], MPDA.Stacks.single] using htake))⟩
        · obtain ⟨rfl, hidx, rfl⟩ := hctr
          exact Or.inr ⟨rfl, MPDA.Config.ext rfl (congrArg MPDA.Stacks.single (by
            simpa [show r₁.push.take idx₁.val = r₁.push.take (idx₂.val + 1) by rw [hidx],
              MPDA.Stacks.single] using htake))⟩
      | _ => cases st₂ <;> exact False.elim hctr

/-- Saturated runs of `compileMPDA` between `.ready` states correspond exactly to saturated runs
of `replaceLTS`. -/
theorem compileMPDA_sMTr_iff (rules : Set (PushdownRule State Symbol Γ))
    (start accept : Set State) {q q' : State} {σ σ' : MPDA.Stacks 1 Γ} {xs : List Symbol} :
    (compileMPDA rules start accept).inputLTS.SMTr ⟨.ready q, σ⟩ (xs.map some) ⟨.ready q', σ'⟩ ↔
      (replaceLTS rules).SMTr ⟨q, σ⟩ (xs.map some) ⟨q', σ'⟩ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨μs, rfl, hrun⟩ := MPDA.inputLTS_sMTr_iff.mp h
    let rec hsim {c₁ c₂ μs} : (compileMPDA rules start accept).configLTS.MTr c₁ μs c₂ →
        ∃ νs, νs.reduceOption = (μs.map Prod.fst).reduceOption ∧
          (replaceLTS rules).MTr (targetConfig c₁) νs (targetConfig c₂)
      | .refl => ⟨[], rfl, .refl⟩
      | @LTS.MTr.stepL _ _ _ _ (a, _) _ _ _ htr hm =>
        let ⟨νs, hred, hmtr⟩ := hsim hm
        (compileMPDA_tr_target htr).elim
          (fun hstep => ⟨a :: νs, by cases a <;> simp [hred], .stepL hstep hmtr⟩)
          (fun ⟨ha, heq⟩ => ⟨νs, by simp [ha, hred], heq ▸ hmtr⟩)
    exact LTS.sMTr_map_some_iff.mpr (hsim hrun)
  · obtain ⟨νs, rfl, hmtr⟩ := LTS.sMTr_map_some_iff.mp h
    let rec hback {c c' : MPDA.Config 1 State Γ} {νs} : (replaceLTS rules).MTr c νs c' →
        ∃ μs, (μs.map Prod.fst).reduceOption = νs.reduceOption ∧
          (compileMPDA rules start accept).configLTS.MTr
            ⟨.ready c.state, c.contents⟩ μs ⟨.ready c'.state, c'.contents⟩
      | .refl => ⟨[], rfl, .refl⟩
      | .stepL htr hrest => by
        obtain ⟨r, hr, hsrc, rfl, hdst, tail, htop, hnext⟩ := htr
        obtain ⟨μs₁, -, hred₁, hrun₁⟩ := @compileMPDA_configLTS_step _ _ _ _ start accept _ hr tail
        obtain ⟨μs₂, hred₂, hrun₂⟩ := hback hrest
        rw [← hsrc, MPDA.Stacks.eq_single_iff.mpr htop]
        exact ⟨μs₁ ++ μs₂,
          by cases hlab : r.label <;> simp [List.reduceOption_append, hred₁, hred₂, hlab],
          hrun₁.comp _ (by rwa [← hdst, MPDA.Stacks.eq_single_iff.mpr hnext] at hrun₂)⟩
    exact MPDA.inputLTS_sMTr_iff.mpr (hback hmtr)

/-- `compileMPDA` has finitely many transitions whenever `rules` is finite. -/
theorem compileMPDA_finiteTransitions {rules : Set (PushdownRule State Symbol Γ)}
    (start accept : Set State) (hrules : rules.Finite) :
    (compileMPDA rules start accept).FiniteTransitions := by
  have : Finite rules := hrules.to_subtype
  let f₁ : rules → MPDA.Transition 1 (SimState rules) (Option Symbol) Γ :=
    fun ⟨r, _⟩ => ⟨.ready r.src, r.label, .pop 0 r.pop, .ready r.dst⟩
  let f₂ : (Σ r : rules, Fin r.val.push.length) →
      MPDA.Transition 1 (SimState rules) (Option Symbol) Γ :=
    fun ⟨⟨r, hr⟩, idx⟩ => ⟨.ready r.src, r.label, .pop 0 r.pop, .pushing r hr idx⟩
  let f₃ : (Σ r : rules, Fin r.val.push.length) →
      MPDA.Transition 1 (SimState rules) (Option Symbol) Γ :=
    fun ⟨⟨r, hr⟩, idx⟩ =>
      ⟨.pushing r hr idx, none, .push 0 (r.push[idx.val]'idx.isLt), .ready r.dst⟩
  let f₄ : (Σ r : rules, Fin r.val.push.length × Fin r.val.push.length) →
      MPDA.Transition 1 (SimState rules) (Option Symbol) Γ :=
    fun ⟨⟨r, hr⟩, idx₁, idx₂⟩ =>
      ⟨.pushing r hr idx₁, none, .push 0 (r.push[idx₁.val]'idx₁.isLt), .pushing r hr idx₂⟩
  have hfin : (Set.range f₁ ∪ Set.range f₂ ∪ Set.range f₃ ∪ Set.range f₄).Finite :=
    (((Set.finite_range f₁).union (Set.finite_range f₂)).union (Set.finite_range f₃)).union
      (Set.finite_range f₄)
  refine hfin.subset ?_
  rintro ⟨src, sym, op, dst⟩ ht
  cases src with
  | ready q =>
    cases op with
    | nop | push _ _ => cases dst <;> simp [compileMPDA] at ht
    | pop i γ =>
      obtain rfl : i = 0 := Subsingleton.elim i 0
      cases dst with
      | ready q' =>
        obtain ⟨r, hr, rfl, rfl, rfl, rfl, -⟩ := ht
        exact Or.inl (Or.inl (Or.inl ⟨⟨r, hr⟩, rfl⟩))
      | pushing r hr idx =>
        obtain ⟨rfl, rfl, rfl, -⟩ := ht
        exact Or.inl (Or.inl (Or.inr ⟨⟨⟨r, hr⟩, idx⟩, rfl⟩))
  | pushing r₁ hr₁ idx₁ =>
    cases sym with
    | some _ => cases dst <;> simp [compileMPDA] at ht
    | none =>
      cases op with
      | nop | pop _ _ => cases dst <;> simp [compileMPDA] at ht
      | push i γ =>
        obtain rfl : i = 0 := Subsingleton.elim i 0
        cases dst with
        | ready q' =>
          obtain ⟨-, rfl, rfl⟩ := ht
          exact Or.inl (Or.inr ⟨⟨⟨r₁, hr₁⟩, idx₁⟩, rfl⟩)
        | pushing r₂ hr₂ idx₂ =>
          obtain ⟨rfl, -, rfl⟩ := ht
          exact Or.inr ⟨⟨⟨r₁, hr₁⟩, idx₁, idx₂⟩, rfl⟩

end PushdownRule

end Cslib.Automata

/-! ### Boundary checks -/

section BoundaryExamples

open Cslib Cslib.Automata

/-- A `PDA` with no accepting states, recognizing the empty language `∅`. -/
private def emptyPDA : PDA Unit Bool Unit where
  Tr _ _ _ := False
  start := {()}
  accept := ∅

private example (xs : List Bool) : xs ∉ Acceptor.language emptyPDA.toEmptyStack := by
  rw [PDA.language_toEmptyStack]
  simp [Acceptor.mem_language, PDA.accepts_iff, emptyPDA]

/-- An empty-stack PDA with no transitions, recognizing the empty language `∅`. -/
private def emptyEmptyStack : PDA.EmptyStack Unit Bool Unit where
  Tr _ _ _ := False
  start := {()}
  bottom := ()

private example (xs : List Bool) : xs ∉ Acceptor.language emptyEmptyStack.toPDA := by
  rw [PDA.EmptyStack.language_toPDA, Acceptor.mem_language, PDA.EmptyStack.accepts_iff]
  rintro ⟨_, _, _, μs, -, hrun⟩
  cases μs with
  | nil =>
    have hEq := congrFun (congrArg MPDA.Config.contents (LTS.MTr.nil_eq _ hrun)) 0
    simp [MPDA.Stacks.single, MPDA.Stacks.empty] at hEq
  | cons _ _ =>
    obtain ⟨_, htr, -⟩ := LTS.MTr.cons_iff.mp hrun
    exact (MPDA.configLTS_tr.mp htr).1

/-- A `PDA` with no transitions whose start state is accepting, recognizing `{[]}`. -/
private def epsPDA : PDA Unit Bool Unit where
  Tr _ _ _ := False
  start := {()}
  accept := {()}

private example : [] ∈ Acceptor.language epsPDA.toEmptyStack := by
  rw [PDA.language_toEmptyStack, Acceptor.mem_language, PDA.accepts_iff]
  exact ⟨(), rfl, (), rfl, [], rfl, .refl⟩

private example : [true] ∉ Acceptor.language epsPDA.toEmptyStack := by
  rw [PDA.language_toEmptyStack, Acceptor.mem_language, PDA.accepts_iff]
  rintro ⟨_, _, _, _, μs, hred, hrun⟩
  cases hrun with
  | refl => simp [List.reduceOption] at hred
  | stepL htr _ => exact (MPDA.configLTS_tr.mp htr).1

/-- An empty-stack PDA that ε-pops its bottom symbol, recognizing `{[]}`. -/
private def epsEmptyStack : PDA.EmptyStack Unit Bool Unit where
  Tr _ μ _ := μ = (none, .pop 0 ())
  start := {()}
  bottom := ()

private example : [] ∈ Acceptor.language epsEmptyStack.toPDA := by
  rw [PDA.EmptyStack.language_toPDA, Acceptor.mem_language, PDA.EmptyStack.accepts_iff]
  have hstep : epsEmptyStack.toMPDA.configLTS.Tr
      ⟨(), MPDA.Stacks.single [()]⟩ (none, .pop 0 ()) ⟨(), MPDA.Stacks.empty⟩ :=
    MPDA.configLTS_tr.mpr ⟨rfl, MPDA.Op.apply_pop_single.mpr
      ⟨[], rfl, MPDA.Stacks.empty_eq_single.symm⟩⟩
  exact ⟨(), rfl, (), [(none, .pop 0 ())], rfl, LTS.MTr.single _ hstep⟩

private example : [true] ∉ Acceptor.language epsEmptyStack.toPDA := by
  rw [PDA.EmptyStack.language_toPDA, Acceptor.mem_language, PDA.EmptyStack.accepts_iff]
  rintro ⟨_, _, _, μs, hred, hrun⟩
  have hnil : ∀ {c c' μs}, epsEmptyStack.toMPDA.configLTS.MTr c μs c' →
      (μs.map Prod.fst).reduceOption = [] := by
    intro c c' μs hm
    induction hm with
    | refl => rfl
    | stepL htr _ ih =>
      obtain ⟨rfl, -⟩ := MPDA.configLTS_tr.mp htr
      simpa using ih
  exact absurd ((hnil hrun).symm.trans hred) (by decide)

/-- An empty-stack PDA that only accepts `[true]` by popping its initial stack symbol on `true`.
Checks that the empty word `[]` is not vacuously accepted in empty-stack mode. -/
private def oneStepEmptyStack : PDA.EmptyStack Unit Bool Unit where
  Tr _ μ _ := μ = (some true, .pop 0 ())
  start := {()}
  bottom := ()

private example : [true] ∈ Acceptor.language oneStepEmptyStack.toPDA := by
  rw [PDA.EmptyStack.language_toPDA, Acceptor.mem_language, PDA.EmptyStack.accepts_iff]
  have hstep : oneStepEmptyStack.toMPDA.configLTS.Tr
      ⟨(), MPDA.Stacks.single [()]⟩ (some true, .pop 0 ()) ⟨(), MPDA.Stacks.empty⟩ :=
    MPDA.configLTS_tr.mpr ⟨rfl, MPDA.Op.apply_pop_single.mpr
      ⟨[], rfl, MPDA.Stacks.empty_eq_single.symm⟩⟩
  exact ⟨(), rfl, (), [(some true, .pop 0 ())], rfl, LTS.MTr.single _ hstep⟩

private example : [] ∉ Acceptor.language oneStepEmptyStack.toPDA.toEmptyStack := by
  rw [PDA.language_toEmptyStack, PDA.EmptyStack.language_toPDA, Acceptor.mem_language,
    PDA.EmptyStack.accepts_iff]
  rintro ⟨_, _, _, μs, hred, hrun⟩
  cases μs with
  | nil =>
    have hEq := congrFun (congrArg MPDA.Config.contents (LTS.MTr.nil_eq _ hrun)) 0
    simp [MPDA.Stacks.single, MPDA.Stacks.empty] at hEq
  | cons μ μs' =>
    obtain ⟨_, htr, -⟩ := LTS.MTr.cons_iff.mp hrun
    obtain ⟨rfl, -⟩ := MPDA.configLTS_tr.mp htr
    simp [List.reduceOption] at hred

end BoundaryExamples
