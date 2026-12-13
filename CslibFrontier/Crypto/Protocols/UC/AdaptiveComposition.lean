/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveDummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Composition
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.UniformRelabel

/-!
# Single-session adaptive UC composition (snapshot corruption model)

This module proves single-subroutine composition for this library's **snapshot, call-bounded
adaptive-corruption port model** (`CslibFrontier.Crypto.Protocols.UC.Adaptive` and
`CslibFrontier.Crypto.Protocols.UC.AdaptiveDummyAdversary`), mirroring static single-session
composition in `CslibFrontier.Crypto.Protocols.UC.Composition` (#6043). These results are **not**
[Canetti2020] Theorem 3 (Section 2.3), Theorem 22 (Section 6.1), or Section 7.1.1's write-once /
non-erasing storage and coin-exposure model: participants are bounded only by oracle call counts
per activation (unbounded local computation, not PPT ITMs), sessions are fixed to a single
`n`-party subroutine instance, and `.nonErasing` histories record caller-supplied `view` snapshots
rather than enforcing write-once storage or per-party activation granularity.

An `AdaptiveHybridProtocol ρ` is an `n`-party adaptive calling protocol whose machines invoke a
subroutine's `partySpec n SubIn SubOut` port. `composeAdaptive ρ σ` composes `ρ` over an inner
`AdaptiveProtocol σ`, exposing `ρ`'s network port beside `σ`'s routed network port
(`NetQ ⊕ RoutedNetQ n SubIn NQ`). A single `.corrupt i` query corrupts party `i` consistently
across both `ρ` and `σ`, returning `AdaptiveHybridView Viewρ Viewσ`, pairing `ρ`'s and `σ`'s
`CorruptionReport`s and exposing nothing else of the composed state (what each report reveals about
other parties or past snapshots is determined by that protocol's own `view`, `onCorrupt`, and
`memory`).

Because `adaptiveRouter` in `UC.Adaptive` runs `P.applyInitialCorruptions` before recording the
initial snapshot `trace[0]`, composition preserves initial snapshots under
`ViewStableOnCorrupt` (vacuously true for `.erasing` protocols, and true whenever `onCorrupt` does
not alter `view` for `.nonErasing` protocols).

## Main definitions

* `Cslib.Crypto.Protocols.UC.AdaptiveHybridProtocol`,
  `Cslib.Crypto.Protocols.UC.AdaptiveHybridProtocol.PolyBounded`,
  `Cslib.Crypto.Protocols.UC.AdaptiveHybridProtocol.ViewStableOnCorrupt`,
  `Cslib.Crypto.Protocols.UC.AdaptiveProtocol.ViewStableOnCorrupt`: adaptive hybrid protocols and
  snapshot-stability predicates.
* `Cslib.Crypto.Protocols.UC.AdaptiveHybridView`,
  `Cslib.Crypto.Protocols.UC.AdaptiveComposeState`: combined corruption report and internal
  composed router state.
* `Cslib.Crypto.Protocols.UC.subPartyMachine`,
  `Cslib.Crypto.Protocols.UC.composeAdaptive`: single-session adaptive subroutine replacement.
* `Cslib.Crypto.Protocols.UC.hybridRouterInit`,
  `Cslib.Crypto.Protocols.UC.liftSubParty`,
  `Cslib.Crypto.Protocols.UC.absorbAdaptiveMachine`,
  `Cslib.Crypto.Protocols.UC.absorbAdaptiveHybrid`: environment running `ρ` internally against the
  subroutine.
* `Cslib.Crypto.Protocols.UC.adaptiveHybridSimMachine`,
  `Cslib.Crypto.Protocols.UC.liftSimSubNet`,
  `Cslib.Crypto.Protocols.UC.adaptiveHybridSim`: composed adaptive simulator wrapping a subroutine
  dummy simulator `S_D`.
* `Cslib.Crypto.Protocols.UC.absorbAdaptiveCheckPoly`: call-budget polynomial of the
  status-checked absorbed environment.
* `Cslib.Crypto.Protocols.UC.AdaptiveAdversary.CorruptSync`: synchronization predicate under which
  `eval_adaptiveExec_compose_sim_of_corruptSync` holds as an exact distributional equality.

## Main results

* `Cslib.Crypto.Protocols.UC.composeAdaptive_polyBounded`,
  `Cslib.Crypto.Protocols.UC.absorbAdaptiveHybrid_polyBounded`,
  `Cslib.Crypto.Protocols.UC.adaptiveHybridSim_isBounded_at`,
  `Cslib.Crypto.Protocols.UC.adaptiveHybridSim_polyBounded`: call-budget preservation.
* `Cslib.Crypto.Protocols.UC.corruptSync_adaptiveDummyAdversary`,
  `Cslib.Crypto.Protocols.UC.corruptSync_static_iff`: `CorruptSync` guarantees for the adaptive
  dummy adversary and arbitrary static-mode adversaries.
* `Cslib.Crypto.Protocols.UC.adaptiveExec_compose_dummy`,
  `Cslib.Crypto.Protocols.UC.eval_adaptiveExec_compose_sim_of_corruptSync`,
  `Cslib.Crypto.Protocols.UC.adaptiveAdvantage_compose_of_corruptSync`,
  `Cslib.Crypto.Protocols.UC.adaptiveAdvantage_compose_dummy_le_at`: execution regrouping
  identities and pointwise advantage reduction.
* `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesDummyWithin.compose`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEmulatesWithin.compose`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEmulates.compose`: quantitative and asymptotic adaptive
  composition in the snapshot, call-bounded port model (#6043).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Article 28, 2020
  (ePrint 2000/067 of Feb 11, 2020): Section 2.3 (Theorem 3) and Section 7.1.1 (p. 28:71), which
  inspire the snapshot adaptive-corruption model adapted here.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open OracleComp (sumHandler)
open Machine (closeEval closeEval_pure closeEval_bind closeEval_map closeEval_sample
  mem_support_closeEval_pure mem_support_closeEval_bind mem_support_closeEval_map
  closeEval_bind_le mem_support_closeEval_runFrom_invariant)
open scoped ENNReal NNReal

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ : Type}
  {NQ NR NQ₁ NR₁ View₁ NQ₂ NR₂ View₂ AdvQ AdvR α β : Type}

/-! ### Adaptive hybrid protocols, views, and composed state -/

/-- An `n`-party calling protocol in the snapshot adaptive-corruption model, invoking a subroutine's
`partySpec n SubIn SubOut` port. -/
structure AdaptiveHybridProtocol
    (n : ℕ) (In Out NetQ NetR SubIn SubOut View : Type) : Type 1 where
  /-- The hybrid protocol machine at security parameter `κ`. -/
  machine : ℕ → Machine (partySpec n SubIn SubOut) (protocolSpec n In Out NetQ NetR)
  /-- Arbitrary caller-supplied projection from inner hybrid state to party `i`'s reported view. -/
  view : (κ : ℕ) → Fin n → (machine κ).State → View
  /-- The hybrid protocol's reaction when party `i` is corrupted. -/
  onCorrupt : (κ : ℕ) → Fin n → (machine κ).State → (machine κ).State
  /-- Router trace-exposure flag selecting whether past view snapshots are omitted or included in
  `AdaptiveHybridView.outer`. -/
  memory : PartyMemory

/-- Combined corruption report returned when corrupting party `i` in `composeAdaptive ρ σ`: pairs
the outer protocol's `CorruptionReport` with the inner subroutine's `CorruptionReport`, each
respecting its own `PartyMemory`. -/
structure AdaptiveHybridView (Viewρ Viewσ : Type) : Type where
  /-- The outer hybrid protocol's corruption report at party `i`. -/
  outer : CorruptionReport Viewρ
  /-- The inner subroutine protocol's corruption report at party `i`. -/
  sub : CorruptionReport Viewσ
  deriving DecidableEq, Repr

/-- Internal state of `composeAdaptive ρ σ` at security parameter `κ`: separate
`AdaptiveRouterState`s for the outer protocol `ρ` and inner subroutine `σ` so that each tracks
exactly its own activations and snapshots. -/
structure AdaptiveComposeState (Sρ Viewρ Sσ Viewσ : Type) (n : ℕ) : Type where
  /-- Router state of the outer hybrid protocol `ρ`. -/
  outer : AdaptiveRouterState Sρ Viewρ n
  /-- Router state of the inner subroutine protocol `σ`. -/
  sub : AdaptiveRouterState Sσ Viewσ n

/-- Apply `ρ.onCorrupt κ i` in canonical order for every `i ∈ C₀` at initialization. -/
@[expose] def AdaptiveHybridProtocol.applyInitialCorruptions
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (κ : ℕ) (C₀ : Finset (Fin n)) (s : (ρ.machine κ).State) : (ρ.machine κ).State :=
  (List.finRange n).foldl (fun acc i => if i ∈ C₀ then ρ.onCorrupt κ i acc else acc) s

/-- Build the corruption report for party `i` from `ρ`'s router state. -/
@[expose] def AdaptiveHybridProtocol.corruptionReport
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (κ : ℕ) (i : Fin n) (s : AdaptiveRouterState (ρ.machine κ).State Viewρ n) :
    CorruptionReport Viewρ :=
  { current := ρ.view κ i s.inner
    history := if ρ.memory = .nonErasing then some (s.trace i) else none }

/-- Append every party's `ρ.view` snapshot after an outer protocol activation. -/
@[expose] def AdaptiveHybridProtocol.recordSnapshot
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (κ : ℕ) (s' : (ρ.machine κ).State) (corrupted : Finset (Fin n))
    (trace : Fin n → List Viewρ) :
    AdaptiveRouterState (ρ.machine κ).State Viewρ n :=
  { inner := s'
    corrupted := corrupted
    trace := fun j => trace j ++ [ρ.view κ j s'] }

/-- Every activation and initialization of `ρ.machine κ` makes at most `p.eval κ` calls. -/
@[expose] def AdaptiveHybridProtocol.PolyBounded
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ) (p : Polynomial ℕ) :
    Prop :=
  ∀ κ, (ρ.machine κ).IsBounded (p.eval κ)

/-- Snapshot stability under `onCorrupt` for `.nonErasing` `AdaptiveProtocol`s: `onCorrupt` does
not modify `view`, so initial snapshots recorded before vs. after `applyInitialCorruptions` agree.
Vacuously true when `P.memory = .erasing`. -/
@[expose] def AdaptiveProtocol.ViewStableOnCorrupt
    (P : AdaptiveProtocol n In Out NetQ NetR View₁) : Prop :=
  P.memory = .nonErasing → ∀ κ i j s, P.view κ i (P.onCorrupt κ j s) = P.view κ i s

/-- Snapshot stability under `onCorrupt` for `.nonErasing` `AdaptiveHybridProtocol`s. Vacuously
true when `ρ.memory = .erasing`. -/
@[expose] def AdaptiveHybridProtocol.ViewStableOnCorrupt
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ) : Prop :=
  ρ.memory = .nonErasing → ∀ κ i j s, ρ.view κ i (ρ.onCorrupt κ j s) = ρ.view κ i s

/-- Every `.erasing` `AdaptiveProtocol` satisfies `ViewStableOnCorrupt` vacuously. -/
theorem AdaptiveProtocol.ViewStableOnCorrupt.of_erasing
    {P : AdaptiveProtocol n In Out NetQ NetR View₁} (h : P.memory = .erasing) :
    P.ViewStableOnCorrupt :=
  fun hne => absurd (h.symm.trans hne) (by decide)

/-- Every `.erasing` `AdaptiveHybridProtocol` satisfies `ViewStableOnCorrupt` vacuously. -/
theorem AdaptiveHybridProtocol.ViewStableOnCorrupt.of_erasing
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    (h : ρ.memory = .erasing) : ρ.ViewStableOnCorrupt :=
  fun hne => absurd (h.symm.trans hne) (by decide)

/-! ### Subroutine replacement (`composeAdaptive`) -/

/-- Closed machine answering subroutine party calls for `σ` inside `composeAdaptive ρ σ`,
guarding against corrupted parties and recording `σ` snapshots per activation. -/
@[expose] def subPartyMachine
    (σ : AdaptiveProtocol n SubIn SubOut NQ NR View₁) (κ : ℕ) :
    Machine OracleSpec.empty (partySpec n SubIn SubOut) where
  State := AdaptiveRouterState (σ.machine κ).State View₁ n
  init := do
    let s₀ ← (σ.machine κ).init
    return { inner := s₀, corrupted := ∅, trace := fun i => [σ.view κ i s₀] }
  handle
    | (j, subX) => fun sSub =>
        if j ∈ sSub.corrupted then
          pure (none, sSub)
        else do
          let (out, s') ← ((σ.machine κ).handle (.inl (j, subX))).run sSub.inner
          pure (out, σ.recordSnapshot κ s' sSub.corrupted sSub.trace)

/-- Lifting a subroutine protocol bounded by `t` into `subPartyMachine` preserves budget `t`. -/
theorem isBounded_subPartyMachine
    {σ : AdaptiveProtocol n SubIn SubOut NQ NR View₁} {κ t : ℕ}
    (hσ : (σ.machine κ).IsBounded t) : (subPartyMachine σ κ).IsBounded t := by
  refine ⟨(hσ.1.bind fun _ => OracleComp.IsCostBounded.pure _ 0), fun q sSub => ?_⟩
  rcases q with ⟨j, subX⟩
  dsimp only [subPartyMachine, StateT.run]
  split_ifs
  · exact OracleComp.IsCostBounded.pure _ _
  · exact (hσ.2 (.inl (j, subX)) sSub.inner).bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Single-session subroutine replacement `ρ^σ` in the snapshot adaptive-corruption model. A single
`.corrupt i` query corrupts party `i` across both `ρ` and `σ` via `onCorrupt`, returning
`AdaptiveHybridView` (`outer` and `sub` `CorruptionReport`s). Outer `memory` is `.erasing` so that
outer `adaptiveRouter` snapshots neither leak erased inner histories nor count simulator-internal
subroutine queries. -/
@[expose] def composeAdaptive
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (σ : AdaptiveProtocol n SubIn SubOut NQ NR View₁) :
    AdaptiveProtocol n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ) (NetR ⊕ RoutedNetR SubOut NR)
      (AdaptiveHybridView Viewρ View₁) where
  machine κ := {
    State := AdaptiveComposeState (ρ.machine κ).State Viewρ (σ.machine κ).State View₁ n
    init := do
      let sσ ← (σ.machine κ).init
      let sρ ← (ρ.machine κ).init
      return {
        outer := { inner := sρ, corrupted := ∅, trace := fun i => [ρ.view κ i sρ] }
        sub := { inner := sσ, corrupted := ∅, trace := fun i => [σ.view κ i sσ] } }
    handle
      | .inl (i, x) => fun s => do
          let ((out, sρ'), sSub') ←
            (subPartyMachine σ κ).runFrom (((ρ.machine κ).handle (.inl (i, x))).run s.outer.inner)
              s.sub
          pure (out,
            { outer := ρ.recordSnapshot κ sρ' s.outer.corrupted s.outer.trace, sub := sSub' })
      | .inr (.inl q) => fun s => do
          let ((r, sρ'), sSub') ←
            (subPartyMachine σ κ).runFrom (((ρ.machine κ).handle (.inr q)).run s.outer.inner)
              s.sub
          pure (.inl r,
            { outer := ρ.recordSnapshot κ sρ' s.outer.corrupted s.outer.trace, sub := sSub' })
      | .inr (.inr (.inl (j, subX))) => fun s =>
          if j ∈ s.sub.corrupted then do
            let (out, s') ← ((σ.machine κ).handle (.inl (j, subX))).run s.sub.inner
            pure (.inr (.inl out),
              { outer := s.outer, sub := σ.recordSnapshot κ s' s.sub.corrupted s.sub.trace })
          else
            pure (.inr (.inl none), s)
      | .inr (.inr (.inr nq)) => fun s => do
          let (r, s') ← ((σ.machine κ).handle (.inr nq)).run s.sub.inner
          pure (.inr (.inr r),
            { outer := s.outer, sub := σ.recordSnapshot κ s' s.sub.corrupted s.sub.trace }) }
  view κ i s :=
    { outer := ρ.corruptionReport κ i s.outer
      sub := σ.corruptionReport κ i s.sub }
  onCorrupt κ i s :=
    { outer :=
        if i ∈ s.outer.corrupted then s.outer
        else
          { inner := ρ.onCorrupt κ i s.outer.inner
            corrupted := insert i s.outer.corrupted
            trace := s.outer.trace }
      sub :=
        if i ∈ s.sub.corrupted then s.sub
        else
          { inner := σ.onCorrupt κ i s.sub.inner
            corrupted := insert i s.sub.corrupted
            trace := s.sub.trace } }
  memory := .erasing

/-! ### Absorbed environment and composed simulator -/

/-- Initial router state of `ρ` after applying initial corruptions `C`, as used by
`absorbAdaptiveMachine`. -/
@[expose] def hybridRouterInit (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (κ : ℕ) (C : Finset (Fin n)) (s₀ : (ρ.machine κ).State) :
    AdaptiveRouterState (ρ.machine κ).State Viewρ n :=
  { inner := ρ.applyInitialCorruptions κ C s₀
    corrupted := C
    trace := fun i => [ρ.view κ i (ρ.applyInitialCorruptions κ C s₀)] }

/-- Corrupt party `i` in `ρ`'s hybrid router state, preserving state when already corrupted. -/
@[expose] def corruptHybridState
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (κ : ℕ) (i : Fin n) (s : AdaptiveRouterState (ρ.machine κ).State Viewρ n) :
    AdaptiveRouterState (ρ.machine κ).State Viewρ n :=
  if i ∈ s.corrupted then s
  else
    { inner := ρ.onCorrupt κ i s.inner
      corrupted := insert i s.corrupted
      trace := s.trace }

/-- Corrupting party `i` in `ρ`'s hybrid router state inserts `i` into `corrupted`. -/
@[simp] theorem corrupted_corruptHybridState
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (κ : ℕ) (i : Fin n) (s : AdaptiveRouterState (ρ.machine κ).State Viewρ n) :
    (corruptHybridState ρ κ i s).corrupted = insert i s.corrupted := by
  dsimp only [corruptHybridState]
  by_cases hi : i ∈ s.corrupted <;> simp [hi, Finset.insert_eq_of_mem]

/-- Combine outer hybrid corruption report `outerRep` with a subroutine `.corrupt` reply. -/
@[expose] def combineHybridCorruptRep {SubOut NR Viewρ View₁ : Type}
    (outerRep : CorruptionReport Viewρ) :
    AdaptiveNetR SubOut NR View₁ → Option (CorruptionReport (AdaptiveHybridView Viewρ View₁))
  | .corrupt (some repSub) =>
      some { current := { outer := outerRep, sub := repSub }, history := none }
  | _ => none

/-- Combine a simulated subroutine `.corrupt` reply `r` with an outer composed `.corrupt` reply
`outerRep`. -/
@[expose] def combineSimCorruptRep {Out NetR SubOut NR₁ NR₂ Viewρ View₁ View₂ : Type}
    (r : AdaptiveNetR SubOut NR₁ View₁)
    (outerRep : AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)) :
    Option (CorruptionReport (AdaptiveHybridView Viewρ View₁)) :=
  match outerRep with
  | .corrupt (some repOuter) => combineHybridCorruptRep repOuter.current.outer r
  | _ => none

/-- Lift a subroutine-party computation into `adaptiveExecSpec` by routing `.inl` draws directly and
subroutine party activations to `.inl (.party ...)`. -/
@[expose] def liftSubParty {SubIn SubOut AdvQ AdvR : Type}
    (program : ProbOracleComp (partySpec n SubIn SubOut) α) :
    ProbOracleComp (adaptiveExecSpec n SubIn SubOut AdvQ AdvR) α :=
  OracleComp.interpret
    (sumHandler
      (fun k => OracleComp.query
        (spec := probOracleSpec (adaptiveExecSpec n SubIn SubOut AdvQ AdvR)) (Sum.inl k))
      fun p => ProbOracleComp.query (spec := adaptiveExecSpec n SubIn SubOut AdvQ AdvR)
        (.inl (.party p.1 p.2)))
    program

/-- A returned value passes through `liftSubParty` unchanged. -/
@[simp] theorem liftSubParty_pure (a : α) :
    liftSubParty (n := n) (SubIn := SubIn) (SubOut := SubOut) (AdvQ := AdvQ) (AdvR := AdvR)
      (pure a) = pure a :=
  rfl

/-- Sequencing a subroutine-party computation commutes with `liftSubParty`. -/
@[simp] theorem liftSubParty_bind (program : ProbOracleComp (partySpec n SubIn SubOut) α)
    (next : α → ProbOracleComp (partySpec n SubIn SubOut) β) :
    liftSubParty (AdvQ := AdvQ) (AdvR := AdvR) (program >>= next) =
      liftSubParty program >>= fun a => liftSubParty (next a) :=
  OracleComp.interpret_bind _ _ _

/-- A subroutine party call becomes an `.inl (.party i x)` query under `liftSubParty`. -/
@[simp] theorem liftSubParty_query (i : Fin n) (x : SubIn) :
    liftSubParty (AdvQ := AdvQ) (AdvR := AdvR)
      (ProbOracleComp.query (spec := partySpec n SubIn SubOut) (i, x)) =
      ProbOracleComp.query (spec := adaptiveExecSpec n SubIn SubOut AdvQ AdvR)
        (.inl (.party i x)) :=
  OracleComp.interpret_query _ _

/-- A private coin draw passes through `liftSubParty` unchanged. -/
@[simp] theorem liftSubParty_sample (program : ProbComp α) :
    liftSubParty (n := n) (SubIn := SubIn) (SubOut := SubOut) (AdvQ := AdvQ) (AdvR := AdvR)
      (ProbOracleComp.sample program) = ProbOracleComp.sample program := by
  erw [liftSubParty, ProbOracleComp.interpret_sample]
  exact (OracleComp.substitute_eq_interpret _ _).symm

/-- Translate a routed subroutine network query into a subroutine `AdaptiveNetQ`. -/
@[expose] def routedToAdaptiveNetQ : RoutedNetQ n SubIn NQ → AdaptiveNetQ n SubIn NQ
  | .inl (j, subX) => .party j subX
  | .inr nq => .net nq

/-- The machine absorbing `ρ` into the environment of a subroutine execution: maintains `ρ`'s
hybrid router state internally and forwards subroutine-network and `.corrupt` queries. -/
@[expose] def absorbAdaptiveMachine (mode : CorruptionMode) (C₀ : Finset (Fin n))
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ) (κ : ℕ) :
    Machine
      (adaptiveExecSpec n SubIn SubOut (AdaptiveNetQ n SubIn NQ) (AdaptiveNetR SubOut NR View₁))
      (adaptiveExecSpec n In Out (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
        (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₁))) where
  State := AdaptiveRouterState (ρ.machine κ).State Viewρ n
  init := do
    let s₀ ← (ρ.machine κ).init
    return hybridRouterInit ρ κ C₀ s₀
  handle
    | .inl (.party i x) => fun s =>
        if i ∈ s.corrupted then
          pure (none, s)
        else do
          let (out, s') ← liftSubParty (((ρ.machine κ).handle (.inl (i, x))).run s.inner)
          pure (out, ρ.recordSnapshot κ s' s.corrupted s.trace)
    | .inl .status => fun s => pure (s.corrupted, s)
    | .inr (.party i x) => fun s =>
        if i ∈ s.corrupted then do
          let (out, s') ← liftSubParty (((ρ.machine κ).handle (.inl (i, x))).run s.inner)
          pure (.party out, ρ.recordSnapshot κ s' s.corrupted s.trace)
        else
          pure (.party none, s)
    | .inr (.net (.inl q)) => fun s => do
        let (r, s') ← liftSubParty (((ρ.machine κ).handle (.inr q)).run s.inner)
        pure (.net (.inl r), ρ.recordSnapshot κ s' s.corrupted s.trace)
    | .inr (.net (.inr q)) => StateT.lift
        ((fun r => .net (.inr (AdaptiveNetR.toRoutedNetR r))) <$>
          ProbOracleComp.query
            (spec := adaptiveExecSpec n SubIn SubOut (AdaptiveNetQ n SubIn NQ)
              (AdaptiveNetR SubOut NR View₁))
            (.inr (routedToAdaptiveNetQ q)))
    | .inr (.corrupt i) => fun s =>
        match mode with
        | .static =>
            if i ∈ s.corrupted then do
              let rep ← ProbOracleComp.query
                (spec := adaptiveExecSpec n SubIn SubOut (AdaptiveNetQ n SubIn NQ)
                  (AdaptiveNetR SubOut NR View₁))
                (.inr (.corrupt i))
              pure (.corrupt (combineHybridCorruptRep (ρ.corruptionReport κ i s) rep), s)
            else
              pure (.corrupt none, s)
        | .adaptive => do
            let s' := corruptHybridState ρ κ i s
            let rep ← ProbOracleComp.query
              (spec := adaptiveExecSpec n SubIn SubOut (AdaptiveNetQ n SubIn NQ)
                (AdaptiveNetR SubOut NR View₁))
              (.inr (.corrupt i))
            pure (.corrupt (combineHybridCorruptRep (ρ.corruptionReport κ i s') rep), s')

/-- The subroutine environment embedding `ρ` and `Z`: runs `ρ` internally against the subroutine
and forwards `Z`'s subroutine-network and `.corrupt` queries. -/
@[expose] def absorbAdaptiveHybrid (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (Z : AdaptiveEnvironment n In Out
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₁))) :
    AdaptiveEnvironment n SubIn SubOut (AdaptiveNetQ n SubIn NQ)
      (AdaptiveNetR SubOut NR View₁) :=
  fun κ z => (absorbAdaptiveMachine mode (C₀ κ) ρ κ).link (Z κ z)

/-- Defining equation for `absorbAdaptiveHybrid` in terms of `absorbAdaptiveMachine`. -/
@[simp] theorem absorbAdaptiveHybrid_apply (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (Z : AdaptiveEnvironment n In Out
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₁)))
    (κ : ℕ) (z : List Bool) :
    absorbAdaptiveHybrid mode C₀ ρ Z κ z =
      (absorbAdaptiveMachine mode (C₀ κ) ρ κ).link (Z κ z) :=
  rfl

/-- Initialization step equation for `absorbAdaptiveMachine`. -/
@[simp] theorem absorbAdaptiveMachine_init (mode : CorruptionMode) (C₀ : Finset (Fin n))
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ) (κ : ℕ) :
    (absorbAdaptiveMachine (NQ := NQ) (NR := NR) (View₁ := View₁) mode C₀ ρ κ).init =
      (do
        let s₀ ← (ρ.machine κ).init
        return hybridRouterInit ρ κ C₀ s₀) :=
  rfl

private theorem absorbAdaptiveMachine_handle_inr_corrupt (mode : CorruptionMode)
    (C₀ : Finset (Fin n)) (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (κ : ℕ) (i : Fin n) (s : AdaptiveRouterState (ρ.machine κ).State Viewρ n) :
    ((absorbAdaptiveMachine (NQ := NQ) (NR := NR) (View₁ := View₁) mode C₀ ρ κ).handle
      (.inr (.corrupt i))).run s =
      if mode = .static ∧ i ∉ s.corrupted then pure (.corrupt none, s)
      else (do
        let s' := corruptHybridState ρ κ i s
        let rep ← ProbOracleComp.query
          (spec := adaptiveExecSpec n SubIn SubOut (AdaptiveNetQ n SubIn NQ)
            (AdaptiveNetR SubOut NR View₁))
          (.inr (.corrupt i))
        pure (.corrupt (combineHybridCorruptRep (ρ.corruptionReport κ i s') rep), s')) := by
  cases mode <;> by_cases hi : i ∈ s.corrupted <;>
    simp [absorbAdaptiveMachine, corruptHybridState, StateT.run, hi]

/-- Project an outer `.party` reply from a composed `AdaptiveNetR`. -/
@[expose] def toOuterPartyReply {View : Type} :
    AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) View →
      AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) View₁
  | .party out => .party out
  | _ => .party none

/-- Project an outer `.net (.inl _)` reply from a composed `AdaptiveNetR`. -/
@[expose] def toOuterNetReply {View : Type} :
    AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) View →
      AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) View₁
  | .net (.inl r) => .net (.inl r)
  | _ => .party none

/-- Project a subroutine `.party` reply from a composed `AdaptiveNetR`. -/
@[expose] def toSubPartyReply {Viewρ : Type} :
    AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₂) →
      AdaptiveNetR SubOut NR View₂
  | .net (.inr (.inl out)) => .party out
  | _ => .party none

/-- Project a subroutine `.net` reply from a composed `AdaptiveNetR`. -/
@[expose] def toSubNetReply {Viewρ : Type} :
    AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₂) →
      AdaptiveNetR SubOut NR View₂
  | .net (.inr (.inr r)) => .net r
  | _ => .party none

/-- Project a subroutine `.corrupt` reply from a composed `AdaptiveNetR`. -/
@[expose] def toSubCorruptReply {Viewρ : Type} :
    AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₂) →
      AdaptiveNetR SubOut NR View₂
  | .corrupt (some rep) => .corrupt (some rep.current.sub)
  | _ => .corrupt none

/-- Lift a subroutine-simulator network computation into the composed network port, gating
`.corrupt` queries by `expectedC`. -/
@[expose] def liftSimSubNet (expectedC : Finset (Fin n))
    (program :
      ProbOracleComp (netSpec (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂)) α) :
    ProbOracleComp
      (netSpec (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
        (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂))) α :=
  OracleComp.interpret
    (sumHandler
      (fun k => OracleComp.query (spec := probOracleSpec
        (netSpec (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
          (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂))))
        (Sum.inl k))
      fun q => match q with
        | .party j subX => toSubPartyReply <$> ProbOracleComp.query
            (spec := netSpec (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
              (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)))
            (.net (.inr (.inl (j, subX))))
        | .net nq => toSubNetReply <$> ProbOracleComp.query
            (spec := netSpec (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
              (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)))
            (.net (.inr (.inr nq)))
        | .corrupt j =>
            if j ∈ expectedC then
              toSubCorruptReply <$> ProbOracleComp.query
                (spec := netSpec (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
                  (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)
                    (AdaptiveHybridView Viewρ View₂)))
                (.corrupt j)
            else pure (.corrupt none))
    program

/-- A returned value passes through `liftSimSubNet` unchanged. -/
@[simp] theorem liftSimSubNet_pure (expectedC : Finset (Fin n)) (a : α) :
    liftSimSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (SubIn := SubIn) (SubOut := SubOut) (NQ₂ := NQ₂) (NR₂ := NR₂) (Viewρ := Viewρ)
      (View₂ := View₂) expectedC (pure a) = pure a :=
  rfl

/-- Sequencing a subroutine-simulator network computation commutes with `liftSimSubNet`. -/
@[simp] theorem liftSimSubNet_bind (expectedC : Finset (Fin n))
    (program :
      ProbOracleComp (netSpec (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂)) α)
    (next : α →
      ProbOracleComp (netSpec (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂)) β) :
    liftSimSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (Viewρ := Viewρ) expectedC (program >>= next) =
      liftSimSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (Viewρ := Viewρ) expectedC program >>= fun a =>
          liftSimSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
            (Viewρ := Viewρ) expectedC (next a) :=
  OracleComp.interpret_bind _ _ _

/-- A private coin draw passes through `liftSimSubNet` unchanged. -/
@[simp] theorem liftSimSubNet_sample (expectedC : Finset (Fin n)) (program : ProbComp α) :
    liftSimSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (SubIn := SubIn) (SubOut := SubOut) (NQ₂ := NQ₂) (NR₂ := NR₂) (Viewρ := Viewρ)
      (View₂ := View₂) expectedC (ProbOracleComp.sample program) =
      ProbOracleComp.sample program := by
  erw [liftSimSubNet, ProbOracleComp.interpret_sample]
  exact (OracleComp.substitute_eq_interpret _ _).symm

/-- A subroutine `.party` query under `liftSimSubNet` routes through `.net (.inr (.inl _))`. -/
@[simp] theorem liftSimSubNet_query_party (expectedC : Finset (Fin n))
    (j : Fin n) (subX : SubIn) :
    liftSimSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (NQ₂ := NQ₂) (NR₂ := NR₂) (Viewρ := Viewρ) (View₂ := View₂) expectedC
      (ProbOracleComp.query
        (spec := netSpec (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂))
        (.party j subX)) =
      (toSubPartyReply <$>
        ProbOracleComp.query
          (spec := netSpec (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
            (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)))
          (.net (.inr (.inl (j, subX))))) :=
  OracleComp.interpret_query _ _

/-- A subroutine `.net` query under `liftSimSubNet` routes through `.net (.inr (.inr _))`. -/
@[simp] theorem liftSimSubNet_query_net (expectedC : Finset (Fin n)) (nq : NQ₂) :
    liftSimSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (SubIn := SubIn) (SubOut := SubOut) (NR₂ := NR₂) (Viewρ := Viewρ) (View₂ := View₂)
      expectedC
      (ProbOracleComp.query
        (spec := netSpec (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂))
        (.net nq)) =
      (toSubNetReply <$>
        ProbOracleComp.query
          (spec := netSpec (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
            (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)))
          (.net (.inr (.inr nq)))) :=
  OracleComp.interpret_query _ _

/-- A `.corrupt` query under `liftSimSubNet` forwards `.corrupt j` when `j ∈ expectedC` and
returns `.corrupt none` otherwise. -/
@[simp] theorem liftSimSubNet_query_corrupt (expectedC : Finset (Fin n)) (j : Fin n) :
    liftSimSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (SubIn := SubIn) (SubOut := SubOut) (NQ₂ := NQ₂) (NR₂ := NR₂) (Viewρ := Viewρ)
      (View₂ := View₂) expectedC
      (ProbOracleComp.query
        (spec := netSpec (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂))
        (.corrupt j)) =
      (if j ∈ expectedC then
        toSubCorruptReply <$>
          ProbOracleComp.query
            (spec := netSpec (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
              (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)))
            (.corrupt j)
      else pure (.corrupt none)) :=
  OracleComp.interpret_query _ _

/-- Composed simulator machine wrapping subroutine dummy simulator `S_D` and tracking expected
corruptions starting from `C₀`. -/
@[expose] def adaptiveHybridSimMachine (mode : CorruptionMode) (C₀ : Finset (Fin n))
    (S_D : Machine (netSpec (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂))
      (netSpec (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁))) :
    Machine
      (netSpec (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
        (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)))
      (netSpec (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
        (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) (AdaptiveHybridView Viewρ View₁))) where
  State := S_D.State × Finset (Fin n)
  init := do
    let sS ← S_D.init
    return (sS, C₀)
  handle
    | .party i x => StateT.lift
        (toOuterPartyReply <$> ProbOracleComp.query (spec := netSpec
          (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
          (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)))
          (.party i x))
    | .net (.inl q) => StateT.lift
        (toOuterNetReply <$> ProbOracleComp.query (spec := netSpec
          (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
          (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)))
          (.net (.inl q)))
    | .net (.inr q) => fun s => do
        let (r, sS') ← liftSimSubNet s.2 ((S_D.handle (routedToAdaptiveNetQ q)).run s.1)
        pure (.net (.inr (AdaptiveNetR.toRoutedNetR r)), (sS', s.2))
    | .corrupt i => fun s =>
        match mode with
        | .static =>
            if i ∈ s.2 then do
              let (r, sS') ← liftSimSubNet s.2 ((S_D.handle (.corrupt i)).run s.1)
              let outerRep ← ProbOracleComp.query (spec := netSpec
                (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
                (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)))
                (AdaptiveNetQ.corrupt i)
              pure (.corrupt (combineSimCorruptRep r outerRep), (sS', s.2))
            else
              pure (.corrupt none, s)
        | .adaptive => do
            let C' := insert i s.2
            let (r, sS') ← liftSimSubNet C' ((S_D.handle (.corrupt i)).run s.1)
            let outerRep ← ProbOracleComp.query (spec := netSpec
              (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
              (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)))
              (AdaptiveNetQ.corrupt i)
            pure (.corrupt (combineSimCorruptRep r outerRep), (sS', C'))

private theorem adaptiveHybridSimMachine_handle_corrupt (mode : CorruptionMode)
    (C₀ : Finset (Fin n))
    (S_D : Machine (netSpec (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂))
      (netSpec (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁)))
    (i : Fin n) (s : S_D.State × Finset (Fin n)) :
    ((adaptiveHybridSimMachine (Viewρ := Viewρ) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      mode C₀ S_D).handle (.corrupt i)).run s =
      if mode = .static ∧ i ∉ s.2 then pure (.corrupt none, s)
      else (do
        let C' := insert i s.2
        let (r, sS') ← liftSimSubNet C' ((S_D.handle (.corrupt i)).run s.1)
        let outerRep ← ProbOracleComp.query (spec := netSpec
          (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
          (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)))
          (AdaptiveNetQ.corrupt i)
        pure (.corrupt (combineSimCorruptRep r outerRep), (sS', C'))) := by
  cases mode <;> by_cases hi : i ∈ s.2 <;>
    simp [adaptiveHybridSimMachine, StateT.run, hi, Finset.insert_eq_of_mem]

/-- The composed simulator for `composeAdaptive ρ π` against `composeAdaptive ρ φ`, built from an
adaptive dummy-adversary simulator `S_D` for `π` against `φ` and initial corruption schedule
`C₀`. -/
@[expose] def adaptiveHybridSim (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    (S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁)) :
    AdaptiveAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₂) (NetR ⊕ RoutedNetR SubOut NR₂)
      (AdaptiveHybridView Viewρ View₂)
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) (AdaptiveHybridView Viewρ View₁)) where
  initial := C₀
  machine κ := adaptiveHybridSimMachine mode (C₀ κ) (S_D.machine κ)

/-- Initial corruption schedule of `adaptiveHybridSim` equals `C₀`. -/
@[simp] theorem adaptiveHybridSim_initial (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    (S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁)) :
    (adaptiveHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (Viewρ := Viewρ) mode C₀ S_D).initial = C₀ :=
  rfl

/-- Machine defining equation for `adaptiveHybridSim`. -/
@[simp] theorem adaptiveHybridSim_machine (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    (S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁))
    (κ : ℕ) :
    (adaptiveHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (Viewρ := Viewρ) mode C₀ S_D).machine κ =
      adaptiveHybridSimMachine mode (C₀ κ) (S_D.machine κ) :=
  rfl

/-- Initialization step equation for `adaptiveHybridSimMachine`. -/
@[simp] theorem adaptiveHybridSimMachine_init (mode : CorruptionMode) (C₀ : Finset (Fin n))
    (S_D : Machine (netSpec (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂))
      (netSpec (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁))) :
    (adaptiveHybridSimMachine (In := In) (Viewρ := Viewρ) (Out := Out) (NetQ := NetQ)
      (NetR := NetR) mode C₀ S_D).init =
      (do
        let sS ← S_D.init
        return (sS, C₀)) :=
  rfl

/-! ### Budgets -/

/-- The budget `pρ + 1 + pZ * (pρ + 3)` of the status-checked absorbed environment. -/
@[expose] noncomputable def absorbAdaptiveCheckPoly (pZ pρ : Polynomial ℕ) : Polynomial ℕ :=
  pρ + 1 + pZ * (pρ + 3)

/-- Evaluation of `absorbAdaptiveCheckPoly pZ pρ` at security parameter `κ`. -/
@[simp] theorem eval_absorbAdaptiveCheckPoly (pZ pρ : Polynomial ℕ) (κ : ℕ) :
    (absorbAdaptiveCheckPoly pZ pρ).eval κ = pρ.eval κ + 1 + pZ.eval κ * (pρ.eval κ + 3) := by
  simp only [absorbAdaptiveCheckPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_ofNat]

/-- Lifting a subroutine party computation via `liftSubParty` preserves query bound `m`. -/
theorem isQueryBounded_liftSubParty {SubIn SubOut AdvQ AdvR : Type}
    {program : ProbOracleComp (partySpec n SubIn SubOut) α} {m : ℕ}
    (h : program.IsQueryBounded m) :
    (liftSubParty (AdvQ := AdvQ) (AdvR := AdvR) program).IsQueryBounded m :=
  OracleComp.IsCostBounded.interpret (fun q => by cases q <;> exact .query _) h

private theorem isQueryBounded_liftSimSubNet (expectedC : Finset (Fin n))
    {program :
      ProbOracleComp (netSpec (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂)) α}
    {m : ℕ} (h : program.IsQueryBounded m) :
    (liftSimSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) (Viewρ := Viewρ)
      expectedC program).IsQueryBounded m := by
  refine OracleComp.IsCostBounded.interpret (fun q => ?_) h
  rcases q with k | (⟨j, subX⟩ | j | nq)
  · exact .query _
  · exact (OracleComp.isCostBounded_map_iff ..).mpr (.query _)
  · dsimp only [sumHandler]
    split_ifs
    · exact (OracleComp.isCostBounded_map_iff ..).mpr (.query _)
    · exact .pure _ _
  · exact (OracleComp.isCostBounded_map_iff ..).mpr (.query _)

/-- Adaptive subroutine replacement preserves polynomial call budgets. -/
theorem composeAdaptive_polyBounded
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {σ : AdaptiveProtocol n SubIn SubOut NQ NR View₁} {pρ pσ : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hσ : σ.PolyBounded pσ) :
    (composeAdaptive ρ σ).PolyBounded ((pρ + 1) * (pσ + 1) + pσ) := fun κ => by
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
  refine ⟨((hσ κ).1.bind fun _ => (hρ κ).1.bind fun _ => .pure _ 0).mono (by nlinarith),
    fun q s => ?_⟩
  have houter (qρ) :
      ((subPartyMachine σ κ).runFrom (((ρ.machine κ).handle qρ).run s.outer.inner)
        s.sub).IsQueryBounded (pρ.eval κ * (pσ.eval κ + 1)) :=
    Machine.isQueryBounded_runFrom (isBounded_subPartyMachine (hσ κ))
      ((hρ κ).2 qρ s.outer.inner) s.sub
  rcases q with ⟨i, x⟩ | (q | (⟨j, subX⟩ | nq))
  · exact ((houter (.inl (i, x))).bind fun _ => .pure _ 0).mono (by nlinarith)
  · exact ((houter (.inr q)).bind fun _ => .pure _ 0).mono (by nlinarith)
  · dsimp only [composeAdaptive, StateT.run]
    split_ifs
    · exact (((hσ κ).2 (.inl (j, subX)) s.sub.inner).bind fun _ => .pure _ 0).mono (by omega)
    · exact .pure _ _
  · exact (((hσ κ).2 (.inr nq) s.sub.inner).bind fun _ => .pure _ 0).mono (by omega)

/-- Pointwise machine call bound for `absorbAdaptiveMachine`: initialization costs at most `qρ`
and every handler branch costs at most `max qρ 1` (`1` for forwarded subroutine network or
`.corrupt` queries). -/
theorem isBounded_absorbAdaptiveMachine (mode : CorruptionMode) (C₀ : Finset (Fin n))
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ) {κ qρ : ℕ}
    (hρ : (ρ.machine κ).IsBounded qρ) :
    (absorbAdaptiveMachine (NQ := NQ) (NR := NR) (View₁ := View₁) mode C₀ ρ κ).IsBounded
      (max qρ 1) := by
  refine ⟨(hρ.1.bind fun _ => .pure _ 0).mono (le_max_left _ _), fun q s => ?_⟩
  have hlift (qρ') : (liftSubParty (AdvQ := AdaptiveNetQ n SubIn NQ)
      (AdvR := AdaptiveNetR SubOut NR View₁)
      (((ρ.machine κ).handle qρ').run s.inner)).IsQueryBounded qρ :=
    isQueryBounded_liftSubParty (hρ.2 qρ' s.inner)
  rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | (q | q))
  · dsimp only [absorbAdaptiveMachine, StateT.run]
    split_ifs
    · exact .pure _ _
    · exact ((hlift (.inl (i, x))).bind fun _ => .pure _ 0).mono (le_max_left _ _)
  · exact .pure _ _
  · dsimp only [absorbAdaptiveMachine, StateT.run]
    split_ifs
    · exact ((hlift (.inl (i, x))).bind fun _ => .pure _ 0).mono (le_max_left _ _)
    · exact .pure _ _
  · erw [absorbAdaptiveMachine_handle_inr_corrupt]
    split_ifs
    · exact .pure _ _
    · exact ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (le_max_right _ _)
  · exact ((hlift (.inr q)).bind fun _ => .pure _ 0).mono (le_max_left _ _)
  · exact ((OracleComp.isCostBounded_map_iff ..).mpr (.query _)).mono (le_max_right _ _)

/-- Absorbing an adaptive hybrid protocol with budget `pρ` into an environment with budget `pZ`
gives an environment with budget `absorbPoly pZ pρ`. -/
theorem absorbAdaptiveHybrid_polyBounded (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {Z : AdaptiveEnvironment n In Out
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₁))}
    {pρ pZ : Polynomial ℕ} (hρ : ρ.PolyBounded pρ) (hZ : Z.PolyBounded pZ) :
    (absorbAdaptiveHybrid mode C₀ ρ Z).PolyBounded (absorbPoly pZ pρ) := fun κ z => by
  have hM := (isBounded_absorbAdaptiveMachine (NQ := NQ) (NR := NR) (View₁ := View₁)
    mode (C₀ κ) ρ (hρ κ)).mono (by omega : max (pρ.eval κ) 1 ≤ pρ.eval κ + 1)
  exact (Machine.isQueryBounded_link hM (hZ κ z)).mono (eval_absorbPoly pZ pρ κ).ge

/-- Pointwise-at-`κ` call budget for `adaptiveHybridSim`: a subroutine dummy simulator bounded
by `qS` at `κ` gives composed simulator budget `qS + 1` at `κ`. -/
theorem adaptiveHybridSim_isBounded_at (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    {S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁)} {κ qS : ℕ}
    (hS : (S_D.machine κ).IsBounded qS) :
    ((adaptiveHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (Viewρ := Viewρ) mode C₀ S_D).machine κ).IsBounded (qS + 1) := by
  refine ⟨(hS.1.bind fun _ => .pure _ 0).mono (Nat.le_succ _), fun q ⟨sS, expectedC⟩ => ?_⟩
  rcases q with ⟨i, x⟩ | i | (q | q)
  · exact ((OracleComp.isCostBounded_map_iff ..).mpr (.query _)).mono (by omega)
  · erw [adaptiveHybridSimMachine_handle_corrupt]
    split_ifs
    · exact .pure _ _
    · exact ((isQueryBounded_liftSimSubNet _ (hS.2 (.corrupt i) sS)).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono le_rfl
  · exact ((OracleComp.isCostBounded_map_iff ..).mpr (.query _)).mono (by omega)
  · exact ((isQueryBounded_liftSimSubNet _ (hS.2 (routedToAdaptiveNetQ q) sS)).bind
      fun _ => .pure _ 0).mono (Nat.le_succ _)

/-- The composed simulator of a subroutine simulator with budget `pS` has budget `pS + 1`. -/
theorem adaptiveHybridSim_polyBounded (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    {S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁)} {pS : Polynomial ℕ}
    (hS : S_D.PolyBounded pS) :
    (adaptiveHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (Viewρ := Viewρ) mode C₀ S_D).PolyBounded (pS + 1) := fun κ => by
  rw [Polynomial.eval_add, Polynomial.eval_one]
  exact adaptiveHybridSim_isBounded_at mode C₀ (hS κ)

/-! ### Execution regrouping: dummy adversary -/

private theorem foldl_corruptRouterState {S View : Type} (C₀ : Finset (Fin n))
    (step : Fin n → S → S) (l : List (Fin n)) (hl : l.Nodup)
    (s : AdaptiveRouterState S View n) (hdisj : ∀ x ∈ l, x ∉ s.corrupted) :
    l.foldl (fun acc i => if i ∈ C₀ then
        if i ∈ acc.corrupted then acc
        else { inner := step i acc.inner, corrupted := insert i acc.corrupted, trace := acc.trace }
      else acc) s =
      { inner := l.foldl (fun acc i => if i ∈ C₀ then step i acc else acc) s.inner
        corrupted := s.corrupted ∪ C₀.filter (· ∈ l)
        trace := s.trace } := by
  induction l generalizing s with
  | nil =>
    rcases s with ⟨iS, cS, tS⟩
    simp only [List.foldl_nil, List.not_mem_nil, Finset.filter_false, Finset.union_empty]
  | cons a t ih =>
    rcases List.nodup_cons.mp hl with ⟨hat, ht⟩
    have hfil : C₀.filter (· ∈ a :: t) =
        if a ∈ C₀ then insert a (C₀.filter (· ∈ t)) else C₀.filter (· ∈ t) := by
      ext x
      by_cases ha : a ∈ C₀ <;> simp only [ha, ↓reduceIte, Finset.mem_filter,
        Finset.mem_insert, List.mem_cons] <;> grind
    rw [List.foldl_cons, List.foldl_cons]
    by_cases ha : a ∈ C₀
    · have haS : a ∉ s.corrupted := hdisj a List.mem_cons_self
      simp only [ha, haS, ↓reduceIte]
      refine (ih ht _ fun x hx => by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => hat (h ▸ hx), hdisj x (List.mem_cons_of_mem a hx)⟩).trans ?_
      simp only [hfil, ha, ↓reduceIte, Finset.insert_union, Finset.union_insert]
    · simp only [ha, ↓reduceIte]
      refine (ih ht s fun x hx => hdisj x (List.mem_cons_of_mem a hx)).trans ?_
      simp only [hfil, ha, ↓reduceIte]

private theorem applyInitialCorruptions_composeAdaptive
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (σ : AdaptiveProtocol n SubIn SubOut NQ NR View₁)
    (κ : ℕ) (C₀ : Finset (Fin n))
    (sρ₀ : (ρ.machine κ).State) (sσ₀ : (σ.machine κ).State)
    (trρ : Fin n → List Viewρ) (trσ : Fin n → List View₁) :
    (composeAdaptive ρ σ).applyInitialCorruptions κ C₀
        { outer := { inner := sρ₀, corrupted := ∅, trace := trρ }
          sub := { inner := sσ₀, corrupted := ∅, trace := trσ } } =
      { outer := { inner := ρ.applyInitialCorruptions κ C₀ sρ₀, corrupted := C₀, trace := trρ }
        sub :=
          { inner := σ.applyInitialCorruptions κ C₀ sσ₀
            corrupted := C₀
            trace := trσ } } := by
  have hC : C₀.filter (· ∈ List.finRange n) = C₀ := by
    ext x
    simp [List.mem_finRange]
  have hproj {S View : Type}
      (proj : ((composeAdaptive ρ σ).machine κ).State → AdaptiveRouterState S View n)
      (onC : Fin n → S → S)
      (hstep : ∀ s i, proj ((composeAdaptive ρ σ).onCorrupt κ i s) =
        if i ∈ (proj s).corrupted then proj s
        else { inner := onC i (proj s).inner, corrupted := insert i (proj s).corrupted,
               trace := (proj s).trace })
      (s₀ : ((composeAdaptive ρ σ).machine κ).State) (h0 : (proj s₀).corrupted = ∅) :
      proj ((composeAdaptive ρ σ).applyInitialCorruptions κ C₀ s₀) =
        { inner := (List.finRange n).foldl (fun acc i => if i ∈ C₀ then onC i acc else acc)
            (proj s₀).inner
          corrupted := C₀, trace := (proj s₀).trace } := by
    dsimp only [AdaptiveProtocol.applyInitialCorruptions]
    rw [← List.foldl_hom proj (g₂ := fun acc i =>
      if i ∈ C₀ then if i ∈ acc.corrupted then acc
        else { inner := onC i acc.inner, corrupted := insert i acc.corrupted, trace := acc.trace }
      else acc) (fun s i => by by_cases h : i ∈ C₀ <;> simp [h, hstep])]
    simpa [hC, h0] using foldl_corruptRouterState C₀ onC (List.finRange n) (List.nodup_finRange n)
      (proj s₀) (by simp [h0])
  exact congrArg₂ AdaptiveComposeState.mk
    (hproj AdaptiveComposeState.outer (ρ.onCorrupt κ) (fun _ _ => rfl) _ rfl)
    (hproj AdaptiveComposeState.sub (σ.onCorrupt κ) (fun _ _ => rfl) _ rfl)

private def RouterStateRel {S View : Type} {n : ℕ} (mem : PartyMemory)
    (r₁ r₂ : AdaptiveRouterState S View n) : Prop :=
  r₁.inner = r₂.inner ∧ r₁.corrupted = r₂.corrupted ∧ (mem = .nonErasing → r₁.trace = r₂.trace)

/-- `RouterStateRel` is symmetric. -/
private theorem RouterStateRel.symm {S View : Type} {mem : PartyMemory}
    {r₁ r₂ : AdaptiveRouterState S View n} (h : RouterStateRel mem r₁ r₂) :
    RouterStateRel mem r₂ r₁ :=
  ⟨h.1.symm, h.2.1.symm, fun hne => (h.2.2 hne).symm⟩

private theorem RouterStateRel.onCorrupt {S View : Type} {mem : PartyMemory}
    {r₁ r₂ : AdaptiveRouterState S View n} (h : RouterStateRel mem r₁ r₂)
    (f : S → S) (i : Fin n) :
    RouterStateRel mem
      { inner := f r₁.inner, corrupted := insert i r₁.corrupted, trace := r₁.trace }
      { inner := f r₂.inner, corrupted := insert i r₂.corrupted, trace := r₂.trace } :=
  ⟨by rw [h.1], by rw [h.2.1], h.2.2⟩

private theorem RouterStateRel.recordSnapshot {S View : Type} {mem : PartyMemory}
    {r₁ r₂ : AdaptiveRouterState S View n} (h : RouterStateRel mem r₁ r₂)
    (s' : S) (v : Fin n → View) :
    RouterStateRel mem
      { inner := s', corrupted := r₁.corrupted, trace := fun j => r₁.trace j ++ [v j] }
      { inner := s', corrupted := r₂.corrupted, trace := fun j => r₂.trace j ++ [v j] } :=
  ⟨rfl, h.2.1, fun hne => by rw [h.2.2 hne]⟩

private theorem RouterStateRel.corruptionReport {S View : Type} {mem : PartyMemory}
    (v : S → View) (i : Fin n) {r₁ r₂ : AdaptiveRouterState S View n}
    (h : RouterStateRel mem r₁ r₂) :
    ({ current := v r₁.inner
       history := if mem = .nonErasing then some (r₁.trace i) else none } :
      CorruptionReport View) =
      { current := v r₂.inner
        history := if mem = .nonErasing then some (r₂.trace i) else none } := by
  rw [h.1]
  congr 1
  split_ifs with hne
  · rw [h.2.2 hne]
  · rfl

private theorem corruptionReport_composeAdaptive_eq
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (σ : AdaptiveProtocol n SubIn SubOut NQ NR View₁) (κ : ℕ) (i : Fin n)
    (s : AdaptiveRouterState ((composeAdaptive ρ σ).machine κ).State
      (AdaptiveHybridView Viewρ View₁) n)
    {rρ : AdaptiveRouterState (ρ.machine κ).State Viewρ n}
    {rσ : AdaptiveRouterState (σ.machine κ).State View₁ n}
    (hO : RouterStateRel ρ.memory s.inner.outer rρ)
    (hS : RouterStateRel σ.memory s.inner.sub rσ) :
    (composeAdaptive ρ σ).corruptionReport κ i s =
      { current := { outer := ρ.corruptionReport κ i rρ, sub := σ.corruptionReport κ i rσ }
        history := none } := by
  dsimp only [AdaptiveProtocol.corruptionReport, composeAdaptive]
  simp only [reduceCtorEq, ↓reduceIte]
  congr 2
  · exact hO.corruptionReport (ρ.view κ i) i
  · exact hS.corruptionReport (σ.view κ i) i

private theorem foldl_ite_invariant {S View : Type} (C₀ : Finset (Fin n))
    (step : Fin n → S → S) (v : S → View) (hstep : ∀ j s, v (step j s) = v s)
    (l : List (Fin n)) (s : S) :
    v (l.foldl (fun acc i => if i ∈ C₀ then step i acc else acc) s) = v s := by
  induction l generalizing s with
  | nil => rfl
  | cons a t ih =>
    rw [List.foldl_cons]
    by_cases ha : a ∈ C₀ <;> simp only [ha, ↓reduceIte]
    · exact (ih _).trans (hstep a s)
    · exact ih s

/-- `P`'s router state right after initialization from the sampled state `s₀`: the initial
corruptions `C` applied and each party's first snapshot recorded, as in `adaptiveRouter`. -/
private def routerInit {View : Type} (P : AdaptiveProtocol n In Out NetQ NetR View) (κ : ℕ)
    (C : Finset (Fin n)) (s₀ : (P.machine κ).State) :
    AdaptiveRouterState (P.machine κ).State View n :=
  { inner := P.applyInitialCorruptions κ C s₀
    corrupted := C
    trace := fun i => [P.view κ i (P.applyInitialCorruptions κ C s₀)] }

/-- The state of `composeAdaptive ρ σ` after the initial corruptions `C`: both components
corrupted, each keeping the snapshot it recorded before corruption. -/
private def composeInit (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (σ : AdaptiveProtocol n SubIn SubOut NQ NR View₁) (κ : ℕ) (C : Finset (Fin n))
    (sρ : (ρ.machine κ).State) (sσ : (σ.machine κ).State) :
    ((composeAdaptive ρ σ).machine κ).State :=
  { outer := { inner := ρ.applyInitialCorruptions κ C sρ, corrupted := C
               trace := fun i => [ρ.view κ i sρ] }
    sub := { inner := σ.applyInitialCorruptions κ C sσ, corrupted := C
             trace := fun i => [σ.view κ i sσ] } }

/-- The router state of `composeAdaptive ρ σ` right after initialization. -/
private def composeRouterInit (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (σ : AdaptiveProtocol n SubIn SubOut NQ NR View₁) (κ : ℕ) (C : Finset (Fin n))
    (sρ : (ρ.machine κ).State) (sσ : (σ.machine κ).State) :
    AdaptiveRouterState ((composeAdaptive ρ σ).machine κ).State
      (AdaptiveHybridView Viewρ View₁) n :=
  { inner := composeInit ρ σ κ C sρ sσ
    corrupted := C
    trace := fun i => [(composeAdaptive ρ σ).view κ i (composeInit ρ σ κ C sρ sσ)] }

/-- Running a linked program against `P` runs it against `A.comp P` from a fresh state of `A`. -/
private theorem runFrom_link {ιI ιJ ιE : Type} {I : ιI → Type} {J : ιJ → Type}
    {E : ιE → Type} (A : Machine J E) (P : Machine I J) (prog : ProbOracleComp E α)
    (sP : P.State) :
    P.runFrom (A.link prog) sP = ProbOracleComp.sample A.init >>= fun sA =>
      (fun x : α × A.State × P.State => (x.1, x.2.2)) <$> (A.comp P).runFrom prog (sA, sP) := by
  uc_norm [Machine.link, Machine.runFrom_comp]

/-- Linking a program against an adaptive execution samples the protocol's and the adversary's
initial states and starts the router from `routerInit`. -/
private theorem adaptiveExecMachine_link {View : Type} (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR) (κ : ℕ)
    (prog : ProbOracleComp (adaptiveExecSpec n In Out AdvQ AdvR) α) :
    (adaptiveExecMachine mode P A κ).link prog =
      ProbOracleComp.sample (P.machine κ).init >>= fun s₀ =>
        ProbOracleComp.sample (A.machine κ).init >>= fun sA =>
          Prod.fst <$> (adaptiveExecMachine mode P A κ).runFrom prog
            (sA, routerInit P κ (A.initial κ) s₀) :=
  sample_adaptiveExecMachine_init mode P A κ _

/-- The router of `composeAdaptive ρ σ` starts from `composeRouterInit`. -/
private theorem adaptiveRouter_composeAdaptive_init (mode : CorruptionMode)
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (σ : AdaptiveProtocol n SubIn SubOut NQ NR View₁) (κ : ℕ) (C : Finset (Fin n)) :
    (adaptiveRouter mode (composeAdaptive ρ σ) κ C).init =
      (σ.machine κ).init >>= fun sσ => (ρ.machine κ).init >>= fun sρ =>
        pure (f := ProbComp) (α := (adaptiveRouter mode (composeAdaptive ρ σ) κ C).State)
          (composeRouterInit ρ σ κ C sρ sσ) := by
  dsimp only [adaptiveRouter, composeAdaptive]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun sσ => bind_congr fun sρ => congrArg pure ?_
  have happly := applyInitialCorruptions_composeAdaptive ρ σ κ C sρ sσ
    (fun i => [ρ.view κ i sρ]) (fun i => [σ.view κ i sσ])
  dsimp only [composeAdaptive] at happly
  rw [happly]
  rfl

/-- `adaptiveExecMachine_link` for `composeAdaptive ρ σ`, sampling the components separately. -/
private theorem adaptiveExecMachine_composeAdaptive_link (mode : CorruptionMode)
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (σ : AdaptiveProtocol n SubIn SubOut NQ NR View₁)
    (A : AdaptiveAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ) (NetR ⊕ RoutedNetR SubOut NR)
      (AdaptiveHybridView Viewρ View₁) AdvQ AdvR) (κ : ℕ)
    (prog : ProbOracleComp (adaptiveExecSpec n In Out AdvQ AdvR) α) :
    (adaptiveExecMachine mode (composeAdaptive ρ σ) A κ).link prog =
      ProbOracleComp.sample (σ.machine κ).init >>= fun sσ =>
        ProbOracleComp.sample (ρ.machine κ).init >>= fun sρ =>
          ProbOracleComp.sample (A.machine κ).init >>= fun sA =>
            Prod.fst <$> (adaptiveExecMachine mode (composeAdaptive ρ σ) A κ).runFrom prog
              (sA, composeRouterInit ρ σ κ (A.initial κ) sρ sσ) := by
  rw [Machine.link]
  erw [Machine.sample_comp_init, adaptiveRouter_composeAdaptive_init]
  uc_norm

/-- The initial composite state matches the components' initial router states, whose snapshots
are taken after corruption, when corruption does not change the views. -/
private theorem routerStateRel_composeInit
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {σ : AdaptiveProtocol n SubIn SubOut NQ NR View₁}
    (hρ : ρ.ViewStableOnCorrupt) (hσ : σ.ViewStableOnCorrupt) (κ : ℕ) (C : Finset (Fin n))
    (sρ : (ρ.machine κ).State) (sσ : (σ.machine κ).State) :
    RouterStateRel ρ.memory (composeInit ρ σ κ C sρ sσ).outer (hybridRouterInit ρ κ C sρ) ∧
      RouterStateRel σ.memory (composeInit ρ σ κ C sρ sσ).sub (routerInit σ κ C sσ) :=
  ⟨⟨rfl, rfl, fun hne => funext fun i => by
      simp [composeInit, hybridRouterInit, AdaptiveHybridProtocol.applyInitialCorruptions,
        foldl_ite_invariant C (ρ.onCorrupt κ) (ρ.view κ i) (hρ hne κ i)]⟩,
   ⟨rfl, rfl, fun hne => funext fun i => by
      simp [composeInit, routerInit, AdaptiveProtocol.applyInitialCorruptions,
        foldl_ite_invariant C (σ.onCorrupt κ) (σ.view κ i) (hσ hne κ i)]⟩⟩

/-- The probability of the outcome `b` is the probability that the outcome equals `b`. -/
private theorem closeEval_apply_eq_beq (p : ProbOracleComp OracleSpec.empty Bool) (b : Bool) :
    closeEval p b = closeEval (p >>= fun a => pure (a == b)) true := by
  rw [closeEval_bind, PMF.bind_apply]
  have h : (fun a : Bool => closeEval p a * closeEval (pure (a == b)) true) =
      fun a => if a = b then closeEval p b else 0 := by
    ext a
    cases a <;> cases b <;> simp [closeEval_pure]
  rw [h, tsum_ite_eq]

/-- Independent samples may be drawn in either order. -/
private theorem closeEval_sample_comm {γ : Type} (p : ProbComp α) (q : ProbComp β)
    (f : α → β → ProbOracleComp OracleSpec.empty γ) :
    closeEval (ProbOracleComp.sample p >>= fun a => ProbOracleComp.sample q >>= f a) =
      closeEval (ProbOracleComp.sample q >>= fun b =>
        ProbOracleComp.sample p >>= fun a => f a b) := by
  simp only [closeEval_bind, closeEval_sample]
  exact PMF.bind_comm _ _ _

private theorem runFrom_subParty_eq_liftSubParty {γ : Type}
    (σ : AdaptiveProtocol n SubIn SubOut NQ NR View₁) (mode : CorruptionMode)
    (κ : ℕ) (C₀ : Finset (Fin n)) (prog : ProbOracleComp (partySpec n SubIn SubOut) γ)
    (sSub₁ sSub₂ : AdaptiveRouterState (σ.machine κ).State View₁ n)
    (hSub : RouterStateRel σ.memory sSub₁ sSub₂)
    (f : γ × AdaptiveRouterState (σ.machine κ).State View₁ n → ProbOracleComp OracleSpec.empty β)
    (g : γ × AdaptiveRouterState (σ.machine κ).State View₁ n → ProbOracleComp OracleSpec.empty β)
    (hfg : ∀ a r₁ r₂, RouterStateRel σ.memory r₁ r₂ →
      r₁.corrupted = sSub₁.corrupted → r₂.corrupted = sSub₂.corrupted →
      f (a, r₁) = g (a, r₂)) :
    ((subPartyMachine σ κ).runFrom prog sSub₁ >>= f) =
      ((adaptiveRouter mode σ κ C₀).runFrom (liftSubParty prog) sSub₂ >>= g) := by
  have hid : (OracleComp.query :
      (q : ℕ ⊕ (Fin n × SubIn)) →
        ProbOracleComp (partySpec n SubIn SubOut) (probOracleSpec (partySpec n SubIn SubOut) q)) =
      sumHandler
        (fun k => OracleComp.query (spec := probOracleSpec (partySpec n SubIn SubOut)) (.inl k))
        (fun p => ProbOracleComp.query (spec := partySpec n SubIn SubOut) p) :=
    funext fun q => by cases q <;> rfl
  conv_lhs => rw [← OracleComp.interpret_query_eq_self prog, hid]
  rw [liftSubParty]
  refine Machine.runFrom_interpret_intertwine (subPartyMachine σ κ) (adaptiveRouter mode σ κ C₀)
    (fun p => ProbOracleComp.query (spec := partySpec n SubIn SubOut) p)
    (fun p => ProbOracleComp.query (spec := adaptiveProtocolSpec n SubIn SubOut NQ NR View₁)
      (.inl (.party p.1 p.2)))
    (fun _ => True)
    (fun r₁ r₂ => RouterStateRel σ.memory r₁ r₂ ∧ r₁.corrupted = sSub₁.corrupted)
    prog (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    sSub₁ sSub₂ ⟨hSub, rfl⟩ f g
    (fun a r₁ r₂ ⟨hr, hc₁⟩ => hfg a r₁ r₂ hr hc₁ (hr.2.1.symm.trans (hc₁.trans hSub.2.1)))
    fun ⟨j, subX⟩ r₁ r₂ k₁ k₂ _ ⟨hr, hc₁⟩ hcont => ?_
  by_cases hj : j ∈ r₁.corrupted
  · uc_norm [subPartyMachine, adaptiveRouter, StateT.run, hj, hr.2.1 ▸ hj, ↓reduceIte]
    exact hcont none r₁ r₂ ⟨hr, hc₁⟩
  · uc_norm [subPartyMachine, adaptiveRouter, StateT.run, hj, hr.2.1 ▸ hj, ↓reduceIte, hr.1]
    exact bind_congr fun ⟨out, s'⟩ =>
      hcont out _ _ ⟨hr.recordSnapshot s' (fun j => σ.view κ j s'), hc₁⟩

/-- Running `composeAdaptive ρ π` with `adaptiveDummyAdversary C₀` equals running `π` with
`adaptiveDummyAdversary C₀` and `absorbAdaptiveHybrid mode C₀ ρ Z` (for `ViewStableOnCorrupt`
protocols; vacuously satisfied for `.erasing` protocols). -/
theorem adaptiveExec_compose_dummy (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (π : AdaptiveProtocol n SubIn SubOut NQ NR View₁)
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (Z : AdaptiveEnvironment n In Out
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₁)))
    (κ : ℕ) (z : List Bool) :
    adaptiveExec mode (composeAdaptive ρ π) (adaptiveDummyAdversary C₀ _ _) Z κ z =
      adaptiveExec mode π (adaptiveDummyAdversary C₀ _ _)
        (absorbAdaptiveHybrid mode C₀ ρ Z) κ z := by
  rw [adaptiveExec_dummyAdversary, adaptiveExec_dummyAdversary, absorbAdaptiveHybrid,
    ← Machine.run_comp]
  simp only [Machine.run, Machine.link]
  refine congrArg Machine.closeProgram ?_
  rw [adaptiveRouter_composeAdaptive_init]
  uc_norm [Machine.comp, absorbAdaptiveMachine, adaptiveRouter]
  refine bind_congr fun sπ => bind_congr fun sρ => ?_
  rw [← bind_pure_comp, ← bind_pure_comp]
  let M₁ := adaptiveRouter mode (composeAdaptive ρ π) κ (C₀ κ)
  let M₂ := (absorbAdaptiveMachine (NQ := NQ) (NR := NR) (View₁ := View₁) mode (C₀ κ) ρ κ).comp
    (adaptiveRouter mode π κ (C₀ κ))
  let R : M₁.State → M₂.State → Prop := fun s₁ s₂ =>
    RouterStateRel ρ.memory s₁.inner.outer s₂.1 ∧ RouterStateRel π.memory s₁.inner.sub s₂.2 ∧
    s₁.corrupted = s₁.inner.outer.corrupted ∧ s₁.inner.sub.corrupted = s₁.inner.outer.corrupted
  have hinitRel := routerStateRel_composeInit hρ_view hπ_view κ (C₀ κ) sρ sπ
  refine Machine.runFrom_intertwine M₁ M₂ (fun _ => True) R (Z κ z)
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    _ _ ⟨hinitRel.1, hinitRel.2, rfl, rfl⟩
    (fun x => pure x.1) (fun x => pure x.1) (fun _ _ _ _ => rfl)
    fun q s₁ ⟨rρ, rπ⟩ k₁ k₂ _ ⟨hO, hS, hcO, hcS⟩ hcont => ?_
  dsimp only at hO hS
  have hcorO : s₁.corrupted = rρ.corrupted := hcO.trans hO.2.1
  have hcorEq : rρ.corrupted = rπ.corrupted := hO.2.1.symm.trans (hcS.symm.trans hS.2.1)
  have houter {α' β' γ' : Type} (k₁' : γ' × M₁.State → ProbOracleComp OracleSpec.empty Bool)
      (k₂' : γ' × M₂.State → ProbOracleComp OracleSpec.empty Bool)
      (hcont' : ∀ r s₁'' s₂'', R s₁'' s₂'' → k₁' (r, s₁'') = k₂' (r, s₂''))
      (prog : ProbOracleComp (partySpec n SubIn SubOut) (α' × (ρ.machine κ).State))
      (wrap₁ : α' → β') (wrap₂ : β' → γ') :
      (((subPartyMachine π κ).runFrom prog s₁.inner.sub >>= fun x =>
          pure (wrap₁ x.1.1, { outer := ρ.recordSnapshot κ x.1.2 s₁.inner.outer.corrupted
                                s₁.inner.outer.trace, sub := x.2 })) >>= fun x =>
          pure (wrap₂ x.1, (composeAdaptive ρ π).recordSnapshot κ x.2 s₁.corrupted s₁.trace)) >>=
          k₁' =
      (Equiv.prodAssoc _ _ _ <$> (adaptiveRouter mode π κ (C₀ κ)).runFrom
        (liftSubParty prog >>= fun x =>
          pure (wrap₂ (wrap₁ x.1), ρ.recordSnapshot κ x.2 rρ.corrupted rρ.trace)) rπ) >>= k₂' := by
    uc_norm
    refine runFrom_subParty_eq_liftSubParty π mode κ (C₀ κ) prog s₁.inner.sub rπ hS _ _ ?_
    intro ⟨out, sρ'⟩ sSub' rπ' hSub' hC₁ _
    uc_norm [Equiv.prodAssoc_apply]
    exact hcont' (wrap₂ (wrap₁ out)) _ _
      ⟨hO.recordSnapshot sρ' (fun j => ρ.view κ j sρ'), hSub', hcO, hC₁.trans hcS⟩
  rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | (q | q)) <;>
    dsimp only [M₁, M₂, adaptiveRouter, Machine.comp, absorbAdaptiveMachine, StateT.run]
  · by_cases hi : i ∈ s₁.corrupted <;> simp only [hi, hcorO ▸ hi, ↓reduceIte]
    · uc_norm
      exact hcont none s₁ (rρ, rπ) ⟨hO, hS, hcO, hcS⟩
    · dsimp only [composeAdaptive, StateT.run]
      rw [hO.1]
      exact houter k₁ k₂ hcont _ id id
  · uc_norm [← hcorO, Equiv.prodAssoc_apply]
    exact hcont s₁.corrupted s₁ (rρ, rπ) ⟨hO, hS, hcO, hcS⟩
  · by_cases hi : i ∈ s₁.corrupted <;> simp only [hi, hcorO ▸ hi, ↓reduceIte]
    · dsimp only [composeAdaptive, StateT.run]
      rw [hO.1]
      exact houter k₁ k₂ hcont _ id AdaptiveNetR.party
    · uc_norm
      exact hcont (.party none) s₁ (rρ, rπ) ⟨hO, hS, hcO, hcS⟩
  · by_cases hi : i ∈ s₁.corrupted
    · cases mode <;>
        (uc_norm [hi, hcorO ▸ hi, hcorEq ▸ hcorO ▸ hi, ↓reduceIte, corruptHybridState,
           adaptiveRouter, StateT.run, Equiv.prodAssoc_apply]
         erw [corruptionReport_composeAdaptive_eq ρ π κ i s₁ hO hS]
         exact hcont _ s₁ (rρ, rπ) ⟨hO, hS, hcO, hcS⟩)
    · cases mode
      · uc_norm [hi, hcorO ▸ hi, ↓reduceIte]
        exact hcont (.corrupt none) s₁ (rρ, rπ) ⟨hO, hS, hcO, hcS⟩
      · uc_norm [hi, hcorO ▸ hi, hcorEq ▸ hcorO ▸ hi, hcO ▸ hi, hcS ▸ hcO ▸ hi, ↓reduceIte,
          adaptiveRouter, corruptHybridState, composeAdaptive, StateT.run, Equiv.prodAssoc_apply]
        have hO' := hO.onCorrupt (ρ.onCorrupt κ i) i
        have hS' := hS.onCorrupt (π.onCorrupt κ i) i
        erw [corruptionReport_composeAdaptive_eq ρ π κ i _ hO' hS']
        exact hcont _ _ _ ⟨hO', hS', by rw [hcO], by rw [hcS]⟩
  · dsimp only [composeAdaptive, StateT.run]
    rw [hO.1]
    exact houter k₁ k₂ hcont _ Sum.inl AdaptiveNetR.net
  · rcases q with ⟨j, subX⟩ | nq <;>
      uc_norm [composeAdaptive, routedToAdaptiveNetQ, adaptiveRouter, StateT.lift, StateT.run,
        Equiv.prodAssoc_apply]
    on_goal 1 =>
      by_cases hj : j ∈ s₁.inner.sub.corrupted <;>
        uc_norm [hj, hS.2.1 ▸ hj, ↓reduceIte, AdaptiveNetR.toRoutedNetR]
      on_goal 2 => exact hcont (.net (.inr (.inl none))) _ (rρ, rπ) ⟨hO, hS, hcO, hcS⟩
    all_goals
      rw [hS.1]
      refine bind_congr fun ⟨out, s'⟩ => ?_
      uc_norm [AdaptiveNetR.toRoutedNetR]
      exact hcont _ _ (rρ, _) ⟨hO, hS.recordSnapshot s' (fun j => π.view κ j s'), hcO, hcS⟩

/-! ### Execution regrouping: composed simulator and synchronization check -/

/-- Synchronization condition for `eval_adaptiveExec_compose_sim_of_corruptSync`: `S_D` starts with
`initial = C₀` and every activation preserves `adaptiveRouter mode φ`'s `corrupted` set (`C` on
`.party`/`.net`, and `if mode = .adaptive then insert i C else C` on `.corrupt i`) whenever
`C₀ κ ⊆ C`. -/
@[expose] def AdaptiveAdversary.CorruptSync (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    (φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂)
    (S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁)) : Prop :=
  S_D.initial = C₀ ∧
    ∀ (κ : ℕ) (q : AdaptiveNetQ n SubIn NQ₁) (sS : (S_D.machine κ).State)
      (rs : AdaptiveRouterState (φ.machine κ).State View₂ n),
      C₀ κ ⊆ rs.corrupted →
      ∀ x ∈ (closeEval ((adaptiveRouter mode φ κ (C₀ κ)).runFrom
        (liftAdaptiveNet (((S_D.machine κ).handle q).run sS)) rs)).support,
        x.2.corrupted =
          match q with
          | .corrupt i => if mode = .adaptive then insert i rs.corrupted else rs.corrupted
          | _ => rs.corrupted

private structure AbsorbCheckState (Sρ Viewρ : Type) (n : ℕ) : Type where
  outer : AdaptiveRouterState Sρ Viewρ n
  desynced : Bool

private def checkOuterStep {α' γ' : Type}
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ) (κ : ℕ)
    (prog : ProbOracleComp (partySpec n SubIn SubOut) (α' × (ρ.machine κ).State))
    (wrap : α' → γ') (s : AbsorbCheckState (ρ.machine κ).State Viewρ n) :
    ProbOracleComp
      (adaptiveExecSpec n SubIn SubOut (AdaptiveNetQ n SubIn NQ) (AdaptiveNetR SubOut NR View₁))
      (γ' × AbsorbCheckState (ρ.machine κ).State Viewρ n) := do
  let (out, s') ← liftSubParty prog
  pure (wrap out,
    { outer := ρ.recordSnapshot κ s' s.outer.corrupted s.outer.trace, desynced := s.desynced })

open Classical in
private noncomputable def checkStatusStep {Sρ Res : Type}
    (q : AdaptiveNetQ n SubIn NQ) (desynced : Bool)
    (outer : AdaptiveRouterState Sρ Viewρ n)
    (wrap : AdaptiveNetR SubOut NR View₁ → Res) :
    ProbOracleComp
      (adaptiveExecSpec n SubIn SubOut (AdaptiveNetQ n SubIn NQ) (AdaptiveNetR SubOut NR View₁))
      (Res × AbsorbCheckState Sρ Viewρ n) := do
  let r ← ProbOracleComp.query
    (spec := adaptiveExecSpec n SubIn SubOut (AdaptiveNetQ n SubIn NQ)
      (AdaptiveNetR SubOut NR View₁))
    (.inr q)
  let st : Finset (Fin n) ← ProbOracleComp.query
    (spec := adaptiveExecSpec n SubIn SubOut (AdaptiveNetQ n SubIn NQ)
      (AdaptiveNetR SubOut NR View₁))
    (.inl .status)
  pure (wrap r, { outer := outer, desynced := desynced || decide (st ≠ outer.corrupted) })

open Classical in
private noncomputable def absorbAdaptiveCheckMachine (mode : CorruptionMode) (C₀ : Finset (Fin n))
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ) (κ : ℕ) :
    Machine
      (adaptiveExecSpec n SubIn SubOut (AdaptiveNetQ n SubIn NQ) (AdaptiveNetR SubOut NR View₁))
      (adaptiveExecSpec n In Out (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
        (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₁))) where
  State := AbsorbCheckState (ρ.machine κ).State Viewρ n
  init := do
    let s₀ ← (ρ.machine κ).init
    return { outer := hybridRouterInit ρ κ C₀ s₀, desynced := false }
  handle
    | .inl (.party i x) => fun s =>
        if i ∈ s.outer.corrupted then pure (none, s)
        else checkOuterStep ρ κ (((ρ.machine κ).handle (.inl (i, x))).run s.outer.inner) id s
    | .inl .status => fun s => pure (s.outer.corrupted, s)
    | .inr (.party i x) => fun s =>
        if i ∈ s.outer.corrupted then
          checkOuterStep ρ κ (((ρ.machine κ).handle (.inl (i, x))).run s.outer.inner)
            AdaptiveNetR.party s
        else pure (.party none, s)
    | .inr (.net (.inl q)) => fun s =>
        checkOuterStep ρ κ (((ρ.machine κ).handle (.inr q)).run s.outer.inner)
          (fun r => .net (.inl r)) s
    | .inr (.net (.inr q)) => fun s =>
        checkStatusStep (routedToAdaptiveNetQ q) s.desynced s.outer
          (fun r => .net (.inr (AdaptiveNetR.toRoutedNetR r)))
    | .inr (.corrupt i) => fun s =>
        if mode = .static ∧ i ∉ s.outer.corrupted then pure (.corrupt none, s)
        else
          let s' := corruptHybridState ρ κ i s.outer
          checkStatusStep (.corrupt i) s.desynced s'
            (fun rep => .corrupt (combineHybridCorruptRep (ρ.corruptionReport κ i s') rep))

open Classical in
private noncomputable def absorbAdaptiveHybridCheck (mode : CorruptionMode)
    (C₀ : ℕ → Finset (Fin n))
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (Z : AdaptiveEnvironment n In Out
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₁)))
    (target : Bool) :
    AdaptiveEnvironment n SubIn SubOut (AdaptiveNetQ n SubIn NQ)
      (AdaptiveNetR SubOut NR View₁) :=
  fun κ z => do
    let st₀ ← ProbOracleComp.query
      (spec := adaptiveExecSpec n SubIn SubOut (AdaptiveNetQ n SubIn NQ)
        (AdaptiveNetR SubOut NR View₁))
      (.inl .status)
    if st₀ ≠ C₀ κ then
      pure false
    else do
      let sInit ← ProbOracleComp.sample (absorbAdaptiveCheckMachine mode (C₀ κ) ρ κ).init
      let res ← (absorbAdaptiveCheckMachine mode (C₀ κ) ρ κ).runFrom (Z κ z) sInit
      pure (!res.2.desynced && (res.1 == target))

open Classical in
/-- Against a machine reporting the corruption set `C₀ κ`, the status-checked absorbed environment
passes its check, samples `ρ`'s initial state, and runs `Z` against `ρ` absorbed in front of the
machine. -/
private theorem runFrom_absorbAdaptiveHybridCheck (mode : CorruptionMode)
    (C₀ : ℕ → Finset (Fin n))
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (Z : AdaptiveEnvironment n In Out
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₁)))
    (target : Bool) (κ : ℕ) (z : List Bool)
    (P : Machine OracleSpec.empty (adaptiveExecSpec n SubIn SubOut (AdaptiveNetQ n SubIn NQ)
      (AdaptiveNetR SubOut NR View₁)))
    (s : P.State) (hstatus : (P.handle (.inl .status)).run s = pure (C₀ κ, s)) :
    Prod.fst <$> P.runFrom (absorbAdaptiveHybridCheck mode C₀ ρ Z target κ z) s =
      ProbOracleComp.sample (ρ.machine κ).init >>= fun sρ =>
        ((absorbAdaptiveCheckMachine mode (C₀ κ) ρ κ).comp P).runFrom (Z κ z)
          ({ outer := hybridRouterInit ρ κ (C₀ κ) sρ, desynced := false }, s) >>= fun x =>
          pure (!x.2.1.desynced && (x.1 == target)) := by
  dsimp only [absorbAdaptiveHybridCheck]
  uc_norm
  erw [hstatus]
  uc_norm
  rw [ite_eq_right (not_not.mpr rfl)]
  conv_lhs => tactic => uc_norm [absorbAdaptiveCheckMachine]
  refine bind_congr fun sρ => ?_
  conv_rhs => erw [Machine.runFrom_comp]
  uc_norm [absorbAdaptiveCheckMachine, Equiv.prodAssoc_apply]

private theorem isBounded_absorbAdaptiveCheckMachine (mode : CorruptionMode) (C₀ : Finset (Fin n))
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ) {κ t : ℕ}
    (hρ : (ρ.machine κ).IsBounded t) :
    (absorbAdaptiveCheckMachine (NQ := NQ) (NR := NR) (View₁ := View₁) mode C₀ ρ κ).IsBounded
      (t + 2) := by
  refine ⟨(hρ.1.bind fun _ => .pure _ 0).mono (by omega), fun q s => ?_⟩
  have houter {α' γ' : Type} (prog : ProbOracleComp (partySpec n SubIn SubOut)
      (α' × (ρ.machine κ).State)) (hp : prog.IsQueryBounded t) (wrap : α' → γ') :
      (checkOuterStep (NQ := NQ) (NR := NR) (View₁ := View₁) ρ κ prog wrap s).IsQueryBounded
        (t + 2) :=
    ((isQueryBounded_liftSubParty hp).bind fun _ => .pure _ 0).mono (by omega)
  have hcheck {Res : Type} (qSub : AdaptiveNetQ n SubIn NQ)
      (outer : AdaptiveRouterState (ρ.machine κ).State Viewρ n)
      (wrap : AdaptiveNetR SubOut NR View₁ → Res) :
      (checkStatusStep (SubOut := SubOut) (NR := NR) (View₁ := View₁) qSub s.desynced outer
        wrap).IsQueryBounded (t + 2) :=
    ((OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by omega)
  rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | (q | q)) <;>
    dsimp only [absorbAdaptiveCheckMachine, StateT.run]
  · split_ifs
    · exact .pure _ _
    · exact houter _ (hρ.2 (.inl (i, x)) s.outer.inner) id
  · exact .pure _ _
  · split_ifs
    · exact houter _ (hρ.2 (.inl (i, x)) s.outer.inner) AdaptiveNetR.party
    · exact .pure _ _
  · split_ifs
    · exact .pure _ _
    · exact hcheck (.corrupt i) _ _
  · exact houter _ (hρ.2 (.inr q) s.outer.inner) _
  · exact hcheck (routedToAdaptiveNetQ q) _ _

open Classical in
private theorem absorbAdaptiveHybridCheck_isQueryBounded_at (mode : CorruptionMode)
    (C₀ : ℕ → Finset (Fin n))
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {Z : AdaptiveEnvironment n In Out
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₁))}
    {qρ qZ κ : ℕ} {z : List Bool}
    (hρ : (ρ.machine κ).IsBounded qρ) (hZ : OracleComp.IsQueryBounded (Z κ z) qZ)
    (target : Bool) :
    OracleComp.IsQueryBounded (absorbAdaptiveHybridCheck mode C₀ ρ Z target κ z)
      (qρ + 1 + qZ * (qρ + 3)) := by
  have hM := isBounded_absorbAdaptiveCheckMachine (NQ := NQ) (NR := NR) (View₁ := View₁)
    mode (C₀ κ) ρ hρ
  have hInit : (absorbAdaptiveCheckMachine (NQ := NQ) (NR := NR) (View₁ := View₁) mode (C₀ κ)
      ρ κ).init.IsQueryBounded qρ := hρ.1.bind fun _ => .pure _ 0
  dsimp only [absorbAdaptiveHybridCheck, ProbOracleComp.query]
  refine ((OracleComp.IsCostBounded.query _).bind
    (m := qρ + qZ * (qρ + 3)) fun st₀ => ?_).mono (by omega)
  split_ifs
  · exact (OracleComp.IsCostBounded.pure false 0).mono (by omega)
  · exact ((Machine.isQueryBounded_sample hInit).bind fun sInit =>
      (Machine.isQueryBounded_runFrom hM hZ sInit).bind fun res =>
        .pure (!res.2.desynced && (res.1 == target)) 0).mono
      (by simp only [add_assoc, Nat.reduceAdd]; omega)

open Classical in
private theorem absorbAdaptiveHybridCheck_polyBounded (mode : CorruptionMode)
    (C₀ : ℕ → Finset (Fin n))
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {Z : AdaptiveEnvironment n In Out
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₁))}
    {pρ pZ : Polynomial ℕ} (hρ : ρ.PolyBounded pρ) (hZ : Z.PolyBounded pZ) (target : Bool) :
    (absorbAdaptiveHybridCheck mode C₀ ρ Z target).PolyBounded
      (absorbAdaptiveCheckPoly pZ pρ) := fun κ z => by
  rw [eval_absorbAdaptiveCheckPoly]
  exact absorbAdaptiveHybridCheck_isQueryBounded_at mode C₀ (hρ κ) (hZ κ z) target

open Classical in
private theorem query_status_polyBounded (pZ pρ : Polynomial ℕ) {AdvQ AdvR : Type}
    (C₀ : ℕ → Finset (Fin n)) :
    AdaptiveEnvironment.PolyBounded
      (fun (κ : ℕ) (_ : List Bool) =>
        ProbOracleComp.query
          (spec := adaptiveExecSpec n SubIn SubOut AdvQ AdvR) (.inl .status) >>= fun C =>
          pure (decide (C = C₀ κ)))
      (absorbAdaptiveCheckPoly pZ pρ) := fun κ _ => by
  rw [eval_absorbAdaptiveCheckPoly]
  exact ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by omega)

private theorem runFrom_liftAdaptiveAdversary_liftSubParty
    {SubIn SubOut AdvQ₁ AdvR₁ Q₂ R₂ γ : Type}
    (M : Machine (netSpec Q₂ R₂) (netSpec AdvQ₁ AdvR₁))
    (prog : ProbOracleComp (partySpec n SubIn SubOut) γ) (s : M.State) :
    (liftAdaptiveAdversary (n := n) (In := SubIn) (Out := SubOut) M).runFrom
        (liftSubParty prog) s =
      (fun a => (a, s)) <$> liftSubParty prog := by
  refine Machine.runFrom_interpret_of_forward (liftAdaptiveAdversary M) _ _ (fun q s => ?_) prog s
  cases q with
  | inl k =>
    rw [Machine.runFrom_call]
    exact (StateT.run_lift _ s).trans (bind_pure_comp _ _)
  | inr p =>
    exact (Machine.runFrom_query _ _ s).trans ((StateT.run_lift _ s).trans (bind_pure_comp _ _))

private theorem liftAdaptiveAdversary_handle_inl {In Out Q R AdvQ AdvR : Type}
    (A : Machine (netSpec Q R) (netSpec AdvQ AdvR))
    (p : AdaptivePartyQ n In) (s : A.State) :
    ((liftAdaptiveAdversary (n := n) (In := In) (Out := Out) A).handle (.inl p)).run s =
      (fun a => (a, s)) <$>
        ProbOracleComp.query (spec := adaptivePartySpec n In Out ⊕ₒ netSpec Q R) (Sum.inl p) :=
  (StateT.run_lift _ s).trans (bind_pure_comp _ _)

private theorem liftAdaptiveAdversary_handle_inr {In Out Q R AdvQ AdvR : Type}
    (A : Machine (netSpec Q R) (netSpec AdvQ AdvR)) (q : AdvQ) (s : A.State) :
    ((liftAdaptiveAdversary (n := n) (In := In) (Out := Out) A).handle (.inr q)).run s =
      liftAdaptiveNet ((A.handle q).run s) := rfl

private theorem machine_comp_handle_run {ιI ιJ ιE : Type}
    {I : ιI → Type} {J : ιJ → Type} {E : ιE → Type}
    (A : Machine J E) (P : Machine I J) (q : ιE) (s : A.State × P.State) :
    ((A.comp P).handle q).run s =
      Equiv.prodAssoc (E q) A.State P.State <$> P.runFrom ((A.handle q).run s.1) s.2 := rfl

private theorem closeEval_runLiftSubParty_le {γ : Type}
    (mode : CorruptionMode) (φ : AdaptiveProtocol n SubIn SubOut NQ NR View₂) (κ : ℕ)
    (C₀ : Finset (Fin n)) (prog : ProbOracleComp (partySpec n SubIn SubOut) γ)
    (rφ rSub : AdaptiveRouterState (φ.machine κ).State View₂ n)
    (hR : RouterStateRel φ.memory rφ rSub)
    (f g : γ × AdaptiveRouterState (φ.machine κ).State View₂ n → ProbOracleComp OracleSpec.empty β)
    (y : β)
    (hfg : ∀ a rφ' rSub', RouterStateRel φ.memory rφ' rSub' →
      rφ'.corrupted = rφ.corrupted → rSub'.corrupted = rSub.corrupted →
      closeEval (f (a, rφ')) y ≤ closeEval (g (a, rSub')) y) :
    closeEval ((adaptiveRouter mode φ κ C₀).runFrom
        (liftSubParty (AdvQ := AdaptiveNetQ n SubIn NQ) (AdvR := AdaptiveNetR SubOut NR View₂)
          prog) rφ >>= f) y ≤
      closeEval ((subPartyMachine φ κ).runFrom prog rSub >>= g) y := by
  induction prog using OracleComp.induction generalizing rφ rSub with
  | pure a =>
    erw [liftSubParty, OracleComp.interpret_pure, Machine.runFrom_pure, Machine.runFrom_pure,
      pure_bind, pure_bind]
    exact hfg a rφ rSub hR rfl rfl
  | query_bind q _ ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    rcases q with k | ⟨j, subX⟩
    · erw [liftSubParty, OracleComp.interpret_bind, OracleComp.interpret_query,
        Machine.runFrom_bind, Machine.runFrom_bind, runFrom_query_sample, runFrom_query_sample,
        bind_map_left, bind_map_left, bind_assoc, bind_assoc]
      exact closeEval_bind_le _ _ _ y fun k' => ih k' rφ rSub hR hfg
    · erw [liftSubParty, OracleComp.interpret_bind, OracleComp.interpret_query,
        Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_query]
      dsimp only [adaptiveRouter, subPartyMachine, StateT.run]
      by_cases hj : j ∈ rφ.corrupted
      · simp only [hj, hR.2.1 ▸ hj, ↓reduceIte]
        erw [pure_bind, pure_bind]
        exact ih none rφ rSub hR hfg
      · simp only [hj, hR.2.1 ▸ hj, ↓reduceIte]
        erw [hR.1]
        repeat erw [bind_assoc]
        refine closeEval_bind_le _ _ _ y fun ⟨out, s'⟩ => ?_
        erw [pure_bind, pure_bind]
        exact ih out _ _ (hR.recordSnapshot s' (fun j => φ.view κ j s')) hfg

private theorem closeEval_bind_congr_of_mem_support {α β : Type}
    (p : ProbOracleComp OracleSpec.empty α)
    (f g : α → ProbOracleComp OracleSpec.empty β) (y : β)
    (h : ∀ a ∈ (closeEval p).support, closeEval (f a) y = closeEval (g a) y) :
    closeEval (p >>= f) y = closeEval (p >>= g) y := by
  rw [closeEval_bind, closeEval_bind, PMF.bind_apply, PMF.bind_apply]
  exact Probability.PMF.tsum_mul_congr_support (closeEval p) h

private theorem closeEval_runFrom_eq_intertwine {ιE α β : Type} {E : ιE → Type}
    (M₁ M₂ : Machine OracleSpec.empty E) (R : M₁.State → M₂.State → Prop)
    (prog : ProbOracleComp E α) (s₁ : M₁.State) (s₂ : M₂.State) (hR : R s₁ s₂)
    (f : α × M₁.State → ProbOracleComp OracleSpec.empty β)
    (g : α × M₂.State → ProbOracleComp OracleSpec.empty β) (y : β)
    (hfg : ∀ a s₁' s₂', R s₁' s₂' → closeEval (f (a, s₁')) y = closeEval (g (a, s₂')) y)
    (hstep : ∀ (q : ιE) (s₁' : M₁.State) (s₂' : M₂.State)
      (k₁ : E q × M₁.State → ProbOracleComp OracleSpec.empty β)
      (k₂ : E q × M₂.State → ProbOracleComp OracleSpec.empty β),
      R s₁' s₂' →
      (∀ r s₁'' s₂'', R s₁'' s₂'' → closeEval (k₁ (r, s₁'')) y = closeEval (k₂ (r, s₂'')) y) →
      closeEval ((M₁.handle q).run s₁' >>= k₁) y = closeEval ((M₂.handle q).run s₂' >>= k₂) y) :
    closeEval (M₁.runFrom prog s₁ >>= f) y = closeEval (M₂.runFrom prog s₂ >>= g) y := by
  induction prog using OracleComp.induction generalizing s₁ s₂ with
  | pure a => exact hfg a s₁ s₂ hR
  | query_bind q _ ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, Machine.runFrom_bind, bind_assoc]
    rcases q with k | q
    · erw [runFrom_query_sample M₁ k s₁, runFrom_query_sample M₂ k s₂,
        bind_map_left, bind_map_left]
      rw [closeEval_bind, closeEval_bind, PMF.bind_apply, PMF.bind_apply]
      exact tsum_congr fun a => congrArg _ (ih a s₁ s₂ hR)
    · erw [Machine.runFrom_query, Machine.runFrom_query]
      exact hstep q s₁ s₂ _ _ hR fun r s₁'' s₂'' hR' => ih r s₁'' s₂'' hR'

private theorem corrupted_of_mem_support_adaptiveRouter_handle {View : Type}
    (mode : CorruptionMode) (P : AdaptiveProtocol n In Out NetQ NetR View) (κ : ℕ)
    (C₀ : Finset (Fin n)) (q : AdaptivePartyQ n In ⊕ AdaptiveNetQ n In NetQ)
    (rs : AdaptiveRouterState (P.machine κ).State View n)
    {y : adaptiveProtocolSpec n In Out NetQ NetR View q ×
      AdaptiveRouterState (P.machine κ).State View n}
    (hy : y ∈ (closeEval (((adaptiveRouter mode P κ C₀).handle q).run rs)).support) :
    y.2.corrupted =
      (fun q' : AdaptivePartyQ n In ⊕ AdaptiveNetQ n In NetQ =>
        match q' with
        | .inr (.corrupt i) => if mode = .adaptive then insert i rs.corrupted else rs.corrupted
        | _ => rs.corrupted) q := by
  rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | nq) <;>
    dsimp only [adaptiveRouter, StateT.run] at hy
  · split_ifs at hy
    · exact congrArg (fun p => p.2.corrupted) (mem_support_closeEval_pure.mp hy)
    · rcases mem_support_closeEval_bind.mp hy with ⟨_, _, hy'⟩
      exact congrArg (fun p => p.2.corrupted) (mem_support_closeEval_pure.mp hy')
  · exact congrArg (fun p => p.2.corrupted) (mem_support_closeEval_pure.mp hy)
  · split_ifs at hy
    · rcases mem_support_closeEval_bind.mp hy with ⟨_, _, hy'⟩
      exact congrArg (fun p => p.2.corrupted) (mem_support_closeEval_pure.mp hy')
    · exact congrArg (fun p => p.2.corrupted) (mem_support_closeEval_pure.mp hy)
  · cases mode <;> split_ifs at hy with hi <;>
      simpa [hi, Finset.insert_eq_of_mem] using
        congrArg (fun p => p.2.corrupted) (mem_support_closeEval_pure.mp hy)
  · rcases mem_support_closeEval_bind.mp hy with ⟨_, _, hy'⟩
    exact congrArg (fun p => p.2.corrupted) (mem_support_closeEval_pure.mp hy')

private theorem corrupted_eq_of_mem_support_adaptiveRouter_liftSubParty {γ : Type}
    (mode : CorruptionMode) (φ : AdaptiveProtocol n SubIn SubOut NQ NR View₂) (κ : ℕ)
    (C₀ : Finset (Fin n)) (prog : ProbOracleComp (partySpec n SubIn SubOut) γ)
    (rφ : AdaptiveRouterState (φ.machine κ).State View₂ n)
    {x : γ × AdaptiveRouterState (φ.machine κ).State View₂ n}
    (hx : x ∈ (closeEval ((adaptiveRouter mode φ κ C₀).runFrom
      (liftSubParty (AdvQ := AdaptiveNetQ n SubIn NQ) (AdvR := AdaptiveNetR SubOut NR View₂)
        prog) rφ)).support) :
    x.2.corrupted = rφ.corrupted := by
  have hinv : OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) fun q => match q with | .inl (.party _ _) => True | _ => False)
      (liftSubParty (AdvQ := AdaptiveNetQ n SubIn NQ) (AdvR := AdaptiveNetR SubOut NR View₂)
        prog) := by
    clear hx
    induction prog using OracleComp.induction with
    | pure _ => exact .pure _
    | query_bind q _ ih =>
      simp only [PFunctor.FreeM.bind_eq_bind]
      erw [liftSubParty, OracleComp.interpret_bind, OracleComp.interpret_query]
      cases q <;> exact .bind (.query trivial) ih
  exact mem_support_closeEval_runFrom_invariant (adaptiveRouter mode φ κ C₀)
    (fun q => match q with | .inl (.party _ _) => True | _ => False)
    (fun r₁ r₂ => r₂.corrupted = r₁.corrupted) (fun _ => rfl) (fun h₁ h₂ => h₂.trans h₁)
    _ hinv rφ hx fun q r₁ y hq hy => by
      rcases q with (⟨_, _⟩ | _) | _
      · exact corrupted_of_mem_support_adaptiveRouter_handle mode φ κ C₀ _ r₁ hy
      · exact False.elim hq
      · exact False.elim hq

/-- The adaptive dummy adversary always satisfies `CorruptSync` against any `φ` in either
corruption mode. -/
theorem corruptSync_adaptiveDummyAdversary (mode : CorruptionMode)
    (C₀ : ℕ → Finset (Fin n)) (φ : AdaptiveProtocol n SubIn SubOut NQ NR View₁) :
    (adaptiveDummyAdversary C₀ NQ NR :
      AdaptiveAdversary n SubIn SubOut NQ NR View₁
        (AdaptiveNetQ n SubIn NQ) (AdaptiveNetR SubOut NR View₁)).CorruptSync mode C₀ φ := by
  refine ⟨rfl, fun κ q sS rφ _ x hx => ?_⟩
  uc_norm [adaptiveDummyAdversary, Machine.id, liftAdaptiveNet] at hx
  rcases (PMF.mem_support_map_iff _ _ _).mp hx with ⟨⟨_, r1⟩, hr1, rfl⟩
  have hcor := corrupted_of_mem_support_adaptiveRouter_handle mode φ κ (C₀ κ) (.inr q) rφ hr1
  cases q <;> exact hcor

/-- In `.static` corruption mode, `S.CorruptSync .static C₀ φ` holds iff `S.initial = C₀`, since
static `adaptiveRouter` steps never alter `corrupted`. -/
theorem corruptSync_static_iff (C₀ : ℕ → Finset (Fin n))
    (φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂)
    (S : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁)) :
    S.CorruptSync .static C₀ φ ↔ S.initial = C₀ := by
  refine ⟨fun h => h.1, fun hInit => ⟨hInit, fun κ q _ rφ _ x hx => ?_⟩⟩
  have hcor : x.2.corrupted = rφ.corrupted := by
    refine mem_support_closeEval_runFrom_invariant
      (adaptiveRouter .static φ κ (C₀ κ)) (fun _ => True)
      (fun r₁ r₂ => r₂.corrupted = r₁.corrupted) (fun _ => rfl) (fun h₁ h₂ => h₂.trans h₁)
      _ ?_ rφ hx fun q' r₁ y _ hy => ?_
    · exact OracleComp.QueriesSatisfy.of_forall (fun q' => by cases q' <;> trivial) _
    · have hstep := corrupted_of_mem_support_adaptiveRouter_handle .static φ κ (C₀ κ) q' r₁ hy
      rcases q' with _ | (_ | _ | _) <;> exact hstep
  cases q with
  | corrupt _ => simp [hcor]
  | party _ _ => exact hcor
  | net _ => exact hcor

/-- Running `checkOuterStep` against `adaptiveExecMachine` bypasses the adversary and runs the
lifted subroutine-party calls directly against `adaptiveRouter`. -/
private theorem runFrom_adaptiveExecMachine_checkOuterStep {α' γ' : Type}
    (mode : CorruptionMode) (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂)
    (S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁))
    (κ : ℕ) (prog : ProbOracleComp (partySpec n SubIn SubOut) (α' × (ρ.machine κ).State))
    (wrap : α' → γ') (s : AbsorbCheckState (ρ.machine κ).State Viewρ n)
    (sS : (S_D.machine κ).State) (rφ : AdaptiveRouterState (φ.machine κ).State View₂ n) :
    Equiv.prodAssoc _ _ _ <$> (adaptiveExecMachine mode φ S_D κ).runFrom
        (checkOuterStep ρ κ prog wrap s) (sS, rφ) =
      (adaptiveRouter mode φ κ (S_D.initial κ)).runFrom (liftSubParty prog) rφ >>= fun x =>
        pure (wrap x.1.1,
          { outer := ρ.recordSnapshot κ x.1.2 s.outer.corrupted s.outer.trace
            desynced := s.desynced }, sS, x.2) := by
  dsimp only [checkOuterStep, adaptiveExecMachine]
  erw [Machine.runFrom_bind, Machine.runFrom_comp, runFrom_liftAdaptiveAdversary_liftSubParty]
  uc_norm [Equiv.prodAssoc_apply]

open Classical in
/-- An adversary query that the absorbed environment forwards, against the same query followed by
`checkStatusStep`: the two runs compare through the adversary's reply and the states it reaches,
with the status answered by the router's corruption set. -/
private theorem closeEval_forward_eq_checkStatusStep {Sρ γ : Type} (mode : CorruptionMode)
    (φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂)
    (S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁))
    (κ : ℕ) (q : AdaptiveNetQ n SubIn NQ₁) (sS : (S_D.machine κ).State)
    (rφ : AdaptiveRouterState (φ.machine κ).State View₂ n)
    (rρ' : AdaptiveRouterState Sρ Viewρ n)
    (wrap : AdaptiveNetR SubOut NR₁ View₁ → γ)
    (k₁ : γ × AdaptiveRouterState Sρ Viewρ n × (adaptiveExecMachine mode φ S_D κ).State →
      ProbOracleComp OracleSpec.empty β)
    (k₂ : γ × AbsorbCheckState Sρ Viewρ n × (adaptiveExecMachine mode φ S_D κ).State →
      ProbOracleComp OracleSpec.empty β)
    (y : β)
    (h : ∀ rSub sS' rφ', ((rSub, sS'), rφ') ∈ (closeEval
        ((adaptiveRouter mode φ κ (S_D.initial κ)).runFrom
          (liftAdaptiveNet (((S_D.machine κ).handle q).run sS)) rφ)).support →
      closeEval (k₁ (wrap rSub, rρ', sS', rφ')) y =
        closeEval (k₂ (wrap rSub,
          { outer := rρ', desynced := decide (rφ'.corrupted ≠ rρ'.corrupted) }, sS', rφ')) y) :
    closeEval (Equiv.prodAssoc _ _ _ <$> (adaptiveExecMachine mode φ S_D κ).runFrom
        (ProbOracleComp.query (spec := adaptiveExecSpec n SubIn SubOut (AdaptiveNetQ n SubIn NQ₁)
          (AdaptiveNetR SubOut NR₁ View₁)) (.inr q) >>= fun r => pure (wrap r, rρ'))
        (sS, rφ) >>= k₁) y =
      closeEval (Equiv.prodAssoc _ _ _ <$> (adaptiveExecMachine mode φ S_D κ).runFrom
        (checkStatusStep q false rρ' wrap) (sS, rφ) >>= k₂) y := by
  uc_norm [adaptiveExecMachine, checkStatusStep, Machine.comp, StateT.run, liftAdaptiveAdversary,
    Machine.liftRight]
  rw [PMF.bind_apply, PMF.bind_apply]
  refine Probability.PMF.tsum_mul_congr_support _ fun ⟨⟨rSub, sS'⟩, rφ'⟩ hmem => ?_
  uc_norm [Equiv.prodAssoc_apply, StateT.lift, adaptiveRouter, StateT.run, Bool.false_or]
  exact h rSub sS' rφ' hmem

open Classical in
private theorem eval_absorbAdaptiveHybrid_eq_check (mode : CorruptionMode)
    (C₀ : ℕ → Finset (Fin n))
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂)
    (S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁))
    (hSync : S_D.CorruptSync mode C₀ φ)
    (Z : AdaptiveEnvironment n In Out
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) (AdaptiveHybridView Viewρ View₁)))
    (target : Bool) (κ : ℕ) (z : List Bool) :
    (adaptiveExec mode φ S_D (absorbAdaptiveHybrid mode C₀ ρ Z) κ z).eval target =
      (adaptiveExec mode φ S_D (absorbAdaptiveHybridCheck mode C₀ ρ Z target) κ z).eval true := by
  have hinit : S_D.initial κ = C₀ κ := congrFun hSync.1 κ
  dsimp only [adaptiveExec, Machine.run]
  change closeEval _ target = closeEval _ true
  rw [closeEval_apply_eq_beq _ target, adaptiveExecMachine_link, adaptiveExecMachine_link, hinit]
  simp only [bind_assoc, bind_map_left]
  refine closeEval_bind_congr_of_mem_support _ _ _ _ fun sφ₀ _ =>
    closeEval_bind_congr_of_mem_support _ _ _ _ fun sS₀ _ => ?_
  erw [runFrom_absorbAdaptiveHybridCheck mode C₀ ρ Z target κ z _ _
      (adaptiveExecMachine_handle_inl_status mode φ S_D κ sS₀ (routerInit φ κ (C₀ κ) sφ₀)),
    absorbAdaptiveHybrid, runFrom_link]
  dsimp only [absorbAdaptiveMachine]
  simp only [ProbOracleComp.sample_bind, bind_assoc]
  refine closeEval_bind_congr_of_mem_support _ _ _ _ fun sρ₀ _ => ?_
  erw [ProbOracleComp.sample_pure, pure_bind, bind_map_left]
  let M₁ := (absorbAdaptiveMachine (NQ := NQ₁) (NR := NR₁) (View₁ := View₁)
    mode (C₀ κ) ρ κ).comp (adaptiveExecMachine mode φ S_D κ)
  let M₂ := (absorbAdaptiveCheckMachine (NQ := NQ₁) (NR := NR₁) (View₁ := View₁)
    mode (C₀ κ) ρ κ).comp (adaptiveExecMachine mode φ S_D κ)
  let R : M₁.State → M₂.State → Prop := fun s₁ s₂ =>
    s₁.1 = s₂.1.outer ∧ s₂.1.desynced = false ∧ s₁.2 = s₂.2 ∧
    s₁.2.2.corrupted = s₁.1.corrupted ∧ C₀ κ ⊆ s₁.2.2.corrupted
  refine closeEval_runFrom_eq_intertwine M₁ M₂ R (Z κ z)
    _ _ ⟨rfl, rfl, rfl, rfl, Finset.Subset.rfl⟩
    (fun x => pure (x.1 == target)) (fun x => pure (!x.2.1.desynced && (x.1 == target))) true
    (fun a s₁ s₂ hR => by simp [hR.2.1]) ?_
  rintro q ⟨rρ₁, ⟨sS₁, rφ₁⟩⟩ ⟨⟨rρ₂, des₂⟩, ⟨sS₂, rφ₂⟩⟩ k₁ k₂ ⟨rfl, rfl, hs, hc, hsub⟩ hcont
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
  dsimp only [M₁, M₂] at hc hsub ⊢
  erw [machine_comp_handle_run, machine_comp_handle_run]
  have houter {α' γ' : Type} (k₁' : γ' × M₁.State → _) (k₂' : γ' × M₂.State → _)
      (hcont' : ∀ r s₁'' s₂'', R s₁'' s₂'' →
        closeEval (k₁' (r, s₁'')) true = closeEval (k₂' (r, s₂'')) true)
      (prog : ProbOracleComp (partySpec n SubIn SubOut) (α' × (ρ.machine κ).State))
      (wrap : α' → γ') :
      closeEval (Equiv.prodAssoc _ _ _ <$> (adaptiveExecMachine mode φ S_D κ).runFrom
        (liftSubParty prog >>= fun x =>
          pure (wrap x.1, ρ.recordSnapshot κ x.2 rρ₁.corrupted rρ₁.trace)) (sS₁, rφ₁) >>= k₁')
        true =
      closeEval (Equiv.prodAssoc _ _ _ <$> (adaptiveExecMachine mode φ S_D κ).runFrom
        (checkOuterStep ρ κ prog wrap { outer := rρ₁, desynced := false }) (sS₁, rφ₁) >>= k₂')
        true := by
    conv_lhs =>
      erw [Machine.runFrom_bind, map_bind, bind_assoc, Machine.runFrom_comp, bind_map_left,
        runFrom_liftAdaptiveAdversary_liftSubParty, Machine.runFrom_map, bind_map_left]
    conv_rhs => erw [runFrom_adaptiveExecMachine_checkOuterStep, bind_assoc]
    refine closeEval_bind_congr_of_mem_support _ _ _ true fun ⟨⟨out, s'⟩, rφ'⟩ hmem => ?_
    have hC := corrupted_eq_of_mem_support_adaptiveRouter_liftSubParty mode φ κ (S_D.initial κ)
      prog rφ₁ hmem
    uc_norm [Equiv.prodAssoc_apply]
    exact hcont' (wrap out) _ _ ⟨rfl, rfl, rfl, hC.trans hc, hC ▸ hsub⟩
  rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | (q | q)) <;>
    (conv_rhs => dsimp only [absorbAdaptiveCheckMachine, StateT.run])
  · conv_lhs => dsimp only [absorbAdaptiveMachine, StateT.run]
    by_cases hi : i ∈ rρ₁.corrupted <;> simp only [hi, ↓reduceIte]
    · uc_norm
      exact hcont none _ _ ⟨rfl, rfl, rfl, hc, hsub⟩
    · exact houter k₁ k₂ hcont _ id
  · uc_norm [absorbAdaptiveMachine, StateT.run]
    exact hcont rρ₁.corrupted _ _ ⟨rfl, rfl, rfl, hc, hsub⟩
  · conv_lhs => dsimp only [absorbAdaptiveMachine, StateT.run]
    by_cases hi : i ∈ rρ₁.corrupted <;> simp only [hi, ↓reduceIte]
    · exact houter k₁ k₂ hcont _ AdaptiveNetR.party
    · uc_norm
      exact hcont (.party none) _ _ ⟨rfl, rfl, rfl, hc, hsub⟩
  · erw [absorbAdaptiveMachine_handle_inr_corrupt]
    by_cases hstop : mode = .static ∧ i ∉ rρ₁.corrupted <;> simp only [hstop, ↓reduceIte]
    · uc_norm [Equiv.prodAssoc_apply, not_false_eq_true, and_self, ↓reduceIte]
      exact hcont (.corrupt none) _ _ ⟨rfl, rfl, rfl, hc, hsub⟩
    · refine closeEval_forward_eq_checkStatusStep mode φ S_D κ (.corrupt i) sS₁ rφ₁ _ _ k₁ k₂
        true fun rSub sS' rφ' hmem => ?_
      have hC_sync := hSync.2 κ (.corrupt i) sS₁ rφ₁ hsub _ (hinit ▸ hmem)
      cases mode
      · have hi : i ∈ rρ₁.corrupted := Classical.byContradiction fun h => hstop ⟨rfl, h⟩
        have hC : rφ'.corrupted = (corruptHybridState ρ κ i rρ₁).corrupted := by
          simpa [corruptHybridState, hi, hc] using hC_sync
        exact hcont _ _ _ ⟨rfl, by simp [hC], rfl, hC, hC_sync ▸ hsub⟩
      · have hC : rφ'.corrupted = (corruptHybridState ρ κ i rρ₁).corrupted :=
          hC_sync.trans (hc.symm ▸ (corrupted_corruptHybridState ρ κ i rρ₁).symm)
        exact hcont _ _ _ ⟨rfl, by simp [hC], rfl, hC,
          hsub.trans (hC_sync ▸ Finset.subset_insert _ _)⟩
  · conv_lhs => dsimp only [absorbAdaptiveMachine, StateT.run]
    exact houter k₁ k₂ hcont (((ρ.machine κ).handle (.inr q)).run rρ₁.inner)
      (fun r => .net (.inl r))
  · conv_lhs =>
      dsimp only [absorbAdaptiveMachine, StateT.run, StateT.lift]
      enter [1, 1, 1, 2, 2]
      erw [bind_map_left]
    refine closeEval_forward_eq_checkStatusStep mode φ S_D κ (routedToAdaptiveNetQ q) sS₁ rφ₁ _ _
      k₁ k₂ true fun rSub sS' rφ' hmem => ?_
    have hC : rφ'.corrupted = rφ₁.corrupted := by
      have h := hSync.2 κ (routedToAdaptiveNetQ q) sS₁ rφ₁ hsub _ (hinit ▸ hmem)
      cases q <;> simpa [routedToAdaptiveNetQ] using h
    exact hcont (.net (.inr (AdaptiveNetR.toRoutedNetR rSub))) _ _
      ⟨rfl, by simp [hC, hc], rfl, hC.trans hc, hC ▸ hsub⟩

open Classical in
private theorem eval_absorbAdaptiveHybridCheck_dummy (mode : CorruptionMode)
    (C₀ : ℕ → Finset (Fin n))
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (π : AdaptiveProtocol n SubIn SubOut NQ NR View₁)
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (Z : AdaptiveEnvironment n In Out
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₁)))
    (target : Bool) (κ : ℕ) (z : List Bool) :
    (adaptiveExec mode π (adaptiveDummyAdversary C₀ _ _)
        (absorbAdaptiveHybridCheck mode C₀ ρ Z target) κ z).eval true =
      (adaptiveExec mode (composeAdaptive ρ π) (adaptiveDummyAdversary C₀ _ _) Z κ z).eval
        target := by
  rw [adaptiveExec_compose_dummy mode C₀ ρ π hρ_view hπ_view Z κ z]
  exact (eval_absorbAdaptiveHybrid_eq_check mode C₀ ρ π (adaptiveDummyAdversary C₀ _ _)
    (corruptSync_adaptiveDummyAdversary mode C₀ π) Z target κ z).symm

private def simSubHandler (expectedC : Finset (Fin n)) :
    (q : AdaptiveNetQ n SubIn NQ₂) →
      ProbOracleComp
        (adaptiveProtocolSpec n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₂)
          (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂))
        (AdaptiveNetR SubOut NR₂ View₂)
  | .party j subX =>
      toSubPartyReply <$> ProbOracleComp.query (spec :=
        adaptiveProtocolSpec n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₂)
          (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂))
        (.inr (.net (.inr (.inl (j, subX)))))
  | .net nq =>
      toSubNetReply <$> ProbOracleComp.query (spec :=
        adaptiveProtocolSpec n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₂)
          (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂))
        (.inr (.net (.inr (.inr nq))))
  | .corrupt j =>
      if j ∈ expectedC then
        toSubCorruptReply <$> ProbOracleComp.query (spec :=
          adaptiveProtocolSpec n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₂)
            (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂))
          (.inr (.corrupt j))
      else pure (.corrupt none)

private theorem liftAdaptiveNet_liftSimSubNet (expectedC : Finset (Fin n))
    {γ : Type}
    (prog :
      ProbOracleComp (netSpec (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂)) γ) :
    liftAdaptiveNet (n := n) (In := In) (Out := Out)
        (liftSimSubNet (NetQ := NetQ) (NetR := NetR) (Viewρ := Viewρ) expectedC prog) =
      OracleComp.interpret
        (sumHandler
          (fun k => OracleComp.query (spec := probOracleSpec
            (adaptiveProtocolSpec n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₂)
              (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂))) (.inl k))
          (simSubHandler (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
            (Viewρ := Viewρ) expectedC))
        prog := by
  dsimp only [liftAdaptiveNet, Machine.liftRightProgram, liftSimSubNet]
  erw [OracleComp.interpret_interpret]
  congr 1 with q
  rcases q with k | (⟨j, subX⟩ | j | nq)
  · rfl
  · simp only [sumHandler, OracleComp.interpret_map, ProbOracleComp.interpret_query, simSubHandler]
  · dsimp only [sumHandler, simSubHandler]
    split_ifs
    · simp only [OracleComp.interpret_map, ProbOracleComp.interpret_query]
    · rfl
  · simp only [sumHandler, OracleComp.interpret_map, ProbOracleComp.interpret_query, simSubHandler]

private structure SubNetRel
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂) (κ : ℕ)
    (expectedC targetC : Finset (Fin n))
    (OuterRel : Finset (Fin n) → AdaptiveRouterState (ρ.machine κ).State Viewρ n → Prop)
    (r₁ : AdaptiveRouterState (φ.machine κ).State View₂ n)
    (r₂ : AdaptiveRouterState
      (AdaptiveComposeState (ρ.machine κ).State Viewρ (φ.machine κ).State View₂ n)
      (AdaptiveHybridView Viewρ View₂) n) : Prop where
  sub : RouterStateRel φ.memory r₁ r₂.inner.sub
  corEq : r₁.corrupted = r₂.corrupted
  outerCor : r₂.inner.outer.corrupted = r₂.corrupted
  expSub : expectedC ⊆ r₁.corrupted
  subTarget : r₁.corrupted ⊆ targetC
  outer : OuterRel r₁.corrupted r₂.inner.outer

private theorem closeEval_runSubNet_le {γ : Type} (mode : CorruptionMode)
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂) (κ : ℕ)
    (C₀ expectedC targetC : Finset (Fin n)) (hstat : mode = .static → targetC = expectedC)
    (OuterRel : Finset (Fin n) → AdaptiveRouterState (ρ.machine κ).State Viewρ n → Prop)
    (hOuter_corrupt : ∀ C rO j, expectedC ⊆ C → C ⊆ targetC → j ∈ targetC → j ∉ C →
      OuterRel C rO →
      OuterRel (insert j C)
        { inner := ρ.onCorrupt κ j rO.inner
          corrupted := insert j rO.corrupted
          trace := rO.trace })
    (prog :
      ProbOracleComp (netSpec (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂)) γ)
    (rφ : AdaptiveRouterState (φ.machine κ).State View₂ n)
    (rComp : AdaptiveRouterState
      (AdaptiveComposeState (ρ.machine κ).State Viewρ (φ.machine κ).State View₂ n)
      (AdaptiveHybridView Viewρ View₂) n)
    (hinit : SubNetRel ρ φ κ expectedC targetC OuterRel rφ rComp)
    (f : γ × AdaptiveRouterState (φ.machine κ).State View₂ n → ProbOracleComp OracleSpec.empty β)
    (g : γ × AdaptiveRouterState
        (AdaptiveComposeState (ρ.machine κ).State Viewρ (φ.machine κ).State View₂ n)
        (AdaptiveHybridView Viewρ View₂) n → ProbOracleComp OracleSpec.empty β)
    (y : β)
    (hfg : ∀ a rφ' rComp', SubNetRel ρ φ κ expectedC targetC OuterRel rφ' rComp' →
      rφ'.corrupted = targetC → closeEval (f (a, rφ')) y ≤ closeEval (g (a, rComp')) y)
    (hf_bad : ∀ a rφ', rφ'.corrupted ≠ targetC → closeEval (f (a, rφ')) y = 0) :
    closeEval ((adaptiveRouter mode φ κ C₀).runFrom (liftAdaptiveNet prog) rφ >>= f) y ≤
      closeEval ((adaptiveRouter mode (composeAdaptive ρ φ) κ C₀).runFrom
        (liftAdaptiveNet (liftSimSubNet targetC prog)) rComp >>= g) y := by
  rw [liftAdaptiveNet_liftSimSubNet]
  let R := SubNetRel ρ φ κ expectedC targetC OuterRel
  let Trap : AdaptiveRouterState (φ.machine κ).State View₂ n → Prop :=
    fun r₁ => ¬ (r₁.corrupted ⊆ targetC)
  refine Machine.closeEval_runFrom_interpret_le_intertwine
    (adaptiveRouter mode φ κ C₀) (adaptiveRouter mode (composeAdaptive ρ φ) κ C₀)
    (fun q => ProbOracleComp.query (spec := adaptiveProtocolSpec n SubIn SubOut NQ₂ NR₂ View₂)
      (.inr q))
    (simSubHandler targetC) (fun _ => True) R Trap prog
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    rφ rComp hinit f g y ?_
    (fun a r₁ hT => hf_bad a r₁ fun heq => hT (heq ▸ Finset.Subset.rfl)) ?_ ?_
  · intro a r₁ r₂ hR
    by_cases heq : r₁.corrupted = targetC
    · exact hfg a r₁ r₂ hR heq
    · exact (hf_bad a r₁ heq).symm ▸ zero_le
  · intro q r₁ z _ hT hz
    erw [Machine.runFrom_query] at hz
    have hcor := corrupted_of_mem_support_adaptiveRouter_handle mode φ κ C₀ (.inr q) r₁ hz
    dsimp only [Trap] at hT ⊢
    cases q with
    | corrupt j =>
      cases mode <;> simp only [↓reduceIte, reduceCtorEq] at hcor <;> rw [hcor]
      · exact hT
      · exact fun hsub' => hT ((Finset.subset_insert _ _).trans hsub')
    | _ => exact hcor.symm ▸ hT
  · intro q r₁ r₂ k₁ k₂ _ hR hcont htrap
    have hcS : r₂.inner.sub.corrupted = r₂.corrupted := hR.sub.2.1.symm.trans hR.corEq
    rcases q with ⟨j, subX⟩ | j | nq <;> dsimp only [simSubHandler]
    swap
    · by_cases hjT : j ∈ targetC <;> simp only [hjT, ↓reduceIte]
      · by_cases hj₁ : j ∈ r₁.corrupted
        · cases mode <;>
            (uc_norm [adaptiveRouter, composeAdaptive, StateT.run, hj₁, hR.corEq ▸ hj₁, ↓reduceIte,
               toSubCorruptReply, AdaptiveProtocol.corruptionReport]
             rw [hR.sub.corruptionReport (φ.view κ j) j]
             exact hcont _ r₁ r₂ hR)
        · cases mode
          · exact absurd (hR.expSub (hstat rfl ▸ hjT)) hj₁
          · uc_norm [adaptiveRouter, composeAdaptive, StateT.run, hj₁, hR.corEq ▸ hj₁,
              hR.outerCor ▸ hR.corEq ▸ hj₁, hcS ▸ hR.corEq ▸ hj₁, ↓reduceIte,
              toSubCorruptReply, AdaptiveProtocol.corruptionReport]
            have hS' := hR.sub.onCorrupt (φ.onCorrupt κ j) j
            rw [hS'.corruptionReport (φ.view κ j) j]
            exact hcont _ _ _
              { sub := hS', corEq := congrArg (insert j) hR.corEq
                outerCor := congrArg (insert j) hR.outerCor
                expSub := hR.expSub.trans (Finset.subset_insert _ _)
                subTarget := Finset.insert_subset hjT hR.subTarget
                outer := hOuter_corrupt r₁.corrupted r₂.inner.outer j hR.expSub hR.subTarget
                  hjT hj₁ hR.outer }
      · have hj₁ : j ∉ r₁.corrupted := fun h => hjT (hR.subTarget h)
        cases mode <;> uc_norm [adaptiveRouter, StateT.run, hj₁, ↓reduceIte]
        · exact hcont (.corrupt none) r₁ r₂ hR
        · refine (htrap _ _ ?_).symm ▸ zero_le
          exact fun hsub' => hjT (hsub' (Finset.mem_insert_self j r₁.corrupted))
    all_goals
      uc_norm [adaptiveRouter, composeAdaptive, StateT.run]
    on_goal 1 =>
      by_cases hj : j ∈ r₁.corrupted <;> simp only [hj, hcS ▸ hR.corEq ▸ hj, ↓reduceIte]
      on_goal 2 =>
        uc_norm
        exact hcont (.party none) r₁ _
          { sub := hR.sub, corEq := hR.corEq, outerCor := hR.outerCor
            expSub := hR.expSub, subTarget := hR.subTarget, outer := hR.outer }
    all_goals
      uc_norm [hR.sub.1]
      rw [PMF.bind_apply, PMF.bind_apply]
      exact tsum_le_tsum fun ⟨out, s'⟩ => mul_le_mul_of_nonneg_left (hcont _ _ _
        { sub := hR.sub.recordSnapshot s' (fun j => φ.view κ j s'), corEq := hR.corEq
          outerCor := hR.outerCor, expSub := hR.expSub, subTarget := hR.subTarget
          outer := hR.outer }) zero_le

open Classical in
private theorem absorbAdaptiveCheckMachine_desynced_preserved {NQ NR View₁ : Type}
    (B : Machine OracleSpec.empty
      (adaptiveExecSpec n SubIn SubOut (AdaptiveNetQ n SubIn NQ) (AdaptiveNetR SubOut NR View₁)))
    (mode : CorruptionMode) (C₀ : Finset (Fin n))
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ) (κ : ℕ)
    (q : AdaptivePartyQ n In ⊕ AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
    (s₁ : AbsorbCheckState (ρ.machine κ).State Viewρ n × B.State)
    (hT : s₁.1.desynced = true)
    {z' : (adaptiveExecSpec n In Out (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₁)) q) ×
      (AbsorbCheckState (ρ.machine κ).State Viewρ n × B.State)}
    (hz : z' ∈ (closeEval ((((absorbAdaptiveCheckMachine (NQ := NQ) (NR := NR) (View₁ := View₁)
      mode C₀ ρ κ).comp B).handle q).run s₁)).support) :
    z'.2.1.desynced = true := by
  dsimp only [Machine.comp, StateT.run] at hz
  erw [mem_support_closeEval_map] at hz
  rcases hz with ⟨⟨⟨res, sA'⟩, sB'⟩, hrun, rfl⟩
  erw [Equiv.prodAssoc_apply]
  have hpure {α : Type} {a a' : α} {sA : AbsorbCheckState (ρ.machine κ).State Viewρ n}
      {sB : B.State}
      (h : ((a, sA'), sB') ∈ (closeEval (B.runFrom (pure (a', sA)) sB)).support)
      (hd : sA.desynced = true) :
      sA'.desynced = true := by
    erw [Machine.runFrom_pure] at h
    exact (congrArg (fun p => p.1.2.desynced) (mem_support_closeEval_pure.mp h)).trans hd
  have houter {α' γ' : Type} {a : γ'}
      (prog : ProbOracleComp (partySpec n SubIn SubOut) (α' × (ρ.machine κ).State))
      (wrap : α' → γ')
      (h : ((a, sA'), sB') ∈
        (closeEval (B.runFrom (checkOuterStep ρ κ prog wrap s₁.1) s₁.2)).support) :
      sA'.desynced = true := by
    dsimp only [checkOuterStep] at h
    erw [Machine.runFrom_bind] at h
    rcases mem_support_closeEval_bind.mp h with ⟨_, _, h'⟩
    exact hpure h' hT
  have hcheck {Res : Type} {a : Res} (qSub : AdaptiveNetQ n SubIn NQ)
      (outer : AdaptiveRouterState (ρ.machine κ).State Viewρ n) (wrap : _ → Res)
      (h : ((a, sA'), sB') ∈ (closeEval (B.runFrom
        (checkStatusStep qSub s₁.1.desynced outer wrap) s₁.2)).support) :
      sA'.desynced = true := by
    dsimp only [checkStatusStep] at h
    erw [Machine.runFrom_bind] at h
    rcases mem_support_closeEval_bind.mp h with ⟨_, _, h₁⟩
    erw [Machine.runFrom_bind] at h₁
    rcases mem_support_closeEval_bind.mp h₁ with ⟨_, _, h₂⟩
    exact hpure h₂ (by simp [hT])
  rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | (q | q)) <;>
    dsimp only [absorbAdaptiveCheckMachine, StateT.run] at hrun
  · split_ifs at hrun
    · exact hpure hrun hT
    · exact houter _ _ hrun
  · exact hpure hrun hT
  · split_ifs at hrun
    · exact houter _ _ hrun
    · exact hpure hrun hT
  · split_ifs at hrun
    · exact hpure hrun hT
    · exact hcheck _ _ _ hrun
  · exact houter _ _ hrun
  · exact hcheck _ _ _ hrun

private theorem liftAdaptiveNet_stateT_lift_map_query {Q R γ : Type}
    (q : Q) (f : R → γ) (s : α) :
    liftAdaptiveNet (n := n) (In := In) (Out := Out)
      ((StateT.lift (f <$> ProbOracleComp.query (spec := netSpec Q R) q)).run s) =
      (fun r => (f r, s)) <$> ProbOracleComp.query
        (spec := adaptivePartySpec n In Out ⊕ₒ netSpec Q R) (.inr q) := by
  rw [StateT.run_lift_map]
  simp only [liftAdaptiveNet, Machine.liftRightProgram_map, Machine.liftRightProgram_query]

open Classical in
/-- One forwarded subroutine query checked by `checkStatusStep` on the LHS against the composed
simulator's `liftSimSubNet targetC` run followed by `rhsCont` on the RHS: applies
`closeEval_runSubNet_le`, runs the `.status` check, and discharges the desynced trap branch. -/
private theorem closeEval_checkStatusStep_le {γ : Type} (mode : CorruptionMode)
    (C₀ : Finset (Fin n))
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂)
    (S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁))
    (κ : ℕ) (hinit : S_D.initial κ = C₀)
    (qSub : AdaptiveNetQ n SubIn NQ₁) (sS₁ : (S_D.machine κ).State)
    (rρ rρ' : AdaptiveRouterState (ρ.machine κ).State Viewρ n)
    (rφ : AdaptiveRouterState (φ.machine κ).State View₂ n)
    (rComp : AdaptiveRouterState ((composeAdaptive ρ φ).machine κ).State
      (AdaptiveHybridView Viewρ View₂) n)
    (targetC : Finset (Fin n)) (hcor_rρ' : rρ'.corrupted = targetC)
    (hstat : mode = .static → targetC = rρ.corrupted)
    (OuterRel : Finset (Fin n) → AdaptiveRouterState (ρ.machine κ).State Viewρ n → Prop)
    (hOuter_corrupt : ∀ C rO j, rρ.corrupted ⊆ C → C ⊆ targetC → j ∈ targetC → j ∉ C →
      OuterRel C rO →
      OuterRel (insert j C)
        { inner := ρ.onCorrupt κ j rO.inner
          corrupted := insert j rO.corrupted
          trace := rO.trace })
    (hinitRel : SubNetRel ρ φ κ rρ.corrupted targetC OuterRel rφ rComp)
    (wrapRes : AdaptiveNetR SubOut NR₁ View₁ → γ)
    (rhsCont : AdaptiveNetR SubOut NR₁ View₁ × (S_D.machine κ).State →
      ProbOracleComp
        (netSpec (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
          (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)))
        (γ × (S_D.machine κ).State × Finset (Fin n)))
    (k₁ : γ × AbsorbCheckState (ρ.machine κ).State Viewρ n ×
        (adaptiveExecMachine mode φ S_D κ).State → ProbOracleComp OracleSpec.empty Bool)
    (k₂ : γ × ((S_D.machine κ).State × Finset (Fin n)) ×
        AdaptiveRouterState ((composeAdaptive ρ φ).machine κ).State
          (AdaptiveHybridView Viewρ View₂) n → ProbOracleComp OracleSpec.empty Bool)
    (hpost : ∀ rSub sS' rφ' rComp',
      SubNetRel ρ φ κ rρ.corrupted targetC OuterRel rφ' rComp' →
      rφ'.corrupted = targetC →
      closeEval (k₁ (wrapRes rSub, ({ outer := rρ', desynced := false }, sS', rφ'))) true ≤
        closeEval ((adaptiveRouter mode (composeAdaptive ρ φ) κ C₀).runFrom
          (liftAdaptiveNet (rhsCont (rSub, sS'))) rComp' >>=
            fun x => k₂ (Equiv.prodAssoc _ _ _ x)) true)
    (htrap : ∀ r s₁'', s₁''.1.desynced = true → closeEval (k₁ (r, s₁'')) true = 0) :
    closeEval (Equiv.prodAssoc _ _ _ <$> (adaptiveExecMachine mode φ S_D κ).runFrom
        (checkStatusStep qSub false rρ' wrapRes) (sS₁, rφ) >>= k₁) true ≤
      closeEval (Equiv.prodAssoc _ _ _ <$>
        (adaptiveRouter mode (composeAdaptive ρ φ) κ C₀).runFrom
          (liftAdaptiveNet (liftSimSubNet targetC (((S_D.machine κ).handle qSub).run sS₁) >>=
            rhsCont)) rComp >>= k₂) true := by
  conv_lhs =>
    dsimp only [checkStatusStep, adaptiveExecMachine]
    erw [Machine.runFrom_bind, map_bind, bind_assoc, Machine.runFrom_query]
    dsimp only [Machine.comp, StateT.run, liftAdaptiveAdversary, Machine.liftRight]
    erw [bind_map_left]
    rw [hinit]
  conv_rhs =>
    erw [liftAdaptiveNet, Machine.liftRightProgram_bind, Machine.runFrom_bind, bind_map_left,
      bind_assoc]
  refine closeEval_runSubNet_le mode ρ φ κ C₀ rρ.corrupted targetC hstat OuterRel
    hOuter_corrupt (((S_D.machine κ).handle qSub).run sS₁) rφ rComp hinitRel _ _ true ?_ ?_
  · intro ⟨rSub, sS'⟩ rφ' rComp' hR' hcφ'
    erw [Machine.runFrom_bind, Machine.runFrom_query, adaptiveExecMachine_handle_inl_status,
      pure_bind]
    repeat erw [Equiv.prodAssoc_apply]
    simp only [hcφ', hcor_rρ', ne_eq, not_true_eq_false, decide_false, Bool.false_or]
    exact hpost rSub sS' rφ' rComp' hR' hcφ'
  · intro ⟨_, _⟩ rφ' hne
    erw [Machine.runFrom_bind, Machine.runFrom_query, adaptiveExecMachine_handle_inl_status,
      pure_bind]
    repeat erw [Equiv.prodAssoc_apply]
    exact htrap _ _ ((Bool.false_or _).trans (decide_eq_true fun h => hne (h.trans hcor_rρ')))

open Classical in
private theorem closeEval_absorbAdaptiveHybridCheck_le (mode : CorruptionMode)
    (C₀ : ℕ → Finset (Fin n))
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂)
    (hρ_view : ρ.ViewStableOnCorrupt) (hφ_view : φ.ViewStableOnCorrupt)
    (S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁))
    (Z : AdaptiveEnvironment n In Out
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) (AdaptiveHybridView Viewρ View₁)))
    (target : Bool) (κ : ℕ) (z : List Bool) (hinit : S_D.initial κ = C₀ κ) :
    (adaptiveExec mode φ S_D (absorbAdaptiveHybridCheck mode C₀ ρ Z target) κ z).eval true ≤
      (adaptiveExec mode (composeAdaptive ρ φ) (adaptiveHybridSim mode C₀ S_D) Z κ z).eval
        target := by
  dsimp only [adaptiveExec, Machine.run]
  change closeEval _ true ≤ closeEval _ target
  rw [closeEval_apply_eq_beq _ target, adaptiveExecMachine_link,
    adaptiveExecMachine_composeAdaptive_link, hinit]
  dsimp only [adaptiveHybridSim, adaptiveHybridSimMachine]
  simp only [ProbOracleComp.sample_bind, bind_assoc, bind_map_left]
  refine closeEval_bind_le _ _ _ _ fun sφ₀ => ?_
  rw [closeEval_sample_comm (ρ.machine κ).init]
  refine closeEval_bind_le _ _ _ _ fun sS₀ => ?_
  erw [runFrom_absorbAdaptiveHybridCheck mode C₀ ρ Z target κ z _ _
    (adaptiveExecMachine_handle_inl_status mode φ S_D κ sS₀ (routerInit φ κ (C₀ κ) sφ₀))]
  refine closeEval_bind_le _ _ _ _ fun sρ₀ => ?_
  erw [ProbOracleComp.sample_pure, pure_bind]
  let M₁ := (absorbAdaptiveCheckMachine (NQ := NQ₁) (NR := NR₁) (View₁ := View₁)
    mode (C₀ κ) ρ κ).comp (adaptiveExecMachine mode φ S_D κ)
  let M₂ := adaptiveExecMachine mode (composeAdaptive ρ φ) (adaptiveHybridSim mode C₀ S_D) κ
  let R : M₁.State → M₂.State → Prop := fun s₁ s₂ =>
    s₁.1.desynced = false ∧ RouterStateRel ρ.memory s₁.1.outer s₂.2.inner.outer ∧
    RouterStateRel φ.memory s₁.2.2 s₂.2.inner.sub ∧ s₁.2.1 = s₂.1.1 ∧
    s₂.1.2 = s₁.1.outer.corrupted ∧ s₂.2.corrupted = s₁.1.outer.corrupted ∧
    s₁.2.2.corrupted = s₁.1.outer.corrupted
  let Trap : M₁.State → Prop := fun s₁ => s₁.1.desynced = true
  have hinitRel := routerStateRel_composeInit hρ_view hφ_view κ (C₀ κ) sρ₀ sφ₀
  refine Machine.closeEval_runFrom_le_intertwine M₁ M₂ (fun _ => True) R Trap (Z κ z)
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    _ _ ⟨rfl, hinitRel.1.symm, hinitRel.2.symm, rfl, rfl, rfl, rfl⟩
    (fun x => pure (!x.2.1.desynced && (x.1 == target)))
    (fun x => pure (x.1 == target)) true
    (fun a s₁ s₂ hR => by simp only [hR.1, Bool.not_false, Bool.true_and, le_rfl])
    (fun a s₁ hT => by simp [Trap, hT])
    (fun q s₁ _ _ hT hz =>
      absorbAdaptiveCheckMachine_desynced_preserved _ mode (C₀ κ) ρ κ q s₁ hT hz)
    ?_
  rintro q ⟨⟨rρ, des⟩, ⟨sS₁, rφ⟩⟩ ⟨⟨sS₂, expC⟩, rComp⟩ k₁ k₂ _
    ⟨rfl, hO, hS, rfl, hexp, hcComp, hcφ⟩ hcont htrap
  dsimp only [M₁, M₂] at hO hS hexp hcComp hcφ ⊢
  erw [machine_comp_handle_run, machine_comp_handle_run]
  have houter {α' β' γ' δ' : Type} (k₁' : γ' × M₁.State → _) (k₂' : γ' × M₂.State → _)
      (hcont' : ∀ r s₁'' s₂'', R s₁'' s₂'' →
        closeEval (k₁' (r, s₁'')) true ≤ closeEval (k₂' (r, s₂'')) true)
      (prog : ProbOracleComp (partySpec n SubIn SubOut) (α' × (ρ.machine κ).State))
      (wrap₁ : α' → β') (wrap₂ : β' → δ') (wrapR : δ' → γ') (wrap : α' → γ')
      (hwrap : ∀ a, wrapR (wrap₂ (wrap₁ a)) = wrap a) :
      closeEval (Equiv.prodAssoc _ _ _ <$> (adaptiveExecMachine mode φ S_D κ).runFrom
        (checkOuterStep ρ κ prog wrap { outer := rρ, desynced := false }) (sS₁, rφ) >>= k₁') true ≤
      closeEval (Equiv.prodAssoc _ _ _ <$>
        (Prod.map (fun r => (wrapR r, (sS₁, expC))) id <$>
          (((subPartyMachine φ κ).runFrom prog rComp.inner.sub >>= fun x =>
            pure (wrap₁ x.1.1, { outer := ρ.recordSnapshot κ x.1.2 rComp.inner.outer.corrupted
                                   rComp.inner.outer.trace, sub := x.2 })) >>= fun x =>
            pure (wrap₂ x.1, (composeAdaptive ρ φ).recordSnapshot κ x.2 rComp.corrupted
              rComp.trace))) >>= k₂') true := by
    conv_lhs => erw [runFrom_adaptiveExecMachine_checkOuterStep, bind_assoc]
    conv_rhs =>
      enter [1, 1]
      tactic => uc_norm [Equiv.prodAssoc_apply, hwrap]
    refine closeEval_runLiftSubParty_le mode φ κ (S_D.initial κ) prog rφ rComp.inner.sub hS _ _
      true fun ⟨out, sρ'⟩ rφ' rSub' hSub' hCφ _ => ?_
    uc_norm
    exact hcont' (wrap out) _ _
      ⟨rfl, hO.recordSnapshot sρ' (fun j => ρ.view κ j sρ'), hSub', rfl, hexp, hcComp,
       hCφ.trans hcφ⟩
  have hpure {γ' δ' : Type} (k₁' : γ' × M₁.State → _) (k₂' : γ' × M₂.State → _)
      (hcont' : ∀ r'' s₁'' s₂'', R s₁'' s₂'' →
        closeEval (k₁' (r'', s₁'')) true ≤ closeEval (k₂' (r'', s₂'')) true)
      (wrapR : δ' → γ') (r : γ') (r' : δ') (hwrap : wrapR r' = r) :
      closeEval (Equiv.prodAssoc _ _ _ <$> (adaptiveExecMachine mode φ S_D κ).runFrom
        (pure (r, { outer := rρ, desynced := false })) (sS₁, rφ) >>= k₁') true ≤
      closeEval (Equiv.prodAssoc _ _ _ <$>
        (Prod.map (fun a => (wrapR a, (sS₁, expC))) id <$> pure (r', rComp)) >>= k₂') true := by
    uc_norm [Equiv.prodAssoc_apply, hwrap]
    exact hcont' r _ _ ⟨rfl, hO, hS, rfl, hexp, hcComp, hcφ⟩
  conv_rhs => dsimp only [adaptiveHybridSim]
  rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | (q | q)) <;>
    (conv_lhs => dsimp only [absorbAdaptiveCheckMachine, StateT.run])
  · conv_rhs => erw [liftAdaptiveAdversary_handle_inl, Machine.runFrom_map, Machine.runFrom_query]
    by_cases hi : i ∈ rρ.corrupted <;>
      (simp only [hi, ↓reduceIte]
       conv_rhs =>
         dsimp only [adaptiveRouter, composeAdaptive, StateT.run]
         simp only [hcComp ▸ hi, ↓reduceIte])
    · exact hpure k₁ k₂ hcont id none none rfl
    · rw [hO.1]
      exact houter k₁ k₂ hcont _ id id id id (fun _ => rfl)
  · conv_rhs =>
      erw [liftAdaptiveAdversary_handle_inl, Machine.runFrom_map, Machine.runFrom_query]
      dsimp only [adaptiveRouter, StateT.run]
    exact hpure k₁ k₂ hcont id rρ.corrupted rComp.corrupted hcComp
  · conv_rhs =>
      erw [liftAdaptiveAdversary_handle_inr]
      dsimp only [adaptiveHybridSimMachine]
      erw [liftAdaptiveNet_stateT_lift_map_query, Machine.runFrom_map, Machine.runFrom_query]
    by_cases hi : i ∈ rρ.corrupted <;>
      (simp only [hi, ↓reduceIte]
       conv_rhs =>
         dsimp only [adaptiveRouter, composeAdaptive, StateT.run]
         simp only [hcComp ▸ hi, ↓reduceIte])
    · rw [hO.1]
      exact houter k₁ k₂ hcont _ id AdaptiveNetR.party toOuterPartyReply AdaptiveNetR.party
        (fun _ => rfl)
    · exact hpure k₁ k₂ hcont
        (toOuterPartyReply (Out := Out) (NetR := NetR) (SubOut := SubOut) (NR := NR₂)
          (View := AdaptiveHybridView Viewρ View₂))
        (.party none) (.party none) rfl
  · conv_rhs =>
      erw [liftAdaptiveAdversary_handle_inr, adaptiveHybridSimMachine_handle_corrupt]
      rw [hexp]
    by_cases hstop : mode = .static ∧ i ∉ rρ.corrupted <;>
      simp only [hstop, not_false_eq_true, and_self, ↓reduceIte]
    · uc_norm [liftAdaptiveNet, Equiv.prodAssoc_apply]
      exact hcont (.corrupt none) _ _ ⟨rfl, hO, hS, rfl, rfl, hcComp, hcφ⟩
    · let rρ' := corruptHybridState ρ κ i rρ
      let OuterRel : Finset (Fin n) → AdaptiveRouterState (ρ.machine κ).State Viewρ n → Prop :=
        fun C rO => if i ∈ C then RouterStateRel ρ.memory rO rρ' else RouterStateRel ρ.memory rO rρ
      have hcor_rρ' := corrupted_corruptHybridState ρ κ i rρ
      refine closeEval_checkStatusStep_le mode (C₀ κ) ρ φ S_D κ hinit (.corrupt i) sS₁ rρ rρ'
        rφ rComp (insert i rρ.corrupted) hcor_rρ'
        (fun hm => Finset.insert_eq_of_mem (Classical.byContradiction fun h => hstop ⟨hm, h⟩))
        OuterRel
        (fun C rO j hExp _ hjT hjC hOr => by
          rcases Finset.mem_insert.mp hjT with rfl | hjR
          · have hi' : j ∉ rρ.corrupted := fun h => hjC (hExp h)
            simp only [OuterRel, hjC, ↓reduceIte] at hOr
            simpa only [OuterRel, rρ', corruptHybridState, hi', Finset.mem_insert_self,
              ↓reduceIte] using hOr.onCorrupt (ρ.onCorrupt κ j) j
          · exact absurd (hExp hjR) hjC)
        { sub := hS, corEq := hcφ.trans hcComp.symm, outerCor := hO.2.1.symm.trans hcComp.symm
          expSub := hcφ.symm.subset, subTarget := hcφ ▸ Finset.subset_insert _ _
          outer := by
            rw [hcφ]
            dsimp only [OuterRel, rρ', corruptHybridState]
            split_ifs <;> exact hO.symm }
        _ _ k₁ k₂ ?_ htrap
      intro rSub sS' rφ' rComp' hR' hcφ'
      have hO_rel' : RouterStateRel ρ.memory rComp'.inner.outer rρ' := by
        simpa only [OuterRel, hcφ', Finset.mem_insert_self, ↓reduceIte] using hR'.outer
      have hrep : ((composeAdaptive ρ φ).corruptionReport κ i rComp').current.outer =
          ρ.corruptionReport κ i rρ' := hO_rel'.corruptionReport (ρ.view κ i) i
      cases mode <;>
        (uc_norm [liftAdaptiveNet, adaptiveRouter, StateT.run,
           (hR'.corEq ▸ hcφ') ▸ Finset.mem_insert_self i rρ.corrupted, ↓reduceIte,
           Equiv.prodAssoc_apply, combineSimCorruptRep, hrep]
         exact hcont _ _ _ ⟨rfl, hO_rel'.symm, hR'.sub, rfl, hcor_rρ'.symm,
           (hR'.corEq ▸ hcφ').trans hcor_rρ'.symm, hcφ'.trans hcor_rρ'.symm⟩)
  · conv_rhs =>
      erw [liftAdaptiveAdversary_handle_inr]
      dsimp only [adaptiveHybridSimMachine]
      erw [liftAdaptiveNet_stateT_lift_map_query, Machine.runFrom_map, Machine.runFrom_query]
      dsimp only [adaptiveRouter, composeAdaptive, StateT.run]
    rw [hO.1]
    exact houter k₁ k₂ hcont (((ρ.machine κ).handle (.inr q)).run rComp.inner.outer.inner)
      Sum.inl AdaptiveNetR.net toOuterNetReply (fun r => .net (.inl r)) (fun _ => rfl)
  · conv_rhs =>
      erw [liftAdaptiveAdversary_handle_inr]
      dsimp only [adaptiveHybridSimMachine, StateT.run]
      rw [hexp]
    refine closeEval_checkStatusStep_le mode (C₀ κ) ρ φ S_D κ hinit (routedToAdaptiveNetQ q) sS₁
      rρ rρ rφ rComp rρ.corrupted rfl (fun _ => rfl)
      (fun _ rO => RouterStateRel ρ.memory rO rρ)
      (fun _ _ _ hExp _ hjT hjC => absurd (hExp hjT) hjC)
      { sub := hS, corEq := hcφ.trans hcComp.symm, outerCor := hO.2.1.symm.trans hcComp.symm
        expSub := hcφ.symm.subset, subTarget := hcφ.subset, outer := hO.symm }
      _ _ k₁ k₂ ?_ htrap
    intro rSub sS' rφ' rComp' hR' hcφ'
    uc_norm [liftAdaptiveNet, Equiv.prodAssoc_apply]
    exact hcont (.net (.inr (AdaptiveNetR.toRoutedNetR rSub))) _ _
      ⟨rfl, hR'.outer.symm, hR'.sub, rfl, rfl, hR'.corEq ▸ hcφ', hcφ'⟩

/-! ### Adaptive composition theorems -/

open Classical in
private noncomputable def initCheckEnv (C₀ : ℕ → Finset (Fin n)) :
    AdaptiveEnvironment n SubIn SubOut (AdaptiveNetQ n SubIn NQ₁)
      (AdaptiveNetR SubOut NR₁ View₁) :=
  fun κ _ =>
    ProbOracleComp.query
      (spec := adaptiveExecSpec n SubIn SubOut (AdaptiveNetQ n SubIn NQ₁)
        (AdaptiveNetR SubOut NR₁ View₁))
      (.inl .status) >>= fun C => pure (decide (C = C₀ κ))

open Classical in
private theorem eval_exec_initCheckEnv {View : Type} (mode : CorruptionMode)
    (σ : AdaptiveProtocol n SubIn SubOut NQ NR View)
    (A : AdaptiveAdversary n SubIn SubOut NQ NR View (AdaptiveNetQ n SubIn NQ₁)
      (AdaptiveNetR SubOut NR₁ View₁))
    (C₀ : ℕ → Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    (adaptiveExec mode σ A (initCheckEnv C₀) κ z).eval =
      PMF.pure (decide (A.initial κ = C₀ κ)) := by
  have hstep (sA : (A.machine κ).State)
      (rs : AdaptiveRouterState (σ.machine κ).State View n) :
      Prod.fst <$> (adaptiveExecMachine mode σ A κ).runFrom (initCheckEnv C₀ κ z) (sA, rs) =
        pure (decide (rs.corrupted = C₀ κ)) := by
    uc_norm [initCheckEnv]
    erw [adaptiveExecMachine_handle_inl_status]
    uc_norm
    exact congrArg pure (decide_eq_decide.mpr Iff.rfl)
  change closeEval (_ >>= _) = _
  erw [sample_adaptiveExecMachine_init, closeEval_bind]
  drop_uniform with s₀
  rw [closeEval_bind]
  drop_uniform with sA
  erw [hstep, closeEval_pure]

open Classical in
private theorem adaptiveAdvantage_compose_dummy_bound_check (mode : CorruptionMode)
    (C₀ : ℕ → Finset (Fin n))
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {π : AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁}
    {φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂}
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (hφ_view : φ.ViewStableOnCorrupt)
    (S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁))
    (Z : AdaptiveEnvironment n In Out
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) (AdaptiveHybridView Viewρ View₁)))
    (κ : ℕ) (z : List Bool) (hinit : S_D.initial κ = C₀ κ) :
    ∃ target : Bool,
      adaptiveAdvantage mode (composeAdaptive ρ π) (composeAdaptive ρ φ)
        (adaptiveDummyAdversary C₀ _ _) (adaptiveHybridSim mode C₀ S_D) Z κ z ≤
        adaptiveAdvantage mode π φ (adaptiveDummyAdversary C₀ _ _) S_D
          (absorbAdaptiveHybridCheck mode C₀ ρ Z target) κ z := by
  let Zchk (target : Bool) := absorbAdaptiveHybridCheck mode C₀ ρ Z target
  let g₁ := (adaptiveExec mode (composeAdaptive ρ π) (adaptiveDummyAdversary C₀ _ _) Z κ z).eval
  let g₂ := (adaptiveExec mode (composeAdaptive ρ φ) (adaptiveHybridSim mode C₀ S_D) Z κ z).eval
  let adv (target : Bool) :=
    adaptiveAdvantage mode π φ (adaptiveDummyAdversary C₀ _ _) S_D (Zchk target) κ z
  have hbound (target : Bool) : (g₁ target).toReal - (g₂ target).toReal ≤ (adv target : ℝ) := by
    have h1 := eval_absorbAdaptiveHybridCheck_dummy mode C₀ ρ π hρ_view hπ_view Z target κ z
    have h2r := ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (closeEval_absorbAdaptiveHybridCheck_le mode C₀ ρ φ hρ_view hφ_view S_D Z target κ z hinit)
    have hadv : (adv target : ℝ) =
        |(g₁ target).toReal -
          ((adaptiveExec mode φ S_D (Zchk target) κ z).eval true).toReal| := by
      dsimp only [adv, g₁]
      rw [adaptiveAdvantage, Game.coe_advantage, Game.coe_succProbability,
        Game.coe_succProbability, h1]
    linarith [(abs_sub_le_iff.mp hadv.symm.le).1]
  have hmax : Game.advantage g₁ g₂ ≤ max (adv true) (adv false) := by
    rw [← NNReal.coe_le_coe, Game.coe_advantage, Game.coe_succProbability,
      Game.coe_succProbability, NNReal.coe_max]
    refine abs_sub_le_iff.mpr ⟨(hbound true).trans (le_max_left _ _), ?_⟩
    linarith [hbound false, le_max_right (adv true : ℝ) (adv false : ℝ),
      Probability.PMF.toReal_true_add_toReal_false g₁,
      Probability.PMF.toReal_true_add_toReal_false g₂]
  rcases le_total (adv true) (adv false) with hTF | hFT
  · exact ⟨false, hmax.trans (max_le hTF le_rfl)⟩
  · exact ⟨true, hmax.trans (max_le le_rfl hFT)⟩

open Classical in
private theorem adaptiveAdvantage_compose_dummy_bound_mismatch (mode : CorruptionMode)
    (C₀ : ℕ → Finset (Fin n))
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {π : AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁}
    {φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂}
    (S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁))
    (Z : AdaptiveEnvironment n In Out
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) (AdaptiveHybridView Viewρ View₁)))
    (κ : ℕ) (z : List Bool) (hinit : S_D.initial κ ≠ C₀ κ) :
    adaptiveAdvantage mode (composeAdaptive ρ π) (composeAdaptive ρ φ)
      (adaptiveDummyAdversary C₀ _ _) (adaptiveHybridSim mode C₀ S_D) Z κ z ≤
      adaptiveAdvantage mode π φ (adaptiveDummyAdversary C₀ _ _) S_D (initCheckEnv C₀) κ z := by
  have hadv1 : adaptiveAdvantage mode π φ (adaptiveDummyAdversary C₀ _ _) S_D
      (initCheckEnv C₀) κ z = 1 := by
    rw [adaptiveAdvantage, eval_exec_initCheckEnv, eval_exec_initCheckEnv]
    simp only [adaptiveDummyAdversary, decide_true, hinit, decide_false]
    rw [Game.advantage_pure_true_left]
    simp [Game.failProbability]
  rw [hadv1]
  exact Game.advantage_le_one _ _

open Classical in
/-- Pointwise-at-`(κ, z)` adaptive composition advantage reduction against the dummy adversary:
without `CorruptSync`, distinguishing `composeAdaptive ρ π` (dummy adversary `C₀`) from
`composeAdaptive ρ φ` (`adaptiveHybridSim mode C₀ S_D`) by a `qZ`-bounded environment reduces
at `(κ, z)` to distinguishing `π` from `φ` (`S_D`) by an environment `Z'` with total-call bound
`qρ + 1 + qZ * (qρ + 3)`. -/
theorem adaptiveAdvantage_compose_dummy_le_at (mode : CorruptionMode)
    (C₀ : ℕ → Finset (Fin n))
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {π : AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁}
    {φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂}
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (hφ_view : φ.ViewStableOnCorrupt)
    (S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁))
    (Z : AdaptiveEnvironment n In Out
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) (AdaptiveHybridView Viewρ View₁)))
    (κ : ℕ) (z : List Bool) {qρ qZ : ℕ}
    (hρ : (ρ.machine κ).IsBounded qρ) (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) :
    ∃ Z' : AdaptiveEnvironment n SubIn SubOut (AdaptiveNetQ n SubIn NQ₁)
        (AdaptiveNetR SubOut NR₁ View₁),
      OracleComp.IsQueryBounded (Z' κ z) (qρ + 1 + qZ * (qρ + 3)) ∧
      adaptiveAdvantage mode (composeAdaptive ρ π) (composeAdaptive ρ φ)
        (adaptiveDummyAdversary C₀ _ _) (adaptiveHybridSim mode C₀ S_D) Z κ z ≤
        adaptiveAdvantage mode π φ (adaptiveDummyAdversary C₀ _ _) S_D Z' κ z := by
  by_cases hinit : S_D.initial κ = C₀ κ
  · obtain ⟨target, hle⟩ := adaptiveAdvantage_compose_dummy_bound_check mode C₀ hρ_view hπ_view
      hφ_view S_D Z κ z hinit
    exact ⟨absorbAdaptiveHybridCheck mode C₀ ρ Z target,
      absorbAdaptiveHybridCheck_isQueryBounded_at mode C₀ hρ hZ target, hle⟩
  · exact ⟨initCheckEnv C₀,
      ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by omega),
      adaptiveAdvantage_compose_dummy_bound_mismatch mode C₀ S_D Z κ z hinit⟩

open Classical in
private theorem adaptiveAdvantage_compose_dummy_le (mode : CorruptionMode)
    (C₀ : ℕ → Finset (Fin n))
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {π : AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁}
    {φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂}
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (hφ_view : φ.ViewStableOnCorrupt)
    (S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁))
    (Z : AdaptiveEnvironment n In Out
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) (AdaptiveHybridView Viewρ View₁)))
    {pρ pZ : Polynomial ℕ} (hρ : ρ.PolyBounded pρ) (hZ : Z.PolyBounded pZ)
    (κ : ℕ) (z : List Bool) :
    ∃ Z' : AdaptiveEnvironment n SubIn SubOut (AdaptiveNetQ n SubIn NQ₁)
        (AdaptiveNetR SubOut NR₁ View₁),
      Z'.PolyBounded (absorbAdaptiveCheckPoly pZ pρ) ∧
      adaptiveAdvantage mode (composeAdaptive ρ π) (composeAdaptive ρ φ)
        (adaptiveDummyAdversary C₀ _ _) (adaptiveHybridSim mode C₀ S_D) Z κ z ≤
        adaptiveAdvantage mode π φ (adaptiveDummyAdversary C₀ _ _) S_D Z' κ z := by
  by_cases hinit : S_D.initial κ = C₀ κ
  · obtain ⟨target, hle⟩ := adaptiveAdvantage_compose_dummy_bound_check mode C₀ hρ_view hπ_view
      hφ_view S_D Z κ z hinit
    exact ⟨absorbAdaptiveHybridCheck mode C₀ ρ Z target,
      absorbAdaptiveHybridCheck_polyBounded mode C₀ hρ hZ target, hle⟩
  · exact ⟨initCheckEnv C₀, query_status_polyBounded pZ pρ C₀,
      adaptiveAdvantage_compose_dummy_bound_mismatch mode C₀ S_D Z κ z hinit⟩

/-! ### Exact composition regrouping under `CorruptSync` -/

/-- Execution regrouping for the composed simulator under `CorruptSync` in the snapshot adaptive
model: running `composeAdaptive ρ φ` against `adaptiveHybridSim mode C₀ S_D` and `Z` induces the
same Boolean distribution as running `φ` against `S_D` and `absorbAdaptiveHybrid mode C₀ ρ Z`. -/
theorem eval_adaptiveExec_compose_sim_of_corruptSync (mode : CorruptionMode)
    (C₀ : ℕ → Finset (Fin n))
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂)
    (hρ_view : ρ.ViewStableOnCorrupt) (hφ_view : φ.ViewStableOnCorrupt)
    (S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁))
    (hSync : S_D.CorruptSync mode C₀ φ)
    (Z : AdaptiveEnvironment n In Out
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) (AdaptiveHybridView Viewρ View₁)))
    (κ : ℕ) (z : List Bool) :
    (adaptiveExec mode (composeAdaptive ρ φ) (adaptiveHybridSim mode C₀ S_D) Z κ z).eval =
      (adaptiveExec mode φ S_D (absorbAdaptiveHybrid mode C₀ ρ Z) κ z).eval := by
  have hle : ∀ b : Bool,
      (adaptiveExec mode φ S_D (absorbAdaptiveHybrid mode C₀ ρ Z) κ z).eval b ≤
        (adaptiveExec mode (composeAdaptive ρ φ) (adaptiveHybridSim mode C₀ S_D) Z κ z).eval b :=
    fun b => (eval_absorbAdaptiveHybrid_eq_check mode C₀ ρ φ S_D hSync Z b κ z).le.trans
      (closeEval_absorbAdaptiveHybridCheck_le mode C₀ ρ φ hρ_view hφ_view S_D Z b κ z
        (congrFun hSync.1 κ))
  refine Probability.PMF.ext_bool ?_
  have hp1 := Probability.PMF.toReal_true_add_toReal_false
    (adaptiveExec mode φ S_D (absorbAdaptiveHybrid mode C₀ ρ Z) κ z).eval
  have hq1 := Probability.PMF.toReal_true_add_toReal_false
    (adaptiveExec mode (composeAdaptive ρ φ) (adaptiveHybridSim mode C₀ S_D) Z κ z).eval
  have ht := ENNReal.toReal_mono (PMF.apply_ne_top _ _) (hle true)
  have hf := ENNReal.toReal_mono (PMF.apply_ne_top _ _) (hle false)
  exact ((ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    (by linarith)).symm

/-- Advantage regrouping under `CorruptSync` in the snapshot adaptive model. -/
theorem adaptiveAdvantage_compose_of_corruptSync (mode : CorruptionMode)
    (C₀ : ℕ → Finset (Fin n))
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (π : AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁)
    (φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂)
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (hφ_view : φ.ViewStableOnCorrupt)
    (S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁))
    (hSync : S_D.CorruptSync mode C₀ φ)
    (Z : AdaptiveEnvironment n In Out
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) (AdaptiveHybridView Viewρ View₁)))
    (κ : ℕ) (z : List Bool) :
    adaptiveAdvantage mode (composeAdaptive ρ π) (composeAdaptive ρ φ)
      (adaptiveDummyAdversary C₀ _ _) (adaptiveHybridSim mode C₀ S_D) Z κ z =
      adaptiveAdvantage mode π φ (adaptiveDummyAdversary C₀ _ _) S_D
        (absorbAdaptiveHybrid mode C₀ ρ Z) κ z := by
  rw [adaptiveAdvantage, adaptiveExec_compose_dummy mode C₀ ρ π hρ_view hπ_view Z κ z,
    eval_adaptiveExec_compose_sim_of_corruptSync mode C₀ ρ φ hρ_view hφ_view S_D hSync Z κ z,
    adaptiveAdvantage]

/-- Concrete composition for `AdaptiveEmulatesDummyWithin`, this library's snapshot, call-bounded,
fixed-`n`-party, adaptive-corruption dummy-adversary emulation notion (a step toward
[Canetti2020]-style adaptive composition, not [Canetti2020] Theorem 3 or §7.1.1's write-once
storage and coin-exposure model; #6043). Requires `ViewStableOnCorrupt` on all three protocols
(vacuous when `.memory = .erasing`) and evaluates `ε` at `absorbAdaptiveCheckPoly pZ pρ`, whose
extra status queries rule out simulator initial-corruption and runtime-corruption desynchronization
without assuming an explicit `CorruptSync` condition. -/
theorem AdaptiveEmulatesDummyWithin.compose {mode : CorruptionMode}
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {π : AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁}
    {φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂}
    {pρ pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (hφ_view : φ.ViewStableOnCorrupt)
    (hρ : ρ.PolyBounded pρ) (h : AdaptiveEmulatesDummyWithin mode π φ pD ε) :
    AdaptiveEmulatesDummyWithin mode (composeAdaptive ρ π) (composeAdaptive ρ φ)
      (pD + 1) (fun pZ => ε (absorbAdaptiveCheckPoly pZ pρ)) := by
  intro C₀
  obtain ⟨S_D, hS, hadv⟩ := h C₀
  refine ⟨adaptiveHybridSim mode C₀ S_D, adaptiveHybridSim_polyBounded mode C₀ hS,
    fun Z pZ hZ κ z => ?_⟩
  obtain ⟨Z', hZ', hle⟩ := adaptiveAdvantage_compose_dummy_le mode C₀ hρ_view hπ_view hφ_view S_D Z
    hρ hZ κ z
  exact hle.trans (hadv Z' (absorbAdaptiveCheckPoly pZ pρ) hZ' κ z)

/-- Concrete composition for `AdaptiveEmulatesWithin`, this library's snapshot, call-bounded,
fixed-`n`-party, adaptive-corruption port-model emulation notion (not [Canetti2020] Theorem 3 or
§7.1.1's write-once non-erasing storage and PPT ITMs; #6043). Requires `ViewStableOnCorrupt` on
`ρ`, `π`, and `φ` (vacuous under `.erasing`) and `ρ.PolyBounded pρ`, evaluating the error at
`absorbAdaptiveCheckPoly (absorbPoly pZ pA) pρ` without assuming `CorruptSync`. -/
theorem AdaptiveEmulatesWithin.compose {mode : CorruptionMode}
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {π : AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁}
    {φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂}
    {pρ g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (hφ_view : φ.ViewStableOnCorrupt)
    (hρ : ρ.PolyBounded pρ) (h : AdaptiveEmulatesWithin mode π φ g ε) :
    AdaptiveEmulatesWithin mode (composeAdaptive ρ π) (composeAdaptive ρ φ)
      (Polynomial.X * (g.comp (Polynomial.X + 1) + 1 + 1) + (g.comp (Polynomial.X + 1) + 1))
      (fun pA pZ => ε 1 (absorbAdaptiveCheckPoly (absorbPoly pZ pA) pρ)) :=
  (h.emulatesDummyWithin.compose hρ_view hπ_view hφ_view hρ).emulatesWithin

/-- Asymptotic composition for `AdaptiveEmulates`, this library's snapshot, call-bounded,
fixed-`n`-party, adaptive-corruption port-model emulation notion (not [Canetti2020] Theorem 3 or
§7.1.1's write-once non-erasing storage and PPT ITMs; #6043). Requires `ViewStableOnCorrupt` on
`ρ`, `π`, and `φ` (vacuous under `.erasing`) and `ρ.PolyBounded pρ`, without assuming
`CorruptSync`. -/
theorem AdaptiveEmulates.compose {mode : CorruptionMode}
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {π : AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁}
    {φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂}
    {pρ : Polynomial ℕ}
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (hφ_view : φ.ViewStableOnCorrupt)
    (hρ : ρ.PolyBounded pρ) (h : AdaptiveEmulates mode π φ) :
    AdaptiveEmulates mode (composeAdaptive ρ π) (composeAdaptive ρ φ) := by
  rw [adaptiveEmulates_iff_adaptiveEmulatesDummy] at h ⊢
  intro C₀
  obtain ⟨S_D, pD, hS, hadv⟩ := h C₀
  refine ⟨adaptiveHybridSim mode C₀ S_D, pD + 1, adaptiveHybridSim_polyBounded mode C₀ hS,
    fun pZ => ?_⟩
  obtain ⟨ν, hν, hbound⟩ := hadv (absorbAdaptiveCheckPoly pZ pρ)
  refine ⟨ν, hν, fun Z hZ κ z => ?_⟩
  obtain ⟨Z', hZ', hle⟩ := adaptiveAdvantage_compose_dummy_le mode C₀ hρ_view hπ_view hφ_view S_D Z
    hρ hZ κ z
  exact hle.trans (hbound Z' hZ' κ z)

end Cslib.Crypto.Protocols.UC
