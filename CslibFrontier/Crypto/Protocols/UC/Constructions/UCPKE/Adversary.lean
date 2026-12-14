/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.Encryption.CCA
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.CoreStep
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Replay
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Replay
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.CoreBound
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# UC Public-Key Encryption: Saved-Coin 1CCA Reduction Adversary and PPT Certificate

This module defines the single-challenge adaptive chosen-ciphertext (1CCA) reduction adversary
`pkeCCA2Adversary` (and its fixed-split companion `pkeCCA2AdversaryAt`) together with the strict
oracle-PPT certificate `isPPT_pkeCCA2Adversary`. The hybrid-hop and dyadic-averaging semantic
identities live in `CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Reduction`. These
definitions are intermediate steps toward the computational UC PKE realization tracked in #8377;
no asymptotic security statement is proved here.

Phase 1 logs prefix replies in reverse order (`SplitP1State.revLog`) and freezes `core` and
`revLog` at the 0-based `split`-th honest-key encryption (`encCount = split`) without duplicating
`CorePKEState`, yielding additive state growth. Phase 2 replays logged replies on the saved coin
tape, injects the 1CCA challenge ciphertext `ct` via `insertTableIfAbsent` (keeping
`(table.lookup ct).isSome = true`, so every subsequent unrecorded decryption miss satisfies
`c ≠ ct`), and forwards post-injection misses to `cca2Phase2Oracle`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.pkeCCA2AdversaryAt`: fixed-split saved-coin `WordCCA2Adversary`.
* `Cslib.Crypto.Protocols.UC.pkeCCA2Adversary`: uniformly split saved-coin `WordCCA2Adversary`
  sampling `split ← ProbComp.sampleDyadicIndex (hops κ)`.

## Main results

* `Cslib.Crypto.Protocols.UC.isPPT_pkeCCA2Adversary`: strict oracle-PPT certificate
  (`Encryption.CCA2AdversaryOf.IsPPT encBits`) for `pkeCCA2Adversary`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 7.2 (p. 28:74).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 12.1 (Attack Game 12.1 and Definition 12.2, pp. 467–468).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped Encryption

namespace UCPKEInternal

/-! ### Reduction-internal phase states and total saved-state codec -/

/-- Phase-1 prefix-logging state instantiated with `CorePKEState` and bit-word challenges. -/
abbrev PKEP1State : Type := SplitP1State CorePKEState (List Bool)

/-- Phase-2 replay state instantiated with `CorePKEState`. -/
abbrev PKEP2State : Type := SplitP2State CorePKEState

/-- Active saved state passed from Phase 1 (`choose`) to Phase 2 (`guess`) when the trigger fires.
-/
structure PKESavedState : Type where
  /-- Challenge public key word. -/
  pk : List Bool
  /-- Sampled auxiliary input word for the lowered tester. -/
  aux : List Bool
  /-- Saved coin tape for deterministic replay. -/
  coins : List Bool
  /-- Frozen pre-trigger core hybrid state. -/
  core : CorePKEState
  /-- Phase-1 oracle replies in forward replay order. -/
  replay : List (List Bool)
  deriving DecidableEq, Repr

/-- Nested pair encoding of `PKESavedState`: bitstrings `pk`, `aux`, `coins`, `encCorePKEState`
`core`, and delimited list of logged bitstring replies `replay`. -/
enc_structure encPKESavedActive : PKESavedState where
  pk : encBits,
  aux : encBits,
  coins : encBits,
  core : encCorePKEState,
  replay : (encList encBits)

/-- Optional wire encoding of the saved reduction state (`none` when the trigger did not fire). -/
abbrev encPKESavedState : Option PKESavedState ↪ List Bool :=
  encSilentOption encPKESavedActive

/-- Total polynomial-time decoder inverting `encPKESavedState`. -/
def decPKESavedState : Decoder encPKESavedState :=
  Decoder.option <|
    (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
      (Decoder.pair decCorePKEState (Decoder.list Decoder.bits))))).map
      (fun ⟨pk, aux, coins, core, replay⟩ => ⟨pk, aux, coins, core, replay⟩)
      (fun s => (s.pk, s.aux, s.coins, s.core, s.replay))
      (fun s => by cases s; rfl)
      (fun _ => encPKESavedActive_apply _)

/-- Phase-1 executable step handler logging prefix replies in reverse and freezing at `split`. -/
@[expose] noncomputable def p1StepBody (E : WordPKEScheme) (C : Finset (Fin 2))
    (decBound : ℕ → List Bool → ℕ) (κ : ℕ) (pk : List Bool) (split : ℕ)
    (req : pkeExecWire.Channel × List Bool) (st : PKEP1State) :
    FunctionOracleComp Unit (List Bool × PKEP1State) :=
  match st.challenge with
  | some _ => pure ([], st)
  | none => match coreTrigger pk split req st.core with
    | some m => pure ([], { st with challenge := some m })
    | none => (fun p : List Bool × CorePKEState =>
        (p.1, { st with core := p.2, revLog := p.1 :: st.revLog })) <$>
        coreExecStep E C decBound κ pk (decide (st.core.encCount < split)) req st.core

/-- Phase-2 executable step handler replaying logged replies, injecting `ct`, and running
post-injection steps without dummy substitution. -/
@[expose] noncomputable def p2StepBody (E : WordPKEScheme) (C : Finset (Fin 2))
    (decBound : ℕ → List Bool → ℕ) (κ : ℕ) (pk ct : List Bool)
    (req : pkeExecWire.Channel × List Bool) (st : PKEP2State) :
    FunctionOracleComp Unit (List Bool × PKEP2State) :=
  match st.replay with
  | r :: rest => pure (r, { st with replay := rest })
  | [] => if st.injected then
      (fun p : List Bool × CorePKEState => (p.1, { st with core := p.2 })) <$>
        coreExecStep E C decBound κ pk false req st.core
    else match coreTriggerNoSplit pk req st.core with
      | some m => let p := coreInject req st.core m ct
        pure (p.1, { injected := true, replay := [], core := p.2 })
      | none => (fun p : List Bool × CorePKEState => (p.1, { st with core := p.2 })) <$>
          coreExecStep E C decBound κ pk false req st.core

/-- Phase-1 (`choose`) program of the fixed-split saved-coin 1CCA reduction adversary. -/
@[expose] noncomputable def p1ChooseSplit (E : WordPKEScheme) (C : Finset (Fin 2))
    (draw : ℕ → ProbComp (List Bool)) (clk : ℕ → List Bool → ℕ)
    (decBound : ℕ → List Bool → ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
    (κ : ℕ) (pk : List Bool) (split : ℕ) :
    FunctionOracleComp Unit (Encryption.ChoiceOut (List Bool)) := do
  let aux ← ProbOracleComp.sample (draw κ)
  let coins ← ProbOracleComp.sample (BitString.sampleList (clk κ aux))
  let inp := encProd encUnary encBits (κ, aux)
  let res ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      (p1StepBody E C decBound κ pk split))
    (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) coins inp)).run ⟨none, [], {}⟩
  match res.2.challenge with
  | some m => pure ({
      msg₀ := m, msg₁ := E.dummy κ m,
      state := encPKESavedState (some {
        pk := pk, aux := aux, coins := coins,
        core := res.2.core, replay := res.2.revLog.reverse }) })
  | none => pure { msg₀ := [], msg₁ := [], state := encPKESavedState none }

/-- Phase-2 (`guess`) program of the saved-coin 1CCA reduction adversary. -/
@[expose] noncomputable def p2Guess (E : WordPKEScheme) (C : Finset (Fin 2))
    (decBound : ℕ → List Bool → ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
    (κ : ℕ) (savedWord ct : List Bool) : FunctionOracleComp Unit Bool :=
  match decPKESavedState.decode savedWord with
  | none => pure false
  | some saved => do
    let inp := encProd encUnary encBits (κ, saved.aux)
    let res ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (p2StepBody E C decBound κ saved.pk ct))
      (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) saved.coins inp)).run
      ⟨false, saved.replay, saved.core⟩
    pure (Decoder.bool.decode res.1)

end UCPKEInternal

open UCPKEInternal

/-! ### Two-phase saved-coin 1CCA adversaries -/

/-- Fixed-split saved-coin 1CCA reduction adversary targeting the `split`-th honest-key encryption.
-/
@[expose] noncomputable def pkeCCA2AdversaryAt (E : WordPKEScheme) (C : Finset (Fin 2))
    (draw : ℕ → ProbComp (List Bool)) (clk : ℕ → List Bool → ℕ) (decBound : ℕ → List Bool → ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
    (split : ℕ) : Encryption.WordCCA2Adversary where
  choose κ pk := p1ChooseSplit E C draw clk decBound machine κ pk split
  guess := p2Guess E C decBound machine

/-- Uniform-split saved-coin 1CCA reduction adversary sampling `split ← sampleDyadicIndex (hops κ)`.
-/
@[expose] noncomputable def pkeCCA2Adversary (E : WordPKEScheme) (C : Finset (Fin 2))
    (draw : ℕ → ProbComp (List Bool)) (clk : ℕ → List Bool → ℕ) (decBound : ℕ → List Bool → ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
    (hops : ℕ → ℕ) : Encryption.WordCCA2Adversary where
  choose κ pk := do
    let split ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex (hops κ))
    if split < hops κ then
      (pkeCCA2AdversaryAt E C draw clk decBound machine split).choose κ pk
    else pure { msg₀ := [], msg₁ := [], state := encPKESavedState none }
  guess := (pkeCCA2AdversaryAt E C draw clk decBound machine 0).guess

/-! ### Strict oracle-PPT certificates -/

private enc_structure encPKEP1State : SplitP1State CorePKEState (List Bool) where
  challenge : (encSilentOption encBits),
  revLog : (encList encBits),
  core : encCorePKEState

private enc_structure encPKEP2State : SplitP2State CorePKEState where
  injected : encBool,
  replay : (encList encBits),
  core : encCorePKEState

attribute [local fun_prop] encCoreStepCall_mk_polyTime computable_pkeCiphertext
  computableInPolyTime_insertTableIfAbsent

/-- Fixed-split Phase-1 challenge input: security parameter, public key, and target split index. -/
private structure P1SplitInput where
  /-- Security parameter `κ` (encoded in unary). -/
  secParam : ℕ
  /-- Challenge public key word. -/
  pk : List Bool
  /-- Target honest-key encryption split index (encoded in unary). -/
  split : ℕ

/-- Framing encoding of `P1SplitInput`: unary `secParam`, `pk`, and unary `split` in field order,
matching `encProd encUnary (encProd encBits encUnary)`. -/
private enc_structure encP1SplitInput : P1SplitInput where
  secParam : encUnary, pk : encBits, split : encUnary

/-- Phase-1 caller state passed to `run_interpret_preprocess_open_of_budget`: fixed-split input,
sampled auxiliary input, and saved coin tape. -/
private structure P1Caller where
  /-- Fixed-split challenge parameters `(κ, pk, split)`. -/
  input : P1SplitInput
  /-- Sampled auxiliary input word for the lowered tester. -/
  aux : List Bool
  /-- Sampled coin tape for the lowered tester. -/
  coins : List Bool

/-- Framing encoding of `P1Caller`: `encP1SplitInput input`, `aux`, and `coins` in field order,
matching `encProd (encProd encUnary (encProd encBits encUnary)) (encProd encBits encBits)`. -/
private enc_structure encP1Caller : P1Caller where
  input : encP1SplitInput, aux : encBits, coins : encBits

/-- Phase-2 caller state passed to `run_interpret_preprocess_open_of_budget`: security parameter,
decoded saved Phase-1 state, and challenge ciphertext. -/
private structure P2Caller where
  /-- Security parameter `κ` (encoded in unary). -/
  secParam : ℕ
  /-- Decoded active saved Phase-1 state. -/
  saved : PKESavedState
  /-- Challenge ciphertext word. -/
  ciphertext : List Bool

/-- Framing encoding of `P2Caller`: unary `secParam`, `encPKESavedActive saved`, and `ciphertext`
in field order, matching `encProd encUnary (encProd encPKESavedActive encBits)`. -/
private enc_structure encP2Caller : P2Caller where
  secParam : encUnary, saved : encPKESavedActive, ciphertext : encBits

private theorem query_budget_of_prep {A Op : Type} [DecidableEq Op] {eA : A ↪ List Bool}
    {m : List Bool × List Bool → FunctionOracleComp Op (List Bool)}
    (hm : IsOraclePPTOn (encProd encBits encBits) encBits m) {prep : A → List Bool × List Bool}
    (hprep : ComputableInPolyTime prep eA (encProd encBits encBits)) :
    ∃ budget : A → ℕ, ComputableInPolyTime budget eA encUnary ∧
      (∀ a, (m (prep a)).IsQueryBounded (budget a)) ∧
      (∀ a, (m (prep a)).QueriesSatisfy fun r => r.2.length ≤ budget a) := by
  obtain ⟨cb, db, hqb⟩ := hm.query_bounds
  refine ⟨fun a => cb * ((encProd encBits encBits (prep a)).length + 1) ^ db, ?_,
    fun a => (hqb (prep a)).1, fun a => (hqb (prep a)).2⟩
  have := (ComputableInPolyTime.encoding_length (encProd encBits encBits)).comp hprep
  realize_ppt

private theorem isOraclePPTOn_p1StepBody {E : WordPKEScheme} (hPPT : E.IsPPT)
    (hLeak : E.LeakagePPT) (C : Finset (Fin 2)) {decBound : ℕ → List Bool → ℕ}
    (hdecB : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encProd encUnary encBits) encUnary) :
    IsOraclePPTOn (encHandlerCall encP1Caller encPKEChan encPKEP1State)
      (encProd encBits encPKEP1State)
      (fun ⟨a, req, st⟩ =>
        p1StepBody E C decBound a.input.secParam a.input.pk a.input.split req st) := by
  have := computable_coreTriggerNoSplit
  have := (isOraclePPTOn_coreExecStep hPPT hLeak C hdecB).preprocess (by
    realize_ppt [encHandlerCall] :
    ComputableInPolyTime
      (fun x : P1Caller × (pkeExecWire.Channel × List Bool) × PKEP1State =>
        (⟨x.1.input.secParam, x.1.input.pk,
          decide (x.2.2.core.encCount < x.1.input.split), x.2.1, x.2.2.core⟩ :
          CoreStepCall))
      (encHandlerCall encP1Caller encPKEChan encPKEP1State) encCoreStepCall)
  realize_ppt [p1StepBody, coreTrigger, encHandlerCall]

private theorem p1StepBody_growth {E : WordPKEScheme} {C : Finset (Fin 2)}
    {decBound : ℕ → List Bool → ℕ} {κ split inC outC : ℕ} {pk : List Bool}
    {req : pkeExecWire.Channel × List Bool} {st res : _}
    (hStep : ∀ p ∈ OracleComp.support
        (coreExecStep E C decBound κ pk (decide (st.core.encCount < split)) req st.core),
      CoreBound inC outC p.2 ∧ p.1.length ≤ outC + inC + 20 ∧
        (encCorePKEState p.2).length ≤ (encCorePKEState st.core).length +
          (10 * inC + 8 * outC + 40))
    (hinv : CoreBound inC outC st.core)
    (hres : res ∈ OracleComp.support (p1StepBody E C decBound κ pk split req st)) :
    CoreBound inC outC res.2.core ∧
      (encPKEP1State res.2).length ≤
        (encPKEP1State st).length + (14 * inC + 12 * outC + 150) := by
  dsimp only [p1StepBody] at hres; cases hch : st.challenge <;> rw [hch] at hres
  · cases htr : coreTrigger pk split req st.core
    · rw [htr, OracleComp.mem_supportWith_map_iff] at hres; rcases hres with ⟨p, hp, rfl⟩
      obtain ⟨hb, hr, hcg⟩ := hStep p hp
      exact ⟨hb, by enc_len [encPKEP1State_apply, hch]⟩
    · rw [htr] at hres; cases OracleComp.eq_of_mem_supportWith_pure hres
      dsimp only [coreTrigger] at htr; split_ifs at htr
      have hmLe := (hinv.p1_len _ _ (pending1_of_coreTriggerNoSplit_eq_some htr).1).2
      exact ⟨hinv, by enc_len [encPKEP1State_apply, hch]⟩
  · cases OracleComp.eq_of_mem_supportWith_pure hres; exact ⟨hinv, Nat.le_add_right _ _⟩

private theorem isOraclePPTOn_p1ChooseSplit {E : WordPKEScheme} (hPPT : E.IsPPT)
    (hLeak : E.LeakagePPT) (C : Finset (Fin 2))
    {draw : ℕ → ProbComp (List Bool)} {clk : ℕ → List Bool → ℕ}
    {decBound : ℕ → List Bool → ℕ}
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
    (hdraw : IsPPTOn encUnary encBits draw)
    (hclk : ComputableInPolyTime (fun p : ℕ × List Bool => clk p.1 p.2)
      (encProd encUnary encBits) encUnary)
    (hdecB : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encProd encUnary encBits) encUnary) :
    IsOraclePPTOn (encProd encUnary (encProd encBits encUnary)) (Encryption.encChoiceOut encBits)
      (fun p => p1ChooseSplit E C draw clk decBound machine p.1 p.2.1 p.2.2) := by
  have hm := machine.isOraclePPTOn_runCoins
  let prep (a : P1Caller) := (a.coins, encProd encUnary encBits (a.input.secParam, a.aux))
  have hprep : ComputableInPolyTime prep encP1Caller (encProd encBits encBits) := by
    realize_ppt [prep]
  obtain ⟨budget, hbudget, hqb1, hqb2⟩ := query_budget_of_prep hm hprep
  obtain ⟨inPoly, outPoly, hinP, houtP, hCore⟩ := coreExecStep_bound_and_growth hPPT hLeak C hdecB
  let inC (a : P1Caller) := inPoly (budget a)
  let outC (a : P1Caller) := outPoly a.input.secParam a.input.pk.length (inC a)
  let growth (a : P1Caller) := 14 * inC a + 12 * outC a + 150
  have hSub := hm.run_interpret_preprocess_open_of_budget (stateEncoding := encPKEP1State)
    (operationEncoding := encPKEChan) (initial := fun _ => (⟨none, [], {}⟩ : PKEP1State))
    (handler := fun a req st =>
      p1StepBody E C decBound a.input.secParam a.input.pk a.input.split req st)
    (growth := growth) hprep (isOraclePPTOn_p1StepBody hPPT hLeak C hdecB) (.const _)
    hbudget hqb1 hqb2 (fun a _ st => CoreBound (inC a) (outC a) st.core)
    (fun _ => ⟨fun _ => nofun, fun _ _ => nofun, fun _ => nofun, Nat.zero_le _, Nat.zero_le _⟩)
    (by have : PolyBounded (fun a => (encP1Caller a).length) inC := by growth_poly
        have := houtP.comp (g := fun a : P1Caller => ((a.input.secParam, a.input.pk.length), inC a))
          (by dsimp; growth_poly)
        growth_poly)
    (fun a _ req st _ hcap hinv res hres => p1StepBody_growth
      (fun p hp => hCore a.input.secParam a.input.pk _ (budget a) (inC a) (outC a) req st.core
        hcap le_rfl le_rfl hinv p hp) hinv hres)
  have _ := hSub.preprocess
    (prepare := fun x : (ℕ × List Bool × ℕ) × List Bool × List Bool =>
      (⟨⟨x.1.1, x.1.2.1, x.1.2.2⟩, x.2.1, x.2.2⟩ : P1Caller)) (by realize_ppt)
  have := hLeak.dummy
  realize_ppt [p1ChooseSplit, encPKESavedState]

/-- Phase-2 step-handler call bundle: caller state, incoming wire request, and Phase-2 state. -/
private structure P2StepCall where
  /-- Outer Phase-2 caller context (`secParam`, `saved`, `ciphertext`). -/
  caller : P2Caller
  /-- Incoming wire channel and payload word. -/
  req : pkeExecWire.Channel × List Bool
  /-- Current Phase-2 adversary state. -/
  state : PKEP2State

/-- Framing encoding of `P2StepCall`: `encP2Caller caller`, `encProd encPKEChan encBits req`,
and `encPKEP2State state` in field order, matching
`encHandlerCall encP2Caller encPKEChan encPKEP2State` bit-for-bit. -/
private enc_structure encP2StepCall : P2StepCall where
  caller : encP2Caller, req : (encProd encPKEChan encBits), state : encPKEP2State

private theorem isOraclePPTOn_p2StepBody {E : WordPKEScheme} (hPPT : E.IsPPT)
    (hLeak : E.LeakagePPT) (C : Finset (Fin 2)) {decBound : ℕ → List Bool → ℕ}
    (hdecB : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encProd encUnary encBits) encUnary) :
    IsOraclePPTOn (encHandlerCall encP2Caller encPKEChan encPKEP2State)
      (encProd encBits encPKEP2State)
      (fun ⟨a, req, st⟩ => p2StepBody E C decBound a.secParam a.saved.pk a.ciphertext req st) := by
  have h : IsOraclePPTOn encP2StepCall (encProd encBits encPKEP2State)
      (fun x =>
        if x.state.replay.isEmpty then
          if x.state.injected then
            (fun p : List Bool × CorePKEState => (p.1, { x.state with core := p.2 })) <$>
              coreExecStep E C decBound x.caller.secParam x.caller.saved.pk false x.req
                x.state.core
          else match coreTriggerNoSplit x.caller.saved.pk x.req x.state.core with
            | some m =>
              let p := coreInject x.req x.state.core m x.caller.ciphertext
              pure (p.1, { injected := true, replay := [], core := p.2 })
            | none =>
              (fun p : List Bool × CorePKEState => (p.1, { x.state with core := p.2 })) <$>
                coreExecStep E C decBound x.caller.secParam x.caller.saved.pk false x.req
                  x.state.core
        else pure (x.state.replay.headD [],
          { x.state with replay := x.state.replay.tail })) := by
    have := computable_coreTriggerNoSplit
    have := (isOraclePPTOn_coreExecStep hPPT hLeak C hdecB).preprocess (by
      realize_ppt :
      ComputableInPolyTime
        (fun x : P2StepCall =>
          (⟨x.caller.secParam, x.caller.saved.pk, false, x.req, x.state.core⟩ : CoreStepCall))
        encP2StepCall encCoreStepCall)
    have : ComputableInPolyTime (fun l : List (List Bool) => l.headD []) (encList encBits)
        encBits := ComputableInPolyTime.listHeadDWithInput .id' (.const [])
    realize_ppt [coreInject]
  have hstruct : IsOraclePPTOn encP2StepCall (encProd encBits encPKEP2State)
      (fun x => p2StepBody E C decBound x.caller.secParam x.caller.saved.pk x.caller.ciphertext
        x.req x.state) :=
    h.congr fun ⟨_, _, ⟨_, rep, _⟩⟩ _ _ _ => by cases rep <;> rfl
  exact hstruct.preprocess
    (prepare := fun p : P2Caller × (pkeExecWire.Channel × List Bool) × PKEP2State =>
      (⟨p.1, p.2.1, p.2.2⟩ : P2StepCall))
    (by realize_ppt [encHandlerCall])

private theorem p2StepBody_growth {E : WordPKEScheme} {C : Finset (Fin 2)}
    {decBound : ℕ → List Bool → ℕ} {κ inC outC : ℕ} {pk ct : List Bool}
    {req : pkeExecWire.Channel × List Bool} {st : PKEP2State} {res : List Bool × PKEP2State}
    (hct : ct.length + 3 ≤ outC)
    (hStep : ∀ p ∈ OracleComp.support (coreExecStep E C decBound κ pk false req st.core),
      CoreBound inC outC p.2 ∧ p.1.length ≤ outC + inC + 20 ∧
        (encCorePKEState p.2).length ≤ (encCorePKEState st.core).length +
          (10 * inC + 8 * outC + 40))
    (hinv : CoreBound inC outC st.core)
    (hres : res ∈ OracleComp.support (p2StepBody E C decBound κ pk ct req st)) :
    CoreBound inC outC res.2.core ∧
      (encPKEP2State res.2).length ≤
        (encPKEP2State st).length + (10 * inC + 8 * outC + 4 * ct.length + 60) := by
  rcases st with ⟨inj, _ | ⟨w, rep⟩, core⟩ <;> dsimp only [p2StepBody] at hStep hinv hres
  · have hstep (p : List Bool × CorePKEState)
        (hp : p ∈ OracleComp.support (coreExecStep E C decBound κ pk false req core)) :
        CoreBound inC outC p.2 ∧ (encPKEP2State ⟨inj, [], p.2⟩).length ≤
          (encPKEP2State ⟨inj, [], core⟩).length + (10 * inC + 8 * outC + 4 * ct.length + 60) := by
      obtain ⟨hb, _, hcg⟩ := hStep p hp
      exact ⟨hb, by enc_len [encPKEP2State_apply]⟩
    cases inj <;> simp only [Bool.false_eq_true, ↓reduceIte] at hres
    · cases htr : coreTriggerNoSplit pk req core <;> rw [htr] at hres
      · rcases OracleComp.mem_supportWith_map_iff.mp hres with ⟨p, hp, rfl⟩; exact hstep p hp
      · cases OracleComp.eq_of_mem_supportWith_pure hres
        obtain ⟨hs', hcg⟩ := coreBound_coreInject hinv (c := ct)
          (hinv.p1_len _ _ (pending1_of_coreTriggerNoSplit_eq_some htr).1).2 hct req
        exact ⟨hs', by enc_len [encPKEP2State_apply]⟩
    · rcases OracleComp.mem_supportWith_map_iff.mp hres with ⟨p, hp, rfl⟩; exact hstep p hp
  · cases OracleComp.eq_of_mem_supportWith_pure hres
    exact ⟨hinv, by enc_len [encPKEP2State_apply]⟩

private theorem isOraclePPTOn_p2Guess {E : WordPKEScheme} (hPPT : E.IsPPT) (hLeak : E.LeakagePPT)
    (C : Finset (Fin 2)) {decBound : ℕ → List Bool → ℕ}
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
    (hdecB : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encProd encUnary encBits) encUnary) :
    IsOraclePPTOn Encryption.encGuessInput encBool
      (fun p => p2Guess E C decBound machine p.1 p.2.1 p.2.2) := by
  have hm := machine.isOraclePPTOn_runCoins
  let prep (a : P2Caller) := (a.saved.coins, encProd encUnary encBits (a.secParam, a.saved.aux))
  have hprep : ComputableInPolyTime prep encP2Caller (encProd encBits encBits) := by
    realize_ppt [prep]
  obtain ⟨budget, hbudget, hqb1, hqb2⟩ := query_budget_of_prep hm hprep
  obtain ⟨inPoly, outPoly, hinP, houtP, hCore⟩ := coreExecStep_bound_and_growth hPPT hLeak C hdecB
  let cL (a : P2Caller) := (encCorePKEState a.saved.core).length
  let inC (a : P2Caller) := inPoly (budget a) + cL a
  let outC (a : P2Caller) :=
    outPoly a.secParam a.saved.pk.length (inC a) + cL a + a.ciphertext.length + 10
  let growth (a : P2Caller) := 10 * inC a + 8 * outC a + 4 * a.ciphertext.length + 60
  have hSub := hm.run_interpret_preprocess_open_of_budget (State := PKEP2State)
    (input := encP2Caller) (stateEncoding := encPKEP2State) (operationEncoding := encPKEChan)
    (growth := growth) (initial := fun a => ⟨false, a.saved.replay, a.saved.core⟩)
    (handler := fun a req st => p2StepBody E C decBound a.secParam a.saved.pk a.ciphertext req st)
    hprep (isOraclePPTOn_p2StepBody hPPT hLeak C hdecB) (by realize_ppt) hbudget hqb1 hqb2
    (fun a _ st => CoreBound (inC a) (outC a) st.core)
    (fun a => (coreBound_of_encCore a.saved.core).mono (Nat.le_add_left _ _)
      (by dsimp only [outC, cL]; omega))
    (by have : PolyBounded (fun a => (encP2Caller a).length) cL := PolyBounded.self.mono
          fun ⟨_, _, _⟩ => by
            enc_len [encP2Caller_apply, cL, encPKESavedActive_apply]
        have : PolyBounded (fun a => (encP2Caller a).length) inC := by growth_poly
        have := houtP.comp (g := fun a : P2Caller => ((a.secParam, a.saved.pk.length), inC a))
          (by dsimp; growth_poly)
        growth_poly)
    (fun a _ req st _ hcap hinv res hres => p2StepBody_growth (by dsimp only [outC]; omega)
      (fun p hp => hCore a.secParam a.saved.pk false (budget a) (inC a) (outC a) req st.core hcap
        (Nat.le_add_right _ _) (by dsimp only [outC]; omega) hinv p hp) hinv hres)
  have _ := hSub.preprocess
    (prepare := fun x : ℕ × PKESavedState × List Bool => (⟨x.1, x.2.1, x.2.2⟩ : P2Caller))
    (by realize_ppt)
  realize_ppt [p2Guess, Encryption.encGuessInput]

/-- Strict oracle-PPT certificate for the uniform-split reduction adversary `pkeCCA2Adversary`
given any finite-control saved-coin tester `machine` and polynomial-time `draw`, `clk`,
`decBound`, and `hops`. -/
theorem isPPT_pkeCCA2Adversary {E : WordPKEScheme} (hPPT : E.IsPPT) (hLeak : E.LeakagePPT)
    (C : Finset (Fin 2)) {draw : ℕ → ProbComp (List Bool)} {clk : ℕ → List Bool → ℕ}
    {decBound : ℕ → List Bool → ℕ}
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
    {hops : ℕ → ℕ} (hdraw : IsPPTOn encUnary encBits draw)
    (hclk : ComputableInPolyTime (fun p : ℕ × List Bool => clk p.1 p.2)
      (encProd encUnary encBits) encUnary)
    (hdecB : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encProd encUnary encBits) encUnary)
    (hhops : ComputableInPolyTime hops encUnary encUnary) :
    (pkeCCA2Adversary E C draw clk decBound machine hops).IsPPT := by
  unfold pkeCCA2Adversary pkeCCA2AdversaryAt
  refine ⟨?_, isOraclePPTOn_p2Guess hPPT hLeak C machine hdecB⟩
  have := isPPTOn_sampleDyadicIndex hhops
  have := isOraclePPTOn_p1ChooseSplit hPPT hLeak C machine hdraw hclk hdecB
  realize_ppt

end Cslib.Crypto.Protocols.UC
