/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Replay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# UC Public-Key Encryption: Core Single-Step Handler and PPT Certificate

Internal proof plumbing under `Cslib.Crypto.Protocols.UC.UCPKEInternal` defining the executable
single-step handler `coreExecStep` shared by both phases of the saved-coin 1CCA hybrid reduction in
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Adversary`, together with its trigger
detector `coreTriggerNoSplit`, challenge injector `coreInject`, and uniform strict oracle-PPT
certificate `isOraclePPTOn_coreExecStep`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 7.2 (p. 28:74).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 12.1 (Attack Game 12.1 and Definition 12.2, pp. 467–468).
-/

public section

namespace Cslib.Crypto.Protocols.UC.UCPKEInternal

open Cslib.Probability Turing.MultiTapeTM

/-! ### Named encodings -/

/-- Binary encoding of the two-channel execution wire tag `Unit ⊕ Unit`. -/
abbrev encPKEChan : pkeExecWire.Channel ↪ List Bool := encSum encUnit encUnit

/-- Framed pair encoding of a channel-tagged word request `(channel, word)`. -/
abbrev encPKEReq : pkeExecWire.Channel × List Bool ↪ List Bool := encProd encPKEChan encBits

/-- Framed tuple encoding of the trigger input `(pk, req, state)`. -/
abbrev encCoreTrigIn :
    List Bool × (pkeExecWire.Channel × List Bool) × CorePKEState ↪ List Bool :=
  encProd encBits (encProd encPKEReq encCorePKEState)

/-- Call record passed to the executable single-step handler `coreExecStep`. -/
structure CoreStepCall : Type where
  /-- Security parameter encoded in unary. -/
  κ : ℕ
  /-- Challenge public key word. -/
  pk : List Bool
  /-- Whether honest-key encryptions substitute `E.dummy κ m`. -/
  useDummy : Bool
  /-- Lowered execution channel and request word. -/
  req : pkeExecWire.Channel × List Bool
  /-- Current secret-key-free core hybrid state. -/
  state : CorePKEState

/-- Nested pair encoding of `CoreStepCall`: unary `κ` (`encUnary`), bitstring `pk`, 1-bit
`useDummy`, lowered channel-request `req`, and `encCorePKEState` state. -/
enc_structure encCoreStepCall : CoreStepCall where
  κ : encUnary,
  pk : encBits,
  useDummy : encBool,
  req : encPKEReq,
  state : encCorePKEState

/-! ### Trigger predicates, challenge injection, and shared executable handler -/

/-- Encoded network acknowledgement reply `Sum.inr ()`. -/
@[expose] def pkeAckWord : List Bool := pkeRealNetPort.reply (.inr ())

/-- Encoded empty party reply `none`. -/
@[expose] def pkeEmptyPartyWord : List Bool := pkePartyPort.reply none

/-- Encoded empty routed-party reply `Sum.inl none`. -/
@[expose] def pkeEmptyNetPartyWord : List Bool := pkeRealNetPort.reply (.inl none)

/-- Test whether `req` is the network delivery request coded by `b` (`false` for `deliver0`,
`true` for `deliver1`). -/
@[expose] def isDeliverReq (b : Bool) (req : pkeExecWire.Channel × List Bool) : Bool :=
  match req.1 with
  | .inl () => false
  | .inr () => match pkeRealNetPort.queryDecoder.decode req.2 with
    | .inr nq => pkeNetQEquiv nq == b
    | .inl _ => false

/-- Trigger predicate ignoring `encCount`: fires on `deliver1` when an honest-key encryption of `m`
is pending. -/
def coreTriggerNoSplit (pk : List Bool) (req : pkeExecWire.Channel × List Bool)
    (s : CorePKEState) : Option (List Bool) :=
  if isDeliverReq true req then
    match s.pending1 with
    | some (pk', m) => if s.keyInstalled && (pk == pk') then some m else none
    | none => none
  else none

/-- Split-gated trigger predicate firing on the `split`-th honest-key encryption delivery. -/
@[expose] def coreTrigger (pk : List Bool) (split : ℕ) (req : pkeExecWire.Channel × List Bool)
    (s : CorePKEState) : Option (List Bool) :=
  if s.encCount == split then coreTriggerNoSplit pk req s else none

/-- Inject the challenge ciphertext `ct` for message `m` into `CorePKEState` on `deliver1`. -/
@[expose] def coreInject (_req : pkeExecWire.Channel × List Bool) (s : CorePKEState)
    (m ct : List Bool) : List Bool × CorePKEState :=
  (pkeRealNetPort.reply (.inr ()), { s with
    pending1 := none, ready1 := some (.ciphertext ct)
    table := insertTableIfAbsent s.table ct m, encCount := s.encCount + 1 })

/-- Executable word-level transition for non-delivery (party and routed-party) requests. -/
@[expose] def corePartyWordStep (E : WordPKEScheme) (C : Finset (Fin 2)) (κ : ℕ)
    (req : pkeExecWire.Channel × List Bool) (s : CorePKEState) : List Bool × CorePKEState :=
  match req.1 with
  | .inl () =>
    let q := pkePartyPort.queryDecoder.decode req.2
    if q.1 ∈ C then (pkeEmptyPartyWord, s)
    else let res := corePartyStep (E.validMsg κ) q.1 q.2 s; (pkePartyPort.reply res.1, res.2)
  | .inr () => match pkeRealNetPort.queryDecoder.decode req.2 with
    | .inl q =>
      if q.1 ∈ C then
        let res := corePartyStep (E.validMsg κ) q.1 q.2 s
        (pkeRealNetPort.reply (.inl res.1), res.2)
      else (pkeEmptyNetPartyWord, s)
    | .inr _ => (pkeAckWord, s)

/-- Executable word-level `deliver0` handler delegating unrecorded decryption misses to the 1CCA
decryption oracle, truncated to `decBound κ c` bits. -/
@[expose] noncomputable def coreDeliver0 (decBound : ℕ → List Bool → ℕ) (κ : ℕ) (pk : List Bool)
    (s : CorePKEState) : FunctionOracleComp Unit (List Bool × CorePKEState) :=
  match s.pending0 with
  | none => pure (pkeAckWord, s)
  | some .keyGen => pure (pkeAckWord,
      { s with keyInstalled := true, pending0 := none, ready0 := some (.publicKey pk) })
  | some (.decrypt c) =>
    if (s.table.lookup c).isSome then
      pure (pkeAckWord, { s with pending0 := none, ready0 := some (.decryptTable c) })
    else if s.keyInstalled then
      (fun w => (pkeAckWord, { s with
        pending0 := none
        ready0 := some (.plaintext ((Decoder.option Decoder.bits).decode w)) })) <$>
        (List.take (decBound κ c) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), c))
    else pure (pkeAckWord, { s with pending0 := none, ready0 := some (.plaintext none) })

/-- Executable word-level `deliver1` handler encrypting `E.dummy κ m` when `useDummy = true` on
honest-key deliveries. -/
@[expose] noncomputable def coreDeliver1 (E : WordPKEScheme) (κ : ℕ) (pk : List Bool)
    (useDummy : Bool) (s : CorePKEState) : FunctionOracleComp Unit (List Bool × CorePKEState) :=
  match s.pending1 with
  | none => pure (pkeAckWord, s)
  | some (pk', m) =>
    if s.keyInstalled && (pk == pk') then
      (fun c => (pkeAckWord, { s with
        pending1 := none, ready1 := some (.ciphertext c)
        table := insertTableIfAbsent s.table c m, encCount := s.encCount + 1 })) <$>
        ProbOracleComp.sample (E.encrypt κ pk' (if useDummy then E.dummy κ m else m))
    else
      (fun c => (pkeAckWord, { s with pending1 := none, ready1 := some (.ciphertext c) })) <$>
        ProbOracleComp.sample (E.encrypt κ pk' m)

/-- Executable single-step handler dispatching `deliver0`, `deliver1`, and party requests. -/
@[expose] noncomputable def coreExecStep (E : WordPKEScheme) (C : Finset (Fin 2))
    (decBound : ℕ → List Bool → ℕ) (κ : ℕ) (pk : List Bool) (useDummy : Bool)
    (req : pkeExecWire.Channel × List Bool) (s : CorePKEState) :
    FunctionOracleComp Unit (List Bool × CorePKEState) :=
  if isDeliverReq false req then coreDeliver0 decBound κ pk s
  else if isDeliverReq true req then coreDeliver1 E κ pk useDummy s
  else pure (corePartyWordStep E C κ req s)

/-- When `coreTriggerNoSplit` fires with `some m`, `(pk, m)` is pending and the key is installed. -/
theorem pending1_of_coreTriggerNoSplit_eq_some {pk : List Bool}
    {req : pkeExecWire.Channel × List Bool} {s : CorePKEState} {m : List Bool}
    (h : coreTriggerNoSplit pk req s = some m) :
    s.pending1 = some (pk, m) ∧ s.keyInstalled = true := by
  unfold coreTriggerNoSplit at h; split_ifs at h
  rcases hp : s.pending1 with _ | ⟨pk', m'⟩
  · simp [hp] at h
  · rw [hp] at h; dsimp only at h; split_ifs at h with hhon
    cases h; obtain ⟨hki, hpk⟩ := Bool.and_eq_true_iff.mp hhon
    exact ⟨by rw [eq_of_beq hpk], hki⟩

/-- Channel-expanded characterization of `coreTriggerNoSplit`. -/
theorem coreTriggerNoSplit_eq_of_channel (pk : List Bool) (ch : pkeExecWire.Channel)
    (w : List Bool) (s : CorePKEState) :
    coreTriggerNoSplit pk (ch, w) s =
      match (ch : Unit ⊕ Unit) with
      | .inl () => none
      | .inr () => match pkeRealNetPort.queryDecoder.decode w with
        | .inr .deliver1 => match s.pending1 with
          | some (pk', m) => if s.keyInstalled && (pk == pk') then some m else none
          | none => none
        | _ => none := by
  rcases ch with ⟨⟩ | ⟨⟩
  · unfold coreTriggerNoSplit isDeliverReq; rfl
  · unfold coreTriggerNoSplit isDeliverReq
    cases pkeRealNetPort.queryDecoder.decode w with
    | inl _ => rfl
    | inr nq => cases nq <;> rfl

/-! ### Polynomial-time certificates -/

private abbrev encPKEInSum :
    Unit ⊕ (List Bool × List Bool) ⊕ List Bool ⊕ Unit ↪ List Bool :=
  encSum encUnit (encSum (encProd encBits encBits) (encSum encBits encUnit))
private abbrev encPKEOutSum : List Bool ⊕ List Bool ⊕ Option (List Bool) ↪ List Bool :=
  encSum encBits (encSum encBits (encSilentOption encBits))

private def pkeInToSum : PKEInput → Unit ⊕ (List Bool × List Bool) ⊕ List Bool ⊕ Unit
  | .keyGen => .inl () | .encrypt pk m => .inr (.inl (pk, m))
  | .decrypt c => .inr (.inr (.inl c)) | .poll => .inr (.inr (.inr ()))

private def pkeOutOfSum : List Bool ⊕ List Bool ⊕ Option (List Bool) → PKEOutput
  | .inl pk => .publicKey pk | .inr (.inl c) => .ciphertext c | .inr (.inr m?) => .plaintext m?

@[local fun_prop]
private theorem computable_pkeInToSum :
    ComputableInPolyTime pkeInToSum pkeInputPort.query encPKEInSum :=
  .of_eq fun x => by cases x <;> rfl

@[local fun_prop]
private theorem computable_pkeOutOfSum :
    ComputableInPolyTime pkeOutOfSum encPKEOutSum pkeInputPort.reply :=
  .of_eq fun x => by rcases x with _ | _ | _ <;> rfl

@[local fun_prop]
private theorem computable_pkePending0To :
    ComputableInPolyTime pkePending0Equiv encPKEPending0 (encSum encUnit encBits) :=
  .of_eq fun _ => rfl

@[local fun_prop]
private theorem computable_pkePending0Of :
    ComputableInPolyTime pkePending0Equiv.symm (encSum encUnit encBits) encPKEPending0 :=
  .of_eq fun _ => by simp [encPKEPending0]

@[local fun_prop]
private theorem computable_pkeReady0To :
    ComputableInPolyTime pkeReady0Equiv encPKEReady0 encPKEOutSum :=
  .of_eq fun _ => rfl

@[local fun_prop]
private theorem computable_pkeReady0Of :
    ComputableInPolyTime pkeReady0Equiv.symm encPKEOutSum encPKEReady0 :=
  .of_eq fun _ => by simp [encPKEReady0]

/-- `PKEOutput.ciphertext` is computable in polynomial time under `pkeInputPort.reply`. -/
@[local fun_prop]
theorem computable_pkeCiphertext :
    ComputableInPolyTime PKEOutput.ciphertext encBits pkeInputPort.reply := by
  change ComputableInPolyTime (fun c => pkeOutOfSum (.inr (.inl c))) encBits pkeInputPort.reply
  realize_ppt

attribute [local fun_prop] computableInPolyTime_insertTableIfAbsent

private theorem computable_pkeInputCases {γ β : Type} {enc : γ ↪ List Bool}
    {encOut : β ↪ List Bool} {inp : γ → PKEInput}
    (hinp : ComputableInPolyTime inp enc pkeInputPort.query)
    {fKG : γ → β} {fEnc : γ → List Bool × List Bool → β}
    {fDec : γ → List Bool → β} {fPoll : γ → β}
    (hKG : ComputableInPolyTime fKG enc encOut)
    (hEnc : ComputableInPolyTime (fun p : γ × List Bool × List Bool => fEnc p.1 p.2)
      (encProd enc (encProd encBits encBits)) encOut)
    (hDec : ComputableInPolyTime (fun p : γ × List Bool => fDec p.1 p.2)
      (encProd enc encBits) encOut)
    (hPoll : ComputableInPolyTime fPoll enc encOut) :
    ComputableInPolyTime (fun a => match inp a with
      | .keyGen => fKG a | .encrypt pk m => fEnc a (pk, m)
      | .decrypt c => fDec a c | .poll => fPoll a) enc encOut := by
  have hsub : ComputableInPolyTime (fun a => match pkeInToSum (inp a) with
      | .inl () => fKG a | .inr (.inl pm) => fEnc a pm
      | .inr (.inr (.inl c)) => fDec a c | .inr (.inr (.inr ())) => fPoll a) enc encOut := by
    realize_ppt
  exact hsub.of_enc_eq fun a => by cases inp a <;> rfl

/-- Exhaustive two-branch case split for `pkeExecWire.Channel`. -/
theorem pkeChan_eq (ch : pkeExecWire.Channel) : ch = Sum.inl () ∨ ch = Sum.inr () := by
  rcases ch with ⟨⟩ | ⟨⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

@[local fun_prop]
private theorem computable_isDeliverReq (b : Bool) :
    ComputableInPolyTime (isDeliverReq b) encPKEReq encBool := by
  have : ComputableInPolyTime (pkeNetQEquiv : PKENetQ → Bool) pkeNetPort.query encBool :=
    .of_eq fun _ => rfl
  realize_ppt [isDeliverReq, encPKEReq, encPKEChan, pkeRealNetPort, WordPort.sum]

/-- `coreTriggerNoSplit` is computable in polynomial time under `encCoreTrigIn`. -/
theorem computable_coreTriggerNoSplit :
    ComputableInPolyTime (fun p => coreTriggerNoSplit p.1 p.2.1 p.2.2)
      encCoreTrigIn (encSilentOption encBits) := by
  realize_ppt [coreTriggerNoSplit, encCoreTrigIn]

private def corePoll0 (s : CorePKEState) : Option PKEOutput :=
  s.ready0.elim none fun r => Sum.elim (fun pk => some (pkeOutOfSum (.inl pk)))
    (Sum.elim (fun c => some (pkeOutOfSum (.inr (.inr (s.table.lookup c)))))
      (fun m? => some (pkeOutOfSum (.inr (.inr m?))))) (pkeReady0Equiv r)

@[local fun_prop]
private theorem computable_corePoll0 :
    ComputableInPolyTime corePoll0 encCorePKEState pkePartyPort.reply := by
  have := ComputableInPolyTime.listLookup encBits encBits
  realize_ppt [corePoll0, pkePartyPort, WordPort.party]

/-- Input bundle for the party-port transition `corePartyStep`. -/
private structure CorePartyStepIn where
  /-- Security parameter `κ` (unary `encUnary`). -/
  secParam : ℕ
  /-- Party index (`0` receiver, `1` sender; `encFinEnum (Fin 2)`). -/
  party : Fin 2
  /-- Party input query (`pkeInputPort.query`). -/
  input : PKEInput
  /-- Current `CorePKEState` (`encCorePKEState`). -/
  state : CorePKEState

/-- Purely private flat right-nested encoding of `CorePartyStepIn`: framed unary `secParam`, framed
`encFinEnum (Fin 2)` `party`, framed `pkeInputPort.query` `input`, then `encCorePKEState` `state`.
-/
private enc_structure encCorePartyStepIn : CorePartyStepIn where
  secParam : encUnary,
  party : (encFinEnum (Fin 2)),
  input : pkeInputPort.query,
  state : encCorePKEState

private theorem computable_corePartyStep {E : WordPKEScheme} (hLeak : E.LeakagePPT) :
    ComputableInPolyTime
      (fun p : CorePartyStepIn => corePartyStep (E.validMsg p.secParam) p.party p.input p.state)
      encCorePartyStepIn (encProd pkePartyPort.reply encCorePKEState) := by
  let eOut := encProd pkePartyPort.reply encCorePKEState
  have hParty0 : ComputableInPolyTime (fun p : CorePartyStepIn =>
      corePartyStep (E.validMsg p.secParam) 0 p.input p.state) encCorePartyStepIn eOut := by
    refine (computable_pkeInputCases (enc := encCorePartyStepIn) (encOut := eOut)
      (inp := CorePartyStepIn.input)
      (fKG := fun p => (none, { p.state with
        pending0 := if !p.state.keyInstalled && !p.state.pending0.isSome
          then some PKEPending0.keyGen else p.state.pending0 }))
      (fEnc := fun p _ => (none, p.state))
      (fDec := fun p c => (none, { p.state with
        pending0 := if p.state.keyInstalled && !p.state.pending0.isSome
          then some (pkePending0Equiv.symm (.inr c)) else p.state.pending0 }))
      (fPoll := fun p => (corePoll0 p.state, p.state))
      (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt)).of_enc_eq fun ⟨_, _, x, s⟩ => by
        cases x with
        | keyGen | decrypt _ =>
          rcases s with ⟨ki, p0, _, _, _, _, _⟩
          cases ki <;> cases p0 <;> rfl
        | encrypt _ _ => simp only [corePartyStep, ↓reduceIte]
        | poll => rcases hr : s.ready0 with _ | (_ | _ | _) <;>
            simp [corePartyStep, corePoll0, hr, pkeReady0Equiv, pkeOutOfSum]
  have hParty1 : ComputableInPolyTime (fun p : CorePartyStepIn =>
      corePartyStep (E.validMsg p.secParam) 1 p.input p.state) encCorePartyStepIn eOut := by
    have := hLeak.validMsg
    refine (computable_pkeInputCases (enc := encCorePartyStepIn) (encOut := eOut)
      (inp := CorePartyStepIn.input)
      (fKG := fun p => (none, p.state))
      (fEnc := fun p pm => (none, { p.state with
        pending1 := if !p.state.pending1.isSome && E.validMsg p.secParam pm.2
          then some pm else p.state.pending1 }))
      (fDec := fun p _ => (none, p.state))
      (fPoll := fun p => (p.state.ready1, p.state))
      (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt)).of_enc_eq fun ⟨κ, _, x, s⟩ => by
        cases x with
        | encrypt _ m =>
          rcases s with ⟨_, _, _, p1, _, _, _⟩
          cases p1 <;> cases hvm : E.validMsg κ m <;> simp [corePartyStep, hvm]
        | keyGen | decrypt _ | poll => simp only [corePartyStep, one_ne_zero, ↓reduceIte]
  exact ComputableInPolyTime.finite_cases (tagEncoding := encFinEnum (Fin 2))
    (tag := CorePartyStepIn.party)
    (branch := fun j (p : CorePartyStepIn) =>
      corePartyStep (E.validMsg p.secParam) j p.input p.state)
    (by realize_ppt) fun j => by fin_cases j <;> assumption

private theorem computable_corePartyWordStep {E : WordPKEScheme} (hLeak : E.LeakagePPT)
    (C : Finset (Fin 2)) :
    ComputableInPolyTime
      (fun c : CoreStepCall => corePartyWordStep E C c.κ c.req c.state)
      encCoreStepCall (encProd encBits encCorePKEState) := by
  have _ : ComputableInPolyTime
      (fun p : CoreStepCall × (Fin 2 × PKEInput) =>
        corePartyStep (E.validMsg p.1.κ) p.2.1 p.2.2 p.1.state)
      (encProd encCoreStepCall pkePartyPort.query)
      (encProd pkePartyPort.reply encCorePKEState) :=
    (computable_corePartyStep hLeak).comp'
      (g := fun p : CoreStepCall × (Fin 2 × PKEInput) =>
        (⟨p.1.κ, p.2.1, p.2.2, p.1.state⟩ : CorePartyStepIn))
      (by realize_ppt [pkePartyPort, WordPort.party])
  exact (ComputableInPolyTime.finite_cases (tagEncoding := encPKEChan)
    (tag := fun c : CoreStepCall => c.req.1)
    (branch := fun ch c => corePartyWordStep E C c.κ (ch, c.req.2) c.state)
    (by realize_ppt) fun ch => by
      rcases pkeChan_eq ch with rfl | rfl <;>
        realize_ppt [corePartyWordStep, pkeRealNetPort, WordPort.sum]).of_enc_eq
    fun _ => rfl

private theorem isOraclePPTOn_coreDeliver0 {decBound : ℕ → List Bool → ℕ}
    (hdecB : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encProd encUnary encBits) encUnary) :
    IsOraclePPTOn encCoreStepCall (encProd encBits encCorePKEState)
      (fun c => coreDeliver0 decBound c.κ c.pk c.state) := by
  have h : IsOraclePPTOn encCoreStepCall (encProd encBits encCorePKEState)
      (fun c => match c.state.pending0 with
        | none => pure (pkeAckWord, c.state)
        | some p0 => match pkePending0Equiv p0 with
          | .inl () => pure (pkeAckWord,
              { c.state with
                keyInstalled := true, pending0 := none
                ready0 := some (pkeReady0Equiv.symm (.inl c.pk)) })
          | .inr c' =>
            if (c.state.table.lookup c').isSome then
              pure (pkeAckWord,
                { c.state with
                  pending0 := none
                  ready0 := some (pkeReady0Equiv.symm (.inr (.inl c'))) })
            else if c.state.keyInstalled then
              (fun w => (pkeAckWord,
                { c.state with
                  pending0 := none
                  ready0 := some (pkeReady0Equiv.symm
                    (.inr (.inr ((Decoder.option Decoder.bits).decode w)))) })) <$>
                (List.take (decBound c.κ c') <$>
                  ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), c'))
            else pure (pkeAckWord,
              { c.state with pending0 := none, ready0 := some (.plaintext none) })) := by
    have := ComputableInPolyTime.listLookup encBits encBits
    realize_ppt
  exact h.congr fun ⟨_, _, _, _, ⟨_, p0, _, _, _, _, _⟩⟩ _ _ _ => by
    rcases p0 with _ | (_ | _) <;> rfl

private theorem isOraclePPTOn_coreDeliver1 {E : WordPKEScheme} (hPPT : E.IsPPT)
    (hLeak : E.LeakagePPT) :
    IsOraclePPTOn encCoreStepCall (encProd encBits encCorePKEState)
      (fun c => coreDeliver1 E c.κ c.pk c.useDummy c.state) := by
  have := hPPT.encrypt
  have := hLeak.dummy
  realize_ppt [coreDeliver1]

/-- Uniform strict oracle-PPT certificate for `coreExecStep`. -/
theorem isOraclePPTOn_coreExecStep {E : WordPKEScheme} (hPPT : E.IsPPT)
    (hLeak : E.LeakagePPT) (C : Finset (Fin 2)) {decBound : ℕ → List Bool → ℕ}
    (hdecB : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encProd encUnary encBits) encUnary) :
    IsOraclePPTOn encCoreStepCall (encProd encBits encCorePKEState)
      (fun c => coreExecStep E C decBound c.κ c.pk c.useDummy c.req c.state) := by
  have := isOraclePPTOn_coreDeliver0 hdecB
  have := isOraclePPTOn_coreDeliver1 hPPT hLeak
  have := computable_corePartyWordStep hLeak C
  realize_ppt [coreExecStep]

end Cslib.Crypto.Protocols.UC.UCPKEInternal
