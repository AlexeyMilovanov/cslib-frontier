/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.RealIdealAE
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.ProtocolPPT
import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Protocols.UC.PPT.Link
import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Direct `1:1` Reduction and Strict Oracle-PPT Witness for UC Symmetric AE

This module defines the honest-case (`C = ∅`) reduction adversary `ucToAEAdversary` from the UC
execution of `aeProtocol E` / `faeFixedLen` to `SymmetricCipher.RealIdealAE` and proves its
uniform strict oracle-PPT certificate `isOraclePPT_ucToAEAdversary` in this library's word-port
UC model.

## Main definitions

* `Cslib.Crypto.Protocols.UC.aeExecWire`: combined execution word interface for the absorbed real
  symmetric AE environment.
* `Cslib.Crypto.Protocols.UC.decodeFixedLenOpt`: length-checked decoder for truncated
  `encSilentOption encBits` decryption-oracle replies.
* `Cslib.Crypto.Protocols.UC.AERedState`, `Cslib.Crypto.Protocols.UC.aeReplyCap`,
  `Cslib.Crypto.Protocols.UC.aeReductionHandler`, `Cslib.Crypto.Protocols.UC.ucToAEAdversary`:
  direct `1:1` reduction to `SymmetricCipher.RealIdealAE`.

## Main results

* `Cslib.Crypto.Protocols.UC.decodeFixedLenOpt_take_encOption`: exact truncation-decoding identity.
* `Cslib.Crypto.Protocols.UC.isOraclePPT_ucToAEAdversary`: uniform strict oracle-PPT certificate
  for `ucToAEAdversary` under `A.IsPPT`, `Z.IsPPT`, `Computational.AdversaryCap`, and
  `IsPPTOn encUnary encBits draw`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM UCSymmetricAEInternal

/-! ### Execution wire interface and truncated reply decoding -/

/-- Combined execution word interface for the absorbed real symmetric AE environment. -/
abbrev aeExecWire :
    WordInterface (execSpec 2 AEInput AEOutput
      (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR)) :=
  WordInterface.exec aePartyPort aeRealNetPort

/-- Decode a truncated `encSilentOption encBits` reply word `w`, accepting only `some m` with
`m.length = κ`. With `List.take (κ + 2)`, any overlong plaintext yields `rest.length = κ + 1 ≠ κ`
and is rejected rather than silently truncated. -/
@[expose] def decodeFixedLenOpt (κ : ℕ) (w : List Bool) : Option (List Bool) :=
  match w with
  | true :: rest => if rest.length == κ then some rest else none
  | _ => none

/-- Truncating `encSilentOption encBits o` to `κ + 2` bits and applying `decodeFixedLenOpt κ`
recovers `o.filter (·.length == κ)` identically. -/
theorem decodeFixedLenOpt_take_encOption (κ : ℕ) (o : Option (List Bool)) :
    decodeFixedLenOpt κ (List.take (κ + 2) (encSilentOption encBits o)) =
      o.filter (fun m => m.length == κ) := by
  cases o with
  | none => rfl
  | some m =>
    simp only [encSilentOption_some, encBits_apply, List.take_succ_cons, decodeFixedLenOpt,
      Option.filter_some, List.length_take]
    by_cases h : m.length = κ
    · simp [h, List.take_of_length_le (by omega : m.length ≤ κ + 1)]
    · have hne : min (κ + 1) m.length ≠ κ := by omega
      simp [h, hne]

/-! ### Honest case (`C = ∅`): `1:1` direct reduction to `SymmetricCipher.RealIdealAE` -/

/-- State of the `C = ∅` reduction handler `aeReductionHandler`. -/
structure AERedState : Type where
  /-- Sender `0`'s pending plaintext, if any. -/
  pending0 : Option (List Bool) := none
  /-- Receiver `1`'s pending candidate ciphertext, if any. -/
  ready1 : Option (List Bool) := none
  /-- First-write-wins `(ciphertext, plaintext)` table mirroring `faeFixedLen`. -/
  table : List (List Bool × List Bool) := []
  deriving DecidableEq, Repr

/-- Reply-length cap for lowering `absorbAdversary ∅ A Z` on `aeExecWire` when `C = ∅`. -/
@[expose] def aeReplyCap (ctBound : ℕ → ℕ) (κ : ℕ) : ℕ := ctBound κ + κ + 4

/-- Two-channel reduction handler implementing the `C = ∅` UC execution on top of
`SymmetricCipher.aeRealOracle` / `SymmetricCipher.aeIdealOracle`. -/
@[expose] def aeReductionHandler (n ctB : ℕ) :
    aeExecWire.Channel × List Bool → StateT AERedState (FunctionOracleComp Bool) (List Bool)
  | (.inl (), req), st =>
    let (i, inp) := aePartyPort.queryDecoder.decode req
    if i = 0 then
      match inp with
      | .send m =>
        if st.pending0.isNone && m.length == n then
          pure (aePartyPort.reply none, { st with pending0 := some m })
        else pure (aePartyPort.reply none, st)
      | .poll => pure (aePartyPort.reply none, st)
    else
      match inp with
      | .poll => match st.ready1 with
        | none => pure (aePartyPort.reply none, st)
        | some c => match st.table.lookup c with
          | some m =>
            pure (aePartyPort.reply (some (.received (some m))), { st with ready1 := none })
          | none => do
            let w ← List.take (n + 2) <$> ProbOracleComp.query (true, c)
            pure (aePartyPort.reply (some (.received (decodeFixedLenOpt n w))),
              { st with ready1 := none })
      | .send _ => pure (aePartyPort.reply none, st)
  | (.inr (), req), st =>
    match aeRealNetPort.queryDecoder.decode req with
    | .inl _ => pure (aeRealNetPort.reply (.inl none), st)
    | .inr .deliverSend => match st.pending0 with
      | none => pure (aeRealNetPort.reply (.inr none), st)
      | some m =>
        if m.length == n then do
          let c ← List.take ctB <$> ProbOracleComp.query (false, m)
          pure (aeRealNetPort.reply (.inr (some c)),
            { st with pending0 := none, table := insertTableIfAbsent st.table c m })
        else pure (aeRealNetPort.reply (.inr none), { st with pending0 := none })
    | .inr (.deliverRecv c) => pure (aeRealNetPort.reply (.inr none), { st with ready1 := some c })
    | .inr .getKey => pure (aeRealNetPort.reply (.inr none), st)

/-- Direct `1:1` reduction turning `(A, Z, draw)` at `C = ∅` into a `CCAAdversary` for
`SymmetricCipher.RealIdealAE`. -/
@[expose] noncomputable def ucToAEAdversary {Q R : Type} (ctBound : ℕ → ℕ)
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    (Z : Environment 2 AEInput AEOutput Q R) (draw : Computational.Sampler) : CCAAdversary :=
  fun n _ => do
    let z ← ProbOracleComp.sample (draw n)
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (aeReductionHandler n (ctBound n)))
      (ProbOracleComp.lowerWith aeExecWire (aeReplyCap ctBound n)
        (absorbAdversary ∅ A Z n z))).run {}
    return out.1

/-! ### Private polytime, state-encoding, and growth helpers -/

attribute [local fun_prop] computable_lookup_bits computableInPolyTime_insertTableIfAbsent

private enc_structure encAERedState : AERedState where
  pending0 : (encSilentOption encBits), ready1 : (encSilentOption encBits),
  table : encFirstWriteTable

@[local fun_prop] private theorem fp_decodeFixedLenOpt :
    ComputableInPolyTime (fun p : ℕ × List Bool => decodeFixedLenOpt p.1 p.2)
      (encProd encUnary encBits) (encSilentOption encBits) := by
  refine (by realize_ppt : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        if p.2.headD false && (p.2.tail.length == p.1) then some p.2.tail else none)
      (encProd encUnary encBits) (encSilentOption encBits)).of_enc_eq fun ⟨_, w⟩ => ?_
  cases w with | nil => rfl | cons b _ => cases b <;> simp [decodeFixedLenOpt]

/-- Full input to one call of the `C = ∅` AE reduction handler (omitting the unused auxiliary word).
-/
private structure RedCall where
  /-- Security parameter `κ` (encoded in unary). -/
  secParam : ℕ
  /-- Wire channel (party or network). -/
  channel : aeExecWire.Channel
  /-- Encoded request word on that channel. -/
  payload : List Bool
  /-- Current reduction state. -/
  state : AERedState

noncomputable section

/-- Purely private right-nested `encProd` layout of `RedCall`:
`(secParam, (channel, (payload, state)))` encoded with `encUnary`,
`encFinite aeExecWire.Channel`, `encBits`, and `encAERedState`. -/
private enc_structure encRedCall : RedCall where
  secParam : encUnary, channel : (encFinite aeExecWire.Channel), payload : encBits,
  state : encAERedState

private theorem red_party_isPPT (ctBound : ℕ → ℕ) :
    IsOraclePPTOn (Operation := Bool) encRedCall (encProd encBits encAERedState)
      (fun x => aeReductionHandler x.secParam (ctBound x.secParam)
        (.inl (), x.payload) x.state) := by
  have h : IsOraclePPTOn (Operation := Bool) encRedCall (encProd encBits encAERedState)
      (fun x =>
        let q := aePartyPort.queryDecoder.decode x.payload
        if q.1 = 0 then
          match aeInputEquiv q.2 with
          | .inl m =>
            if x.state.pending0.isNone && (m.length == x.secParam) then
              pure (aePartyPort.reply none, { x.state with pending0 := some m })
            else pure (aePartyPort.reply none, x.state)
          | .inr () => pure (aePartyPort.reply none, x.state)
        else
          match aeInputEquiv q.2 with
          | .inr () => match x.state.ready1 with
            | none => pure (aePartyPort.reply none, x.state)
            | some c => match x.state.table.lookup c with
              | some m =>
                pure (aePartyPort.reply (some (.received (some m))),
                  { x.state with ready1 := none })
              | none => do
                let w ← List.take (x.secParam + 2) <$> ProbOracleComp.query (true, c)
                pure (aePartyPort.reply (some (.received (decodeFixedLenOpt x.secParam w))),
                  { x.state with ready1 := none })
          | .inl _ => pure (aePartyPort.reply none, x.state)) := by
    have : ComputableInPolyTime aeInputEquiv aeInputPort.query (encSum encBits encUnit) :=
      .of_eq fun _ => rfl
    have : ComputableInPolyTime AEOutput.received (encSilentOption encBits) encAEOutput :=
      .of_eq fun _ => rfl
    realize_ppt [aePartyPort, WordPort.party, aeInputPort]
  exact h.congr fun x _ _ _ => by
    dsimp only [aeReductionHandler]
    split_ifs <;> cases (aePartyPort.queryDecoder.decode x.payload).2 <;> rfl

private theorem red_net_isPPT (ctBound : ℕ → ℕ)
    (hctPoly : ComputableInPolyTime ctBound encUnary encUnary) :
    IsOraclePPTOn (Operation := Bool) encRedCall (encProd encBits encAERedState)
      (fun x => aeReductionHandler x.secParam (ctBound x.secParam)
        (.inr (), x.payload) x.state) := by
  have h : IsOraclePPTOn (Operation := Bool) encRedCall (encProd encBits encAERedState)
      (fun x =>
        match aeRealNetPort.queryDecoder.decode x.payload with
        | .inl _ => pure (aeRealNetPort.reply (.inl none), x.state)
        | .inr nq => match aeNetQEquiv nq with
          | .inl () => match x.state.pending0 with
            | none => pure (aeRealNetPort.reply (.inr none), x.state)
            | some m =>
              if m.length == x.secParam then do
                let c ← List.take (ctBound x.secParam) <$> ProbOracleComp.query (false, m)
                pure (aeRealNetPort.reply (.inr (some c)),
                  { x.state with
                    pending0 := none, table := insertTableIfAbsent x.state.table c m })
              else pure (aeRealNetPort.reply (.inr none), { x.state with pending0 := none })
          | .inr (.inl c) =>
            pure (aeRealNetPort.reply (.inr none), { x.state with ready1 := some c })
          | .inr (.inr ()) => pure (aeRealNetPort.reply (.inr none), x.state)) := by
    have : ComputableInPolyTime aeNetQEquiv aeNetPort.query
        (encSum encUnit (encSum encBits encUnit)) := .of_eq fun _ => rfl
    realize_ppt [aeRealNetPort, WordPort.sum, aeNetPort]
  exact h.congr fun x _ _ _ => by
    dsimp only [aeReductionHandler]
    cases aeRealNetPort.queryDecoder.decode x.payload with
    | inl _ => rfl
    | inr nq => cases nq <;> rfl

private theorem length_realNet_deliverRecv_le (req c : List Bool)
    (hc : aeRealNetPort.queryDecoder.decode req = .inr (.deliverRecv c)) :
    c.length ≤ req.length := by
  dsimp only [aeRealNetPort, WordPort.sum, Decoder.sum] at hc
  split_ifs at hc with h0
  simp only [Sum.inr.injEq] at hc
  have h := length_aeNetPort_deliverRecv req.tail c hc
  simp only [List.length_tail] at h; omega

private theorem red_preserve_party (n ctB : ℕ) (req : List Bool) (s : AERedState)
    (r : List Bool) (s' : AERedState)
    (hs' : (r, s') ∈ OracleComp.support (aeReductionHandler n ctB (.inl (), req) s)) :
    (encAERedState s').length ≤ (encAERedState s).length + (4 * ctB + 2 * req.length + 4) := by
  dsimp only [aeReductionHandler] at hs'
  by_cases hi : (aePartyPort.queryDecoder.decode req).1 = 0
  · simp only [hi, ↓reduceIte] at hs'
    cases hq2 : (aePartyPort.queryDecoder.decode req).2 with
    | send m =>
      supp_cases hs' [hq2]
      · have hm := length_aePartyPort_send req m hq2
        cases hp : s.pending0 <;> enc_len [encAERedState_apply, hp]
      · omega
    | poll =>
      supp_cases hs' [hq2]
      omega
  · simp only [hi, ↓reduceIte] at hs'
    cases hq2 : (aePartyPort.queryDecoder.decode req).2 with
    | send _ =>
      supp_cases hs' [hq2]
      omega
    | poll =>
      simp only [hq2] at hs'
      cases hr1 : s.ready1 with
      | none =>
        supp_cases hs' [hr1]
        omega
      | some ct =>
        cases hlu : s.table.lookup ct <;> supp_cases hs' [hr1, hlu]
        all_goals enc_len [encAERedState_apply, hr1]

private theorem red_preserve_net (n ctB : ℕ) (req : List Bool) (s : AERedState)
    (r : List Bool) (s' : AERedState)
    (hs' : (r, s') ∈ OracleComp.support (aeReductionHandler n ctB (.inr (), req) s)) :
    (encAERedState s').length ≤ (encAERedState s).length + (4 * ctB + 2 * req.length + 4) := by
  dsimp only [aeReductionHandler] at hs'
  cases hq : aeRealNetPort.queryDecoder.decode req with
  | inl _ =>
    supp_cases hs' [hq]
    omega
  | inr nq => cases nq with
    | deliverSend =>
      simp only [hq] at hs'
      cases hp : s.pending0 with
      | none =>
        supp_cases hs' [hp]
        omega
      | some m =>
        simp only [hp] at hs'
        split_ifs at hs'
        · supp_cases hs' with ⟨_, ⟨w, -, rfl⟩, -, rfl⟩
          have hctle : (List.take ctB w).length ≤ ctB := List.length_take_le _ _
          have hmove := length_move_pending_to_table s.table (List.take ctB w) m
            (delimit (encSilentOption encBits s.ready1)).length
          enc_len [encAERedState_apply, hp] at hmove ⊢
        · supp_cases hs'
          enc_len [encAERedState_apply, hp]
    | deliverRecv ct =>
      supp_cases hs' [hq]
      have hc := length_realNet_deliverRecv_le req ct hq
      cases hr : s.ready1 <;> enc_len [encAERedState_apply, hr]
    | getKey =>
      supp_cases hs' [hq]
      omega

/-- The reduction adversary `ucToAEAdversary` is uniform strict oracle PPT
(`IsOraclePPT encBool`) whenever `A` and `Z` are strict PPT, `Z` has a caller-specific reply cap
against `A` (`Computational.AdversaryCap`), `ctBound` is polytime, and `draw` is strict PPT. -/
theorem isOraclePPT_ucToAEAdversary {Q R : Type} (control : WordPort Q R) (ctBound : ℕ → ℕ)
    (hctPoly : ComputableInPolyTime ctBound encUnary encUnary)
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    (hA : A.IsPPT aeRealNetPort control)
    (Z : Environment 2 AEInput AEOutput Q R) (hZ : Z.IsPPT aePartyPort control)
    (hCap : Computational.AdversaryCap aePartyPort aeRealNetPort control A ∅ Z)
    (draw : Computational.Sampler) (hdraw : IsPPTOn encUnary encBits draw) :
    IsOraclePPT encBool (ucToAEAdversary ctBound A Z draw) := by
  have hZ' : Environment.IsPPT (absorbAdversary ∅ A Z) aePartyPort aeRealNetPort :=
    hZ.absorbAdversary_of_reachable hA ∅ hCap
  have hHandlerStruct : IsOraclePPTOn (Operation := Bool) encRedCall (encProd encBits encAERedState)
      (fun x => aeReductionHandler x.secParam (ctBound x.secParam)
        (x.channel, x.payload) x.state) :=
    IsOraclePPTOn.finite_cases (tagEncoding := encFinite aeExecWire.Channel)
      (tag := fun x : RedCall => x.channel)
      (branch := fun ch x =>
        aeReductionHandler x.secParam (ctBound x.secParam) (ch, x.payload) x.state)
      (by realize_ppt) (fun ch => by
        rcases ch with ⟨⟩ | ⟨⟩
        · exact red_party_isPPT ctBound
        · exact red_net_isPPT ctBound hctPoly)
  have hHandler : IsOraclePPTOn (Operation := Bool)
      (encHandlerCall (encProd encUnary encBits) (encFinite aeExecWire.Channel) encAERedState)
      (encProd encBits encAERedState)
      (fun x => aeReductionHandler x.1.1 (ctBound x.1.1) x.2.1 x.2.2) :=
    hHandlerStruct.preprocess
      (prepare := fun (((n, _), (ch, req), st) :
          (ℕ × List Bool) × ((aeExecWire.Channel × List Bool) × AERedState)) =>
        (⟨n, ch, req, st⟩ : RedCall))
      (by realize_ppt [encHandlerCall])
  have hRun := hZ'.run_interpret_preprocess_open_of_bounded_growth (External := Bool)
    (operationEncoding := encFinite aeExecWire.Channel)
    (handler := fun c req st => aeReductionHandler c.1 (ctBound c.1) req st)
    (prepare := fun p : ℕ × List Bool =>
      ({ secParam := p.1, replyBound := aeReplyCap ctBound p.1, aux := p.2 } : EnvParam))
    (initial := fun _ => ({} : AERedState)) (by realize_ppt [aeReplyCap]) hHandler
    (ComputableInPolyTime.const ({} : AERedState)) (fun _ _ => True) (fun _ => trivial)
    (growth := fun c req => 4 * ctBound c.1 + 2 * req.length + 4) (by growth_poly)
    (fun c ⟨ch, req⟩ s _ ⟨r, s'⟩ hs' => ⟨trivial, by
      rcases ch with ⟨⟩ | ⟨⟩
      · exact red_preserve_party c.1 (ctBound c.1) req s r s' hs'
      · exact red_preserve_net c.1 (ctBound c.1) req s r s' hs'⟩)
  realize_ppt [ucToAEAdversary]

end

end Cslib.Crypto.Protocols.UC
