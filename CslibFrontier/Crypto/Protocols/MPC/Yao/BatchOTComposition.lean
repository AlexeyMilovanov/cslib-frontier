/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainComposition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT

/-!
# Modular composition of Yao's protocol over a batched oblivious-transfer family

This module is a step towards Theorem 7 of [LindellPinkas2009] and Theorem 14 of
[BellareHoangRogaway2012] (#6045, #5293), composing `Yao.oneSidedProtocol` and `Yao.protocol` over
an arbitrary batched oblivious-transfer protocol family `OT` (realizing
`batchOTFunctionality (c n).evaluatorLen (List Bool)`) rather than instantiating a fixed plain-model
OT construction.

Given a garbling scheme `G`, a uniform circuit-parameter schedule `c : ℕ → Yao.Params G`, and a
batched-OT protocol family `OT`, this module defines:

* `Yao.batchOTFamily`, `Yao.composedOneSidedFamily`, `Yao.composedFamily`: the batched-OT family
  and the one-sided and two-output composed Yao protocol families;
* `Yao.batchOTEncoding`, `Yao.composedOneSidedEncoding`, `Yao.composedEncoding`: machine encodings
  built from caller-supplied coin and transcript encodings (`coinsOT`, `recvOT`) of `OT`;
* `Yao.oneSidedTransferEnv`, `Yao.transferEnv`: explicit uniform reductions mapping any environment
  `Z` for a coalition `I : Finset (Fin 2)` against `composedOneSidedFamily` or `composedFamily` to
  an environment against `batchOTFamily`, together with uniform strict-PPT certificates
  `Yao.isPPT_oneSidedTransferEnv` and `Yao.isPPT_transferEnv` for every coalition `I`;
* `Yao.eval_batchOTGame_oneSidedTransferEnv`, `Yao.eval_batchOTGame_transferEnv`: exact both-world
  (`realGame` and `idealGame`) distribution equalities linking `oneSidedTransferEnv` and
  `transferEnv` to the fixed-coin reductions `Yao.oneSidedTransferDistinguisher` and
  `Yao.transferDistinguisher` of `CslibFrontier/Crypto/Protocols/MPC/Yao/PlainComposition.lean`;
* `Yao.composedOneSidedFamily_semiHonestSecure_garbler`,
  `Yao.composedFamily_semiHonestSecure_garbler`: asymptotic semi-honest security against a
  corrupted garbler (`{0}`) from `ProtocolFamily.SemiHonestSecure` of `batchOTFamily` at `{0}`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Yao.batchOTFamily`,
  `Cslib.Crypto.Protocols.MPC.Yao.composedOneSidedFamily`,
  `Cslib.Crypto.Protocols.MPC.Yao.composedFamily`
* `Cslib.Crypto.Protocols.MPC.Yao.batchOTEncoding`,
  `Cslib.Crypto.Protocols.MPC.Yao.composedOneSidedEncoding`,
  `Cslib.Crypto.Protocols.MPC.Yao.composedEncoding`
* `Cslib.Crypto.Protocols.MPC.Yao.oneSidedTransferEnv`,
  `Cslib.Crypto.Protocols.MPC.Yao.transferEnv`

## Main results

* `Cslib.Crypto.Protocols.MPC.Yao.isPPT_oneSidedTransferEnv`,
  `Cslib.Crypto.Protocols.MPC.Yao.isPPT_transferEnv`
* `Cslib.Crypto.Protocols.MPC.Yao.eval_batchOTGame_oneSidedTransferEnv`,
  `Cslib.Crypto.Protocols.MPC.Yao.eval_batchOTGame_transferEnv`
* `Cslib.Crypto.Protocols.MPC.Yao.composedOneSidedFamily_semiHonestSecure_garbler`,
  `Cslib.Crypto.Protocols.MPC.Yao.composedFamily_semiHonestSecure_garbler`

## References

* [Y. Lindell and B. Pinkas, *A Proof of Security of Yao's Protocol for Two-Party
  Computation*][LindellPinkas2009], ePrint 2004/175, §4.2, Protocol 2 & Theorem 7.
* [M. Bellare, V. T. Hoang, and P. Rogaway, *Foundations of Garbled
  Circuits*][BellareHoangRogaway2012], §7.1, Fig. 16 & Theorem 14.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Yao

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto Cslib.Crypto.Garbling
  Turing.MultiTapeTM _root_.Cslib.Crypto.Protocols.MPC.Composition

section Families

variable {Fn : Type} {G : Scheme Fn} {Desc : Type} {spec₂ : ℕ → Desc → MultiOracleSpec}
  {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
  {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}

/-- A batched oblivious-transfer protocol family matching the transfer count `(c n).evaluatorLen`
of a uniform Yao parameter schedule `c`. -/
abbrev batchOTFamily (c : ℕ → Params G)
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ())) : ProtocolFamily 2 where
  Desc := Desc
  spec := spec₂
  sc := sc₂
  In n _ := (batchOTSpec (c n).evaluatorLen (List Bool)).Query ()
  Coins := Coins₂
  Out n _ := (batchOTSpec (c n).evaluatorLen (List Bool)).Answer ()
  protocol := OT

/-- One-sided Yao's protocol composed with a batched-OT protocol family `OT`. -/
noncomputable abbrev composedOneSidedFamily (G : Scheme Fn) (c : ℕ → Params G)
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ())) : ProtocolFamily 2 where
  Desc := Desc
  spec := spec₂
  sc n d := Schedule.compose (fun _ => sc₂ n d) (oneSidedSchedule (c n))
  In n _ := Input (c n)
  Coins n d := Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (oneSidedSchedule (c n))
  Out _ _ _ := List Bool
  protocol n d := composedOneSidedProtocol G n (c n) (OT n d)

/-- Two-output Yao's protocol composed with a batched-OT protocol family `OT`. -/
noncomputable abbrev composedFamily (G : Scheme Fn) (c : ℕ → Params G)
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ())) : ProtocolFamily 2 where
  Desc := Desc
  spec := spec₂
  sc n d := Schedule.compose (fun _ => sc₂ n d) (schedule (c n))
  In n _ := Input (c n)
  Coins n d := Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (schedule (c n))
  Out _ _ _ := List Bool
  protocol n d := composedProtocol G n (c n) (OT n d)

end Families

/-! ### Machine encodings -/

section Encodings

/-- Sender's view words in `batchOTFamily`: list of `(m₀, m₁)` pairs, encoded coins, and encoded
received transcript. -/
structure BatchOTSenderView where
  /-- The sender's offered message pairs. -/
  offers : List (List Bool × List Bool)
  /-- Encoded word of the sender's coins. -/
  coins : List Bool
  /-- Encoded word of the sender's received transcript. -/
  received : List Bool

/-- Encoding of `BatchOTSenderView`: `offers`, `coins`, `received`, all but the last framed. -/
enc_structure encBatchOTSenderView : BatchOTSenderView where
  offers : (encList (encProd encBits encBits)), coins : encBits, received : encBits

/-- Receiver's view words in `batchOTFamily`: choice bits, encoded coins, and encoded received
transcript. -/
structure BatchOTReceiverView where
  /-- The receiver's choice bits. -/
  choices : List Bool
  /-- Encoded word of the receiver's coins. -/
  coins : List Bool
  /-- Encoded word of the receiver's received transcript. -/
  received : List Bool

/-- Encoding of `BatchOTReceiverView`: `choices`, `coins`, `received`, all but the last framed. -/
enc_structure encBatchOTReceiverView : BatchOTReceiverView where
  choices : encBits, coins : encBits, received : encBits

/-- Garbler's view words in `composedOneSidedFamily`: input bits, Yao coins, and encoded batched-OT
coins and received transcript. -/
structure ComposedOneSidedGarblerView where
  /-- The garbler's input bits. -/
  input : List Bool
  /-- The garbler's garbling coins. -/
  coins : List Bool
  /-- Encoded word of the garbler's batched-OT coins. -/
  otCoins : List Bool
  /-- Encoded word of the garbler's batched-OT received transcript. -/
  otRecv : List Bool

/-- Encoding of `ComposedOneSidedGarblerView`: all fields in order, all but the last framed. -/
enc_structure encComposedOneSidedGarblerView : ComposedOneSidedGarblerView where
  input : encBits, coins : encBits, otCoins : encBits, otRecv : encBits

/-- Garbler's view words in `composedFamily`: `ComposedOneSidedGarblerView` plus the returned
output word. -/
structure ComposedGarblerView where
  /-- The garbler's input bits. -/
  input : List Bool
  /-- The garbler's garbling coins. -/
  coins : List Bool
  /-- Encoded word of the garbler's batched-OT coins. -/
  otCoins : List Bool
  /-- Encoded word of the garbler's batched-OT received transcript. -/
  otRecv : List Bool
  /-- The output word received from the evaluator in the return round. -/
  output : List Bool

/-- Encoding of `ComposedGarblerView`: all fields in order, all but the last framed. -/
enc_structure encComposedGarblerView : ComposedGarblerView where
  input : encBits, coins : encBits, otCoins : encBits, otRecv : encBits, output : encBits

/-- Evaluator's view words in `composedOneSidedFamily` and `composedFamily`: input bits, garbler's
message fields, and encoded batched-OT coins and received transcript. -/
structure ComposedEvaluatorView where
  /-- The evaluator's input bits. -/
  input : List Bool
  /-- The garbled function `F`. -/
  fn : List Bool
  /-- The garbler's input tokens. -/
  garblerLabels : List (List Bool)
  /-- The decoding information `d`. -/
  decInfo : List Bool
  /-- Encoded word of the evaluator's batched-OT coins. -/
  otCoins : List Bool
  /-- Encoded word of the evaluator's batched-OT received transcript. -/
  otRecv : List Bool

/-- Encoding of `ComposedEvaluatorView`: all fields in order, all but the last framed. -/
enc_structure encComposedEvaluatorView : ComposedEvaluatorView where
  input : encBits, fn : encBits, garblerLabels : (encList encBits), decInfo : encBits,
  otCoins : encBits, otRecv : encBits

/-- Party representation types for `batchOTInputEncoding`. -/
abbrev BatchOTInputRep : Fin 2 → Type :=
  fun i => Fin.cases (motive := fun _ => Type) (List (List Bool × List Bool)) (fun _ => List Bool) i

/-- Party representation types for `batchOTOutputEncoding`. -/
abbrev BatchOTOutputRep : Fin 2 → Type :=
  fun i => Fin.cases (motive := fun _ => Type) Unit (fun _ => List (List Bool)) i

/-- Party representation types for `batchOTViewEncoding`. -/
abbrev BatchOTViewRep : Fin 2 → Type :=
  fun i => Fin.cases (motive := fun _ => Type) BatchOTSenderView (fun _ => BatchOTReceiverView) i

/-- Party representation types for `composedOneSidedEncoding`'s views. -/
abbrev ComposedOneSidedViewRep : Fin 2 → Type :=
  fun i => Fin.cases (motive := fun _ => Type) ComposedOneSidedGarblerView
    (fun _ => ComposedEvaluatorView) i

/-- Party representation types for `composedEncoding`'s views. -/
abbrev ComposedViewRep : Fin 2 → Type :=
  fun i => Fin.cases (motive := fun _ => Type) ComposedGarblerView
    (fun _ => ComposedEvaluatorView) i

private theorem pullScheduleReceived_refl_injective {spec : MultiOracleSpec}
    (sc : Schedule 2 spec) (i : Fin 2) :
    Function.Injective
      (pullScheduleReceived (Function.Embedding.refl (Fin 2)) sc (s := i) rfl) := by
  induction sc with
  | nil => intro ⟨⟩ ⟨⟩ _; rfl
  | cons r rest ih =>
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    obtain ⟨ha, hb⟩ := Prod.mk.inj h
    refine Prod.ext ?_ (ih hb)
    cases r with
    | message s₀ r₀ Msg =>
      funext hr
      exact congrFun ha hr
    | oracle op subParties =>
      funext t ht
      exact congrFun (congrFun ha t) ht

private theorem subCoins_refl_injective {C : Fin 2 → Type} (i : Fin 2) :
    Function.Injective (fun f : (s : Fin 2) → s = i → C s => f i rfl) := by
  intro f g h
  funext s hs
  subst hs
  exact h

private theorem schedule_split_append_injective {spec : MultiOracleSpec}
    {sc₁ sc₂ : Schedule 2 spec} {i : Fin 2} :
    Function.Injective (Schedule.Received.split (sc₁ := sc₁) (sc₂ := sc₂) (i := i)) := by
  intro a b h
  rw [← Schedule.Received.append_split a, ← Schedule.Received.append_split b, h]

/-- Listing offered `(m₀, m₁)` pairs determines a sender's batched-OT query. -/
private theorem batchOTOffers_injective {k : ℕ} :
    Function.Injective (fun (q : Fin k → Bool → List Bool) =>
      List.ofFn fun j => (q j false, q j true)) := by
  intro q₁ q₂ h
  funext j b
  have hj := congrFun (List.ofFn_injective h) j
  cases b
  · exact congrArg Prod.fst hj
  · exact congrArg Prod.snd hj

variable {Fn : Type} {G : Scheme Fn} {Desc : Type} {spec₂ : ℕ → Desc → MultiOracleSpec}
  {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
  {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}

/-- Input encoding for `batchOTFamily`: list of offered pairs for party `0`, choice bits for
party `1`. -/
@[expose] def batchOTInputEncoding (c : ℕ → Params G) :
    PartyEncoding Desc 2 fun n _ => (batchOTSpec (c n).evaluatorLen (List Bool)).Query () where
  Rep := BatchOTInputRep
  enc i := Fin.cases (motive := fun i => BatchOTInputRep i ↪ List Bool)
    (encList (encProd encBits encBits)) (fun _ => encBits) i
  rep n _ i := Fin.cases
    (motive := fun i =>
      (batchOTSpec (c n).evaluatorLen (List Bool)).Query () i ↪ BatchOTInputRep i)
    ⟨fun q => List.ofFn fun j => (q j false, q j true), by exact batchOTOffers_injective⟩
    (fun _ => ⟨List.ofFn, List.ofFn_injective⟩) i

/-- Output encoding for `batchOTFamily`: `Unit` for party `0`, list of received tokens for
party `1`. -/
@[expose] def batchOTOutputEncoding (c : ℕ → Params G) :
    PartyEncoding Desc 2 fun n _ => (batchOTSpec (c n).evaluatorLen (List Bool)).Answer () where
  Rep := BatchOTOutputRep
  enc i := Fin.cases (motive := fun i => BatchOTOutputRep i ↪ List Bool)
    encUnit (fun _ => encList encBits) i
  rep n _ i := Fin.cases
    (motive := fun i =>
      (batchOTSpec (c n).evaluatorLen (List Bool)).Answer () i ↪ BatchOTOutputRep i)
    (Function.Embedding.refl Unit)
    (fun _ => ⟨List.ofFn, List.ofFn_injective⟩) i

/-- View encoding for `batchOTFamily` from coin and received-transcript encodings `coinsOT` and
`recvOT`. -/
@[expose] noncomputable def batchOTViewEncoding (c : ℕ → Params G)
    (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) :
    PartyEncoding Desc 2 fun n d i =>
      PartyView ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
        (sc₂ n d) i where
  Rep := BatchOTViewRep
  enc i := Fin.cases (motive := fun i => BatchOTViewRep i ↪ List Bool)
    encBatchOTSenderView (fun _ => encBatchOTReceiverView) i
  rep n d i := Fin.cases
    (motive := fun i => PartyView ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ())
        (Coins₂ n d) (sc₂ n d) i ↪ BatchOTViewRep i)
    ⟨fun v => ⟨List.ofFn fun j => (v.input j false, v.input j true),
        coinsOT.enc 0 (coinsOT.rep n d 0 v.coins), recvOT.enc 0 (recvOT.rep n d 0 v.received)⟩, by
      rintro ⟨x₁, c₁, r₁⟩ ⟨x₂, c₂, r₂⟩ h
      obtain ⟨hx, hc, hr⟩ := BatchOTSenderView.mk.inj h
      exact PartyView.ext (batchOTOffers_injective hx)
        ((coinsOT.rep n d 0).injective ((coinsOT.enc 0).injective hc))
        ((recvOT.rep n d 0).injective ((recvOT.enc 0).injective hr))⟩
    (Fin.cases (motive := fun j =>
        PartyView ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ())
          (Coins₂ n d) (sc₂ n d) j.succ ↪ BatchOTViewRep j.succ)
      ⟨fun v => ⟨List.ofFn v.input,
          coinsOT.enc 1 (coinsOT.rep n d 1 v.coins), recvOT.enc 1 (recvOT.rep n d 1 v.received)⟩, by
        rintro ⟨x₁, c₁, r₁⟩ ⟨x₂, c₂, r₂⟩ h
        obtain ⟨hx, hc, hr⟩ := BatchOTReceiverView.mk.inj h
        exact PartyView.ext (List.ofFn_injective hx)
          ((coinsOT.rep n d 1).injective ((coinsOT.enc 1).injective hc))
          ((recvOT.rep n d 1).injective ((recvOT.enc 1).injective hr))⟩
      fun k => k.elim0) i

/-- Machine encoding of `batchOTFamily c OT`. -/
@[expose] noncomputable def batchOTEncoding (c : ℕ → Params G)
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ())}
    (encDesc : Desc ↪ List Bool) (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) :
    (batchOTFamily c OT).Encoding where
  desc := encDesc
  input := batchOTInputEncoding c
  output := batchOTOutputEncoding c
  view := batchOTViewEncoding c coinsOT recvOT

/-- View words for party `0` in `composedOneSidedFamily`. -/
@[expose] noncomputable def composedOneSidedGarblerViewWords (c : ℕ → Params G)
    (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) (n : ℕ) (d : Desc)
    (v : PartyView (Input (c n))
      (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (oneSidedSchedule (c n)))
      (Schedule.compose (fun _ => sc₂ n d) (oneSidedSchedule (c n))) 0) :
    ComposedOneSidedGarblerView :=
  let (gCoins, subCoins, _) := v.coins
  let (_, rest) := v.received
  let (otRecv, _) := Schedule.Received.split (sc₁ := (sc₂ n d).map
    (Round.embed (Function.Embedding.refl (Fin 2)))) rest
  ⟨List.ofFn v.input, gCoins, coinsOT.enc 0 (coinsOT.rep n d 0 (subCoins 0 rfl)),
    recvOT.enc 0 (recvOT.rep n d 0
      (pullScheduleReceived (Function.Embedding.refl (Fin 2)) (sc₂ n d) rfl otRecv))⟩

/-- View words for party `1` in `composedOneSidedFamily`. -/
@[expose] noncomputable def composedOneSidedEvaluatorViewWords (c : ℕ → Params G)
    (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) (n : ℕ) (d : Desc)
    (v : PartyView (Input (c n))
      (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (oneSidedSchedule (c n)))
      (Schedule.compose (fun _ => sc₂ n d) (oneSidedSchedule (c n))) 1) :
    ComposedEvaluatorView :=
  let (_, subCoins, _) := v.coins
  let (msgFn, rest) := v.received
  let msg := msgFn rfl
  let (otRecv, _) := Schedule.Received.split (sc₁ := (sc₂ n d).map
    (Round.embed (Function.Embedding.refl (Fin 2)))) rest
  ⟨List.ofFn v.input, msg.fn, msg.labels, msg.decInfo,
    coinsOT.enc 1 (coinsOT.rep n d 1 (subCoins 1 rfl)),
    recvOT.enc 1 (recvOT.rep n d 1
      (pullScheduleReceived (Function.Embedding.refl (Fin 2)) (sc₂ n d) rfl otRecv))⟩

/-- View words for party `0` in `composedFamily`. -/
@[expose] noncomputable def composedGarblerViewWords (c : ℕ → Params G)
    (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) (n : ℕ) (d : Desc)
    (v : PartyView (Input (c n))
      (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (schedule (c n)))
      (Schedule.compose (fun _ => sc₂ n d) (schedule (c n))) 0) : ComposedGarblerView :=
  let (gCoins, subCoins, _) := v.coins
  let (_, rest) := v.received
  let (otRecv, ret) := Schedule.Received.split (sc₁ := (sc₂ n d).map
    (Round.embed (Function.Embedding.refl (Fin 2)))) rest
  let (yMsg, _) := ret
  ⟨List.ofFn v.input, gCoins, coinsOT.enc 0 (coinsOT.rep n d 0 (subCoins 0 rfl)),
    recvOT.enc 0 (recvOT.rep n d 0
      (pullScheduleReceived (Function.Embedding.refl (Fin 2)) (sc₂ n d) rfl otRecv)),
    yMsg rfl⟩

/-- View words for party `1` in `composedFamily`. -/
@[expose] noncomputable def composedEvaluatorViewWords (c : ℕ → Params G)
    (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) (n : ℕ) (d : Desc)
    (v : PartyView (Input (c n))
      (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (schedule (c n)))
      (Schedule.compose (fun _ => sc₂ n d) (schedule (c n))) 1) : ComposedEvaluatorView :=
  let (_, subCoins, _) := v.coins
  let (msgFn, rest) := v.received
  let msg := msgFn rfl
  let (otRecv, _) := Schedule.Received.split (sc₁ := (sc₂ n d).map
    (Round.embed (Function.Embedding.refl (Fin 2)))) rest
  ⟨List.ofFn v.input, msg.fn, msg.labels, msg.decInfo,
    coinsOT.enc 1 (coinsOT.rep n d 1 (subCoins 1 rfl)),
    recvOT.enc 1 (recvOT.rep n d 1
      (pullScheduleReceived (Function.Embedding.refl (Fin 2)) (sc₂ n d) rfl otRecv))⟩

private theorem composed_rest_eq {n : ℕ} {d : Desc} {scRest : Schedule 2 (spec₂ n d)} {i : Fin 2}
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i)
    {r₁ r₂ : Schedule.Received
      ((sc₂ n d).map (Round.embed (Function.Embedding.refl (Fin 2))) ++ scRest) i}
    (hrec : recvOT.enc i (recvOT.rep n d i
        (pullScheduleReceived (Function.Embedding.refl (Fin 2)) (sc₂ n d) rfl
          (Schedule.Received.split (sc₁ := (sc₂ n d).map
            (Round.embed (Function.Embedding.refl (Fin 2)))) r₁).1)) =
      recvOT.enc i (recvOT.rep n d i
        (pullScheduleReceived (Function.Embedding.refl (Fin 2)) (sc₂ n d) rfl
          (Schedule.Received.split (sc₁ := (sc₂ n d).map
            (Round.embed (Function.Embedding.refl (Fin 2)))) r₂).1)))
    (hrest : (Schedule.Received.split (sc₁ := (sc₂ n d).map
        (Round.embed (Function.Embedding.refl (Fin 2)))) r₁).2 =
      (Schedule.Received.split (sc₁ := (sc₂ n d).map
        (Round.embed (Function.Embedding.refl (Fin 2)))) r₂).2) : r₁ = r₂ :=
  schedule_split_append_injective (Prod.ext (pullScheduleReceived_refl_injective (sc₂ n d) i
    ((recvOT.rep n d i).injective ((recvOT.enc i).injective hrec))) hrest)

/-- Injectivity of `composedOneSidedGarblerViewWords`. -/
private theorem composedOneSidedGarblerViewWords_injective (c : ℕ → Params G)
    (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) (n : ℕ) (d : Desc) :
    Function.Injective (composedOneSidedGarblerViewWords c coinsOT recvOT n d) := by
  rintro ⟨x₁, ⟨c₁, s₁, ⟨⟩⟩, ⟨m₁, r₁⟩⟩ ⟨x₂, ⟨c₂, s₂, ⟨⟩⟩, ⟨m₂, r₂⟩⟩ h
  obtain ⟨hx, hc, hsc, hrec⟩ := ComposedOneSidedGarblerView.mk.inj h
  exact PartyView.ext (List.ofFn_injective hx)
    (Prod.ext hc (Prod.ext (subCoins_refl_injective 0
      ((coinsOT.rep n d 0).injective ((coinsOT.enc 0).injective hsc))) rfl))
    (Prod.ext (Round.received_message_eq_of_ne (by decide) _ _) (composed_rest_eq recvOT hrec rfl))

/-- Injectivity of `composedOneSidedEvaluatorViewWords`. -/
private theorem composedOneSidedEvaluatorViewWords_injective (c : ℕ → Params G)
    (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) (n : ℕ) (d : Desc) :
    Function.Injective (composedOneSidedEvaluatorViewWords c coinsOT recvOT n d) := by
  rintro ⟨x₁, ⟨⟨⟩, s₁, ⟨⟩⟩, ⟨m₁, r₁⟩⟩ ⟨x₂, ⟨⟨⟩, s₂, ⟨⟩⟩, ⟨m₂, r₂⟩⟩ h
  obtain ⟨hx, hfn, hlab, hdec, hsc, hrec⟩ := ComposedEvaluatorView.mk.inj h
  exact PartyView.ext (List.ofFn_injective hx)
    (Prod.ext rfl (Prod.ext (subCoins_refl_injective 1
      ((coinsOT.rep n d 1).injective ((coinsOT.enc 1).injective hsc))) rfl))
    (Prod.ext (Round.received_message_ext fun _ => Message.ext hfn hlab hdec)
      (composed_rest_eq recvOT hrec rfl))

/-- Injectivity of `composedGarblerViewWords`. -/
private theorem composedGarblerViewWords_injective (c : ℕ → Params G)
    (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) (n : ℕ) (d : Desc) :
    Function.Injective (composedGarblerViewWords c coinsOT recvOT n d) := by
  rintro ⟨x₁, ⟨c₁, s₁, ⟨⟩⟩, ⟨m₁, r₁⟩⟩ ⟨x₂, ⟨c₂, s₂, ⟨⟩⟩, ⟨m₂, r₂⟩⟩ h
  obtain ⟨hx, hc, hsc, hrec, hy⟩ := ComposedGarblerView.mk.inj h
  exact PartyView.ext (List.ofFn_injective hx)
    (Prod.ext hc (Prod.ext (subCoins_refl_injective 0
      ((coinsOT.rep n d 0).injective ((coinsOT.enc 0).injective hsc))) rfl))
    (Prod.ext (Round.received_message_eq_of_ne (by decide) _ _)
      (composed_rest_eq recvOT hrec (Prod.ext (Round.received_message_ext fun _ => hy) rfl)))

/-- Injectivity of `composedEvaluatorViewWords`. -/
private theorem composedEvaluatorViewWords_injective (c : ℕ → Params G)
    (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) (n : ℕ) (d : Desc) :
    Function.Injective (composedEvaluatorViewWords c coinsOT recvOT n d) := by
  rintro ⟨x₁, ⟨⟨⟩, s₁, ⟨⟩⟩, ⟨m₁, r₁⟩⟩ ⟨x₂, ⟨⟨⟩, s₂, ⟨⟩⟩, ⟨m₂, r₂⟩⟩ h
  obtain ⟨hx, hfn, hlab, hdec, hsc, hrec⟩ := ComposedEvaluatorView.mk.inj h
  exact PartyView.ext (List.ofFn_injective hx)
    (Prod.ext rfl (Prod.ext (subCoins_refl_injective 1
      ((coinsOT.rep n d 1).injective ((coinsOT.enc 1).injective hsc))) rfl))
    (Prod.ext (Round.received_message_ext fun _ => Message.ext hfn hlab hdec)
      (composed_rest_eq recvOT hrec
        (Prod.ext (Round.received_message_eq_of_ne (by decide) _ _) rfl)))

/-- Machine encoding of `composedOneSidedFamily G c OT`. -/
@[expose] noncomputable def composedOneSidedEncoding (G : Scheme Fn) (c : ℕ → Params G)
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ())}
    (encDesc : Desc ↪ List Bool) (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) :
    (composedOneSidedFamily G c OT).Encoding where
  desc := encDesc
  input :=
    { Rep := (inputEncoding G).Rep
      enc := (inputEncoding G).enc
      rep := fun n _ => (inputEncoding G).rep n (c n) }
  output :=
    { Rep := (outputEncoding G).Rep
      enc := (outputEncoding G).enc
      rep := fun n _ => (outputEncoding G).rep n (c n) }
  view :=
    { Rep := ComposedOneSidedViewRep
      enc i := Fin.cases (motive := fun i => ComposedOneSidedViewRep i ↪ List Bool)
        encComposedOneSidedGarblerView (fun _ => encComposedEvaluatorView) i
      rep n d i := Fin.cases
        (motive := fun i => PartyView (Input (c n))
            (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (oneSidedSchedule (c n)))
            (Schedule.compose (fun _ => sc₂ n d) (oneSidedSchedule (c n))) i ↪
          ComposedOneSidedViewRep i)
        ⟨composedOneSidedGarblerViewWords c coinsOT recvOT n d, by
          exact composedOneSidedGarblerViewWords_injective c coinsOT recvOT n d⟩
        (Fin.cases (motive := fun j => PartyView (Input (c n))
              (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (oneSidedSchedule (c n)))
              (Schedule.compose (fun _ => sc₂ n d) (oneSidedSchedule (c n))) j.succ ↪
            ComposedOneSidedViewRep j.succ)
          ⟨composedOneSidedEvaluatorViewWords c coinsOT recvOT n d, by
            exact composedOneSidedEvaluatorViewWords_injective c coinsOT recvOT n d⟩
          fun k => k.elim0) i }

/-- Machine encoding of `composedFamily G c OT`. -/
@[expose] noncomputable def composedEncoding (G : Scheme Fn) (c : ℕ → Params G)
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ())}
    (encDesc : Desc ↪ List Bool) (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) :
    (composedFamily G c OT).Encoding where
  desc := encDesc
  input :=
    { Rep := (inputEncoding G).Rep
      enc := (inputEncoding G).enc
      rep := fun n _ => (inputEncoding G).rep n (c n) }
  output :=
    { Rep := (outputEncoding G).Rep
      enc := (outputEncoding G).enc
      rep := fun n _ => (outputEncoding G).rep n (c n) }
  view :=
    { Rep := ComposedViewRep
      enc i := Fin.cases (motive := fun i => ComposedViewRep i ↪ List Bool)
        encComposedGarblerView (fun _ => encComposedEvaluatorView) i
      rep n d i := Fin.cases
        (motive := fun i => PartyView (Input (c n))
            (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (schedule (c n)))
            (Schedule.compose (fun _ => sc₂ n d) (schedule (c n))) i ↪ ComposedViewRep i)
        ⟨composedGarblerViewWords c coinsOT recvOT n d, by
          exact composedGarblerViewWords_injective c coinsOT recvOT n d⟩
        (Fin.cases (motive := fun j => PartyView (Input (c n))
              (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (schedule (c n)))
              (Schedule.compose (fun _ => sc₂ n d) (schedule (c n))) j.succ ↪
            ComposedViewRep j.succ)
          ⟨composedEvaluatorViewWords c coinsOT recvOT n d, by
            exact composedEvaluatorViewWords_injective c coinsOT recvOT n d⟩
          fun k => k.elim0) i }

end Encodings

/-! ### Explicit batched-OT transfer environments and uniform PPT certificates -/

section TransferReductions

/-- Saved state passed between the choosing and guessing stages of `oneSidedTransferEnv` and
`transferEnv`: the outer environment's state, both parties' input words, the garbler's coins, and
the garbler's message fields. -/
private structure TransferEnvState where
  envState : List Bool
  garblerInput : List Bool
  evaluatorInput : List Bool
  garblerCoins : List Bool
  msgFn : List Bool
  msgLabels : List (List Bool)
  msgDecInfo : List Bool

/-- Encoding and total polynomial-time decoder for `TransferEnvState`. -/
private dec_structure encTransferEnvState transferEnvStateDecoder : TransferEnvState where
  envState : Decoder.bits,
  garblerInput : Decoder.bits,
  evaluatorInput : Decoder.bits,
  garblerCoins : Decoder.bits,
  msgFn : Decoder.bits,
  msgLabels : (Decoder.list Decoder.bits),
  msgDecInfo : Decoder.bits

variable {Fn : Type} {G : Scheme Fn} {Desc : Type} {spec₂ : ℕ → Desc → MultiOracleSpec}
  {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
  {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}

/-- Input tuple rebuilt from decoded `TransferEnvState` bit strings. -/
private def inputOfState (c : Params G) (st : TransferEnvState) : (i : Fin 2) → Input c i :=
  fun i => Fin.cases (motive := fun i => Input c i)
    (BitString.ofList c.garblerLen st.garblerInput)
    (fun _ => BitString.ofList c.evaluatorLen st.evaluatorInput) i

/-- **Uniform batched-OT reduction for `composedOneSidedFamily`**: lifts an environment `Z` for any
coalition `I : Finset (Fin 2)` to an environment against `batchOTFamily c OT`. Its choosing stage
runs `Z.choose`, draws the garbler's coins, computes `transferQueries`, and saves the inputs, coins,
and garbler message in `encTransferEnvState`; its guessing stage decodes that state, computes the
evaluator's output from the OT answer, reassembles the composed views, and runs `Z.guess`. -/
noncomputable def oneSidedTransferEnv (G : Scheme Fn) (c : ℕ → Params G)
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ()))
    (I : Finset (Fin 2)) (Z : Environment (composedOneSidedFamily G c OT) I) :
    Environment (batchOTFamily c OT) I where
  choose n d := do
    let ch ← Z.choose n d
    let gCoins ← BitString.sampleList (G.coins n (c n).fn)
    let msg := garblerMessage G n (c n) (ch.inputs 0) gCoins
    return ⟨transferQueries n (c n) ch.inputs (coinTuple gCoins),
      encTransferEnvState ⟨ch.state, List.ofFn (ch.inputs 0), List.ofFn (ch.inputs 1),
        gCoins, msg.fn, msg.labels, msg.decInfo⟩⟩
  guess n d st r :=
    let s := transferEnvStateDecoder.decode st
    let x := inputOfState (c n) s
    let msg : Message := ⟨s.msgFn, s.msgLabels, s.msgDecInfo⟩
    let y := evaluatorOutput G msg (r.2 1)
    let otSub : (t : subCoalition (Function.Embedding.refl (Fin 2)) I) →
        PartyView ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d) (sc₂ n d)
          t.val :=
      fun t => r.1 ⟨t.val, mem_subCoalition.1 t.property⟩
    Z.guess n d s.envState
      (fun i : I =>
        ⟨x i.val,
          (coinTuple s.garblerCoins i.val,
            (pushTupleRestrict (Function.Embedding.refl (Fin 2)) I (fun t => (otSub t).coins) i,
              ())),
          (Round.deliverMessage (spec := spec₂ n d) (sender := 0) (receiver := 1) msg i.val,
            (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) I (sc₂ n d)
              (fun t => (otSub t).received) i).append ())⟩,
        oneSidedOutputs y)

/-- **Uniform batched-OT reduction for `composedFamily`**: two-output twin of
`oneSidedTransferEnv`, additionally delivering the decoded output `y` to party `0` in the return
round and passing `fun _ => y` as both parties' outputs. -/
noncomputable def transferEnv (G : Scheme Fn) (c : ℕ → Params G)
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ()))
    (I : Finset (Fin 2)) (Z : Environment (composedFamily G c OT) I) :
    Environment (batchOTFamily c OT) I where
  choose n d := do
    let ch ← Z.choose n d
    let gCoins ← BitString.sampleList (G.coins n (c n).fn)
    let msg := garblerMessage G n (c n) (ch.inputs 0) gCoins
    return ⟨transferQueries n (c n) ch.inputs (coinTuple gCoins),
      encTransferEnvState ⟨ch.state, List.ofFn (ch.inputs 0), List.ofFn (ch.inputs 1),
        gCoins, msg.fn, msg.labels, msg.decInfo⟩⟩
  guess n d st r :=
    let s := transferEnvStateDecoder.decode st
    let x := inputOfState (c n) s
    let msg : Message := ⟨s.msgFn, s.msgLabels, s.msgDecInfo⟩
    let y := evaluatorOutput G msg (r.2 1)
    let otSub : (t : subCoalition (Function.Embedding.refl (Fin 2)) I) →
        PartyView ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d) (sc₂ n d)
          t.val :=
      fun t => r.1 ⟨t.val, mem_subCoalition.1 t.property⟩
    Z.guess n d s.envState
      (fun i : I =>
        ⟨x i.val,
          (coinTuple s.garblerCoins i.val,
            (pushTupleRestrict (Function.Embedding.refl (Fin 2)) I (fun t => (otSub t).coins) i,
              ())),
          (Round.deliverMessage (spec := spec₂ n d) (sender := 0) (receiver := 1) msg i.val,
            (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) I (sc₂ n d)
              (fun t => (otSub t).received) i).append
              (Round.deliverMessage (spec := spec₂ n d) (sender := 1) (receiver := 0) y i.val,
                ()))⟩,
        fun _ => y)

attribute [local fun_prop] encParams_fn_polyTime encParams_garblerLen_polyTime
  Scheme.encGarbled_fn_polyTime Scheme.encGarbled_encInfo_polyTime
  Scheme.encGarbled_decInfo_polyTime encTransferEnvState_mk_polyTime
  encTransferEnvState_envState_polyTime encTransferEnvState_garblerInput_polyTime
  encTransferEnvState_evaluatorInput_polyTime encTransferEnvState_garblerCoins_polyTime
  encTransferEnvState_msgFn_polyTime encTransferEnvState_msgLabels_polyTime
  encTransferEnvState_msgDecInfo_polyTime encBatchOTSenderView_coins_polyTime
  encBatchOTSenderView_received_polyTime encComposedOneSidedGarblerView_mk_polyTime
  encComposedGarblerView_mk_polyTime

/-- Compute `(garblerLabels, offerPairs)` directly on word inputs. -/
private def garblerMsgAndOffers (g : Scheme.Garbled) (N glen k : ℕ) (x₀ : List Bool) :
    List (List Bool) × List (List Bool × List Bool) :=
  ((List.range glen).map fun i => projectiveToken g.encInfo N i (x₀.getD i false),
   (List.range k).map fun j =>
     (projectiveToken g.encInfo N (glen + j) false,
      projectiveToken g.encInfo N (glen + j) true))

@[local fun_prop]
private theorem garblerMsgAndOffers_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {g : γ → Scheme.Garbled} {N glen k : γ → ℕ} {x₀ : γ → List Bool}
    (hg : ComputableInPolyTime g enc Scheme.encGarbled)
    (hN : ComputableInPolyTime N enc encUnary) (hglen : ComputableInPolyTime glen enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hx₀ : ComputableInPolyTime x₀ enc encBits) :
    ComputableInPolyTime (fun a => garblerMsgAndOffers (g a) (N a) (glen a) (k a) (x₀ a)) enc
      (encProd (encList encBits) (encList (encProd encBits encBits))) := by
  have hproj : ComputableInPolyTime
      (fun ((encInfo, N), i, b) => projectiveToken encInfo N i b)
      (encProd (encProd encBits encUnary) (encProd encUnary encBool)) encBits := by
    polytime [projectiveToken]
  realize_ppt [garblerMsgAndOffers]

private theorem garblerMsgAndOffers_snd (n : ℕ) (c : Params G) (x₀ : List Bool)
    (gCoins : List Bool) :
    (garblerMsgAndOffers (G.gb n c.fn gCoins) (G.inLen c.fn) c.garblerLen c.evaluatorLen x₀).2 =
      List.ofFn fun j =>
        (garblerOffer G n c gCoins j false, garblerOffer G n c gCoins j true) :=
  List.ext_getElem (by simp [garblerMsgAndOffers]) fun j h₁ _ => by
    simp [garblerMsgAndOffers, garblerOffer]

private theorem garblerMsgAndOffers_ofFn (n : ℕ) (c : Params G) (x₀ : BitString c.garblerLen)
    (gCoins : List Bool) :
    garblerMsgAndOffers (G.gb n c.fn gCoins) (G.inLen c.fn) c.garblerLen c.evaluatorLen
        (List.ofFn x₀) =
      ((garblerMessage G n c x₀ gCoins).labels,
        List.ofFn fun j =>
          (garblerOffer G n c gCoins j false, garblerOffer G n c gCoins j true)) :=
  Prod.ext (List.ext_getElem (by simp [garblerMsgAndOffers, garblerMessage]) fun i h₁ _ => by
      have hi : i < c.garblerLen := by simpa [garblerMsgAndOffers] using h₁
      simp [garblerMsgAndOffers, garblerMessage, List.getD_eq_getElem?_getD, hi])
    (garblerMsgAndOffers_snd n c (List.ofFn x₀) gCoins)

/-- Assemble party input representations for `batchOTInputEncoding`. -/
private def batchOTInputRepOf (offers : List (List Bool × List Bool)) (choices : List Bool)
    (i : Fin 2) : BatchOTInputRep i :=
  Fin.cases (motive := BatchOTInputRep) offers (fun _ => choices) i

/-- Shared PPT proof for the choosing stage of `oneSidedTransferEnv` and `transferEnv`. -/
private theorem isPPT_transferEnv_choose {encFn : Fn ↪ List Bool} {c : ℕ → Params G}
    {encDesc : Desc ↪ List Bool}
    {chooseZ : (n : ℕ) → (d : Desc) → ProbComp (((i : Fin 2) → Input (c n) i) × List Bool)}
    (heff : G.IsEfficient encFn) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hchoose : IsPPTOn (encProd encUnary encDesc) (encProd (encDPi (inputEncoding G).enc) encBits)
      fun (n, d) => (fun p => ((fun i => (inputEncoding G).rep n (c n) i (p.1 i)), p.2)) <$>
        chooseZ n d) :
    IsPPTOn (encProd encUnary encDesc)
      (encProd (encDPi (batchOTInputEncoding c).enc) encBits)
      fun (n, d) => do
        let p ← chooseZ n d
        let gCoins ← BitString.sampleList (G.coins n (c n).fn)
        let msg := garblerMessage G n (c n) (p.1 0) gCoins
        return (fun i => (batchOTInputEncoding c).rep n d i
            (transferQueries n (c n) p.1 (coinTuple gCoins) i),
          encTransferEnvState ⟨p.2, List.ofFn (p.1 0), List.ofFn (p.1 1),
            gCoins, msg.fn, msg.labels, msg.decInfo⟩) := by
  let E_arg := encProd (encProd (encProd encUnary encDesc)
    (encProd (encDPi (inputEncoding G).enc) encBits)) encBits
  have := heff.gb
  have := heff.inLen
  have := heff.coins
  have hc_arg : ComputableInPolyTime (fun a => c a.1.1.1) E_arg (encParams encFn) := by polytime
  have hel_arg := encParams_evaluatorLen_polyTime hc_arg heff.inLen
  have hx0_arg : ComputableInPolyTime (fun a => a.1.2.1 0) E_arg encBits := by polytime
  have hx1_arg : ComputableInPolyTime (fun a => a.1.2.1 1) E_arg encBits := by polytime
  have hrep : ComputableInPolyTime
      (fun a => batchOTInputRepOf (garblerMsgAndOffers (G.gb a.1.1.1 (c a.1.1.1).fn a.2)
          (G.inLen (c a.1.1.1).fn) (c a.1.1.1).garblerLen (c a.1.1.1).evaluatorLen (a.1.2.1 0)).2
        (a.1.2.1 1)) E_arg (encDPi (batchOTInputEncoding (Desc := Desc) c).enc) :=
    ComputableInPolyTime.dpi fun i => by
      fin_cases i
      · change ComputableInPolyTime (fun a => (garblerMsgAndOffers _ _ _ _ _).2) _ _
        polytime
      · exact hx1_arg
  have hst : ComputableInPolyTime (fun a =>
        let g := G.gb a.1.1.1 (c a.1.1.1).fn a.2
        let mo := garblerMsgAndOffers g (G.inLen (c a.1.1.1).fn) (c a.1.1.1).garblerLen
          (c a.1.1.1).evaluatorLen (a.1.2.1 0)
        encTransferEnvState ⟨a.1.2.2, a.1.2.1 0, a.1.2.1 1, a.2, g.fn, mo.1, g.decInfo⟩)
      E_arg encBits :=
    (show ComputableInPolyTime (fun a =>
        let g := G.gb a.1.1.1 (c a.1.1.1).fn a.2
        let mo := garblerMsgAndOffers g (G.inLen (c a.1.1.1).fn) (c a.1.1.1).garblerLen
          (c a.1.1.1).evaluatorLen (a.1.2.1 0)
        (⟨a.1.2.2, a.1.2.1 0, a.1.2.1 1, a.2, g.fn, mo.1, g.decInfo⟩ : TransferEnvState))
      E_arg encTransferEnvState by polytime).encoding_comp
  have hcoins : IsPPTOn (encProd (encProd encUnary encDesc)
      (encProd (encDPi (inputEncoding G).enc) encBits)) encBits
      (fun a => BitString.sampleList (G.coins a.1.1 (c a.1.1).fn)) :=
    isPPTOn_sampleList.preprocess (by polytime)
  refine ((hchoose.bind_pair (hcoins.map_pair .id')).map (hrep.prod hst)).congr fun ⟨n, d⟩ => ?_
  simp only [pmf_norm]
  refine Eq.trans ?_ (ProbComp.eval_bind _ _).symm
  refine congrArg (PMF.bind _) (funext fun p => Eq.trans ?_ (ProbComp.eval_bind _ _).symm)
  refine congrArg (PMF.bind _) (funext fun gCoins =>
    congrArg PMF.pure (Prod.ext (funext fun i => ?_) ?_))
  · fin_cases i
    · exact congrArg Prod.snd (garblerMsgAndOffers_ofFn n (c n) (p.1 0) gCoins)
    · rfl
  · exact congrArg (fun ls => encTransferEnvState ⟨p.2, List.ofFn (p.1 0), List.ofFn (p.1 1),
      gCoins, (G.gb n (c n).fn gCoins).fn, ls, (G.gb n (c n).fn gCoins).decInfo⟩)
      (congrArg Prod.fst (garblerMsgAndOffers_ofFn n (c n) (p.1 0) gCoins))

/-- Helper computing the decoded output word `y` from `GuessInput (batchOTFamily c OT) I`. -/
private noncomputable def evalOutputFromGuess {c : ℕ → Params G}
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ())}
    {I : Finset (Fin 2)} (x : GuessInput (batchOTFamily c OT) I) : List Bool :=
  let s := transferEnvStateDecoder.decode x.state
  (G.decode s.msgDecInfo (G.evalGarbled s.msgFn
    (s.msgLabels ++ List.ofFn (x.outputs 1)).flatten)).getD []

private theorem evalOutputFromGuess_polyTime {encFn : Fn ↪ List Bool} {c : ℕ → Params G}
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ())}
    {I : Finset (Fin 2)} {encDesc : Desc ↪ List Bool}
    {coinsOT : PartyEncoding Desc 2 Coins₂}
    {recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i}
    (heff : G.IsEfficient encFn) :
    ComputableInPolyTime (evalOutputFromGuess (G := G) (c := c) (OT := OT) (I := I))
      (encGuessInput (batchOTEncoding c encDesc coinsOT recvOT)) encBits := by
  let E := batchOTEncoding (OT := OT) c encDesc coinsOT recvOT
  have hst := transferEnvStateDecoder.computableInPolyTime.comp
    (encGuessInput_state_polyTime (I := I) E .id')
  have hot1 : ComputableInPolyTime (fun x : GuessInput (batchOTFamily c OT) I =>
      List.ofFn (x.outputs 1)) (encGuessInput E) (encList encBits) :=
    E.output.encAll_apply_polyTime (encGuessInput_outputs_polyTime (I := I) E .id') 1
  have := heff.decode
  have := heff.evalGarbled
  have := (ComputableInDegree.listAppend encBits).computableInPolyTime
  have := (ComputableInDegree.optionGetD encBits []).computableInPolyTime
  have hflat : ComputableInPolyTime (fun x : GuessInput (batchOTFamily c OT) I =>
      ((transferEnvStateDecoder.decode x.state).msgLabels ++ List.ofFn (x.outputs 1)).flatten)
      (encGuessInput E) encBits :=
    ComputableInPolyTime.bitsFlatten (by polytime)
  polytime [evalOutputFromGuess]

/-- Truncate-or-pad a computed word to a computed length via `BitString.ofList`. -/
private theorem ofFn_ofList_polyTime {γ : Type} {enc : γ ↪ List Bool} {len : γ → ℕ}
    {w : γ → List Bool} (hlen : ComputableInPolyTime len enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => List.ofFn (BitString.ofList (len a) (w a))) enc encBits :=
  (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsAppend hw
    ((ComputableInPolyTime.bitsReplicate false).comp hlen)) hlen).of_enc_eq
    fun a => congrArg encBits (BitString.ofFn_ofList_eq_take (len a) (w a))

/-- Shared evaluator-view word record built from a batched-OT `GuessInput`. -/
private noncomputable def evaluatorViewFromGuess {c : ℕ → Params G}
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ())}
    {I : Finset (Fin 2)} (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i)
    (h1 : (1 : Fin 2) ∈ I) (x : GuessInput (batchOTFamily c OT) I) : ComposedEvaluatorView :=
  let s := transferEnvStateDecoder.decode x.state
  ⟨List.ofFn (BitString.ofList (c x.secParam).evaluatorLen s.evaluatorInput),
    s.msgFn, s.msgLabels, s.msgDecInfo,
    coinsOT.enc 1 (coinsOT.rep x.secParam x.desc 1 (x.views ⟨1, h1⟩).coins),
    recvOT.enc 1 (recvOT.rep x.secParam x.desc 1 (x.views ⟨1, h1⟩).received)⟩

/-- Shared evaluator-view builder for `isPPT_oneSidedTransferEnv` and `isPPT_transferEnv`. -/
private theorem composedEvaluatorView_fromGuess_polyTime {encFn : Fn ↪ List Bool}
    {c : ℕ → Params G}
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ())}
    {I : Finset (Fin 2)} {encDesc : Desc ↪ List Bool}
    {coinsOT : PartyEncoding Desc 2 Coins₂}
    {recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i}
    (heff : G.IsEfficient encFn) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (h1 : (1 : Fin 2) ∈ I) :
    ComputableInPolyTime (evaluatorViewFromGuess (G := G) (c := c) (OT := OT) coinsOT recvOT h1)
      (encGuessInput (batchOTEncoding c encDesc coinsOT recvOT)) encComposedEvaluatorView := by
  let E_ot := batchOTEncoding (OT := OT) c encDesc coinsOT recvOT
  have hst := transferEnvStateDecoder.computableInPolyTime.comp
      (encGuessInput_state_polyTime (I := I) E_ot .id')
  have hel := encParams_evaluatorLen_polyTime
    (hc.comp (encGuessInput_secParam_polyTime (I := I) E_ot .id')) heff.inLen
  have hv := E_ot.view.encCoalition_apply_polyTime
    (encGuessInput_views_polyTime (I := I) E_ot .id') ⟨1, h1⟩
  exact encComposedEvaluatorView_mk_polyTime
    (ofFn_ofList_polyTime hel (encTransferEnvState_evaluatorInput_polyTime hst))
    (encTransferEnvState_msgFn_polyTime hst) (encTransferEnvState_msgLabels_polyTime hst)
    (encTransferEnvState_msgDecInfo_polyTime hst)
    (encBatchOTReceiverView_coins_polyTime hv) (encBatchOTReceiverView_received_polyTime hv)

/-- Shared PPT proof for the guessing stage of `oneSidedTransferEnv` and `transferEnv`. -/
private theorem isPPT_transferEnv_guess {P : ProtocolFamily 2} {c : ℕ → Params G}
    {spec₂ : ℕ → P.Desc → MultiOracleSpec}
    {sc₂ : (n : ℕ) → (d : P.Desc) → Schedule 2 (spec₂ n d)}
    {Coins₂ : (n : ℕ) → (d : P.Desc) → Fin 2 → Type}
    {OT : (n : ℕ) → (d : P.Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ())}
    {I : Finset (Fin 2)} {coinsOT : PartyEncoding P.Desc 2 Coins₂}
    {recvOT : PartyEncoding P.Desc 2 fun n d i => (sc₂ n d).Received i}
    {E_c : P.Encoding} {Z : Environment P I} (hZ : Z.IsPPT E_c)
    {viewsOf : (x : GuessInput (batchOTFamily c OT) I) → (i : I) →
      PartyView (P.In x.secParam x.desc) (P.Coins x.secParam x.desc) (P.sc x.secParam x.desc) i.val}
    {outsOf : (x : GuessInput (batchOTFamily c OT) I) → (i : Fin 2) → P.Out x.secParam x.desc i}
    {viewRep : (x : GuessInput (batchOTFamily c OT) I) → (i : I) → E_c.view.Rep i}
    (hviews : ComputableInPolyTime viewRep
      (encGuessInput (batchOTEncoding c E_c.desc coinsOT recvOT))
      (encDPi fun i : I => E_c.view.enc i))
    (houts : ComputableInPolyTime
      (fun x : GuessInput (batchOTFamily c OT) I =>
        E_c.output.encAll x.secParam x.desc (outsOf x))
      (encGuessInput (batchOTEncoding c E_c.desc coinsOT recvOT)) encBits)
    (hv_eq : ∀ (x : GuessInput (batchOTFamily c OT) I) (i : I),
      viewRep x i = E_c.view.rep x.secParam x.desc i (viewsOf x i)) :
    IsPPTOn (encGuessInput (batchOTEncoding c E_c.desc coinsOT recvOT)) encBool
      fun x => Z.guess x.secParam x.desc (transferEnvStateDecoder.decode x.state).envState
        (viewsOf x, outsOf x) := by
  let E_ot := batchOTEncoding (OT := OT) c E_c.desc coinsOT recvOT
  obtain ⟨W, hW, hWeq⟩ := hZ.guess.exists_bool_factor (encGuessInput_apply (I := I) E_c)
  have hsec := encGuessInput_secParam_polyTime (I := I) E_ot .id'
  have hdesc := encGuessInput_desc_polyTime (I := I) E_ot .id'
  have hst := transferEnvStateDecoder.computableInPolyTime.comp
    (encGuessInput_state_polyTime (I := I) E_ot .id')
  have hvenc := hviews.encoding_comp
  have hprep : ComputableInPolyTime (fun x : GuessInput (batchOTFamily c OT) I =>
        (x.secParam, x.desc, (transferEnvStateDecoder.decode x.state).envState,
          encDPi (fun i : I => E_c.view.enc i) (viewRep x),
          E_c.output.encAll x.secParam x.desc (outsOf x)))
      (encGuessInput E_ot) (encGuessInputFields (P := P) E_c) := by polytime
  refine (hW.preprocess hprep).congr fun x => ?_
  refine congrArg ProbComp.eval
    (Eq.trans (congrArg W ?_) (hWeq ⟨x.secParam, x.desc,
      (transferEnvStateDecoder.decode x.state).envState, viewsOf x, outsOf x⟩).symm)
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)))
  exact congrArg (encDPi fun i : I => E_c.view.enc i) (funext (hv_eq x))

/-- Encoding equality reducing `pullScheduleReceived ∘ pushScheduleReceivedRestrict` for any
coalition `I` and member `i ∈ I`. -/
private theorem enc_recvOT_pull_push {c : ℕ → Params G}
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) (n : ℕ) (d : Desc)
    (I : Finset (Fin 2))
    (views : (i : I) → PartyView ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ())
      (Coins₂ n d) (sc₂ n d) i.val)
    (i : Fin 2) (hi : i ∈ I) :
    recvOT.enc i (recvOT.rep n d i
      (pullScheduleReceived (Function.Embedding.refl (Fin 2)) (sc₂ n d) rfl
        (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) I (sc₂ n d)
          (fun t => (views ⟨t.val, mem_subCoalition.1 t.property⟩).received) ⟨i, hi⟩))) =
      recvOT.enc i (recvOT.rep n d i (views ⟨i, hi⟩).received) :=
  congrArg (fun r => recvOT.enc i (recvOT.rep n d i r))
    (pullScheduleReceived_pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) I
      (sc₂ n d) (fun t => (views ⟨t.val, mem_subCoalition.1 t.property⟩).received) (s := i) hi)

/-- Shared garbler base-view builder for `isPPT_oneSidedTransferEnv` and `isPPT_transferEnv`. -/
private noncomputable def garblerViewBaseFromGuess {c : ℕ → Params G}
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ())}
    {I : Finset (Fin 2)} (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i)
    (h0 : (0 : Fin 2) ∈ I) (x : GuessInput (batchOTFamily c OT) I) :
    ComposedOneSidedGarblerView :=
  let s := transferEnvStateDecoder.decode x.state
  ⟨List.ofFn (BitString.ofList (c x.secParam).garblerLen s.garblerInput), s.garblerCoins,
    coinsOT.enc 0 (coinsOT.rep x.secParam x.desc 0 (x.views ⟨0, h0⟩).coins),
    recvOT.enc 0 (recvOT.rep x.secParam x.desc 0 (x.views ⟨0, h0⟩).received)⟩

private theorem garblerViewBaseFromGuess_polyTime {encFn : Fn ↪ List Bool}
    {c : ℕ → Params G}
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ())}
    {I : Finset (Fin 2)} {encDesc : Desc ↪ List Bool}
    {coinsOT : PartyEncoding Desc 2 Coins₂}
    {recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i}
    (hc : ComputableInPolyTime c encUnary (encParams encFn)) (h0 : (0 : Fin 2) ∈ I) :
    ComputableInPolyTime (garblerViewBaseFromGuess (G := G) (c := c) (OT := OT) coinsOT recvOT h0)
      (encGuessInput (batchOTEncoding c encDesc coinsOT recvOT))
      encComposedOneSidedGarblerView := by
  let E_ot := batchOTEncoding (OT := OT) c encDesc coinsOT recvOT
  have hst := transferEnvStateDecoder.computableInPolyTime.comp
    (encGuessInput_state_polyTime (I := I) E_ot .id')
  have hgl := encParams_garblerLen_polyTime
    (hc.comp (encGuessInput_secParam_polyTime (I := I) E_ot .id'))
  have hv := E_ot.view.encCoalition_apply_polyTime
    (encGuessInput_views_polyTime (I := I) E_ot .id') ⟨0, h0⟩
  exact encComposedOneSidedGarblerView_mk_polyTime
    (ofFn_ofList_polyTime hgl (encTransferEnvState_garblerInput_polyTime hst))
    (encTransferEnvState_garblerCoins_polyTime hst)
    (encBatchOTSenderView_coins_polyTime hv) (encBatchOTSenderView_received_polyTime hv)

private theorem isPPT_transferEnv_guess_twoParty {P : ProtocolFamily 2} {c : ℕ → Params G}
    {spec₂ : ℕ → P.Desc → MultiOracleSpec}
    {sc₂ : (n : ℕ) → (d : P.Desc) → Schedule 2 (spec₂ n d)}
    {Coins₂ : (n : ℕ) → (d : P.Desc) → Fin 2 → Type}
    {OT : (n : ℕ) → (d : P.Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ())}
    {I : Finset (Fin 2)} {coinsOT : PartyEncoding P.Desc 2 Coins₂}
    {recvOT : PartyEncoding P.Desc 2 fun n d i => (sc₂ n d).Received i}
    {E_c : P.Encoding} {Z : Environment P I} (hZ : Z.IsPPT E_c)
    {viewsOf : (x : GuessInput (batchOTFamily c OT) I) → (i : I) →
      PartyView (P.In x.secParam x.desc) (P.Coins x.secParam x.desc) (P.sc x.secParam x.desc) i.val}
    {outsOf : (x : GuessInput (batchOTFamily c OT) I) → (i : Fin 2) → P.Out x.secParam x.desc i}
    (gView : (h0 : (0 : Fin 2) ∈ I) → GuessInput (batchOTFamily c OT) I → E_c.view.Rep 0)
    (eView : (h1 : (1 : Fin 2) ∈ I) → GuessInput (batchOTFamily c OT) I → E_c.view.Rep 1)
    (hgView : ∀ h0, ComputableInPolyTime (gView h0)
      (encGuessInput (batchOTEncoding c E_c.desc coinsOT recvOT)) (E_c.view.enc 0))
    (heView : ∀ h1, ComputableInPolyTime (eView h1)
      (encGuessInput (batchOTEncoding c E_c.desc coinsOT recvOT)) (E_c.view.enc 1))
    (houts : ComputableInPolyTime
      (fun x : GuessInput (batchOTFamily c OT) I => E_c.output.encAll x.secParam x.desc (outsOf x))
      (encGuessInput (batchOTEncoding c E_c.desc coinsOT recvOT)) encBits)
    (hgEq : ∀ x h0, gView h0 x = E_c.view.rep x.secParam x.desc 0 (viewsOf x ⟨0, h0⟩))
    (heEq : ∀ x h1, eView h1 x = E_c.view.rep x.secParam x.desc 1 (viewsOf x ⟨1, h1⟩)) :
    IsPPTOn (encGuessInput (batchOTEncoding c E_c.desc coinsOT recvOT)) encBool
      fun x => Z.guess x.secParam x.desc (transferEnvStateDecoder.decode x.state).envState
        (viewsOf x, outsOf x) := by
  let viewRep : (x : GuessInput (batchOTFamily c OT) I) → (i : I) → E_c.view.Rep i :=
    fun x i => Fin.cases (motive := fun j => j ∈ I → E_c.view.Rep j)
      (fun h0 => gView h0 x)
      (Fin.cases (motive := fun k => k.succ ∈ I → E_c.view.Rep k.succ)
        (fun h1 => eView h1 x) (fun k => k.elim0)) i.val i.property
  refine isPPT_transferEnv_guess hZ (viewRep := viewRep)
    (ComputableInPolyTime.dpi fun ⟨j, hj⟩ => ?_) houts fun x ⟨j, hj⟩ => ?_
  · fin_cases j
    · exact hgView hj
    · exact heView hj
  · fin_cases j
    · exact hgEq x hj
    · exact heEq x hj

/-- **Uniform strict-PPT certificate for `oneSidedTransferEnv`**: holds for **every** coalition
`I : Finset (Fin 2)` whenever `G.IsEfficient encFn`, `c` is polynomial time, and `Z` is PPT for
`composedOneSidedEncoding`. -/
theorem isPPT_oneSidedTransferEnv {encFn : Fn ↪ List Bool} {c : ℕ → Params G}
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ())}
    {I : Finset (Fin 2)} {encDesc : Desc ↪ List Bool}
    {coinsOT : PartyEncoding Desc 2 Coins₂}
    {recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i}
    {Z : Environment (composedOneSidedFamily G c OT) I}
    (heff : G.IsEfficient encFn) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hZ : Z.IsPPT (composedOneSidedEncoding G c encDesc coinsOT recvOT)) :
    (oneSidedTransferEnv G c OT I Z).IsPPT (batchOTEncoding c encDesc coinsOT recvOT) where
  choose := (isPPT_transferEnv_choose (G := G) (c := c) (encDesc := encDesc)
      (chooseZ := fun n d => (fun ch => (ch.inputs, ch.state)) <$> Z.choose n d) heff hc
      (hZ.choose.congr fun (n, d) => by
        simp only [composedOneSidedEncoding, pmf_norm]
        rfl)).congr fun (n, d) => by
    simp only [oneSidedTransferEnv, batchOTEncoding, pmf_norm]
    rfl
  guess := by
    let E_c := composedOneSidedEncoding G c (OT := OT) encDesc coinsOT recvOT
    have hy := evalOutputFromGuess_polyTime (G := G) (c := c) (OT := OT) (I := I)
      (encDesc := encDesc) (coinsOT := coinsOT) (recvOT := recvOT) heff
    refine isPPT_transferEnv_guess_twoParty (E_c := E_c) hZ
      (garblerViewBaseFromGuess coinsOT recvOT) (evaluatorViewFromGuess coinsOT recvOT)
      (fun h0 => garblerViewBaseFromGuess_polyTime hc h0)
      (fun h1 => composedEvaluatorView_fromGuess_polyTime heff hc h1)
      ((ComputableInPolyTime.dpi (enc := E_c.output.enc) fun i => by
        fin_cases i
        · exact .const []
        · exact hy).encoding_comp)
      (fun x h0 => by
        change garblerViewBaseFromGuess coinsOT recvOT h0 x =
          composedOneSidedGarblerViewWords c coinsOT recvOT x.secParam x.desc _
        simp only [garblerViewBaseFromGuess, composedOneSidedGarblerViewWords,
          Schedule.Received.split_append]
        exact congrArg _ (enc_recvOT_pull_push recvOT x.secParam x.desc I x.views 0 h0).symm)
      (fun x h1 => by
        change evaluatorViewFromGuess coinsOT recvOT h1 x =
          composedOneSidedEvaluatorViewWords c coinsOT recvOT x.secParam x.desc _
        simp only [evaluatorViewFromGuess, composedOneSidedEvaluatorViewWords,
          Schedule.Received.split_append]
        exact congrArg _ (enc_recvOT_pull_push recvOT x.secParam x.desc I x.views 1 h1).symm)

/-- **Uniform strict-PPT certificate for `transferEnv`**: holds for **every** coalition
`I : Finset (Fin 2)` whenever `G.IsEfficient encFn`, `c` is polynomial time, and `Z` is PPT for
`composedEncoding`. -/
theorem isPPT_transferEnv {encFn : Fn ↪ List Bool} {c : ℕ → Params G}
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ())}
    {I : Finset (Fin 2)} {encDesc : Desc ↪ List Bool}
    {coinsOT : PartyEncoding Desc 2 Coins₂}
    {recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i}
    {Z : Environment (composedFamily G c OT) I}
    (heff : G.IsEfficient encFn) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hZ : Z.IsPPT (composedEncoding G c encDesc coinsOT recvOT)) :
    (transferEnv G c OT I Z).IsPPT (batchOTEncoding c encDesc coinsOT recvOT) where
  choose := (isPPT_transferEnv_choose (G := G) (c := c) (encDesc := encDesc)
      (chooseZ := fun n d => (fun ch => (ch.inputs, ch.state)) <$> Z.choose n d) heff hc
      (hZ.choose.congr fun (n, d) => by
        simp only [composedEncoding, pmf_norm]
        rfl)).congr fun (n, d) => by
    simp only [transferEnv, batchOTEncoding, pmf_norm]
    rfl
  guess := by
    let E_c := composedEncoding G c (OT := OT) encDesc coinsOT recvOT
    have hy := evalOutputFromGuess_polyTime (G := G) (c := c) (OT := OT) (I := I)
      (encDesc := encDesc) (coinsOT := coinsOT) (recvOT := recvOT) heff
    refine isPPT_transferEnv_guess_twoParty (E_c := E_c) hZ
      (fun h0 x =>
        let g := garblerViewBaseFromGuess coinsOT recvOT h0 x
        ⟨g.input, g.coins, g.otCoins, g.otRecv, evalOutputFromGuess x⟩)
      (evaluatorViewFromGuess coinsOT recvOT)
      (fun h0 => by
        have hg := garblerViewBaseFromGuess_polyTime (G := G) (c := c) (OT := OT)
          (encDesc := encDesc) (coinsOT := coinsOT) (recvOT := recvOT) hc h0
        exact encComposedGarblerView_mk_polyTime (encComposedOneSidedGarblerView_input_polyTime hg)
          (encComposedOneSidedGarblerView_coins_polyTime hg)
          (encComposedOneSidedGarblerView_otCoins_polyTime hg)
          (encComposedOneSidedGarblerView_otRecv_polyTime hg) hy)
      (fun h1 => composedEvaluatorView_fromGuess_polyTime heff hc h1)
      ((ComputableInPolyTime.dpi (enc := E_c.output.enc) fun _ => hy).encoding_comp)
      (fun x h0 => by
        change (⟨_, _, _, _, _⟩ : ComposedGarblerView) =
          composedGarblerViewWords c coinsOT recvOT x.secParam x.desc _
        simp only [garblerViewBaseFromGuess, composedGarblerViewWords,
          Schedule.Received.split_append]
        exact congrArg (fun r => ComposedGarblerView.mk _ _ _ r _)
          (enc_recvOT_pull_push recvOT x.secParam x.desc I x.views 0 h0).symm)
      (fun x h1 => by
        change evaluatorViewFromGuess coinsOT recvOT h1 x =
          composedEvaluatorViewWords c coinsOT recvOT x.secParam x.desc _
        simp only [evaluatorViewFromGuess, composedEvaluatorViewWords,
          Schedule.Received.split_append]
        exact congrArg _ (enc_recvOT_pull_push recvOT x.secParam x.desc I x.views 1 h1).symm)

/-! ### Exact both-world equalities linking transfer environments to `PlainComposition` -/

private theorem inputOfState_ofFn (c : Params G) (envSt gCoins fn dec : List Bool)
    (labels : List (List Bool)) (x : (i : Fin 2) → Input c i) :
    inputOfState c ⟨envSt, List.ofFn (x 0), List.ofFn (x 1), gCoins, fn, labels, dec⟩ = x := by
  funext i
  fin_cases i
  · exact BitString.ofList_ofFn (x 0)
  · exact BitString.ofList_ofFn (x 1)

private theorem eval_batchOTGame_transferEnv_core (c : ℕ → Params G)
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ()))
    (W₂ : WorldFamily (batchOTFamily c OT)) (setup : ℕ → PMF Desc) (I : Finset (Fin 2))
    (S_OT : SimulatorFamily (batchOTFamily c OT) I) (n : ℕ) (b : Bool)
    (chooseZ : (d : Desc) → ProbComp (((i : Fin 2) → Input (c n) i) × List Bool))
    (E : Environment (batchOTFamily c OT) I)
    (hchoose : ∀ d, E.choose n d = do
      let p ← chooseZ d
      let gCoins ← BitString.sampleList (G.coins n (c n).fn)
      let msg := garblerMessage G n (c n) (p.1 0) gCoins
      return ⟨transferQueries n (c n) p.1 (coinTuple gCoins),
        encTransferEnvState ⟨p.2, List.ofFn (p.1 0), List.ofFn (p.1 1),
          gCoins, msg.fn, msg.labels, msg.decInfo⟩⟩)
    (dist : (d : Desc) → ((i : Fin 2) → Input (c n) i) → ((i : Fin 2) → Coins i) → List Bool →
      ((s : subCoalition (Function.Embedding.refl (Fin 2)) I) →
          PartyView ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
            (sc₂ n d) s.val) ×
        ((s : Fin 2) → (batchOTSpec (c n).evaluatorLen (List Bool)).Answer () s) → ProbComp Bool)
    (hguess : ∀ d x st gCoins
      (otRes : ((s : I) → PartyView ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ())
            (Coins₂ n d) (sc₂ n d) s.val) ×
          ((s : Fin 2) → (batchOTSpec (c n).evaluatorLen (List Bool)).Answer () s)),
      E.guess n d (encTransferEnvState ⟨st, List.ofFn (x 0), List.ofFn (x 1), gCoins,
          (garblerMessage G n (c n) (x 0) gCoins).fn,
          (garblerMessage G n (c n) (x 0) gCoins).labels,
          (garblerMessage G n (c n) (x 0) gCoins).decInfo⟩) otRes =
        dist d x (coinTuple gCoins) st
          (fun s => otRes.1 ⟨s.val, mem_subCoalition.1 s.property⟩, otRes.2)) :
    (if b then (batchOTFamily c OT).realGame W₂ setup I E n
     else (batchOTFamily c OT).idealGame
       (fun m _ => batchOTFunctionality (c m).evaluatorLen (List Bool)) setup I S_OT E n) =
      (setup n).bind fun d => (ProbComp.eval (chooseZ d)).bind fun p =>
        (ProbComp.eval (OracleComp.pi (oneSidedProtocol G n (c n)).sampleCoins)).bind fun r =>
          (if b then (OT n d).realJoint (W₂ n d) (subCoalition (Function.Embedding.refl (Fin 2)) I)
              (transferQueries n (c n) p.1 r)
           else ProbComp.eval (idealJoint (batchOTFunctionality (c n).evaluatorLen (List Bool))
              (subCoalition (Function.Embedding.refl (Fin 2)) I)
              ((subCoalition_refl I).symm ▸ S_OT n d) (transferQueries n (c n) p.1 r))).bind
            fun otRes => ProbComp.eval (dist d p.1 r p.2 otRes) := by
  rw [eval_pi_sampleCoins G]
  have hcast (d : Desc) (x : (i : Fin 2) → Input (c n) i) (st gCoins : List Bool)
      (h : subCoalition (Function.Embedding.refl (Fin 2)) I = I) :
      (if b then (OT n d).realJoint (W₂ n d) I (transferQueries n (c n) x (coinTuple gCoins))
       else ProbComp.eval (idealJoint (batchOTFunctionality (c n).evaluatorLen (List Bool)) I
          (S_OT n d) (transferQueries n (c n) x (coinTuple gCoins)))).bind
        (fun otRes => ProbComp.eval (E.guess n d
          (encTransferEnvState ⟨st, List.ofFn (x 0), List.ofFn (x 1), gCoins,
            (garblerMessage G n (c n) (x 0) gCoins).fn,
            (garblerMessage G n (c n) (x 0) gCoins).labels,
            (garblerMessage G n (c n) (x 0) gCoins).decInfo⟩) otRes)) =
      (if b then (OT n d).realJoint (W₂ n d) (subCoalition (Function.Embedding.refl (Fin 2)) I)
          (transferQueries n (c n) x (coinTuple gCoins))
       else ProbComp.eval (idealJoint (batchOTFunctionality (c n).evaluatorLen (List Bool))
          (subCoalition (Function.Embedding.refl (Fin 2)) I)
          (h.symm ▸ S_OT n d) (transferQueries n (c n) x (coinTuple gCoins)))).bind
        (fun otRes => ProbComp.eval (dist d x (coinTuple gCoins) st otRes)) := by
    have hstep : ∀ (J : Finset (Fin 2)) (hJ : J = I)
        (dist' : ((s : J) → PartyView ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ())
            (Coins₂ n d) (sc₂ n d) s.val) ×
          ((s : Fin 2) → (batchOTSpec (c n).evaluatorLen (List Bool)).Answer () s) → ProbComp Bool),
        (∀ otRes, E.guess n d (encTransferEnvState ⟨st, List.ofFn (x 0), List.ofFn (x 1), gCoins,
            (garblerMessage G n (c n) (x 0) gCoins).fn,
            (garblerMessage G n (c n) (x 0) gCoins).labels,
            (garblerMessage G n (c n) (x 0) gCoins).decInfo⟩) otRes =
          dist' (fun s => otRes.1 ⟨s.val, hJ ▸ s.property⟩, otRes.2)) →
        (if b then (OT n d).realJoint (W₂ n d) I (transferQueries n (c n) x (coinTuple gCoins))
         else ProbComp.eval (idealJoint (batchOTFunctionality (c n).evaluatorLen (List Bool)) I
            (S_OT n d) (transferQueries n (c n) x (coinTuple gCoins)))).bind
          (fun otRes => ProbComp.eval (E.guess n d
            (encTransferEnvState ⟨st, List.ofFn (x 0), List.ofFn (x 1), gCoins,
              (garblerMessage G n (c n) (x 0) gCoins).fn,
              (garblerMessage G n (c n) (x 0) gCoins).labels,
              (garblerMessage G n (c n) (x 0) gCoins).decInfo⟩) otRes)) =
        (if b then (OT n d).realJoint (W₂ n d) J (transferQueries n (c n) x (coinTuple gCoins))
         else ProbComp.eval (idealJoint (batchOTFunctionality (c n).evaluatorLen (List Bool)) J
            (hJ.symm ▸ S_OT n d) (transferQueries n (c n) x (coinTuple gCoins)))).bind
          (fun otRes => ProbComp.eval (dist' otRes)) := by
      rintro J rfl dist' hd
      exact congrArg (PMF.bind _) (funext fun otRes => congrArg ProbComp.eval (hd otRes))
    exact hstep _ h (dist d x (coinTuple gCoins) st) (hguess d x st gCoins)
  cases b <;>
    simp only [Bool.false_eq_true, ↓reduceIte, ProtocolFamily.realGame, ProtocolFamily.idealGame,
      hchoose, BitString.eval_sampleList, pmf_norm] <;>
    exact congrArg (PMF.bind _) (funext fun d => congrArg (PMF.bind _) (funext fun p =>
      congrArg (PMF.bind _) (funext fun gCoins => by
        simpa only [Bool.false_eq_true, ↓reduceIte] using
          hcast d p.1 p.2 gCoins (subCoalition_refl I))))

/-- **Exact both-world (`realGame` / `idealGame`) equality for `oneSidedTransferEnv`**: for every
garbling scheme `G`, parameters `c`, batched-OT protocol family `OT`, world `W₂`, setup `setup`,
coalition `I`, batched-OT simulator `S_OT`, placeholder simulator `S₂`, environment `Z`, parameter
`n`, and world selector `b : Bool`, running `oneSidedTransferEnv` in `batchOTFamily`'s real (`true`)
or ideal (`false`) game has the exact law of drawing `(d, ch, r)` and running
`oneSidedTransferDistinguisher` on the batched-OT real or ideal joint distribution. -/
theorem eval_batchOTGame_oneSidedTransferEnv (c : ℕ → Params G)
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ()))
    (W₂ : WorldFamily (batchOTFamily c OT)) (setup : ℕ → PMF Desc) (I : Finset (Fin 2))
    (S_OT : SimulatorFamily (batchOTFamily c OT) I)
    (S₂ : (n : ℕ) → (d : Desc) → (_ : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n d) ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ())
        (Coins₂ n d) ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ()) J)
    (Z : Environment (composedOneSidedFamily G c OT) I) (n : ℕ) (b : Bool) :
    (if b then (batchOTFamily c OT).realGame W₂ setup I (oneSidedTransferEnv G c OT I Z) n
     else (batchOTFamily c OT).idealGame
       (fun m _ => batchOTFunctionality (c m).evaluatorLen (List Bool)) setup I S_OT
       (oneSidedTransferEnv G c OT I Z) n) =
      (setup n).bind fun d => (ProbComp.eval (Z.choose n d)).bind fun ch =>
        (ProbComp.eval (OracleComp.pi (oneSidedProtocol G n (c n)).sampleCoins)).bind fun r =>
          (if b then (OT n d).realJoint (W₂ n d) (subCoalition (Function.Embedding.refl (Fin 2)) I)
              (transferQueries n (c n) ch.inputs r)
           else ProbComp.eval (idealJoint (batchOTFunctionality (c n).evaluatorLen (List Bool))
              (subCoalition (Function.Embedding.refl (Fin 2)) I)
              ((subCoalition_refl I).symm ▸ S_OT n d) (transferQueries n (c n) ch.inputs r))).bind
            fun otRes =>
              ProbComp.eval (oneSidedTransferDistinguisher n (c n) (S₂ n d) I ch.inputs r
                (Z.guess n d ch.state) otRes) := by
  have h := eval_batchOTGame_transferEnv_core c OT W₂ setup I S_OT n b
    (fun d => (fun ch => (ch.inputs, ch.state)) <$> Z.choose n d)
    (oneSidedTransferEnv G c OT I Z) (fun _ => by simp [oneSidedTransferEnv])
    (fun d x r st otRes => oneSidedTransferDistinguisher n (c n) (S₂ n d) I x r (Z.guess n d st)
      otRes)
    (fun d x st gCoins otRes => by
      simp only [oneSidedTransferEnv, oneSidedTransferDistinguisher, roundDistinguisher, kernelProg,
        transferEnvStateDecoder.decode_enc, inputOfState_ofFn, pure_bind]
      exact congrArg (Z.guess n d st) (Prod.ext rfl (funext fun i => by fin_cases i <;> rfl)))
  simpa only [pmf_norm] using h

/-- **Exact both-world (`realGame` / `idealGame`) equality for `transferEnv`**: two-output twin of
`eval_batchOTGame_oneSidedTransferEnv`, linking `transferEnv` to `Yao.transferDistinguisher` across
both `realGame` (`b = true`) and `idealGame` (`b = false`). -/
theorem eval_batchOTGame_transferEnv (c : ℕ → Params G)
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ()))
    (W₂ : WorldFamily (batchOTFamily c OT)) (setup : ℕ → PMF Desc) (I : Finset (Fin 2))
    (S_OT : SimulatorFamily (batchOTFamily c OT) I)
    (S₂ : (n : ℕ) → (d : Desc) → (_ : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n d) ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ())
        (Coins₂ n d) ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ()) J)
    (Z : Environment (composedFamily G c OT) I) (n : ℕ) (b : Bool) :
    (if b then (batchOTFamily c OT).realGame W₂ setup I (transferEnv G c OT I Z) n
     else (batchOTFamily c OT).idealGame
       (fun m _ => batchOTFunctionality (c m).evaluatorLen (List Bool)) setup I S_OT
       (transferEnv G c OT I Z) n) =
      (setup n).bind fun d => (ProbComp.eval (Z.choose n d)).bind fun ch =>
        (ProbComp.eval (OracleComp.pi (protocol G n (c n)).sampleCoins)).bind fun r =>
          (if b then (OT n d).realJoint (W₂ n d) (subCoalition (Function.Embedding.refl (Fin 2)) I)
              (transferQueries n (c n) ch.inputs r)
           else ProbComp.eval (idealJoint (batchOTFunctionality (c n).evaluatorLen (List Bool))
              (subCoalition (Function.Embedding.refl (Fin 2)) I)
              ((subCoalition_refl I).symm ▸ S_OT n d) (transferQueries n (c n) ch.inputs r))).bind
            fun otRes =>
              ProbComp.eval (transferDistinguisher n (c n) (S₂ n d) I ch.inputs r
                (Z.guess n d ch.state) otRes) := by
  have h := eval_batchOTGame_transferEnv_core c OT W₂ setup I S_OT n b
    (fun d => (fun ch => (ch.inputs, ch.state)) <$> Z.choose n d)
    (transferEnv G c OT I Z) (fun _ => by simp [transferEnv])
    (fun d x r st otRes => transferDistinguisher n (c n) (S₂ n d) I x r (Z.guess n d st) otRes)
    (fun d x st gCoins otRes => by
      simp only [transferEnv, transferDistinguisher, roundDistinguisher, kernelProg,
        transferEnvStateDecoder.decode_enc, inputOfState_ofFn, pure_bind]
      exact congrArg (Z.guess n d st) (Prod.ext rfl (funext fun i => by fin_cases i <;> rfl)))
  change _ = (setup n).bind fun d => (ProbComp.eval (Z.choose n d)).bind fun ch =>
    (ProbComp.eval (OracleComp.pi (oneSidedProtocol G n (c n)).sampleCoins)).bind _
  simpa only [pmf_norm] using h

end TransferReductions

/-! ### Composed simulators and asymptotic modular composition -/

section CompositionTheorems

attribute [local fun_prop] encParams_fn_polyTime encParams_garblerLen_polyTime
  Scheme.encGarbled_fn_polyTime Scheme.encGarbled_encInfo_polyTime
  Scheme.encGarbled_decInfo_polyTime garblerMsgAndOffers_polyTime
  encBatchOTSenderView_coins_polyTime encBatchOTSenderView_received_polyTime
  encComposedOneSidedGarblerView_mk_polyTime encComposedGarblerView_mk_polyTime

variable {Fn : Type} {G : Scheme Fn} {Desc : Type} {spec₂ : ℕ → Desc → MultiOracleSpec}
  {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
  {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}

/-- Extend a single-coalition batched-OT simulator family `S_OT` at `I` to the signature required
by `composeSim`, falling back to an arbitrary supported `realJoint` view on coalitions other than
`I` (never reached when `composeSim` runs on `I`). -/
private noncomputable def liftOTSim (c : ℕ → Params G)
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ())}
    (W₂ : WorldFamily (batchOTFamily c OT)) {I : Finset (Fin 2)}
    (S_OT : SimulatorFamily (batchOTFamily c OT) I) (n : ℕ) (d : Desc) (_ : Unit)
    (J : Finset (Fin 2)) :
    CoalitionSimulator (sc₂ n d) ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ())
      (Coins₂ n d) ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ()) J :=
  if h : J = I then h.symm ▸ S_OT n d
  else fun xI _ => pure (Classical.choose ((OT n d).realJoint (W₂ n d) J (fun i =>
    if hi : i ∈ J then xI ⟨i, hi⟩
    else Fin.cases
      (motive := fun s => (batchOTSpec (c n).evaluatorLen (List Bool)).Query () s)
      (fun _ _ => []) (fun _ _ => false) i)).support_nonempty).1

private theorem liftOTSim_subCoalition_refl (c : ℕ → Params G)
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ())}
    (W₂ : WorldFamily (batchOTFamily c OT)) {I : Finset (Fin 2)}
    (S_OT : SimulatorFamily (batchOTFamily c OT) I) (n : ℕ) (d : Desc) :
    liftOTSim c W₂ S_OT n d () (subCoalition (Function.Embedding.refl (Fin 2)) I) =
      (subCoalition_refl I).symm ▸ S_OT n d :=
  dite_eq_left (subCoalition_refl I)

private theorem kernelRun_oneSidedProtocol_bind (n : ℕ) (c : Params G)
    {spec : MultiOracleSpec} {sc : Schedule 2 spec} {C₂ : Fin 2 → Type}
    (κ : (_ : Unit) → (J : Finset (Fin 2)) →
      ((s : Fin 2) → (batchOTSpec c.evaluatorLen (List Bool)).Query () s) →
      PMF (((s : J) → PartyView ((batchOTSpec c.evaluatorLen (List Bool)).Query ()) C₂ sc s) ×
        ((s : Fin 2) → (batchOTSpec c.evaluatorLen (List Bool)).Answer () s)))
    (S₂ : (_ : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator sc ((batchOTSpec c.evaluatorLen (List Bool)).Query ()) C₂
        ((batchOTSpec c.evaluatorLen (List Bool)).Answer ()) J)
    (I : Finset (Fin 2)) (x : (i : Fin 2) → Input c i) (r : (i : Fin 2) → Coins i)
    (D : ((i : I) → PartyView (Input c)
        (Schedule.ComposedCoins (fun _ => C₂) Coins (oneSidedSchedule c))
        (Schedule.compose (fun _ => sc) (oneSidedSchedule c)) i) ×
      ((i : Fin 2) → List Bool) → ProbComp Bool) :
    (kernelRun κ I (oneSidedProtocol G n c).steps (fun i => (x i, r i))).bind
        (fun res => ProbComp.eval (D
          (fun i : I => ⟨x i.val, (r i.val, (res.1 i).1), (res.1 i).2⟩, res.2))) =
      (κ () (subCoalition (Function.Embedding.refl (Fin 2)) I)
        (transferQueries n c x r)).bind fun otRes =>
          ProbComp.eval (oneSidedTransferDistinguisher n c S₂ I x r D otRes) := by
  simp only [oneSidedProtocol, kernelRun, oneSidedTransferDistinguisher, roundDistinguisher,
    kernelProg, pmf_norm]
  rfl

private theorem kernelRun_protocol_bind (n : ℕ) (c : Params G)
    {spec : MultiOracleSpec} {sc : Schedule 2 spec} {C₂ : Fin 2 → Type}
    (κ : (_ : Unit) → (J : Finset (Fin 2)) →
      ((s : Fin 2) → (batchOTSpec c.evaluatorLen (List Bool)).Query () s) →
      PMF (((s : J) → PartyView ((batchOTSpec c.evaluatorLen (List Bool)).Query ()) C₂ sc s) ×
        ((s : Fin 2) → (batchOTSpec c.evaluatorLen (List Bool)).Answer () s)))
    (S₂ : (_ : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator sc ((batchOTSpec c.evaluatorLen (List Bool)).Query ()) C₂
        ((batchOTSpec c.evaluatorLen (List Bool)).Answer ()) J)
    (I : Finset (Fin 2)) (x : (i : Fin 2) → Input c i) (r : (i : Fin 2) → Coins i)
    (D : ((i : I) → PartyView (Input c)
        (Schedule.ComposedCoins (fun _ => C₂) Coins (schedule c))
        (Schedule.compose (fun _ => sc) (schedule c)) i) ×
      ((i : Fin 2) → List Bool) → ProbComp Bool) :
    (kernelRun κ I (protocol G n c).steps (fun i => (x i, r i))).bind
        (fun res => ProbComp.eval (D
          (fun i : I => ⟨x i.val, (r i.val, (res.1 i).1), (res.1 i).2⟩, res.2))) =
      (κ () (subCoalition (Function.Embedding.refl (Fin 2)) I)
        (transferQueries n c x r)).bind fun otRes =>
          ProbComp.eval (transferDistinguisher n c S₂ I x r D otRes) := by
  simp only [protocol, kernelRun, transferDistinguisher, roundDistinguisher, kernelProg, pure_bind,
    pmf_norm]
  rfl

private theorem hybridGame_eq_batchOT_idealGame_of_kernel {c : ℕ → Params G}
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ())}
    {W₂ : WorldFamily (batchOTFamily c OT)} {setup : ℕ → PMF Desc} {I : Finset (Fin 2)}
    {S_OT : SimulatorFamily (batchOTFamily c OT) I} {n : ℕ}
    {sc₁ : Schedule 2 (batchOTSpec (c n).evaluatorLen (List Bool))}
    (π : Protocol 2 (batchOTSpec (c n).evaluatorLen (List Bool)) sc₁ (Input (c n)) Coins
      (fun _ => List Bool))
    (chooseZ : (d : Desc) → ProbComp (((i : Fin 2) → Input (c n) i) × List Bool))
    (guessZ : (d : Desc) → List Bool →
      ((i : I) → PartyView (Input (c n)) (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins sc₁)
        (Schedule.compose (fun _ => sc₂ n d) sc₁) i) × ((i : Fin 2) → List Bool) → ProbComp Bool)
    (dist : (d : Desc) → ((i : Fin 2) → Input (c n) i) → ((i : Fin 2) → Coins i) → List Bool →
      ((s : subCoalition (Function.Embedding.refl (Fin 2)) I) →
          PartyView ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
            (sc₂ n d) s.val) ×
        ((s : Fin 2) → (batchOTSpec (c n).evaluatorLen (List Bool)).Answer () s) → ProbComp Bool)
    (hbind : ∀ (d : Desc) (x : (i : Fin 2) → Input (c n) i) (r : (i : Fin 2) → Coins i)
      (st : List Bool)
      (κ : (_ : Unit) → (J : Finset (Fin 2)) →
        ((s : Fin 2) → (batchOTSpec (c n).evaluatorLen (List Bool)).Query () s) →
        PMF (((s : J) → PartyView ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ())
            (Coins₂ n d) (sc₂ n d) s) ×
          ((s : Fin 2) → (batchOTSpec (c n).evaluatorLen (List Bool)).Answer () s))),
      (kernelRun κ I π.steps (fun i => (x i, r i))).bind
          (fun res => ProbComp.eval (guessZ d st
            (fun i : I => ⟨x i.val, (r i.val, (res.1 i).1), (res.1 i).2⟩, res.2))) =
        (κ () (subCoalition (Function.Embedding.refl (Fin 2)) I)
          (transferQueries n (c n) x r)).bind fun otRes => ProbComp.eval (dist d x r st otRes)) :
    (setup n).bind (fun d => (ProbComp.eval (chooseZ d)).bind fun p =>
      (π.realJoint (batchOTWorld (c n).evaluatorLen (List Bool)) I p.1).bind fun r =>
        ProbComp.eval (composeDistinguisher π (liftOTSim c W₂ S_OT n d) I p.1
          (guessZ d p.2) r)) =
      (setup n).bind fun d => (ProbComp.eval (chooseZ d)).bind fun p =>
        (ProbComp.eval (OracleComp.pi π.sampleCoins)).bind fun r =>
          (ProbComp.eval (idealJoint (batchOTFunctionality (c n).evaluatorLen (List Bool))
            (subCoalition (Function.Embedding.refl (Fin 2)) I)
            ((subCoalition_refl I).symm ▸ S_OT n d) (transferQueries n (c n) p.1 r))).bind
            fun otRes => ProbComp.eval (dist d p.1 r p.2 otRes) := by
  refine congrArg (PMF.bind _) (funext fun d => congrArg (PMF.bind _) (funext fun p => ?_))
  have hrew : (π.realJoint (batchOTWorld (c n).evaluatorLen (List Bool)) I p.1).bind (fun r =>
        ProbComp.eval (composeDistinguisher π (liftOTSim c W₂ S_OT n d) I p.1 (guessZ d p.2) r)) =
      ((π.realJoint (batchOTWorld (c n).evaluatorLen (List Bool)) I p.1).bind fun (v₁, y) =>
        (ProbComp.eval (expandSimSteps (liftOTSim c W₂ S_OT n d) I π.steps
          (fun i => (p.1 i.val, (v₁ i).coins)) (fun i => (v₁ i).received))).map fun sub =>
            (fun i : I => ⟨p.1 i.val, ((v₁ i).coins, (sub i).1), (sub i).2⟩, y)).bind
        fun v => ProbComp.eval (guessZ d p.2 v) := by
    simp only [composeDistinguisher, pmf_norm]
  rw [hrew, Protocol.realJoint_bind_expandSimSteps_eq_kernelRun]
  simp only [pmf_norm]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  have hb := hbind d p.1 r p.2
    (fun op J q => ProbComp.eval (idealJoint (batchOTWorld (c n).evaluatorLen (List Bool) op) J
      (liftOTSim c W₂ S_OT n d op J) q))
  have hw : batchOTWorld (c n).evaluatorLen (List Bool) () =
      batchOTFunctionality (c n).evaluatorLen (List Bool) := rfl
  simpa only [liftOTSim_subCoalition_refl, hw] using hb

/-! #### Corrupted garbler (`{0}`) -/

private noncomputable def composedOneSidedGarblerSim (c : ℕ → Params G)
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ())}
    (W₂ : WorldFamily (batchOTFamily c OT)) (S_OT : SimulatorFamily (batchOTFamily c OT) {0}) :
    SimulatorFamily (composedOneSidedFamily G c OT) {0} :=
  fun n d => composeSim (oneSidedProtocol G n (c n)) (oneSidedGarblerSim G n (c n))
    (liftOTSim c W₂ S_OT n d)

private noncomputable def composedGarblerSim (c : ℕ → Params G)
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ())}
    (W₂ : WorldFamily (batchOTFamily c OT)) (S_OT : SimulatorFamily (batchOTFamily c OT) {0}) :
    SimulatorFamily (composedFamily G c OT) {0} :=
  fun n d => composeSim (protocol G n (c n)) (garblerSim G n (c n)) (liftOTSim c W₂ S_OT n d)

/-- Singleton input tuple for `{0}` in `batchOTFamily`, carrying `garblerOffer`. -/
private def garblerOTInput (G : Scheme Fn) (n : ℕ) (c : Params G) (gCoins : List Bool)
    (j : ({0} : Finset (Fin 2))) : (batchOTSpec c.evaluatorLen (List Bool)).Query () j.val :=
  (Finset.mem_singleton.mp j.property).symm ▸ garblerOffer G n c gCoins

/-- Singleton output tuple for `{0}` in `batchOTFamily`, carrying `()`. -/
private def garblerOTOutput (c : Params G) (j : ({0} : Finset (Fin 2))) :
    (batchOTSpec c.evaluatorLen (List Bool)).Answer () j.val :=
  (Finset.mem_singleton.mp j.property).symm ▸ ()

/-- Shared sampler of `(gCoins, otView₀)` for both garbler simulators. -/
private theorem isPPTOn_garblerCoins_and_otView {encFn : Fn ↪ List Bool} {c : ℕ → Params G}
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ())}
    {encDesc : Desc ↪ List Bool} {coinsOT : PartyEncoding Desc 2 Coins₂}
    {recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i}
    {S_OT : SimulatorFamily (batchOTFamily c OT) {0}}
    (heff : G.IsEfficient encFn) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hS_OT : S_OT.IsPPT (batchOTEncoding c encDesc coinsOT recvOT)) :
    IsPPTOn (encProd encUnary encDesc) (encProd encBits encBatchOTSenderView)
      (fun (n, d) => do
        let gCoins ← BitString.sampleList (G.coins n (c n).fn)
        let otV ← S_OT n d (garblerOTInput G n (c n) gCoins) (garblerOTOutput (c n))
        return (gCoins, (batchOTViewEncoding c coinsOT recvOT).rep n d 0
          (otV ⟨0, Finset.mem_singleton_self 0⟩))) := by
  let E_ot := batchOTEncoding (OT := OT) c encDesc coinsOT recvOT
  let E_in := encProd (encProd encUnary encDesc) encBits
  have := heff.coins
  have := heff.gb
  have := heff.inLen
  have hcoins : IsPPTOn (encProd encUnary encDesc) encBits
      (fun p => BitString.sampleList (G.coins p.1 (c p.1).fn)) :=
    isPPTOn_sampleList.preprocess (by polytime)
  have hc' : ComputableInPolyTime (fun p : (ℕ × Desc) × List Bool => c p.1.1)
      E_in (encParams encFn) := by polytime
  have hel' := encParams_evaluatorLen_polyTime hc' heff.inLen
  have hoffers : ComputableInPolyTime (fun p : (ℕ × Desc) × List Bool =>
      (garblerMsgAndOffers (G.gb p.1.1 (c p.1.1).fn p.2) (G.inLen (c p.1.1).fn)
        (c p.1.1).garblerLen (c p.1.1).evaluatorLen []).2)
      E_in (encList (encProd encBits encBits)) := by polytime
  have hpiIn : ComputableInPolyTime (fun (p : (ℕ × Desc) × List Bool) =>
      E_ot.input.encCoalition p.1.1 p.1.2 {0} (garblerOTInput G p.1.1 (c p.1.1) p.2))
      E_in encBits :=
    (ComputableInPolyTime.pi (fun _ : ({0} : Finset (Fin 2)) =>
      hoffers.encoding_comp)).encoding_comp.of_enc_eq fun ((n, d), gCoins) =>
      (PartyEncoding.encCoalition_singleton E_ot.input n d 0 _).trans
        (congrArg (encPi encBits) (funext fun _ =>
          congrArg (encList (encProd encBits encBits))
            (garblerMsgAndOffers_snd n (c n) [] gCoins).symm))
  have hpiOut : ComputableInPolyTime (fun (p : (ℕ × Desc) × List Bool) =>
      E_ot.output.encCoalition p.1.1 p.1.2 {0} (garblerOTOutput (c p.1.1))) E_in encBits :=
    (ComputableInPolyTime.const (encIn := E_in) (encOut := encBits)
      (encPi encBits fun _ : ({0} : Finset (Fin 2)) => encUnit ())).of_enc_eq
      fun _ => PartyEncoding.encCoalition_singleton E_ot.output _ _ 0 _
  have hsimIn := encSimInput_mk_polyTime E_ot (by polytime) (by polytime) hpiIn hpiOut
  have hmap : ComputableInPolyTime
      (fun q : ((ℕ × Desc) × List Bool) × ((i : ({0} : Finset (Fin 2))) → E_ot.view.Rep i) =>
        (q.1.2, (q.2 ⟨0, Finset.mem_singleton_self (0 : Fin 2)⟩ : BatchOTSenderView)))
      (encProd E_in (encDPi fun i : ({0} : Finset (Fin 2)) => E_ot.view.enc i))
      (encProd encBits encBatchOTSenderView) := by polytime
  have hstep : IsPPTOn E_in (encProd encBits encBatchOTSenderView)
      (fun p => (fun v => (p.2, (batchOTViewEncoding c coinsOT recvOT).rep p.1.1 p.1.2 0
          (v ⟨0, Finset.mem_singleton_self (0 : Fin 2)⟩))) <$>
        S_OT p.1.1 p.1.2 (garblerOTInput G p.1.1 (c p.1.1) p.2) (garblerOTOutput (c p.1.1))) :=
    ((hS_OT.preprocess hsimIn).map_pair hmap).congr fun _ => by
      simp only [E_ot, batchOTEncoding, pmf_norm, ← PMF.bind_pure_comp]
      exact (ProbComp.eval_map _ _).symm
  exact (hcoins.bind_pair hstep).congr fun (n, d) => by
    simp only [pmf_norm, ← PMF.bind_pure_comp]

/-- Shared `expandSimSteps` evaluation at the Yao batched-OT oracle round for `{0}`. -/
private theorem eval_expandSimSteps_garbler_oracle (c : ℕ → Params G)
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ())}
    (W₂ : WorldFamily (batchOTFamily c OT)) (S_OT : SimulatorFamily (batchOTFamily c OT) {0})
    (n : ℕ) (d : Desc) {scRest : Schedule 2 (batchOTSpec (c n).evaluatorLen (List Bool))}
    (rest : Steps (fun i =>
      ((Input (c n) i × Coins i) ×
        (Round.message (spec := batchOTSpec (c n).evaluatorLen (List Bool)) 0 1 Message).Received i)
        × (Round.oracle (spec := batchOTSpec (c n).evaluatorLen (List Bool)) ()
          (Function.Embedding.refl (Fin 2))).Received i)
      (fun _ => List Bool) scRest)
    (st : (i : ({0} : Finset (Fin 2))) → (Input (c n) i.val × Coins i.val) ×
      (Round.message (spec := batchOTSpec (c n).evaluatorLen (List Bool)) 0 1 Message).Received
        i.val)
    (recv : (i : ({0} : Finset (Fin 2))) →
      (Round.oracle (spec := batchOTSpec (c n).evaluatorLen (List Bool)) ()
        (Function.Embedding.refl (Fin 2))).Received i.val × scRest.Received i.val)
    (gCoins : List Bool) (hcoins : (st ⟨0, Finset.mem_singleton_self 0⟩).1.2 = gCoins)
    (tailCoins : (i : ({0} : Finset (Fin 2))) →
      Schedule.SubCoins (fun _ => Coins₂ n d) scRest i.val)
    (tailRecv : (i : ({0} : Finset (Fin 2))) →
      Schedule.Received (Schedule.compose (fun _ => sc₂ n d) scRest) i.val)
    (hrest : ∀ st', expandSimSteps (liftOTSim c W₂ S_OT n d) {0} rest st'
        (fun i => (recv i).2) = pure (fun i => (tailCoins i, tailRecv i))) :
    ProbComp.eval (expandSimSteps (liftOTSim c W₂ S_OT n d) {0}
      (.oracle (transferQuery G n (c n)) rest) st recv) =
      (ProbComp.eval (S_OT n d (garblerOTInput G n (c n) gCoins) (garblerOTOutput (c n)))).map
        fun otV i =>
          ((pushTupleRestrict (Function.Embedding.refl (Fin 2)) {0}
              (fun s => (otV ⟨s.val, mem_subCoalition.1 s.property⟩).coins) i, tailCoins i),
            (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) {0} (sc₂ n d)
              (fun s => (otV ⟨s.val, mem_subCoalition.1 s.property⟩).received) i).append
              (tailRecv i)) := by
  have hsub : subCoalition (Function.Embedding.refl (Fin 2)) ({0} : Finset (Fin 2)) = {0} :=
    subCoalition_refl {0}
  rw [expandSimSteps.eq_def]
  dsimp only
  refine (ProbComp.eval_bind _ _).trans ?_
  refine (congrArg (PMF.bind _) (funext fun _ => by
    rw [hrest, pure_bind, ProbComp.eval_pure])).trans ?_
  rw [← PMF.bind_pure_comp]
  have hstep : ∀ (J : Finset (Fin 2)) (hJ : J = {0})
      (q : (s : J) → (batchOTSpec (c n).evaluatorLen (List Bool)).Query () s.val)
      (a : (s : J) → (batchOTSpec (c n).evaluatorLen (List Bool)).Answer () s.val),
      (∀ (s : J), q s = garblerOTInput G n (c n) gCoins ⟨s.val, hJ ▸ s.property⟩) →
      (∀ (s : J), a s = garblerOTOutput (c n) ⟨s.val, hJ ▸ s.property⟩) →
      (ProbComp.eval (liftOTSim c W₂ S_OT n d () J q a)).bind (fun otV => PMF.pure fun i =>
          ((pushTupleRestrict (Function.Embedding.refl (Fin 2)) {0}
              (fun s => (otV ⟨s.val, hJ.symm ▸ mem_subCoalition.1 s.property⟩).coins) i,
              tailCoins i),
            (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) {0} (sc₂ n d)
              (fun s => (otV ⟨s.val, hJ.symm ▸ mem_subCoalition.1 s.property⟩).received) i).append
              (tailRecv i))) =
        (ProbComp.eval (S_OT n d (garblerOTInput G n (c n) gCoins) (garblerOTOutput (c n)))).bind
          (PMF.pure ∘ fun otV i =>
            ((pushTupleRestrict (Function.Embedding.refl (Fin 2)) {0}
                (fun s => (otV ⟨s.val, mem_subCoalition.1 s.property⟩).coins) i, tailCoins i),
              (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) {0} (sc₂ n d)
                (fun s => (otV ⟨s.val, mem_subCoalition.1 s.property⟩).received) i).append
                (tailRecv i))) := by
    rintro J rfl q a hq ha
    rw [liftOTSim, dite_eq_left rfl, funext hq, funext ha]
    rfl
  exact hstep _ hsub
    (fun s => transferQuery G n (c n) s.val (st ⟨s.val, mem_subCoalition.1 s.property⟩))
    (fun s => (recv ⟨s.val, mem_subCoalition.1 s.property⟩).1 s.val rfl)
    (fun ⟨j, hj⟩ => by
      obtain rfl := Finset.mem_singleton.mp (hsub ▸ hj)
      change garblerOffer G n (c n) (st ⟨0, _⟩).1.2 = garblerOffer G n (c n) gCoins
      rw [hcoins])
    (fun ⟨j, hj⟩ => by
      obtain rfl := Finset.mem_singleton.mp (hsub ▸ hj)
      rfl)

/-- Shared PPT wrapper for `composedOneSidedGarblerSim` and `composedGarblerSim`. -/
private theorem isPPT_composedGarblerSim_of_pair {P : ProtocolFamily 2} {encFn : Fn ↪ List Bool}
    {c : ℕ → Params G}
    {spec₂ : ℕ → P.Desc → MultiOracleSpec}
    {sc₂ : (n : ℕ) → (d : P.Desc) → Schedule 2 (spec₂ n d)}
    {Coins₂ : (n : ℕ) → (d : P.Desc) → Fin 2 → Type}
    {OT : (n : ℕ) → (d : P.Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ())}
    {coinsOT : PartyEncoding P.Desc 2 Coins₂}
    {recvOT : PartyEncoding P.Desc 2 fun n d i => (sc₂ n d).Received i}
    {S_OT : SimulatorFamily (batchOTFamily c OT) {0}} {E_c : P.Encoding}
    {S_c : SimulatorFamily P {0}}
    (heff : G.IsEfficient encFn) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hS_OT : S_OT.IsPPT (batchOTEncoding c E_c.desc coinsOT recvOT))
    (build : SimInput P {0} × (List Bool × BatchOTSenderView) → E_c.view.Rep 0)
    (hbuild : ComputableInPolyTime build
      (encProd (encSimInput E_c) (encProd encBits encBatchOTSenderView)) (E_c.view.enc 0))
    (heval : ∀ (x : SimInput P {0}),
      ProbComp.eval ((fun v (i : ({0} : Finset (Fin 2))) =>
          E_c.view.rep x.secParam x.desc i (v i)) <$>
          S_c x.secParam x.desc x.inputs x.outputs) =
        (ProbComp.eval (BitString.sampleList (G.coins x.secParam (c x.secParam).fn))).bind
          fun gCoins =>
            (ProbComp.eval (S_OT x.secParam x.desc
                (garblerOTInput G x.secParam (c x.secParam) gCoins)
                (garblerOTOutput (c x.secParam)))).map fun otV =>
              fun i : ({0} : Finset (Fin 2)) =>
                (Finset.mem_singleton.mp i.property).symm ▸
                  build (x, gCoins, (batchOTViewEncoding c coinsOT recvOT).rep x.secParam x.desc 0
                    (otV ⟨0, Finset.mem_singleton_self 0⟩))) :
    S_c.IsPPT E_c := by
  have hpair := (isPPTOn_garblerCoins_and_otView (G := G) (c := c) (OT := OT)
      heff hc hS_OT).preprocess
    ((encSimInput_secParam_polyTime (I := {0}) E_c .id').prod
      (encSimInput_desc_polyTime (I := {0}) E_c .id'))
  have hpi : ComputableInPolyTime
      (fun (p : SimInput P {0} × (List Bool × BatchOTSenderView)) (i : ({0} : Finset (Fin 2))) =>
        (Finset.mem_singleton.mp i.property).symm ▸ build p)
      (encProd (encSimInput E_c) (encProd encBits encBatchOTSenderView))
      (encDPi fun i : ({0} : Finset (Fin 2)) => E_c.view.enc i) :=
    ComputableInPolyTime.dpi fun ⟨j, hj⟩ => by
      obtain rfl := Finset.mem_singleton.mp hj
      exact hbuild
  refine (hpair.map_pair hpi).congr fun x => ?_
  rw [heval x]
  simp only [pmf_norm, ← PMF.bind_pure_comp]

private theorem simInput_garblerInput_polyTime {P : ProtocolFamily 2} (E_c : P.Encoding) :
    ComputableInPolyTime
      (fun p : SimInput P {0} => E_c.input.rep p.secParam p.desc 0
        (p.inputs ⟨0, Finset.mem_singleton_self 0⟩))
      (encSimInput E_c) (E_c.input.enc 0) :=
  E_c.input.encCoalition_apply_polyTime
    (encSimInput_inputs_polyTime (I := {0}) E_c .id') ⟨0, Finset.mem_singleton_self 0⟩

private theorem isPPT_composedOneSidedGarblerSim {encFn : Fn ↪ List Bool} {c : ℕ → Params G}
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ())}
    {W₂ : WorldFamily (batchOTFamily c OT)} {encDesc : Desc ↪ List Bool}
    {coinsOT : PartyEncoding Desc 2 Coins₂}
    {recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i}
    {S_OT : SimulatorFamily (batchOTFamily c OT) {0}}
    (heff : G.IsEfficient encFn) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hS_OT : S_OT.IsPPT (batchOTEncoding c encDesc coinsOT recvOT)) :
    (composedOneSidedGarblerSim c W₂ S_OT).IsPPT
      (composedOneSidedEncoding G c encDesc coinsOT recvOT) := by
  let E_c := composedOneSidedEncoding G c (OT := OT) encDesc coinsOT recvOT
  have hx₀ := simInput_garblerInput_polyTime E_c
  have hbuild : ComputableInPolyTime
      (fun p : SimInput (composedOneSidedFamily G c OT) {0} × (List Bool × BatchOTSenderView) =>
        (⟨E_c.input.rep p.1.secParam p.1.desc 0 (p.1.inputs ⟨0, Finset.mem_singleton_self 0⟩),
          p.2.1, p.2.2.coins, p.2.2.received⟩ : ComposedOneSidedGarblerView))
      (encProd (encSimInput E_c) (encProd encBits encBatchOTSenderView))
      encComposedOneSidedGarblerView := by
    apply encComposedOneSidedGarblerView_mk_polyTime <;> polytime
  refine isPPT_composedGarblerSim_of_pair (E_c := E_c) heff hc hS_OT _ hbuild
    fun ⟨n, d, xI, yI⟩ => ?_
  simp only [composedOneSidedGarblerSim, composeSim, oneSidedGarblerSim, oneSidedProtocol, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun gCoins => ?_)
  rw [expandSimSteps]
  simp only [pmf_norm]
  rw [eval_expandSimSteps_garbler_oracle c W₂ S_OT n d
    (Steps.done (oneSidedFinalOutput G (c n))) _ _ gCoins rfl (fun _ => ()) (fun _ => ())
    (fun _ => rfl), PMF.bind_map, ← PMF.bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun otV => congrArg PMF.pure (funext fun ⟨j, hj⟩ => ?_))
  obtain rfl := Finset.mem_singleton.mp hj
  change composedOneSidedGarblerViewWords c coinsOT recvOT n d _ = _
  simp only [composedOneSidedGarblerViewWords, Schedule.Received.split_append]
  congr 1
  exact enc_recvOT_pull_push recvOT n d {0} otV 0 (Finset.mem_singleton_self 0)

private theorem isPPT_composedGarblerSim {encFn : Fn ↪ List Bool} {c : ℕ → Params G}
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ())}
    {W₂ : WorldFamily (batchOTFamily c OT)} {encDesc : Desc ↪ List Bool}
    {coinsOT : PartyEncoding Desc 2 Coins₂}
    {recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i}
    {S_OT : SimulatorFamily (batchOTFamily c OT) {0}}
    (heff : G.IsEfficient encFn) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hS_OT : S_OT.IsPPT (batchOTEncoding c encDesc coinsOT recvOT)) :
    (composedGarblerSim c W₂ S_OT).IsPPT (composedEncoding G c encDesc coinsOT recvOT) := by
  let E_c := composedEncoding G c (OT := OT) encDesc coinsOT recvOT
  have hx₀ := simInput_garblerInput_polyTime E_c
  have hy₀ : ComputableInPolyTime
      (fun p : SimInput (composedFamily G c OT) {0} =>
        (E_c.output.rep p.secParam p.desc 0
          (p.outputs ⟨0, Finset.mem_singleton_self 0⟩) : List Bool))
      (encSimInput E_c) encBits := E_c.output.encCoalition_apply_polyTime
    (encSimInput_outputs_polyTime (I := {0}) E_c .id') ⟨0, Finset.mem_singleton_self 0⟩
  have hbuild : ComputableInPolyTime
      (fun p : SimInput (composedFamily G c OT) {0} × (List Bool × BatchOTSenderView) =>
        (⟨E_c.input.rep p.1.secParam p.1.desc 0 (p.1.inputs ⟨0, Finset.mem_singleton_self 0⟩),
          p.2.1, p.2.2.coins, p.2.2.received,
          E_c.output.rep p.1.secParam p.1.desc 0 (p.1.outputs ⟨0, Finset.mem_singleton_self 0⟩)⟩ :
          ComposedGarblerView))
      (encProd (encSimInput E_c) (encProd encBits encBatchOTSenderView))
      encComposedGarblerView := by apply encComposedGarblerView_mk_polyTime <;> polytime
  refine isPPT_composedGarblerSim_of_pair (E_c := E_c) heff hc hS_OT _ hbuild
    fun ⟨n, d, xI, yI⟩ => ?_
  simp only [composedGarblerSim, composeSim, garblerSim, protocol, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun gCoins => ?_)
  rw [expandSimSteps]
  simp only [pmf_norm]
  rw [eval_expandSimSteps_garbler_oracle c W₂ S_OT n d
    (.message (fun (((_, msg), ot) : AfterTransfer (c n) 1) =>
      evaluatorOutput G (msg rfl) (ot 1 rfl)) (.done (finalOutput G (c n))))
    _ _ gCoins rfl (fun _ => ())
    (fun i => (fun (_ : i.val = 0) => yI ⟨0, Finset.mem_singleton_self 0⟩, ())) (fun _ => by
      simp only [expandSimSteps, pure_bind]
      exact congrArg pure (funext fun ⟨j, hj⟩ => by
        obtain rfl := Finset.mem_singleton.mp hj
        rfl)), PMF.bind_map, ← PMF.bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun otV => congrArg PMF.pure (funext fun ⟨j, hj⟩ => ?_))
  obtain rfl := Finset.mem_singleton.mp hj
  change composedGarblerViewWords c coinsOT recvOT n d _ = _
  simp only [composedGarblerViewWords, Schedule.Received.split_append]
  congr 1
  exact enc_recvOT_pull_push recvOT n d {0} otV 0 (Finset.mem_singleton_self 0)

private theorem composed_garbler_advantage_eq {c : ℕ → Params G}
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ())}
    {W₂ : WorldFamily (batchOTFamily c OT)} {setup : ℕ → PMF Desc}
    {S_OT : SimulatorFamily (batchOTFamily c OT) {0}} {n : ℕ}
    {sc₁ : Schedule 2 (batchOTSpec (c n).evaluatorLen (List Bool))}
    (π : Protocol 2 (batchOTSpec (c n).evaluatorLen (List Bool)) sc₁ (Input (c n)) Coins
      (fun _ => List Bool))
    (f : Functionality 2 (Input (c n)) (fun _ => List Bool))
    (S₁ : CoalitionSimulator sc₁ (Input (c n)) Coins (fun _ => List Bool) {0})
    (hS₁ : ∀ x, ProbComp.eval (idealJoint f {0} S₁ x) =
      π.realJoint (batchOTWorld (c n).evaluatorLen (List Bool)) {0} x)
    (chooseZ : (d : Desc) → ProbComp (((i : Fin 2) → Input (c n) i) × List Bool))
    (guessZ : (d : Desc) → List Bool →
      ((i : ({0} : Finset (Fin 2))) → PartyView (Input (c n))
        (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins sc₁)
        (Schedule.compose (fun _ => sc₂ n d) sc₁) i) × ((i : Fin 2) → List Bool) → ProbComp Bool)
    (dist : (d : Desc) → ((i : Fin 2) → Input (c n) i) → ((i : Fin 2) → Coins i) → List Bool →
      ((s : subCoalition (Function.Embedding.refl (Fin 2)) ({0} : Finset (Fin 2))) →
          PartyView ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
            (sc₂ n d) s.val) ×
        ((s : Fin 2) → (batchOTSpec (c n).evaluatorLen (List Bool)).Answer () s) → ProbComp Bool)
    (hbind : ∀ (d : Desc) (x : (i : Fin 2) → Input (c n) i) (r : (i : Fin 2) → Coins i)
      (st : List Bool)
      (κ : (_ : Unit) → (J : Finset (Fin 2)) →
        ((s : Fin 2) → (batchOTSpec (c n).evaluatorLen (List Bool)).Query () s) →
        PMF (((s : J) → PartyView ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ())
            (Coins₂ n d) (sc₂ n d) s) ×
          ((s : Fin 2) → (batchOTSpec (c n).evaluatorLen (List Bool)).Answer () s))),
      (kernelRun κ {0} π.steps (fun i => (x i, r i))).bind
          (fun res => ProbComp.eval (guessZ d st
            (fun i : ({0} : Finset (Fin 2)) =>
              ⟨x i.val, (r i.val, (res.1 i).1), (res.1 i).2⟩, res.2))) =
        (κ () (subCoalition (Function.Embedding.refl (Fin 2)) {0})
          (transferQueries n (c n) x r)).bind fun otRes => ProbComp.eval (dist d x r st otRes))
    (E : Environment (batchOTFamily c OT) {0})
    (hgame : ∀ b : Bool,
      (if b then (batchOTFamily c OT).realGame W₂ setup {0} E n
       else (batchOTFamily c OT).idealGame
         (fun m _ => batchOTFunctionality (c m).evaluatorLen (List Bool)) setup {0} S_OT E n) =
        (setup n).bind fun d => (ProbComp.eval (chooseZ d)).bind fun p =>
          (ProbComp.eval (OracleComp.pi π.sampleCoins)).bind fun r =>
            (if b then (OT n d).realJoint (W₂ n d)
                (subCoalition (Function.Embedding.refl (Fin 2)) {0}) (transferQueries n (c n) p.1 r)
             else ProbComp.eval (idealJoint (batchOTFunctionality (c n).evaluatorLen (List Bool))
                (subCoalition (Function.Embedding.refl (Fin 2)) ({0} : Finset (Fin 2)))
                ((subCoalition_refl ({0} : Finset (Fin 2))).symm ▸ S_OT n d)
                (transferQueries n (c n) p.1 r))).bind
              fun otRes => ProbComp.eval (dist d p.1 r p.2 otRes)) :
    Game.advantage
      ((setup n).bind fun d => (ProbComp.eval (chooseZ d)).bind fun p =>
        ((π.compose (fun _ => OT n d)).realJoint (W₂ n d) {0} p.1).bind fun r =>
          ProbComp.eval (guessZ d p.2 r))
      ((setup n).bind fun d => (ProbComp.eval (chooseZ d)).bind fun p =>
        ProbComp.eval (idealJoint f {0} (composeSim π S₁ (liftOTSim c W₂ S_OT n d)) p.1 >>=
          guessZ d p.2)) =
      Game.advantage
        ((batchOTFamily c OT).realGame W₂ setup {0} E n)
        ((batchOTFamily c OT).idealGame
          (fun m _ => batchOTFunctionality (c m).evaluatorLen (List Bool)) setup {0} S_OT E n) := by
  have hreal : ((setup n).bind fun d => (ProbComp.eval (chooseZ d)).bind fun p =>
        ((π.compose (fun _ => OT n d)).realJoint (W₂ n d) {0} p.1).bind fun r =>
          ProbComp.eval (guessZ d p.2 r)) =
      (batchOTFamily c OT).realGame W₂ setup {0} E n := by
    have h := hgame true
    simp only [↓reduceIte] at h
    rw [h]
    simp only [Protocol.realJoint_compose_eq_kernelRun, pmf_norm]
    exact congrArg (PMF.bind _) (funext fun d => congrArg (PMF.bind _) (funext fun p =>
      congrArg (PMF.bind _) (funext fun r => hbind d p.1 r p.2 _)))
  have hideal : ((setup n).bind fun d => (ProbComp.eval (chooseZ d)).bind fun p =>
        ProbComp.eval (idealJoint f {0} (composeSim π S₁ (liftOTSim c W₂ S_OT n d)) p.1 >>=
          guessZ d p.2)) =
      (batchOTFamily c OT).idealGame
        (fun m _ => batchOTFunctionality (c m).evaluatorLen (List Bool)) setup {0} S_OT E n := by
    have h := hgame false
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [h, ← hybridGame_eq_batchOT_idealGame_of_kernel (W₂ := W₂) (setup := setup) (S_OT := S_OT)
      π chooseZ guessZ dist hbind]
    refine congrArg (PMF.bind _) (funext fun d => congrArg (PMF.bind _) (funext fun p => ?_))
    rw [eval_idealJoint_composeSim_bind, ProbComp.eval_bind, hS₁ p.1]
  rw [hreal, hideal]

/-- Step towards Theorem 7 of [LindellPinkas2009] and Theorem 14 of [BellareHoangRogaway2012] for
a corrupted garbler (`{0}`) in `composedOneSidedFamily` (#6045, #5293), not the full two-party
theorem: given an efficient, projective, correct garbling scheme `G`, a uniform polynomial-time
parameter schedule `c`, and any semi-honest secure batched-OT protocol family `OT` at `{0}`,
`composedOneSidedFamily G c OT` is semi-honest secure at `{0}`. The proof reduces directly to `OT`
through the certified uniform reduction `Yao.oneSidedTransferEnv`
(`Yao.isPPT_oneSidedTransferEnv`). -/
theorem composedOneSidedFamily_semiHonestSecure_garbler {encFn : Fn ↪ List Bool}
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct) (heff : G.IsEfficient encFn)
    (c : ℕ → Params G) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ()))
    (W₂ : WorldFamily (batchOTFamily c OT)) (setup : ℕ → PMF Desc)
    (encDesc : Desc ↪ List Bool) (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i)
    (hOT : (batchOTFamily c OT).SemiHonestSecure W₂
      (fun n _ => batchOTFunctionality (c n).evaluatorLen (List Bool)) setup {0}
      (batchOTEncoding c encDesc coinsOT recvOT)) :
    (composedOneSidedFamily G c OT).SemiHonestSecure W₂
      (fun n _ => oneSidedFunctionality G (c n)) setup {0}
      (composedOneSidedEncoding G c encDesc coinsOT recvOT) := by
  obtain ⟨S_OT, hS_OT_ppt, hS_OT_sec⟩ := hOT
  refine ⟨composedOneSidedGarblerSim c W₂ S_OT,
    isPPT_composedOneSidedGarblerSim heff hc hS_OT_ppt, fun Z hZ => ?_⟩
  refine negligible_of_eventually_le (hS_OT_sec _ (isPPT_oneSidedTransferEnv heff hc hZ)) ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have h := composed_garbler_advantage_eq (W₂ := W₂) (setup := setup) (S_OT := S_OT)
    (oneSidedProtocol G n (c n)) (oneSidedFunctionality G (c n)) (oneSidedGarblerSim G n (c n))
    (idealJoint_oneSidedGarblerSim hproj hcorrect hn (c n))
    (fun d => (fun ch => (ch.inputs, ch.state)) <$> Z.choose n d) (fun d => Z.guess n d)
    (fun d x r st otRes => oneSidedTransferDistinguisher n (c n) (liftOTSim c W₂ S_OT n d) {0}
      x r (Z.guess n d st) otRes)
    (fun d x r st κ => kernelRun_oneSidedProtocol_bind n (c n) κ (liftOTSim c W₂ S_OT n d) {0}
      x r (Z.guess n d st))
    (oneSidedTransferEnv G c OT {0} Z)
    (fun b => by
      simpa only [pmf_norm] using
        eval_batchOTGame_oneSidedTransferEnv c OT W₂ setup {0} S_OT (liftOTSim c W₂ S_OT) Z n b)
  simp only [ProtocolFamily.realGame, ProtocolFamily.idealGame, composedOneSidedGarblerSim,
    composedOneSidedProtocol, pmf_norm] at h ⊢
  exact h.le

/-- Step towards Theorem 7 of [LindellPinkas2009] for a corrupted garbler (`{0}`) in
`composedFamily` (#6045, #5293), not the full two-party theorem: given an efficient, projective,
correct garbling scheme `G`, a uniform polynomial-time parameter schedule `c`, and any semi-honest
secure batched-OT protocol family `OT` at `{0}`, `composedFamily G c OT` is semi-honest secure at
`{0}`. The proof reduces directly to `OT` through the certified uniform reduction
`Yao.transferEnv` (`Yao.isPPT_transferEnv`). -/
theorem composedFamily_semiHonestSecure_garbler {encFn : Fn ↪ List Bool}
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct) (heff : G.IsEfficient encFn)
    (c : ℕ → Params G) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ()))
    (W₂ : WorldFamily (batchOTFamily c OT)) (setup : ℕ → PMF Desc)
    (encDesc : Desc ↪ List Bool) (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i)
    (hOT : (batchOTFamily c OT).SemiHonestSecure W₂
      (fun n _ => batchOTFunctionality (c n).evaluatorLen (List Bool)) setup {0}
      (batchOTEncoding c encDesc coinsOT recvOT)) :
    (composedFamily G c OT).SemiHonestSecure W₂
      (fun n _ => functionality G (c n)) setup {0}
      (composedEncoding G c encDesc coinsOT recvOT) := by
  obtain ⟨S_OT, hS_OT_ppt, hS_OT_sec⟩ := hOT
  refine ⟨composedGarblerSim c W₂ S_OT,
    isPPT_composedGarblerSim heff hc hS_OT_ppt, fun Z hZ => ?_⟩
  refine negligible_of_eventually_le (hS_OT_sec _ (isPPT_transferEnv heff hc hZ)) ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have h := composed_garbler_advantage_eq (W₂ := W₂) (setup := setup) (S_OT := S_OT)
    (protocol G n (c n)) (functionality G (c n)) (garblerSim G n (c n))
    (idealJoint_garblerSim hproj hcorrect hn (c n))
    (fun d => (fun ch => (ch.inputs, ch.state)) <$> Z.choose n d) (fun d => Z.guess n d)
    (fun d x r st otRes => transferDistinguisher n (c n) (liftOTSim c W₂ S_OT n d) {0}
      x r (Z.guess n d st) otRes)
    (fun d x r st κ => kernelRun_protocol_bind n (c n) κ (liftOTSim c W₂ S_OT n d) {0}
      x r (Z.guess n d st))
    (transferEnv G c OT {0} Z)
    (fun b => by
      simpa only [pmf_norm] using
        eval_batchOTGame_transferEnv c OT W₂ setup {0} S_OT (liftOTSim c W₂ S_OT) Z n b)
  simp only [ProtocolFamily.realGame, ProtocolFamily.idealGame, composedGarblerSim,
    composedProtocol, pmf_norm] at h ⊢
  exact h.le

end CompositionTheorems

end Cslib.Crypto.Protocols.MPC.Yao
