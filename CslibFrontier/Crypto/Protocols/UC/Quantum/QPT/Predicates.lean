/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Certificate
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Execution

/-!
# Strict-QPT predicates for quantum UC protocols, adversaries, environments and functionalities

The quantum counterparts of `Protocol.IsPPT`, `Adversary.IsPPT`, `Environment.IsPPT`,
`IdealFunctionality.wordStep`, `IdealFunctionality.PPTCertificate` and `IdealFunctionality.IsPPT`
(`CslibFrontier.Crypto.Protocols.UC.PPT`), with the wire data added: the lending order of every
port, and the word positions of a register.

## Modelling decisions

* **Protocols and adversaries** are `QMachine.IsQPTFamily` over the classical word interfaces, as
  their classical counterparts are `Machine.IsPPTFamily`. A protocol imports nothing and lends
  nothing to its imports; its export lending is `lendP` on the party port and `lendN` on the
  network port.
* **Environments** are uniform (no advice): one machine reads `encEnvParam` and runs the lowered
  program, with its wires at word positions `own`, every unitary elementary, and its wires
  starting in `|0⟩` for every `κ` and input word.
* **Ideal functionalities** keep the classical fields. Their programs act on the wires a call
  lends, so `κ` (which fixes the lending) is an input of `onInput` and `onBackdoor`, these are
  `IsOraclePPTOn` over the device channels, and each port has a `lendCard` and an `elementary`
  field. A step is lowered through the program that `QIdealFunctionality.toQProtocol` runs
  (`lentOp`), by `qLowerWith`, with the lent wires at positions `0, …, card - 1`.

## Main definitions

* `QProtocol.IsQPT`, `QAdversary.IsQPT`, `QEnvironmentOn.IsQPT`.
* `QIdealFunctionality.qWordStep`, `QIdealFunctionality.QPTCertificate`,
  `QIdealFunctionality.IsQPT`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {O : ℕ → Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {LAdv : ℕ → AdvQ → Type}

/-! ### Protocols, adversaries and environments -/

/-- Library construction (no cited definition; follows `Protocol.IsPPT`, not Definition 6 of
[Canetti2020]): a quantum UC protocol is strict QPT in this library's word model for party port
`party`, network port `netPort`, and lending orders `lendP` (party port) and `lendN` (network
port) when it admits a `QPTCertificate` over `WordInterface.empty` and
`WordInterface.protocol party netPort`, lending nothing on the import side. -/
@[expose]
def QProtocol.IsQPT (π : QProtocol n In Out NetQ NetR O LP LN)
    (party : WordPort (Fin n × In) (Option Out)) (netPort : WordPort NetQ NetR)
    {cardP : ℕ → Fin n × In → ℕ} (lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x))
    {cardN : ℕ → NetQ → ℕ} (lendN : ∀ κ q, LN κ q ≃ Fin (cardN κ q)) : Prop :=
  QMachine.IsQPTFamily (LI := fun _ (_ : Empty) => Empty) (LE := fun κ => Sum.elim (LP κ) (LN κ))
    π WordInterface.empty (WordInterface.protocol party netPort)
    (cardI := fun _ _ => 0) (fun _ e => e.elim)
    (cardE := fun κ => Sum.elim (cardP κ) (cardN κ))
    (DepWordInterface.lendSum (ιL := fun _ => Fin n × In) (ιR := fun _ => NetQ) lendP lendN)

/-- Library construction (no cited definition; follows `Adversary.IsPPT`, not Definition 6 of
[Canetti2020]): a quantum UC adversary is strict QPT in this library's word model for imported
interface `iI`, exported adversary port `adv`, and lending orders `lendI` (imports) and `lendA`
(exports) when its machine family admits a `QPTCertificate` over `iI` and `WordInterface.net adv`.
-/
@[expose]
def QAdversary.IsQPT {ιI : Type} {I : ιI → Type} {LI : ℕ → ιI → Type}
    (A : QAdversary n AdvQ AdvR I LI LAdv) (iI : WordInterface I) (adv : WordPort AdvQ AdvR)
    {cardI : ℕ → ιI → ℕ} (lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i))
    {cardA : ℕ → AdvQ → ℕ} (lendA : ∀ κ a, LAdv κ a ≃ Fin (cardA κ a)) : Prop :=
  QMachine.IsQPTFamily (O := A.Reg) A.machine iI (WordInterface.net adv) lendI lendA

/-- Library construction (no cited definition; follows `Environment.IsPPT`, not Definition 6 of
[Canetti2020]): a quantum UC environment over the ports `S` is uniform strict QPT for the word
interface `iS` and the lending order `lendS` when there are word positions `own` of its wires such
that (1) one uniform strict oracle-PPT machine reads `encEnvParam` (unary `secParam`, unary
`replyBound`, and `aux`) and simulates the lowered program `qLowerWith iS (lendS e.secParam)
(own e.secParam) e.replyBound (Z e.secParam e.aux)`; (2) every unitary of the program is
elementary; (3) its wires start in `|0⟩` for every security parameter and input (uniform: no
quantum advice). The environment of an execution is the instance `iS := WordInterface.exec party
adv`. -/
@[expose]
def QEnvironmentOn.IsQPT {ι : Type} {L : ℕ → ι → Type} {S : ι → Type}
    (Z : QEnvironmentOn L S) (iS : WordInterface S) {cardS : ℕ → ι → ℕ}
    (lendS : ∀ κ s, L κ s ≃ Fin (cardS κ s)) : Prop :=
  ∃ own : ∀ κ, WirePos (Z.Reg κ),
    IsOraclePPTOn encEnvParam encBool (fun e =>
      qLowerWith iS (lendS e.secParam) (own e.secParam) e.replyBound (Z e.secParam e.aux)) ∧
    (∀ κ z, OracleComp.QueriesSatisfy IsElementaryReq (Z κ z)) ∧
    ∀ κ z, Z.init κ z = basis fun _ => false

/-! ### Ideal functionalities -/

/-- Library construction (no cited definition): one word-level activation of an ideal
functionality step `step` acting on the wires `L q` its call lends, as
`IdealFunctionality.wordStep`: decode the request word through `port` and the state word through
`codec`, run `step` through `lentOp` (as `QIdealFunctionality.toQProtocol` does) lowered by
`qLowerWith` with the lent wires at positions `0, …, card q - 1` in the order `lend q`, and
re-encode the reply and updated state. -/
@[expose]
noncomputable def QIdealFunctionality.qWordStep {Q R S : Type} (port : WordPort Q R)
    (codec : WordCodec S) {L : Q → Type} {card : Q → ℕ} (lend : ∀ q, L q ≃ Fin (card q))
    (step : (q : Q) → StateT S (ProbOracleComp (QDevice (L q))) R)
    (p : List Bool × List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ WordInterface.empty.Channel) (List Bool × List Bool) :=
  let q := port.queryDecoder.decode p.1
  (fun result => (port.reply result.1, codec.enc result.2)) <$>
    qLowerWith WordInterface.empty (lendCard := fun _ => 0) (fun e => e.elim)
      (WirePos.frame (Function.Embedding.ofIsEmpty : WirePos Empty) (card q) (lend q)) 0
      (ProbOracleComp.simulate
        (lentOp (O := Empty) (LI := fun _ : Empty => Empty) (Q := OracleSpec.empty))
        ((step q).run (codec.decode p.2)))

/-- Library construction (no cited definition; not Definition 6 of [Canetti2020]): a strict-QPT
certificate for a quantum UC ideal functionality in this library's word model, as
`IdealFunctionality.PPTCertificate`, over the lending orders `lendP` (party port) and `lendB`
(backdoor). The functionality's programs act on the lent wires, whose number depends on `κ`, so
`onInput` and `onBackdoor` are certified as uniform strict oracle-PPT programs on
`(κ, request word, state word)` over the device channels; `lendCard_onInput` and
`lendCard_onBackdoor` certify the number of lent wires, and `elementary_onInput` and
`elementary_onBackdoor` that every unitary is elementary. -/
structure QIdealFunctionality.QPTCertificate {BackQ BackR : Type} {LB : ℕ → BackQ → Type}
    (F : QIdealFunctionality n In Out BackQ BackR LP LB)
    (party : WordPort (Fin n × In) (Option Out)) (back : WordPort BackQ BackR)
    {cardP : ℕ → Fin n × In → ℕ} (lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x))
    {cardB : ℕ → BackQ → ℕ} (lendB : ∀ κ q, LB κ q ≃ Fin (cardB κ q)) : Type where
  /-- Binary presentation of the functionality's private classical state. -/
  stateCodec : WordCodec F.State
  /-- Initializing the functionality and encoding its state is uniform strict PPT in `(κ, C)`. -/
  init : IsPPTOn (encProd encUnary (encFinite (Finset (Fin n)))) encBits
    (fun p => stateCodec.enc <$> F.init p.1 p.2)
  /-- Answering a decoded party-port word request on the lent wires and re-encoding the reply and
  next state is uniform strict oracle PPT in `κ` and the words. -/
  onInput : IsOraclePPTOn (encProd encUnary (encProd encBits encBits)) (encProd encBits encBits)
    (fun x : ℕ × (List Bool × List Bool) =>
      QIdealFunctionality.qWordStep party stateCodec (lendP x.1)
        (fun q => F.onInput x.1 q.1 q.2) x.2)
  /-- Answering a decoded backdoor word request on the lent wires and re-encoding the reply and
  next state is uniform strict oracle PPT in `κ` and the words. -/
  onBackdoor : IsOraclePPTOn (encProd encUnary (encProd encBits encBits))
    (encProd encBits encBits)
    (fun x : ℕ × (List Bool × List Bool) =>
      QIdealFunctionality.qWordStep back stateCodec (lendB x.1) (F.onBackdoor x.1) x.2)
  /-- Decoding and re-encoding an arbitrary state word is computable in polynomial time
  (`stateCodec.enc ∘ stateCodec.decode`), as `IdealFunctionality.PPTCertificate.normalize`. -/
  normalize : ComputableInPolyTime
    (fun w : List Bool => stateCodec.enc (stateCodec.decode w))
    encBits encBits
  /-- The number of wires a party-port request lends is computable in polynomial time, in unary,
  from `κ` and the request word. -/
  lendCard_onInput : ComputableInPolyTime
    (fun x : ℕ × List Bool => cardP x.1 (party.queryDecoder.decode x.2))
    (encProd encUnary encBits) encUnary
  /-- The number of wires a backdoor request lends is computable in polynomial time, in unary,
  from `κ` and the request word. -/
  lendCard_onBackdoor : ComputableInPolyTime
    (fun x : ℕ × List Bool => cardB x.1 (back.queryDecoder.decode x.2))
    (encProd encUnary encBits) encUnary
  /-- Additive encoded-state growth bound per activation, depending only on `κ` and the request
  word (the step, and the number of wires it is lent, depend on `κ`). -/
  growth : ℕ → List Bool → ℕ
  /-- `growth` is polynomially bounded in the encoded `(κ, request word)`. -/
  growth_poly : PolyBounded (fun x : ℕ × List Bool => (encProd encUnary encBits x).length)
    (fun x => growth x.1 x.2)
  /-- Every supported party-port transition from an encoded state grows the encoded state by at
  most `growth κ req` bits. -/
  preserve_onInput : ∀ (κ : ℕ) (req : List Bool) (s : F.State),
    let q := party.queryDecoder.decode req
    ∀ result ∈ OracleComp.support ((F.onInput κ q.1 q.2).run s),
      (stateCodec.enc result.2).length ≤ (stateCodec.enc s).length + growth κ req
  /-- Every supported backdoor transition from an encoded state grows the encoded state by at
  most `growth κ req` bits. -/
  preserve_onBackdoor : ∀ (κ : ℕ) (req : List Bool) (s : F.State),
    ∀ result ∈ OracleComp.support ((F.onBackdoor κ (back.queryDecoder.decode req)).run s),
      (stateCodec.enc result.2).length ≤ (stateCodec.enc s).length + growth κ req
  /-- Every unitary of every party-port step, run as `toQProtocol` runs it, is elementary. -/
  elementary_onInput : ∀ κ i x s, OracleComp.QueriesSatisfy IsElementaryReq
    (ProbOracleComp.simulate
      (lentOp (O := Empty) (LI := fun _ : Empty => Empty) (Q := OracleSpec.empty))
      ((F.onInput κ i x).run s))
  /-- Every unitary of every backdoor step, run as `toQProtocol` runs it, is elementary. -/
  elementary_onBackdoor : ∀ κ q s, OracleComp.QueriesSatisfy IsElementaryReq
    (ProbOracleComp.simulate
      (lentOp (O := Empty) (LI := fun _ : Empty => Empty) (Q := OracleSpec.empty))
      ((F.onBackdoor κ q).run s))

/-- Library construction (no cited definition; follows `IdealFunctionality.IsPPT`, not
Definition 6 of [Canetti2020]): a quantum UC ideal functionality is strict QPT in this library's
word model for party port `party`, backdoor port `back`, and lending orders `lendP` and `lendB`
when it admits a `QIdealFunctionality.QPTCertificate`. -/
@[expose]
def QIdealFunctionality.IsQPT {BackQ BackR : Type} {LB : ℕ → BackQ → Type}
    (F : QIdealFunctionality n In Out BackQ BackR LP LB)
    (party : WordPort (Fin n × In) (Option Out)) (back : WordPort BackQ BackR)
    {cardP : ℕ → Fin n × In → ℕ} (lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x))
    {cardB : ℕ → BackQ → ℕ} (lendB : ∀ κ q, LB κ q ≃ Fin (cardB κ q)) : Prop :=
  Nonempty (F.QPTCertificate party back lendP lendB)

end Cslib.Crypto.Protocols.UC.Quantum
