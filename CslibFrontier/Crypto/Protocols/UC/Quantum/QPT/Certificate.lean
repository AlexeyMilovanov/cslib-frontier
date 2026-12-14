/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Lowering
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentInterface

/-!
# Strict-QPT certificates for typed quantum UC machine families

The quantum counterpart of `PPTCertificate` (`CslibFrontier.Crypto.Protocols.UC.PPT`). A family of
quantum machines `M κ C : QMachine (O κ) (LI κ) I (LE κ) E` is strict QPT when one word-level
activation, lowered by `qLowerWith` to cslib's native device words (`DeviceOperation`) and the
imported word channels, is uniform strict oracle PPT, as in `PPTCertificate.handle`.
The certificate retains the classical bounds on initialization and state growth and adds the
wire positions, the lending width and the elementary-gate condition.

Every definition in this file is a library construction for this word model, as in `PPT.lean`.

## Modelling decisions

* **Lending orders are parameters.** The wires lent by a call of the import `i` are ordered by
  `lendI κ i : LI κ i ≃ Fin (cardI κ i)`, those lent by a call of the export `q` by
  `lendE κ q : LE κ q ≃ Fin (cardE κ q)`. They are parameters of the certificate, as the word
  interfaces are, because the two sides of a link must use the same order.
* **Own positions are a field (`own`).** A certificate names the word encoding of every typed
  object a machine handles; `own κ : WirePos (O κ)` is the encoding of its register's wires. An
  activation answering `q` sees its lent wires at positions `0, …, cardE κ q - 1` and its own wire
  `o` at `cardE κ q + own κ o` (`WirePos.frame`). No bound on `own` is a field: the device
  addresses wires in unary, so `handle` already bounds the positions an activation touches.
* **`lendCard`.** The number of wires a request lends is computable in polynomial time, in unary,
  from the parameter and the request word.
* **`elementary`.** Every unitary an activation applies is elementary (`IsElementaryReq`), the side
  condition of the closed device bridge (`runWith_qLowerWith_closed`).

## Main definitions

* `QStateCodec`: binary state presentation for a family of quantum machines, as `StateCodec`.
* `qWordHandle`: one word-level activation over the device channels, as `wordHandle`.
* `DepQPTCertificate`: one program for all security-dependent typed interfaces.
* `QPTCertificate`: its specialization to constant typed interfaces.
* `QMachine.IsQPTFamily`: as `Machine.IsPPTFamily`.

## Main results

* `QPTCertificate.preserve_qWordHandle`: as `PPTCertificate.preserve_wordHandle`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

section FixedActivation

variable {n : ℕ} {O : ℕ → Type} {ιI ιE : Type} {LI : ℕ → ιI → Type} {I : ιI → Type}
  {LE : ℕ → ιE → Type} {E : ιE → Type}

/-- Library construction (no cited definition): binary state presentation for a family of quantum
UC machines, supplying a `WordCodec` at every `(κ, C)`, as `StateCodec`. -/
abbrev QStateCodec (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) I (LE κ) E) : Type :=
  ∀ κ C, WordCodec (M κ C).State

/-- Library construction (no cited definition): one word-level activation of `M p.secParam
p.corrupted`, as `wordHandle`. It decodes the exported request via `iE` and the state word via
`codec`, runs the activation lowered by `qLowerWith` with its lent wires at positions
`0, …, cardE κ q - 1` in the order `lendE κ q` and its own wires at `cardE κ q + own κ`
(`WirePos.frame`), imported calls lending in the order `lendI κ` and imported replies truncated to
`p.replyBound` bits, and re-encodes the typed reply and updated state. The request word is the
plain `iE` request; it carries no positions. -/
@[expose]
noncomputable def qWordHandle
    (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) I (LE κ) E)
    (iI : WordInterface I) (iE : WordInterface E) {cardI : ℕ → ιI → ℕ}
    (lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)) {cardE : ℕ → ιE → ℕ}
    (lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)) (own : ∀ κ, WirePos (O κ))
    (codec : QStateCodec M) (p : PPTParam n) (request : iE.Channel × List Bool)
    (state : List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ iI.Channel) (List Bool × List Bool) :=
  let q := iE.decodeQuery request.1 request.2
  (fun result => (iE.reply q result.1, (codec p.secParam p.corrupted).enc result.2)) <$>
    qLowerWith iI (lendI p.secParam)
      (WirePos.frame (own p.secParam) (cardE p.secParam q) (lendE p.secParam q)) p.replyBound
      (((M p.secParam p.corrupted).handle q).run ((codec p.secParam p.corrupted).decode state))

end FixedActivation

section Growing

variable {n : ℕ} {O : ℕ → Type} {ιI ιE : ℕ → Type}
  {LI I : (κ : ℕ) → ιI κ → Type} {LE E : (κ : ℕ) → ιE κ → Type}

/-- State codecs indexed by the security parameter and the corruption set. -/
abbrev DepQStateCodec
    (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) (I κ) (LE κ) (E κ)) :=
  ∀ κ C, WordCodec (M κ C).State

/-- Lower an activation at the queried security parameter. The result uses
the fixed word channels of the imported interface. -/
noncomputable abbrev qWordHandleDep
    (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) (I κ) (LE κ) (E κ))
    (iI : DepWordInterface I) (iE : DepWordInterface E) {cardI : ∀ κ, ιI κ → ℕ}
    (lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)) {cardE : ∀ κ, ιE κ → ℕ}
    (lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)) (own : ∀ κ, WirePos (O κ))
    (codec : DepQStateCodec M) (p : PPTParam n) (request : iE.Channel × List Bool)
    (state : List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ iI.Channel) (List Bool × List Bool) :=
  qWordHandle (fun _ => M p.secParam) (iI.atParam p.secParam) (iE.atParam p.secParam)
    (fun _ => lendI p.secParam) (fun _ => lendE p.secParam) (fun _ => own p.secParam)
    (fun _ => codec p.secParam) p request state

/-- Compute the unary wire count from the parameters and decoded word request. -/
abbrev HasLendCard {ιL : ℕ → Type} {L : (κ : ℕ) → ιL κ → Type}
    (n : ℕ) (iL : DepWordInterface L) (cardL : ∀ κ, ιL κ → ℕ) :=
  ComputableInPolyTime
    (fun x : PPTParam n × (iL.Channel × List Bool) =>
      cardL x.1.secParam (iL.decodeQuery x.1.secParam x.2.1 x.2.2))
    (encProd (encPPTParam n) (encProd (encFinite iL.Channel) encBits)) encUnary

/-- One uniform strict-QPT implementation of a machine with security-dependent
ports. The encoded activation takes the parameter and the two input words. -/
structure DepQPTCertificate
    (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) (I κ) (LE κ) (E κ))
    (iI : DepWordInterface I) (iE : DepWordInterface E) {cardI : ∀ κ, ιI κ → ℕ}
    (lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)) {cardE : ∀ κ, ιE κ → ℕ}
    (lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)) : Type where
  /-- Binary presentation of the family's private classical states. -/
  codec : DepQStateCodec M
  /-- Word positions of the register's wires. -/
  own : ∀ κ, WirePos (O κ)
  /-- Initializing the machine and encoding its initial state is uniform strict PPT under
  `encPPTParam n` (the initialization program ignores `p.replyBound`). -/
  init : IsPPTOn (encPPTParam n) encBits
    (fun p => (codec p.secParam p.corrupted).enc <$> (M p.secParam p.corrupted).init)
  /-- One lowered word activation is uniform strict oracle PPT in the parameter, request, and
  state word, over the device channels and the imported channels. -/
  handle : IsOraclePPTOn
    (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
    (encProd encBits encBits)
    (fun x => qWordHandleDep M iI iE lendI lendE own codec x.1 x.2.1 x.2.2)
  /-- Decoding and re-encoding an arbitrary state word is uniformly computable in polynomial time
  (`enc ∘ decode`), as `PPTCertificate.normalize`. -/
  normalize : ComputableInPolyTime
    (fun x : PPTParam n × List Bool =>
      (codec x.1.secParam x.1.corrupted).enc
        ((codec x.1.secParam x.1.corrupted).decode x.2))
    (encProd (encPPTParam n) encBits) encBits
  /-- The number of wires a request lends is computable in polynomial time, in unary, from the
  parameter and the request. -/
  lendCard : HasLendCard n iE cardE
  /-- Additive encoded-state growth bound per activation, depending only on the parameter and
  request word (not on the current state). -/
  growth : PPTParam n → List Bool → ℕ
  /-- `growth` is polynomially bounded in the encoded parameter and request word. -/
  growth_poly : PolyBounded
    (fun pair : PPTParam n × List Bool => (encProd (encPPTParam n) encBits pair).length)
    (fun pair => growth pair.1 pair.2)
  /-- Starting from any encoded state, every supported word activation grows the encoded state by
  at most `growth p request.2` bits. -/
  preserve : ∀ (p : PPTParam n) (request : iE.Channel × List Bool)
    (s : (M p.secParam p.corrupted).State),
    ∀ result ∈ OracleComp.support
      (qWordHandleDep M iI iE lendI lendE own codec p request
        ((codec p.secParam p.corrupted).enc s)),
      result.2.length ≤ ((codec p.secParam p.corrupted).enc s).length + growth p request.2
  /-- Every unitary of every activation, from every state, is elementary. -/
  elementary : ∀ κ C q s,
    OracleComp.QueriesSatisfy IsElementaryReq (((M κ C).handle q).run s)

/-- Every supported next state stays in the codec image and satisfies its growth bound. -/
theorem DepQPTCertificate.preserve_qWordHandle
    {M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) (I κ) (LE κ) (E κ)}
    {iI : DepWordInterface I} {iE : DepWordInterface E} {cardI : ∀ κ, ιI κ → ℕ}
    {lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)} {cardE : ∀ κ, ιE κ → ℕ}
    {lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)}
    (cert : DepQPTCertificate M iI iE lendI lendE) (p : PPTParam n)
    (request : iE.Channel × List Bool) (state : List Bool)
    (hstate : state ∈ Set.range (cert.codec p.secParam p.corrupted).enc)
    (result : List Bool × List Bool)
    (hresult : result ∈ OracleComp.support
      (qWordHandleDep M iI iE lendI lendE cert.own cert.codec p request state)) :
    result.2 ∈ Set.range (cert.codec p.secParam p.corrupted).enc ∧
      result.2.length ≤ state.length + cert.growth p request.2 := by
  rcases hstate with ⟨s, rfl⟩
  refine ⟨?_, cert.preserve p request s result hresult⟩
  rw [qWordHandleDep, qWordHandle, OracleComp.mem_supportWith_map_iff] at hresult
  rcases hresult with ⟨x, _, rfl⟩
  exact ⟨x.2, rfl⟩

/-- Typed ports may vary with the security parameter. Uniformity is
witnessed by one activation certificate on the common word interface. -/
abbrev QMachine.IsDepQPTFamily
    (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) (I κ) (LE κ) (E κ))
    (iI : DepWordInterface I) (iE : DepWordInterface E) {cardI : ∀ κ, ιI κ → ℕ}
    (lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)) {cardE : ∀ κ, ιE κ → ℕ}
    (lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)) : Prop :=
  Nonempty (DepQPTCertificate M iI iE lendI lendE)

end Growing

variable {n : ℕ} {O : ℕ → Type} {ιI ιE : Type} {LI : ℕ → ιI → Type} {I : ιI → Type}
  {LE : ℕ → ιE → Type} {E : ιE → Type}

/-- A strict-QPT certificate on fixed typed ports. The activation, wire positions, and
growth bounds are exactly the ones in the security-dependent certificate. -/
abbrev QPTCertificate
    (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) I (LE κ) E)
    (iI : WordInterface I) (iE : WordInterface E) {cardI : ℕ → ιI → ℕ}
    (lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)) {cardE : ℕ → ιE → ℕ}
    (lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)) : Type :=
  DepQPTCertificate (I := fun _ => I) (E := fun _ => E) M
    (DepWordInterface.const iI) (DepWordInterface.const iE) lendI lendE

/-- Lowering on constant typed ports is the original word activation. -/
theorem qWordHandleDep_const
    (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) I (LE κ) E)
    (iI : WordInterface I) (iE : WordInterface E) {cardI : ℕ → ιI → ℕ}
    (lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)) {cardE : ℕ → ιE → ℕ}
    (lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)) (own : ∀ κ, WirePos (O κ))
    (codec : QStateCodec M) (p : PPTParam n) (request : iE.Channel × List Bool)
    (state : List Bool) :
    qWordHandleDep (I := fun _ => I) (E := fun _ => E) M (DepWordInterface.const iI)
      (DepWordInterface.const iE) lendI lendE own codec p request state =
    qWordHandle M iI iE lendI lendE own codec p request state := rfl

/-- Library infrastructure (no cited result): `QPTCertificate.preserve` in the exact invariant
and additive-growth form consumed by
`IsOraclePPTOn.run_interpret_preprocess_open_of_bounded_growth`, as
`PPTCertificate.preserve_wordHandle`. -/
theorem QPTCertificate.preserve_qWordHandle
    {M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) I (LE κ) E}
    {iI : WordInterface I} {iE : WordInterface E} {cardI : ℕ → ιI → ℕ}
    {lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)} {cardE : ℕ → ιE → ℕ}
    {lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)}
    (cert : QPTCertificate M iI iE lendI lendE) (p : PPTParam n)
    (request : iE.Channel × List Bool) (state : List Bool)
    (hstate : state ∈ Set.range (cert.codec p.secParam p.corrupted).enc)
    (result : List Bool × List Bool)
    (hresult : result ∈ OracleComp.support
      (qWordHandle M iI iE lendI lendE cert.own cert.codec p request state)) :
    result.2 ∈ Set.range (cert.codec p.secParam p.corrupted).enc ∧
      result.2.length ≤ state.length + cert.growth p request.2 := by
  exact DepQPTCertificate.preserve_qWordHandle
    (M := M) (I := fun _ => I) (E := fun _ => E) (iI := .const iI) (iE := .const iE)
    (lendI := lendI) (lendE := lendE) cert p request state hstate result hresult

/-- Library construction (no cited definition; not Definition 6 of [Canetti2020]): a quantum UC
machine family is strict QPT in this library's word model, over the lending orders `lendI` and
`lendE`, when it admits a `QPTCertificate`, as `Machine.IsPPTFamily`. -/
@[expose]
def QMachine.IsQPTFamily
    (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) I (LE κ) E)
    (iI : WordInterface I) (iE : WordInterface E) {cardI : ℕ → ιI → ℕ}
    (lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)) {cardE : ℕ → ιE → ℕ}
    (lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)) : Prop :=
  Nonempty (QPTCertificate M iI iE lendI lendE)

end Cslib.Crypto.Protocols.UC.Quantum
