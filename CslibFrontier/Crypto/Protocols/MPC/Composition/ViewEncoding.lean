/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Protocols.MPC.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Computability.Probabilistic.Vector
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT

/-!
# Word encodings of the views of composed protocols

This module provides word encodings of the parts of a party's view that protocol composition
(`Schedule.compose`, `Schedule.ComposedCoins`) builds, for use in the `ProtocolFamily.Encoding` of
a composed protocol, together with their structural laws and uniform strict-PPT certificates for
composed coin samplers.

* **Plain view words.** `PlainViewWords` packages a party's encoded input, coin, and received
  message words, encoded by `encPlainViewWords`.
* **Received messages.** `Schedule.MessageEncodings sc` holds an embedding into words of the
  message type of each round of a schedule without oracle rounds, as the schedule of a protocol in
  the plain model is; `Schedule.OuterMessageEncodings sc` holds the point-to-point message
  encodings of an outer schedule that may contain oracle rounds. `Schedule.MessageEncodings.append`,
  `Schedule.MessageEncodings.embed`, and `Schedule.MessageEncodings.compose` build them along `++`,
  `Round.embed`, and `Schedule.compose`. `Schedule.receivedWords` lists the words of the messages
  addressed to a party, in the order of the rounds.
* **Composed coins.** `Schedule.subCoinsWords` lists the words of a party's coins for the
  subprotocol calls along an outer schedule, `Schedule.encComposedCoins` is the word of its
  `Schedule.ComposedCoins`, and `encUnitComposedCoins` encodes composed coins whose subprotocol
  coins are `Unit`.

The first property is injectivity: the words determine the received messages
(`Schedule.receivedWords_injective`) and the coins for the subprotocol calls
(`Schedule.subCoinsWords_injective`), which makes `Schedule.encComposedCoins` an embedding.
`CslibFrontier/Crypto/Protocols/MPC/Yao/PlainDDHOT/Encoding.lean` and
`CslibFrontier/Crypto/Protocols/MPC/GMW/ProbDDH.lean` use them for plain-model protocols.

The received words follow the operations of `Schedule.compose`: along `sc₁ ++ sc₂` they are
the words along `sc₁` followed by the words along `sc₂` (`Schedule.receivedWords_append`), and
along a schedule lifted by `Round.embed parties` the party `parties s` receives the words of slot
`s` (`Schedule.receivedWords_embed`, `Schedule.receivedWords_pushRestrict`) and a party outside the
embedding receives none (`Schedule.receivedWords_embed_of_forall_ne`). Composed coin samplers
(`Composition.sampleSubCoins`, `Protocol.compose`, `Protocol.randomizedWrapper`) preserve uniform
strict-PPT sampling (`isPPTOn_sampleSubCoins`, `isPPTOn_sampleCoins_compose`,
`isPPTOn_sampleCoins_randomizedWrapper`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.PlainViewWords`,
  `Cslib.Crypto.Protocols.MPC.encPlainViewWords`: the words of a plain-model party view and their
  encoding.
* `Cslib.Crypto.Protocols.MPC.Schedule.MessageEncodings`,
  `Cslib.Crypto.Protocols.MPC.Schedule.OuterMessageEncodings`,
  `Cslib.Crypto.Protocols.MPC.Schedule.receivedWords`: word encodings of messages along plain and
  oracle-hybrid schedules, and the words received by a party.
* `Cslib.Crypto.Protocols.MPC.Schedule.subCoinsWords`,
  `Cslib.Crypto.Protocols.MPC.Schedule.encComposedCoins`,
  `Cslib.Crypto.Protocols.MPC.Schedule.unitSubCoins`,
  `Cslib.Crypto.Protocols.MPC.encUnitComposedCoins`,
  `Cslib.Crypto.Protocols.MPC.encRoundMessageReceived`: encodings of composed coins and
  point-to-point round receipts.

## Main results

* `Cslib.Crypto.Protocols.MPC.Schedule.receivedWords_injective`,
  `Cslib.Crypto.Protocols.MPC.Schedule.subCoinsWords_injective`: the words determine the values.
* `Cslib.Crypto.Protocols.MPC.Schedule.receivedWords_append`,
  `Cslib.Crypto.Protocols.MPC.Schedule.receivedWords_embed`,
  `Cslib.Crypto.Protocols.MPC.Schedule.receivedWords_pushRestrict`,
  `Cslib.Crypto.Protocols.MPC.Schedule.receivedWords_embed_of_forall_ne`: the received words along
  `++` and `Round.embed`.
* `Cslib.Crypto.Protocols.MPC.Schedule.subsingleton_unitSubCoins`: unit subcoins form a
  subsingleton.
* `Cslib.Crypto.Protocols.MPC.isPPTOn_sampleSubCoins`,
  `Cslib.Crypto.Protocols.MPC.isPPTOn_sampleCoins_compose`,
  `Cslib.Crypto.Protocols.MPC.isPPTOn_sampleCoins_randomizedWrapper`: composed coin samplers are
  uniform strict PPT when their component coin samplers are.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Probability Turing.MultiTapeTM

variable {m : ℕ} {spec : MultiOracleSpec}

/-! ### Words of a plain-model party view -/

/-- The words of a party's view in a plain-model composed protocol: its encoded input word, the
word of its coins, and the words of the messages it receives, in round order. -/
structure PlainViewWords where
  /-- The party's encoded input word. -/
  input : List Bool
  /-- The word of the party's coins. -/
  coins : List Bool
  /-- The words of the messages that the party receives, in round order. -/
  received : List (List Bool)

/-- Encoding of `PlainViewWords`: `input` and `coins` framed, then the list of received message
words. -/
enc_structure encPlainViewWords : PlainViewWords where
  input : encBits, coins : encBits, received : (encList encBits)

/-! ### Words of the messages received along a schedule without oracle rounds -/

/-- Word encodings of the messages of a schedule without oracle rounds: an embedding into words of
the message type of each round, in the order of the rounds. A schedule with an oracle round has
none. -/
@[expose, reducible] def Schedule.MessageEncodings : Schedule m spec → Type
  | [] => Unit
  | .message _ _ Msg :: rest => (Msg ↪ List Bool) × Schedule.MessageEncodings rest
  | .oracle _ _ :: _ => Empty

/-- The word encodings of the messages of `sc₁ ++ sc₂`: those of `sc₁`, then those of `sc₂`. -/
@[expose] def Schedule.MessageEncodings.append {sc₂ : Schedule m spec} :
    (sc₁ : Schedule m spec) → sc₁.MessageEncodings → sc₂.MessageEncodings →
      Schedule.MessageEncodings (sc₁ ++ sc₂)
  | [], _, e₂ => e₂
  | .message _ _ _ :: rest, e, e₂ => (e.1, Schedule.MessageEncodings.append rest e.2 e₂)
  | .oracle _ _ :: _, e, _ => Empty.elim e

/-- The word encodings of the messages of a schedule lifted along a party embedding: the message
types are those of the schedule. -/
@[expose] def Schedule.MessageEncodings.embed {k : ℕ} (parties : Fin k ↪ Fin m) :
    (sc : Schedule k spec) → sc.MessageEncodings →
      Schedule.MessageEncodings (sc.map (Round.embed parties))
  | [], _ => ()
  | .message _ _ _ :: rest, e => (e.1, Schedule.MessageEncodings.embed parties rest e.2)
  | .oracle _ _ :: _, e => Empty.elim e

/-- Word encodings of the point-to-point message rounds of an outer schedule `sc` that may contain
oracle rounds: an embedding into words for each `.message` round, in round order. -/
@[expose, reducible] def Schedule.OuterMessageEncodings : Schedule m spec → Type
  | [] => Unit
  | .message _ _ Msg :: rest => (Msg ↪ List Bool) × Schedule.OuterMessageEncodings rest
  | .oracle _ _ :: rest => Schedule.OuterMessageEncodings rest

/-- The outer message encodings of `sc₁ ++ sc₂`: those of `sc₁`, then those of `sc₂`. -/
@[expose] def Schedule.OuterMessageEncodings.append {sc₂ : Schedule m spec} :
    (sc₁ : Schedule m spec) → sc₁.OuterMessageEncodings → sc₂.OuterMessageEncodings →
      (sc₁ ++ sc₂).OuterMessageEncodings
  | [], _, e₂ => e₂
  | .message _ _ _ :: rest, (em, er), e₂ => (em, append rest er e₂)
  | .oracle _ _ :: rest, er, e₂ => append rest er e₂

/-- The outer message encodings of a schedule lifted along a party embedding. -/
@[expose] def Schedule.OuterMessageEncodings.embed {k : ℕ} (parties : Fin k ↪ Fin m) :
    (sc : Schedule k spec) → sc.OuterMessageEncodings →
      Schedule.OuterMessageEncodings (sc.map (Round.embed parties))
  | [], _ => ()
  | .message _ _ _ :: rest, (em, er) => (em, embed parties rest er)
  | .oracle _ _ :: rest, er => embed parties rest er

/-- Combine outer message encodings `e₁` with inner outer-message encodings `e₂` along
`Schedule.compose sc₂ sc₁`. -/
@[expose] def Schedule.OuterMessageEncodings.compose {spec₁ spec₂ : MultiOracleSpec}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    (e₂ : (op : spec₁.Op) → (sc₂ op).OuterMessageEncodings) :
    (sc₁ : Schedule m spec₁) → sc₁.OuterMessageEncodings →
      (Schedule.compose sc₂ sc₁).OuterMessageEncodings
  | [], _ => ()
  | .message _ _ _ :: rest, (em, er) => (em, compose e₂ rest er)
  | .oracle op parties :: rest, er =>
    append _ (embed parties (sc₂ op) (e₂ op)) (compose e₂ rest er)

/-- Canonical (empty) `OuterMessageEncodings` for a schedule of `k` replicated oracle rounds. -/
@[expose] def Schedule.OuterMessageEncodings.ofReplicateOracle
    (op : spec.Op) (parties : Fin (spec.arity op) ↪ Fin m) :
    (k : ℕ) → Schedule.OuterMessageEncodings (List.replicate k (Round.oracle op parties))
  | 0 => ()
  | k + 1 => ofReplicateOracle op parties k

/-- Combine outer point-to-point message encodings `e₁` with plain-model inner message encodings
`e₂` along `Schedule.compose sc₂ sc₁`. -/
@[expose] def Schedule.MessageEncodings.compose {spec₁ spec₂ : MultiOracleSpec}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    (e₂ : (op : spec₁.Op) → (sc₂ op).MessageEncodings) :
    (sc₁ : Schedule m spec₁) → sc₁.OuterMessageEncodings →
      (Schedule.compose sc₂ sc₁).MessageEncodings
  | [], _ => ()
  | .message _ _ _ :: rest, (em, er) => (em, Schedule.MessageEncodings.compose e₂ rest er)
  | .oracle op parties :: rest, er =>
    Schedule.MessageEncodings.append _
      (Schedule.MessageEncodings.embed parties (sc₂ op) (e₂ op))
      (Schedule.MessageEncodings.compose e₂ rest er)

/-- Encoding of a party's received record for a point-to-point message round. -/
@[expose] def encRoundMessageReceived {s r : Fin m} {Msg : Type} (em : Msg ↪ List Bool)
    (i : Fin m) : (Round.message (spec := spec) s r Msg).Received i ↪ List Bool where
  toFun recv := if h : i = r then em (recv h) else []
  inj' f g h := by
    by_cases hi : i = r
    · simp only [dite_eq_left hi] at h
      exact Round.received_message_ext fun _ => em.injective h
    · exact Round.received_message_eq_of_ne hi f g

/-- The words of the messages that party `i` receives along a schedule without oracle rounds, in
the order of the rounds: the word of each message addressed to `i`, and nothing for a round
addressed to another party. -/
@[expose] def Schedule.receivedWords {i : Fin m} :
    (sc : Schedule m spec) → sc.MessageEncodings → sc.Received i → List (List Bool)
  | [], _, _ => []
  | .message _ receiver _ :: rest, e, r =>
    if h : i = receiver then e.1 (r.1 h) :: Schedule.receivedWords rest e.2 r.2
    else Schedule.receivedWords rest e.2 r.2
  | .oracle _ _ :: _, e, _ => Empty.elim e

/-- The words of the received messages determine them. -/
theorem Schedule.receivedWords_injective {i : Fin m} :
    (sc : Schedule m spec) → (e : sc.MessageEncodings) →
      Function.Injective (Schedule.receivedWords (i := i) sc e)
  | [], _ => fun _ _ _ => rfl
  | .message _ receiver _ :: rest, e => by
    intro r r' h
    by_cases hi : i = receiver
    · simp only [Schedule.receivedWords, dite_eq_left hi, List.cons.injEq] at h
      exact Prod.ext (Round.received_message_ext fun _ => e.1.injective h.1)
        (Schedule.receivedWords_injective rest e.2 h.2)
    · simp only [Schedule.receivedWords, dite_eq_right hi] at h
      exact Prod.ext (Round.received_message_eq_of_ne hi _ _)
        (Schedule.receivedWords_injective rest e.2 h)
  | .oracle _ _ :: _, e => Empty.elim e

/-- **The words received along `sc₁ ++ sc₂`** are the words received along `sc₁` followed by the
words received along `sc₂`: a run adds one word at the end for each message it delivers. -/
theorem Schedule.receivedWords_append {i : Fin m} {sc₂ : Schedule m spec} :
    (sc₁ : Schedule m spec) → (e₁ : sc₁.MessageEncodings) → (e₂ : sc₂.MessageEncodings) →
      (r₁ : sc₁.Received i) → (r₂ : sc₂.Received i) →
      Schedule.receivedWords (sc₁ ++ sc₂) (Schedule.MessageEncodings.append sc₁ e₁ e₂)
          (Schedule.Received.append r₁ r₂) =
        Schedule.receivedWords sc₁ e₁ r₁ ++ Schedule.receivedWords sc₂ e₂ r₂
  | [], _, _, _, _ => rfl
  | .message _ receiver _ :: rest, e₁, e₂, r₁, r₂ => by
    have ih := Schedule.receivedWords_append (i := i) rest e₁.2 e₂ r₁.2 r₂
    by_cases hi : i = receiver <;>
      simp [Schedule.receivedWords, Schedule.MessageEncodings.append, Schedule.Received.append,
        hi, ih]
  | .oracle _ _ :: _, e₁, _, _, _ => Empty.elim e₁

/-- **Lifting a schedule along a party embedding keeps the received words**: in
`sc.map (Round.embed parties)`, party `parties s` receives the words that slot `s` receives along
`sc`. -/
theorem Schedule.receivedWords_embed {k : ℕ} (parties : Fin k ↪ Fin m) (s : Fin k) :
    (sc : Schedule k spec) → (e : sc.MessageEncodings) → (recv : (t : Fin k) → sc.Received t) →
      Schedule.receivedWords (i := parties s) (sc.map (Round.embed parties))
          (Schedule.MessageEncodings.embed parties sc e)
          (Composition.pushScheduleReceived parties sc recv (parties s)) =
        Schedule.receivedWords sc e (recv s)
  | [], _, _ => rfl
  | .message _ receiver _ :: rest, e, recv => by
    have ih := Schedule.receivedWords_embed parties s rest e.2 fun t => (recv t).2
    by_cases hs : s = receiver
    · subst hs
      refine (dite_eq_left rfl).trans ?_
      simp only [Schedule.receivedWords, dite_true]
      exact congrArg (_ :: ·) ih
    · exact (dite_eq_right fun h => hs (parties.injective h)).trans
        (ih.trans (by simp only [Schedule.receivedWords, dite_eq_right hs]))
  | .oracle _ _ :: _, e, _ => Empty.elim e

/-- In the restricted push of a transcript along `parties : Fin k ↪ Fin m`, a coalition member
`i : I` matching slot `s` (`parties s = i.val`) receives the words of slot `s`. -/
theorem Schedule.receivedWords_pushRestrict {k : ℕ} (parties : Fin k ↪ Fin m)
    (I : Finset (Fin m)) (i : I) (s : Fin k) (hs : parties s = i.val)
    (sc : Schedule k spec) (e : sc.MessageEncodings)
    (recv : (t : Composition.subCoalition parties I) → sc.Received t.val) :
    Schedule.receivedWords (i := i.val) (sc.map (Round.embed parties))
        (Schedule.MessageEncodings.embed parties sc e)
        (Composition.pushScheduleReceivedRestrict parties I sc recv i) =
      Schedule.receivedWords sc e
        (recv ⟨s, Composition.mem_subCoalition.2 (hs.symm ▸ i.property)⟩) := by
  have hi : parties s ∈ I := hs.symm ▸ i.property
  obtain rfl : i = ⟨parties s, hi⟩ := Subtype.ext hs.symm
  induction sc with
  | nil => rfl
  | cons r rest ih =>
    cases r with
    | message _ receiver _ =>
      have htail := ih e.2 fun t => (recv t).2
      by_cases hsr : s = receiver
      · subst hsr
        refine (dite_eq_left rfl).trans ?_
        simp only [Schedule.receivedWords, dite_true]
        exact congrArg (_ :: ·) htail
      · exact (dite_eq_right fun h => hsr (parties.injective h)).trans
          (htail.trans (by simp only [Schedule.receivedWords, dite_eq_right hsr]))
    | oracle _ _ => exact Empty.elim e

/-- A party that fills no slot of a party embedding receives no word along a lifted schedule. -/
theorem Schedule.receivedWords_embed_of_forall_ne {k : ℕ} (parties : Fin k ↪ Fin m) {i : Fin m}
    (hi : ∀ s, parties s ≠ i) :
    (sc : Schedule k spec) → (e : sc.MessageEncodings) →
      (r : Schedule.Received (sc.map (Round.embed parties)) i) →
      Schedule.receivedWords (sc.map (Round.embed parties))
        (Schedule.MessageEncodings.embed parties sc e) r = []
  | [], _, _ => rfl
  | .message _ receiver _ :: rest, e, r =>
    (dite_eq_right fun h => hi receiver h.symm).trans
      (Schedule.receivedWords_embed_of_forall_ne parties hi rest e.2 r.2)
  | .oracle _ _ :: _, e, _ => Empty.elim e

/-! ### Words of the coins of a composed protocol -/

/-- Equal lists `filterMap f l ++ t` for functions that are defined exactly on `p` have equal
values on `p` and equal tails. -/
private theorem filterMap_dite_append_inj {α β : Type} {p : α → Prop} [DecidablePred p]
    {f g : (a : α) → p a → β} {t t' : List β} :
    (l : List α) →
      l.filterMap (fun a => if ha : p a then some (f a ha) else none) ++ t =
        l.filterMap (fun a => if ha : p a then some (g a ha) else none) ++ t' →
      (∀ a ∈ l, ∀ ha : p a, f a ha = g a ha) ∧ t = t'
  | [], h => ⟨fun _ ha => absurd ha List.not_mem_nil, h⟩
  | a :: l, h => by
    by_cases ha : p a
    · simp only [List.filterMap_cons, dite_eq_left ha, List.cons_append, List.cons.injEq] at h
      obtain ⟨ih, ht⟩ := filterMap_dite_append_inj l h.2
      exact ⟨List.forall_mem_cons.mpr ⟨fun _ => h.1, ih⟩, ht⟩
    · simp only [List.filterMap_cons, dite_eq_right ha] at h
      obtain ⟨ih, ht⟩ := filterMap_dite_append_inj l h
      exact ⟨List.forall_mem_cons.mpr ⟨fun ha' => absurd ha' ha, ih⟩, ht⟩

variable {spec₁ : MultiOracleSpec} {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}

/-- The words of the coins that party `i` holds for the subprotocol calls along `sc₁`, in the order
of the oracle rounds: for each call, the word of the coins of each slot that party `i` fills, and
nothing for a call in which it takes no part. -/
@[expose] def Schedule.subCoinsWords
    (e : (op : spec₁.Op) → (s : Fin (spec₁.arity op)) → Coins₂ op s ↪ List Bool) {i : Fin m} :
    (sc₁ : Schedule m spec₁) → Schedule.SubCoins Coins₂ sc₁ i → List (List Bool)
  | [], _ => []
  | .message _ _ _ :: rest, c => Schedule.subCoinsWords e rest c
  | .oracle op parties :: rest, c =>
    (List.finRange (spec₁.arity op)).filterMap
        (fun s => if h : parties s = i then some (e op s (c.1 s h)) else none) ++
      Schedule.subCoinsWords e rest c.2

/-- The words of the coins for the subprotocol calls determine them. -/
theorem Schedule.subCoinsWords_injective
    (e : (op : spec₁.Op) → (s : Fin (spec₁.arity op)) → Coins₂ op s ↪ List Bool) {i : Fin m} :
    (sc₁ : Schedule m spec₁) → Function.Injective (Schedule.subCoinsWords e (i := i) sc₁)
  | [] => fun _ _ _ => rfl
  | .message _ _ _ :: rest => Schedule.subCoinsWords_injective e rest
  | .oracle op parties :: rest => by
    intro c c' h
    obtain ⟨hs, ht⟩ := filterMap_dite_append_inj (p := fun s => parties s = i)
      (f := fun s h => e op s (c.1 s h)) (g := fun s h => e op s (c'.1 s h)) _ h
    exact Prod.ext
      (funext fun s => funext fun h => (e op s).injective (hs s (List.mem_finRange s) h))
      (Schedule.subCoinsWords_injective e rest ht)

/-- The word of party `i`'s coins in a composed protocol (`Schedule.ComposedCoins`): the word `e₁`
of its outer coins, framed, then the list (`encList encBits`) of the words of its coins for the
subprotocol calls (`Schedule.subCoinsWords e₂`), one word for each call in which it takes part. -/
@[expose] def Schedule.encComposedCoins {Coins₁ : Fin m → Type} {sc₁ : Schedule m spec₁}
    {i : Fin m} (e₁ : Coins₁ i ↪ List Bool)
    (e₂ : (op : spec₁.Op) → (s : Fin (spec₁.arity op)) → Coins₂ op s ↪ List Bool) :
    Schedule.ComposedCoins Coins₂ Coins₁ sc₁ i ↪ List Bool where
  toFun c := encProd encBits (encList encBits) (e₁ c.1, Schedule.subCoinsWords e₂ sc₁ c.2)
  inj' c c' h := by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp ((encProd encBits (encList encBits)).injective h)
    exact Prod.ext (e₁.injective h₁) (Schedule.subCoinsWords_injective e₂ sc₁ h₂)

/-- Canonical value of the subsingleton subcoin type `Schedule.SubCoins (fun _ _ => Unit) sc i`. -/
@[expose] def Schedule.unitSubCoins :
    (sc : Schedule m spec) → (i : Fin m) → Schedule.SubCoins (fun _ _ => Unit) sc i
  | [], _ => ()
  | .message _ _ _ :: rest, i => Schedule.unitSubCoins rest i
  | .oracle _ _ :: rest, i => (fun _ _ => (), Schedule.unitSubCoins rest i)

/-- Every `Schedule.SubCoins (fun _ _ => Unit) sc i` type is a subsingleton. -/
theorem Schedule.subsingleton_unitSubCoins :
    (sc : Schedule m spec) → (i : Fin m) →
      Subsingleton (Schedule.SubCoins (fun _ _ => Unit) sc i)
  | [], _ => inferInstance
  | .message _ _ _ :: rest, i => Schedule.subsingleton_unitSubCoins rest i
  | .oracle _ _ :: rest, i =>
    letI := Schedule.subsingleton_unitSubCoins rest i
    ⟨fun ⟨_, a₂⟩ ⟨_, b₂⟩ =>
      Prod.ext (funext fun _ => funext fun _ => rfl) (Subsingleton.elim a₂ b₂)⟩

/-- Encoding of `Schedule.ComposedCoins (fun _ _ => Unit) Coins₀ sc₀ i` by projecting to the outer
coins `Coins₀ i` (the unit subcoins are a subsingleton). -/
@[expose] def encUnitComposedCoins {sc₀ : Schedule m spec} {Coins₀ : Fin m → Type}
    (encCoins₀ : (i : Fin m) → Coins₀ i ↪ List Bool) (i : Fin m) :
    Schedule.ComposedCoins (fun _ _ => Unit) Coins₀ sc₀ i ↪ List Bool where
  toFun c := encCoins₀ i c.1
  inj' c c' h := by
    have := Schedule.subsingleton_unitSubCoins sc₀ i
    exact Prod.ext ((encCoins₀ i).injective h) (Subsingleton.elim c.2 c'.2)

/-! ### Uniform strict-PPT certificates for composed coin samplers -/

/-- Sampling subprotocol coins along a fixed outer schedule `sc₁` and writing them via
`Schedule.subCoinsWords` is uniform strict PPT when each subprotocol coin sampler is. -/
theorem isPPTOn_sampleSubCoins {spec₂ : MultiOracleSpec}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    (Sub : (op : spec₁.Op) →
      Protocol (spec₁.arity op) spec₂ (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op))
    (enc₂ : (op : spec₁.Op) → (s : Fin (spec₁.arity op)) → Coins₂ op s ↪ List Bool)
    (hSub : ∀ op s, IsPPTOn encUnit (enc₂ op s) (fun _ : Unit => (Sub op).sampleCoins s))
    (sc₁ : Schedule m spec₁) (i : Fin m) :
    IsPPTOn encUnit (encList encBits)
      (fun _ : Unit =>
        Schedule.subCoinsWords enc₂ sc₁ <$> Composition.sampleSubCoins Sub sc₁ i) := by
  induction sc₁ with
  | nil => exact (by realize_ppt : IsPPTOn encUnit (encList encBits) fun _ : Unit => pure [])
  | cons r rest ih =>
    cases r with
    | message _ _ _ => exact ih
    | oracle op parties =>
      let encSlot (s : Fin (spec₁.arity op)) : ((parties s = i) → Coins₂ op s) ↪ List Bool :=
        { toFun f := if h : parties s = i then enc₂ op s (f h) else []
          inj' f g hfg := funext fun h => by
            simp only [dite_eq_left h] at hfg
            exact (enc₂ op s).injective hfg }
      have hslotPi : IsPPTOn encUnit (encDPi encSlot)
          (fun _ : Unit => Composition.sampleSlotCoins parties (Sub op).sampleCoins i) := by
        refine IsPPTOn.dpi fun s => ?_
        by_cases h : parties s = i
        · simp only [dite_eq_left h]
          have hwrap : ComputableInPolyTime (fun c (_ : parties s = i) => c) (enc₂ op s)
              (encSlot s) :=
            (ComputableInPolyTime.id' (encIn := enc₂ op s)).of_enc_eq fun c => by simp [encSlot, h]
          exact ((hSub op s).map hwrap).congr fun _ => by simp [pmf_norm]
        · simp only [dite_eq_right h]
          realize_ppt
      have hfm : ∀ L : List (Fin (spec₁.arity op)),
          ComputableInPolyTime
            (fun c : (s : Fin (spec₁.arity op)) → (parties s = i) → Coins₂ op s =>
              L.filterMap fun s => if h : parties s = i then some (enc₂ op s (c s h)) else none)
            (encDPi encSlot) (encList encBits) := by
        intro L
        induction L with
        | nil => exact .const []
        | cons s L ihL =>
          by_cases h : parties s = i
          · simp only [List.filterMap_cons, dite_eq_left h]
            have _ : ComputableInPolyTime
                (fun c : (s : Fin (spec₁.arity op)) → (parties s = i) → Coins₂ op s =>
                  enc₂ op s (c s h))
                (encDPi encSlot) encBits :=
              ((ComputableInPolyTime.dpi_apply encSlot s).encoding_comp).of_enc_eq fun c => by
                simp [encSlot, h]
            realize_ppt
          · simp only [List.filterMap_cons, dite_eq_right h]
            exact ihL
      have _ := hslotPi.map (hfm (List.finRange (spec₁.arity op)))
      have hprog : IsPPTOn encUnit (encList encBits) (fun _ : Unit => do
          let head ← (fun c => (List.finRange (spec₁.arity op)).filterMap
            fun s => if h : parties s = i then some (enc₂ op s (c s h)) else none) <$>
            Composition.sampleSlotCoins parties (Sub op).sampleCoins i
          let tail ← Schedule.subCoinsWords enc₂ rest <$> Composition.sampleSubCoins Sub rest i
          pure (head ++ tail)) := by
        realize_ppt
      exact hprog.congr fun _ => by
        simp [Composition.sampleSubCoins, Schedule.subCoinsWords, pmf_norm]

/-- The coin sampler of `P.compose Sub` is uniform strict PPT under `Schedule.encComposedCoins`
when the coin samplers of `P` and `Sub` are uniform strict PPT. -/
theorem isPPTOn_sampleCoins_compose {spec₂ : MultiOracleSpec}
    {sc₁ : Schedule m spec₁} {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {In Coins₁ Out : Fin m → Type} (P : Protocol m spec₁ sc₁ In Coins₁ Out)
    (Sub : (op : spec₁.Op) →
      Protocol (spec₁.arity op) spec₂ (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op))
    (enc₁ : (i : Fin m) → Coins₁ i ↪ List Bool)
    (enc₂ : (op : spec₁.Op) → (s : Fin (spec₁.arity op)) → Coins₂ op s ↪ List Bool)
    (hP : ∀ i, IsPPTOn encUnit (enc₁ i) (fun _ : Unit => P.sampleCoins i))
    (hSub : ∀ op s, IsPPTOn encUnit (enc₂ op s) (fun _ : Unit => (Sub op).sampleCoins s))
    (i : Fin m) :
    IsPPTOn encUnit (Schedule.encComposedCoins (enc₁ i) enc₂)
      (fun _ : Unit => (P.compose Sub).sampleCoins i) := by
  have _ := (hP i).map (ComputableInPolyTime.id' (encIn := enc₁ i)).encoding_comp
  have _ := isPPTOn_sampleSubCoins Sub enc₂ hSub sc₁ i
  have hprog : IsPPTOn encUnit encBits (fun _ : Unit => do
      let c₁ ← enc₁ i <$> P.sampleCoins i
      let c₂ ← Schedule.subCoinsWords enc₂ sc₁ <$> Composition.sampleSubCoins Sub sc₁ i
      pure (encProd encBits (encList encBits) (c₁, c₂))) := by
    realize_ppt
  exact isPPTOn_iff_encoded.mpr <| hprog.congr fun _ => by
    simp [Protocol.compose, Schedule.encComposedCoins, pmf_norm]

/-- The coin sampler of `P.randomizedWrapper coins` is uniform strict PPT under
`encProd (encBitString coins) (encCoins i)` when `P`'s coin sampler is uniform strict PPT. -/
theorem isPPTOn_sampleCoins_randomizedWrapper {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    (coins : ℕ) (P : Protocol m spec sc (fun i => In i × BitString coins) Coins Out)
    (encCoins : (i : Fin m) → Coins i ↪ List Bool)
    (hP : ∀ i, IsPPTOn encUnit (encCoins i) (fun _ : Unit => P.sampleCoins i)) (i : Fin m) :
    IsPPTOn encUnit (encProd (encBitString coins) (encCoins i))
      (fun _ : Unit => (P.randomizedWrapper coins).sampleCoins i) := by
  have _ : IsPPTOn encUnit (encBitString coins)
      (fun _ : Unit => ProbComp.uniform (BitString coins)) :=
    isPPTOn_iff_encoded.mpr (ComputableInPolyTime.const coins).uniformBitString
  have _ := hP i
  have hprog : IsPPTOn encUnit (encProd (encBitString coins) (encCoins i)) (fun _ : Unit => do
      let r ← ProbComp.uniform (BitString coins)
      let c ← P.sampleCoins i
      pure (r, c)) := by
    realize_ppt
  exact hprog.congr fun _ => by
    simp [Protocol.randomizedWrapper, pmf_norm]

end Cslib.Crypto.Protocols.MPC
