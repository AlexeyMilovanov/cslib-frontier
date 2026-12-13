/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.RealizePPT

/-!
# Port and state-codec generators for typed UC interfaces

Library infrastructure for UC constructions (`WordPort`, `WordCodec`, and `PPTCertificate`; no
cited result). Re-exports the general `dec_enc%`, `dec_structure`, and `dec_inductive` commands
from `CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands`, and adds
the `port_equiv%` / `port_equiv` bijective pattern-table generator together with shared UC port,
codec, clamping, and lowered-call certificate helpers.

## Main definitions

* `Cslib.Crypto.Protocols.UC.WordPort.ofDecoder`, `Cslib.Crypto.Protocols.UC.WordPort.ofEquiv`:
  construct a `WordPort` from total query and reply decoders (optionally transported along
  equivalences), inferring both word injections.
* `Cslib.Crypto.Protocols.UC.WordCodec.ofDecoder`: build a `WordCodec` from a total `Decoder`.
* `Cslib.Crypto.Protocols.UC.clampWord`: clamp a bitstring to `[]` if its length exceeds a bound.

## Declaration commands

* `port_equiv%`, `port_equiv`: construct or declare an `Equiv` from a bijective pattern table.

## Main results

* `Cslib.Crypto.Protocols.UC.WordCodec.computable_normalize_ofDecoder`: polynomial-time state-word
  normalization `enc ∘ decode` for `WordCodec.ofDecoder` (for `PPTCertificate.normalize`).
* `Cslib.Crypto.Protocols.UC.WordPort.isOraclePPTOn_netCall`: uniform strict oracle PPT for a
  lowered `queryNet` call on `WordInterface.net port`.
* `Cslib.Crypto.Protocols.UC.WordPort.lowerWith_pure`, `.lowerWith_sample`, `.lowerWith_bind`,
  `.lowerWith_queryPure`, `.lowerWith_forwardParty`: port-parameterized `ProbOracleComp.lowerWith`
  combinators over `WordInterface.net port`.
* `Cslib.Crypto.Protocols.UC.WordInterface.isOraclePPTOn_lowerWith_queryBind`,
  `.isOraclePPTOn_lowerWith_queryIgnore`: lowered typed query-bind and query-ignore combinators over
  an arbitrary `WordInterface E`.
* `Cslib.Crypto.Protocols.UC.clampWord_clampWord`: clamping an already-clamped word is idempotent.
* `Cslib.Crypto.Protocols.UC.computableInPolyTime_clampWord`: clamping a word to a unary bound is
  computable in polynomial time.
-/

public section

namespace Cslib.Crypto.Protocols.UC
open Turing.MultiTapeTM Cslib.Probability

/-- Construct a `WordPort` from total query and reply decoders, inferring both injections. -/
abbrev WordPort.ofDecoder {Q R : Type} {encQ : Q ↪ List Bool} {encR : R ↪ List Bool}
    (dQ : Decoder encQ) (dR : Decoder encR) : WordPort Q R := ⟨encQ, dQ, encR, dR⟩

/-- Construct a `WordPort` by transporting total decoders along payload equivalences. -/
abbrev WordPort.ofEquiv {Q R Q' R' : Type} {encQ : Q' ↪ List Bool} {encR : R' ↪ List Bool}
    (eQ : Q ≃ Q') (dQ : Decoder encQ) (eR : R ≃ R') (dR : Decoder encR) : WordPort Q R :=
  WordPort.ofDecoder (dQ.mapEquiv eQ) (dR.mapEquiv eR)

/-- Build a `WordCodec` from a total `Decoder`. -/
abbrev WordCodec.ofDecoder {α : Type} {enc : α ↪ List Bool} (D : Decoder enc) : WordCodec α :=
  ⟨enc, D.decode, D.decode_enc⟩

/-- Polynomial-time state-word normalization `enc ∘ decode` for `WordCodec.ofDecoder`. -/
theorem WordCodec.computable_normalize_ofDecoder {n : ℕ} {α : Type} {enc : α ↪ List Bool}
    (D : Decoder enc) :
    ComputableInPolyTime
      (fun x : PPTParam n × List Bool =>
        (WordCodec.ofDecoder D).enc ((WordCodec.ofDecoder D).decode x.2))
      (encProd (encPPTParam n) encBits) encBits :=
  D.computableInPolyTime.encoding_comp.comp (ComputableInPolyTime.snd (encPPTParam n) encBits)

/-- Lowered `queryNet` call on `WordInterface.net port` is uniform strict oracle PPT. -/
@[fun_prop]
theorem WordPort.isOraclePPTOn_netCall {Q R α : Type} (port : WordPort Q R)
    {input : α ↪ List Bool} {q : α → Q} {limit : α → ℕ}
    (hq : ComputableInPolyTime q input port.query)
    (hlimit : ComputableInPolyTime limit input encUnary) :
    IsOraclePPTOn (Operation := Unit) input port.reply
      (fun a => ProbOracleComp.lowerWith (WordInterface.net port) (limit a) (queryNet (q a))) :=
  ((IsOraclePPTOn.query_take () hq.encoding_comp hlimit).map
    port.replyDecoder.computableInPolyTime).congr fun _ _ _ _ => by
      simp only [queryNet, ProbOracleComp.lowerWith, ProbOracleComp.simulate_query,
        WordInterface.lowerQuery, WordInterface.net]

/-- Lifting a deterministic polynomial-time output into `WordInterface.net port` via
`ProbOracleComp.lowerWith` is uniform strict oracle PPT. -/
theorem WordPort.lowerWith_pure {Q R α β : Type} (port : WordPort Q R)
    {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {lim : α → ℕ} {f : α → β} (hf : ComputableInPolyTime f ea eb) :
    IsOraclePPTOn (Operation := Unit) ea eb fun x =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim x) (pure (f x)) :=
  hf.isOraclePPTOn.congr fun _ _ _ _ => by rw [ProbOracleComp.lowerWith_pure]; rfl

/-- Lifting a uniform strict-PPT `ProbComp` sampler into `WordInterface.net port` via
`ProbOracleComp.lowerWith` is uniform strict oracle PPT. -/
theorem WordPort.lowerWith_sample {Q R α β : Type} (port : WordPort Q R)
    {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {lim : α → ℕ} {p : α → ProbComp β} (hp : IsPPTOn ea eb p) :
    IsOraclePPTOn (Operation := Unit) ea eb fun x =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim x)
        (ProbOracleComp.sample (p x)) :=
  (hp.isOraclePPTOn (Operation := Unit)).congr fun _ _ _ _ => by
    rw [ProbOracleComp.lowerWith_sample]; rfl

/-- Monadic `bind` under `WordInterface.net port` preserves uniform strict oracle PPT with
captured input. -/
theorem WordPort.lowerWith_bind {Q R α β γ : Type} (port : WordPort Q R)
    {ea : α ↪ List Bool} {eb : β ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ}
    {p : α → ProbOracleComp (netSpec Q R) β}
    {k : α → β → ProbOracleComp (netSpec Q R) γ}
    (hp : IsOraclePPTOn ea eb fun x =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim x) (p x))
    (hk : IsOraclePPTOn (encProd ea eb) ec fun z =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim z.1) (k z.1 z.2)) :
    IsOraclePPTOn (Operation := Unit) ea ec fun x =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim x) (p x >>= k x) :=
  (hp.bind_with hk).congr fun _ _ _ _ => by rw [ProbOracleComp.lowerWith_bind]

/-- A lowered `queryNet` call followed by a deterministic polynomial-time output under
`WordInterface.net port` is uniform strict oracle PPT. -/
theorem WordPort.lowerWith_queryPure {Q R α γ : Type} (port : WordPort Q R)
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool}
    {lim : α → ℕ} {q : α → Q} {out : α → γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hq : ComputableInPolyTime q ea port.query)
    (hout : ComputableInPolyTime out ea ec) :
    IsOraclePPTOn (Operation := Unit) ea ec fun x =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim x)
        (queryNet (q x) >>= fun _ => pure (out x)) :=
  port.lowerWith_bind (port.isOraclePPTOn_netCall hq hlim)
    (port.lowerWith_pure (hout.comp (ComputableInPolyTime.fst ea port.reply)))

/-- Forwarding a left-injected party query over `WordPort.sum partyPort backPort`, retaining a
party reply, mapping non-party replies to `.inl none`, and preserving the encoded state is uniform
strict oracle PPT. -/
theorem WordPort.lowerWith_forwardParty {PQ PO BQ BR NQ NR α S : Type}
    (partyPort : WordPort PQ (Option PO)) (backPort : WordPort BQ BR)
    (netPort : WordPort NQ NR)
    {ea : α ↪ List Bool} {es : S ↪ List Bool}
    {lim : α → ℕ} {state : α → S}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hstate : ComputableInPolyTime state ea es) :
    IsOraclePPTOn (Operation := Unit) (encProd ea partyPort.query)
      (encProd (WordPort.sum partyPort netPort).reply es)
      fun x =>
        ProbOracleComp.lowerWith (WordInterface.net (WordPort.sum partyPort backPort)) (lim x.1)
          (queryNet (.inl x.2) >>= fun r =>
            match r with
            | .inl o => pure (.inl o, state x.1)
            | .inr _ => pure (.inl none, state x.1)) := by
  have hq : ComputableInPolyTime (fun x : α × PQ => (.inl x.2 : PQ ⊕ BQ))
      (encProd ea partyPort.query) (WordPort.sum partyPort backPort).query := by
    unfold WordPort.sum
    realize_ppt
  have hOut : ComputableInPolyTime
      (fun z : (α × PQ) × (Option PO ⊕ BR) =>
        (Sum.elim Sum.inl (fun _ => (.inl none : Option PO ⊕ NR)) z.2, state z.1.1))
      (encProd (encProd ea partyPort.query) (WordPort.sum partyPort backPort).reply)
      (encProd (WordPort.sum partyPort netPort).reply es) := by
    unfold WordPort.sum
    realize_ppt
  exact (WordPort.sum partyPort backPort).lowerWith_bind
    ((WordPort.sum partyPort backPort).isOraclePPTOn_netCall hq (by realize_ppt))
    (((WordPort.sum partyPort backPort).lowerWith_pure
      (lim := fun z => lim z.1.1) hOut).congr fun z _ _ _ => by cases z.2 <;> rfl)

/-- A lowered typed query followed by a continuation reading the re-encoded reply word is uniform
strict oracle PPT over `I.Channel`. -/
theorem WordInterface.isOraclePPTOn_lowerWith_queryBind {ι α γ : Type} {E : ι → Type}
    (I : WordInterface E) {ea : α ↪ List Bool} {ec : γ ↪ List Bool}
    {lim : α → ℕ} {q : α → ι} {k : α → List Bool → ProbOracleComp E γ}
    (hch : ComputableInPolyTime (fun a => I.channel (q a)) ea (encFinite I.Channel))
    (hreq : ComputableInPolyTime (fun a => I.request (q a)) ea encBits)
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hk : IsOraclePPTOn (encProd ea encBits) ec fun p =>
      ProbOracleComp.lowerWith I (lim p.1) (k p.1 p.2)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith I (lim a)
        (ProbOracleComp.query (q a) >>= fun r => k a (I.reply (q a) r)) :=
  (IsOraclePPTOn.bind_with
    (second := fun a w => ProbOracleComp.lowerWith I (lim a) (k a w))
    (I.isOraclePPTOn_lowerWith_query hch hreq hlim) hk).congr
    fun _ _ _ _ => by
      simp only [ProbOracleComp.lowerWith_bind, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_map, PMF.bind_map]
      rfl

/-- A lowered typed query whose reply is ignored, followed by a continuation, is uniform strict
oracle PPT over `I.Channel`. -/
theorem WordInterface.isOraclePPTOn_lowerWith_queryIgnore {ι α γ : Type} {E : ι → Type}
    (I : WordInterface E) {ea : α ↪ List Bool} {ec : γ ↪ List Bool}
    {lim : α → ℕ} (q : α → ι) {k : α → ProbOracleComp E γ}
    (hch : ComputableInPolyTime (fun a => I.channel (q a)) ea (encFinite I.Channel))
    (hreq : ComputableInPolyTime (fun a => I.request (q a)) ea encBits)
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hk : IsOraclePPTOn ea ec fun a => ProbOracleComp.lowerWith I (lim a) (k a)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith I (lim a) (ProbOracleComp.query (q a) >>= fun _ => k a) :=
  I.isOraclePPTOn_lowerWith_queryBind (q := q) (k := fun a _ => k a) hch hreq hlim
    (hk.preprocess (ComputableInPolyTime.fst ea encBits))

/-- Clamp a bitstring to `[]` if its length exceeds `bound`. -/
@[expose] def clampWord (bound : ℕ) (w : List Bool) : List Bool :=
  if w.length ≤ bound then w else []

/-- Clamping is the identity on words of length at most `bound`. -/
theorem clampWord_of_le {bound : ℕ} {w : List Bool} (h : w.length ≤ bound) :
    clampWord bound w = w := by
  simp only [clampWord, h, ↓reduceIte]

/-- A clamped word has at most `bound` bits. -/
theorem length_clampWord_le (bound : ℕ) (w : List Bool) : (clampWord bound w).length ≤ bound := by
  unfold clampWord
  split_ifs with h
  · exact h
  · exact Nat.zero_le _

/-- Clamping an already-clamped word is idempotent. -/
theorem clampWord_clampWord (bound : ℕ) (w : List Bool) :
    clampWord bound (clampWord bound w) = clampWord bound w :=
  clampWord_of_le (length_clampWord_le bound w)

/-- Clamping a computed word to a computed unary bound is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_clampWord {α : Type} {enc : α ↪ List Bool}
    {bound : α → ℕ} {w : α → List Bool} (hb : ComputableInPolyTime bound enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => clampWord (bound a) (w a)) enc encBits :=
  ComputableInPolyTime.ite_decide ((ComputableInPolyTime.length_bits_comp hw).unary_le' hb) hw
    (.const [])

end Cslib.Crypto.Protocols.UC

end

public meta section

namespace Cslib.Crypto.Protocols.UC.PortCodec
open Lean

/-- One bidirectional pattern arm `| lhs <=> rhs` of `port_equiv` / `port_equiv%`. -/
syntax portEquivArm := " | " term " <=> " term
/-- Construct an `Equiv` from a bijective pattern table `| lhs <=> rhs`. -/
syntax (name := portEquivTerm) "port_equiv%" "(" term:26 " ≃ " term ")" portEquivArm+ : term
/-- Macro expander for `port_equiv%`. -/
@[macro portEquivTerm] def expandPortEquivTerm : Macro := fun stx => do
  let `(port_equiv% ($A ≃ $B) $arms:portEquivArm*) := stx | Macro.throwUnsupported
  let mut (lhss, rhss) := ((#[] : Array Term), (#[] : Array Term))
  for arm in arms do
    let `(portEquivArm| | $l <=> $r) := arm | Macro.throwUnsupported
    lhss := lhss.push l; rhss := rhss.push r
  let toAlts ← lhss.zipWithM (fun l r => `(Lean.Parser.Term.matchAltExpr| | $l => $r)) rhss
  let invAlts ← rhss.zipWithM (fun r l => `(Lean.Parser.Term.matchAltExpr| | $r => $l)) lhss
  let leftAlts ← lhss.mapM fun l => `(Lean.Parser.Term.matchAltExpr| | $l => (rfl : ($l : $A) = _))
  let rightAlts ← rhss.mapM fun r => `(Lean.Parser.Term.matchAltExpr| | $r => (rfl : ($r : $B) = _))
  `(({ toFun := fun $toAlts:matchAlt*, invFun := fun $invAlts:matchAlt*,
       left_inv := fun $leftAlts:matchAlt*, right_inv := fun $rightAlts:matchAlt* } : $A ≃ $B))

/-- Declare an `Equiv` from a bijective pattern table `| lhs <=> rhs`. -/
syntax (name := portEquivCmd) declModifiers "port_equiv " ident " : " term:26 " ≃ " term " where"
  portEquivArm+ : command
/-- Macro expander for `port_equiv`. -/
@[macro portEquivCmd] def expandPortEquivCmd : Macro := fun stx => do
  let `($mods:declModifiers port_equiv $name:ident : $A ≃ $B where $arms:portEquivArm*) := stx |
    Macro.throwUnsupported
  `($mods:declModifiers def $name : $A ≃ $B := port_equiv% ($A ≃ $B) $arms:portEquivArm*)

end Cslib.Crypto.Protocols.UC.PortCodec
end
