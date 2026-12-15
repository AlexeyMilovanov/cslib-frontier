/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentInterface

/-!
# Word normalization for security-dependent ports

## Main definitions

* `DepWordInterface.net` presents a family of network ports with one word channel.
* `DepWordInterface.UniformNormalization` requires uniform polynomial-time request and reply
  normalization in the unary security parameter and the encoded input word.

## Main results

* `DepWordInterface.UniformNormalization.const` certifies constant ports.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.DepWordInterface

open Turing.MultiTapeTM

/-- Present a dependent query/reply port over the same single word channel
at every security parameter. -/
abbrev net {Q R : ℕ → Type} (port : ∀ κ, WordPort (Q κ) (R κ)) :
    DepWordInterface (fun κ => netSpec (Q κ) (R κ)) where
  Channel := Unit
  channel κ := (WordInterface.net (port κ)).channel
  request κ := (WordInterface.net (port κ)).request
  decodeQuery κ := (WordInterface.net (port κ)).decodeQuery
  decodeQuery_request κ := (WordInterface.net (port κ)).decodeQuery_request
  reply κ := (WordInterface.net (port κ)).reply
  decodeReply κ := (WordInterface.net (port κ)).decodeReply
  decodeReply_reply κ := (WordInterface.net (port κ)).decodeReply_reply
  replyNormalize κ := (WordInterface.net (port κ)).replyNormalize
  reply_decodeReply κ := (WordInterface.net (port κ)).reply_decodeReply
  computable_replyNormalize κ := (WordInterface.net (port κ)).computable_replyNormalize
  requestNormalize κ := (WordInterface.net (port κ)).requestNormalize
  request_decodeQuery κ := (WordInterface.net (port κ)).request_decodeQuery
  computable_requestNormalize κ := (WordInterface.net (port κ)).computable_requestNormalize

variable {ιL : ℕ → Type} {L : (κ : ℕ) → ιL κ → Type}

/-- Encode the unary security parameter, then the finite channel tag and word. -/
abbrev normInput (Ch : Type) [Finite Ch] : (ℕ × (Ch × List Bool)) ↪ List Bool :=
  encProd encUnary (encProd (encFinite Ch) encBits)

/-- Decoding a word and re-encoding its typed value takes polynomial time
in the security parameter and the encoded word. -/
structure UniformNormalization (i : DepWordInterface L) : Prop where
  /-- Normalize a request uniformly across security parameters. -/
  request : ComputableInPolyTime
    (fun x : ℕ × (i.Channel × List Bool) => i.requestNormalize x.1 x.2.1 x.2.2)
    (normInput i.Channel) encBits
  /-- Normalize a reply uniformly across security parameters. -/
  reply : ComputableInPolyTime
    (fun x : ℕ × (i.Channel × List Bool) => i.replyNormalize x.1 x.2.1 x.2.2)
    (normInput i.Channel) encBits

/-- A fixed port's normalizers work uniformly in an unused security parameter. -/
theorem UniformNormalization.const {ι : Type} {E : ι → Type} (i : WordInterface E) :
    UniformNormalization (DepWordInterface.const i) :=
  ⟨i.computable_requestNormalize.comp (ComputableInPolyTime.snd _ _),
    i.computable_replyNormalize.comp (ComputableInPolyTime.snd _ _)⟩

end Cslib.Crypto.Protocols.UC.DepWordInterface
end
