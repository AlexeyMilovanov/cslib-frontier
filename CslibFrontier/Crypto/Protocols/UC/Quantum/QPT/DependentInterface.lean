/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.WordInterface

/-!
# Word presentations of security-dependent UC ports

Typed queries, replies and lending can depend on the security parameter.
One fixed finite alphabet identifies the word channels for the uniform
interpreter. Fixing the parameter gives an ordinary `WordInterface`. Its
normalization algorithms may depend on that fixed parameter. A caller that
needs one polynomial-time normalizer across all parameters must establish
that stronger property separately.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-- Binary presentations for security-dependent typed ports with a common
finite alphabet of channel tags. -/
structure DepWordInterface {ι : ℕ → Type} (E : (κ : ℕ) → ι κ → Type) : Type 1 where
  /-- Common alphabet of channel tags. -/
  Channel : Type
  [decEq : DecidableEq Channel]
  [finite : Finite Channel]
  /-- Tag of a typed request. -/
  channel : ∀ κ, ι κ → Channel
  /-- Request payload, excluding the tag. -/
  request : ∀ κ, ι κ → List Bool
  /-- Decode a tag and payload at a fixed parameter. -/
  decodeQuery : ∀ κ, Channel → List Bool → ι κ
  decodeQuery_request : ∀ κ q, decodeQuery κ (channel κ q) (request κ q) = q
  /-- Injective encoding of a reply to the specified request. -/
  reply : ∀ κ q, E κ q ↪ List Bool
  /-- Decode a reply word for a typed request. -/
  decodeReply : ∀ κ q, List Bool → E κ q
  decodeReply_reply : ∀ κ q r, decodeReply κ q (reply κ q r) = r
  /-- Canonical reply word for the given parameter and tag. -/
  replyNormalize : ℕ → Channel → List Bool → List Bool
  reply_decodeReply : ∀ κ q w, reply κ q (decodeReply κ q w) = replyNormalize κ (channel κ q) w
  computable_replyNormalize : ∀ κ,
    ComputableInPolyTime (fun c : Channel × List Bool => replyNormalize κ c.1 c.2)
      (encProd (encFinite Channel) encBits) encBits
  /-- Canonical request payload for the given parameter and tag. -/
  requestNormalize : ℕ → Channel → List Bool → List Bool
  request_decodeQuery : ∀ κ c w,
    channel κ (decodeQuery κ c w) = c ∧ request κ (decodeQuery κ c w) = requestNormalize κ c w
  computable_requestNormalize : ∀ κ,
    ComputableInPolyTime (fun c : Channel × List Bool => requestNormalize κ c.1 c.2)
      (encProd (encFinite Channel) encBits) encBits

attribute [instance] DepWordInterface.decEq DepWordInterface.finite

namespace DepWordInterface

variable {ι : ℕ → Type} {E : (κ : ℕ) → ι κ → Type}

/-- Specialize the interface to a single security parameter. -/
abbrev atParam (W : DepWordInterface E) (κ : ℕ) : WordInterface (E κ) where
  Channel := W.Channel
  channel := W.channel κ
  request := W.request κ
  decodeQuery := W.decodeQuery κ
  decodeQuery_request := W.decodeQuery_request κ
  reply := W.reply κ
  decodeReply := W.decodeReply κ
  decodeReply_reply := W.decodeReply_reply κ
  replyNormalize := W.replyNormalize κ
  reply_decodeReply := W.reply_decodeReply κ
  computable_replyNormalize := W.computable_replyNormalize κ
  requestNormalize := W.requestNormalize κ
  request_decodeQuery := W.request_decodeQuery κ
  computable_requestNormalize := W.computable_requestNormalize κ

/-- Use a fixed word interface at every security parameter. -/
abbrev const {ι : Type} {E : ι → Type} (W : WordInterface E) :
    DepWordInterface (fun _ => E) where
  Channel := W.Channel
  channel := fun _ => W.channel
  request := fun _ => W.request
  decodeQuery := fun _ => W.decodeQuery
  decodeQuery_request := fun _ => W.decodeQuery_request
  reply := fun _ => W.reply
  decodeReply := fun _ => W.decodeReply
  decodeReply_reply := fun _ => W.decodeReply_reply
  replyNormalize := fun _ => W.replyNormalize
  reply_decodeReply := fun _ => W.reply_decodeReply
  computable_replyNormalize := fun _ => W.computable_replyNormalize
  requestNormalize := fun _ => W.requestNormalize
  request_decodeQuery := fun _ => W.request_decodeQuery
  computable_requestNormalize := fun _ => W.computable_requestNormalize

open scoped Cslib.OracleSpec

variable {ιL ιR : ℕ → Type}
  {L : (κ : ℕ) → ιL κ → Type} {R : (κ : ℕ) → ιR κ → Type}

/-- Combine two dependent ports using a disjoint sum of the fixed channel alphabets. -/
abbrev sum (iL : DepWordInterface L) (iR : DepWordInterface R) :
    DepWordInterface (fun κ => L κ ⊕ₒ R κ) where
  Channel := iL.Channel ⊕ iR.Channel
  channel κ := ((iL.atParam κ).sum (iR.atParam κ)).channel
  request κ := ((iL.atParam κ).sum (iR.atParam κ)).request
  decodeQuery κ := ((iL.atParam κ).sum (iR.atParam κ)).decodeQuery
  decodeQuery_request κ := ((iL.atParam κ).sum (iR.atParam κ)).decodeQuery_request
  reply κ := ((iL.atParam κ).sum (iR.atParam κ)).reply
  decodeReply κ := ((iL.atParam κ).sum (iR.atParam κ)).decodeReply
  decodeReply_reply κ := ((iL.atParam κ).sum (iR.atParam κ)).decodeReply_reply
  replyNormalize κ := ((iL.atParam κ).sum (iR.atParam κ)).replyNormalize
  reply_decodeReply κ := ((iL.atParam κ).sum (iR.atParam κ)).reply_decodeReply
  computable_replyNormalize κ := ((iL.atParam κ).sum (iR.atParam κ)).computable_replyNormalize
  requestNormalize κ := ((iL.atParam κ).sum (iR.atParam κ)).requestNormalize
  request_decodeQuery κ := ((iL.atParam κ).sum (iR.atParam κ)).request_decodeQuery
  computable_requestNormalize κ := ((iL.atParam κ).sum (iR.atParam κ)).computable_requestNormalize

/-- Use the lending order of the selected port for a request to the sum interface. -/
abbrev lendSum {LL : (κ : ℕ) → ιL κ → Type} {LR : (κ : ℕ) → ιR κ → Type}
    {cardL : ∀ κ, ιL κ → ℕ} {cardR : ∀ κ, ιR κ → ℕ}
    (lendL : ∀ κ q, LL κ q ≃ Fin (cardL κ q)) (lendR : ∀ κ q, LR κ q ≃ Fin (cardR κ q))
    (κ : ℕ) (q : ιL κ ⊕ ιR κ) :
    Sum.elim (LL κ) (LR κ) q ≃ Fin (Sum.elim (cardL κ) (cardR κ) q) :=
  Sum.rec (motive := fun q => Sum.elim (LL κ) (LR κ) q ≃ Fin (Sum.elim (cardL κ) (cardR κ) q))
    (lendL κ) (lendR κ) q

end DepWordInterface

end Cslib.Crypto.Protocols.UC
