/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Certificate
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLiftLower

/-!
# Word laws for pass-through ports

## Main definitions

* `DepLift.machine` adds a pass-through port to a security-dependent machine family.
* `DepLift.liftedStep` is the resulting word handler.

## Main results

* `DepLift.liftedStep_left` forwards the added port with request and reply normalization.
* `DepLift.liftedStep_right` runs the original handler with relabeled imports.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.DepLift

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface
open scoped Cslib.OracleSpec

variable {n : ℕ} {O ιL ιR ιE : ℕ → Type}
  {LL L : (κ : ℕ) → ιL κ → Type} {LR R : (κ : ℕ) → ιR κ → Type}
  {LE E : (κ : ℕ) → ιE κ → Type}
  {M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LR κ) (R κ) (LE κ) (E κ)}
  {iL : DepWordInterface L} {iR : DepWordInterface R} {iE : DepWordInterface E}
  {cardL : ∀ κ, ιL κ → ℕ} {lendL : ∀ κ q, LL κ q ≃ Fin (cardL κ q)}
  {cardR : ∀ κ, ιR κ → ℕ} {lendR : ∀ κ q, LR κ q ≃ Fin (cardR κ q)}
  {cardE : ∀ κ, ιE κ → ℕ} {lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)}

/-- Add a port that passes through the machine without changing its private state. -/
abbrev machine (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LR κ) (R κ) (LE κ) (E κ))
    (L : (κ : ℕ) → ιL κ → Type) (LL : (κ : ℕ) → ιL κ → Type) :=
  fun κ C => (M κ C).liftRight (LL κ) (L κ)

/-- A handler call contains its parameters, tagged request, and encoded state. -/
abbrev Input (n : ℕ) (Ch : Type) := PPTParam n × (Ch × List Bool) × List Bool

/-- Serialize the handler parameters, then its tagged word request and state. -/
abbrev inputEnc (n : ℕ) (Ch : Type) [Finite Ch] : Input n Ch ↪ List Bool :=
  encHandlerCall (encPPTParam n) (encFinite Ch) encBits

/-- The word handler of the lifted machine uses the original private state codec. -/
abbrev liftedStep (cert : DepQPTCertificate M iR iE lendR lendE)
    (iL : DepWordInterface L) (lendL : ∀ κ q, LL κ q ≃ Fin (cardL κ q))
    (p : PPTParam n) (req : (iL.Channel ⊕ iE.Channel) × List Bool) (s : List Bool) :=
  qWordHandleDep (machine M L LL) (iL.sum iR) (iL.sum iE) (lendSum lendL lendR)
    (lendSum lendL lendE) cert.own cert.codec p req s

/-- Encode the normalized request and the consecutive unary positions of the lent wires. -/
abbrev passWord (iL : DepWordInterface L) (cardL : ∀ κ, ιL κ → ℕ)
    (κ : ℕ) (ch : iL.Channel) (w : List Bool) : List Bool :=
  encProd encBits (encList encUnary)
    (iL.requestNormalize κ ch w, List.range (cardL κ (iL.decodeQuery κ ch w)))

/-- The pass-through branch normalizes both words and preserves the decoded private state. -/
theorem liftedStep_left (cert : DepQPTCertificate M iR iE lendR lendE)
    (p : PPTParam n) (ch : iL.Channel) (w s : List Bool) :
    liftedStep cert iL lendL p (.inl ch, w) s =
      (fun r => (iL.replyNormalize p.secParam ch r,
        (cert.codec p.secParam p.corrupted).enc ((cert.codec p.secParam p.corrupted).decode s))) <$>
        (List.take p.replyBound <$>
          ProbOracleComp.query
            (spec := fun _ : (DeviceOperation ⊕ (iL.Channel ⊕ iR.Channel)) × List Bool => List Bool)
            (.inr (.inl ch), passWord iL cardL p.secParam ch w)) := by
  let k := p.secParam
  let q := iL.decodeQuery k ch w
  let c := cert.codec k p.corrupted
  let l := lendSum lendL lendR k
  let pos := WirePos.frame (cert.own k) (cardL k q) (lendL k q)
  change (fun out : L k q × (M k p.corrupted).State => (iL.reply k q out.1, c.enc out.2)) <$>
    qLowerWith ((iL.atParam k).sum (iR.atParam k)) l pos p.replyBound
      ((((M k p.corrupted).liftRight (LL k) (L k)).handle (.inl q)).run (c.decode s)) = _
  have hq := iL.request_decodeQuery k ch w
  erw [QMachine.liftRight_handle_inl, qLowerWith_map, qLowerWith_query_inr]
  change _ <$>
    (_ <$> (iL.decodeReply k q <$> (List.take p.replyBound <$>
      ProbOracleComp.query
        (spec := fun _ : (DeviceOperation ⊕ (iL.Channel ⊕ iR.Channel)) × List Bool => List Bool)
        (.inr (.inl (iL.channel k q)),
          encProd encBits (encList encUnary) (iL.request k q,
            lentPositions pos (lendL k q) Function.Embedding.inr))))) = _
  have hr : ∀ r, iL.reply k q (iL.decodeReply k q r) = iL.replyNormalize k ch r := by
    intro r
    rw [iL.reply_decodeReply, hq.1]
  rw [show iL.channel k q = ch from hq.1,
    show iL.request k q = iL.requestNormalize k ch w from hq.2,
    lentPositions_frame_inr (cert.own k) (lendL k q)]
  erw [Functor.map_map, Functor.map_map, Functor.map_map, Functor.map_map]
  exact congrArg (fun f => f <$> _) (funext fun r => by simp only [hr, k, c])

/-- The original branch relabels its requests in the extended import interface. -/
theorem liftedStep_right (cert : DepQPTCertificate M iR iE lendR lendE)
    (p : PPTParam n) (ch : iE.Channel) (w s : List Bool) :
    liftedStep cert iL lendL p (.inr ch, w) s =
      ProbOracleComp.simulate (importWord Sum.inr p.replyBound)
        (qWordHandleDep M iR iE lendR lendE cert.own cert.codec p (ch, w) s) := by
  let k := p.secParam
  let q := iE.decodeQuery k ch w
  let c := cert.codec k p.corrupted
  let pos := WirePos.frame (cert.own k) (cardE k q) (lendE k q)
  change (fun out : E k q × (M k p.corrupted).State => (iE.reply k q out.1, c.enc out.2)) <$>
    qLowerWith ((iL.atParam k).sum (iR.atParam k)) (lendSum lendL lendR k) pos p.replyBound
      ((((M k p.corrupted).liftRight (LL k) (L k)).handle (.inr q)).run (c.decode s)) = _
  erw [QMachine.liftRight_handle_inr,
    lower_liftImports (iL := iL.atParam k) (iR := iR.atParam k) (lendL k) (lendR k)]
  rw [qWordHandleDep, qWordHandle, ProbOracleComp.simulate_map]
  rfl

end Cslib.Crypto.Protocols.UC.Quantum.DepLift
end
