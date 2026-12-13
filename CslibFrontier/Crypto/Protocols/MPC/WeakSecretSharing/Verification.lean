/-
Copyright (c) 2026 Erik Demaine, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.ICSignature.CutAndChoose

import CslibFrontier.Probability.PMF.Uniform

/-!
# Weak Secret Sharing: Modified Verification of Check Vectors

In the weak secret-sharing protocol of [RabinBenOr1989] (section "The Weak Secret Sharing - WSS",
pp. 77–79) a dealer, who may be corrupt, hands every party `P i` a piece of the secret with, for
every other party `P j`, `2 * k` masks, and hands `P j` the matching `2 * k` check vectors
(Phase 1). In Phase 2, the *modified verification of the check vectors* (pp. 77–78), every `P i`
acts as intermediary toward every `P j` as receiver:

1. `P i` picks `k` of the `2 * k` check vectors and asks `P j` to broadcast them;
2. `P j` broadcasts them;
3. the dealer either broadcasts an approval, or hands `P i` a new mask and broadcasts a new check
   vector, which from then on is `P j`'s check vector for `P i`'s piece;
4. `P i` checks the broadcast check vectors (or the single new one) against its own data. If they
   are consistent it concludes that `P j` will accept its piece; otherwise it asks the dealer to
   broadcast the piece, which makes it public.

This module formalizes the replies of step 3, the conclusion of step 4, the receiver's later
acceptance, and the *private-verification consistency half* of Definition 2 and Lemma 4 of
[RabinBenOr1989] (p. 78): whenever an honest `P i` concludes that an honest `P j` will accept its
piece, `P j` does. The broadcast fallback when `P i` is unsatisfied and the reveal-phase
disqualification vote are formalized in
`CslibFrontier/Crypto/Protocols/MPC/WeakSecretSharing/Reveal.lean`; this module is a step toward
the weak secret-sharing theorem of [RabinBenOr1989] (#10426), not that theorem.

## Mapping to the source

* A `DealerStrategy` is the dealer's behaviour toward the parties: the Phase 1 data, fixed before
  any challenge, and the reply of step 3. The reply may depend on every challenge of Phase 2,
  including those of pairs that the protocol handles later; this only strengthens the dealer.
* For an honest receiver the broadcast check vectors of step 2 are the ones it holds, so they are
  read off the Phase 1 data. The guarantee concerns pairs of honest parties only, and
  `PrivateVerificationConsistent` quantifies over a set `H` of honest parties; the behaviour of the
  other parties does not enter.
* The source states Lemma 4 without an error term: its proof takes an intermediary's conclusion in
  step 4 to be correct, which by Lemma 2 (p. 76) fails with probability at most
  `1 / (2 * k).choose k` for each pair. `toOuterMeasure_not_privateVerificationConsistent_le` makes
  the error explicit by a union bound over the ordered pairs of distinct honest parties; that bound
  is our analysis.

## Scope

The set of honest parties is fixed (static corruption), whereas the source allows the adversary to
corrupt parties during the protocol. Public pieces and the reveal phase with its disqualification
vote are formalized in `CslibFrontier/Crypto/Protocols/MPC/WeakSecretSharing/Reveal.lean`; Lemma 3
(the verification exposes no data unknown to the corrupt parties), probabilistic honest-dealer
unforgeability, and the remaining WSS/VSS/MPC layers stay open under #10426.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.DealerReply`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.DealerReply.IntSatisfied`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.DealerReply.RecvAccepts`: the dealer's reply in
  step 3, the intermediary's conclusion in step 4, and the receiver's acceptance of the
  intermediary's piece in the reveal phase.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.Challenges`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.DealerStrategy`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.PrivateVerificationConsistent`: the challenges of
  all pairs, a possibly corrupt dealer, and the private-verification consistency half of Definition
  2 for a set of honest parties (whenever an honest intermediary is satisfied, the honest receiver
  accepts; broadcast fallback and dealer disqualification live in
  `CslibFrontier/Crypto/Protocols/MPC/WeakSecretSharing/Reveal.lean`).

## Main results

* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.toOuterMeasure_not_privateVerificationConsistent_le`
  bounds the failure probability of private-verification consistency over a set `H` of honest
  parties (some honest intermediary is falsely satisfied) against every dealer by at most
  `|H| * (|H| - 1) / (2 * k).choose k` (an intermediate step toward `#10426`).

## References

* [T. Rabin and M. Ben-Or, *Verifiable Secret Sharing and Multiparty Protocols with Honest
  Majority*][RabinBenOr1989], STOC 1989, pp. 73–85: Phase 2 of the weak secret-sharing protocol
  (pp. 77–78), Definition 2 and Lemma 4 (p. 78).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.WeakSecretSharing

open Cslib.Probability
open Cslib.Crypto.Protocols.MPC.ICSignature
open scoped ENNReal

/-- The dealer's reply, in step 3 of the modified verification, to the check vectors that the
receiver broadcast. -/
inductive DealerReply (F : Type) where
  /-- The dealer broadcasts an approval of the broadcast check vectors. -/
  | approve : DealerReply F
  /-- The dealer hands the intermediary a new mask and broadcasts a new check vector, which
  replaces the receiver's check vectors for the intermediary's piece. -/
  | replace (mask : F) (check : CheckVec F) : DealerReply F

namespace DealerReply

variable {F : Type} [Add F] [Mul F] {k : ℕ}

/-- Step 4 of the modified verification: the intermediary, holding `sig`, concludes that the
receiver will accept its piece. After an approval it checks the check vectors revealed for the
challenge set `D`; after a replacement it checks the new check vector with the new mask. -/
@[expose] def IntSatisfied (sig : BatchSignature F (2 * k)) (checks : Fin (2 * k) → CheckVec F)
    (D : Finset (Fin (2 * k))) : DealerReply F → Prop
  | approve => CutChoose.IntAccepts sig checks D
  | replace mask check => check.Verify ⟨sig.val, mask⟩

/-- The receiver's acceptance, in the reveal phase, of the piece and masks that an honest
intermediary holding `sig` hands over. After an approval the receiver uses its unrevealed check
vectors; after a replacement it uses the broadcast check vector, for which the intermediary hands
over the new mask. -/
@[expose] def RecvAccepts (sig : BatchSignature F (2 * k)) (checks : Fin (2 * k) → CheckVec F)
    (D : Finset (Fin (2 * k))) : DealerReply F → Prop
  | approve => CutChoose.RecvAccepts sig checks D
  | replace mask check => check.Verify ⟨sig.val, mask⟩

instance [DecidableEq F] (sig : BatchSignature F (2 * k)) (checks : Fin (2 * k) → CheckVec F)
    (D : Finset (Fin (2 * k))) :
    (reply : DealerReply F) → Decidable (reply.IntSatisfied sig checks D)
  | approve => inferInstanceAs (Decidable (CutChoose.IntAccepts sig checks D))
  | replace mask check => inferInstanceAs (Decidable (check.Verify ⟨sig.val, mask⟩))

instance [DecidableEq F] (sig : BatchSignature F (2 * k)) (checks : Fin (2 * k) → CheckVec F)
    (D : Finset (Fin (2 * k))) :
    (reply : DealerReply F) → Decidable (reply.RecvAccepts sig checks D)
  | approve => inferInstanceAs (Decidable (CutChoose.RecvAccepts sig checks D))
  | replace mask check => inferInstanceAs (Decidable (check.Verify ⟨sig.val, mask⟩))

private theorem intAccepts_and_not_recvAccepts {sig : BatchSignature F (2 * k)}
    {checks : Fin (2 * k) → CheckVec F} {D : Finset (Fin (2 * k))} {reply : DealerReply F}
    (hint : reply.IntSatisfied sig checks D) (hrecv : ¬ reply.RecvAccepts sig checks D) :
    CutChoose.IntAccepts sig checks D ∧ ¬ CutChoose.RecvAccepts sig checks D := by
  cases reply with
  | approve => exact ⟨hint, hrecv⟩
  | replace mask check => exact absurd hint hrecv

end DealerReply

/-- The cut-and-choose challenges of Phase 2: `D (i, j)` is the set of check vectors that the
intermediary `P i` asks the receiver `P j` to broadcast. -/
abbrev Challenges (n k : ℕ) : Type := Fin n × Fin n → CutChoose.Challenge k

/-- A dealer, possibly corrupt, in Phases 1 and 2 of the weak secret-sharing protocol for `n`
parties. The Phase 1 data does not depend on the challenges; the reply of step 3 may depend on all
of them. -/
structure DealerStrategy (F : Type) (n k : ℕ) where
  /-- The piece handed to `P i`. -/
  piece : Fin n → F
  /-- `masks i j` are the `2 * k` masks handed to `P i` for authenticating its piece to `P j`. -/
  masks : Fin n → Fin n → Fin (2 * k) → F
  /-- `checks i j` are the `2 * k` check vectors handed to `P j` for the piece of `P i`. -/
  checks : Fin n → Fin n → Fin (2 * k) → CheckVec F
  /-- `reply D i j` is the dealer's reply to the check vectors that `P j` broadcast for `P i`. -/
  reply : Challenges n k → Fin n → Fin n → DealerReply F

variable {F : Type} [Add F] [Mul F] {n k : ℕ}

/-- The private-verification consistency half of Definition 2 of [RabinBenOr1989] (p. 78) after
the modified verification with challenges `D`: whenever a party `P i` in `H` concludes that another
party `P j` in `H` will accept its piece, `P j` does accept it. A dealer whose check vectors all
fail satisfies this vacuously because every honest intermediary is unsatisfied; the broadcast
fallback (making an unsatisfied party's piece public or disqualifying a refusing dealer) is
formalized in `CslibFrontier/Crypto/Protocols/MPC/WeakSecretSharing/Reveal.lean`. -/
@[expose] def PrivateVerificationConsistent (d : DealerStrategy F n k) (D : Challenges n k)
    (H : Finset (Fin n)) : Prop :=
  ∀ i ∈ H, ∀ j ∈ H, i ≠ j →
    (d.reply D i j).IntSatisfied ⟨d.piece i, d.masks i j⟩ (d.checks i j) (D (i, j)).val →
      (d.reply D i j).RecvAccepts ⟨d.piece i, d.masks i j⟩ (d.checks i j) (D (i, j)).val

/-- Intermediate step toward the weak secret-sharing theorem of [RabinBenOr1989] (#10426), not that
theorem: the private-verification consistency half of Lemma 4 (p. 78), with the error term that the
source leaves implicit (composed with the broadcast fallback and disqualification vote in
`CslibFrontier/Crypto/Protocols/MPC/WeakSecretSharing/Reveal.lean`). Against every dealer, over
uniformly random challenges, `PrivateVerificationConsistent d D H` fails (some honest intermediary
is falsely satisfied) with probability at most `|H| * (|H| - 1) / (2 * k).choose k`: for each
ordered pair of distinct parties in `H` the intermediary is wrongly satisfied only if its challenge
set is the set of consistent check vectors (`CutChoose.toOuterMeasure_fooled_le`). -/
theorem toOuterMeasure_not_privateVerificationConsistent_le (d : DealerStrategy F n k)
    (H : Finset (Fin n)) :
    (PMF.uniformOfFintype (Challenges n k)).toOuterMeasure
        {D | ¬ PrivateVerificationConsistent d D H} ≤
      ((H.card * (H.card - 1) : ℕ) : ℝ≥0∞) * ((2 * k).choose k : ℝ≥0∞)⁻¹ := by
  let fooled (p : Fin n × Fin n) : Set (Challenges n k) :=
    {D | CutChoose.IntAccepts ⟨d.piece p.1, d.masks p.1 p.2⟩ (d.checks p.1 p.2) (D p).val ∧
      ¬ CutChoose.RecvAccepts ⟨d.piece p.1, d.masks p.1 p.2⟩ (d.checks p.1 p.2) (D p).val}
  refine ((PMF.uniformOfFintype _).toOuterMeasure.mono fun D hD => ?_).trans
    ((MeasureTheory.measure_biUnion_finset_le
      (μ := (PMF.uniformOfFintype (Challenges n k)).toOuterMeasure) H.offDiag fooled).trans
      ((Finset.sum_le_card_nsmul _ _ (((2 * k).choose k : ℝ≥0∞)⁻¹) fun p _ => ?_).trans ?_))
  · simp only [Set.mem_ofPred_eq, PrivateVerificationConsistent, not_forall] at hD
    obtain ⟨i, hi, j, hj, hij, hint, hrecv⟩ := hD
    exact Set.mem_biUnion (x := (i, j)) (Finset.mem_offDiag.mpr ⟨hi, hj, hij⟩)
      (DealerReply.intAccepts_and_not_recvAccepts hint hrecv)
  · refine PMF.toOuterMeasure_uniformOfFintype_pi_le_of_update p (fooled p) fun D => ?_
    simpa only [fooled, Set.mem_ofPred_eq, Function.update_self] using
      CutChoose.toOuterMeasure_fooled_le ⟨d.piece p.1, d.masks p.1 p.2⟩ (d.checks p.1 p.2)
  · rw [nsmul_eq_mul, Finset.offDiag_card, Nat.mul_sub_one]

/-- Non-vacuity witness at `n = 3`, `k = 2` with two honest parties `H = {0, 1}`: a dealer that
approves half-consistent check vectors violates `PrivateVerificationConsistent` on the challenge
`{0, 1}` while `toOuterMeasure_not_privateVerificationConsistent_le` bounds the failure probability
by `2 / 6 < 1`, whereas replacing the check vectors with a valid pair satisfies both `IntSatisfied`
and `RecvAccepts` non-vacuously and makes `PrivateVerificationConsistent` hold for every
challenge. -/
private example :
    let checks : Fin 3 → Fin 3 → Fin 4 → CheckVec ℕ :=
      fun _ _ r => ⟨0, if r.val < 2 then 0 else 1⟩
    let dApprove : DealerStrategy ℕ 3 2 :=
      ⟨fun _ => 0, fun _ _ _ => 0, checks, fun _ _ _ => .approve⟩
    let dReplace : DealerStrategy ℕ 3 2 :=
      ⟨fun _ => 0, fun _ _ _ => 0, checks, fun _ _ _ => .replace 0 ⟨0, 0⟩⟩
    let H : Finset (Fin 3) := {0, 1}
    let D₀ : Challenges 3 2 := fun _ => ⟨{0, 1}, by decide⟩
    ¬ PrivateVerificationConsistent dApprove D₀ H ∧
      (PMF.uniformOfFintype (Challenges 3 2)).toOuterMeasure
          {D | ¬ PrivateVerificationConsistent dApprove D H} ≤
        (2 : ℝ≥0∞) * (6 : ℝ≥0∞)⁻¹ ∧
      (2 : ℝ≥0∞) * (6 : ℝ≥0∞)⁻¹ < 1 ∧
      (dReplace.reply D₀ 0 1).IntSatisfied ⟨dReplace.piece 0, dReplace.masks 0 1⟩
        (dReplace.checks 0 1) (D₀ (0, 1)).val ∧
      (dReplace.reply D₀ 0 1).RecvAccepts ⟨dReplace.piece 0, dReplace.masks 0 1⟩
        (dReplace.checks 0 1) (D₀ (0, 1)).val ∧
      ∀ D, PrivateVerificationConsistent dReplace D H := by
  intro checks dApprove dReplace H D₀
  refine ⟨?_, ?_, ?_, by decide, by decide, ?_⟩
  · intro hcons
    have hrecv := hcons 0 (by decide) 1 (by decide) (by decide) (by decide)
    exact (by decide : ¬ CutChoose.RecvAccepts ⟨dApprove.piece 0, dApprove.masks 0 1⟩
      (dApprove.checks 0 1) (D₀ (0, 1)).val) hrecv
  · simpa [H, show (2 * 2).choose 2 = 6 by decide] using
      toOuterMeasure_not_privateVerificationConsistent_le dApprove H
  · rw [← div_eq_mul_inv, ENNReal.div_lt_iff (Or.inl (by simp)) (Or.inl (by simp)), one_mul]
    exact_mod_cast (by decide : 2 < 6)
  · intro D i _ j _ _ hint
    exact hint

end Cslib.Crypto.Protocols.MPC.WeakSecretSharing
