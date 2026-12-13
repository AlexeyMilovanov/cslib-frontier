/-
Copyright (c) 2026 Erik Demaine, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.WeakSecretSharing.Verification
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Weak Secret Sharing: Reveal Phase and Corrupt-Dealer Binding

In the weak secret-sharing (WSS) protocol of [RabinBenOr1989] (section "The Weak Secret Sharing -
WSS", pp. 77–79) for `n ≥ 2 * t + 1` parties with at most `t` corrupt parties, Phases 1 and 2
commit a possibly corrupt dealer to a piece for every honest party: either the honest party `P i`
is satisfied by the modified verification of check vectors and keeps its Phase 1 piece `β i`, or
it broadcasts a disclosure request and the dealer publicly broadcasts a replacement piece `γ i`
(Remark, p. 78). In Phase 3 (*Revealing the secret*, p. 78):

1. the dealer broadcasts a degree-`≤ t` polynomial `f(x)`, whose constant term `s = f(0)` is the
   candidate secret;
2. every party `P i` whose piece was not made public hands its piece and masks (or Phase 2
   replacement mask) to every other party `P j`;
3. each honest `P j` checks which handed-over pieces its check vectors accept;
4. each honest `P j` checks whether `f` has degree at most `t` and matches its own piece, every
   publicly exposed piece, and every piece it accepted in step 3; if any check fails, `P j`
   broadcasts a vote to disqualify the dealer;
5. the dealer is disqualified if at least `t + 1` parties vote against it;
6. otherwise `f(0)` is taken to be the shared secret.

This module formalizes Definition 1 (p. 77, when a set of players *defines a secret `s`*), Phase 2
disclosure outcomes and committed pieces, Phase 3's acceptance and disqualification vote, the
corrupt-dealer binding theorem (WSS Property 2, pp. 77–79), and the deterministic honest-dealer
non-disqualification theorem (given no forged IC check-vector acceptance). It is a step toward the
weak secret-sharing theorem of [RabinBenOr1989] (#10426), not that theorem.

## Mapping to the source

* `DefinesSecret` directly follows Definition 1 (p. 77): `|H| ≥ t + 1`, distinct evaluation points
  on `H`, and every `(t + 1)`-element subset of `H` interpolates to the same polynomial `f` with
  constant term `s`. `definesSecret_iff_exists_poly` shows this is equivalent to all pieces on `H`
  lying on a single polynomial of degree at most `t` with `f(0) = s`.
* `HonestPhase2` records the consequence of Phase 2 step 4 on honest parties: if an honest `P i`
  does not request disclosure, it was satisfied with every honest receiver `P j` (it may still
  request disclosure if a corrupt receiver broadcast fake check vectors in step 2).
* `committedPiece` follows the Remark on p. 78: when `P i` requests disclosure, the dealer's
  public broadcast `exposed i` becomes `P i`'s committed piece (and refusing to broadcast leaves
  `none`, causing every honest party to vote to disqualify).
* `toOuterMeasure_corruptDealer_cheat_le` combines the deterministic Phase 3 argument (pp. 78–79)
  with `toOuterMeasure_not_privateVerificationConsistent_le` (after Lemma 4, p. 78), yielding the
  explicit bound `|H| * (|H| - 1) / (2 * k).choose k` even when the corrupt dealer chooses Phase 2
  disclosure responses and Phase 3 openings adaptively after seeing all Phase 2 challenges.

## Scope

The honest set `H` is fixed (static corruption), whereas the source allows adaptive corruptions.
The probabilistic honest-dealer unforgeability bound (linking `eval_cutChooseForgeGame_le` to the
no-forgery premise of `honestDealer_not_disqualified_of_noForge`), sharing-phase privacy and Lemma
3, polynomial-time complexity, and the VSS / active MPC layers remain open (#10426).

### Relation to `CslibFrontier/Crypto/Protocols/SecretSharing/WeakSecretSharing.lean`

`CslibFrontier/Crypto/Protocols/SecretSharing/WeakSecretSharing.lean` formalizes a separate
deterministic `n > 3 * t` conditional reconstruction interface bundled over `Shamir.Params` (which
fixes global injectivity, nonzero evaluation points, and `threshold < n`), using polynomial-core
predicates (`MatchesPolyOn`, `HasConsistentCore`, `committedSecret`) for a share-broadcast and
peer-accusation reveal (`wss_weak_binding`). This module instead formalizes the `n ≥ 2 * t + 1`
IC-vector protocol of [RabinBenOr1989] (#10426), where `DefinesSecret` states Definition 1 directly
in its unbundled subset-interpolation form without requiring `Shamir.Params`, `point_nonzero`,
global injectivity off `H`, or `3 * t < n`, and where Phase 3 broadcasts the candidate polynomial
under a `t + 1`-vote disqualification rule (`not_disqualified_imp_committed_eval` needs only
`[Semiring F]`, and `not_disqualified_unique_poly` needs only `[CommRing F] [IsDomain F]` with
`Set.InjOn evalPt H`). Use `CslibFrontier/Crypto/Protocols/SecretSharing/WeakSecretSharing.lean`
for deterministic `n > 3 * t` Shamir dispute/accusation reconstruction, and
`CslibFrontier/Crypto/Protocols/MPC/WeakSecretSharing/Reveal.lean` for Rabin–Ben-Or's
honest-majority IC-vector protocol and Definition 1.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.DefinesSecret`: Definition 1 (p. 77), when a set
  of players defines a secret `s`.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.RevealMsg`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.honestRevealMsg`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.DealerReply.RecvAcceptsMsg`: Phase 3 step 2
  messages and step 3 receiver acceptance.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.Phase2Outcome`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.HonestPhase2`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.committedPiece`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.committedPieceVal`: Phase 2 disclosure outcomes
  and committed pieces.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.RevealInput`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.HonestPhase3`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.honestVote`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.revealVote`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.Disqualified`: Phase 3 execution and dealer
  disqualification vote.

## Main results

* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.definesSecret_iff_exists_poly`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.definesSecret_unique`: polynomial characterization
  and uniqueness of the defined secret.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.not_disqualified_imp_committed_eval`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.not_disqualified_imp_definesSecret`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.not_disqualified_unique_poly`: deterministic
  corrupt-dealer binding given `PrivateVerificationConsistent` and `t + 1 ≤ |H|`.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.toOuterMeasure_corruptDealer_cheat_le`:
  probabilistic corrupt-dealer WSS property (`≤ |H| * (|H| - 1) / (2 * k).choose k`).
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.honestDealer_not_disqualified_of_noForge`:
  deterministic honest-dealer non-disqualification when no corrupt party forges an accepted piece.

## References

* [T. Rabin and M. Ben-Or, *Verifiable Secret Sharing and Multiparty Protocols with Honest
  Majority*][RabinBenOr1989], STOC 1989, pp. 73–85: Definition 1 and WSS properties (p. 77),
  Phase 2 Remark, Lemma 4, Phase 3, and Proof of the WSS Theorem (pp. 78–79).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.WeakSecretSharing

open Cslib.Probability
open Cslib.Crypto.Protocols.MPC.ICSignature
open scoped ENNReal

/-! ### 1. Definition 1: players defining a secret -/

/-- The players in `H` holding pieces `piece` at evaluation points `evalPt` *define the secret `s`*
at threshold `t` (Definition 1 of [RabinBenOr1989], p. 77): `|H| ≥ t + 1`, the evaluation points on
`H` are pairwise distinct, and every `(t + 1)`-element subset `S ⊆ H` interpolates to the same
polynomial `f` whose constant term is `s`. Stated unbundled over arbitrary `evalPt` (unlike
`CslibFrontier/Crypto/Protocols/SecretSharing/WeakSecretSharing.lean`'s `Shamir.Params`-bundled
`n > 3 * t` interface). -/
@[expose] def DefinesSecret {F : Type} [Field F] {n : ℕ} (evalPt : Fin n → F) (t : ℕ)
    (H : Finset (Fin n)) (piece : Fin n → F) (s : F) : Prop :=
  t + 1 ≤ H.card ∧ Set.InjOn evalPt H ∧
    ∃ f : Polynomial F, f.coeff 0 = s ∧
      ∀ S : Finset (Fin n), S ⊆ H → S.card = t + 1 → Lagrange.interpolate S evalPt piece = f

/-- A set `H` defines the secret `s` at threshold `t` iff `|H| ≥ t + 1`, the evaluation points on
`H` are distinct, and all pieces in `H` lie on a single polynomial `f` of degree at most `t` with
`f.eval 0 = s`. -/
theorem definesSecret_iff_exists_poly {F : Type} [Field F] {n : ℕ}
    (evalPt : Fin n → F) (t : ℕ) (H : Finset (Fin n)) (piece : Fin n → F) (s : F) :
    DefinesSecret evalPt t H piece s ↔
      t + 1 ≤ H.card ∧ Set.InjOn evalPt H ∧
        ∃ f : Polynomial F, f.natDegree ≤ t ∧ f.eval 0 = s ∧
          ∀ i ∈ H, f.eval (evalPt i) = piece i := by
  constructor
  · rintro ⟨hcard, hinj, f, hf0, hinterp⟩
    obtain ⟨S₀, hS₀H, hS₀card⟩ := Finset.exists_subset_card_eq hcard
    have hdeg : f.natDegree ≤ t := by
      have hle := Lagrange.degree_interpolate_le piece (hinj.mono hS₀H)
      rw [hinterp S₀ hS₀H hS₀card, hS₀card, Nat.add_sub_cancel] at hle
      exact Polynomial.natDegree_le_of_degree_le hle
    refine ⟨hcard, hinj, f, hdeg, by rwa [← Polynomial.coeff_zero_eq_eval_zero], fun i hi => ?_⟩
    obtain ⟨S, hiS, hSH, hScard⟩ := Finset.exists_subsuperset_card_eq
      (Finset.singleton_subset_iff.mpr hi) (by simp) hcard
    rw [← hinterp S hSH hScard]
    exact Lagrange.eval_interpolate_at_node piece (hinj.mono hSH)
      (Finset.singleton_subset_iff.mp hiS)
  · rintro ⟨hcard, hinj, f, hdeg, hf0, heval⟩
    refine ⟨hcard, hinj, f, by rwa [Polynomial.coeff_zero_eq_eval_zero], fun S hSH hScard => ?_⟩
    have hlt : f.degree < S.card :=
      lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr (by omega))
    exact (Lagrange.eq_interpolate_of_eval_eq piece (hinj.mono hSH) hlt
      fun i hi => heval i (hSH hi)).symm

/-- A set of players defines at most one secret. -/
theorem definesSecret_unique {F : Type} [Field F] {n : ℕ} {evalPt : Fin n → F} {t : ℕ}
    {H : Finset (Fin n)} {piece : Fin n → F} {s₁ s₂ : F}
    (h₁ : DefinesSecret evalPt t H piece s₁) (h₂ : DefinesSecret evalPt t H piece s₂) :
    s₁ = s₂ := by
  obtain ⟨hcard, _, f₁, hf₁, hint₁⟩ := h₁
  obtain ⟨_, _, f₂, hf₂, hint₂⟩ := h₂
  obtain ⟨S, hSH, hScard⟩ := Finset.exists_subset_card_eq hcard
  rw [← hf₁, ← hint₁ S hSH hScard, hint₂ S hSH hScard, hf₂]

/-! ### 2. Phase 2 disclosure outcomes and Phase 3 messages -/

/-- A message handed by an intermediary to a receiver in Phase 3 step 2: the piece `val`, the
`2 * k` Phase 1 masks `masks`, and an optional replacement mask `replMask` used if step 3 of
Phase 2 replaced the check vector. -/
structure RevealMsg (F : Type) (k : ℕ) where
  /-- The piece handed over in Phase 3. -/
  val : F
  /-- The `2 * k` Phase 1 masks handed over in Phase 3. -/
  masks : Fin (2 * k) → F
  /-- The replacement mask handed over if Phase 2 step 3 replaced the check vector. -/
  replMask : Option F

/-- The honest Phase 3 step 2 message that party `P i` hands to `P j`, formed from dealer `d`'s
Phase 1 data and Phase 2 reply `d.reply D i j`. -/
@[expose] def honestRevealMsg {F : Type} {n k : ℕ} (d : DealerStrategy F n k)
    (D : Challenges n k) (i j : Fin n) : RevealMsg F k where
  val := d.piece i
  masks := d.masks i j
  replMask := match d.reply D i j with
    | .approve => none
    | .replace mask _ => some mask

namespace DealerReply

variable {F : Type} [Add F] [Mul F] {k : ℕ}

/-- Phase 3 step 3: the receiver, holding Phase 1 check vectors `checks`, challenge set `D`, and
Phase 2 dealer reply `reply`, accepts the message `msg` handed over by the intermediary. In the
`replace` branch the receiver uses only the publicly broadcast check vector `check` and the mask
`msg.replMask` supplied by the intermediary. -/
@[expose] def RecvAcceptsMsg (msg : RevealMsg F k) (checks : Fin (2 * k) → CheckVec F)
    (D : Finset (Fin (2 * k))) : DealerReply F → Prop
  | approve => CutChoose.RecvAccepts ⟨msg.val, msg.masks⟩ checks D
  | replace _ check =>
    match msg.replMask with
    | some m => check.Verify ⟨msg.val, m⟩
    | none => False

instance [DecidableEq F] (msg : RevealMsg F k) (checks : Fin (2 * k) → CheckVec F)
    (D : Finset (Fin (2 * k))) :
    (reply : DealerReply F) → Decidable (reply.RecvAcceptsMsg msg checks D)
  | approve => inferInstanceAs (Decidable (CutChoose.RecvAccepts ⟨msg.val, msg.masks⟩ checks D))
  | replace _ check =>
    match h : msg.replMask with
    | some m => decidable_of_iff (check.Verify ⟨msg.val, m⟩) (by simp [RecvAcceptsMsg, h])
    | none => decidable_of_iff False (by simp [RecvAcceptsMsg, h])

/-- On an honest Phase 3 message, `RecvAcceptsMsg` agrees with `RecvAccepts`. -/
theorem recvAcceptsMsg_honestRevealMsg {n : ℕ} (d : DealerStrategy F n k) (D : Challenges n k)
    (i j : Fin n) :
    (d.reply D i j).RecvAcceptsMsg (honestRevealMsg d D i j) (d.checks i j) (D (i, j)).val ↔
      (d.reply D i j).RecvAccepts ⟨d.piece i, d.masks i j⟩ (d.checks i j) (D (i, j)).val := by
  cases h : d.reply D i j with
  | approve => simp [RecvAcceptsMsg, RecvAccepts, honestRevealMsg, h]
  | replace mask check => simp [RecvAcceptsMsg, RecvAccepts, honestRevealMsg, h]

end DealerReply

/-- Public outcome of Phase 2 step 4's disclosure requests: `requested i` records whether `P i`
broadcast a request for the dealer to expose its piece, and `exposed i` records the dealer's public
broadcast response (`none` if the dealer failed to broadcast a piece). -/
structure Phase2Outcome (F : Type) (n : ℕ) where
  /-- Whether party `P i` requested public disclosure of its piece in Phase 2. -/
  requested : Fin n → Bool
  /-- The dealer's broadcast piece for `P i`, if any. -/
  exposed : Fin n → Option F

/-- Honest intermediaries in `H` follow Phase 2 step 4: whenever an honest `P i` does not request
public disclosure, it was satisfied with every honest receiver `P j ∈ H` (`j ≠ i`). An honest
`P i` may still set `requested i = true` if a corrupt receiver outside `H` broadcast faulty check
vectors in step 2. -/
@[expose] def HonestPhase2 {F : Type} [Add F] [Mul F] {n k : ℕ} (d : DealerStrategy F n k)
    (D : Challenges n k) (H : Finset (Fin n)) (out : Phase2Outcome F n) : Prop :=
  ∀ i ∈ H, out.requested i = false → ∀ j ∈ H, i ≠ j →
    (d.reply D i j).IntSatisfied ⟨d.piece i, d.masks i j⟩ (d.checks i j) (D (i, j)).val

/-- The piece to which the dealer is committed for `P i` at the end of Phase 2 (Remark,
[RabinBenOr1989] p. 78): `out.exposed i` if `P i` requested disclosure (`none` if the dealer
refused to broadcast), and `some (d.piece i)` otherwise. -/
@[expose] def committedPiece {F : Type} {n k : ℕ} (d : DealerStrategy F n k)
    (out : Phase2Outcome F n) (i : Fin n) : Option F :=
  if out.requested i then out.exposed i else some (d.piece i)

/-- Totalized committed piece for `P i`, defaulting to `0` if the dealer failed to answer a
disclosure request (in which case the dealer is disqualified in Phase 3). -/
@[expose] def committedPieceVal {F : Type} [Zero F] {n k : ℕ} (d : DealerStrategy F n k)
    (out : Phase2Outcome F n) (i : Fin n) : F :=
  (committedPiece d out i).getD 0

/-! ### 3. Phase 3: reveal execution and disqualification vote -/

/-- The Phase 3 (reveal phase) transcript inputs: the polynomial `poly` broadcast by the dealer in
step 1, the message `msg i j` handed by `P i` to `P j` in step 2, and the disqualification votes
`corruptVote` cast by parties outside `H` in step 4. -/
structure RevealInput (F : Type) [Semiring F] (n k : ℕ) where
  /-- The polynomial `f(x)` broadcast by the dealer in Phase 3 step 1. -/
  poly : Polynomial F
  /-- The Phase 3 step 2 message handed by `P i` to `P j`. -/
  msg : Fin n → Fin n → RevealMsg F k
  /-- Disqualification votes cast by corrupt parties in Phase 3 step 4. -/
  corruptVote : Fin n → Bool

/-- Honest parties in `H` whose pieces were not made public in Phase 2 hand over their Phase 1/2
data to every other honest party in Phase 3 step 2. -/
@[expose] def HonestPhase3 {F : Type} [Semiring F] {n k : ℕ} (d : DealerStrategy F n k)
    (D : Challenges n k) (H : Finset (Fin n)) (out : Phase2Outcome F n)
    (rev : RevealInput F n k) : Prop :=
  ∀ i ∈ H, out.requested i = false → ∀ j ∈ H, i ≠ j →
    rev.msg i j = honestRevealMsg d D i j

/-- Phase 3 step 4: honest party `P j` votes to disqualify the dealer if the broadcast polynomial
has degree exceeding `t`, if `P j`'s own non-public piece disagrees with `rev.poly`, if any public
disclosure request from Phase 2 was unanswered or disagrees with `rev.poly`, or if any non-public
piece that `P j` accepts in step 3 disagrees with `rev.poly`. -/
@[expose] def honestVote {F : Type} [Semiring F] [DecidableEq F] {n k : ℕ}
    (evalPt : Fin n → F) (t : ℕ) (d : DealerStrategy F n k) (D : Challenges n k)
    (out : Phase2Outcome F n) (rev : RevealInput F n k) (j : Fin n) : Bool :=
  decide (t < rev.poly.natDegree ∨
    (out.requested j = false ∧ rev.poly.eval (evalPt j) ≠ d.piece j) ∨
    (∃ i : Fin n, out.requested i = true ∧ out.exposed i ≠ some (rev.poly.eval (evalPt i))) ∨
    (∃ i : Fin n, i ≠ j ∧ out.requested i = false ∧
      (d.reply D i j).RecvAcceptsMsg (rev.msg i j) (d.checks i j) (D (i, j)).val ∧
      rev.poly.eval (evalPt i) ≠ (rev.msg i j).val))

/-- Combined Phase 3 step 4 vote of party `P j`: honest parties in `H` compute `honestVote`, while
corrupt parties outside `H` cast `rev.corruptVote j`. -/
@[expose] def revealVote {F : Type} [Semiring F] [DecidableEq F] {n k : ℕ}
    (evalPt : Fin n → F) (t : ℕ) (d : DealerStrategy F n k) (D : Challenges n k)
    (H : Finset (Fin n)) (out : Phase2Outcome F n) (rev : RevealInput F n k) (j : Fin n) : Bool :=
  if j ∈ H then honestVote evalPt t d D out rev j else rev.corruptVote j

/-- Phase 3 step 5: the dealer is disqualified when at least `t + 1` parties vote against it. -/
@[expose] def Disqualified {F : Type} [Semiring F] [DecidableEq F] {n k : ℕ}
    (evalPt : Fin n → F) (t : ℕ) (d : DealerStrategy F n k) (D : Challenges n k)
    (H : Finset (Fin n)) (out : Phase2Outcome F n) (rev : RevealInput F n k) : Prop :=
  t + 1 ≤ (Finset.univ.filter fun j => revealVote evalPt t d D H out rev j = true).card

instance {F : Type} [Semiring F] [DecidableEq F] {n k : ℕ} (evalPt : Fin n → F) (t : ℕ)
    (d : DealerStrategy F n k) (D : Challenges n k) (H : Finset (Fin n))
    (out : Phase2Outcome F n) (rev : RevealInput F n k) :
    Decidable (Disqualified evalPt t d D H out rev) :=
  inferInstanceAs (Decidable
    (t + 1 ≤ (Finset.univ.filter fun j => revealVote evalPt t d D H out rev j = true).card))

private lemma disqualified_of_all_honest_vote {F : Type} [Semiring F] [DecidableEq F] {n t k : ℕ}
    {evalPt : Fin n → F} {d : DealerStrategy F n k} {D : Challenges n k} {H : Finset (Fin n)}
    {out : Phase2Outcome F n} {rev : RevealInput F n k} (hH : t + 1 ≤ H.card)
    (hall : ∀ j ∈ H, honestVote evalPt t d D out rev j = true) :
    Disqualified evalPt t d D H out rev := by
  have hsub : H ⊆ Finset.univ.filter (fun j => revealVote evalPt t d D H out rev j = true) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simp [revealVote, hj, hall j hj]⟩
  exact hH.trans (Finset.card_le_card hsub)

/-! ### 4. Corrupt-dealer binding and honest-dealer non-disqualification -/

/-- Deterministic corrupt-dealer consistency of Phase 3 (Proof of the WSS Theorem, part 2,
[RabinBenOr1989] p. 79): when at least `t + 1` parties are honest (`t + 1 ≤ |H|`) and
`PrivateVerificationConsistent d D H` holds, if the dealer is not disqualified in Phase 3 then the
broadcast polynomial `rev.poly` has degree at most `t` and matches every honest party's Phase 2
committed piece. -/
theorem not_disqualified_imp_committed_eval {F : Type} [Semiring F] [DecidableEq F] {n t k : ℕ}
    {evalPt : Fin n → F} {d : DealerStrategy F n k} {D : Challenges n k} {H : Finset (Fin n)}
    {out : Phase2Outcome F n} {rev : RevealInput F n k}
    (hH : t + 1 ≤ H.card) (hcons : PrivateVerificationConsistent d D H)
    (hp2 : HonestPhase2 d D H out) (hp3 : HonestPhase3 d D H out rev)
    (hnd : ¬ Disqualified evalPt t d D H out rev) :
    rev.poly.natDegree ≤ t ∧ ∀ i ∈ H, committedPiece d out i = some (rev.poly.eval (evalPt i)) := by
  refine ⟨?_, fun i hi => ?_⟩
  · by_contra hdeg
    refine hnd (disqualified_of_all_honest_vote hH fun j _ => ?_)
    simp only [honestVote, decide_eq_true_eq]
    exact Or.inl (Nat.lt_of_not_le hdeg)
  · by_contra hne
    refine hnd (disqualified_of_all_honest_vote hH fun j hj => ?_)
    simp only [honestVote, decide_eq_true_eq]
    cases hreq : out.requested i
    · have hval : rev.poly.eval (evalPt i) ≠ d.piece i := by
        intro heq
        exact hne (by simp [committedPiece, hreq, heq])
      by_cases hij : i = j
      · subst hij
        exact Or.inr (Or.inl ⟨hreq, hval⟩)
      · have hint := hp2 i hi hreq j hj hij
        have hacc := (DealerReply.recvAcceptsMsg_honestRevealMsg d D i j).mpr
          (hcons i hi j hj hij hint)
        have hmsg := hp3 i hi hreq j hj hij
        refine Or.inr (Or.inr (Or.inr ⟨i, hij, hreq, ?_, ?_⟩))
        · rwa [hmsg]
        · simpa [hmsg, honestRevealMsg] using hval
    · have hexp : out.exposed i ≠ some (rev.poly.eval (evalPt i)) := by
        simpa [committedPiece, hreq] using hne
      exact Or.inr (Or.inr (Or.inl ⟨i, hreq, hexp⟩))

/-- Intermediate step toward the weak secret-sharing theorem of [RabinBenOr1989] (#10426), not that
theorem: deterministic corrupt-dealer binding given `PrivateVerificationConsistent` and
`t + 1 ≤ |H|` (after Definition 1 and Proof of the WSS Theorem, part 2, pp. 77–79). Any Phase 3
execution that avoids disqualification reveals a secret `rev.poly.eval 0` that is defined by `H`'s
Phase 2 committed pieces. -/
theorem not_disqualified_imp_definesSecret {F : Type} [Field F] [DecidableEq F] {n t k : ℕ}
    {evalPt : Fin n → F} {d : DealerStrategy F n k} {D : Challenges n k} {H : Finset (Fin n)}
    {out : Phase2Outcome F n} {rev : RevealInput F n k}
    (hH : t + 1 ≤ H.card) (hinj : Set.InjOn evalPt H)
    (hcons : PrivateVerificationConsistent d D H) (hp2 : HonestPhase2 d D H out)
    (hp3 : HonestPhase3 d D H out rev) (hnd : ¬ Disqualified evalPt t d D H out rev) :
    DefinesSecret evalPt t H (committedPieceVal d out) (rev.poly.eval 0) := by
  obtain ⟨hdeg, hcomm⟩ := not_disqualified_imp_committed_eval hH hcons hp2 hp3 hnd
  refine (definesSecret_iff_exists_poly evalPt t H (committedPieceVal d out) _).mpr
    ⟨hH, hinj, rev.poly, hdeg, rfl, fun i hi => ?_⟩
  simp [committedPieceVal, hcomm i hi]

/-- Phase 3 uniqueness of the revealed polynomial: given `t + 1 ≤ |H|` and Phase 2
`PrivateVerificationConsistent`, any two Phase 3 openings `rev₁` and `rev₂` that avoid
disqualification must broadcast the exact same polynomial (and hence reveal the same secret
`poly.eval 0`). -/
theorem not_disqualified_unique_poly {F : Type} [CommRing F] [IsDomain F] [DecidableEq F]
    {n t k : ℕ} {evalPt : Fin n → F} {d : DealerStrategy F n k} {D : Challenges n k}
    {H : Finset (Fin n)} {out : Phase2Outcome F n} {rev₁ rev₂ : RevealInput F n k}
    (hH : t + 1 ≤ H.card) (hinj : Set.InjOn evalPt H)
    (hcons : PrivateVerificationConsistent d D H) (hp2 : HonestPhase2 d D H out)
    (hp3₁ : HonestPhase3 d D H out rev₁) (hp3₂ : HonestPhase3 d D H out rev₂)
    (hnd₁ : ¬ Disqualified evalPt t d D H out rev₁)
    (hnd₂ : ¬ Disqualified evalPt t d D H out rev₂) :
    rev₁.poly = rev₂.poly := by
  obtain ⟨hdeg₁, hcomm₁⟩ := not_disqualified_imp_committed_eval hH hcons hp2 hp3₁ hnd₁
  obtain ⟨hdeg₂, hcomm₂⟩ := not_disqualified_imp_committed_eval hH hcons hp2 hp3₂ hnd₂
  exact Polynomial.eq_of_degrees_lt_of_eval_index_eq H hinj
    (lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr (by omega)))
    (lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr (by omega)))
    fun i hi => Option.some.inj ((hcomm₁ i hi).symm.trans (hcomm₂ i hi))

/-- Intermediate step toward the weak secret-sharing theorem of [RabinBenOr1989] (#10426), not that
theorem: probabilistic corrupt-dealer binding for a fixed honest set `H` with `t + 1 ≤ |H|` (after
Definition 1, Lemma 4, and Proof of the WSS Theorem, part 2, pp. 77–79, with the explicit
union-bound error term from `toOuterMeasure_not_privateVerificationConsistent_le`). Against every
corrupt dealer whose Phase 2 disclosure responses `out D` and Phase 3 opening `rev` may be chosen
adaptively after seeing all Phase 2 challenges `D`, the probability that some Phase 3 opening avoids
disqualification without matching the secret defined by `H`'s Phase 2 committed pieces is at most
`|H| * (|H| - 1) / (2 * k).choose k`. -/
theorem toOuterMeasure_corruptDealer_cheat_le {F : Type} [Field F] [DecidableEq F] {n t k : ℕ}
    (evalPt : Fin n → F) (d : DealerStrategy F n k) (H : Finset (Fin n))
    (out : Challenges n k → Phase2Outcome F n)
    (hH : t + 1 ≤ H.card) (hinj : Set.InjOn evalPt H)
    (hp2 : ∀ D, HonestPhase2 d D H (out D)) :
    (PMF.uniformOfFintype (Challenges n k)).toOuterMeasure
        {D | ∃ rev : RevealInput F n k, HonestPhase3 d D H (out D) rev ∧
          ¬ Disqualified evalPt t d D H (out D) rev ∧
          ¬ DefinesSecret evalPt t H (committedPieceVal d (out D)) (rev.poly.eval 0)} ≤
      ((H.card * (H.card - 1) : ℕ) : ℝ≥0∞) * ((2 * k).choose k : ℝ≥0∞)⁻¹ := by
  refine ((PMF.uniformOfFintype _).toOuterMeasure.mono fun D hD => ?_).trans
    (toOuterMeasure_not_privateVerificationConsistent_le d H)
  obtain ⟨rev, hp3, hnd, hnotdef⟩ := hD
  exact fun hcons =>
    hnotdef (not_disqualified_imp_definesSecret hH hinj hcons (hp2 D) hp3 hnd)

/-- Intermediate step toward the weak secret-sharing theorem of [RabinBenOr1989] (#10426), not that
theorem: deterministic honest-dealer non-disqualification (after Proof of the WSS Theorem, part 1,
p. 78) conditioned on no corrupt sender forging an accepted piece. When the dealer's broadcast
polynomial `rev.poly` has degree at most `t`, honest parties hold `rev.poly.eval (evalPt i)`, every
Phase 2 disclosure request is answered with `rev.poly.eval (evalPt i)`, and no corrupt sender
outside `H` forges an accepted piece differing from `rev.poly.eval (evalPt i)`, no honest party
votes against the dealer and hence at most `|Hᶜ| ≤ t` parties vote, so the dealer is not
disqualified. -/
theorem honestDealer_not_disqualified_of_noForge {F : Type} [Semiring F] [DecidableEq F]
    {n t k : ℕ} {evalPt : Fin n → F} {d : DealerStrategy F n k} {D : Challenges n k}
    {H : Finset (Fin n)} {out : Phase2Outcome F n} {rev : RevealInput F n k}
    (hcorrupt : Hᶜ.card ≤ t) (hdeg : rev.poly.natDegree ≤ t)
    (hpiece : ∀ i ∈ H, d.piece i = rev.poly.eval (evalPt i))
    (hexp : ∀ i, out.requested i = true → out.exposed i = some (rev.poly.eval (evalPt i)))
    (hp3 : HonestPhase3 d D H out rev)
    (hnoforge : ∀ j ∈ H, ∀ i ∉ H, out.requested i = false →
      (d.reply D i j).RecvAcceptsMsg (rev.msg i j) (d.checks i j) (D (i, j)).val →
      (rev.msg i j).val = rev.poly.eval (evalPt i)) :
    ¬ Disqualified evalPt t d D H out rev := by
  have hhonest : ∀ j ∈ H, honestVote evalPt t d D out rev j = false := by
    intro j hj
    simp only [honestVote, decide_eq_false_iff_not, not_or, not_lt, not_and, not_exists,
      not_not]
    refine ⟨hdeg, fun _ => hpiece j hj |>.symm, fun i hi => hexp i hi,
      fun i hij hreq hacc => ?_⟩
    by_cases hiH : i ∈ H
    · rw [hp3 i hiH hreq j hj hij, honestRevealMsg, hpiece i hiH]
    · exact (hnoforge j hj i hiH hreq hacc).symm
  have hsub : (Finset.univ.filter fun j => revealVote evalPt t d D H out rev j = true) ⊆ Hᶜ := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine Finset.mem_compl.mpr fun hjH => ?_
    simp only [revealVote, hjH, ↓reduceIte, hhonest j hjH] at hj
    exact Bool.false_ne_true hj
  have hle : (Finset.univ.filter fun j => revealVote evalPt t d D H out rev j = true).card ≤ t :=
    (Finset.card_le_card hsub).trans hcorrupt
  simp only [Disqualified]
  omega

/-! ### 5. Checked finite witnesses -/

/-- Non-vacuity witness over `ℚ` at `n = 3`, `t = 1`, `k = 2`, `H = {0, 1}`, evaluation points
`1, 2, 3`, and polynomial `f(X) = 5 + 2 X` (secret `5`):
1. a corrupt dealer committed to `(7, 9)` on `H` is disqualified when broadcasting `2 X`;
2. an honest dealer broadcasting `5 + 2 X` is not disqualified even when the corrupt party votes
   against it and sends a wrong piece;
3. `H`'s committed pieces define secret `5`, and every Phase 3 opening avoiding disqualification
   must broadcast `f`. -/
private example :
    let evalPt : Fin 3 → ℚ := fun i => (i.val + 1 : ℚ)
    let H : Finset (Fin 3) := {0, 1}
    let f : Polynomial ℚ := Polynomial.C 5 + Polynomial.C 2 * Polynomial.X
    let fBad : Polynomial ℚ := Polynomial.C 2 * Polynomial.X
    let goodChecks : Fin 3 → Fin 3 → Fin 4 → CheckVec ℚ :=
      fun i _ _ => ⟨0, f.eval (evalPt i)⟩
    let dGood : DealerStrategy ℚ 3 2 :=
      ⟨fun i => f.eval (evalPt i), fun _ _ _ => 0, goodChecks, fun _ _ _ => .approve⟩
    let out : Phase2Outcome ℚ 3 := ⟨fun _ => false, fun _ => none⟩
    let D₀ : Challenges 3 2 := fun _ => ⟨{0, 1}, by decide⟩
    let revBad : RevealInput ℚ 3 2 :=
      ⟨fBad, fun i j => honestRevealMsg dGood D₀ i j, fun _ => false⟩
    let revHonest : RevealInput ℚ 3 2 :=
      ⟨f, fun i j =>
        if i = 2 then ⟨99, fun _ => 0, none⟩ else honestRevealMsg dGood D₀ i j,
        fun _ => true⟩
    Disqualified evalPt 1 dGood D₀ H out revBad ∧
      ¬ Disqualified evalPt 1 dGood D₀ H out revHonest ∧
      DefinesSecret evalPt 1 H (committedPieceVal dGood out) 5 ∧
      ∀ rev, HonestPhase3 dGood D₀ H out rev → ¬ Disqualified evalPt 1 dGood D₀ H out rev →
        rev.poly = f := by
  intro evalPt H f fBad goodChecks dGood out D₀ revBad revHonest
  have hcorrupt : Hᶜ.card ≤ 1 := by decide
  have hinj : Set.InjOn evalPt H := fun a _ b _ hab =>
    Fin.ext (Nat.cast_injective (add_right_cancel hab))
  have hfdeg : f.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact Polynomial.natDegree_mul_le.trans (by simp)
  have hp3Honest : HonestPhase3 dGood D₀ H out revHonest := by
    intro i hi _ j _ _
    have hi2 : i ≠ 2 := fun h => absurd (h ▸ hi) (by decide)
    simp [revHonest, hi2]
  have hndHonest : ¬ Disqualified evalPt 1 dGood D₀ H out revHonest := by
    refine honestDealer_not_disqualified_of_noForge hcorrupt hfdeg (fun _ _ => rfl)
      (fun _ h => by simp [out] at h) hp3Honest ?_
    intro j _ i hiH _ hacc
    have hi2 : i = 2 := by
      fin_cases i
      · exact absurd (by decide : (0 : Fin 3) ∈ H) hiH
      · exact absurd (by decide : (1 : Fin 3) ∈ H) hiH
      · rfl
    subst hi2
    rcases hacc with ⟨r, _, hrv⟩
    simp only [revHonest, ↓reduceIte, dGood, goodChecks, CheckVec.Verify, f, evalPt,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Fin.val_two] at hrv
    have h99 : ((99 : ℕ) : ℚ) = ((11 : ℕ) : ℚ) := by
      push_cast at hrv ⊢
      linear_combination hrv
    exact absurd (Nat.cast_injective h99) (by decide)
  refine ⟨?_, hndHonest, ?_, fun rev hp3 hnd => ?_⟩
  · refine disqualified_of_all_honest_vote (by decide : 1 + 1 ≤ H.card) fun j _ => ?_
    simp only [honestVote, decide_eq_true_eq]
    refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    simp [revBad, fBad, dGood, f]
  · refine (definesSecret_iff_exists_poly evalPt 1 H (committedPieceVal dGood out) 5).mpr
      ⟨by decide, hinj, f, hfdeg, by simp [f], fun i _ => by simp [committedPieceVal,
        committedPiece, out, dGood]⟩
  · have hcons : PrivateVerificationConsistent dGood D₀ H :=
      fun _ _ _ _ _ _ => ⟨2, by decide, by simp [dGood, goodChecks, CheckVec.Verify]⟩
    have hp2 : HonestPhase2 dGood D₀ H out :=
      fun _ _ _ _ _ _ _ _ => by simp [dGood, goodChecks, CheckVec.Verify]
    exact not_disqualified_unique_poly (by decide) hinj hcons hp2 hp3 hp3Honest hnd hndHonest

/-- Non-vacuity witness for `toOuterMeasure_corruptDealer_cheat_le` at `n = 3`, `t = 1`, `k = 2`,
`H = {0, 1}`: with half-consistent check vectors, the cheating event is satisfiable at challenge
`D₀ = {0, 1}` (the corrupt dealer opens to `1 - X`, revealing secret `1` while `H` defines `0`,
and avoids disqualification because party `0` rejects party `1`'s piece and only party `1` votes),
while `toOuterMeasure_corruptDealer_cheat_le` bounds the cheating probability by `2 / 6 < 1`. -/
private example :
    let evalPt : Fin 3 → ℚ := fun i => (i.val + 1 : ℚ)
    let H : Finset (Fin 3) := {0, 1}
    let halfChecks : Fin 3 → Fin 3 → Fin 4 → CheckVec ℚ :=
      fun _ _ r => ⟨0, if r.val < 2 then 0 else 1⟩
    let dHalf : DealerStrategy ℚ 3 2 :=
      ⟨fun _ => 0, fun _ _ _ => 0, halfChecks, fun _ _ _ => .approve⟩
    let outHalf (D : Challenges 3 2) : Phase2Outcome ℚ 3 :=
      ⟨fun i => decide (∃ j ∈ H, i ≠ j ∧
          ¬ (dHalf.reply D i j).IntSatisfied ⟨dHalf.piece i, dHalf.masks i j⟩
            (dHalf.checks i j) (D (i, j)).val),
        fun _ => some 0⟩
    let D₀ : Challenges 3 2 := fun _ => ⟨{0, 1}, by decide⟩
    let fCheat : Polynomial ℚ := Polynomial.C 1 - Polynomial.X
    let revCheat : RevealInput ℚ 3 2 :=
      ⟨fCheat, fun i j => honestRevealMsg dHalf D₀ i j, fun _ => false⟩
    (HonestPhase3 dHalf D₀ H (outHalf D₀) revCheat ∧
      ¬ Disqualified evalPt 1 dHalf D₀ H (outHalf D₀) revCheat ∧
      ¬ DefinesSecret evalPt 1 H (committedPieceVal dHalf (outHalf D₀)) (revCheat.poly.eval 0)) ∧
      (PMF.uniformOfFintype (Challenges 3 2)).toOuterMeasure
          {D | ∃ rev : RevealInput ℚ 3 2, HonestPhase3 dHalf D H (outHalf D) rev ∧
            ¬ Disqualified evalPt 1 dHalf D H (outHalf D) rev ∧
            ¬ DefinesSecret evalPt 1 H (committedPieceVal dHalf (outHalf D)) (rev.poly.eval 0)} ≤
        (2 : ℝ≥0∞) * (6 : ℝ≥0∞)⁻¹ ∧
      (2 : ℝ≥0∞) * (6 : ℝ≥0∞)⁻¹ < 1 := by
  intro evalPt H halfChecks dHalf outHalf D₀ fCheat revCheat
  have hinj : Set.InjOn evalPt H := fun a _ b _ hab =>
    Fin.ext (Nat.cast_injective (add_right_cancel hab))
  have hreq₀ : ∀ i : Fin 3, (outHalf D₀).requested i = false := by
    intro i
    simp only [outHalf, decide_eq_false_iff_not, not_exists, not_and, not_not]
    intro j _ _ r hr
    have hr2 : r.val < 2 := by
      fin_cases r
      · decide
      · decide
      · exact absurd hr (by decide)
      · exact absurd hr (by decide)
    simp [dHalf, halfChecks, CheckVec.Verify, hr2]
  refine ⟨⟨fun _ _ _ _ _ _ => rfl, ?_, ?_⟩, ?_, ?_⟩
  · have hv0 : honestVote evalPt 1 dHalf D₀ (outHalf D₀) revCheat 0 = false := by
      simp only [honestVote, decide_eq_false_iff_not, not_or, not_lt, not_and, not_exists, not_not]
      refine ⟨?_, fun _ => by simp [revCheat, fCheat, evalPt, dHalf],
        fun i hi => absurd (hreq₀ i ▸ hi) Bool.false_ne_true, fun i _ _ hacc => ?_⟩
      · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
      · rcases hacc with ⟨r, hrD, hrv⟩
        have hrge : ¬ r.val < 2 := by
          fin_cases r
          · exact absurd (by decide : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4))) hrD
          · exact absurd (by decide : (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4))) hrD
          · decide
          · decide
        simp [revCheat, honestRevealMsg, dHalf, halfChecks, CheckVec.Verify, hrge] at hrv
    have hsub : (Finset.univ.filter fun j =>
        revealVote evalPt 1 dHalf D₀ H (outHalf D₀) revCheat j = true) ⊆ {1} := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      fin_cases j
      · simp [revealVote, H, hv0] at hj
      · simp
      · simp [revealVote, H, revCheat] at hj
    have hle := Finset.card_le_card hsub
    simp only [Disqualified, Finset.card_singleton] at hle ⊢
    omega
  · intro hdef
    have hdef0 : DefinesSecret evalPt 1 H (committedPieceVal dHalf (outHalf D₀)) 0 :=
      (definesSecret_iff_exists_poly evalPt 1 H _ 0).mpr
        ⟨by decide, hinj, 0, by simp, by simp,
          fun i _ => by simp [committedPieceVal, committedPiece, hreq₀ i, dHalf]⟩
    have h10 := definesSecret_unique hdef hdef0
    simp [revCheat, fCheat] at h10
  · have hp2 : ∀ D, HonestPhase2 dHalf D H (outHalf D) := by
      intro D i _ hreq j hj hij
      by_contra hnot
      simp only [outHalf, decide_eq_false_iff_not, not_exists, not_and, not_not] at hreq
      exact hnot (hreq j hj hij)
    simpa [H, show (2 * 2).choose 2 = 6 by decide] using
      toOuterMeasure_corruptDealer_cheat_le evalPt dHalf H outHalf (by decide) hinj hp2
  · rw [← div_eq_mul_inv, ENNReal.div_lt_iff (Or.inl (by simp)) (Or.inl (by simp)), one_mul]
    exact_mod_cast (by decide : 2 < 6)

end Cslib.Crypto.Protocols.MPC.WeakSecretSharing
