/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Feldman
public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel
public import CslibFrontier.Crypto.Protocols.UC.Functionality.VSS
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith

/-!
# Feldman Verifiable Secret Sharing in the `(fsmt, fbc)`-Hybrid UC Model

This module formalizes the `n`-party Feldman verifiable secret sharing (VSS) protocol over a
subroutine `(fsmt, fbc)` hybrid network `fvssNet` in this library's call-bounded, statistical,
static-corruption, pull-based UC execution model (`#6043`, `#8377`;
`CslibFrontier/Crypto/Protocols/UC/Execution.lean`, after `[Canetti2020]`):

1. **Minimal bitstring share codecs (`ShareCodec`, `shareDom`):** lightweight `Option`-decoder
   `F ↔ List Bool` interface producing `fsmt`'s `dom : ℕ → List Bool → Bool` validity predicate.
2. **Hybrid subroutine `fvssNet`:** bundles the commitment broadcast (`commitBcast : fbc`), `n`
   private dealer-to-party share channels (`shareChan : Fin n → fsmt`), `n` complaint broadcasts
   (`complainBcast : Fin n → fbc`), dealer resolution broadcast (`resolveBcast : fbc`), and `n`
   share-opening broadcasts (`openBcast : Fin n → fbc`).
3. **Feldman VSS protocol (`vssHybrid`, `vssProtocol := compose vssHybrid fvssNet.toProtocol`):**
   implements deal, verification/complaint, resolution, deal finalization, opening, and threshold
   reconstruction (adapting Feldman's 1987 scheme as formalized in `[BonehShoup2023]`, Lemma 22.1,
   Corollary 22.2, and Section 22.5.2), with constant call budgets `Polynomial.C (n + 2)` for
   `vssHybrid` and `Polynomial.C (n + 3)` for `vssProtocol`.
4. **Pure single-step counterparts and closed-evaluation equations (`closeEval_real_*`):** reduces
   single activations of `corruptRouter C (vssProtocol ...)` on party inputs, adversary-routed
   party inputs, scheduling queries, and direct `fvssNet` queries to pure transitions (and the
   dealer's randomness draw).

## Scope and model

Because Feldman's commitment vector publishes `C_0 = s • g`, UC emulation targets `fvssCommitted`
(not `fvssHiding`). Call budgets count oracle queries and coin samples only; local arithmetic and
message sizes are unbounded. Reachability invariants, honest completeness, and UC simulation and
realization against `fvssCommitted` are left to follow-up modules (`#8377`).

## Model and protocol-variant choices vs. Feldman (1987) and `[BonehShoup2023]`

* **No rounds or time-outs:** adversary-scheduled pull-based steps (`VSSHybridNetQ`) drive
  execution without synchronous round clocks, so a withheld share stalls `stepPartyCheck` rather
  than triggering an automatic complaint.
* **Adversary-scheduled steps and monolithic state:** `vssHybrid` stores all parties' local state
  in `VSSHybridState` (because `UC.HybridProtocol` provides a single machine); per-party state
  locality holds by inspection of `stepPartyCheck`, `stepFinishDeal`, `stepOpen`, and
  `stepFinishOpen`.
* **Silent corrupt complaints and commit-abort:** a corrupted complaint outcome `delivered none`
  is ignored (`compl j = none`, so `hasComplaint` is `false`), whereas corrupting `commitBcast` with
  `delivered none` causes honest parties to abort before complaints are polled.
* **Dealer self-channel:** the dealer sends its own share through `shareChan dealer` uniformly
  across `List.finRange n`.
* **Explicit `flushShare` re-activation:** `handleStepDealer` invokes `flushSharesProg`
  (`VSSSubIn.flushShare`) solely to make `fsmt` channels live if the adversary arms a channel after
  the initial send.
* **Lightweight `Option`-decoder codec (`ShareCodec`):** unlike `UC.WordCodec`,
  `Turing.MultiTapeTM.Decoder`, and `Turing.MultiTapeTM.encZMod` (which live in the polytime/TM
  layer), `ShareCodec` avoids pulling TM complexity dependencies into this statistical module and
  directly supplies `fsmt`'s `dom : ℕ → List Bool → Bool` predicate `(codec.dec w).isSome`.
* **Deferred preconditions for `#8377` follow-ups:** honest-dealer completeness and UC realization
  are expected to need `C.card ≤ params.threshold`, `g ≠ 0` (so `[BonehShoup2023]` Lemma 22.1 /
  Feldman verification binds shares), and at least `params.threshold + 1` honest verified shares;
  those invariants and realization theorems are left to `#8377` follow-up modules.

## Main definitions

* `Cslib.Crypto.Protocols.UC.UCVSS.ShareCodec`,
  `Cslib.Crypto.Protocols.UC.UCVSS.shareDom`: lightweight `Option`-decoder codec and `fsmt` domain.
* `Cslib.Crypto.Protocols.UC.UCVSS.VSSSubIn`, `Cslib.Crypto.Protocols.UC.UCVSS.VSSSubOut`,
  `Cslib.Crypto.Protocols.UC.UCVSS.VSSNetBackQ`, `Cslib.Crypto.Protocols.UC.UCVSS.VSSNetBackR`,
  `Cslib.Crypto.Protocols.UC.UCVSS.VSSNetState`,
  `Cslib.Crypto.Protocols.UC.UCVSS.VSSNetState.init`,
  `Cslib.Crypto.Protocols.UC.UCVSS.VSSNetState.onInput`,
  `Cslib.Crypto.Protocols.UC.UCVSS.VSSNetState.onBackdoor`,
  `Cslib.Crypto.Protocols.UC.UCVSS.VSSNetState.stepRouted`,
  `Cslib.Crypto.Protocols.UC.UCVSS.fvssNet`: the `(fsmt, fbc)` hybrid subroutine functionality.
* `Cslib.Crypto.Protocols.UC.UCVSS.VSSHybridNetQ`, `Cslib.Crypto.Protocols.UC.UCVSS.VSSHybridNetR`,
  `Cslib.Crypto.Protocols.UC.UCVSS.VSSFullNetQ`, `Cslib.Crypto.Protocols.UC.UCVSS.VSSFullNetR`,
  `Cslib.Crypto.Protocols.UC.UCVSS.VSSHybridState`,
  `Cslib.Crypto.Protocols.UC.UCVSS.VSSHybridState.partyView`,
  `Cslib.Crypto.Protocols.UC.UCVSS.hasComplaint`, `Cslib.Crypto.Protocols.UC.UCVSS.validResMap`,
  `Cslib.Crypto.Protocols.UC.UCVSS.reconstructFromOpens`,
  `Cslib.Crypto.Protocols.UC.UCVSS.finishDealOfReplies`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vssHybridHandle`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vssHybrid`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vssProtocol`: Feldman hybrid protocol and composed protocol.
* `Cslib.Crypto.Protocols.UC.UCVSS.sendSharesNet`,
  `Cslib.Crypto.Protocols.UC.UCVSS.flushSharesNet`,
  `Cslib.Crypto.Protocols.UC.UCVSS.stepDealerWithRand`,
  `Cslib.Crypto.Protocols.UC.UCVSS.stepPartyCheckPure`,
  `Cslib.Crypto.Protocols.UC.UCVSS.pollComplainMap`,
  `Cslib.Crypto.Protocols.UC.UCVSS.stepDealerResolvePure`,
  `Cslib.Crypto.Protocols.UC.UCVSS.stepFinishDealPure`,
  `Cslib.Crypto.Protocols.UC.UCVSS.stepOpenPure`, `Cslib.Crypto.Protocols.UC.UCVSS.pollOpenMap`,
  `Cslib.Crypto.Protocols.UC.UCVSS.stepFinishOpenPure`: pure single-step counterparts.

## Main results

* `Cslib.Crypto.Protocols.UC.UCVSS.fvssNet_polyBounded`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vssHybrid_polyBounded`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vssProtocol_polyBounded`: constant polynomial call budgets
  (`0`, `C (n + 2)`, `C (n + 3)`).
* `Cslib.Crypto.Protocols.UC.UCVSS.closeEval_real_party`,
  `Cslib.Crypto.Protocols.UC.UCVSS.closeEval_real_routed_party`,
  `Cslib.Crypto.Protocols.UC.UCVSS.closeEval_real_stepDealer`,
  `Cslib.Crypto.Protocols.UC.UCVSS.closeEval_real_stepPartyCheck`,
  `Cslib.Crypto.Protocols.UC.UCVSS.closeEval_real_stepDealerResolve`,
  `Cslib.Crypto.Protocols.UC.UCVSS.closeEval_real_stepFinishDeal`,
  `Cslib.Crypto.Protocols.UC.UCVSS.closeEval_real_stepOpen`,
  `Cslib.Crypto.Protocols.UC.UCVSS.closeEval_real_stepFinishOpen`,
  `Cslib.Crypto.Protocols.UC.UCVSS.closeEval_real_subNet`: closed single-step evaluation laws.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Lemma 22.1, Corollary 22.2 (pp. 928–929) and Section 22.5.2
  (pp. 977–978).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC framework and hybrid
  composition.
-/

public section

namespace Cslib.Crypto.Protocols.UC.UCVSS

open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.SecretSharing

/-! ### Minimal bitstring share codec for `fsmt` -/

/-- Lightweight `Option`-decoder bitstring codec between field shares `F` and `List Bool` for
`fsmt`. Kept minimal (avoiding `UC.WordCodec`, `Turing.MultiTapeTM.Decoder`, and
`Turing.MultiTapeTM.encZMod` polytime/TM dependencies in this call-bounded statistical module) so
`shareDom` supplies `fsmt`'s boolean word-validity domain directly via `(codec.dec w).isSome`. -/
structure ShareCodec (F : Type) : Type where
  /-- Encode a field element into a valid channel word. -/
  enc : F → List Bool
  /-- Decode a channel word, returning `none` if malformed. -/
  dec : List Bool → Option F
  /-- Decoding reverses encoding on every field element. -/
  dec_enc : ∀ x : F, dec (enc x) = some x

/-- Channel validity domain for `fsmt`: admits exactly words recognized by `codec.dec`. -/
@[expose] def shareDom {F : Type} (codec : ShareCodec F) (_κ : ℕ) (w : List Bool) : Bool :=
  (codec.dec w).isSome

/-! ### `(fsmt, fbc)` hybrid subroutine functionality `fvssNet` -/

/-- Party-port inputs to the `(fsmt, fbc)` subroutine network `fvssNet`. -/
inductive VSSSubIn (n : ℕ) (F G : Type) (t : ℕ) : Type
  | sendCommit (C : Fin (t + 1) → G)
  | pollCommit
  | sendShare (j : Fin n) (w : List Bool)
  | flushShare (j : Fin n)
  | recvShare
  | sendComplain (b : Bool)
  | pollComplain (j : Fin n)
  | sendResolve (m : Fin n → Option F)
  | pollResolve
  | sendOpen (s : F)
  | pollOpen (j : Fin n)

/-- Party-port outputs of `fvssNet`. -/
inductive VSSSubOut (n : ℕ) (F G : Type) (t : ℕ) : Type
  | commitOut (out : BroadcastOutput (Fin (t + 1) → G))
  | shareOut (w : List Bool)
  | complainOut (out : BroadcastOutput Bool)
  | resolveOut (out : BroadcastOutput (Fin n → Option F))
  | openOut (out : BroadcastOutput F)

/-- Network backdoor queries of `fvssNet`, forwarding to each underlying `fbc` and `fsmt` box. -/
inductive VSSNetBackQ (n : ℕ) (F G : Type) (t : ℕ) : Type
  | commitB (q : BroadcastBackQ n (Fin (t + 1) → G))
  | shareB (j : Fin n) (q : SmtBackdoor)
  | complainB (j : Fin n) (q : BroadcastBackQ n Bool)
  | resolveB (q : BroadcastBackQ n (Fin n → Option F))
  | openB (j : Fin n) (q : BroadcastBackQ n F)

/-- Network backdoor replies of `fvssNet`. -/
inductive VSSNetBackR (n : ℕ) (F G : Type) (t : ℕ) : Type
  | commitR (r : BroadcastBackR n (Fin (t + 1) → G))
  | shareR (r : SmtStatus)
  | complainR (r : BroadcastBackR n Bool)
  | resolveR (r : BroadcastBackR n (Fin n → Option F))
  | openR (r : BroadcastBackR n F)

/-- Combined state of the `(fsmt, fbc)` subroutine network `fvssNet`. -/
structure VSSNetState (n : ℕ) (F G : Type) (t : ℕ) : Type where
  /-- Dealer's Feldman commitment broadcast channel. -/
  commitBcast : BroadcastState n (Fin (t + 1) → G)
  /-- Private `fsmt` channels from `dealer` to each party `j`. -/
  shareChan : Fin n → SmtState
  /-- Per-party share complaint broadcast channels (`false` = ok, `true` = bad share). -/
  complainBcast : Fin n → BroadcastState n Bool
  /-- Dealer's complaint-resolution broadcast channel. -/
  resolveBcast : BroadcastState n (Fin n → Option F)
  /-- Per-party share-opening broadcast channels for reconstruction. -/
  openBcast : Fin n → BroadcastState n F

/-- Initial state of `fvssNet` at security parameter `κ` and static corruption set `C`. -/
@[expose] def VSSNetState.init (n : ℕ) (dealer : Fin n) (F G : Type) (t κ : ℕ)
    (C : Finset (Fin n)) : VSSNetState n F G t where
  commitBcast := { senderCorrupt := decide (dealer ∈ C) }
  shareChan _ := { secParam := κ }
  complainBcast j := { senderCorrupt := decide (j ∈ C) }
  resolveBcast := { senderCorrupt := decide (dealer ∈ C) }
  openBcast j := { senderCorrupt := decide (j ∈ C) }

/-- Party-port transition of `fvssNet`. -/
@[expose] def VSSNetState.onInput {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (i : Fin n) (x : VSSSubIn n F G t) (s : VSSNetState n F G t) :
    Option (VSSSubOut n F G t) × VSSNetState n F G t :=
  match x with
  | .sendCommit C_vec =>
    let res := s.commitBcast.onInput dealer i (.broadcast C_vec)
    (res.1.map .commitOut, { s with commitBcast := res.2 })
  | .pollCommit =>
    let res := s.commitBcast.onInput dealer i .poll
    (res.1.map .commitOut, s)
  | .sendShare j w =>
    if i = dealer then
      let res := SmtState.input (shareDom codec) 0 (.send w) (s.shareChan j)
      (none, { s with shareChan := Function.update s.shareChan j res.2 })
    else (none, s)
  | .flushShare j =>
    if i = dealer then
      let res := SmtState.input (shareDom codec) 0 .recv (s.shareChan j)
      (none, { s with shareChan := Function.update s.shareChan j res.2 })
    else (none, s)
  | .recvShare =>
    let res := SmtState.input (shareDom codec) 1 .recv (s.shareChan i)
    (res.1.map .shareOut, { s with shareChan := Function.update s.shareChan i res.2 })
  | .sendComplain b =>
    let res := (s.complainBcast i).onInput i i (.broadcast b)
    (res.1.map .complainOut,
      { s with complainBcast := Function.update s.complainBcast i res.2 })
  | .pollComplain j =>
    let res := (s.complainBcast j).onInput j i .poll
    (res.1.map .complainOut, s)
  | .sendResolve m =>
    let res := s.resolveBcast.onInput dealer i (.broadcast m)
    (res.1.map .resolveOut, { s with resolveBcast := res.2 })
  | .pollResolve =>
    let res := s.resolveBcast.onInput dealer i .poll
    (res.1.map .resolveOut, s)
  | .sendOpen v =>
    let res := (s.openBcast i).onInput i i (.broadcast v)
    (res.1.map .openOut, { s with openBcast := Function.update s.openBcast i res.2 })
  | .pollOpen j =>
    let res := (s.openBcast j).onInput j i .poll
    (res.1.map .openOut, s)

/-- Backdoor transition of `fvssNet`. -/
@[expose] def VSSNetState.onBackdoor {n : ℕ} {F G : Type} {t : ℕ} (q : VSSNetBackQ n F G t)
    (s : VSSNetState n F G t) : VSSNetBackR n F G t × VSSNetState n F G t :=
  match q with
  | .commitB bq =>
    let res := s.commitBcast.onBackdoor bq
    (.commitR res.1, { s with commitBcast := res.2 })
  | .shareB j sq =>
    let res := SmtState.backdoor sq (s.shareChan j)
    (.shareR res.1, { s with shareChan := Function.update s.shareChan j res.2 })
  | .complainB j bq =>
    let res := (s.complainBcast j).onBackdoor bq
    (.complainR res.1, { s with complainBcast := Function.update s.complainBcast j res.2 })
  | .resolveB bq =>
    let res := s.resolveBcast.onBackdoor bq
    (.resolveR res.1, { s with resolveBcast := res.2 })
  | .openB j bq =>
    let res := (s.openBcast j).onBackdoor bq
    (.openR res.1, { s with openBcast := Function.update s.openBcast j res.2 })

/-- Combined `(fsmt, fbc)` hybrid subroutine functionality for Feldman VSS. -/
@[expose] def fvssNet (n : ℕ) (dealer : Fin n) (F G : Type) (t : ℕ) (codec : ShareCodec F) :
    IdealFunctionality n (VSSSubIn n F G t) (VSSSubOut n F G t)
      (VSSNetBackQ n F G t) (VSSNetBackR n F G t) where
  State := VSSNetState n F G t
  init κ C := pure (VSSNetState.init n dealer F G t κ C)
  onInput i x s := pure (s.onInput dealer codec i x)
  onBackdoor q s := pure (s.onBackdoor q)

/-! ### Feldman VSS hybrid protocol `vssHybrid` and `vssProtocol` -/

/-- Network scheduling queries of `vssHybrid`. -/
inductive VSSHybridNetQ (n : ℕ) : Type
  | stepDealer
  | stepPartyCheck (i : Fin n)
  | stepDealerResolve
  | stepFinishDeal (i : Fin n)
  | stepOpen (i : Fin n)
  | stepFinishOpen (i : Fin n)
  deriving DecidableEq, Repr

/-- Network acknowledgement reply of `vssHybrid`. -/
inductive VSSHybridNetR : Type
  | ack
  deriving DecidableEq, Repr

/-- Full network query type of `vssProtocol`. -/
abbrev VSSFullNetQ (n : ℕ) (F G : Type) (t : ℕ) : Type :=
  VSSHybridNetQ n ⊕ RoutedNetQ n (VSSSubIn n F G t) (VSSNetBackQ n F G t)

/-- Full network reply type of `vssProtocol`. -/
abbrev VSSFullNetR (n : ℕ) (F G : Type) (t : ℕ) : Type :=
  VSSHybridNetR ⊕ RoutedNetR (VSSSubOut n F G t) (VSSNetBackR n F G t)

/-- Local state of all honest parties in `vssHybrid`. -/
structure VSSHybridState (n : ℕ) (F G : Type) [Field F] (params : Shamir.Params F (Fin n)) :
    Type where
  /-- Dealer's write-once secret input. -/
  dealerInput : Option F := none
  /-- Lazily sampled Shamir randomness when the honest dealer sends shares. -/
  dealerRand : Option (Shamir.Randomness params) := none
  /-- Whether the honest dealer has broadcast its commitment and sent initial shares. -/
  dealerSent : Bool := false
  /-- Whether the honest dealer has broadcast complaint-resolution shares. -/
  dealerResolved : Bool := false
  /-- Whether party `i` has verified/complained on its initial share. -/
  checked : Fin n → Bool := fun _ => false
  /-- Party `i`'s current verified share (updated upon resolution if complained). -/
  partyShare : Fin n → Option F := fun _ => none
  /-- Party `i`'s deal output (`some true` = `.dealt`, `some false` = `.aborted`). -/
  dealOut : Fin n → Option Bool := fun _ => none
  /-- Agreed commitment vector stored upon `.dealt`. -/
  dealCommit : Fin n → Option (Fin (params.threshold + 1) → G) := fun _ => none
  /-- Whether party `i` has requested secret reconstruction. -/
  openReq : Fin n → Bool := fun _ => false
  /-- Whether party `i` has broadcast its opening share. -/
  openSent : Fin n → Bool := fun _ => false
  /-- Party `i`'s reconstructed secret. -/
  openOut : Fin n → Option F := fun _ => none

/-- Party `i`'s output view when polling `vssHybrid`. -/
@[expose] def VSSHybridState.partyView {n : ℕ} {F G : Type} [Field F]
    {params : Shamir.Params F (Fin n)} (i : Fin n) (st : VSSHybridState n F G params) :
    Option (VSSOutput F) :=
  match st.openOut i with
  | some v => some (.reconstructed v)
  | none =>
    match st.dealOut i with
    | some true => some .dealt
    | some false => some .aborted
    | none => none

/-- Whether any party filed a share complaint (`some true`). -/
@[expose] def hasComplaint {n : ℕ} (compl : Fin n → Option Bool) : Bool :=
  (List.finRange n).any fun j => compl j == some true

/-- Check that every complaining party `j` receives a Feldman-verified share in `res`. -/
@[expose] def validResMap {n : ℕ} {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (C_vec : Fin (params.threshold + 1) → G) (compl : Fin n → Option Bool)
    (res : Fin n → Option F) : Bool :=
  (List.finRange n).all fun j =>
    if compl j == some true then
      match res j with
      | some σ => decide (Shamir.Feldman.verifyShare params g C_vec j σ)
      | none => false
    else true

/-- Lift a single party-port query on `fvssNet` into `ProbOracleComp`. -/
private def vssQuery {n : ℕ} {F G : Type} {t : ℕ} (q : Fin n × VSSSubIn n F G t) :
    ProbOracleComp (partySpec n (VSSSubIn n F G t) (VSSSubOut n F G t))
      (Option (VSSSubOut n F G t)) :=
  ProbOracleComp.query (spec := partySpec n (VSSSubIn n F G t) (VSSSubOut n F G t)) q

/-- Send encoded shares `σ j` for `j ∈ ps` over `shareChan j`. -/
private def sendSharesProg {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n) (codec : ShareCodec F)
    (σ : Fin n → F) (ps : List (Fin n)) :
    ProbOracleComp (partySpec n (VSSSubIn n F G t) (VSSSubOut n F G t)) Unit :=
  (fun _ => ()) <$> ps.mapM fun j => vssQuery (dealer, .sendShare j (codec.enc (σ j)))

/-- Re-activate sender side of `shareChan j` for `j ∈ ps` to make late-armed channels live. -/
private def flushSharesProg {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n) (ps : List (Fin n)) :
    ProbOracleComp (partySpec n (VSSSubIn n F G t) (VSSSubOut n F G t)) Unit :=
  (fun _ => ()) <$> ps.mapM fun j => vssQuery (dealer, .flushShare j)

/-- Pure assembly of complaint-poll replies `rs` paired with the polled party list `ps`. -/
private def collectComplainReplies {n : ℕ} {F G : Type} {t : ℕ}
    (ps : List (Fin n)) (rs : List (Option (VSSSubOut n F G t))) :
    Option (Fin n → Option Bool) :=
  match ps, rs with
  | [], _ => some fun _ => none
  | j :: rest, r :: rs' =>
    (collectComplainReplies rest rs').bind fun f =>
      match r with
      | some (.complainOut (.delivered b?)) => some (Function.update f j b?)
      | _ => none
  | _ :: _, [] => none

/-- Poll `complainBcast j` for every `j ∈ ps`; returns `some compl` iff all delivered. -/
private def pollComplainAllProg {n : ℕ} {F G : Type} {t : ℕ} (i : Fin n) (ps : List (Fin n)) :
    ProbOracleComp (partySpec n (VSSSubIn n F G t) (VSSSubOut n F G t))
      (Option (Fin n → Option Bool)) :=
  collectComplainReplies ps <$> ps.mapM fun j => vssQuery (i, .pollComplain j)

/-- Pure assembly of share-open replies `rs` paired with the polled party list `ps`. -/
private def collectOpenReplies {n : ℕ} {F G : Type} {t : ℕ}
    (ps : List (Fin n)) (rs : List (Option (VSSSubOut n F G t))) : Fin n → Option F :=
  match ps, rs with
  | [], _ => fun _ => none
  | j :: rest, r :: rs' =>
    let f := collectOpenReplies rest rs'
    match r with
    | some (.openOut (.delivered (some v))) => Function.update f j (some v)
    | _ => Function.update f j none
  | _ :: _, [] => fun _ => none

/-- Poll `openBcast j` for every `j ∈ ps`, collecting delivered shares. -/
private def pollOpenSharesProg {n : ℕ} {F G : Type} {t : ℕ} (i : Fin n) (ps : List (Fin n)) :
    ProbOracleComp (partySpec n (VSSSubIn n F G t) (VSSSubOut n F G t)) (Fin n → Option F) :=
  collectOpenReplies ps <$> ps.mapM fun j => vssQuery (i, .pollOpen j)

/-- Filter `shares` to Feldman-verified shares against `C_vec` and reconstruct if `|J| ≥ t + 1`. -/
@[expose] noncomputable def reconstructFromOpens {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (C_vec : Fin (params.threshold + 1) → G) (shares : Fin n → Option F) : Option F :=
  let ver : Fin n → Option F := fun j =>
    match shares j with
    | some σ => if Shamir.Feldman.verifyShare params g C_vec j σ then some σ else none
    | none => none
  let J : Finset (Fin n) := Finset.univ.filter fun j => (ver j).isSome
  if params.threshold + 1 ≤ J.card then
    some (Shamir.reconstruct params J fun j => (ver j.val).getD 0)
  else none

/-- Hybrid step for `stepPartyCheck i` given commit/share replies. On `fsmt`-filtered shares
(`shareDom codec`) `codec.dec w = none` is unreachable; handled uniformly by complaining. -/
private def partyCheckStep {n : ℕ} {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F) (i : Fin n)
    (st : VSSHybridState n F G params)
    (rc? rs? : Option (VSSSubOut n F G params.threshold)) :
    ProbOracleComp (partySpec n (VSSSubIn n F G params.threshold)
      (VSSSubOut n F G params.threshold)) (VSSHybridNetR × VSSHybridState n F G params) :=
  match rc?, rs? with
  | some (.commitOut (.delivered (some C_vec))), some (.shareOut w) =>
    match codec.dec w with
    | some σ =>
      if Shamir.Feldman.verifyShare params g C_vec i σ then do
        let _ ← vssQuery (i, .sendComplain false)
        return (.ack,
          { st with
              checked := Function.update st.checked i true
              partyShare := Function.update st.partyShare i (some σ) })
      else do
        let _ ← vssQuery (i, .sendComplain true)
        return (.ack, { st with checked := Function.update st.checked i true })
    | none => do
      let _ ← vssQuery (i, .sendComplain true)
      return (.ack, { st with checked := Function.update st.checked i true })
  | _, _ => pure (.ack, st)

/-- Pure state update for `stepFinishDeal i` once commit/complaints/resolution are polled. -/
@[expose] def finishDealOfReplies {n : ℕ} {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G) (i : Fin n)
    (st : VSSHybridState n F G params)
    (C_vec : Fin (params.threshold + 1) → G) (compl : Fin n → Option Bool)
    (rr? : Option (VSSSubOut n F G params.threshold)) : VSSHybridState n F G params :=
  match rr? with
  | some (.resolveOut (.delivered none)) =>
    { st with dealOut := Function.update st.dealOut i (some false) }
  | some (.resolveOut (.delivered (some resMap))) =>
    if validResMap params g C_vec compl resMap then
      let share' := if compl i == some true then resMap i else st.partyShare i
      { st with
          partyShare := Function.update st.partyShare i share'
          dealOut := Function.update st.dealOut i (some true)
          dealCommit := Function.update st.dealCommit i (some C_vec) }
    else { st with dealOut := Function.update st.dealOut i (some false) }
  | _ => st

/-- Hybrid dealer step (`stepDealer`): flushes late channels or broadcasts commitment and deals
shares. -/
private noncomputable def handleStepDealer {n : ℕ} {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (C : Finset (Fin n)) (st : VSSHybridState n F G params) :
    ProbOracleComp (partySpec n (VSSSubIn n F G params.threshold)
      (VSSSubOut n F G params.threshold)) (VSSHybridNetR × VSSHybridState n F G params) :=
  if dealer ∈ C then pure (.ack, st)
  else if st.dealerSent then do
    let _ ← flushSharesProg dealer (List.finRange n)
    return (.ack, st)
  else match st.dealerInput with
    | none => pure (.ack, st)
    | some s => do
      let r ← ProbOracleComp.sample (ProbComp.uniform (Shamir.Randomness params))
      let _ ← vssQuery (dealer, .sendCommit (Shamir.Feldman.commit params g r s))
      let _ ← sendSharesProg dealer codec (Shamir.share params r s) (List.finRange n)
      return (.ack, { st with dealerRand := some r, dealerSent := true })

/-- Hybrid deal-finalization step (`stepFinishDeal`): polls commit, complaints, and dealer
resolution. -/
private def handleStepFinishDeal {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G) (C : Finset (Fin n))
    (i : Fin n) (st : VSSHybridState n F G params) :
    ProbOracleComp (partySpec n (VSSSubIn n F G params.threshold)
      (VSSSubOut n F G params.threshold)) (VSSHybridNetR × VSSHybridState n F G params) :=
  if i ∈ C || (st.dealOut i).isSome then pure (.ack, st)
  else do
    let rc? ← vssQuery (i, .pollCommit)
    match rc? with
    | some (.commitOut (.delivered none)) =>
      return (.ack, { st with dealOut := Function.update st.dealOut i (some false) })
    | some (.commitOut (.delivered (some C_vec))) =>
      let mCompl ← pollComplainAllProg i (List.finRange n)
      match mCompl with
      | none => return (.ack, st)
      | some compl =>
        if !hasComplaint compl then
          return (.ack,
            { st with
                dealOut := Function.update st.dealOut i (some true)
                dealCommit := Function.update st.dealCommit i (some C_vec) })
        else
          let rr? ← vssQuery (i, .pollResolve)
          return (.ack, finishDealOfReplies params g i st C_vec compl rr?)
    | _ => return (.ack, st)

/-- Single-activation handler of `vssHybrid` (`vssHybrid_polyBounded` and `closeEval_real_*`
provide its public budget and closed-step specification). -/
noncomputable def vssHybridHandle (n : ℕ) (dealer : Fin n) (F G : Type) [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (C : Finset (Fin n))
    (q : (Fin n × VSSInput F) ⊕ VSSHybridNetQ n) (st : VSSHybridState n F G params) :
    ProbOracleComp (partySpec n (VSSSubIn n F G params.threshold)
      (VSSSubOut n F G params.threshold))
      (protocolSpec n (VSSInput F) (VSSOutput F) (VSSHybridNetQ n) VSSHybridNetR q ×
        VSSHybridState n F G params) :=
  match q with
  | .inl (i, x) =>
    if i ∈ C then pure (none, st)
    else match x with
      | .deal s =>
        if i = dealer && st.dealerInput.isNone && !st.dealerSent then
          pure (none, { st with dealerInput := some s })
        else pure (none, st)
      | .openReq =>
        if st.dealOut i = some true then
          pure (none, { st with openReq := Function.update st.openReq i true })
        else pure (none, st)
      | .poll => pure (st.partyView i, st)
  | .inr .stepDealer => handleStepDealer dealer params g codec C st
  | .inr (.stepPartyCheck i) =>
    if i ∈ C || st.checked i then pure (.ack, st)
    else do
      let rc? ← vssQuery (i, .pollCommit)
      let rs? ← vssQuery (i, .recvShare)
      partyCheckStep params g codec i st rc? rs?
  | .inr .stepDealerResolve =>
    if dealer ∈ C || st.dealerResolved then pure (.ack, st)
    else match st.dealerInput, st.dealerRand with
      | some s, some r => do
        let mCompl ← pollComplainAllProg dealer (List.finRange n)
        match mCompl with
        | none => return (.ack, st)
        | some compl =>
          if hasComplaint compl then
            let resMap : Fin n → Option F := fun j =>
              if compl j == some true then some (Shamir.share params r s j) else none
            let _ ← vssQuery (dealer, .sendResolve resMap)
            return (.ack, { st with dealerResolved := true })
          else return (.ack, st)
      | _, _ => pure (.ack, st)
  | .inr (.stepFinishDeal i) => handleStepFinishDeal params g C i st
  | .inr (.stepOpen i) =>
    if i ∈ C || !st.openReq i || st.openSent i then pure (.ack, st)
    else if st.dealOut i = some true then
      match st.partyShare i with
      | some σ => do
        let _ ← vssQuery (i, .sendOpen σ)
        return (.ack, { st with openSent := Function.update st.openSent i true })
      | none => pure (.ack, st)
    else pure (.ack, st)
  | .inr (.stepFinishOpen i) =>
    if i ∈ C || !st.openReq i || (st.openOut i).isSome then pure (.ack, st)
    else match st.dealOut i, st.dealCommit i with
      | some true, some C_vec => do
        let shares ← pollOpenSharesProg i (List.finRange n)
        match reconstructFromOpens params g C_vec shares with
        | some v => return (.ack, { st with openOut := Function.update st.openOut i (some v) })
        | none => return (.ack, st)
      | _, _ => pure (.ack, st)

/-- Hybrid Feldman VSS protocol `vssHybrid` over `fvssNet`. On reachable states `!st.dealerSent`
in `.deal` is redundant once `dealerSent` is set only after `dealerInput = some _`. -/
@[expose] noncomputable def vssHybrid (n : ℕ) (dealer : Fin n) (F G : Type) [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) :
    HybridProtocol n (VSSInput F) (VSSOutput F) (VSSHybridNetQ n) VSSHybridNetR
      (VSSSubIn n F G params.threshold) (VSSSubOut n F G params.threshold) := fun _ C => {
  State := VSSHybridState n F G params
  init := pure {}
  handle q st := vssHybridHandle n dealer F G params g codec C q st }

/-- Composed `n`-party Feldman VSS protocol in the `(fsmt, fbc)`-hybrid model. -/
@[expose] noncomputable def vssProtocol (n : ℕ) (dealer : Fin n) (F G : Type) [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) :
    Protocol n (VSSInput F) (VSSOutput F) (VSSFullNetQ n F G params.threshold)
      (VSSFullNetR n F G params.threshold) :=
  compose (vssHybrid n dealer F G params g codec)
    (fvssNet n dealer F G params.threshold codec).toProtocol

/-! ### Call budgets -/

/-- `fvssNet` has call budget `0`. -/
theorem fvssNet_polyBounded (n : ℕ) (dealer : Fin n) (F G : Type) (t : ℕ)
    (codec : ShareCodec F) : (fvssNet n dealer F G t codec).toProtocol.PolyBounded 0 := by
  intro κ C; rw [Polynomial.eval_zero]
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | q <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem isQueryBounded_vssQuery {n : ℕ} {F G : Type} {t : ℕ}
    (q : Fin n × VSSSubIn n F G t) : OracleComp.IsQueryBounded (vssQuery q) 1 :=
  OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr q)

private theorem isQueryBounded_listMapM_vssQuery {n : ℕ} {F G : Type} {t : ℕ} {β : Type}
    (q : Fin n → Fin n × VSSSubIn n F G t) (f : List (Option (VSSSubOut n F G t)) → β)
    (ps : List (Fin n)) :
    OracleComp.IsQueryBounded (f <$> ps.mapM fun j => vssQuery (q j)) ps.length := by
  dsimp only [OracleComp.IsQueryBounded]
  rw [OracleComp.isCostBounded_map_iff]
  simpa only [Nat.mul_one] using
    OracleComp.IsCostBounded.mapM (cost := fun _ => 1) (inputs := ps)
      fun j _ => isQueryBounded_vssQuery (q j)

private theorem isQueryBounded_handleStepDealer {n : ℕ} {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (C : Finset (Fin n)) (st : VSSHybridState n F G params) :
    OracleComp.IsQueryBounded (handleStepDealer dealer params g codec C st) (n + 2) := by
  dsimp only [handleStepDealer]; split_ifs
  · exact OracleComp.IsCostBounded.pure _ _
  · exact (isQueryBounded_listMapM_vssQuery (fun j => (dealer, .flushShare j))
        (fun _ => ()) (List.finRange n)).bind_pure.mono
      (by simp only [List.length_finRange]; omega)
  · cases st.dealerInput with
    | none => exact OracleComp.IsCostBounded.pure _ _
    | some s =>
      refine ((Machine.isQueryBounded_sample (ProbComp.isQueryBounded_uniform _)).bind fun r =>
        (isQueryBounded_vssQuery _).bind fun _ =>
        (isQueryBounded_listMapM_vssQuery
          (fun j => (dealer, .sendShare j (codec.enc (Shamir.share params r s j))))
          (fun _ => ()) (List.finRange n)).bind_pure).mono ?_
      simp only [List.length_finRange]; omega

private theorem isQueryBounded_handleStepFinishDeal {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (C : Finset (Fin n)) (i : Fin n) (st : VSSHybridState n F G params) :
    OracleComp.IsQueryBounded (handleStepFinishDeal params g C i st) (n + 2) := by
  dsimp only [handleStepFinishDeal]; split_ifs
  · exact OracleComp.IsCostBounded.pure _ _
  · refine ((isQueryBounded_vssQuery (i, VSSSubIn.pollCommit)).bind (m := n + 1) fun rc? =>
        ?_).mono (by omega)
    rcases rc? with _ | ⟨⟨_ | ⟨_⟩⟩ | _ | _ | _ | _⟩ <;>
      try exact OracleComp.IsCostBounded.pure _ (n + 1)
    refine ((isQueryBounded_listMapM_vssQuery (fun j => (i, .pollComplain j))
        (collectComplainReplies (List.finRange n)) (List.finRange n)).bind (m := 1) fun m =>
      ?_).mono (by simp only [List.length_finRange]; omega)
    cases m with
    | none => exact OracleComp.IsCostBounded.pure _ 1
    | some _ =>
      dsimp only; split_ifs
      · exact OracleComp.IsCostBounded.pure _ 1
      · exact (isQueryBounded_vssQuery _).bind_pure

private theorem isQueryBounded_partyCheckStep {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (i : Fin n) (st : VSSHybridState n F G params)
    (rc? rs? : Option (VSSSubOut n F G params.threshold)) :
    OracleComp.IsQueryBounded (partyCheckStep params g codec i st rc? rs?) 1 := by
  dsimp only [partyCheckStep]
  rcases rc? with _ | ⟨⟨_ | ⟨_⟩⟩ | _ | _ | _ | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ 1
  rcases rs? with _ | ⟨_ | w | _ | _ | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ 1
  dsimp only
  cases codec.dec w with
  | none => exact (isQueryBounded_vssQuery _).bind_pure
  | some _ =>
    dsimp only
    split_ifs <;> exact (isQueryBounded_vssQuery _).bind_pure

private theorem isQueryBounded_stepDealerResolve {n : ℕ} {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (dealer : Fin n)
    (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F) (C : Finset (Fin n))
    (st : VSSHybridState n F G params) :
    OracleComp.IsQueryBounded
      (vssHybridHandle n dealer F G params g codec C (.inr .stepDealerResolve) st) (n + 2) := by
  dsimp only [vssHybridHandle]
  split_ifs
  · exact OracleComp.IsCostBounded.pure _ _
  · cases st.dealerInput <;> cases st.dealerRand <;> try exact OracleComp.IsCostBounded.pure _ _
    refine ((isQueryBounded_listMapM_vssQuery (fun j => (dealer, .pollComplain j))
        (collectComplainReplies (List.finRange n)) (List.finRange n)).bind (m := 1) fun m =>
      ?_).mono (by simp only [List.length_finRange]; omega)
    cases m with
    | none => exact OracleComp.IsCostBounded.pure _ 1
    | some _ =>
      dsimp only
      split_ifs
      · exact (isQueryBounded_vssQuery _).bind_pure
      · exact OracleComp.IsCostBounded.pure _ 1

/-- Every activation of `vssHybrid` makes at most `n + 2` calls. -/
theorem vssHybrid_polyBounded (n : ℕ) (dealer : Fin n) (F G : Type) [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) :
    (vssHybrid n dealer F G params g codec).PolyBounded (Polynomial.C (n + 2)) := by
  have hn : 0 < n := Fin.pos dealer
  intro κ C
  rw [Polynomial.eval_C]
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q st => ?_⟩
  rcases q with ⟨i, x⟩ | qNet
  · cases x <;> (dsimp only [vssHybrid, vssHybridHandle, StateT.run]; repeat' split_ifs) <;>
      exact OracleComp.IsCostBounded.pure _ _
  · cases qNet with
    | stepDealer =>
      dsimp only [vssHybrid, vssHybridHandle, StateT.run]
      exact isQueryBounded_handleStepDealer dealer params g codec C st
    | stepPartyCheck i =>
      dsimp only [vssHybrid, vssHybridHandle, StateT.run]
      split_ifs
      · exact OracleComp.IsCostBounded.pure _ _
      · refine ((isQueryBounded_vssQuery _).bind fun rc? =>
          (isQueryBounded_vssQuery _).bind fun rs? =>
            isQueryBounded_partyCheckStep params g codec i st rc? rs?).mono (by omega)
    | stepDealerResolve =>
      dsimp only [vssHybrid, StateT.run]
      exact isQueryBounded_stepDealerResolve dealer params g codec C st
    | stepFinishDeal i =>
      dsimp only [vssHybrid, vssHybridHandle, StateT.run]
      exact isQueryBounded_handleStepFinishDeal params g C i st
    | stepOpen i =>
      dsimp only [vssHybrid, vssHybridHandle, StateT.run]
      split_ifs
      · exact OracleComp.IsCostBounded.pure _ _
      · cases st.partyShare i with
        | none => exact OracleComp.IsCostBounded.pure _ _
        | some _ => exact (isQueryBounded_vssQuery _).bind_pure.mono (by omega)
      · exact OracleComp.IsCostBounded.pure _ _
    | stepFinishOpen i =>
      dsimp only [vssHybrid, vssHybridHandle, StateT.run]
      split_ifs
      · exact OracleComp.IsCostBounded.pure _ _
      · cases st.dealOut i <;> try exact OracleComp.IsCostBounded.pure _ _
        case some b =>
          cases b <;> try exact OracleComp.IsCostBounded.pure _ _
          cases st.dealCommit i <;> try exact OracleComp.IsCostBounded.pure _ _
          case some C_vec =>
            refine ((isQueryBounded_listMapM_vssQuery (fun j => (i, .pollOpen j))
                (collectOpenReplies (List.finRange n)) (List.finRange n)).bind_zero_right
              fun shares => by
                cases reconstructFromOpens params g C_vec shares <;>
                  exact OracleComp.IsCostBounded.pure _ 0).mono
              (by simp only [List.length_finRange]; omega)

/-- `vssProtocol` has constant polynomial call budget `Polynomial.C (n + 3)`. -/
theorem vssProtocol_polyBounded (n : ℕ) (dealer : Fin n) (F G : Type) [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) :
    (vssProtocol n dealer F G params g codec).PolyBounded (Polynomial.C (n + 3)) :=
  (compose_polyBounded (vssHybrid_polyBounded n dealer F G params g codec)
    (fvssNet_polyBounded n dealer F G params.threshold codec)).mono fun _ => by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one,
      Polynomial.eval_zero, add_zero]
    omega

/-! ### Pure single-step counterparts and `closeEval` laws -/

/-- Pure update on `shareChan` sending shares `σ j` for `j ∈ ps`. -/
@[expose] def sendSharesNet {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n) (codec : ShareCodec F)
    (σ : Fin n → F) (ps : List (Fin n)) (stN : VSSNetState n F G t) : VSSNetState n F G t :=
  ps.foldl (fun s j => (s.onInput dealer codec dealer (.sendShare j (codec.enc (σ j)))).2) stN

/-- Pure update on `shareChan` flushing `live` flags for `j ∈ ps`. -/
@[expose] def flushSharesNet {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n) (codec : ShareCodec F)
    (ps : List (Fin n)) (stN : VSSNetState n F G t) : VSSNetState n F G t :=
  ps.foldl (fun s j => (s.onInput dealer codec dealer (.flushShare j)).2) stN

/-- Pure dealer step for fixed randomness `r`. -/
@[expose] noncomputable def stepDealerWithRand {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (r : Shamir.Randomness params) (s : F)
    (stH : VSSHybridState n F G params) (stN : VSSNetState n F G params.threshold) :
    VSSHybridState n F G params × VSSNetState n F G params.threshold :=
  let stN₁ := (stN.onInput dealer codec dealer
    (.sendCommit (Shamir.Feldman.commit params g r s))).2
  ({ stH with dealerRand := some r, dealerSent := true },
    sendSharesNet dealer codec (Shamir.share params r s) (List.finRange n) stN₁)

/-- Pure `stepPartyCheck i` given `(stH, stN)`. On `fsmt`-filtered shares (`shareDom codec`)
the `codec.dec w = none` branch is unreachable; handled uniformly by complaining. -/
@[expose] def stepPartyCheckPure {n : ℕ} {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (i : Fin n) (stH : VSSHybridState n F G params)
    (stN : VSSNetState n F G params.threshold) :
    VSSHybridState n F G params × VSSNetState n F G params.threshold :=
  if stH.checked i then (stH, stN)
  else
    let rc := stN.onInput dealer codec i .pollCommit
    let rs := rc.2.onInput dealer codec i .recvShare
    match rc.1, rs.1 with
    | some (.commitOut (.delivered (some C_vec))), some (.shareOut w) =>
      match codec.dec w with
      | some σ =>
        if Shamir.Feldman.verifyShare params g C_vec i σ then
          ({ stH with
              checked := Function.update stH.checked i true
              partyShare := Function.update stH.partyShare i (some σ) },
            (rs.2.onInput dealer codec i (.sendComplain false)).2)
        else
          ({ stH with checked := Function.update stH.checked i true },
            (rs.2.onInput dealer codec i (.sendComplain true)).2)
      | none =>
        ({ stH with checked := Function.update stH.checked i true },
          (rs.2.onInput dealer codec i (.sendComplain true)).2)
    | _, _ => (stH, rs.2)

/-- Pure read of all `n` `complainBcast` outcomes delivered to party `i`. -/
@[expose] def pollComplainMap {n : ℕ} {F G : Type} {t : ℕ} (i : Fin n) (stN : VSSNetState n F G t) :
    Option (Fin n → Option Bool) :=
  if ∀ j : Fin n, i ∈ (stN.complainBcast j).delivered ∧ (stN.complainBcast j).outcome.isSome then
    some fun j => (stN.complainBcast j).outcome.getD none
  else none

/-- Pure `stepDealerResolve` given `(stH, stN)`. -/
@[expose] noncomputable def stepDealerResolvePure {n : ℕ} {F G : Type} [Field F] (dealer : Fin n)
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F)
    (stH : VSSHybridState n F G params) (stN : VSSNetState n F G params.threshold) :
    VSSHybridState n F G params × VSSNetState n F G params.threshold :=
  if stH.dealerResolved then (stH, stN)
  else match stH.dealerInput, stH.dealerRand with
    | some s, some r =>
      match pollComplainMap dealer stN with
      | some compl =>
        if hasComplaint compl then
          let resMap : Fin n → Option F := fun j =>
            if compl j == some true then some (Shamir.share params r s j) else none
          ({ stH with dealerResolved := true },
            (stN.onInput dealer codec dealer (.sendResolve resMap)).2)
        else (stH, stN)
      | none => (stH, stN)
    | _, _ => (stH, stN)

/-- Pure `stepFinishDeal i` given `(stH, stN)`. -/
@[expose] def stepFinishDealPure {n : ℕ} {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (i : Fin n) (stH : VSSHybridState n F G params)
    (stN : VSSNetState n F G params.threshold) :
    VSSHybridState n F G params × VSSNetState n F G params.threshold :=
  if (stH.dealOut i).isSome then (stH, stN)
  else
    let rc := stN.onInput dealer codec i .pollCommit
    match rc.1 with
    | some (.commitOut (.delivered none)) =>
      ({ stH with dealOut := Function.update stH.dealOut i (some false) }, rc.2)
    | some (.commitOut (.delivered (some C_vec))) =>
      match pollComplainMap i rc.2 with
      | none => (stH, rc.2)
      | some compl =>
        if !hasComplaint compl then
          ({ stH with
              dealOut := Function.update stH.dealOut i (some true)
              dealCommit := Function.update stH.dealCommit i (some C_vec) }, rc.2)
        else
          let rr := rc.2.onInput dealer codec i .pollResolve
          (finishDealOfReplies params g i stH C_vec compl rr.1, rr.2)
    | _ => (stH, rc.2)

/-- Pure `stepOpen i` given `(stH, stN)`. -/
@[expose] def stepOpenPure {n : ℕ} {F G : Type} [Field F] (dealer : Fin n)
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F) (i : Fin n)
    (stH : VSSHybridState n F G params) (stN : VSSNetState n F G params.threshold) :
    VSSHybridState n F G params × VSSNetState n F G params.threshold :=
  if !stH.openReq i || stH.openSent i then (stH, stN)
  else if stH.dealOut i = some true then
    match stH.partyShare i with
    | some σ =>
      ({ stH with openSent := Function.update stH.openSent i true },
        (stN.onInput dealer codec i (.sendOpen σ)).2)
    | none => (stH, stN)
  else (stH, stN)

/-- Pure read of all `n` `openBcast` values already delivered to party `i`. -/
@[expose] def pollOpenMap {n : ℕ} {F G : Type} {t : ℕ} (i : Fin n) (stN : VSSNetState n F G t) :
    Fin n → Option F := fun j =>
  if i ∈ (stN.openBcast j).delivered then (stN.openBcast j).outcome.getD none else none

/-- Pure `stepFinishOpen i` given `(stH, stN)`. -/
@[expose] noncomputable def stepFinishOpenPure {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G) (i : Fin n)
    (stH : VSSHybridState n F G params) (stN : VSSNetState n F G params.threshold) :
    VSSHybridState n F G params × VSSNetState n F G params.threshold :=
  if !stH.openReq i || (stH.openOut i).isSome then (stH, stN)
  else match stH.dealOut i, stH.dealCommit i with
    | some true, some C_vec =>
      match reconstructFromOpens params g C_vec (pollOpenMap i stN) with
      | some v => ({ stH with openOut := Function.update stH.openOut i (some v) }, stN)
      | none => (stH, stN)
    | _, _ => (stH, stN)

/-- Pure routed step of `fvssNet` under static corruption set `C`. -/
@[expose] def VSSNetState.stepRouted {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (C : Finset (Fin n))
    (q : RoutedNetQ n (VSSSubIn n F G t) (VSSNetBackQ n F G t))
    (stN : VSSNetState n F G t) :
    RoutedNetR (VSSSubOut n F G t) (VSSNetBackR n F G t) × VSSNetState n F G t :=
  routedPure C (fun i x s => s.onInput dealer codec i x) (fun b s => s.onBackdoor b) q stN

private theorem runFrom_fvssNet_query {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) {i : Fin n} (hi : i ∉ C)
    (x : VSSSubIn n F G t) (s : VSSNetState n F G t) :
    (corruptRouter C ((fvssNet n dealer F G t codec).toProtocol κ C)).runFrom
        (liftParty (NetQ := RoutedNetQ n (VSSSubIn n F G t) (VSSNetBackQ n F G t))
          (NetR := RoutedNetR (VSSSubOut n F G t) (VSSNetBackR n F G t))
          (vssQuery (i, x))) s =
      pure (s.onInput dealer codec i x) := by
  uc_norm [vssQuery, corruptRouter_handle_inl_of_notMem C _ hi, fvssNet,
    IdealFunctionality.toProtocol, StateT.run]

private theorem runFrom_liftParty_dealerInList {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (f : Fin n → VSSSubIn n F G t) (ps : List (Fin n)) (stN : VSSNetState n F G t) :
    (corruptRouter C ((fvssNet n dealer F G t codec).toProtocol κ C)).runFrom
        (liftParty (NetQ := RoutedNetQ n (VSSSubIn n F G t) (VSSNetBackQ n F G t))
          (NetR := RoutedNetR (VSSSubOut n F G t) (VSSNetBackR n F G t))
          ((fun _ => ()) <$> ps.mapM fun j => vssQuery (dealer, f j))) stN =
      pure ((), ps.foldl (fun s j => (s.onInput dealer codec dealer (f j)).2) stN) := by
  have hrun : ∀ (qs : List (Fin n)) (s : VSSNetState n F G t), ∃ rs,
      (corruptRouter C ((fvssNet n dealer F G t codec).toProtocol κ C)).runFrom
        (liftParty (NetQ := RoutedNetQ n (VSSSubIn n F G t) (VSSNetBackQ n F G t))
          (NetR := RoutedNetR (VSSSubOut n F G t) (VSSNetBackR n F G t))
          (qs.mapM fun j => vssQuery (dealer, f j))) s =
        pure (rs, qs.foldl (fun u j => (u.onInput dealer codec dealer (f j)).2) s) := by
    intro qs
    induction qs with
    | nil => intro s; exact ⟨[], by uc_norm [List.mapM_nil]⟩
    | cons j rest ih =>
      intro s
      obtain ⟨rs, hrs⟩ := ih (s.onInput dealer codec dealer (f j)).2
      exact ⟨(s.onInput dealer codec dealer (f j)).1 :: rs, by
        uc_norm [List.mapM_cons, runFrom_fvssNet_query dealer codec κ C hd, hrs]⟩
  obtain ⟨rs, hrs⟩ := hrun ps stN
  uc_norm [hrs]

private theorem runFrom_liftParty_sendSharesProg {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C) (σ : Fin n → F)
    (ps : List (Fin n)) (stN : VSSNetState n F G t) :
    (corruptRouter C ((fvssNet n dealer F G t codec).toProtocol κ C)).runFrom
        (liftParty (NetQ := RoutedNetQ n (VSSSubIn n F G t) (VSSNetBackQ n F G t))
          (NetR := RoutedNetR (VSSSubOut n F G t) (VSSNetBackR n F G t))
          (sendSharesProg (G := G) (t := t) dealer codec σ ps)) stN =
      pure ((), sendSharesNet dealer codec σ ps stN) :=
  runFrom_liftParty_dealerInList dealer codec κ C hd
    (fun j => .sendShare j (codec.enc (σ j))) ps stN

private theorem runFrom_liftParty_flushSharesProg {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (ps : List (Fin n)) (stN : VSSNetState n F G t) :
    (corruptRouter C ((fvssNet n dealer F G t codec).toProtocol κ C)).runFrom
        (liftParty (NetQ := RoutedNetQ n (VSSSubIn n F G t) (VSSNetBackQ n F G t))
          (NetR := RoutedNetR (VSSSubOut n F G t) (VSSNetBackR n F G t))
          (flushSharesProg (F := F) (G := G) (t := t) dealer ps)) stN =
      pure ((), flushSharesNet dealer codec ps stN) :=
  runFrom_liftParty_dealerInList dealer codec κ C hd .flushShare ps stN

private theorem runFrom_liftParty_mapM_readOnly {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) {i : Fin n} (hi : i ∉ C)
    (g : Fin n → VSSSubIn n F G t)
    (hconst : ∀ j (s : VSSNetState n F G t), (s.onInput dealer codec i (g j)).2 = s)
    (ps : List (Fin n)) (stN : VSSNetState n F G t) :
    (corruptRouter C ((fvssNet n dealer F G t codec).toProtocol κ C)).runFrom
        (liftParty (NetQ := RoutedNetQ n (VSSSubIn n F G t) (VSSNetBackQ n F G t))
          (NetR := RoutedNetR (VSSSubOut n F G t) (VSSNetBackR n F G t))
          (ps.mapM fun j => vssQuery (i, g j))) stN =
      pure (ps.map fun j => (stN.onInput dealer codec i (g j)).1, stN) := by
  induction ps with
  | nil => uc_norm [List.mapM_nil]
  | cons j rest ih =>
    uc_norm [List.mapM_cons, List.map_cons, runFrom_fvssNet_query dealer codec κ C hi,
      hconst j stN, ih]

private theorem collectComplainReplies_map {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (i : Fin n) (ps : List (Fin n)) (stN : VSSNetState n F G t) :
    collectComplainReplies ps
        (ps.map fun j => (stN.onInput dealer codec i (.pollComplain j)).1) =
      if ∀ j ∈ ps,
          i ∈ (stN.complainBcast j).delivered ∧ (stN.complainBcast j).outcome.isSome then
        some (fun j => if j ∈ ps then (stN.complainBcast j).outcome.getD none else none)
      else none := by
  induction ps with
  | nil =>
    simp only [collectComplainReplies, List.not_mem_nil, IsEmpty.forall_iff, ↓reduceIte,
      implies_true]
  | cons j rest ih =>
    rw [List.map_cons]
    dsimp only [collectComplainReplies]
    rw [ih]
    dsimp only [VSSNetState.onInput, BroadcastState.onInput]
    by_cases hij : i ∈ (stN.complainBcast j).delivered
    · cases hoj : (stN.complainBcast j).outcome with
      | none =>
        have hfall : ¬ ∀ k ∈ j :: rest,
            i ∈ (stN.complainBcast k).delivered ∧ (stN.complainBcast k).outcome.isSome :=
          fun h => by have := (h j (List.mem_cons_self ..)).2; simp [hoj] at this
        simp only [hij, ↓reduceIte, Option.map_none, hfall]
        split_ifs <;> rfl
      | some b? =>
        simp only [hij, ↓reduceIte, Option.map_some]
        by_cases hrest : ∀ k ∈ rest,
            i ∈ (stN.complainBcast k).delivered ∧ (stN.complainBcast k).outcome.isSome
        · have hfall : ∀ k ∈ j :: rest,
              i ∈ (stN.complainBcast k).delivered ∧ (stN.complainBcast k).outcome.isSome :=
            fun k hk => (List.mem_cons.mp hk).elim
              (fun he => ⟨he ▸ hij, by simp [he, hoj]⟩) (hrest k)
          have hfn : Function.update (fun k => if k ∈ rest then
              (stN.complainBcast k).outcome.getD none else none) j b? =
              fun k => if k ∈ j :: rest then
                (stN.complainBcast k).outcome.getD none else none := by
            ext k
            rcases eq_or_ne k j with rfl | hkj
            · simp [hoj]
            · simp [hkj]
          simp only [eq_true hrest, eq_true hfall, ↓reduceIte, Option.bind_some, hfn]
        · have hfall : ¬ ∀ k ∈ j :: rest,
              i ∈ (stN.complainBcast k).delivered ∧ (stN.complainBcast k).outcome.isSome :=
            fun h => hrest fun k hk => h k (List.mem_cons_of_mem j hk)
          simp only [hrest, hfall, ↓reduceIte, Option.bind_none]
    · have hfall : ¬ ∀ k ∈ j :: rest,
          i ∈ (stN.complainBcast k).delivered ∧ (stN.complainBcast k).outcome.isSome :=
        fun h => hij (h j (List.mem_cons_self ..)).1
      simp only [hij, ↓reduceIte, hfall]
      split_ifs <;> rfl

private theorem collectOpenReplies_map {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (i : Fin n) (ps : List (Fin n)) (stN : VSSNetState n F G t) :
    collectOpenReplies ps (ps.map fun j => (stN.onInput dealer codec i (.pollOpen j)).1) =
      fun j => if j ∈ ps ∧ i ∈ (stN.openBcast j).delivered then
        (stN.openBcast j).outcome.getD none else none := by
  induction ps with
  | nil => simp [collectOpenReplies]
  | cons j rest ih =>
    rw [List.map_cons]
    dsimp only [collectOpenReplies]
    rw [ih]
    dsimp only [VSSNetState.onInput, BroadcastState.onInput]
    ext k
    by_cases hik : i ∈ (stN.openBcast j).delivered
    · rcases eq_or_ne k j with rfl | hkj
      · cases (stN.openBcast k).outcome with
        | none => simp [hik]
        | some o => cases o <;> simp [hik]
      · cases hoj : (stN.openBcast j).outcome with
        | none => simp [hik, hkj, List.mem_cons]
        | some o => cases o <;> simp [hik, hkj, List.mem_cons]
    · rcases eq_or_ne k j with rfl | hkj
      · simp [hik]
      · simp [hik, hkj, List.mem_cons]

private theorem runFrom_liftParty_pollComplainAllProg {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) {i : Fin n} (hi : i ∉ C)
    (ps : List (Fin n)) (stN : VSSNetState n F G t) :
    (corruptRouter C ((fvssNet n dealer F G t codec).toProtocol κ C)).runFrom
        (liftParty (NetQ := RoutedNetQ n (VSSSubIn n F G t) (VSSNetBackQ n F G t))
          (NetR := RoutedNetR (VSSSubOut n F G t) (VSSNetBackR n F G t))
          (pollComplainAllProg (F := F) (G := G) (t := t) i ps)) stN =
      pure (if ∀ j ∈ ps,
            i ∈ (stN.complainBcast j).delivered ∧ (stN.complainBcast j).outcome.isSome then
          some (fun j => if j ∈ ps then (stN.complainBcast j).outcome.getD none else none)
        else none, stN) := by
  uc_norm [pollComplainAllProg,
    runFrom_liftParty_mapM_readOnly dealer codec κ C hi .pollComplain (fun _ _ => rfl),
    collectComplainReplies_map]

private theorem runFrom_liftParty_pollOpenSharesProg {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) {i : Fin n} (hi : i ∉ C)
    (ps : List (Fin n)) (stN : VSSNetState n F G t) :
    (corruptRouter C ((fvssNet n dealer F G t codec).toProtocol κ C)).runFrom
        (liftParty (NetQ := RoutedNetQ n (VSSSubIn n F G t) (VSSNetBackQ n F G t))
          (NetR := RoutedNetR (VSSSubOut n F G t) (VSSNetBackR n F G t))
          (pollOpenSharesProg (F := F) (G := G) (t := t) i ps)) stN =
      pure (fun j => if j ∈ ps ∧ i ∈ (stN.openBcast j).delivered then
        (stN.openBcast j).outcome.getD none else none, stN) := by
  uc_norm [pollOpenSharesProg,
    runFrom_liftParty_mapM_readOnly dealer codec κ C hi .pollOpen (fun _ _ => rfl),
    collectOpenReplies_map]

/-- Closed evaluation of `corruptRouter C (vssProtocol ...)` on party inputs. -/
theorem closeEval_real_party {n : ℕ} {F G : Type} [Field F] [Fintype F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (i : Fin n) (x : VSSInput F)
    (stH : VSSHybridState n F G params) (stN : VSSNetState n F G params.threshold) :
    Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
      (.inl (i, x))).run (stH, stN)) =
      if i ∈ C then PMF.pure (none, (stH, stN))
      else PMF.pure (match x with
        | .deal s =>
          if i = dealer && stH.dealerInput.isNone && !stH.dealerSent then
            (none, ({ stH with dealerInput := some s }, stN))
          else (none, (stH, stN))
        | .openReq =>
          if stH.dealOut i = some true then
            (none, ({ stH with openReq := Function.update stH.openReq i true }, stN))
          else (none, (stH, stN))
        | .poll => (stH.partyView i, (stH, stN))) := by
  dsimp only [vssProtocol]
  cases x with
  | deal s =>
    by_cases hc : i = dealer && stH.dealerInput.isNone && !stH.dealerSent <;>
      simp only [hc, ↓reduceIte] <;>
      exact closeEval_corruptRouter_compose_party_pure (vssHybrid n dealer F G params g codec)
        (fvssNet n dealer F G params.threshold codec).toProtocol κ C i (.deal s) stH _ stN none
        fun hi => by simp [vssHybrid, vssHybridHandle, StateT.run, hi, hc]
  | openReq =>
    by_cases ho : stH.dealOut i = some true <;>
      simp only [ho, ↓reduceIte] <;>
      exact closeEval_corruptRouter_compose_party_pure (vssHybrid n dealer F G params g codec)
        (fvssNet n dealer F G params.threshold codec).toProtocol κ C i .openReq stH _ stN none
        fun hi => by simp [vssHybrid, vssHybridHandle, StateT.run, hi, ho]
  | poll =>
    exact closeEval_corruptRouter_compose_party_pure (vssHybrid n dealer F G params g codec)
      (fvssNet n dealer F G params.threshold codec).toProtocol κ C i .poll stH stH stN
      (stH.partyView i) fun hi => by simp [vssHybrid, vssHybridHandle, StateT.run, hi]

/-- Closed evaluation of `corruptRouter C (vssProtocol ...)` on adversary-routed party queries. -/
theorem closeEval_real_routed_party {n : ℕ} {F G : Type} [Field F] [Fintype F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (i : Fin n) (x : VSSInput F)
    (stH : VSSHybridState n F G params) (stN : VSSNetState n F G params.threshold) :
    Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
      (.inr (.inl (i, x)))).run (stH, stN)) = PMF.pure (.inl none, (stH, stN)) := by
  dsimp only [vssProtocol]
  exact closeEval_corruptRouter_compose_routed_party (vssHybrid n dealer F G params g codec)
    (fvssNet n dealer F G params.threshold codec).toProtocol κ C i x stH stN fun hi => by
      simp [vssHybrid, vssHybridHandle, StateT.run, hi]

/-- Closed evaluation of `stepDealer`. -/
theorem closeEval_real_stepDealer {n : ℕ} {F G : Type} [Field F] [Fintype F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n))
    (stH : VSSHybridState n F G params) (stN : VSSNetState n F G params.threshold) :
    Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
      (.inr (.inr (.inl .stepDealer)))).run (stH, stN)) =
      if dealer ∈ C then PMF.pure (.inr (.inl .ack), (stH, stN))
      else if stH.dealerSent then
        PMF.pure (.inr (.inl .ack), (stH, flushSharesNet dealer codec (List.finRange n) stN))
      else match stH.dealerInput with
        | none => PMF.pure (.inr (.inl .ack), (stH, stN))
        | some s =>
          (ProbComp.uniform (Shamir.Randomness params)).eval.map fun r =>
            (.inr (.inl .ack), stepDealerWithRand dealer params g codec r s stH stN) := by
  dsimp only [vssProtocol]
  have hnoop (h : ((vssHybrid n dealer F G params g codec κ C).handle (.inr .stepDealer)).run
      stH = pure (.ack, stH)) :
      Machine.closeEval (((corruptRouter C (compose (vssHybrid n dealer F G params g codec)
        (fvssNet n dealer F G params.threshold codec).toProtocol κ C)).handle
          (.inr (.inr (.inl .stepDealer)))).run (stH, stN)) =
        PMF.pure (.inr (.inl .ack), (stH, stN)) :=
    closeEval_corruptRouter_compose_hybridNet_pure (vssHybrid n dealer F G params g codec)
      (fvssNet n dealer F G params.threshold codec).toProtocol κ C .stepDealer stH stH stN stN
      .ack (by erw [h, liftParty_pure, Machine.runFrom_pure]; rfl)
  by_cases hd : dealer ∈ C
  · simp only [hd, ↓reduceIte]
    exact hnoop (by
      simp only [vssHybrid, vssHybridHandle, StateT.run, handleStepDealer, hd, ↓reduceIte])
  · simp only [hd, ↓reduceIte]
    by_cases hsent : stH.dealerSent
    · simp only [hsent, ↓reduceIte]
      refine closeEval_corruptRouter_compose_hybridNet_pure (vssHybrid n dealer F G params g codec)
        (fvssNet n dealer F G params.threshold codec).toProtocol κ C .stepDealer stH stH stN _
        VSSHybridNetR.ack ?_
      uc_norm [vssHybrid, vssHybridHandle, StateT.run, handleStepDealer, hd, hsent, ↓reduceIte,
        runFrom_liftParty_flushSharesProg dealer codec κ C hd]
    · simp only [hsent, Bool.false_eq_true, ↓reduceIte]
      cases hinp : stH.dealerInput with
      | none =>
        exact hnoop (by
          simp only [vssHybrid, vssHybridHandle, StateT.run, handleStepDealer, hd, hsent, hinp,
            Bool.false_eq_true, ↓reduceIte])
      | some s =>
        rw [closeEval_corruptRouter_compose_hybridNet_sample_bind
          (vssHybrid n dealer F G params g codec)
          (fvssNet n dealer F G params.threshold codec).toProtocol κ C .stepDealer stH stN
          (ProbComp.uniform (Shamir.Randomness params)) _ (by
            dsimp only [vssHybrid, vssHybridHandle, handleStepDealer, StateT.run]
            simp only [hd, hsent, hinp, Bool.false_eq_true, ↓reduceIte]; rfl)]
        refine congrArg (PMF.bind _) (funext fun r => ?_)
        uc_norm [runFrom_fvssNet_query dealer codec κ C hd,
          runFrom_liftParty_sendSharesProg dealer codec κ C hd, stepDealerWithRand, hinp]

private theorem closeEval_real_partyNet {n : ℕ} {F G : Type} [Field F] [Fintype F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (i : Fin n) (q : VSSHybridNetQ n)
    (stH : VSSHybridState n F G params) (stN : VSSNetState n F G params.threshold)
    (pureRes : VSSHybridState n F G params × VSSNetState n F G params.threshold)
    (hCorrupt : i ∈ C →
      (corruptRouter C ((fvssNet n dealer F G params.threshold codec).toProtocol κ C)).runFrom
        (liftParty (((vssHybrid n dealer F G params g codec κ C).handle (.inr q)).run stH)) stN =
        pure ((.ack, stH), stN))
    (hHonest : i ∉ C →
      (corruptRouter C ((fvssNet n dealer F G params.threshold codec).toProtocol κ C)).runFrom
        (liftParty (((vssHybrid n dealer F G params g codec κ C).handle (.inr q)).run stH)) stN =
        pure ((.ack, pureRes.1), pureRes.2)) :
    Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
      (.inr (.inr (.inl q)))).run (stH, stN)) =
      PMF.pure (.inr (.inl .ack), if i ∈ C then (stH, stN) else pureRes) := by
  dsimp only [vssProtocol]
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte]
    exact closeEval_corruptRouter_compose_hybridNet_pure (vssHybrid n dealer F G params g codec)
      (fvssNet n dealer F G params.threshold codec).toProtocol κ C q stH stH stN stN .ack
      (hCorrupt hi)
  · simp only [hi, ↓reduceIte]
    exact closeEval_corruptRouter_compose_hybridNet_pure (vssHybrid n dealer F G params g codec)
      (fvssNet n dealer F G params.threshold codec).toProtocol κ C q stH pureRes.1 stN pureRes.2
      .ack (hHonest hi)

/-- Closed evaluation of `stepPartyCheck i`. -/
theorem closeEval_real_stepPartyCheck {n : ℕ} {F G : Type} [Field F] [Fintype F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (stH : VSSHybridState n F G params) (stN : VSSNetState n F G params.threshold) :
    Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
      (.inr (.inr (.inl (.stepPartyCheck i))))).run (stH, stN)) =
      PMF.pure (.inr (.inl .ack),
        if i ∈ C then (stH, stN) else stepPartyCheckPure dealer params g codec i stH stN) := by
  refine closeEval_real_partyNet dealer params g codec κ C i (.stepPartyCheck i) stH stN _
    (fun hi => by uc_norm [vssHybrid, vssHybridHandle, StateT.run, hi]) (fun hi => ?_)
  by_cases hchk : stH.checked i
  · uc_norm [vssHybrid, vssHybridHandle, StateT.run, stepPartyCheckPure, hi, hchk, ↓reduceIte]
  · uc_norm [vssHybrid, vssHybridHandle, StateT.run, stepPartyCheckPure, hi, hchk,
      decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      runFrom_fvssNet_query dealer codec κ C hi, partyCheckStep]
    rcases hrc : (stN.onInput dealer codec i .pollCommit).1 with
      _ | ⟨⟨_ | ⟨C_vec⟩⟩ | _ | _ | _ | _⟩ <;> try uc_norm
    rcases hrs : ((stN.onInput dealer codec i .pollCommit).2.onInput dealer codec i
        .recvShare).1 with _ | ⟨_ | w | _ | _ | _⟩ <;> try uc_norm
    dsimp only
    cases codec.dec w with
    | none => uc_norm [runFrom_fvssNet_query dealer codec κ C hi]
    | some σ => dsimp only; split_ifs <;> uc_norm [runFrom_fvssNet_query dealer codec κ C hi]

/-- Closed evaluation of `stepDealerResolve`. -/
theorem closeEval_real_stepDealerResolve {n : ℕ} {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (dealer : Fin n)
    (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F) (κ : ℕ)
    (C : Finset (Fin n)) (stH : VSSHybridState n F G params)
    (stN : VSSNetState n F G params.threshold) :
    Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
      (.inr (.inr (.inl .stepDealerResolve)))).run (stH, stN)) =
      PMF.pure (.inr (.inl .ack),
        if dealer ∈ C then (stH, stN) else stepDealerResolvePure dealer params codec stH stN) := by
  refine closeEval_real_partyNet dealer params g codec κ C dealer .stepDealerResolve stH stN _
    (fun hd => by uc_norm [vssHybrid, vssHybridHandle, StateT.run, hd]) (fun hd => ?_)
  by_cases hres : stH.dealerResolved
  · uc_norm [vssHybrid, vssHybridHandle, StateT.run, stepDealerResolvePure, hd, hres, ↓reduceIte]
  · dsimp only [vssHybrid, vssHybridHandle, StateT.run, stepDealerResolvePure]
    simp only [hd, hres, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    cases stH.dealerInput <;> cases stH.dealerRand <;> uc_norm
    uc_norm [runFrom_liftParty_pollComplainAllProg dealer codec κ C hd]
    have hpc : (if ∀ j ∈ List.finRange n,
          dealer ∈ (stN.complainBcast j).delivered ∧ (stN.complainBcast j).outcome.isSome
        then some (fun j => if j ∈ List.finRange n then
          (stN.complainBcast j).outcome.getD none else none)
        else none) = pollComplainMap dealer stN := by simp [pollComplainMap]
    rw [hpc]
    cases pollComplainMap dealer stN with
    | none => uc_norm
    | some compl =>
      dsimp only
      split_ifs <;> uc_norm [runFrom_fvssNet_query dealer codec κ C hd]

/-- Closed evaluation of `stepFinishDeal i`. -/
theorem closeEval_real_stepFinishDeal {n : ℕ} {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (dealer : Fin n)
    (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F) (κ : ℕ)
    (C : Finset (Fin n)) (i : Fin n) (stH : VSSHybridState n F G params)
    (stN : VSSNetState n F G params.threshold) :
    Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
      (.inr (.inr (.inl (.stepFinishDeal i))))).run (stH, stN)) =
      PMF.pure (.inr (.inl .ack),
        if i ∈ C then (stH, stN) else stepFinishDealPure dealer params g codec i stH stN) := by
  refine closeEval_real_partyNet dealer params g codec κ C i (.stepFinishDeal i) stH stN _
    (fun hi => by uc_norm [vssHybrid, vssHybridHandle, StateT.run, handleStepFinishDeal, hi])
    (fun hi => ?_)
  by_cases hdone : (stH.dealOut i).isSome
  · uc_norm [vssHybrid, vssHybridHandle, StateT.run, handleStepFinishDeal, stepFinishDealPure, hi,
      hdone, ↓reduceIte]
  · uc_norm [vssHybrid, vssHybridHandle, StateT.run, handleStepFinishDeal, stepFinishDealPure, hi,
      hdone, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      runFrom_fvssNet_query dealer codec κ C hi]
    rcases hrc : (stN.onInput dealer codec i .pollCommit).1 with
      _ | ⟨⟨_ | ⟨C_vec⟩⟩ | _ | _ | _ | _⟩ <;> uc_norm
    uc_norm [runFrom_liftParty_pollComplainAllProg dealer codec κ C hi]
    have hpc : (if ∀ j ∈ List.finRange n,
          i ∈ ((stN.onInput dealer codec i .pollCommit).2.complainBcast j).delivered ∧
            ((stN.onInput dealer codec i .pollCommit).2.complainBcast j).outcome.isSome
        then some (fun j => if j ∈ List.finRange n then
          ((stN.onInput dealer codec i .pollCommit).2.complainBcast j).outcome.getD none
          else none)
        else none) = pollComplainMap i (stN.onInput dealer codec i .pollCommit).2 := by
      simp [pollComplainMap]
    rw [hpc]
    cases pollComplainMap i (stN.onInput dealer codec i .pollCommit).2 with
    | none => uc_norm
    | some compl =>
      dsimp only
      split_ifs <;> uc_norm [runFrom_fvssNet_query dealer codec κ C hi]

/-- Closed evaluation of `stepOpen i`. -/
theorem closeEval_real_stepOpen {n : ℕ} {F G : Type} [Field F] [Fintype F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (stH : VSSHybridState n F G params) (stN : VSSNetState n F G params.threshold) :
    Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
      (.inr (.inr (.inl (.stepOpen i))))).run (stH, stN)) =
      PMF.pure (.inr (.inl .ack),
        if i ∈ C then (stH, stN) else stepOpenPure dealer params codec i stH stN) := by
  refine closeEval_real_partyNet dealer params g codec κ C i (.stepOpen i) stH stN _
    (fun hi => by uc_norm [vssHybrid, vssHybridHandle, StateT.run, hi]) (fun hi => ?_)
  by_cases hskip : !stH.openReq i || stH.openSent i
  · uc_norm [vssHybrid, vssHybridHandle, StateT.run, stepOpenPure, hi, decide_false, Bool.false_or,
      hskip, ↓reduceIte]
  · by_cases hdeal : stH.dealOut i = some true
    · dsimp only [vssHybrid, vssHybridHandle, StateT.run, stepOpenPure]
      simp only [hi, decide_false, Bool.false_or, hskip, Bool.false_eq_true, hdeal, ↓reduceIte]
      cases stH.partyShare i <;> uc_norm [runFrom_fvssNet_query dealer codec κ C hi]
    · uc_norm [vssHybrid, vssHybridHandle, StateT.run, stepOpenPure, hi, decide_false,
        Bool.false_or, hskip, Bool.false_eq_true, hdeal, ↓reduceIte]

/-- Closed evaluation of `stepFinishOpen i`. -/
theorem closeEval_real_stepFinishOpen {n : ℕ} {F G : Type} [Field F] [Fintype F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (stH : VSSHybridState n F G params) (stN : VSSNetState n F G params.threshold) :
    Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
      (.inr (.inr (.inl (.stepFinishOpen i))))).run (stH, stN)) =
      PMF.pure (.inr (.inl .ack),
        if i ∈ C then (stH, stN) else stepFinishOpenPure params g i stH stN) := by
  refine closeEval_real_partyNet dealer params g codec κ C i (.stepFinishOpen i) stH stN _
    (fun hi => by uc_norm [vssHybrid, vssHybridHandle, StateT.run, hi]) (fun hi => ?_)
  by_cases hskip : !stH.openReq i || (stH.openOut i).isSome
  · uc_norm [vssHybrid, vssHybridHandle, StateT.run, stepFinishOpenPure, hi, decide_false,
      Bool.false_or, hskip, ↓reduceIte]
  · dsimp only [vssHybrid, vssHybridHandle, StateT.run, stepFinishOpenPure]
    simp only [hi, decide_false, Bool.false_or, hskip, Bool.false_eq_true, ↓reduceIte]
    cases stH.dealOut i <;> try uc_norm
    rename_i b
    cases b <;> try uc_norm
    cases stH.dealCommit i <;> uc_norm
    rename_i C_vec
    uc_norm [runFrom_liftParty_pollOpenSharesProg dealer codec κ C hi]
    have hpo : (fun j => if j ∈ List.finRange n ∧ i ∈ (stN.openBcast j).delivered then
        (stN.openBcast j).outcome.getD none else none) = pollOpenMap i stN := by
      ext j
      simp [pollOpenMap]
    rw [hpo]
    cases hrec : reconstructFromOpens params g C_vec (pollOpenMap i stN) <;> uc_norm [hrec]

/-- Closed evaluation of a direct `fvssNet` routed-network query. -/
theorem closeEval_real_subNet {n : ℕ} {F G : Type} [Field F] [Fintype F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n))
    (subQ : RoutedNetQ n (VSSSubIn n F G params.threshold) (VSSNetBackQ n F G params.threshold))
    (stH : VSSHybridState n F G params) (stN : VSSNetState n F G params.threshold) :
    Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
      (.inr (.inr (.inr subQ)))).run (stH, stN)) =
      PMF.pure (.inr (.inr (stN.stepRouted dealer codec C subQ).1),
        (stH, (stN.stepRouted dealer codec C subQ).2)) := by
  dsimp only [vssProtocol]
  exact closeEval_corruptRouter_compose_subNet_routedPure (vssHybrid n dealer F G params g codec)
    (fvssNet n dealer F G params.threshold codec) κ C _ _ (fun _ _ _ => rfl) (fun _ _ => rfl)
    subQ stH stN

/-! ### Pure-step invariant and output specifications -/

/-- Any secret reconstructed by `reconstructFromOpens` from verified shares satisfies
`v • g = C_vec 0`. -/
theorem reconstructFromOpens_smul_eq {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (C_vec : Fin (params.threshold + 1) → G) (shares : Fin n → Option F) {v : F}
    (hv : reconstructFromOpens params g C_vec shares = some v) : v • g = C_vec 0 := by
  dsimp only [reconstructFromOpens] at hv
  split_ifs at hv with hauth
  rw [Option.some.injEq] at hv; rw [← hv]
  refine Shamir.Feldman.reconstruct_smul_eq_commit_zero_of_verified params g C_vec hauth _
    fun j => ?_
  have hj := (Finset.mem_filter.mp j.property).2
  cases hfj : shares j.val with
  | none => simp [hfj] at hj
  | some σ =>
    rw [hfj] at hj; dsimp only at hj
    by_cases hok : Shamir.Feldman.verifyShare params g C_vec j.val σ
    · simp [hok]
    · exfalso; simp [hok] at hj

private theorem broadcast_delivered_of_map {n : ℕ} {M Out : Type} {dealer i : Fin n}
    {b : BroadcastState n M} {f : BroadcastOutput M → Out} (hf : Function.Injective f)
    {v : Option M} (h : Option.map f (b.onInput dealer i .poll).1 = some (f (.delivered v))) :
    b.outcome = some v := by
  obtain ⟨out, hpoll, hout⟩ := Option.map_eq_some_iff.mp h
  cases hf hout
  obtain ⟨v', hv', h'⟩ := outcome_of_poll_eq_some hpoll
  cases h'
  exact hv'

/-- A delivered commitment reply from `pollCommit` reflects `commitBcast.outcome`. -/
theorem commitOut_delivered_outcome {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (i : Fin n) (s : VSSNetState n F G t) {Cv : Option (Fin (t + 1) → G)}
    (h : (s.onInput dealer codec i .pollCommit).1 = some (.commitOut (.delivered Cv))) :
    s.commitBcast.outcome = some Cv :=
  broadcast_delivered_of_map (fun _ _ => VSSSubOut.commitOut.inj) h

/-- A delivered resolution reply from `pollResolve` reflects `resolveBcast.outcome`. -/
theorem resolveOut_delivered_outcome {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (i : Fin n) (s : VSSNetState n F G t) {rm? : Option (Fin n → Option F)}
    (h : (s.onInput dealer codec i .pollResolve).1 = some (.resolveOut (.delivered rm?))) :
    s.resolveBcast.outcome = some rm? :=
  broadcast_delivered_of_map (fun _ _ => VSSSubOut.resolveOut.inj) h

/-- `pollComplainMap i stN = some compl` guarantees every complaint outcome is latched and
equals `compl`. -/
theorem pollComplainMap_props {n : ℕ} {F G : Type} {t : ℕ} (i : Fin n)
    {stN : VSSNetState n F G t} {compl : Fin n → Option Bool}
    (h : pollComplainMap i stN = some compl) :
    (∀ k, (stN.complainBcast k).outcome.isSome) ∧
      compl = fun k => (stN.complainBcast k).outcome.getD none := by
  dsimp only [pollComplainMap] at h
  split_ifs at h with ha
  exact ⟨fun k => (ha k).2, (Option.some.inj h).symm⟩

private theorem smtState_input_send_idem (dom : ℕ → List Bool → Bool) (m : List Bool)
    (s : SmtState) :
    (SmtState.input dom 0 (.send m) (SmtState.input dom 0 (.send m) s).2).2 =
      (SmtState.input dom 0 (.send m) s).2 := by
  simp only [SmtState.input, ↓reduceIte]
  split_ifs <;> simp_all

/-- `sendSharesNet` preserves `commitBcast`, `complainBcast`, `resolveBcast`, `openBcast`, and
updates only `shareChan j` for `j ∈ ps`. -/
theorem sendSharesNet_fields {n : ℕ} (dealer : Fin n) {F G : Type} {t : ℕ}
    (codec : ShareCodec F) (σ : Fin n → F) (ps : List (Fin n))
    (net : VSSNetState n F G t) :
    let s' := sendSharesNet dealer codec σ ps net
    s'.commitBcast = net.commitBcast ∧
    s'.complainBcast = net.complainBcast ∧
    s'.resolveBcast = net.resolveBcast ∧
    s'.openBcast = net.openBcast ∧
    (∀ j, s'.shareChan j = if j ∈ ps then
      (SmtState.input (shareDom codec) 0 (.send (codec.enc (σ j))) (net.shareChan j)).2
      else net.shareChan j) := by
  induction ps generalizing net with
  | nil => simp [sendSharesNet]
  | cons a rest ih =>
    let net₁ := (net.onInput dealer codec dealer (.sendShare a (codec.enc (σ a)))).2
    have h1 : net₁ = { net with
        shareChan := Function.update net.shareChan a
          (SmtState.input (shareDom codec) 0 (.send (codec.enc (σ a))) (net.shareChan a)).2 } := by
      simp [net₁, VSSNetState.onInput]
    obtain ⟨hcb, hc, hr, ho, hs⟩ := ih net₁
    refine ⟨hcb.trans (by simp [h1]), hc.trans (by simp [h1]), hr.trans (by simp [h1]),
      ho.trans (by simp [h1]), fun j => ?_⟩
    rw [sendSharesNet, List.foldl_cons]
    change (sendSharesNet dealer codec σ rest net₁).shareChan j = _
    rw [hs j, h1]
    rcases eq_or_ne j a with rfl | hja
    · by_cases har : j ∈ rest
      · simp [har, smtState_input_send_idem]
      · simp [har]
    · simp only [List.mem_cons, hja, false_or, Function.update_of_ne hja]

/-- `flushSharesNet` preserves all four broadcast channels and every `shareChan` message. -/
theorem flushSharesNet_fields {n : ℕ} (dealer : Fin n) {F G : Type} {t : ℕ}
    (codec : ShareCodec F) (ps : List (Fin n)) (net : VSSNetState n F G t) :
    let s' := flushSharesNet dealer codec ps net
    s'.commitBcast = net.commitBcast ∧
    s'.complainBcast = net.complainBcast ∧
    s'.resolveBcast = net.resolveBcast ∧
    s'.openBcast = net.openBcast ∧
    (∀ j, (s'.shareChan j).msg = (net.shareChan j).msg) := by
  induction ps generalizing net with
  | nil => simp [flushSharesNet]
  | cons a rest ih =>
    let net₁ := (net.onInput dealer codec dealer (.flushShare a)).2
    have h1 : net₁.commitBcast = net.commitBcast ∧ net₁.complainBcast = net.complainBcast ∧
        net₁.resolveBcast = net.resolveBcast ∧ net₁.openBcast = net.openBcast ∧
        ∀ j, (net₁.shareChan j).msg = (net.shareChan j).msg := by
      refine ⟨by simp [net₁, VSSNetState.onInput], by simp [net₁, VSSNetState.onInput],
        by simp [net₁, VSSNetState.onInput], by simp [net₁, VSSNetState.onInput], fun j => ?_⟩
      simp only [net₁, VSSNetState.onInput, ↓reduceIte]
      rcases eq_or_ne j a with rfl | hja
      · simp only [Function.update_self, SmtState.input]; split_ifs <;> rfl
      · simp only [Function.update_of_ne hja]
    obtain ⟨hc, hco, hr, ho, hm⟩ := ih net₁
    obtain ⟨h1c, h1co, h1r, h1o, h1m⟩ := h1
    exact ⟨hc.trans h1c, hco.trans h1co, hr.trans h1r, ho.trans h1o, fun j => (hm j).trans (h1m j)⟩

/-- `VSSNetState.onInput` preserves `BroadcastStepRel` on `commitBcast`, `complainBcast`, and
`resolveBcast`. -/
theorem vssNet_onInput_broadcastStepRel {n : ℕ} {F G : Type} {t : ℕ}
    (dealer : Fin n) (codec : ShareCodec F) (i : Fin n) (x : VSSSubIn n F G t)
    (s : VSSNetState n F G t) :
    let s' := (s.onInput dealer codec i x).2
    BroadcastStepRel s.commitBcast s'.commitBcast ∧
      (∀ j, BroadcastStepRel (s.complainBcast j) (s'.complainBcast j)) ∧
      BroadcastStepRel s.resolveBcast s'.resolveBcast := by
  cases x with
  | sendCommit C_vec =>
    dsimp only [VSSNetState.onInput]
    exact ⟨broadcastStepRel_onInput dealer i (.broadcast C_vec) s.commitBcast,
      fun _ => SubmitLatchRel.refl _ _ _ _, SubmitLatchRel.refl _ _ _ _⟩
  | sendComplain b =>
    dsimp only [VSSNetState.onInput]
    refine ⟨SubmitLatchRel.refl _ _ _ _, fun j => ?_, SubmitLatchRel.refl _ _ _ _⟩
    rcases eq_or_ne j i with rfl | hji
    · simpa using broadcastStepRel_onInput j j (.broadcast b) (s.complainBcast j)
    · simp [Function.update_of_ne hji, SubmitLatchRel.refl]
  | sendResolve m =>
    dsimp only [VSSNetState.onInput]
    exact ⟨SubmitLatchRel.refl _ _ _ _, fun _ => SubmitLatchRel.refl _ _ _ _,
      broadcastStepRel_onInput dealer i (.broadcast m) s.resolveBcast⟩
  | sendOpen _ | pollCommit | pollComplain _ | pollResolve | pollOpen _ | recvShare =>
    dsimp only [VSSNetState.onInput]
    exact ⟨SubmitLatchRel.refl _ _ _ _, fun _ => SubmitLatchRel.refl _ _ _ _,
      SubmitLatchRel.refl _ _ _ _⟩
  | sendShare _ _ | flushShare _ =>
    dsimp [VSSNetState.onInput]
    split_ifs <;> exact ⟨SubmitLatchRel.refl _ _ _ _, fun _ => SubmitLatchRel.refl _ _ _ _,
      SubmitLatchRel.refl _ _ _ _⟩

/-- Corrupted-party `VSSNetState.onInput` never modifies honest parties' `complainBcast.submitted`,
or `commitBcast.submitted`/`resolveBcast.submitted` when `dealer ∉ C`. -/
theorem vssNet_onInput_ne_submitted {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) {C : Finset (Fin n)} {i : Fin n} (hi : i ∈ C)
    (x : VSSSubIn n F G t) (s : VSSNetState n F G t) :
    (∀ j ∉ C, ((s.onInput dealer codec i x).2.complainBcast j).submitted =
      (s.complainBcast j).submitted) ∧
    (dealer ∉ C →
      (s.onInput dealer codec i x).2.commitBcast.submitted = s.commitBcast.submitted ∧
      (s.onInput dealer codec i x).2.resolveBcast.submitted = s.resolveBcast.submitted) := by
  have hneD : dealer ∉ C → i ≠ dealer := fun hd he => hd (he ▸ hi)
  cases x with
  | sendComplain b =>
    refine ⟨fun j hj => ?_, fun _ => ⟨rfl, rfl⟩⟩
    have hji : i ≠ j := fun h => hj (h ▸ hi)
    simp [VSSNetState.onInput, Function.update_of_ne hji.symm]
  | sendCommit _ =>
    exact ⟨fun _ _ => rfl,
      fun hd => ⟨BroadcastState.onInput_submitted_of_ne (hneD hd) _ _, rfl⟩⟩
  | sendResolve _ =>
    exact ⟨fun _ _ => rfl,
      fun hd => ⟨rfl, BroadcastState.onInput_submitted_of_ne (hneD hd) _ _⟩⟩
  | sendOpen _ | pollCommit | pollComplain _ | pollResolve | pollOpen _ | recvShare =>
    exact ⟨fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
  | sendShare _ _ | flushShare _ =>
    dsimp [VSSNetState.onInput]
    split_ifs <;> exact ⟨fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- `stepPartyCheckPure` commutes with replacing `openReq`. -/
theorem stepPartyCheckPure_openReq {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (i : Fin n) (stH : VSSHybridState n F G params)
    (openReq : Fin n → Bool) (stN : VSSNetState n F G params.threshold) :
    stepPartyCheckPure dealer params g codec i { stH with openReq := openReq } stN =
      ({ (stepPartyCheckPure dealer params g codec i stH stN).1 with openReq := openReq },
        (stepPartyCheckPure dealer params g codec i stH stN).2) := by
  dsimp only [stepPartyCheckPure]
  by_cases hchk : stH.checked i
  · simp [hchk]
  · simp only [hchk, Bool.false_eq_true, ↓reduceIte]
    rcases (stN.onInput dealer codec i .pollCommit).1 with
      _ | ⟨⟨_ | ⟨Cv⟩⟩ | _ | _ | _ | _⟩ <;> try rfl
    rcases ((stN.onInput dealer codec i .pollCommit).2.onInput dealer codec i
        .recvShare).1 with _ | ⟨_ | w | _ | _ | _⟩ <;> try rfl
    dsimp only
    cases hd : codec.dec w with
    | none => dsimp only
    | some σ => dsimp only; split_ifs <;> rfl

/-- `stepFinishDealPure` leaves `stN` unchanged. -/
theorem stepFinishDealPure_snd {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (i : Fin n) (stH : VSSHybridState n F G params)
    (stN : VSSNetState n F G params.threshold) :
    (stepFinishDealPure dealer params g codec i stH stN).2 = stN := by
  dsimp only [stepFinishDealPure, VSSNetState.onInput]
  split_ifs
  · rfl
  · rcases (stN.commitBcast.onInput dealer i .poll).1 with _ | (_ | Cv) <;> try rfl
    cases pollComplainMap i stN with
    | none => rfl
    | some _ => dsimp only; split_ifs <;> rfl

/-- `stepFinishDealPure` commutes with replacing `openReq`. -/
theorem stepFinishDealPure_openReq {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (i : Fin n) (stH : VSSHybridState n F G params)
    (openReq : Fin n → Bool) (stN : VSSNetState n F G params.threshold) :
    stepFinishDealPure dealer params g codec i { stH with openReq := openReq } stN =
      ({ (stepFinishDealPure dealer params g codec i stH stN).1 with openReq := openReq },
        (stepFinishDealPure dealer params g codec i stH stN).2) := by
  dsimp only [stepFinishDealPure]
  by_cases hds : (stH.dealOut i).isSome
  · simp [hds]
  · simp only [hds, Bool.false_eq_true, ↓reduceIte]
    rcases (stN.onInput dealer codec i .pollCommit).1 with
      _ | ⟨⟨_ | ⟨Cv⟩⟩ | _ | _ | _ | _⟩ <;> try rfl
    cases pollComplainMap i (stN.onInput dealer codec i .pollCommit).2 with
    | none => rfl
    | some compl =>
      by_cases hnc : (!hasComplaint compl) = true
      · simp [hnc]
      · simp only [hnc, Bool.false_eq_true, ↓reduceIte, finishDealOfReplies]
        rcases ((stN.onInput dealer codec i .pollCommit).2.onInput dealer codec i
            .pollResolve).1 with _ | ⟨_ | _ | _ | ⟨_ | rm⟩ | _⟩ <;> try rfl
        by_cases hval : validResMap params g Cv compl rm <;> simp [hval]

/-- `stepFinishDealPure` leaves all non-`i` party fields and non-target dealer fields unchanged,
and modifies `partyShare i` only when `(stN.complainBcast i).outcome = some (some true)`. -/
theorem stepFinishDealPure_fields {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (i : Fin n) (stH : VSSHybridState n F G params)
    (stN : VSSNetState n F G params.threshold) :
    let h' := (stepFinishDealPure dealer params g codec i stH stN).1
    h'.dealerSent = stH.dealerSent ∧ h'.dealerResolved = stH.dealerResolved ∧
    h'.dealerInput = stH.dealerInput ∧ h'.dealerRand = stH.dealerRand ∧
    h'.checked = stH.checked ∧ h'.openReq = stH.openReq ∧ h'.openSent = stH.openSent ∧
    h'.openOut = stH.openOut ∧ (∀ j ≠ i, h'.dealOut j = stH.dealOut j ∧
      h'.dealCommit j = stH.dealCommit j ∧ h'.partyShare j = stH.partyShare j) ∧
    (h'.partyShare i ≠ stH.partyShare i → (stN.complainBcast i).outcome = some (some true)) := by
  dsimp only [stepFinishDealPure]
  split_ifs
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, nofun⟩
  · rcases (stN.onInput dealer codec i .pollCommit).1 with
      _ | ⟨⟨_ | ⟨Cv⟩⟩ | _ | _ | _ | _⟩ <;>
      try exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun _ _ => ⟨rfl, rfl, rfl⟩, fun h => absurd rfl h⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hji => by
        simp [Function.update_of_ne hji], fun h => absurd rfl h⟩
    · cases hpc' : pollComplainMap i (stN.onInput dealer codec i .pollCommit).2 with
      | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          fun _ _ => ⟨rfl, rfl, rfl⟩, fun h => absurd rfl h⟩
      | some compl =>
        dsimp only; split_ifs with hnc
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hji => by
            simp [Function.update_of_ne hji], fun h => absurd rfl h⟩
        · obtain ⟨hks, hcompl⟩ := pollComplainMap_props i hpc'
          dsimp only [finishDealOfReplies]
          rcases ((stN.onInput dealer codec i .pollCommit).2.onInput dealer codec i
              .pollResolve).1 with _ | ⟨_ | _ | _ | ⟨_ | rm⟩ | _⟩ <;>
            try exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              fun _ _ => ⟨rfl, rfl, rfl⟩, fun h => absurd rfl h⟩
          · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hji => by
              simp [Function.update_of_ne hji], fun h => absurd rfl h⟩
          · dsimp only; split_ifs with hval hct
            · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hji => by
                simp [Function.update_of_ne hji], fun _ => ?_⟩
              obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hks i)
              have hc' : (stN.complainBcast i).outcome.getD none = some true := by
                rw [hcompl] at hct; simpa [VSSNetState.onInput] using hct
              dsimp [VSSNetState.onInput] at hv
              rw [hv, Option.getD_some] at hc'
              exact hv.trans (congrArg some hc')
            · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hji => by
                simp [Function.update_of_ne hji], fun h => by simp at h⟩
            · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hji => by
                simp [Function.update_of_ne hji], fun h => absurd rfl h⟩

end Cslib.Crypto.Protocols.UC.UCVSS
