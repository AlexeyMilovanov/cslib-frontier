/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Byzantine.Basic
public import CslibFrontier.Foundations.Data.Finset.UniqueElem
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.Fintype.EquivFin

/-!
# Two-round rotating-king protocol and multivalued-to-binary reduction steps

The recursive oral messages protocol
(`CslibFrontier.Computability.Distributed.Byzantine.RecursiveOralMessages`) solves synchronous
Byzantine agreement for `n > 3t` in `t + 1` rounds by relaying full trees of depth `t + 1`, so its
message size grows exponentially in `t`. This module lands two polynomial-communication synchronous
protocol steps toward `#7210` (`#3261`) in `Cslib.Distributed.Byzantine`:

1. **Two-round rotating-king protocol step (`phaseKing`, after
   [Berman and Garay][BermanGaray1989]):** a `2 * (t + 1)`-round deterministic protocol over any
   `[DecidableEq V]` for `4 * t < Fintype.card P` in which **every point-to-point message is a
   single value of `V`** (`Msg = V`) and each process stores three fields (`PhaseKingState V`).
   Primary-source locator verification against the paywalled `[BermanGaray1989]` proceedings text,
   inventory registration, and the 3-round-per-phase `3 * t < n` extension of
   [Berman, Garay and Perry][BermanGarayPerry1989] remain open under `#7210`. Given an injective
   schedule `kings : Fin (t + 1) ↪ P` of `t + 1` phase kings:
   * In round `2 * k` (universal broadcast), every process broadcasts its current estimate `est`.
     Because `4 * t < n` implies `n < 2 * (n - 2 * t)`, at most one value `x : V` appears at least
     `n - 2 * t` times (and a fortiori at most one appears at least `n - t` times). Each process
     records `kingProposal` (`x` if some `x` has multiplicity `≥ n - 2 * t`, else `est`) and
     `overwhelming` (`some x` if some `x` has multiplicity `≥ n - t`, else `none`).
   * In round `2 * k + 1` (king tie-break), `kings k` broadcasts its `kingProposal`, and every
     process updates `est` to `x` when `overwhelming = some x` and to the value received from
     `kings k` otherwise.

   Unanimity among correct processes persists across every phase whenever `2 * t < n`
   (`phaseKing_persists`), even if `kings k` is faulty and equivocates. By the pigeonhole
   principle at least one of the `t + 1` distinct kings is correct, and in its phase all correct
   processes converge to that king's proposal whenever `4 * t < n`
   (`phaseKing_converges_of_notMem`): if any correct process had `overwhelming = some x`
   (`multiplicity ≥ n - t`), at least `n - 2 * t` correct processes broadcast `x`, so the correct
   king also saw `multiplicity ≥ n - 2 * t` and proposed `x`. The threshold `4 * t < n` is sharp
   for this 2-round phase structure: on `Fin 4` with `t = 1`, `phaseKing` fails for every king
   schedule and round bound (`phaseKing_fails_four_one`), because a single traitor can create a
   `2`-versus-`2` tie at `n - 2 * t = 2` for an honest king while giving another honest process
   multiplicity `n - t = 3`.

2. **Multivalued-to-binary reduction step (`turpinCoan`, after
   [Turpin and Coan, §§2–3, pp. 74–75][TurpinCoan1984]):** given any `R₀`-round binary protocol
   `πBool : Protocol P SBool MBool` solving `SolvesByzantineAgreement t R₀`,
   `turpinCoan t default πBool` solves multivalued Byzantine agreement over any `[DecidableEq V]`
   in `R₀ + 2` rounds for **all** `3 * t < Fintype.card P` (`turpinCoan_solvesByzantineAgreement`),
   sending `V`-values in **round 1 only** (`turpinCoan_valueMessagesSent_eq`). Verified against the
   published IPL text (`§§1–4, pp. 73–75` in `manual/sources.md`); inventory registration remains
   open under `#7210` pending an outside-fleet source check:
   * In round 1 (`r = 0`), every process broadcasts its initial value `input : V` and marks itself
     `perplexed` if `2 * #{j | heard j = input} ≤ n + t` (the exact integer-multiplied form of
     `#{j | heard j ≠ input} ≥ (n - t) / 2` in `[TurpinCoan1984]`, §2, p. 74).
   * In round 2 (`r = 1`), every process broadcasts its 1-bit `perplexed : Bool` flag, sets
     `alert := decide (n - 2 * t ≤ #{j | perp j = true})`, records as `candidate` the unique value
     vouched for by more than `t` non-perplexed senders (`uniqueAboveOn ... (t + 1)`), and
     initializes `πBool` on `alert`.
   * Rounds `3` through `R₀ + 2` run `πBool`; processes decide `default` when `πBool` outputs
     `true` and `candidate` when `πBool` outputs `false`.

### Model and threshold notes

* **Shared synchronous model (`SyncProtocol`):** both `phaseKing` and `turpinCoan` are defined
  directly as `Cslib.Distributed.Byzantine.SyncProtocol P V V State Msg`, so `phaseKing (V := Bool)`
  is already a binary `Protocol` without any adapter and the `2 ≤ n ≤ 3t` impossibility bound over
  any `[Nontrivial V]` comes directly from `SyncProtocol.not_solvesByzantineAgreement`.
* **Exact threshold and self-message conventions:** `phaseKing` uses `n - 2 * t` for the king's
  proposal threshold and `n - t` for the overwhelming-majority lock (`uniqueAboveOn` returns `none`
  if multiple values tie above threshold, which cannot occur when `4 * t < n`). In `turpinCoan`,
  `2 * count(input) ≤ n + t` expresses `[TurpinCoan1984]` §2's rational threshold
  `count(other) ≥ (n - t) / 2` without division, self-messages in `SyncProtocol` fill local
  `v(j)` and `p(j)` slots for correct processes (so `turpinCoan_valueMessagesSent_eq` counts all
  `(n - |F|) * n` round-1 transmissions), and `candidate` is evaluated uniformly via
  `uniqueAboveOn {j | perp j = false} (t + 1) heard` on both content and perplexed processes
  (matching §2–§3's majority vote when `alert = false`; §4's optional 1-round `2T + 5` variant for
  biased binary protocols is not formalized).

## Main definitions

* `Cslib.Distributed.Byzantine.uniqueAboveOn`: unique value on a finite domain meeting a
  multiplicity threshold `k`.
* `Cslib.Distributed.Byzantine.PhaseKingState`: three-field local state of `phaseKing`.
* `Cslib.Distributed.Byzantine.phaseKing`: 2-round-per-phase rotating-king protocol step toward
  `#7210` (`Msg = V`, `4 * t < Fintype.card P`).
* `Cslib.Distributed.Byzantine.TurpinCoanMsg`, `Cslib.Distributed.Byzantine.TurpinCoanState`:
  message sum and local state of `turpinCoan`.
* `Cslib.Distributed.Byzantine.turpinCoan`: `(R₀ + 2)`-round multivalued-to-binary reduction step
  toward `#7210` (after `[TurpinCoan1984]`, §§2–3).
* `Cslib.Distributed.Byzantine.turpinCoanValueMessagesSent`: count of value-bearing messages
  emitted by correct processes over `R` rounds of `turpinCoan`.

## Main results

* `Cslib.Distributed.Byzantine.uniqueAboveOn_eq_some_iff`,
  `Cslib.Distributed.Byzantine.uniqueAboveOn_eq_some_iff_of_lt_two_mul`: uniqueness and strict
  majority characterizations of `uniqueAboveOn`.
* `Cslib.Distributed.Byzantine.phaseKing_persists`: unanimity among correct processes persists
  across every 2-round phase whenever `2 * t < Fintype.card P`.
* `Cslib.Distributed.Byzantine.phaseKing_converges_of_notMem`: a phase with a correct king brings
  all correct processes to the same estimate whenever `4 * t < Fintype.card P`.
* `Cslib.Distributed.Byzantine.phaseKing_solvesByzantineAgreement`: protocol-correctness step
  toward `#7210` showing `phaseKing` solves multivalued Byzantine agreement in `R ≥ 2 * (t + 1)`
  rounds whenever `4 * t < Fintype.card P`.
* `Cslib.Distributed.Byzantine.exists_polyMsg_solvesByzantineAgreement`: single-value-message
  protocol existence step toward `#7210` for `4 * t < Fintype.card P` in `R ≥ 2 * (t + 1)` rounds.
* `Cslib.Distributed.Byzantine.phaseKing_fails_four_one`: 2-round `phaseKing` fails on `Fin 4`
  against `1` fault for every king schedule and round bound `R`.
* `Cslib.Distributed.Byzantine.turpinCoan_solvesByzantineAgreement`: reduction step toward `#7210`
  showing `turpinCoan` solves multivalued Byzantine agreement in `R₀ + 2` rounds for all
  `3 * t < Fintype.card P`.
* `Cslib.Distributed.Byzantine.turpinCoan_valueMessagesSent_eq`: across `R + 1` rounds of
  `turpinCoan`, correct processes transmit `(Fintype.card P - F.card) * Fintype.card P`
  value-bearing messages (round 1 only).

## References

* [P. Berman, J. A. Garay, *Asymptotically optimal distributed consensus (extended
  abstract)*][BermanGaray1989]
* [P. Berman, J. A. Garay, K. J. Perry, *Towards optimal distributed
  consensus*][BermanGarayPerry1989]
* [R. Turpin, B. A. Coan, *Extending binary Byzantine agreement to multivalued Byzantine
  agreement*][TurpinCoan1984]
-/

public section

namespace Cslib.Distributed.Byzantine

open Finset

/-! ### Unique threshold extraction -/

/-- Return `some v` when `v` is the unique value in `dom.image f` whose multiplicity on `dom` is
at least `k`, and `none` otherwise. -/
@[expose] def uniqueAboveOn {P V : Type*} [DecidableEq V] (dom : Finset P) (k : ℕ) (f : P → V) :
    Option V :=
  ((dom.image f).filter fun v => k ≤ (dom.filter fun p => f p = v).card).uniqueElem?

/-- For `1 ≤ k`, `uniqueAboveOn dom k f = some v` if and only if `v` appears at least `k` times on
`dom` and every value appearing at least `k` times on `dom` equals `v`. -/
theorem uniqueAboveOn_eq_some_iff {P V : Type*} [DecidableEq V] {dom : Finset P} {k : ℕ}
    (hk : 1 ≤ k) {f : P → V} {v : V} :
    uniqueAboveOn dom k f = some v ↔
      k ≤ (dom.filter fun p => f p = v).card ∧
        ∀ w, k ≤ (dom.filter fun p => f p = w).card → w = v := by
  have hmem (w : V) :
      w ∈ (dom.image f).filter (fun w => k ≤ (dom.filter fun p => f p = w).card) ↔
        k ≤ (dom.filter fun p => f p = w).card := by
    simp only [Finset.mem_filter, Finset.mem_image, and_iff_right_iff_imp]
    exact fun hw => (Finset.card_pos.1 (lt_of_lt_of_le hk hw)).imp fun _ => Finset.mem_filter.1
  rw [uniqueAboveOn, Finset.uniqueElem?_eq_some_iff, Finset.ext_iff]
  simp only [hmem, Finset.mem_singleton]
  exact ⟨fun h => ⟨(h v).2 rfl, fun w hw => (h w).1 hw⟩,
    fun ⟨hv, huniq⟩ w => ⟨huniq w, fun hw => hw ▸ hv⟩⟩

/-- When `dom.card < 2 * k`, at most one value can appear `k` times on `dom`, so
`uniqueAboveOn dom k f = some v` holds precisely when `v` has multiplicity at least `k`. -/
theorem uniqueAboveOn_eq_some_iff_of_lt_two_mul {P V : Type*} [DecidableEq V] {dom : Finset P}
    {k : ℕ} (hdom : dom.card < 2 * k) {f : P → V} {v : V} :
    uniqueAboveOn dom k f = some v ↔ k ≤ (dom.filter fun p => f p = v).card := by
  classical
  rw [uniqueAboveOn_eq_some_iff (by omega)]
  exact ⟨And.left, fun hv => ⟨hv, fun w hw => by finset_card⟩⟩

private theorem card_filter_le_of_eqOn_sdiff {P V : Type*} [Fintype P] [DecidableEq P]
    [DecidableEq V] {F : Finset P} {m g : P → V} (h : ∀ j ∉ F, m j = g j) (v : V) :
    ((univ \ F).filter fun j => g j = v).card ≤ (univ.filter fun j => m j = v).card :=
  Finset.card_le_card fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_sdiff] at hj ⊢
    exact ⟨hj.1.1, (h j hj.1.2).trans hj.2⟩

/-- If `m` agrees with `g` outside `F`, the occurrences of `v` under `m` on `univ` are bounded by
its occurrences under `g` on `univ \ F` plus `F.card`. -/
theorem card_filter_le_sdiff_add {P V : Type*} [Fintype P] [DecidableEq P]
    [DecidableEq V] {F : Finset P} {m g : P → V} (h : ∀ j ∉ F, m j = g j) (v : V) :
    (univ.filter fun j => m j = v).card ≤
      ((univ \ F).filter fun j => g j = v).card + F.card := by
  refine (Finset.card_le_card fun j hj => ?_).trans (Finset.card_union_le _ _)
  obtain ⟨hu, hmj⟩ := Finset.mem_filter.1 hj
  exact if hjF : j ∈ F then Finset.mem_union_right _ hjF else
    Finset.mem_union_left _
      (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hu, hjF⟩, (h j hjF).symm.trans hmj⟩)

/-! ### Two-round rotating-king protocol step (`4 * t < n`) -/

/-- Local state of a process in the 2-round-per-phase `phaseKing` protocol: its current estimate
`est`, the tie-break value `kingProposal` it would broadcast as phase king in the second round of
the current phase, and the `overwhelming` value (if any) seen with multiplicity at least `n - t` in
the first round of the current phase. -/
structure PhaseKingState (V : Type*) where
  /-- Current decision estimate. -/
  est : V
  /-- Value proposed as phase king in round `2 * k + 1` (`multiplicity ≥ n - 2 * t`, else `est`). -/
  kingProposal : V
  /-- Unique value received at least `n - t` times in round `2 * k`, if any. -/
  overwhelming : Option V
  deriving @[expose] DecidableEq

section PhaseKing

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

/-- Two-round-per-phase rotating-king protocol step toward `#7210` (after
[Berman and Garay][BermanGaray1989]; primary-source locator verification and the 3-round-per-phase
`3 * t < n` extension of [Berman, Garay and Perry][BermanGarayPerry1989] remain open under `#7210`).

Runs `t + 1` two-round phases indexed by `kings : Fin (t + 1) ↪ P`, with every point-to-point
message a single element of `V`:
* **Round `2 * k` (`r % 2 = 0`, `r / 2 = k < t + 1`):** every process broadcasts `s.est`, sets
  `kingProposal` to the unique value of multiplicity `≥ n - 2 * t` (defaulting to `s.est`), and
  sets `overwhelming` to the unique value of multiplicity `≥ n - t` (if any).
* **Round `2 * k + 1` (`r % 2 = 1`, `r / 2 = k < t + 1`):** `kings ⟨k, hk⟩` broadcasts
  `s.kingProposal` (other processes send `s.est`), and every process sets `est` to
  `s.overwhelming.getD (m (kings ⟨k, hk⟩))`.
* **Rounds `≥ 2 * (t + 1)`:** local states freeze. -/
@[expose] def phaseKing (t : ℕ) (kings : Fin (t + 1) ↪ P) :
    SyncProtocol P V V (PhaseKingState V) V where
  init _ v := ⟨v, v, none⟩
  send r i s _ :=
    if hk : r / 2 < t + 1 then
      if r % 2 = 0 then s.est
      else if i = kings ⟨r / 2, hk⟩ then s.kingProposal else s.est
    else s.est
  update r _ s m :=
    if hk : r / 2 < t + 1 then
      if r % 2 = 0 then
        { est := s.est
          kingProposal := (uniqueAboveOn univ (Fintype.card P - 2 * t) m).getD s.est
          overwhelming := uniqueAboveOn univ (Fintype.card P - t) m }
      else
        { s with est := s.overwhelming.getD (m (kings ⟨r / 2, hk⟩)) }
    else s
  output _ s := s.est

private theorem phaseKing_step_even {t : ℕ} (kings : Fin (t + 1) ↪ P) (F : Finset P)
    (adv : ℕ → P → P → V) (x : P → V) {k : ℕ} (hk : k < t + 1) (i : P) :
    (phaseKing t kings).state F adv x (2 * k + 1) i =
      let s := (phaseKing t kings).state F adv x (2 * k) i
      let m : P → V := fun j =>
        if j ∈ F then adv (2 * k) j i else ((phaseKing t kings).state F adv x (2 * k) j).est
      { est := s.est
        kingProposal := (uniqueAboveOn univ (Fintype.card P - 2 * t) m).getD s.est
        overwhelming := uniqueAboveOn univ (Fintype.card P - t) m } := by
  simp only [SyncProtocol.state, phaseKing, Nat.mul_div_right _ Nat.zero_lt_two, hk,
    ↓reduceDIte, Nat.mul_mod_right, ↓reduceIte]

private theorem phaseKing_step_odd {t : ℕ} (kings : Fin (t + 1) ↪ P) (F : Finset P)
    (adv : ℕ → P → P → V) (x : P → V) {k : ℕ} (hk : k < t + 1) (i : P) :
    ((phaseKing t kings).state F adv x (2 * (k + 1)) i).est =
      let s := (phaseKing t kings).state F adv x (2 * k + 1) i
      let king := kings ⟨k, hk⟩
      s.overwhelming.getD (if king ∈ F then adv (2 * k + 1) king i
        else ((phaseKing t kings).state F adv x (2 * k + 1) king).kingProposal) := by
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
  simp only [SyncProtocol.state, phaseKing, show (2 * k + 1) / 2 = k by omega, hk,
    ↓reduceDIte, show (2 * k + 1) % 2 ≠ 0 by omega, ↓reduceIte]

/-- Unanimity persistence for `phaseKing`: across any phase `k < t + 1` (even when
`kings ⟨k, hk⟩ ∈ F` equivocates arbitrarily), if `F.card ≤ t`, `2 * t < Fintype.card P`, and all
correct processes enter phase `k` with `est = v`, then all correct processes finish phase `k` with
`est = v`. -/
theorem phaseKing_persists {t : ℕ} (kings : Fin (t + 1) ↪ P) {F : Finset P} (hF : F.card ≤ t)
    (hn : 2 * t < Fintype.card P) (adv : ℕ → P → P → V) (x : P → V) {k : ℕ} (hk : k < t + 1)
    {v : V} (huniv : ∀ p ∉ F, ((phaseKing t kings).state F adv x (2 * k) p).est = v) :
    ∀ i ∉ F, ((phaseKing t kings).state F adv x (2 * (k + 1)) i).est = v := by
  intro i _
  rw [phaseKing_step_odd kings F adv x hk i, phaseKing_step_even kings F adv x hk i]
  dsimp only
  set m : P → V := fun j =>
    if j ∈ F then adv (2 * k) j i else ((phaseKing t kings).state F adv x (2 * k) j).est
  have hover : uniqueAboveOn univ (Fintype.card P - t) m = some v := by
    rw [uniqueAboveOn_eq_some_iff_of_lt_two_mul (by finset_card)]
    have hsub : univ \ F ⊆ univ.filter (fun j => m j = v) := fun j hj => by
      simp [m, (Finset.mem_sdiff.1 hj).2, huniv j (Finset.mem_sdiff.1 hj).2]
    finset_card
  rw [hover, Option.getD_some]

/-- Honest-king convergence for `phaseKing`: if `F.card ≤ t`, `4 * t < Fintype.card P`, and the
king `kings k` of phase `k` is correct (`kings k ∉ F`), then all correct processes end phase `k`
with the same estimate (namely `kings k`'s `kingProposal` from round `2 * k`). -/
theorem phaseKing_converges_of_notMem {t : ℕ} (kings : Fin (t + 1) ↪ P) {F : Finset P}
    (hF : F.card ≤ t) (hn : 4 * t < Fintype.card P) (adv : ℕ → P → P → V) (x : P → V)
    (k : Fin (t + 1)) (hking : kings k ∉ F) :
    ∀ i ∉ F, ((phaseKing t kings).state F adv x (2 * (k.val + 1)) i).est =
      ((phaseKing t kings).state F adv x (2 * k.val + 1) (kings k)).kingProposal := by
  intro i _
  rw [phaseKing_step_odd kings F adv x k.isLt i, phaseKing_step_even kings F adv x k.isLt i]
  simp only [Fin.eta, hking, ↓reduceIte]
  set mi : P → V := fun j =>
    if j ∈ F then adv (2 * k.val) j i
    else ((phaseKing t kings).state F adv x (2 * k.val) j).est
  cases hover : uniqueAboveOn univ (Fintype.card P - t) mi with
  | none => rfl
  | some v =>
    rw [uniqueAboveOn_eq_some_iff_of_lt_two_mul (by finset_card)] at hover
    -- At least `n - 2 * t` correct processes broadcast `v`, so the correct king sees `≥ n - 2 * t`.
    rw [Option.getD_some, phaseKing_step_even kings F adv x k.isLt (kings k)]
    dsimp only
    set mk : P → V := fun j =>
      if j ∈ F then adv (2 * k.val) j (kings k)
      else ((phaseKing t kings).state F adv x (2 * k.val) j).est
    have hmi := card_filter_le_sdiff_add (F := F) (m := mi)
      (g := fun j => ((phaseKing t kings).state F adv x (2 * k.val) j).est)
      (fun j hj => by simp only [mi, hj, ↓reduceIte]) v
    have hmk := card_filter_le_of_eqOn_sdiff (F := F) (m := mk)
      (g := fun j => ((phaseKing t kings).state F adv x (2 * k.val) j).est)
      (fun j hj => by simp only [mk, hj, ↓reduceIte]) v
    have hk_over : uniqueAboveOn univ (Fintype.card P - 2 * t) mk = some v := by
      rw [uniqueAboveOn_eq_some_iff_of_lt_two_mul (by finset_card)]
      omega
    rw [hk_over, Option.getD_some]

private theorem phaseKing_persists_from {t : ℕ} (kings : Fin (t + 1) ↪ P) {F : Finset P}
    (hF : F.card ≤ t) (hn : 2 * t < Fintype.card P) (adv : ℕ → P → P → V) (x : P → V) {v : V}
    {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ t + 1)
    (huniv : ∀ p ∉ F, ((phaseKing t kings).state F adv x (2 * k) p).est = v) :
    ∀ i ∉ F, ((phaseKing t kings).state F adv x (2 * m) i).est = v := by
  induction m, hkm using Nat.le_induction with
  | base => exact huniv
  | succ m _ ih => exact phaseKing_persists kings hF hn adv x (by omega) (ih (by omega))

/-- `phaseKing` freezes local states once all `t + 1` two-round phases have completed
(`2 * (t + 1) ≤ R`). -/
theorem phaseKing_state_eq_of_le {t : ℕ} (kings : Fin (t + 1) ↪ P) (F : Finset P)
    (adv : ℕ → P → P → V) (x : P → V) {R : ℕ} (hR : 2 * (t + 1) ≤ R) :
    (phaseKing t kings).state F adv x R = (phaseKing t kings).state F adv x (2 * (t + 1)) := by
  induction R, hR using Nat.le_induction with
  | base => rfl
  | succ r hr ih =>
    funext i
    simpa only [SyncProtocol.state, phaseKing, show ¬r / 2 < t + 1 by omega,
      ↓reduceDIte] using congrFun ih i

/-- Protocol-correctness step toward `#7210` (after [Berman and Garay][BermanGaray1989];
primary-source check, inventory registration, and the 3-round-per-phase `3 * t < n` extension of
[Berman, Garay and Perry][BermanGarayPerry1989] remain open under `#7210`): whenever
`4 * t < Fintype.card P` and `2 * (t + 1) ≤ R`, `phaseKing t kings` solves multivalued Byzantine
agreement against at most `t` faults in `R` rounds with single-value messages (`Msg = V`). -/
theorem phaseKing_solvesByzantineAgreement {t : ℕ} (kings : Fin (t + 1) ↪ P)
    (hn : 4 * t < Fintype.card P) {R : ℕ} (hR : 2 * (t + 1) ≤ R) :
    (phaseKing t kings (V := V)).SolvesByzantineAgreement t R where
  agreement F hF adv x i hi j hj := by
    rw [SyncProtocol.decision, SyncProtocol.decision,
      phaseKing_state_eq_of_le kings F adv x hR]
    change ((phaseKing t kings).state F adv x (2 * (t + 1)) i).est =
      ((phaseKing t kings).state F adv x (2 * (t + 1)) j).est
    -- Among `t + 1` distinct kings, at least one lies outside `F` (`F.card ≤ t`).
    obtain ⟨k, hk⟩ : ∃ k : Fin (t + 1), kings k ∉ F := by
      by_contra! hall
      have hsub : univ.map kings ⊆ F := fun p hp =>
        (Finset.mem_map.1 hp).elim fun k ⟨_, hk⟩ => hk ▸ hall k
      finset_card
    have hconv := phaseKing_converges_of_notMem kings hF hn adv x k hk
    have hpers := phaseKing_persists_from kings hF (by omega) adv x
      (Nat.succ_le_of_lt k.isLt) le_rfl hconv
    exact (hpers i hi).trans (hpers j hj).symm
  validity F hF adv x v hv i hi := by
    rw [SyncProtocol.decision, phaseKing_state_eq_of_le kings F adv x hR]
    exact phaseKing_persists_from kings hF (by omega) adv x (Nat.zero_le (t + 1)) le_rfl hv i hi

end PhaseKing

/-- Single-value-message existence step toward `#7210` (after [Berman and Garay][BermanGaray1989];
primary-source check and the 3-round-per-phase `3 * t < n` extension of
[Berman, Garay and Perry][BermanGarayPerry1989] remain open under `#7210`): whenever
`4 * t < Fintype.card P` and `2 * (t + 1) ≤ R`, there exists a synchronous protocol over `V` with
constant-field local state `PhaseKingState V` and message alphabet `V` itself
(`2 * (t + 1) * (|P| - |F|) * |P|` honest point-to-point transmissions across the `2 * (t + 1)`
active rounds) solving `t`-resilient Byzantine agreement in `R` rounds. -/
theorem exists_polyMsg_solvesByzantineAgreement {P : Type*} [Fintype P] [DecidableEq P]
    (V : Type*) {t R : ℕ} (hn : 4 * t < Fintype.card P) (hR : 2 * (t + 1) ≤ R) :
    ∃ π : SyncProtocol P V V (PhaseKingState V) V, π.SolvesByzantineAgreement t R := by
  classical
  let kings : Fin (t + 1) ↪ P :=
    (Fin.castLEEmb (by omega)).trans (Fintype.equivFin P).symm.toEmbedding
  exact ⟨phaseKing t kings, phaseKing_solvesByzantineAgreement kings hn hR⟩

/-! ### Sharpness of `4 * t < n` for 2-round Phase-King (`Fin 4, t = 1`) -/

private def mkTwoKings (k₀ k₁ : Fin 4) (h : k₀ ≠ k₁) : Fin 2 ↪ Fin 4 where
  toFun i := if i = 0 then k₀ else k₁
  inj' := by
    revert k₀ k₁ h
    decide

private def thirdHonest (k₀ k₁ : Fin 4) : Fin 4 :=
  if k₀ ≠ 0 ∧ k₁ ≠ 0 then 0
  else if k₀ ≠ 1 ∧ k₁ ≠ 1 then 1
  else 2

/-- Sharpness of `4 * t < n` for two-round `phaseKing`: on `Fin 4` with `t = 1` (`4 * t = n`,
contrasting with `om1` and `om`, which succeed on `Fin 4` using 2-round relay vectors/trees),
`phaseKing 1 kings` fails to solve 1-fault Byzantine agreement for **every** king schedule
`kings : Fin 2 ↪ Fin 4` and **every** round bound `R`.

In phase 0, faulty `kings 1` creates a `2`-versus-`2` tie (`multiplicity = n - 2 * t = 2`) at the
honest king `kings 0` while giving another honest process `p` multiplicity `n - t = 3` for the
opposite bit; in phase 1, `kings 1` is the phase king and equivocates to split `kings 0` and `p`. -/
theorem phaseKing_fails_four_one (kings : Fin 2 ↪ Fin 4) (R : ℕ) :
    ¬ (phaseKing 1 kings (V := Bool)).SolvesByzantineAgreement 1 R := by
  intro hsolves
  have hne : kings 0 ≠ kings 1 := kings.injective.ne (by decide)
  have hkings : kings = mkTwoKings (kings 0) (kings 1) hne := by
    ext ⟨_ | _ | _, h⟩
    exacts [rfl, rfl, absurd h (by omega)]
  let p := thirdHonest (kings 0) (kings 1)
  let F : Finset (Fin 4) := {kings 1}
  let x : Fin 4 → Bool := fun i => decide (i ≠ kings 0)
  let adv : ℕ → Fin 4 → Fin 4 → Bool := fun r _ i => if r = 2 then true else decide (i = p)
  have hmin (i : Fin 4) : (phaseKing 1 kings).decision F adv x R i =
      (phaseKing 1 kings).decision F adv x (min R 4) i := by
    rcases le_or_gt 4 R with hR | hR
    · simp [SyncProtocol.decision, Nat.min_eq_right hR,
        phaseKing_state_eq_of_le kings F adv x hR, phaseKing_state_eq_of_le kings F adv x le_rfl]
    · rw [Nat.min_eq_left hR.le]
  let r' : Fin 5 := ⟨min R 4, by omega⟩
  have hsuff : ∀ (k₀ k₁ : Fin 4) (h : k₀ ≠ k₁) (r : Fin 5),
      ({k₁} : Finset (Fin 4)).card ≤ 1 ∧ k₀ ∉ ({k₁} : Finset (Fin 4)) ∧
      thirdHonest k₀ k₁ ∉ ({k₁} : Finset (Fin 4)) ∧
      (phaseKing 1 (mkTwoKings k₀ k₁ h)).decision {k₁}
        (fun rd _ i => if rd = 2 then true else decide (i = thirdHonest k₀ k₁))
        (fun i => decide (i ≠ k₀)) r.val k₀ ≠
      (phaseKing 1 (mkTwoKings k₀ k₁ h)).decision {k₁}
        (fun rd _ i => if rd = 2 then true else decide (i = thirdHonest k₀ k₁))
        (fun i => decide (i ≠ k₀)) r.val (thirdHonest k₀ k₁) := by
    decide
  obtain ⟨hF, hk₀, hp, hdis⟩ := hsuff (kings 0) (kings 1) hne r'
  rw [← hkings] at hdis
  exact hdis (hmin (kings 0) ▸ hmin p ▸ hsolves.agreement F hF adv x (kings 0) hk₀ p hp)

/-! ### Multivalued-to-binary reduction step (`3 * t < n`) -/

/-- Messages sent by `turpinCoan`: an initial domain value `val` in round 1, a 1-bit `perplexed`
flag in round 2, and messages `bin` of the underlying binary protocol in rounds `3` onward. -/
inductive TurpinCoanMsg (V MBool : Type*) where
  /-- Round 1: broadcast of the process's initial value in `V`. -/
  | val (v : V)
  /-- Round 2: 1-bit flag indicating whether the sender was perplexed after round 1. -/
  | perplexed (b : Bool)
  /-- Rounds `≥ 3`: message of the underlying binary Byzantine agreement protocol. -/
  | bin (m : MBool)
  deriving @[expose] DecidableEq

/-- Whether a `TurpinCoanMsg` carries an element of the value domain `V`. -/
@[expose] def TurpinCoanMsg.isVal {V MBool : Type*} : TurpinCoanMsg V MBool → Bool
  | .val _ => true
  | _ => false

/-- Local state of a process in `turpinCoan`. -/
structure TurpinCoanState (P V SBool : Type*) where
  /-- The process's initial input value. -/
  input : V
  /-- `heard j`: the value received from `j` in round 1. -/
  heard : P → V
  /-- Whether this process was perplexed after round 1 (`2 * count(input) ≤ n + t`). -/
  perplexed : Bool
  /-- Candidate value endorsed by more than `t` non-perplexed senders after round 2. -/
  candidate : V
  /-- Local state of the underlying binary protocol from round 3 onward. -/
  binState : SBool

section TurpinCoan

variable {P V SBool MBool : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

/-- Decode the `perplexed` flag carried by a round-2 `TurpinCoanMsg`, defaulting to `false`. -/
@[expose] def turpinCoanPerp {V MBool : Type*} : TurpinCoanMsg V MBool → Bool
  | .perplexed b => b
  | _ => false

@[simp] theorem turpinCoanPerp_perplexed {V MBool : Type*} (b : Bool) :
    turpinCoanPerp (.perplexed b : TurpinCoanMsg V MBool) = b := rfl

/-- Two-round multivalued-to-binary reduction preprocessing step toward `#7210` (after
[Turpin and Coan, §2, p. 74][TurpinCoan1984]; inventory registration remains open under `#7210`
pending an outside-fleet source check).

Transforms any binary Byzantine agreement protocol `πBool : Protocol P SBool MBool` into a
multivalued protocol over `V` with fallback `default : V` in two preprocessing rounds:
* **Round 1 (`r = 0`):** broadcast `s.input`; become `perplexed` iff
  `2 * #{j | heard j = s.input} ≤ Fintype.card P + t`.
* **Round 2 (`r = 1`):** broadcast `s.perplexed`; set `alert := decide (n - 2 * t ≤ #{j | perp j})`,
  compute `candidate` as the unique value seen in round 1 from at least `t + 1` senders reporting
  `perp j = false` (defaulting to `default`), and initialize `πBool` with `alert`.
* **Rounds `r + 2` (`r ≥ 0`):** run round `r + 1` of `πBool`; decide `default` if `πBool` decides
  `true` (`alert`) and `s.candidate` otherwise. -/
@[expose] def turpinCoan (t : ℕ) (default : V) (πBool : Protocol P SBool MBool) :
    SyncProtocol P V V (TurpinCoanState P V SBool) (TurpinCoanMsg V MBool) where
  init i v :=
    { input := v
      heard := fun _ => v
      perplexed := false
      candidate := v
      binState := πBool.init i false }
  send r i s j := match r with
    | 0 => .val s.input
    | 1 => .perplexed s.perplexed
    | r' + 2 => .bin (πBool.send r' i s.binState j)
  update r i s m := match r with
    | 0 =>
      let heard : P → V := fun j => match m j with | .val v => v | _ => s.input
      { s with
        heard := heard
        perplexed := decide
          (2 * (univ.filter fun j => heard j = s.input).card ≤ Fintype.card P + t) }
    | 1 =>
      let perp : P → Bool := fun j => turpinCoanPerp (m j)
      let alert := decide (Fintype.card P - 2 * t ≤ (univ.filter fun j => perp j = true).card)
      let cand := (uniqueAboveOn (univ.filter fun j => perp j = false) (t + 1) s.heard).getD default
      { s with candidate := cand, binState := πBool.init i alert }
    | r' + 2 =>
      let mb : P → MBool := fun j =>
        match m j with | .bin b => b | _ => πBool.send r' i s.binState j
      { s with binState := πBool.update r' i s.binState mb }
  output i s := if πBool.output i s.binState then default else s.candidate

/-- Total number of `V`-carrying (`TurpinCoanMsg.isVal`) point-to-point messages sent by correct
processes (`univ \ F`) across the first `R` rounds of `turpinCoan`. -/
@[expose] def turpinCoanValueMessagesSent (t : ℕ) (default : V) (πBool : Protocol P SBool MBool)
    (F : Finset P) (adv : ℕ → P → P → TurpinCoanMsg V MBool) (x : P → V) (R : ℕ) : ℕ :=
  ∑ r ∈ range R, ∑ i ∈ univ \ F, ∑ j ∈ univ,
    if ((turpinCoan t default πBool).send r i
      ((turpinCoan t default πBool).state F adv x r i) j).isVal then 1 else 0

/-- Across `R + 1` rounds of `turpinCoan`, correct processes transmit `V`-values in round 1 only,
for an exact total of `(Fintype.card P - F.card) * Fintype.card P` value-bearing messages
(independent of `R`, `t`, and the adversary `adv`). -/
theorem turpinCoan_valueMessagesSent_eq (t : ℕ) (default : V) (πBool : Protocol P SBool MBool)
    (F : Finset P) (adv : ℕ → P → P → TurpinCoanMsg V MBool) (x : P → V) (R : ℕ) :
    turpinCoanValueMessagesSent t default πBool F adv x (R + 1) =
      (Fintype.card P - F.card) * Fintype.card P := by
  unfold turpinCoanValueMessagesSent
  rw [Finset.sum_range_succ', Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun _ _ =>
    Finset.sum_eq_zero fun _ _ => by cases k <;> rfl, Nat.zero_add]
  simp [turpinCoan, TurpinCoanMsg.isVal, Finset.card_sdiff_of_subset (Finset.subset_univ F)]

private theorem turpinCoan_heard_of_notMem (t : ℕ) (default : V) (πBool : Protocol P SBool MBool)
    (F : Finset P) (adv : ℕ → P → P → TurpinCoanMsg V MBool) (x : P → V) (i : P) {j : P}
    (hj : j ∉ F) :
    ((turpinCoan t default πBool).state F adv x 1 i).heard j = x j := by
  simp only [SyncProtocol.state, turpinCoan, hj, ↓reduceIte]

private theorem turpinCoan_perplexed_eq_false_iff {t : ℕ} {default : V}
    {πBool : Protocol P SBool MBool} {F : Finset P} {adv : ℕ → P → P → TurpinCoanMsg V MBool}
    {x : P → V} (i : P) :
    ((turpinCoan t default πBool).state F adv x 1 i).perplexed = false ↔
      Fintype.card P + t <
        2 * (univ.filter fun j =>
          ((turpinCoan t default πBool).state F adv x 1 i).heard j = x i).card := by
  simp only [SyncProtocol.state, turpinCoan, decide_eq_false_iff_not, not_le]

/-- Two correct processes that are both non-perplexed after round 1 must share the same initial
input (`2 * count > n + t` on each leaves room for at most one value outside `F`). -/
private theorem turpinCoan_content_eq {t : ℕ} {default : V} {πBool : Protocol P SBool MBool}
    {F : Finset P} (hF : F.card ≤ t) {adv : ℕ → P → P → TurpinCoanMsg V MBool} {x : P → V}
    {i₀ i₁ : P}
    (hc₀ : ((turpinCoan t default πBool).state F adv x 1 i₀).perplexed = false)
    (hc₁ : ((turpinCoan t default πBool).state F adv x 1 i₁).perplexed = false) :
    x i₀ = x i₁ := by
  rw [turpinCoan_perplexed_eq_false_iff] at hc₀ hc₁
  have hb₀ := card_filter_le_sdiff_add
    (fun _ => turpinCoan_heard_of_notMem t default πBool F adv x i₀) (x i₀)
  have hb₁ := card_filter_le_sdiff_add
    (fun _ => turpinCoan_heard_of_notMem t default πBool F adv x i₁) (x i₁)
  finset_card

/-- Whenever at least `t + 1` correct processes are non-perplexed after round 1, every process `i`
computes their shared initial input as `candidate` at the end of round 2. -/
private theorem turpinCoan_candidate_eq {t : ℕ} {default : V} {πBool : Protocol P SBool MBool}
    {F : Finset P} (hF : F.card ≤ t) {adv : ℕ → P → P → TurpinCoanMsg V MBool} {x : P → V}
    (hC : t + 1 ≤ ((univ \ F).filter fun j =>
      ((turpinCoan t default πBool).state F adv x 1 j).perplexed = false).card)
    {c₀ : P}
    (hc₀ : ((turpinCoan t default πBool).state F adv x 1 c₀).perplexed = false) (i : P) :
    ((turpinCoan t default πBool).state F adv x 2 i).candidate = x c₀ := by
  let s₁ := (turpinCoan t default πBool).state F adv x 1
  let perp : P → Bool := fun j =>
    turpinCoanPerp (if j ∈ F then adv 1 j i else .perplexed (s₁ j).perplexed)
  change (uniqueAboveOn (univ.filter fun j => perp j = false) (t + 1) (s₁ i).heard).getD default =
    x c₀
  have hperp : ∀ j ∉ F, perp j = (s₁ j).perplexed := fun j hj => by
    simp only [perp, hj, ↓reduceIte, turpinCoanPerp]
  have huniq : uniqueAboveOn (univ.filter fun j => perp j = false) (t + 1) (s₁ i).heard =
      some (x c₀) := by
    rw [uniqueAboveOn_eq_some_iff (by omega)]
    refine ⟨?_, fun w hw => ?_⟩
    · refine hC.trans (Finset.card_le_card fun j hj => ?_)
      obtain ⟨⟨hu, hjF⟩, hj0⟩ := (Finset.mem_filter.1 hj).imp_left Finset.mem_sdiff.1
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hu, (hperp j hjF).trans hj0⟩,
        (turpinCoan_heard_of_notMem t default πBool F adv x i hjF).trans
          (turpinCoan_content_eq hF hj0 hc₀)⟩
    · by_contra hne
      have hsub : (univ.filter fun j => perp j = false).filter
          (fun j => (s₁ i).heard j = w) ⊆ F := fun j hj => by
        obtain ⟨⟨-, hjp⟩, hjw⟩ := (Finset.mem_filter.1 hj).imp_left Finset.mem_filter.1
        by_contra hjF
        exact hne (hjw.symm.trans
          ((turpinCoan_heard_of_notMem t default πBool F adv x i hjF).trans
            (turpinCoan_content_eq hF ((hperp j hjF).symm.trans hjp) hc₀)))
      finset_card
  rw [huniq, Option.getD_some]

private def turpinCoanAlert (t : ℕ) (default : V) (πBool : Protocol P SBool MBool)
    (F : Finset P) (adv : ℕ → P → P → TurpinCoanMsg V MBool) (x : P → V) (i : P) : Bool :=
  let s₁ := (turpinCoan t default πBool).state F adv x 1
  let perp : P → Bool := fun j =>
    turpinCoanPerp (if j ∈ F then adv 1 j i else .perplexed (s₁ j).perplexed)
  decide (Fintype.card P - 2 * t ≤ (univ.filter fun j => perp j = true).card)

private def turpinCoanAdvBool (t : ℕ) (default : V) (πBool : Protocol P SBool MBool)
    (F : Finset P) (adv : ℕ → P → P → TurpinCoanMsg V MBool) (x : P → V) :
    ℕ → P → P → MBool := fun r j i =>
  match adv (r + 2) j i with
  | .bin b => b
  | _ => πBool.send r i (((turpinCoan t default πBool).state F adv x (r + 2) i).binState) j

private theorem turpinCoan_state_add_two (t : ℕ) (default : V) (πBool : Protocol P SBool MBool)
    (F : Finset P) (adv : ℕ → P → P → TurpinCoanMsg V MBool) (x : P → V) :
    ∀ k i, ((turpinCoan t default πBool).state F adv x (k + 2) i).candidate =
        ((turpinCoan t default πBool).state F adv x 2 i).candidate ∧
      ((turpinCoan t default πBool).state F adv x (k + 2) i).binState =
        πBool.state F (turpinCoanAdvBool t default πBool F adv x)
          (turpinCoanAlert t default πBool F adv x) k i
  | 0, i => ⟨rfl, rfl⟩
  | k + 1, i => by
    have ih := turpinCoan_state_add_two t default πBool F adv x k
    refine ⟨(ih i).1, ?_⟩
    rw [SyncProtocol.state]
    conv_rhs => rw [SyncProtocol.state, ← (ih i).2]
    refine congrArg (πBool.update k i _) (funext fun j => ?_)
    by_cases hj : j ∈ F
    · simp only [hj, ↓reduceIte, turpinCoanAdvBool]
      cases adv (k + 2) j i <;> rfl
    · simp only [hj, ↓reduceIte, ← (ih j).2]
      rfl

private theorem turpinCoan_decision_add_two (t : ℕ) (default : V) (πBool : Protocol P SBool MBool)
    (F : Finset P) (adv : ℕ → P → P → TurpinCoanMsg V MBool) (x : P → V) (R₀ : ℕ) (i : P) :
    (turpinCoan t default πBool).decision F adv x (R₀ + 2) i =
      if πBool.decision F (turpinCoanAdvBool t default πBool F adv x)
          (turpinCoanAlert t default πBool F adv x) R₀ i
      then default else ((turpinCoan t default πBool).state F adv x 2 i).candidate := by
  obtain ⟨hc, hb⟩ := turpinCoan_state_add_two t default πBool F adv x R₀ i
  exact congrArg₂ (if πBool.output i · then default else ·) hb hc

/-- Multivalued-to-binary reduction step toward `#7210` (after
[Turpin and Coan, §§2–3, pp. 74–75][TurpinCoan1984]; inventory registration remains open under
`#7210` pending an outside-fleet source check): if `3 * t < Fintype.card P` and
`πBool : Protocol P SBool MBool` solves binary Byzantine agreement against `t` faults in `R₀`
rounds, then `turpinCoan t default πBool` solves multivalued Byzantine agreement over `V` against
`t` faults in `R₀ + 2` rounds. -/
theorem turpinCoan_solvesByzantineAgreement {t R₀ : ℕ} (default : V)
    {πBool : Protocol P SBool MBool} (hn : 3 * t < Fintype.card P)
    (hBool : πBool.SolvesByzantineAgreement t R₀) :
    (turpinCoan t default πBool).SolvesByzantineAgreement t (R₀ + 2) where
  agreement F hF adv x i hi j hj := by
    rw [turpinCoan_decision_add_two, turpinCoan_decision_add_two,
      ← hBool.agreement F hF _ _ i hi j hj]
    cases hbit : πBool.decision F (turpinCoanAdvBool t default πBool F adv x)
      (turpinCoanAlert t default πBool F adv x) R₀ i with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      -- Not all correct processes had `alert = true`, else `πBool.validity` would force `true`.
      obtain ⟨p₀, -, halert⟩ : ∃ p₀ ∉ F, turpinCoanAlert t default πBool F adv x p₀ = false := by
        by_contra! hall
        exact Bool.false_ne_true (hbit.symm.trans (hBool.validity F hF _ _ true
          (fun p hp => Bool.eq_true_of_ne_false (hall p hp)) i hi))
      simp only [turpinCoanAlert, decide_eq_false_iff_not, not_le] at halert
      -- Every perplexed correct process sent `true` to `p₀`, so `< n - 2 * t` correct processes
      -- are perplexed, leaving `≥ t + 1` non-perplexed correct processes.
      have hperp_lt : ((univ \ F).filter fun q =>
          ((turpinCoan t default πBool).state F adv x 1 q).perplexed = true).card <
          Fintype.card P - 2 * t :=
        lt_of_le_of_lt (card_filter_le_of_eqOn_sdiff (F := F)
          (fun q hq => by simp only [hq, ↓reduceIte, turpinCoanPerp]) true) halert
      have hC : t + 1 ≤ ((univ \ F).filter fun q =>
          ((turpinCoan t default πBool).state F adv x 1 q).perplexed = false).card := by
        finset_card
      obtain ⟨c₀, hc₀mem⟩ := Finset.card_pos.1 ((Nat.succ_pos t).trans_le hC)
      rw [Finset.mem_filter, Finset.mem_sdiff] at hc₀mem
      rw [turpinCoan_candidate_eq hF hC hc₀mem.2 i,
        turpinCoan_candidate_eq hF hC hc₀mem.2 j]
  validity F hF adv x v hv i hi := by
    rw [turpinCoan_decision_add_two]
    -- Every correct process receives `v` from all `n - |F| ≥ n - t` correct processes in round 1,
    -- so none is perplexed (`2 * (n - t) > n + t` since `3 * t < n`).
    have hcontent (q : P) (hq : q ∉ F) :
        ((turpinCoan t default πBool).state F adv x 1 q).perplexed = false := by
      rw [turpinCoan_perplexed_eq_false_iff, hv q hq]
      have hsub : univ \ F ⊆ univ.filter (fun j =>
          ((turpinCoan t default πBool).state F adv x 1 q).heard j = v) := fun j hj => by
        obtain ⟨hu, hjF⟩ := Finset.mem_sdiff.1 hj
        exact Finset.mem_filter.2
          ⟨hu, (turpinCoan_heard_of_notMem t default πBool F adv x q hjF).trans (hv j hjF)⟩
      finset_card
    -- Consequently, every correct process sees `≤ |F| ≤ t < n - 2 * t` perplexed reports and sets
    -- `alert = false`.
    have halert_false : ∀ q ∉ F, turpinCoanAlert t default πBool F adv x q = false := fun q _ => by
      simp only [turpinCoanAlert, decide_eq_false_iff_not, not_le]
      have hsub : (univ.filter fun j => turpinCoanPerp (if j ∈ F then adv 1 j q
            else .perplexed ((turpinCoan t default πBool).state F adv x 1 j).perplexed) = true) ⊆
          F := fun j hj => by
        by_contra hjF
        simp only [Finset.mem_filter, hjF, ↓reduceIte, hcontent j hjF, turpinCoanPerp_perplexed,
          Bool.false_eq_true, and_false] at hj
      finset_card
    simp only [hBool.validity F hF _ _ false halert_false i hi, Bool.false_eq_true, ↓reduceIte]
    have hC : t + 1 ≤ ((univ \ F).filter fun q =>
        ((turpinCoan t default πBool).state F adv x 1 q).perplexed = false).card := by
      rw [Finset.filter_true_of_mem fun q hq => hcontent q (Finset.mem_sdiff.1 hq).2]
      finset_card
    exact (turpinCoan_candidate_eq hF hC (hcontent i hi) i).trans (hv i hi)

end TurpinCoan

end Cslib.Distributed.Byzantine
