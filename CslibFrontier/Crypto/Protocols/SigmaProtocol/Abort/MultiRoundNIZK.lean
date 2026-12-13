/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.RandomOracle.AbortErase
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.NormNum

/-!
# Multi-Round (`μ`-Round) Aborting Fiat–Shamir Programmable-ROM Zero-Knowledge

Generalizes aborting programmable-ROM Fiat–Shamir zero-knowledge to `μ`-round public-coin provers
with rejection-sampling aborts. This module covers adaptive programmable-ROM zero-knowledge only
(no multi-round verifier or completeness theorem is defined here).

Rather than assuming per-round conditional query unpredictability (which forces `δ ≥ 1` whenever
any later round is deterministic `PMF.pure`), this module uses:

1. **Single initial-salt / first-message min-entropy** (`MultiRoundFSProver.SaltUnpredictable δ`:
   `∀ s, (P.init.map Prod.fst) s ≤ δ`), allowing rounds `1..μ` to be deterministic.
2. **Injective round-tagged queries** (`MRQuery Salt Payload` carrying `(salt, round, payload)`),
   so distinct rounds of a single proof attempt never self-collide and hitting any prior cache of
   length `M` occurs with probability at most `M * δ`.
3. **Multi-round abort erasure** (`Option Prf`, `mrFSEraseGame`): when a proof attempt aborts with
   `none`, all `μ` programmed entries from that attempt are erased from the RO cache via
   `Cslib.RandomOracle.closeTo_twoChannel_rom_erase`, yielding the concrete adaptive multi-query
   bound `Qp * (μ * Qp + Qro) * δ + Qp * εHvzk` (with no simulator-efficiency claim).

## Main definitions

* `MRQuery`, `MultiRoundFSBody`, `MultiRoundFSProver`, `MultiRoundFSProver.SaltUnpredictable`.
* `mrFSBodyRealRun`, `mrFSBodyInteractiveRun`, `mrFSRealRun`, `mrFSInteractiveRun`.
* `MultiRoundDistSpec`, `mrFSRealHandler`, `mrFSProgStep`, `mrFSProgHandler`.
* `mrFSRealGame`, `mrFSEraseGame`, `mrFSSimGame`.

## Main results

* `mrFSRealRun_closeTo`: single-attempt prior-cache collision bound `cs.length * δ`.
* `mrFS_real_closeTo_erase`: adaptive real-to-erased `CloseTo` hop `Qp * (μ * Qp + Qro) * δ`.
* `multiRoundFS_programmableROM_zk_bound`: statistical erased-abort multi-round ROM-ZK bound.

## References

* [V. Lyubashevsky, *Fiat–Shamir with Aborts: Applications to Lattice and Factoring-Based
  Signatures*][Lyubashevsky2009], ASIACRYPT 2009 (locator not verified).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 19.4 (aborting Sigma protocols), Section 20.3.3 (Fiat–Shamir transform), and
  Section 20.3.5 (Attack Game 20.3 and bound (20.9); multi-round aborting extension locator not
  verified).
-/

public section

namespace Cslib.Crypto.Protocols.SigmaProtocol

open Cslib Cslib.Probability Cslib.Crypto Cslib.OracleComp Cslib.RandomOracle
open scoped BigOperators ENNReal NNReal

/-! ## 1. Salted Round-Tagged Multi-Round Aborting FS Prover -/

/-- Salt- and round-tagged random-oracle query for multi-round Fiat–Shamir protocols.
Every query carries the single per-attempt `salt` (or randomized first-round commitment) and a
distinct `round` index, preventing cross-round self-collisions even when later rounds are
deterministic (`PMF.pure`). -/
structure MRQuery (Salt Payload : Type) where
  /-- Per-attempt fresh salt or randomized first-round commitment. -/
  salt : Salt
  /-- Domain-separating round tag (`mrFSBodyRealRun` and `mrFSBodyInteractiveRun` tag remaining
  rounds in strictly decreasing countdown order from `μ - 1` down to `0`). -/
  round : ℕ
  /-- Round payload (statement, transcript prefix, and current round message). -/
  payload : Payload
  deriving DecidableEq

/-- Round-by-round body of a `μ`-round aborting Fiat–Shamir prover after sampling the initial
`(salt, initState)`. Any or all rounds may use deterministic `PMF.pure`; `none` in `done` denotes
a rejection-sampling abort whose programmed RO entries are erased in `mrFSEraseGame`. -/
inductive MultiRoundFSBody (Payload C Prf : Type) : ℕ → Type 1 where
  /-- Emit the final optional proof (`none` = abort) after all `μ` rounds. -/
  | done (out : PMF (Option Prf)) : MultiRoundFSBody Payload C Prf 0
  /-- Sample `(payload, state)`, receive challenge `c : C`, and continue for `μ` rounds. -/
  | step {μ : ℕ} (State : Type) (commit : PMF (Payload × State))
      (next : State → C → MultiRoundFSBody Payload C Prf μ) :
      MultiRoundFSBody Payload C Prf (μ + 1)

/-- A `μ`-round aborting Fiat–Shamir prover sampling a single initial `(salt, state)` and then
running a `μ`-round body whose queries are injectively tagged as `⟨salt, k, payload⟩`. -/
structure MultiRoundFSProver (Salt Payload C Prf : Type) (μ : ℕ) : Type 1 where
  /-- Private state carried from the initial salt / first-message sampling step. -/
  InitState : Type
  /-- Initial joint distribution over `(salt, state)`. -/
  init : PMF (Salt × InitState)
  /-- `μ`-round body parameterized by the sampled `(salt, state)`. -/
  body : Salt → InitState → MultiRoundFSBody Payload C Prf μ

/-- Initial-salt / first-message `δ`-min-entropy: every salt occurs with probability at most `δ`.
Unlike per-round conditional unpredictability, this supports `δ ≪ 1` even when rounds `1..μ` are
deterministic `PMF.pure`. -/
@[expose] def MultiRoundFSProver.SaltUnpredictable {Salt Payload C Prf : Type} {μ : ℕ}
    (P : MultiRoundFSProver Salt Payload C Prf μ) (δ : ℝ≥0) : Prop :=
  ∀ s : Salt, (P.init.map Prod.fst) s ≤ (δ : ℝ≥0∞)

/-- Run a `μ`-round body with fixed `salt` against the lazy memoized oracle `memoize dist`
(tagging remaining rounds in countdown order `μ - 1, …, 0`). -/
@[expose] noncomputable def mrFSBodyRealRun {Salt Payload C Prf : Type}
    [DecidableEq Salt] [DecidableEq Payload]
    (dist : MRQuery Salt Payload → PMF C) (s : Salt) :
    {μ : ℕ} → MultiRoundFSBody Payload C Prf μ → List (MRQuery Salt Payload × C) →
      PMF (Option Prf × List (MRQuery Salt Payload × C))
  | 0, .done out, cs => out.map fun op => (op, cs)
  | μ + 1, .step _ commit next, cs => commit.bind fun (pl, st) =>
      (memoize dist ⟨s, μ, pl⟩ cs).bind fun (c, cs') => mrFSBodyRealRun dist s (next st c) cs'

/-- Run a `μ`-round body on fresh challenges, returning `(programmedEntries, Option Prf)`. -/
@[expose] noncomputable def mrFSBodyInteractiveRun {Salt Payload C Prf : Type}
    (dist : MRQuery Salt Payload → PMF C) (s : Salt) :
    {μ : ℕ} → MultiRoundFSBody Payload C Prf μ →
      PMF (List (MRQuery Salt Payload × C) × Option Prf)
  | 0, .done out => out.map fun op => ([], op)
  | μ + 1, .step _ commit next => commit.bind fun (pl, st) =>
      (dist ⟨s, μ, pl⟩).bind fun c =>
        (mrFSBodyInteractiveRun dist s (next st c)).map fun (es, op) =>
          (es ++ [(⟨s, μ, pl⟩, c)], op)

/-- Run a salted `μ`-round FS prover against the lazy memoized random oracle (retaining queried
entries in the cache even when the attempt aborts with `none`). -/
@[expose] noncomputable def mrFSRealRun {Salt Payload C Prf : Type}
    [DecidableEq Salt] [DecidableEq Payload] {μ : ℕ}
    (dist : MRQuery Salt Payload → PMF C) (P : MultiRoundFSProver Salt Payload C Prf μ)
    (cs : List (MRQuery Salt Payload × C)) :
    PMF (Option Prf × List (MRQuery Salt Payload × C)) :=
  P.init.bind fun st => mrFSBodyRealRun dist st.1 (P.body st.1 st.2) cs

/-- Erased-abort interactive transcript of a salted `μ`-round FS prover: returns `some (es, p)` on
non-abort and `none` (erasing all `μ` entries `es` and the salt) on abort. -/
@[expose] noncomputable def mrFSInteractiveRun {Salt Payload C Prf : Type} {μ : ℕ}
    (dist : MRQuery Salt Payload → PMF C) (P : MultiRoundFSProver Salt Payload C Prf μ) :
    PMF (Option (List (MRQuery Salt Payload × C) × Prf)) :=
  P.init.bind fun st => (mrFSBodyInteractiveRun dist st.1 (P.body st.1 st.2)).map fun ep =>
    ep.2.map fun p => (ep.1, p)

private theorem mrFSBodyRealRun_len_le {Salt Payload C Prf : Type}
    [DecidableEq Salt] [DecidableEq Payload] (dist : MRQuery Salt Payload → PMF C) (s : Salt) :
    ∀ {μ : ℕ} (B : MultiRoundFSBody Payload C Prf μ) (cs : List (MRQuery Salt Payload × C)) {r},
      r ∈ (mrFSBodyRealRun dist s B cs).support → r.2.length ≤ cs.length + μ
  | 0, .done _, _, _, hr => by
    obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
    exact le_rfl
  | _ + 1, .step _ _ next, cs, _, hr => by
    simp only [mrFSBodyRealRun, PMF.mem_support_bind_iff] at hr
    obtain ⟨⟨pl, st⟩, _, ⟨c, c'⟩, hm, hrest⟩ := hr
    have h1 := RandomOracle.length_le_of_mem_support_memoize dist ⟨s, _, pl⟩ cs hm
    have h2 := mrFSBodyRealRun_len_le dist s (next st c) c' hrest
    dsimp only at h1
    omega

private theorem mrFSBodyInteractiveRun_salt {Salt Payload C Prf : Type}
    (dist : MRQuery Salt Payload → PMF C) (s : Salt) :
    ∀ {μ : ℕ} (B : MultiRoundFSBody Payload C Prf μ) {ep},
      ep ∈ (mrFSBodyInteractiveRun dist s B).support → ∀ e ∈ ep.1, e.1.salt = s
  | 0, .done _, _, hep => by
    obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hep
    intro _ h
    cases h
  | _ + 1, .step _ _ next, _, hep => by
    supp_cases hep [mrFSBodyInteractiveRun] with ⟨⟨_, st⟩, _, c, _, ⟨es, _⟩, hes, rfl⟩
    intro e he
    rw [List.mem_append, List.mem_singleton] at he
    rcases he with h1 | rfl
    · exact mrFSBodyInteractiveRun_salt dist s (next st c) hes e h1
    · rfl

private theorem mrFSBodyRealRun_eq_of_fresh {Salt Payload C Prf : Type}
    [DecidableEq Salt] [DecidableEq Payload] (dist : MRQuery Salt Payload → PMF C) (s : Salt) :
    ∀ {μ : ℕ} (B : MultiRoundFSBody Payload C Prf μ) (cs : List (MRQuery Salt Payload × C)),
      (∀ e ∈ cs, e.1.salt = s → μ ≤ e.1.round) →
      mrFSBodyRealRun dist s B cs =
        (mrFSBodyInteractiveRun dist s B).map fun ep => (ep.2, ep.1 ++ cs)
  | 0, .done _, cs, _ => by
    simp only [mrFSBodyRealRun, mrFSBodyInteractiveRun, PMF.map_comp, Function.comp_def,
      List.nil_append]
  | μ + 1, .step _ commit next, cs, hfresh => by
    simp only [mrFSBodyRealRun, mrFSBodyInteractiveRun, PMF.map_bind, PMF.map_comp,
      Function.comp_def, List.append_assoc, List.singleton_append]
    refine congrArg (PMF.bind commit) (funext fun ⟨pl, st⟩ => ?_)
    have hnone : cs.lookup ⟨s, μ, pl⟩ = none :=
      List.lookup_eq_none_of_forall_ne fun e he heq => by
        have hle := hfresh e he (by rw [heq])
        rw [heq] at hle
        dsimp only at hle
        omega
    rw [memoize_of_none _ _ _ hnone]
    simp only [pmf_norm]
    refine congrArg (PMF.bind _) (funext fun c => ?_)
    refine mrFSBodyRealRun_eq_of_fresh dist s (next st c) ((⟨s, μ, pl⟩, c) :: cs) fun e he hs => ?_
    rcases List.mem_cons.mp he with rfl | htl
    · exact le_rfl
    · exact Nat.le_of_succ_le (hfresh e htl hs)

/-- Single-attempt prior-cache collision bound: running a salted `μ`-round prover against a cache
`cs` is within `cs.length * δ` of running it on fresh challenges and prepending all `μ` entries. -/
theorem mrFSRealRun_closeTo {Salt Payload C Prf : Type}
    [DecidableEq Salt] [DecidableEq Payload] {μ : ℕ} (dist : MRQuery Salt Payload → PMF C)
    (P : MultiRoundFSProver Salt Payload C Prf μ) {δ : ℝ≥0} (hU : P.SaltUnpredictable δ)
    (cs : List (MRQuery Salt Payload × C)) :
    CloseTo (mrFSRealRun dist P cs)
      (P.init.bind fun st => (mrFSBodyInteractiveRun dist st.1 (P.body st.1 st.2)).map
        fun ep => (ep.2, ep.1 ++ cs))
      ((cs.length : ℝ≥0∞) * (δ : ℝ≥0∞)) := fun E => by
  let hit : Set (Salt × P.InitState) := {st | ∃ e ∈ cs, e.1.salt = st.1}
  have hbad := Probability.PMF.toOuterMeasure_bind_le_add_of_le P.init
    (fun st => mrFSBodyRealRun dist st.1 (P.body st.1 st.2) cs)
    (fun st => (mrFSBodyInteractiveRun dist st.1 (P.body st.1 st.2)).map
      fun ep => (ep.2, ep.1 ++ cs))
    E E hit 0 fun st _ hnot => by
      rw [mrFSBodyRealRun_eq_of_fresh dist st.1 (P.body st.1 st.2) cs
        fun e he hs => (hnot ⟨e, he, hs⟩).elim, add_zero]
  rw [mrFSRealRun]
  refine hbad.trans (by
    rw [add_zero]
    have hhit := RandomOracle.toOuterMeasure_exists_mem_fst_eq_le hU
      (cs.map fun e => (e.1.salt, e.2))
    simpa only [hit, List.mem_map, List.length_map, exists_exists_and_eq_and] using
      add_le_add le_rfl hhit)

/-! ## 2. Adaptive Multi-Query Games and Abort-Erasure Programmable-ROM ZK -/

/-- Two-channel oracle spec for adaptive multi-round Fiat–Shamir NIZK distinguishers. -/
abbrev MultiRoundDistSpec (W X Query C Prf : Type) : OracleSpec ((W × X) ⊕ Query) :=
  (fun _ : W × X => Option Prf) ⊕ₒ (fun _ : Query => C)

section MultiRoundFS
variable {W X Salt Payload C Prf : Type} [DecidableEq Salt] [DecidableEq Payload]

/-- Real adaptive oracle handler for aborting salted `μ`-round Fiat–Shamir NIZK. -/
@[expose] noncomputable def mrFSRealHandler {μ : ℕ} (dist : MRQuery Salt Payload → PMF C)
    (prove : W → X → MultiRoundFSProver Salt Payload C Prf μ) (valid : W → X → Bool) :
    (q : (W × X) ⊕ MRQuery Salt Payload) → StateT (List (MRQuery Salt Payload × C)) PMF
      (MultiRoundDistSpec W X (MRQuery Salt Payload) C Prf q)
  | .inl (w, x) => fun cs => if valid w x then mrFSRealRun dist (prove w x) cs
      else PMF.pure (none, cs)
  | .inr q => memoize dist q

/-- Per-query sampling kernel for `mrFSProgHandler`: returns `(some p, es)` on `some (es, p)` and
`(none, [])` on `none` (abort) or invalid `(w, x)`. -/
@[expose] noncomputable def mrFSProgStep
    (sample : W → X → PMF (Option (List (MRQuery Salt Payload × C) × Prf)))
    (valid : W → X → Bool) :
    W × X → PMF (Option Prf × List (MRQuery Salt Payload × C))
  | (w, x) =>
    if valid w x then
      (sample w x).map fun
        | some (es, p) => (some p, es)
        | none => (none, [])
    else PMF.pure (none, [])

/-- Erase-on-abort programming handler: programs `es` on `some (es, p)` and leaves the cache
untouched on `none` (abort). -/
@[expose] noncomputable def mrFSProgHandler (dist : MRQuery Salt Payload → PMF C)
    (sample : W → X → PMF (Option (List (MRQuery Salt Payload × C) × Prf)))
    (valid : W → X → Bool) :
    (q : (W × X) ⊕ MRQuery Salt Payload) → StateT (List (MRQuery Salt Payload × C)) PMF
      (MultiRoundDistSpec W X (MRQuery Salt Payload) C Prf q) :=
  prependEntriesHandler dist (mrFSProgStep sample valid)

/-- Real adaptive multi-query aborting `μ`-round Fiat–Shamir NIZK game. -/
@[expose] noncomputable def mrFSRealGame {μ : ℕ} (dist : MRQuery Salt Payload → PMF C)
    (prove : W → X → MultiRoundFSProver Salt Payload C Prf μ) (valid : W → X → Bool)
    (D : OracleComp (MultiRoundDistSpec W X (MRQuery Salt Payload) C Prf) Bool) : Game :=
  ((interpret (mrFSRealHandler dist prove valid) D).run []).map Prod.fst

/-- Hybrid abort-erasing `μ`-round FS game programming only non-aborted honest runs. -/
@[expose] noncomputable def mrFSEraseGame {μ : ℕ} (dist : MRQuery Salt Payload → PMF C)
    (prove : W → X → MultiRoundFSProver Salt Payload C Prf μ) (valid : W → X → Bool)
    (D : OracleComp (MultiRoundDistSpec W X (MRQuery Salt Payload) C Prf) Bool) : Game :=
  ((interpret (mrFSProgHandler dist (fun w x => mrFSInteractiveRun dist (prove w x)) valid) D).run
    []).map Prod.fst

/-- Witness-free programmable-ROM simulated aborting `μ`-round Fiat–Shamir NIZK game. -/
@[expose] noncomputable def mrFSSimGame (dist : MRQuery Salt Payload → PMF C)
    (simulate : X → PMF (Option (List (MRQuery Salt Payload × C) × Prf))) (valid : W → X → Bool)
    (D : OracleComp (MultiRoundDistSpec W X (MRQuery Salt Payload) C Prf) Bool) : Game :=
  ((interpret (mrFSProgHandler dist (fun _ => simulate) valid) D).run []).map Prod.fst

/-- **Real-to-erased adaptive programmable-ROM hop**: replacing `mrFSRealHandler` with honest
non-abort overwrite programming (`mrFSEraseGame`) shifts output laws by at most
`Qp * (μ * Qp + Qro) * δ` in `CloseTo` (no simulator-efficiency claim). -/
theorem mrFS_real_closeTo_erase {μ : ℕ} (dist : MRQuery Salt Payload → PMF C)
    {prove : W → X → MultiRoundFSProver Salt Payload C Prf μ} {R : W → X → Prop}
    {valid : W → X → Bool} {δ : ℝ≥0} (hvalid : ∀ w x, valid w x = true → R w x)
    (hUnpred : ∀ w x, R w x → (prove w x).SaltUnpredictable δ)
    {D : OracleComp (MultiRoundDistSpec W X (MRQuery Salt Payload) C Prf) Bool} {Qp Qro : ℕ}
    (hD : TwoChannelCallBounded D Qp Qro) :
    CloseTo (mrFSRealGame dist prove valid D) (mrFSEraseGame dist prove valid D)
      ((Qp * (μ * Qp + Qro) : ℕ) * (δ : ℝ≥0∞)) := by
  let raw : W × X → PMF (Salt × List (MRQuery Salt Payload × C) × Option Prf) := fun (w, x) =>
    (prove w x).init.bind fun st =>
      (mrFSBodyInteractiveRun dist st.1 ((prove w x).body st.1 st.2)).map fun ep =>
        (st.1, ep.1, ep.2)
  exact closeTo_twoChannel_rom_erase μ (δ : ℝ≥0∞) dist MRQuery.salt (fun wx => valid wx.1 wx.2)
    (mrFSRealHandler dist prove valid)
    (mrFSProgStep (fun w x => mrFSInteractiveRun dist (prove w x)) valid) raw
    (fun _ _ => rfl)
    (fun ⟨w, x⟩ cs r hr => by
      dsimp only [mrFSRealHandler] at hr
      cases hv : valid w x <;> simp only [hv, Bool.false_eq_true, ↓reduceIte, mrFSRealRun] at hr
      · supp_cases hr
        exact Nat.le_add_right _ _
      · supp_cases hr with ⟨st, _, hb⟩
        exact mrFSBodyRealRun_len_le dist st.1 _ cs hb)
    (fun ⟨w, x⟩ hv => ⟨fun cs => by simp only [mrFSRealHandler, hv, Bool.false_eq_true, ↓reduceIte],
      by simp only [mrFSProgStep, hv, Bool.false_eq_true, ↓reduceIte]⟩)
    (fun ⟨w, x⟩ hv s => (show (raw (w, x)).map Prod.fst = (prove w x).init.map Prod.fst by
      simp only [raw, PMF.map, Function.comp_def, pmf_norm, PMF.bind_const]) ▸
      hUnpred w x (hvalid w x hv) s)
    (fun ⟨w, x⟩ _ k es op hr => by
      supp_cases hr [raw] with ⟨st, _, ep, hep, rfl, rfl, rfl⟩
      exact mrFSBodyInteractiveRun_salt dist st.1 ((prove w x).body st.1 st.2) hep)
    (fun ⟨w, x⟩ hv cs => by
      simpa only [mrFSRealHandler, hv, ↓reduceIte, raw, pmf_norm] using
        mrFSRealRun_closeTo dist (prove w x) (hUnpred w x (hvalid w x hv)) cs)
    (fun ⟨w, x⟩ hv => by
      simp only [mrFSProgStep, hv, ↓reduceIte, raw, mrFSInteractiveRun, pmf_norm]
      exact congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun
        | (_, some _) => rfl | (_, none) => rfl)))
    hD

/-- **Multi-round aborting FS programmable-ROM ZK (statistical HVZK form)**: under initial-salt
`δ`-unpredictability and injective round-tagged encoding (allowing deterministic `PMF.pure` later
rounds), with abort erasure on `none`, advantage is at most
`Qp * (μ * Qp + Qro) * δ + Qp * εHvzk` (concrete single-protocol bound, no simulator-efficiency
claim). -/
theorem multiRoundFS_programmableROM_zk_bound {μ : ℕ} (dist : MRQuery Salt Payload → PMF C)
    {prove : W → X → MultiRoundFSProver Salt Payload C Prf μ}
    {simulate : X → PMF (Option (List (MRQuery Salt Payload × C) × Prf))}
    {R : W → X → Prop} {valid : W → X → Bool} {δ εHvzk : ℝ≥0}
    (hvalid : ∀ w x, valid w x = true → R w x)
    (hUnpred : ∀ w x, R w x → (prove w x).SaltUnpredictable δ)
    (hSim : ∀ w x, R w x →
      CloseTo (mrFSInteractiveRun dist (prove w x)) (simulate x) (εHvzk : ℝ≥0∞))
    {D : OracleComp (MultiRoundDistSpec W X (MRQuery Salt Payload) C Prf) Bool} {Qp Qro : ℕ}
    (hD : TwoChannelCallBounded D Qp Qro) :
    |((mrFSRealGame dist prove valid D) true).toReal -
      ((mrFSSimGame dist simulate valid D) true).toReal| ≤
      (Qp : ℝ) * ((μ : ℝ) * Qp + Qro) * δ + (Qp : ℝ) * εHvzk := by
  have h2 : CloseTo (mrFSEraseGame dist prove valid D) (mrFSSimGame dist simulate valid D)
      ((Qp : ℝ≥0∞) * (εHvzk : ℝ≥0∞)) :=
    closeTo_prependEntriesHandler dist
      (mrFSProgStep (fun w x => mrFSInteractiveRun dist (prove w x)) valid)
      (mrFSProgStep (fun _ => simulate) valid)
      (fun ⟨w, x⟩ => by
        dsimp only [mrFSProgStep]
        cases hv : valid w x
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (CloseTo.refl _).mono zero_le
        · simp only [↓reduceIte]
          exact (hSim w x (hvalid w x hv)).map _)
      hD.1 []
  have h12 : CloseTo (mrFSRealGame dist prove valid D) (mrFSSimGame dist simulate valid D)
      (((Qp * (μ * Qp + Qro) : ℕ) * δ + (Qp : ℝ≥0) * εHvzk : ℝ≥0) : ℝ≥0∞) := by
    simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast] using
      (mrFS_real_closeTo_erase dist hvalid hUnpred hD).trans h2
  have hadv : ((Game.advantage (mrFSRealGame dist prove valid D)
      (mrFSSimGame dist simulate valid D) : ℝ≥0) : ℝ) ≤
      (((Qp * (μ * Qp + Qro) : ℕ) * δ + (Qp : ℝ≥0) * εHvzk : ℝ≥0) : ℝ) :=
    NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp h12)
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability] at hadv
  push_cast at hadv
  exact hadv

end MultiRoundFS

/-! ## 3. Non-Vacuity Witness with Deterministic (`PMF.pure`) Round 2 -/

/-- Non-vacuity witness for `multiRoundFS_programmableROM_zk_bound`: a 2-round aborting prover
with uniform `Fin 256` initial salt, deterministic (`PMF.pure`) rounds 1 and 2, and abort on
`c₂ = false` satisfies `SaltUnpredictable (1 / 256)` with `δ = 1 / 256 < 1` and yields adaptive
ZK advantage `≤ 3 / 256 < 1` for every `(Qp = 1, Qro = 1)` distinguisher. -/
private example :
    let P : MultiRoundFSProver (Fin 256) Bool Bool (Fin 256) 2 :=
      { InitState := PUnit
        init := (PMF.uniformOfFintype (Fin 256)).map fun s => (s, PUnit.unit)
        body := fun s _ =>
          .step PUnit (PMF.pure (false, PUnit.unit)) fun _ c₁ =>
            .step PUnit (PMF.pure (c₁, PUnit.unit)) fun _ c₂ =>
              .done (PMF.pure (if c₂ then some s else none)) }
    let δ : ℝ≥0 := (256 : ℝ≥0)⁻¹
    let dist : MRQuery (Fin 256) Bool → PMF Bool := fun _ => PMF.uniformOfFintype Bool
    δ < 1 ∧ P.SaltUnpredictable δ ∧
    ∀ (D : OracleComp (MultiRoundDistSpec Unit Unit (MRQuery (Fin 256) Bool) Bool (Fin 256)) Bool),
      TwoChannelCallBounded D 1 1 →
      |((mrFSRealGame dist (fun _ _ => P) (fun _ _ => true) D) true).toReal -
        ((mrFSSimGame dist (fun _ => mrFSInteractiveRun dist P)
          (fun _ _ => true) D) true).toReal| ≤ (3 : ℝ) / 256 := by
  intro P δ dist
  have hδLt : δ < 1 := by
    dsimp only [δ]
    norm_num
  have hU : P.SaltUnpredictable δ := fun s => by
    dsimp only [P, δ]
    simp only [PMF.map_comp, Function.comp_def]
    change (PMF.uniformOfFintype (Fin 256)).map id s ≤ _
    rw [PMF.map_id, PMF.uniformOfFintype_apply, Fintype.card_fin,
      ENNReal.coe_inv (show (256 : ℝ≥0) ≠ 0 by norm_num), ENNReal.coe_ofNat]
    norm_num
  refine ⟨hδLt, hU, fun D hD => ?_⟩
  have hz := multiRoundFS_programmableROM_zk_bound dist (R := fun _ _ => True)
    (prove := fun _ _ => P) (simulate := fun _ => mrFSInteractiveRun dist P)
    (valid := fun _ _ => true) (δ := δ) (εHvzk := 0)
    (fun _ _ _ => trivial) (fun _ _ _ => hU) (fun _ _ _ => CloseTo.refl _) hD
  dsimp only [δ] at hz
  norm_num at hz ⊢
  exact hz

end Cslib.Crypto.Protocols.SigmaProtocol
