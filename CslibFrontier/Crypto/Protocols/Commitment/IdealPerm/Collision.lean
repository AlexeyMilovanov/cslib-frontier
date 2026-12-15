/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Commitment.IdealPerm
public import Mathlib.Data.Nat.Choose.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Ring

/-!
# Collision resistance for bidirectional ideal permutations

Extends `CslibFrontier.Crypto.Protocols.Commitment.IdealPerm` (static hiding and fixed-target
preimage resistance) with unconditional collision-resistance bounds in the classical query-bounded
bidirectional ideal-permutation model (`PermOracleSpec State`, granting forward `π` and inverse
`π⁻¹` queries to `π ← uniform (Equiv.Perm State)`):

* **Collision resistance (`permCollisionGame`, `permCollision_succProbability_le`)**: for
  `stateEquiv : State ≃ Digest × Tail` and `Valid : Finset State`, any adaptive `(Q_fwd, Q_inv)`-
  bounded adversary outputs distinct `x₁, x₂ ∈ Valid` with `(stateEquiv (π x₁)).1 =
  (stateEquiv (π x₂)).1` with probability at most
  `((Q_fwd + 2).choose 2 * |Tail| + Q_inv * |Valid|) / (|State| - (Q_fwd + Q_inv + 2))` (in
  `ℝ≥0∞`, finite whenever `Q_fwd + Q_inv + 2 < |State|`, and `< 1` when the numerator is strictly
  less than `|State| - (Q_fwd + Q_inv + 2)`).
* **Commitment collision binding (`permComCollisionGame`, `permComCollision_succProbability_le`)**:
  for a `PermCommitmentSpec` with jointly injective `encode`, distinct openings
  `(m₁, r₁) ≠ (m₂, r₂)` map to distinct states in `Valid = image encode`, giving the same bound
  with `|Valid| = |Msg| * |Opening|`.

## Scope

These are original information-theoretic bounds in the classical query-bounded ideal-permutation
model (`ProbOracleComp`), not a citation of a published theorem endpoint; no computational
running-time claim, concrete permutation (such as Keccak-p), or quantum query bound is asserted.

## Main definitions

* `Cslib.Crypto.Protocols.Commitment.IdealPerm.permCollisionGame`: bidirectional ideal-permutation
  truncated-digest collision game on `Valid ⊆ State`.
* `Cslib.Crypto.Protocols.Commitment.IdealPerm.permComCollisionGame`: bidirectional
  ideal-permutation commitment collision-binding game for `PermCommitmentSpec`.

## Main results

* `Cslib.Crypto.Protocols.Commitment.IdealPerm.permCollision_succProbability_le`: bidirectional
  ideal-permutation collision bound.
* `Cslib.Crypto.Protocols.Commitment.IdealPerm.permComCollision_succProbability_le`: commitment
  collision-binding corollary for `PermCommitmentSpec` with jointly injective `encode`.
-/

public section

namespace Cslib.Crypto.Protocols.Commitment.IdealPerm

open Probability OracleComp RandomPermutation
open scoped ENNReal BigOperators

section PermCollision

variable {Digest Tail State : Type} [Fintype Tail] [DecidableEq Digest]
variable [Fintype State] [DecidableEq State]

/-- Bidirectional ideal-permutation collision game on `Valid ⊆ State`: draws `π ← uniform
(Equiv.Perm State)`, runs `A` with bidirectional query access to `π`, and accepts iff `A` outputs
distinct `x₁, x₂ ∈ Valid` with `(stateEquiv (π x₁)).1 = (stateEquiv (π x₂)).1`. -/
@[expose] noncomputable def permCollisionGame
    (stateEquiv : State ≃ Digest × Tail) (Valid : Finset State)
    (A : ProbOracleComp (PermOracleSpec State) (State × State)) : Game := do
  let π ← PMF.uniformOfFintype (Equiv.Perm State)
  let (x₁, x₂) ← OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (evalPerm π q))) A
  return decide (x₁ ∈ Valid ∧ x₂ ∈ Valid ∧ x₁ ≠ x₂ ∧
    (stateEquiv (π x₁)).1 = (stateEquiv (π x₂)).1)

private def collPotential (v qf : ℕ) : ℕ := v * qf + qf.choose 2

private def HasCollision (stateEquiv : State ≃ Digest × Tail) (Valid : Finset State)
    (cache : Cache State) : Prop :=
  ∃ e₁ ∈ cache, ∃ e₂ ∈ cache,
    e₁.1 ∈ Valid ∧ e₂.1 ∈ Valid ∧ e₁.1 ≠ e₂.1 ∧ (stateEquiv e₁.2).1 = (stateEquiv e₂.2).1

private def validCount (Valid : Finset State) (cache : Cache State) : ℕ :=
  (cache.filter fun e => decide (e.1 ∈ Valid)).length

omit [Fintype Tail] [DecidableEq Digest] [Fintype State] in
private lemma validCount_cons (Valid : Finset State) (x y : State) (cache : Cache State) :
    validCount Valid ((x, y) :: cache) = validCount Valid cache + if x ∈ Valid then 1 else 0 := by
  by_cases hx : x ∈ Valid <;> simp [validCount, hx]

omit [Fintype Tail] [DecidableEq Digest] [Fintype State] [DecidableEq State] in
private lemma not_hasCollision_cons_of_not_mem (stateEquiv : State ≃ Digest × Tail)
    (Valid : Finset State) {cache : Cache State} {x y : State}
    (hx : x ∉ Valid) (hnot : ¬ HasCollision stateEquiv Valid cache) :
    ¬ HasCollision stateEquiv Valid ((x, y) :: cache) := by
  rintro ⟨e₁, he₁, e₂, he₂, hv₁, hv₂, hne, heq⟩
  rcases List.mem_cons.mp he₁ with rfl | h1
  · exact hx hv₁
  rcases List.mem_cons.mp he₂ with rfl | h2
  · exact hx hv₂
  exact hnot ⟨e₁, h1, e₂, h2, hv₁, hv₂, hne, heq⟩

omit [DecidableEq Digest] in
private lemma fwd_fresh_coll_prob_le (stateEquiv : State ≃ Digest × Tail)
    (Valid : Finset State) {B : ℕ} {cache : Cache State} {x : State}
    (hne : (freshAnswers cache (.forward x)).Nonempty) (hlen : cache.length < B)
    (hnot : ¬ HasCollision stateEquiv Valid cache) :
    (PMF.uniformOfFinset _ hne).toOuterMeasure
        {a | HasCollision stateEquiv Valid ((x, a) :: cache)} ≤
      ((validCount Valid cache * Fintype.card Tail : ℕ) : ℝ≥0∞) *
        ((Fintype.card State - B : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  rw [Probability.PMF.toOuterMeasure_uniformOfFinset]
  refine mul_le_mul' (Nat.cast_le.mpr ?_) (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr
    ((Nat.sub_le_sub_left hlen.le _).trans (card_unusedRange_ge cache))))
  let vset := (cache.filter fun e => decide (e.1 ∈ Valid)).toFinset
  have hsub : (freshAnswers cache (.forward x)).filter
      (fun a => HasCollision stateEquiv Valid ((x, a) :: cache)) ⊆
      vset.biUnion fun e => Finset.univ.filter fun a => (stateEquiv a).1 = (stateEquiv e.2).1 := by
    intro a ha
    obtain ⟨e₁, he₁, e₂, he₂, hv₁, hv₂, hne', heq⟩ := (Finset.mem_filter.mp ha).2
    rcases List.mem_cons.mp he₁ with rfl | h1 <;> rcases List.mem_cons.mp he₂ with rfl | h2
    · exact (hne' rfl).elim
    · exact Finset.mem_biUnion.mpr ⟨e₂, List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨h2, decide_eq_true hv₂⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨e₁, List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨h1, decide_eq_true hv₁⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩⟩
    · exact (hnot ⟨e₁, h1, e₂, h2, hv₁, hv₂, hne', heq⟩).elim
  calc ((freshAnswers cache (.forward x)).filter _).card
      ≤ ∑ e ∈ vset, (Finset.univ.filter fun a => (stateEquiv a).1 = (stateEquiv e.2).1).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ = vset.card * Fintype.card Tail := by simp [card_digest_fiber stateEquiv]
    _ ≤ validCount Valid cache * Fintype.card Tail :=
        Nat.mul_le_mul_right _ (List.toFinset_card_le _)

omit [Fintype Tail] [DecidableEq Digest] in
private lemma inv_fresh_valid_prob_le (Valid : Finset State) {B : ℕ} {cache : Cache State}
    {y : State} (hne : (freshAnswers cache (.inverse y)).Nonempty) (hlen : cache.length < B) :
    (PMF.uniformOfFinset _ hne).toOuterMeasure {a | a ∈ Valid} ≤
      (Valid.card : ℝ≥0∞) * ((Fintype.card State - B : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  rw [Probability.PMF.toOuterMeasure_uniformOfFinset]
  exact mul_le_mul' (Nat.cast_le.mpr (Finset.card_le_card fun _ ha =>
    (Finset.mem_filter.mp ha).2)) (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr
      ((Nat.sub_le_sub_left hlen.le _).trans (card_unusedDomain_ge cache))))

omit [DecidableEq Digest] in
private theorem hasCollision_answer_prob_le [Nonempty State] (stateEquiv : State ≃ Digest × Tail)
    (Valid : Finset State) {B : ℕ} {α : Type}
    (p : OracleComp (PermOracleSpec State) α) :
    ∀ (cache : Cache State) {qf qi : ℕ},
      IsCostBounded (permFwdCost State) p qf → IsCostBounded (permInvCost State) p qi →
      p.IsQueryBounded (B - cache.length) → IsPartialBijection cache →
      ¬ HasCollision stateEquiv Valid cache →
      ((OracleComp.interpret answer p).run cache).toOuterMeasure
        {r | HasCollision stateEquiv Valid r.2} ≤
        ((collPotential (validCount Valid cache) qf * Fintype.card Tail +
          qi * Valid.card : ℕ) : ℝ≥0∞) *
          ((Fintype.card State - B : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  induction p with
  | pure a =>
    intro cache _ _ _ _ _ _ hnot
    simp [OracleComp.interpret_pure, StateT.run_pure, Probability.PMF.monad_pure_eq_pure,
      PMF.toOuterMeasure_pure_apply, hnot]
  | liftBind q cont ih =>
    intro cache qf qi hqf hqi htot hpb hnot
    unfold IsQueryBounded at htot
    rw [IsCostBounded.liftBind_iff] at hqf hqi htot
    have hlen : cache.length < B := Nat.lt_of_sub_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one htot.1)
    change ((answer q cache).bind fun res =>
      (OracleComp.interpret answer (cont res.1)).run res.2).toOuterMeasure _ ≤ _
    cases hca : cachedAnswer cache q with
    | some a =>
      rw [answer_of_cachedAnswer_eq_some hca, PMF.pure_bind]
      exact ih a cache ((hqf.2 a).mono (Nat.sub_le _ _)) ((hqi.2 a).mono (Nat.sub_le _ _))
        ((htot.2 a).mono (Nat.sub_le _ _)) hpb hnot
    | none =>
      have hne := hpb.freshAnswers_nonempty hca
      rw [answer_of_cachedAnswer_eq_none hca hne, PMF.bind_map, Function.comp_def]
      have hstep (a : State) (ha : a ∈ (PMF.uniformOfFinset _ hne).support)
          (hnc : ¬ HasCollision stateEquiv Valid (PermQuery.toCacheEntry ⟨q, a⟩ :: cache)) :=
        ih a (PermQuery.toCacheEntry ⟨q, a⟩ :: cache) (hqf.2 a) (hqi.2 a)
          ((htot.2 a).mono (by rw [List.length_cons, Nat.sub_sub]))
          (hpb.cons_toCacheEntry hca (by simpa using ha)) hnc
      cases q with
      | forward x =>
        obtain ⟨qf', rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ qf from hqf.1)
        rw [Nat.add_comm 1 qf']
        by_cases hx : x ∈ Valid
        · refine (Probability.PMF.toOuterMeasure_bind_le_add _ _
            {a | HasCollision stateEquiv Valid ((x, a) :: cache)} _ _ fun a ha hnc => by
              simpa only [PermQuery.toCacheEntry_forward, validCount_cons, hx, ↓reduceIte,
                permFwdCost, permInvCost, Nat.add_sub_cancel_left, tsub_zero] using
                hstep a ha hnc).trans ((add_le_add
                  (fwd_fresh_coll_prob_le stateEquiv Valid hne hlen hnot) le_rfl).trans_eq ?_)
          rw [← add_mul, ← Nat.cast_add]
          congr 2
          simp only [collPotential, Nat.choose_succ_succ, Nat.choose_one_right]
          ring
        · refine (Probability.PMF.toOuterMeasure_bind_le_add _ _ ∅ _ _ fun a ha _ => by
            simpa only [PermQuery.toCacheEntry_forward, validCount_cons, hx, ↓reduceIte, add_zero,
              permFwdCost, permInvCost, Nat.add_sub_cancel_left, tsub_zero] using
              hstep a ha (not_hasCollision_cons_of_not_mem stateEquiv Valid hx hnot)).trans ?_
          rw [MeasureTheory.measure_empty, zero_add]
          gcongr
          exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_succ _))
            (Nat.choose_le_choose 2 (Nat.le_succ _))
      | inverse y =>
        obtain ⟨qi', rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ qi from hqi.1)
        refine (Probability.PMF.toOuterMeasure_bind_le_add _ _ {a | a ∈ Valid} _ _
          fun a ha (hna : a ∉ Valid) => by
            simpa only [PermQuery.toCacheEntry_inverse, validCount_cons, hna, ↓reduceIte, add_zero,
              permFwdCost, permInvCost, Nat.add_sub_cancel_left, tsub_zero] using
              hstep a ha (not_hasCollision_cons_of_not_mem stateEquiv Valid hna hnot)).trans
          ((add_le_add (inv_fresh_valid_prob_le Valid hne hlen) le_rfl).trans_eq ?_)
        rw [← add_mul, ← Nat.cast_add]
        congr 2
        ring

private def checkCollProg (stateEquiv : State ≃ Digest × Tail) (Valid : Finset State)
    (p : OracleComp (PermOracleSpec State) (State × State)) :
    OracleComp (PermOracleSpec State) Bool := do
  let (x₁, x₂) ← p
  let y₁ ← OracleComp.query (.forward x₁)
  let y₂ ← OracleComp.query (.forward x₂)
  return decide (x₁ ∈ Valid ∧ x₂ ∈ Valid ∧ x₁ ≠ x₂ ∧ (stateEquiv y₁).1 = (stateEquiv y₂).1)

omit [Fintype Tail] [Fintype State] in
private lemma isCostBounded_checkCollProg (stateEquiv : State ≃ Digest × Tail)
    (Valid : Finset State) {cost : PermQuery State → ℕ} {c : ℕ}
    (hc : ∀ x, cost (.forward x) ≤ c)
    {p : OracleComp (PermOracleSpec State) (State × State)} {n : ℕ}
    (hp : IsCostBounded cost p n) :
    IsCostBounded cost (checkCollProg stateEquiv Valid p) (n + (c + c)) :=
  hp.bind fun (x₁, x₂) =>
    ((IsCostBounded.query (PermQuery.forward x₁)).bind fun _ =>
      (IsCostBounded.query (PermQuery.forward x₂)).bind fun _ =>
        .pure _ 0).mono (by
          have h1 := hc x₁
          have h2 := hc x₂
          omega)

omit [Fintype Tail] in
private lemma mem_support_checkCollProg_true [Nonempty State]
    (stateEquiv : State ≃ Digest × Tail) (Valid : Finset State)
    (p : OracleComp (PermOracleSpec State) (State × State))
    {res : Bool × Cache State}
    (hmem : res ∈ ((OracleComp.interpret answer
      (checkCollProg stateEquiv Valid p)).run []).support)
    (htrue : res.1 = true) :
    HasCollision stateEquiv Valid res.2 := by
  simp only [checkCollProg, OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
    OracleComp.run_interpret_pure] at hmem
  supp_cases hmem with ⟨⟨⟨x₁, x₂⟩, c₀⟩, _, ⟨y₁, c₁⟩, hy₁, ⟨y₂, c₂⟩, hy₂, rfl⟩
  simp only [decide_eq_true_eq] at htrue
  exact ⟨(x₁, y₁), subset_of_mem_support_answer hy₂ _ (toCacheEntry_mem_of_mem_support_answer hy₁),
    (x₂, y₂), toCacheEntry_mem_of_mem_support_answer hy₂,
    htrue.1, htrue.2.1, htrue.2.2.1, htrue.2.2.2⟩

/-- Bidirectional ideal-permutation collision bound: any adaptive `(Q_fwd, Q_inv)`-bounded
adversary outputs distinct `x₁, x₂ ∈ Valid` with `(stateEquiv (π x₁)).1 = (stateEquiv (π x₂)).1`
with probability at most `((Q_fwd + 2).choose 2 * |Tail| + Q_inv * |Valid|) / (|State| -
(Q_fwd + Q_inv + 2))` (with `0⁻¹ = ⊤` in `ℝ≥0∞`; finite whenever `Q_fwd + Q_inv + 2 < |State|`, and
`< 1` when the numerator is strictly less than `|State| - (Q_fwd + Q_inv + 2)`). -/
theorem permCollision_succProbability_le
    (stateEquiv : State ≃ Digest × Tail) (Valid : Finset State)
    (A : ProbOracleComp (PermOracleSpec State) (State × State)) {Q_fwd Q_inv : ℕ}
    (hFwd : IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost State)) A Q_fwd)
    (hInv : IsCostBounded (Sum.elim (fun _ => 0) (permInvCost State)) A Q_inv) :
    (Game.succProbability (permCollisionGame stateEquiv Valid A) : ℝ≥0∞) ≤
      (((Q_fwd + 2).choose 2 * Fintype.card Tail + Q_inv * Valid.card : ℕ) : ℝ≥0∞) *
        ((Fintype.card State - (Q_fwd + Q_inv + 2) : ℕ) : ℝ≥0∞)⁻¹ := by
  have : Nonempty State := by
    obtain ⟨pair, _⟩ := (OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifOracle
        (fun q => PMF.pure (evalPerm 1 q))) A).support_nonempty
    exact ⟨pair.1⟩
  have hsum_le : ProbOracleComp.IsQueryBounded A (Q_fwd + Q_inv) :=
    (hFwd.add hInv).of_le fun
      | .inl _ => le_rfl
      | .inr q => by cases q <;> exact le_rfl
  have hgame_eq : permCollisionGame stateEquiv Valid A =
      (ProbOracleComp.coinLaw A).bind fun ω =>
        (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π =>
          OracleComp.interpret (fun q => PMF.pure (evalPerm π q))
            (checkCollProg stateEquiv Valid (ProbOracleComp.fixCoins A ω)) := by
    unfold permCollisionGame
    peel_binds π
    rw [← ProbOracleComp.bind_interpret_fixCoins A (evalPerm π)]
    peel_binds ω
    simp only [checkCollProg, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.interpret_pure, evalPerm_forward, Probability.PMF.monad_bind_eq_bind,
      Probability.PMF.monad_pure_eq_pure, PMF.pure_bind]
  rw [Game.coe_succProbability_ennreal, hgame_eq, ← PMF.toOuterMeasure_apply_singleton]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun ω => ?_
  let p := checkCollProg stateEquiv Valid (ProbOracleComp.fixCoins A ω)
  have hlazy := uniform_interpret_eq_lazy p
  simp only [Probability.PMF.monad_bind_eq_bind] at hlazy
  rw [hlazy, PMF.toOuterMeasure_map_apply, ← PMF.toOuterMeasure_apply_inter_support]
  have hp_f := isCostBounded_checkCollProg stateEquiv Valid (c := 1) (fun _ => le_rfl)
    (ProbOracleComp.isCostBounded_fixCoins hFwd ω)
  have hp_i := isCostBounded_checkCollProg stateEquiv Valid (c := 0) (fun _ => le_rfl)
    (ProbOracleComp.isCostBounded_fixCoins hInv ω)
  have hp_tot := isCostBounded_checkCollProg stateEquiv Valid (c := 1) (fun _ => le_rfl)
    (ProbOracleComp.isQueryBounded_fixCoins hsum_le ω)
  have hbound := hasCollision_answer_prob_le stateEquiv Valid (B := Q_fwd + Q_inv + 2)
    p [] hp_f (by simpa using hp_i) (by simpa using hp_tot)
    isPartialBijection_nil (fun ⟨_, he, _⟩ => nomatch he)
  simp only [validCount, List.filter_nil, List.length_nil, collPotential, zero_mul,
    zero_add] at hbound
  refine le_trans ?_ hbound
  exact MeasureTheory.measure_mono fun r ⟨htrue, hmem⟩ =>
    mem_support_checkCollProg_true stateEquiv Valid _ hmem htrue

/-- Bidirectional ideal-permutation commitment collision-binding game for `spec`: draws
`π ← uniform (Equiv.Perm State)`, runs `A` with bidirectional query access to `π`, and accepts iff
`A` outputs distinct `(m₁, r₁) ≠ (m₂, r₂)` whose encoded states map to the same digest. -/
@[expose] noncomputable def permComCollisionGame {Msg Opening : Type}
    [DecidableEq Msg] [DecidableEq Opening]
    (spec : PermCommitmentSpec Msg Opening Digest Tail State)
    (A : ProbOracleComp (PermOracleSpec State) ((Msg × Opening) × (Msg × Opening))) : Game := do
  let π ← PMF.uniformOfFintype (Equiv.Perm State)
  let out ← OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (evalPerm π q))) A
  match out with
  | ((m₁, r₁), (m₂, r₂)) =>
    return decide ((m₁, r₁) ≠ (m₂, r₂) ∧
      (spec.stateEquiv (π (spec.encode m₁ r₁))).1 =
        (spec.stateEquiv (π (spec.encode m₂ r₂))).1)

/-- Bidirectional ideal-permutation commitment collision-binding bound for a `PermCommitmentSpec`
with jointly injective `encode`: any `(Q_fwd, Q_inv)`-bounded adversary finds distinct
`(m₁, r₁) ≠ (m₂, r₂)` sharing a digest with probability at most
`((Q_fwd + 2).choose 2 * |Tail| + Q_inv * (|Msg| * |Opening|)) / (|State| - (Q_fwd + Q_inv + 2))`.
-/
theorem permComCollision_succProbability_le {Msg Opening : Type}
    [Fintype Msg] [DecidableEq Msg] [Fintype Opening] [DecidableEq Opening]
    (spec : PermCommitmentSpec Msg Opening Digest Tail State)
    (henc : Function.Injective2 spec.encode)
    (A : ProbOracleComp (PermOracleSpec State) ((Msg × Opening) × (Msg × Opening)))
    {Q_fwd Q_inv : ℕ}
    (hFwd : IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost State)) A Q_fwd)
    (hInv : IsCostBounded (Sum.elim (fun _ => 0) (permInvCost State)) A Q_inv) :
    (Game.succProbability (permComCollisionGame spec A) : ℝ≥0∞) ≤
      (((Q_fwd + 2).choose 2 * Fintype.card Tail +
        Q_inv * (Fintype.card Msg * Fintype.card Opening) : ℕ) : ℝ≥0∞) *
        ((Fintype.card State - (Q_fwd + Q_inv + 2) : ℕ) : ℝ≥0∞)⁻¹ := by
  let encPair : Msg × Opening → State := fun (m, r) => spec.encode m r
  have hencPair : Function.Injective encPair := fun ⟨_, _⟩ ⟨_, _⟩ h => by
    obtain ⟨rfl, rfl⟩ := henc h
    rfl
  let valid : Finset State := Finset.univ.image encPair
  have hcard : valid.card = Fintype.card Msg * Fintype.card Opening := by
    rw [Finset.card_image_of_injective _ hencPair, Finset.card_univ, Fintype.card_prod]
  let f : (Msg × Opening) × (Msg × Opening) → State × State :=
    fun (p₁, p₂) => (encPair p₁, encPair p₂)
  have heq : permComCollisionGame spec A = permCollisionGame spec.stateEquiv valid (f <$> A) := by
    unfold permComCollisionGame permCollisionGame
    simp only [OracleComp.interpret_map, Probability.PMF.monad_bind_eq_bind,
      _root_.PMF.monad_map_eq_map]
    congr 1 with π : 1
    rw [PMF.bind_map]
    congr 1 with ⟨⟨m₁, r₁⟩, ⟨m₂, r₂⟩⟩ : 1
    have h1 : encPair (m₁, r₁) ∈ valid := Finset.mem_image_of_mem encPair (Finset.mem_univ (m₁, r₁))
    have h2 : encPair (m₂, r₂) ∈ valid := Finset.mem_image_of_mem encPair (Finset.mem_univ (m₂, r₂))
    simp only [Function.comp_def, f, h1, h2, true_and, hencPair.ne_iff]
    rfl
  rw [heq, ← hcard]
  exact permCollision_succProbability_le spec.stateEquiv valid (f <$> A)
    ((OracleComp.isCostBounded_map_iff f A Q_fwd).mpr hFwd)
    ((OracleComp.isCostBounded_map_iff f A Q_inv).mpr hInv)

end PermCollision

/-! ### Non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Non-injective finite-domain collision witness: `State = Fin 8 × Fin 16` (`|State| = 128`),
`Digest = Fin 8`, `Tail = Fin 16`, `Valid` of cardinality `16 > 8 = |Digest|` (so collisions exist
by pigeonhole), with a `(1, 1)`-query adversary bounded strictly below `1` (`64 / 124 < 1`). -/
private example :
    let valid : Finset (Fin 8 × Fin 16) :=
      Finset.univ.image fun i : Fin 16 => (⟨i.val % 8, by omega⟩, ⟨i.val / 8, by omega⟩)
    let A : ProbOracleComp (PermOracleSpec (Fin 8 × Fin 16))
        ((Fin 8 × Fin 16) × (Fin 8 × Fin 16)) := do
      let y ← ProbOracleComp.query (PermQuery.forward ((0 : Fin 8), (0 : Fin 16)))
      let x ← ProbOracleComp.query (PermQuery.inverse y)
      return (x, ((0 : Fin 8), (1 : Fin 16)))
    (Fintype.card (Fin 8) < valid.card) ∧
      (Game.succProbability (permCollisionGame (Equiv.refl _) valid A) : ℝ≥0∞) < 1 := by
  intro valid A
  have hcard : valid.card = 16 := by decide
  have hFwd : IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost (Fin 8 × Fin 16))) A 1 :=
    ((ProbOracleComp.isCostBounded_query (permFwdCost (Fin 8 × Fin 16))
        (PermQuery.forward ((0 : Fin 8), (0 : Fin 16)))).bind fun y : Fin 8 × Fin 16 =>
      (ProbOracleComp.isCostBounded_query (permFwdCost (Fin 8 × Fin 16))
          (PermQuery.inverse y)).bind fun _ => .pure _ 0).mono (by decide)
  have hInv : IsCostBounded (Sum.elim (fun _ => 0) (permInvCost (Fin 8 × Fin 16))) A 1 :=
    ((ProbOracleComp.isCostBounded_query (permInvCost (Fin 8 × Fin 16))
        (PermQuery.forward ((0 : Fin 8), (0 : Fin 16)))).bind fun y : Fin 8 × Fin 16 =>
      (ProbOracleComp.isCostBounded_query (permInvCost (Fin 8 × Fin 16))
          (PermQuery.inverse y)).bind fun _ => .pure _ 0).mono (by decide)
  have hcards : Fintype.card (Fin 8) = 8 ∧ Fintype.card (Fin 16) = 16 ∧
      Fintype.card (Fin 8 × Fin 16) = 128 := by simp
  refine ⟨by omega, (permCollision_succProbability_le (Equiv.refl _) valid A hFwd hInv).trans_lt ?_⟩
  rw [hcard, hcards.2.1, hcards.2.2]
  have hnum : ((1 + 2).choose 2 * 16 + 1 * 16 : ℕ) = 64 := by decide
  have hden : 128 - (1 + 1 + 2) = 124 := by decide
  rw [hnum, hden, ← div_eq_mul_inv, ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by simp))]
  norm_num

/-- Non-degenerate `permComCollision_succProbability_le` witness: `Msg = Fin 4`, `Opening = Fin 4`,
`Digest = Fin 8`, `Tail = Fin 16`, `|Msg| * |Opening| = 16 > 8 = |Digest|` (so commitment
collisions exist by pigeonhole), with a `(1, 1)`-query adversary bounded below `1`
(`64 / 124 < 1`). -/
private example :
    let spec : PermCommitmentSpec (Fin 4) (Fin 4) (Fin 8) (Fin 16) (Fin 8 × Fin 16) :=
      { stateEquiv := Equiv.refl _
        encode := fun m r => (⟨m.val, by omega⟩, ⟨r.val, by omega⟩)
        encode_inj := fun _ _ _ h =>
          Fin.ext (congrArg (fun t : Fin 16 => t.val) (Prod.mk.inj h).2) }
    let A : ProbOracleComp (PermOracleSpec (Fin 8 × Fin 16))
        ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) := do
      let y ← ProbOracleComp.query (PermQuery.forward ((0 : Fin 8), (0 : Fin 16)))
      let _ ← ProbOracleComp.query (PermQuery.inverse y)
      return (((0 : Fin 4), (0 : Fin 4)), ((0 : Fin 4), (1 : Fin 4)))
    (Fintype.card (Fin 8) < Fintype.card (Fin 4) * Fintype.card (Fin 4)) ∧
      (Game.succProbability (permComCollisionGame spec A) : ℝ≥0∞) < 1 := by
  intro spec A
  have henc : Function.Injective2 spec.encode := fun _ _ _ _ h =>
    ⟨Fin.ext (congrArg (fun t : Fin 8 => t.val) (Prod.mk.inj h).1),
      Fin.ext (congrArg (fun t : Fin 16 => t.val) (Prod.mk.inj h).2)⟩
  have hFwd : IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost (Fin 8 × Fin 16))) A 1 :=
    ((ProbOracleComp.isCostBounded_query (permFwdCost (Fin 8 × Fin 16))
        (PermQuery.forward ((0 : Fin 8), (0 : Fin 16)))).bind fun y : Fin 8 × Fin 16 =>
      (ProbOracleComp.isCostBounded_query (permFwdCost (Fin 8 × Fin 16))
          (PermQuery.inverse y)).bind fun _ => .pure _ 0).mono (by decide)
  have hInv : IsCostBounded (Sum.elim (fun _ => 0) (permInvCost (Fin 8 × Fin 16))) A 1 :=
    ((ProbOracleComp.isCostBounded_query (permInvCost (Fin 8 × Fin 16))
        (PermQuery.forward ((0 : Fin 8), (0 : Fin 16)))).bind fun y : Fin 8 × Fin 16 =>
      (ProbOracleComp.isCostBounded_query (permInvCost (Fin 8 × Fin 16))
          (PermQuery.inverse y)).bind fun _ => .pure _ 0).mono (by decide)
  have hcards : Fintype.card (Fin 4) = 4 ∧ Fintype.card (Fin 8) = 8 ∧
      Fintype.card (Fin 16) = 16 ∧ Fintype.card (Fin 8 × Fin 16) = 128 := by simp
  refine ⟨by rw [hcards.1, hcards.2.1]; omega,
    (permComCollision_succProbability_le spec henc A hFwd hInv).trans_lt ?_⟩
  rw [hcards.1, hcards.2.2.1, hcards.2.2.2]
  have hnum : ((1 + 2).choose 2 * 16 + 1 * (4 * 4) : ℕ) = 64 := by decide
  have hden : 128 - (1 + 1 + 2) = 124 := by decide
  rw [hnum, hden, ← div_eq_mul_inv, ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by simp))]
  norm_num

end NonVacuityWitnesses

end Cslib.Crypto.Protocols.Commitment.IdealPerm
