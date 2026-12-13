/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
public import CslibFrontier.Languages.Probabilistic.RandomOracle
public import Mathlib.Data.Fintype.Pi

import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.UniformPattern
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Positivity

/-!
# Random-Oracle Caches, Logged `ProbOracleComp` Executions, and Exact Factorization

This module provides foundational random-oracle machinery for modeling interactive key-exchange
protocols in the random oracle model (Layer 1 of the Impagliazzo–Rudich / Barak–Mahmoody roadmap
tracked at https://github.com/cslib-community/cslib-frontier/issues/13735):

## Main definitions

* `Cslib.Crypto.KeyExchange.RandomOracle.ROSpec`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROCache`,
  `Cslib.Crypto.KeyExchange.RandomOracle.roCacheDom`,
  `Cslib.Crypto.KeyExchange.RandomOracle.roAgreesCache`,
  `Cslib.Crypto.KeyExchange.RandomOracle.roLogQueries`,
  `Cslib.Crypto.KeyExchange.RandomOracle.roAgreesLog`,
  `Cslib.Crypto.KeyExchange.RandomOracle.HasIntersection`: random-oracle caches, chronological
  query logs, oracle agreement predicates, and the unseen-intersection event.
* `Cslib.Crypto.KeyExchange.RandomOracle.roIntrinsicWeight`: oracle-free intrinsic coin weight
  for a `ProbOracleComp` executed via `Cslib.ProbOracleComp.runLog`.
* `Cslib.Crypto.KeyExchange.RandomOracle.BoundedLog`,
  `Cslib.Crypto.KeyExchange.RandomOracle.BoundedLog.nil`: finite length-bounded query logs.

## Main results

* `Cslib.Crypto.KeyExchange.RandomOracle.roAgreesCache_prob_toReal`,
  `Cslib.Crypto.KeyExchange.RandomOracle.roAgreesCache_prob_toReal_pos`: exact agreement probability
  `(|Digest| ^ |dom(E)|)⁻¹` and positivity under a uniform random oracle.
* `Cslib.Crypto.KeyExchange.RandomOracle.roAgreesLog_prod_factorization`: exact product
  factorization under `RandomOracle.complete` when `Q_A ∩ Q_B ⊆ dom(E)`.
* `Cslib.Crypto.KeyExchange.RandomOracle.eval_runLog_sample_bind`,
  `Cslib.Crypto.KeyExchange.RandomOracle.eval_runLog_query_bind`: step equations for
  `ProbComp.eval (prog.runLog fun q => pure (H q))` on private random draws and oracle queries.
* `Cslib.Crypto.KeyExchange.RandomOracle.eval_runLog_apply_eq_intrinsicWeight`,
  `Cslib.Crypto.KeyExchange.RandomOracle.roIntrinsicWeight_le_one`: pointwise decomposition of
  `ProbComp.eval (prog.runLog fun q => pure (H q))` into log agreement and intrinsic weight.

## References

Citations use bibliographic metadata only (`references.bib`); full texts were not inspected
locally and no paper-internal numbering is claimed:

* [R. Impagliazzo, S. Rudich, *Limits on the Provable Consequences of One-Way
  Permutations*][ImpagliazzoRudich1989], STOC 1989, 44–61.
* [B. Barak, M. Mahmoody-Ghidary, *Merkle Puzzles Are Optimal -- An O(n²)-Query Attack on Any
  Key Exchange from a Random Oracle*][BarakMahmoody2009], CRYPTO 2009, LNCS 5677, 374–390.
-/

public section

namespace Cslib.Crypto.KeyExchange.RandomOracle

open Cslib.Probability Finset
open scoped BigOperators ENNReal

/-! ### Random-oracle caches, logs, and intersection predicate -/

/-- Oracle specification for a random oracle `Query → Digest`. -/
abbrev ROSpec (Query Digest : Type) : OracleSpec Query :=
  fun _ => Digest

/-- Partial oracle table recording query-answer pairs known to an eavesdropper. -/
abbrev ROCache (Query Digest : Type) : Type :=
  Cslib.RandomOracle.Cache (ROSpec Query Digest)

/-- Domain of a partial oracle cache `E`: queries whose answer is fixed in `E`. -/
@[expose] def roCacheDom {Query Digest : Type} [Fintype Query]
    (E : ROCache Query Digest) : Finset Query :=
  Finset.univ.filter fun x => (E x).isSome

/-- Oracle `H` agrees with partial table `E` on every fixed coordinate. -/
@[expose] def roAgreesCache {Query Digest : Type}
    (H : Query → Digest) (E : ROCache Query Digest) : Prop :=
  ∀ x d, E x = some d → H x = d

/-- Set of distinct queries recorded in a chronological query-answer log. -/
@[expose] def roLogQueries {Query Digest : Type} [DecidableEq Query]
    (L : List (Query × Digest)) : Finset Query :=
  (L.map Prod.fst).toFinset

/-- Oracle `H` agrees with every entry `(q, d)` in the query-answer log `L`. -/
@[expose] def roAgreesLog {Query Digest : Type}
    (H : Query → Digest) (L : List (Query × Digest)) : Prop :=
  ∀ entry ∈ L, H entry.1 = entry.2

instance instDecidableRoAgreesLog {Query Digest : Type} [DecidableEq Digest]
    (H : Query → Digest) (L : List (Query × Digest)) : Decidable (roAgreesLog H L) :=
  decidable_of_iff (L.all (fun e => decide (H e.1 = e.2)) = true) <| by
    simp [roAgreesLog, List.all_eq_true]

/-- Alice and Bob share an intersection query that Eve has not learned. -/
@[expose] def HasIntersection {Query : Type} (Q_A Q_B Q_E : Finset Query) : Prop :=
  ∃ x, x ∈ Q_A ∧ x ∈ Q_B ∧ x ∉ Q_E

instance instDecidableHasIntersection {Query : Type} [DecidableEq Query]
    (Q_A Q_B Q_E : Finset Query) : Decidable (HasIntersection Q_A Q_B Q_E) :=
  decidable_of_iff (∃ x ∈ Q_A, x ∈ Q_B ∧ x ∉ Q_E)
    ⟨fun ⟨x, hA, hB, hE⟩ => ⟨x, hA, hB, hE⟩, fun ⟨x, hA, hB, hE⟩ => ⟨x, hA, hB, hE⟩⟩

/-- Absence of an unseen intersection query is equivalent to `Q_A ∩ Q_B ⊆ Q_E`. -/
theorem not_hasIntersection_iff_inter_subset {Query : Type} [DecidableEq Query]
    (Q_A Q_B Q_E : Finset Query) :
    ¬ HasIntersection Q_A Q_B Q_E ↔ Q_A ∩ Q_B ⊆ Q_E := by
  simp only [HasIntersection, Finset.subset_iff, Finset.mem_inter, not_exists, not_and, not_not]
  exact ⟨fun h x ⟨ha, hb⟩ => h x ha hb, fun h x ha hb => h ⟨ha, hb⟩⟩

/-- Cardinality decomposition of `Q_A ∪ Q_B ∪ Q_E` when `Q_A ∩ Q_B ⊆ Q_E`. -/
private theorem card_union_union_eq_of_inter_subset {Query : Type} [DecidableEq Query]
    {Q_A Q_B Q_E : Finset Query} (h : Q_A ∩ Q_B ⊆ Q_E) :
    (Q_A ∪ Q_B ∪ Q_E).card = Q_E.card + (Q_A \ Q_E).card + (Q_B \ Q_E).card := by
  have h1 : Q_A ∪ Q_B ∪ Q_E = Q_E ∪ (Q_A \ Q_E) ∪ (Q_B \ Q_E) := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  have hd2 : Disjoint (Q_E ∪ (Q_A \ Q_E)) (Q_B \ Q_E) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 => by
      rcases Finset.mem_sdiff.mp hx2 with ⟨hB, hnotE⟩
      rcases Finset.mem_union.mp hx1 with hE | hAs
      · exact hnotE hE
      · exact hnotE (h (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hAs).1, hB⟩))
  rw [h1, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint Finset.disjoint_sdiff]

/-- Extending uniform oracle draws pointwise along a partial cache `E` produces `complete E`. -/
private theorem complete_eq_map (Query Digest : Type)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (E : ROCache Query Digest) :
    Cslib.RandomOracle.complete (Function.const Query (PMF.uniformOfFintype Digest)) E =
      (PMF.uniformOfFintype (Query → Digest)).map fun H q => (E q).getD (H q) := by
  rw [Cslib.RandomOracle.complete, ← Cslib.Probability.PMF.pi_uniformOfFintype,
    ← Cslib.Probability.PMF.pi_map]
  refine congr_arg Cslib.Probability.PMF.pi (funext fun q => ?_)
  cases hq : E q with
  | none => exact (PMF.map_id _).symm
  | some val =>
    change PMF.pure val = (PMF.uniformOfFintype Digest).map fun _ => val
    exact (PMF.map_const _ _).symm

/-- Probability under `complete E` that `H` agrees with witness `H₀` on `S`. -/
private theorem complete_agree_set_prob {Query Digest : Type} [Fintype Query] [DecidableEq Query]
    [Fintype Digest] [Nonempty Digest]
    (E : ROCache Query Digest) (S : Finset Query) (H₀ : Query → Digest)
    (hE : roAgreesCache H₀ E) :
    ((Cslib.RandomOracle.complete (Function.const Query (PMF.uniformOfFintype Digest))
        E).toOuterMeasure
      {H | ∀ x ∈ S, H x = H₀ x}).toReal =
        ((Fintype.card Digest : ℝ) ^ (S \ roCacheDom E).card)⁻¹ := by
  rw [complete_eq_map, PMF.toOuterMeasure_map_apply]
  have hpre : (fun (H : Query → Digest) q => (E q).getD (H q)) ⁻¹' {H | ∀ x ∈ S, H x = H₀ x} =
      {H : Query → Digest | ∀ x ∈ S \ roCacheDom E, H x = H₀ x} := by
    ext H
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_sdiff, roCacheDom,
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h x ⟨hx, hnot⟩ => ?_, fun h x hx => ?_⟩
    · have hnone : E x = none := Option.not_isSome_iff_eq_none.mp hnot
      simpa [hnone] using h x hx
    · cases hq : E x with
      | none => exact h x ⟨hx, by simp [hq]⟩
      | some d => simp [hE x d hq]
  rw [hpre, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_pi_eqOn]
  ennreal_to_real

/-- Probability under the uniform random oracle that `H` agrees with partial cache `E`. -/
theorem roAgreesCache_prob_toReal {Query Digest : Type} [Fintype Query] [DecidableEq Query]
    [Fintype Digest] [Nonempty Digest] (E : ROCache Query Digest) :
    ((PMF.uniformOfFintype (Query → Digest)).toOuterMeasure {H | roAgreesCache H E}).toReal =
      ((Fintype.card Digest : ℝ) ^ (roCacheDom E).card)⁻¹ := by
  let H0 : Query → Digest := fun x => (E x).getD (Classical.choice inferInstance)
  have hset : {H : Query → Digest | roAgreesCache H E} =
      {H | ∀ x ∈ roCacheDom E, H x = H0 x} := by
    ext H
    simp only [Set.mem_ofPred_eq, roAgreesCache, roCacheDom, Finset.mem_filter, Finset.mem_univ,
      true_and, H0]
    exact ⟨fun h x hx => let ⟨d, hd⟩ := Option.isSome_iff_exists.mp hx; by simp [hd, h x d hd],
      fun h x d hd => by simpa [hd] using h x (by simp [hd])⟩
  rw [hset, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_pi_eqOn]
  ennreal_to_real

/-- `roAgreesCache` probability is strictly positive for any nonempty digest type. -/
theorem roAgreesCache_prob_toReal_pos {Query Digest : Type} [Fintype Query] [DecidableEq Query]
    [Fintype Digest] [Nonempty Digest] (E : ROCache Query Digest) :
    0 < ((PMF.uniformOfFintype (Query → Digest)).toOuterMeasure
      {H | roAgreesCache H E}).toReal := by
  rw [roAgreesCache_prob_toReal]
  have hd : (0 : ℝ) < Fintype.card Digest := Nat.cast_pos.mpr Fintype.card_pos
  positivity

/-- Construct a joint witness oracle from consistent Alice and Bob witnesses when their query
intersection lies inside `dom(E)`. -/
private theorem exists_joint_witness {Query Digest : Type} [Fintype Query] [DecidableEq Query]
    (E : ROCache Query Digest) (L_A L_B : List (Query × Digest))
    (hdisj : roLogQueries L_A ∩ roLogQueries L_B ⊆ roCacheDom E)
    (hA : ∃ H_A, roAgreesLog H_A L_A ∧ roAgreesCache H_A E)
    (hB : ∃ H_B, roAgreesLog H_B L_B ∧ roAgreesCache H_B E) :
    ∃ H0 : Query → Digest, roAgreesLog H0 L_A ∧ roAgreesLog H0 L_B ∧ roAgreesCache H0 E := by
  obtain ⟨H_A, hLA, hEA⟩ := hA
  obtain ⟨H_B, hLB, hEB⟩ := hB
  refine ⟨fun x => if x ∈ roLogQueries L_A then H_A x else H_B x, fun e he => by
      have hx : e.1 ∈ roLogQueries L_A := List.mem_toFinset.mpr (List.mem_map_of_mem he)
      simp [hx, hLA e he], fun e he => ?_,
    fun x d hx => by by_cases h : x ∈ roLogQueries L_A <;> simp [h, hEA x d hx, hEB x d hx]⟩
  by_cases hx : e.1 ∈ roLogQueries L_A
  · have hxE := hdisj (Finset.mem_inter.mpr ⟨hx, List.mem_toFinset.mpr (List.mem_map_of_mem he)⟩)
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hxE).2
    simp [hx, hEA e.1 d hd, (hEB e.1 d hd).symm.trans (hLB e he)]
  · simp [hx, hLB e he]

/-- When a witness `H0` agrees with a log `L`, agreeing with `L` equals agreeing with `H0` on
`roLogQueries L`. -/
private theorem agreesLog_eq_agrees_on_queries {Query Digest : Type} [DecidableEq Query]
    (H0 : Query → Digest) (L : List (Query × Digest)) (hL : roAgreesLog H0 L) :
    {H : Query → Digest | roAgreesLog H L} = {H | ∀ x ∈ roLogQueries L, H x = H0 x} := by
  ext H
  simp only [Set.mem_ofPred_eq, roAgreesLog, roLogQueries, List.mem_toFinset, List.mem_map]
  exact ⟨fun h x ⟨e, he, hxe⟩ => hxe ▸ (h e he).trans (hL e he).symm,
    fun h e he => (h e.1 ⟨e, he, rfl⟩).trans (hL e he)⟩

/-- Zero-probability helper when no oracle simultaneously agrees with a log `L` and cache `E`. -/
private theorem complete_agreesLog_eq_zero_of_not_exists {Query Digest : Type}
    [Fintype Query] [Fintype Digest] [Nonempty Digest]
    (E : ROCache Query Digest) (L : List (Query × Digest))
    (hnone : ¬ ∃ H, roAgreesLog H L ∧ roAgreesCache H E) :
    (Cslib.RandomOracle.complete (Function.const Query (PMF.uniformOfFintype Digest))
        E).toOuterMeasure
      {H | roAgreesLog H L} = 0 := by
  rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  intro H hsupp hH
  exact hnone ⟨H, hH, fun x d hd =>
    Cslib.RandomOracle.complete_agrees
      (Function.const Query (PMF.uniformOfFintype Digest)) E H hsupp x d hd⟩

/-- Exact random-oracle factorization for two query logs whose intersection lies inside `dom(E)`. -/
theorem roAgreesLog_prod_factorization {Query Digest : Type} [Fintype Query] [DecidableEq Query]
    [Fintype Digest] [Nonempty Digest]
    (E : ROCache Query Digest) (L_A L_B : List (Query × Digest))
    (hdisj : roLogQueries L_A ∩ roLogQueries L_B ⊆ roCacheDom E) :
    ((PMF.uniformOfFintype (Query → Digest)).toOuterMeasure
        {H | roAgreesLog H L_A ∧ roAgreesLog H L_B ∧ roAgreesCache H E}).toReal =
      ((PMF.uniformOfFintype (Query → Digest)).toOuterMeasure {H | roAgreesCache H E}).toReal *
        ((Cslib.RandomOracle.complete (Function.const Query (PMF.uniformOfFintype Digest))
            E).toOuterMeasure
          {H | roAgreesLog H L_A}).toReal *
        ((Cslib.RandomOracle.complete (Function.const Query (PMF.uniformOfFintype Digest))
            E).toOuterMeasure
          {H | roAgreesLog H L_B}).toReal := by
  by_cases hA : ∃ H_A, roAgreesLog H_A L_A ∧ roAgreesCache H_A E
  · by_cases hB : ∃ H_B, roAgreesLog H_B L_B ∧ roAgreesCache H_B E
    · obtain ⟨H0, hH0_A, hH0_B, hH0_E⟩ := exists_joint_witness E L_A L_B hdisj hA hB
      have hEqA := agreesLog_eq_agrees_on_queries H0 L_A hH0_A
      have hEqB := agreesLog_eq_agrees_on_queries H0 L_B hH0_B
      have hEqAll : {H : Query → Digest | roAgreesLog H L_A ∧ roAgreesLog H L_B ∧
            roAgreesCache H E} =
          {H | ∀ x ∈ roLogQueries L_A ∪ roLogQueries L_B ∪ roCacheDom E, H x = H0 x} := by
        ext H
        simp only [Set.ext_iff, Set.mem_ofPred_eq] at hEqA hEqB
        simp only [Set.mem_ofPred_eq, hEqA H, hEqB H, Finset.mem_union, or_imp, forall_and]
        have hE : roAgreesCache H E ↔ ∀ x ∈ roCacheDom E, H x = H0 x := by
          simp only [roAgreesCache, roCacheDom, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h x hx => let ⟨d, hd⟩ := Option.isSome_iff_exists.mp hx;
              (h x d hd).trans (hH0_E x d hd).symm,
            fun h x d hd => (h x (by simp [hd])).trans (hH0_E x d hd)⟩
        rw [hE, and_assoc]
      rw [hEqAll, hEqA, hEqB, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_pi_eqOn,
        roAgreesCache_prob_toReal E, complete_agree_set_prob E _ H0 hH0_E,
        complete_agree_set_prob E _ H0 hH0_E]
      ennreal_to_real
      rw [card_union_union_eq_of_inter_subset hdisj, pow_add, pow_add, mul_inv, mul_inv]
    · have h0L : (PMF.uniformOfFintype (Query → Digest)).toOuterMeasure
          {H | roAgreesLog H L_A ∧ roAgreesLog H L_B ∧ roAgreesCache H E} = 0 := by
        rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
        intro H _ hH; exact hB ⟨H, hH.2.1, hH.2.2⟩
      simp [h0L, complete_agreesLog_eq_zero_of_not_exists E L_B hB]
  · have h0L : (PMF.uniformOfFintype (Query → Digest)).toOuterMeasure
        {H | roAgreesLog H L_A ∧ roAgreesLog H L_B ∧ roAgreesCache H E} = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      intro H _ hH; exact hA ⟨H, hH.1, hH.2.2⟩
    simp [h0L, complete_agreesLog_eq_zero_of_not_exists E L_A hA]

/-! ### Logged `ProbOracleComp.runLog` execution and oracle-free intrinsic weights -/

/-- Intrinsic (oracle-free) coin-probability weight for `prog` to yield output `a` on query log
`tr` when oracle queries are answered sequentially from `tr`. -/
@[expose] noncomputable def roIntrinsicWeight {Query Digest α : Type}
    [DecidableEq Query] [DecidableEq Digest] [DecidableEq α] :
    ProbOracleComp (ROSpec Query Digest) α → α → List (Query × Digest) → ℝ≥0∞
  | .pure b, a, tr => if a = b ∧ tr = [] then 1 else 0
  | .liftBind (.inl n) cont, a, tr =>
      (n + 1 : ℝ≥0∞)⁻¹ * ∑ i : Fin (n + 1), roIntrinsicWeight (cont i) a tr
  | .liftBind (.inr q) cont, a, tr =>
      match tr with
      | (q', d) :: rest => if q' = q then roIntrinsicWeight (cont d) a rest else 0
      | [] => 0

/-- Simplification of `roIntrinsicWeight` on `pure`. -/
private theorem roIntrinsicWeight_pure {Query Digest α : Type}
    [DecidableEq Query] [DecidableEq Digest] [DecidableEq α]
    (b a : α) (tr : List (Query × Digest)) :
    roIntrinsicWeight (Query := Query) (Digest := Digest) (pure b) a tr =
      if a = b ∧ tr = [] then 1 else 0 := rfl

/-- Simplification of `roIntrinsicWeight` on a private uniform draw. -/
private theorem roIntrinsicWeight_sample_bind {Query Digest α : Type}
    [DecidableEq Query] [DecidableEq Digest] [DecidableEq α]
    (n : ℕ) (cont : Fin (n + 1) → ProbOracleComp (ROSpec Query Digest) α)
    (a : α) (tr : List (Query × Digest)) :
    roIntrinsicWeight (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) a tr =
      (n + 1 : ℝ≥0∞)⁻¹ * ∑ i : Fin (n + 1), roIntrinsicWeight (cont i) a tr := by
  rw [ProbOracleComp.sample_unifFin]; rfl

/-- Simplification of `roIntrinsicWeight` on an external oracle query. -/
private theorem roIntrinsicWeight_query_bind {Query Digest α : Type}
    [DecidableEq Query] [DecidableEq Digest] [DecidableEq α]
    (q : Query) (cont : Digest → ProbOracleComp (ROSpec Query Digest) α)
    (a : α) (tr : List (Query × Digest)) :
    roIntrinsicWeight (ProbOracleComp.query q >>= cont) a tr =
      match tr with
      | (q', d) :: rest => if q' = q then roIntrinsicWeight (cont d) a rest else 0
      | [] => 0 := by
  have h : (ProbOracleComp.query q >>= cont) =
      (PFunctor.FreeM.liftBind (Sum.inr q) cont : ProbOracleComp (ROSpec Query Digest) α) := by
    simp [ProbOracleComp.query, OracleComp.query, PFunctor.FreeM.bind_eq_bind]
  rw [h]
  cases tr <;> rfl

/-- Evaluating `ProbComp.eval (prog.runLog fun q => pure (H q))` on a private sample step. -/
theorem eval_runLog_sample_bind {Query Digest α : Type} (H : Query → Digest) (n : ℕ)
    (cont : Fin (n + 1) → ProbOracleComp (ROSpec Query Digest) α) :
    ProbComp.eval ((ProbOracleComp.sample (ProbComp.unifFin n) >>= cont).runLog
        fun q => pure (H q)) =
      (PMF.uniformOfFintype (Fin (n + 1))).bind fun a =>
        ProbComp.eval ((cont a).runLog fun q => pure (H q)) := by
  rw [ProbOracleComp.runLog, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
    StateT.run_bind, StateT.run_lift]
  simp [bind_pure_comp, ProbComp.eval_unifFin, ProbComp.eval_bind, ProbOracleComp.runLog]

/-- Evaluating `ProbComp.eval (prog.runLog fun q => pure (H q))` on an external query step. -/
theorem eval_runLog_query_bind {Query Digest α : Type} (H : Query → Digest) (q₀ : Query)
    (cont : Digest → ProbOracleComp (ROSpec Query Digest) α) :
    ProbComp.eval ((ProbOracleComp.query q₀ >>= cont).runLog fun q => pure (H q)) =
      (ProbComp.eval ((cont (H q₀)).runLog fun q => pure (H q))).map fun p =>
        (p.1, (q₀, H q₀) :: p.2) := by
  rw [ProbOracleComp.runLog, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
    StateT.run_bind, show StateT.run (σ := List (Query × Digest)) (m := ProbComp) (α := Digest)
      ((fun q log => (fun r => (r, log ++ [(q, r)])) <$> (pure (H q) : ProbComp Digest)) q₀)
      [] = pure (H q₀, [(q₀, H q₀)]) from by simp [StateT.run],
    pure_bind, ProbOracleComp.eval_runState]
  have heval : (fun q (log : List (Query × Digest)) =>
      ProbComp.eval ((fun r => (r, log ++ [(q, r)])) <$> (pure (H q) : ProbComp Digest))) =
      fun q log => PMF.pure (H q, log ++ [(q, H q)]) :=
    funext fun _ => funext fun _ => by simp [ProbComp.eval_pure]
  simpa [ProbOracleComp.runLog, ProbOracleComp.eval_runState, heval] using
    (ProbOracleComp.runWith_map_state
      (fun q log => PMF.pure (H q, log ++ [(q, H q)]))
      (fun q log => PMF.pure (H q, log ++ [(q, H q)]))
      ((q₀, H q₀) :: ·) (fun _ _ => by simp) (cont (H q₀)) []).symm

/-- Query-step case of `eval_runLog_apply_eq_intrinsicWeight`. -/
private theorem eval_runLog_query_bind_apply {Query Digest α : Type}
    [DecidableEq Query] [DecidableEq Digest] [DecidableEq α]
    (H : Query → Digest) (q : Query) (cont : Digest → ProbOracleComp (ROSpec Query Digest) α)
    (a : α)
    (ih : ∀ d tr,
      ProbComp.eval ((cont d).runLog fun q' => pure (H q')) (a, tr) =
        if roAgreesLog H tr then roIntrinsicWeight (cont d) a tr else 0)
    (tr : List (Query × Digest)) :
    ProbComp.eval ((ProbOracleComp.query q >>= cont).runLog fun q' => pure (H q')) (a, tr) =
      if roAgreesLog H tr then
        roIntrinsicWeight (ProbOracleComp.query q >>= cont) a tr
      else 0 := by
  rw [eval_runLog_query_bind H q cont, PMF.map_apply, roIntrinsicWeight_query_bind]
  rcases tr with _ | ⟨⟨q', d⟩, rest⟩
  · simp
  · by_cases hq : q' = q
    · subst hq
      by_cases hdH : H q' = d
      · subst hdH
        have htsum : (∑' p : α × List (Query × Digest),
            if (a, (q', H q') :: rest) = (p.1, (q', H q') :: p.2) then
              ProbComp.eval ((cont (H q')).runLog fun q'' => pure (H q'')) p else 0) =
            ProbComp.eval ((cont (H q')).runLog fun q'' => pure (H q'')) (a, rest) :=
          (tsum_eq_single (a, rest) fun ⟨a', r'⟩ hne => by
            simp only [Prod.mk.injEq, List.cons.injEq, true_and, ite_eq_right_iff]
            rintro ⟨rfl, rfl⟩; exact absurd rfl hne).trans (by simp)
        simpa [show roAgreesLog H ((q', H q') :: rest) ↔ roAgreesLog H rest from by
          simp [roAgreesLog]] using htsum.trans (ih (H q') rest)
      · simp only [Prod.mk.injEq, List.cons.injEq, Ne.symm hdH, false_and, and_false, ↓reduceIte,
          tsum_zero, show ¬ roAgreesLog H ((q', d) :: rest) from
            fun h => hdH (h _ (List.mem_cons_self ..))]
    · simp [hq]

/-- Exact factorization of `ProbComp.eval (prog.runLog fun q => pure (H q))` into the
oracle-consistency indicator and the oracle-independent `roIntrinsicWeight`. -/
theorem eval_runLog_apply_eq_intrinsicWeight {Query Digest α : Type}
    [DecidableEq Query] [DecidableEq Digest] [DecidableEq α]
    (H : Query → Digest) (prog : ProbOracleComp (ROSpec Query Digest) α)
    (a : α) (tr : List (Query × Digest)) :
    ProbComp.eval (prog.runLog fun q => pure (H q)) (a, tr) =
      if roAgreesLog H tr then roIntrinsicWeight prog a tr else 0 := by
  induction prog using ProbOracleComp.induction generalizing tr with
  | pure b =>
    rw [ProbOracleComp.runLog, ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure,
      PMF.pure_apply, roIntrinsicWeight_pure]
    by_cases h : a = b ∧ tr = []
    · rcases h with ⟨rfl, rfl⟩; simp [roAgreesLog]
    · simp only [Prod.mk.injEq, h, ↓reduceIte]; split_ifs <;> rfl
  | sample_bind n cont ih =>
    rw [eval_runLog_sample_bind H n cont, PMF.bind_apply, tsum_fintype,
      roIntrinsicWeight_sample_bind]
    simp_rw [ih, PMF.uniformOfFintype_apply, Fintype.card_fin]
    by_cases hag : roAgreesLog H tr <;> simp [hag, Finset.mul_sum]
  | query_bind q cont ih =>
    exact eval_runLog_query_bind_apply H q cont a ih tr

/-- Intrinsic weights are bounded by `1`. -/
theorem roIntrinsicWeight_le_one {Query Digest α : Type}
    [DecidableEq Query] [DecidableEq Digest] [DecidableEq α]
    (prog : ProbOracleComp (ROSpec Query Digest) α) (a : α) (tr : List (Query × Digest)) :
    roIntrinsicWeight prog a tr ≤ 1 := by
  induction prog using ProbOracleComp.induction generalizing tr with
  | pure b =>
    rw [roIntrinsicWeight_pure]
    split_ifs <;> [exact le_rfl; exact zero_le]
  | sample_bind n cont ih =>
    rw [roIntrinsicWeight_sample_bind]
    calc (n + 1 : ℝ≥0∞)⁻¹ * ∑ i : Fin (n + 1), roIntrinsicWeight (cont i) a tr
        ≤ (n + 1 : ℝ≥0∞)⁻¹ * ∑ _i : Fin (n + 1), (1 : ℝ≥0∞) := by
          gcongr with i _; exact ih i tr
      _ = (n + 1 : ℝ≥0∞)⁻¹ * (n + 1 : ℝ≥0∞) := by simp
      _ = 1 := ENNReal.inv_mul_cancel (by positivity) (by simp)
  | query_bind q cont ih =>
    rw [roIntrinsicWeight_query_bind]
    cases tr with
    | nil => exact zero_le
    | cons hd rest =>
      rcases hd with ⟨q', d⟩
      dsimp only
      split_ifs <;> [exact ih d rest; exact zero_le]

/-! ### Bounded query-answer logs (finite carriers) -/

/-- Query-answer log of length at most `b`. -/
structure BoundedLog (Query Digest : Type) (b : ℕ) where
  /-- Chronological query-answer entries. -/
  entries : List (Query × Digest)
  /-- Length bound on the log. -/
  length_le : entries.length ≤ b
  deriving DecidableEq

instance instFintypeBoundedLog (Query Digest : Type) (b : ℕ) [Fintype Query] [Fintype Digest] :
    Fintype (BoundedLog Query Digest b) :=
  let eqv : BoundedLog Query Digest b ≃ (k : Fin (b + 1)) × (Fin k.val → Query × Digest) :=
    { toFun := fun L =>
        ⟨⟨L.entries.length, Nat.lt_succ_of_le L.length_le⟩, fun i => L.entries.get i⟩
      invFun := fun p => ⟨List.ofFn p.2, by rw [List.length_ofFn]; exact Nat.le_of_lt_succ p.1.isLt⟩
      left_inv := fun L => by
        cases L with
        | mk entries hle => simp only [BoundedLog.mk.injEq]; exact List.ofFn_get entries
      right_inv := fun p => by
        rcases p with ⟨⟨k, hk⟩, f⟩
        have hlen : (List.ofFn f).length = k := List.length_ofFn
        refine Sigma.ext (Fin.ext hlen) ?_
        exact Function.hfunext (congrArg Fin hlen) fun i j hij => by
          have hij' : i.val = j.val := (Fin.heq_ext_iff hlen).mp hij
          have hget : (List.ofFn f).get i = f j := by
            rw [List.get_eq_getElem, List.getElem_ofFn]; exact congrArg f (Fin.ext hij')
          exact heq_of_eq hget }
  Fintype.ofEquiv _ eqv.symm

/-- Empty bounded log. -/
@[expose] def BoundedLog.nil {Query Digest : Type} {b : ℕ} : BoundedLog Query Digest b :=
  ⟨[], Nat.zero_le b⟩

end Cslib.Crypto.KeyExchange.RandomOracle
