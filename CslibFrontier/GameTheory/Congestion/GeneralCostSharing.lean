/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Congestion.GeneralCostSharing.Basic
public import CslibFrontier.GameTheory.NetworkFormation.FairConnection
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.NumberTheory.Harmonic
import CslibFrontier.GameTheory.Congestion.GeneralCostSharing.SteinerMetric
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General network cost-sharing schemes, nonoblivious `PoA ≤ 2`, and substantial moves

Formalizes the general cost-sharing framework and results of [TardosWexler2007], Section 19.3.5
(Theorem 19.15, p. 501) and Exercises 19.10 and 19.12 (p. 514):

1. **General network cost-sharing games (Section 19.3.5, p. 501)** and **weighted proportional
   cost sharing (Exercise 19.10, p. 514):** re-exported from
   `CslibFrontier.GameTheory.Congestion.GeneralCostSharing.Basic`.
2. **Nonoblivious single-sink `PoA ≤ 2` (Theorem 19.15, p. 501):** on any finite undirected
   single-sink network with nonnegative edge costs `edgeCost : Sym2 V → ℝ` and reachable sources,
   the Prim-ordered priority scheme (`priorityShare`) is nonnegative, fair, and budget-balanced,
   always admits a pure Nash equilibrium (`exists_isPureNash_priority`), and ensures that **every**
   pure Nash equilibrium has social cost at most `2 * ∑ e ∈ F, edgeCost e` for every centralized
   Steiner edge set `F` connecting all sources to the common sink (hence `PoA ≤ 2` against all
   strategy profiles as well, `exists_nonoblivious_costSharing_poa_le_two`). The proof pairs the
   cut-MOE optimality theorem `SimpleGraph.IsMST.exists_sup_edge_of_isMOE` with Hierholzer Euler
   circuit shortcutting via `CslibFrontier.GameTheory.Congestion.GeneralCostSharing.SteinerMetric`.
3. **Substantial best-response moves in potential games (Exercise 19.12, p. 514):**
   * **Part (a) (`substantial_steps_le_div_mul_log`, `fairConnection_substantial_steps_le`):**
     any sequence of `t` moves each decreasing a positive potential `Φ ∈ [Φ_min, Φ_max]` by at
     least an `ε / k` fraction (`Φ s' ≤ (1 - ε / k) * Φ s`) has length at most
     `(k / ε) * Real.log (Φ_max / Φ_min)`. Specialized to a `FairConnectionGame` with edge costs
     in `[c_min, c_max]` (`0 < c_min`), this gives `(k / ε) * log(H_k · |E| · c_max / c_min)`.
   * **Part (b) (`exists_no_substantial_move_cost_ratio_gt`):** for every `ε > 0` and arbitrarily
     large factor `R > 0`, there is a two-player `FairConnectionGame` and profile `s` with no
     `(ε / 2)`-substantial move where player `1` can unilaterally reduce its own cost by a factor
     exceeding `R`.

## Main definitions

* `Cslib.GameTheory.IsSubstantialStep`: unilateral improvement decreasing a potential by at least
  a `δ` fraction.

## Main results

* `Cslib.GameTheory.exists_nonoblivious_costSharing_poa_le_two` ([TardosWexler2007],
  Theorem 19.15, p. 501): existence of a nonnegative, fair, budget-balanced nonoblivious
  cost-sharing scheme on any undirected single-sink network with pure-NE existence and `PoA ≤ 2`
  against all strategy profiles and centralized Steiner subgraphs.
* `Cslib.GameTheory.substantial_steps_le_div_mul_log`,
  `Cslib.GameTheory.fairConnection_substantial_steps_le`,
  `Cslib.GameTheory.exists_no_substantial_move_cost_ratio_gt` ([TardosWexler2007],
  Exercise 19.12(a)–(b), p. 514).

## References

* [TardosWexler2007]
-/

public section

namespace Cslib.GameTheory

open Finset SimpleGraph

/-! ### Theorem 19.15: nonoblivious single-sink `PoA ≤ 2` -/

section Theorem1915

variable {V : Type*}

/-- At any pure Nash equilibrium `s` of the Prim-ordered priority scheme, player `order j` pays at
most `graphDist (source (order j)) (parent j)`. -/
private theorem priority_equilibrium_player_cost_le {ι : Type*} [Finite V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (G : SimpleGraph V) (edgeCost : Sym2 V → ℝ) (source : ι → V)
    (sink : V) (hc : ∀ e, 0 ≤ edgeCost e) (hreach : ∀ i, G.Reachable (source i) sink)
    (order : Fin (Fintype.card ι) ≃ ι) (parent : Fin (Fintype.card ι) → V)
    {s : ∀ i, G.Path (source i) sink}
    (hs : (NetworkCostSharingGame.mk (fun _ p => p.val.edges.toFinset) edgeCost
      (priorityShare order edgeCost)).toCostGame.IsPureNash s)
    (j : Fin (Fintype.card ι))
    (hpar_mem : parent j ∈ prefixTerminals source sink order j) :
    (NetworkCostSharingGame.mk (fun _ p => p.val.edges.toFinset) edgeCost
      (priorityShare order edgeCost)).toCostGame.cost (order j) s ≤
      graphDist G edgeCost (source (order j)) (parent j) := by
  have hfree : ∃ w_free : G.Walk (parent j) sink,
      ∀ e ∈ w_free.edges,
        ∃ r : Fin (Fintype.card ι), r < j ∧ e ∈ (s (order r)).val.edges.toFinset := by
    rcases Finset.mem_insert.mp hpar_mem with heq | himg
    · subst heq
      exact ⟨Walk.nil, fun _ h => False.elim (List.not_mem_nil h)⟩
    · obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp himg
      have hrlt : r < j := (Finset.mem_filter.mp hr).2
      change source (order r) = parent j at hreq
      have hcopy : ∀ {u : V}, source (order r) = u →
          ∃ w_free : G.Walk u sink, ∀ e ∈ w_free.edges,
            ∃ r' : Fin (Fintype.card ι), r' < j ∧ e ∈ (s (order r')).val.edges.toFinset := by
        rintro _ rfl
        exact ⟨(s (order r)).val, fun e he => ⟨r, hrlt, List.mem_toFinset.mpr he⟩⟩
      exact hcopy hreq
  obtain ⟨w_free, hw_free⟩ := hfree
  have hr_sp : G.Reachable (source (order j)) (parent j) :=
    (hreach (order j)).trans w_free.reachable.symm
  let p_short := shortestPath G edgeCost hr_sp
  let p_dev : G.Path (source (order j)) sink := (p_short.val.append w_free).toPath
  have hdev_le := hs (order j) p_dev
  refine hdev_le.trans ?_
  rw [NetworkCostSharingGame.toCostGame_cost, Function.update_self]
  have hterm : ∀ e ∈ p_dev.val.edges.toFinset,
      priorityShare order edgeCost e (order j)
        ((NetworkCostSharingGame.mk (fun _ p => p.val.edges.toFinset) edgeCost
          (priorityShare order edgeCost)).users (Function.update s (order j) p_dev) e) ≤
        if e ∈ p_short.val.edges.toFinset then edgeCost e else 0 := by
    intro e he
    have he_app : e ∈ p_short.val.edges ∨ e ∈ w_free.edges := by
      have hm := (p_short.val.append w_free).edges_toPath_subset_edges (List.mem_toFinset.mp he)
      rwa [Walk.edges_append, List.mem_append] at hm
    rw [priorityShare_eq_ite_earlier (fun _ p => p.val.edges.toFinset) edgeCost order
      (Function.update s (order j) p_dev) j e (by simpa only [Function.update_self] using he)]
    by_cases hp : e ∈ p_short.val.edges.toFinset
    · simp only [hp, ↓reduceIte]
      split_ifs
      · exact hc e
      · exact le_rfl
    · simp only [hp, ↓reduceIte]
      have hw : e ∈ w_free.edges := he_app.resolve_left fun h => hp (List.mem_toFinset.mpr h)
      obtain ⟨r, hrlt, hre⟩ := hw_free e hw
      have hne : order r ≠ order j := fun h => (ne_of_lt hrlt) (order.injective h)
      have hex_r : ∃ r' : Fin (Fintype.card ι), r' < j ∧
          e ∈ (Function.update s (order j) p_dev (order r')).val.edges.toFinset :=
        ⟨r, hrlt, by simpa only [Function.update_of_ne hne] using hre⟩
      simp only [hex_r, ↓reduceIte, le_refl]
  calc ∑ e ∈ p_dev.val.edges.toFinset,
          priorityShare order edgeCost e (order j)
            ((NetworkCostSharingGame.mk (fun _ p => p.val.edges.toFinset) edgeCost
              (priorityShare order edgeCost)).users (Function.update s (order j) p_dev) e)
      ≤ ∑ e ∈ p_dev.val.edges.toFinset,
          if e ∈ p_short.val.edges.toFinset then edgeCost e else 0 := Finset.sum_le_sum hterm
    _ = ∑ e ∈ p_dev.val.edges.toFinset ∩ p_short.val.edges.toFinset, edgeCost e := by
          rw [Finset.sum_ite_mem]
    _ ≤ ∑ e ∈ p_short.val.edges.toFinset, edgeCost e :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun e _ _ => hc e
    _ = (p_short.val.edges.map edgeCost).sum := by
          rw [List.sum_toFinset _ p_short.property.edges_nodup]
    _ = graphDist G edgeCost (source (order j)) (parent j) :=
          (graphDist_of_reachable G edgeCost hr_sp).symm

/-- **Theorem 19.15** ([TardosWexler2007], p. 501): on any finite undirected single-sink network
with nonnegative edge costs where every player's source can reach the common sink, there exists a
nonnegative, fair, budget-balanced (nonoblivious) cost-sharing scheme that admits a pure Nash
equilibrium and guarantees that **every** pure Nash equilibrium has social cost at most twice the
cost of any centralized Steiner subnetwork (and hence `PoA ≤ 2` against all strategy profiles). -/
theorem exists_nonoblivious_costSharing_poa_le_two {ι : Type*} [Finite V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (G : SimpleGraph V) (edgeCost : Sym2 V → ℝ) (source : ι → V)
    (sink : V) (hc : ∀ e, 0 ≤ edgeCost e) (hreach : ∀ i, G.Reachable (source i) sink) :
    ∃ share : Sym2 V → ι → Finset ι → ℝ,
      let CG : NetworkCostSharingGame ι (fun i => G.Path (source i) sink) (Sym2 V) :=
        ⟨fun _ p => p.val.edges.toFinset, edgeCost, share⟩
      CG.IsNonneg ∧ CG.IsFair ∧ CG.IsBudgetBalanced ∧
      (∃ s, CG.toCostGame.IsPureNash s) ∧
      (∀ s, CG.toCostGame.IsPureNash s →
        (∀ F : Finset (Sym2 V),
          (↑F : Set (Sym2 V)) ⊆ G.edgeSet →
          (∀ i, (SimpleGraph.fromEdgeSet (↑F : Set (Sym2 V))).Reachable (source i) sink) →
          CG.toCostGame.socialCost s ≤ 2 * ∑ e ∈ F, edgeCost e) ∧
        (∀ s', CG.toCostGame.socialCost s ≤ 2 * CG.toCostGame.socialCost s')) := by
  obtain ⟨order, parent, hprim⟩ := exists_primOrder G edgeCost source sink
  refine ⟨priorityShare order edgeCost, ?_⟩
  intro CG
  have hnn : CG.IsNonneg := priorityShare_nonneg order hc
  have hfair : CG.IsFair := priorityShare_fair order edgeCost
  have hbb : CG.IsBudgetBalanced := priorityShare_budgetBalanced order edgeCost
  have : ∀ i, Finite (G.Path (source i) sink) := fun i => finite_simpleGraph_path G _ _
  have : ∀ i, Nonempty (G.Path (source i) sink) := fun i =>
    let ⟨p, hp⟩ := (hreach i).exists_isPath
    ⟨⟨p, hp⟩⟩
  have hex : ∃ s, CG.toCostGame.IsPureNash s :=
    exists_isPureNash_priority CG.resources edgeCost order
  refine ⟨hnn, hfair, hbb, hex, fun s hs => ?_⟩
  have hsocial_le_prim : CG.toCostGame.socialCost s ≤
      ∑ j : Fin (Fintype.card ι), graphDist G edgeCost (source (order j)) (parent j) := by
    rw [CostGame.socialCost, ← Equiv.sum_comp order]
    exact Finset.sum_le_sum fun j _ =>
      priority_equilibrium_player_cost_le G edgeCost source sink hc hreach order parent hs j
        (hprim j).1
  have hsteiner : ∀ F : Finset (Sym2 V),
      (↑F : Set (Sym2 V)) ⊆ G.edgeSet →
      (∀ i, (SimpleGraph.fromEdgeSet (↑F : Set (Sym2 V))).Reachable (source i) sink) →
      CG.toCostGame.socialCost s ≤ 2 * ∑ e ∈ F, edgeCost e := by
    intro F hFG hFconn
    let U : Finset V := insert sink (Finset.univ.image source)
    have hUconn : ∀ u ∈ U, (SimpleGraph.fromEdgeSet (↑F : Set (Sym2 V))).Reachable u sink := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | himg
      · exact Reachable.rfl
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himg
        exact hFconn i
    obtain ⟨T, hT_span, hT_le⟩ :=
      exists_spanningTree_le_two_mul_steiner hc sink (Finset.mem_insert_self _ _) hFG hUconn
    exact hsocial_le_prim.trans
      ((primSum_le_mst G hc source sink order parent hprim T hT_span).trans hT_le)
  constructor
  · exact hsteiner
  · intro s'
    rw [CG.socialCost_eq_sum_formedEdges hbb s']
    apply hsteiner (CG.formedEdges s')
    · intro e he
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
      exact (s' i).val.edges_subset_edgeSet (List.mem_toFinset.mp hi)
    · intro i
      exact ⟨(s' i).val.transfer (SimpleGraph.fromEdgeSet (↑(CG.formedEdges s') : Set (Sym2 V)))
        fun e he => by
          rw [edgeSet_fromEdgeSet]
          exact ⟨Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_univ i, List.mem_toFinset.mpr he⟩),
            G.not_isDiag_of_mem_edgeSet ((s' i).val.edges_subset_edgeSet he)⟩⟩

end Theorem1915

/-! ### Exercise 19.12: `(ε / k)`-substantial moves in potential games -/

section SubstantialMoves

/-- A unilateral improving move from `s` to `t` is **`δ`-substantial** for potential `Φ`
([TardosWexler2007], Exercise 19.12, p. 514) when `Φ t ≤ (1 - δ) * Φ s` (equivalently
`Φ s - Φ t ≥ δ * Φ s`). -/
@[expose] def IsSubstantialStep {ι : Type*} {S : ι → Type*} [DecidableEq ι]
    (G : CostGame ι S) (Φ : (∀ i, S i) → ℝ) (δ : ℝ) (s t : ∀ i, S i) : Prop :=
  G.Improves t s ∧ Φ t ≤ (1 - δ) * Φ s

/-- **Exercise 19.12(a) (general potential-game bound)** ([TardosWexler2007], p. 514): any
sequence `γ` of `t` `δ`-substantial moves (`0 < δ < 1`) with `0 < Φ_min ≤ Φ (γ t)` and
`Φ (γ 0) ≤ Φ_max` satisfies `t ≤ (1 / δ) * log (Φ_max / Φ_min)`. Setting `δ = ε / k` yields
`t ≤ (k / ε) * log (Φ_max / Φ_min)`. -/
theorem substantial_steps_le_div_mul_log {ι : Type*} {S : ι → Type*} [DecidableEq ι]
    {G : CostGame ι S} {Φ : (∀ i, S i) → ℝ} {δ Φ_min Φ_max : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hmin_pos : 0 < Φ_min)
    {γ : ℕ → ∀ i, S i} {t : ℕ}
    (hstep : ∀ r < t, IsSubstantialStep G Φ δ (γ r) (γ (r + 1)))
    (h0 : Φ (γ 0) ≤ Φ_max) (ht : Φ_min ≤ Φ (γ t)) :
    (t : ℝ) ≤ (1 / δ) * Real.log (Φ_max / Φ_min) := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hdecay : ∀ m ≤ t, Φ (γ m) ≤ (1 - δ) ^ m * Φ (γ 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      have hsm := (hstep m (by omega)).2
      calc Φ (γ (m + 1))
          ≤ (1 - δ) * Φ (γ m) := hsm
        _ ≤ (1 - δ) * ((1 - δ) ^ m * Φ (γ 0)) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) h1δ.le
        _ = (1 - δ) ^ (m + 1) * Φ (γ 0) := by
            rw [pow_succ']
            ring
  have hΦ0_pos : 0 < Φ (γ 0) := by
    by_contra hle
    push Not at hle
    have := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h1δ.le t) hle
    linarith [hdecay t le_rfl]
  have hmax_pos : 0 < Φ_max := lt_of_lt_of_le hΦ0_pos h0
  have h1e : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
  have hbound : Φ_min ≤ (1 - δ) ^ t * Φ_max :=
    (ht.trans (hdecay t le_rfl)).trans (mul_le_mul_of_nonneg_left h0 (pow_nonneg h1δ.le t))
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ0]
  real_log [h1e, hbound]

/-- **Exercise 19.12(a) (global connection game specialization)** ([TardosWexler2007], p. 514):
in a `k`-player `FairConnectionGame` with edge costs in `[c_min, c_max]` (`0 < c_min`), any
sequence of `t` `(ε / k)`-substantial moves (`0 < ε < k`) whose final profile uses at least one
edge has length at most `(k / ε) * log (H_k * |E| * c_max / c_min)`. -/
theorem fairConnection_substantial_steps_le {ι V E : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype E] [DecidableEq E] (G : FairConnectionGame ι V E) {c_min c_max ε : ℝ}
    (hc_min : 0 < c_min) (hc_lo : ∀ e, c_min ≤ G.edgeCost e) (hc_hi : ∀ e, G.edgeCost e ≤ c_max)
    (hε0 : 0 < ε) (hεk : ε < (Fintype.card ι : ℝ))
    {γ : ℕ → ∀ i, G.Path i} {t : ℕ}
    (hstep : ∀ r < t,
      IsSubstantialStep G.toCostGame G.potential (ε / Fintype.card ι) (γ r) (γ (r + 1)))
    (hne : (G.formedEdges (γ t)).Nonempty) :
    (t : ℝ) ≤ ((Fintype.card ι : ℝ) / ε) *
      Real.log ((harmonic (Fintype.card ι) : ℝ) * (Fintype.card E : ℝ) * c_max / c_min) := by
  have hk_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := lt_trans hε0 hεk
  have hc_nn : ∀ e, 0 ≤ G.edgeCost e := fun e => le_trans hc_min.le (hc_lo e)
  have hΦ_lo : c_min ≤ G.potential (γ t) := by
    obtain ⟨e₀, he₀⟩ := hne
    calc c_min ≤ G.edgeCost e₀ := hc_lo e₀
      _ ≤ ∑ e ∈ G.formedEdges (γ t), G.edgeCost e :=
          Finset.single_le_sum (fun e _ => hc_nn e) he₀
      _ = G.toCostGame.socialCost (γ t) := (G.socialCost_eq_sum_formedEdges (γ t)).symm
      _ ≤ G.potential (γ t) := G.socialCost_le_potential hc_nn (γ t)
  have hΦ_hi : G.potential (γ 0) ≤
      (harmonic (Fintype.card ι) : ℝ) * (Fintype.card E : ℝ) * c_max := by
    have hsc_le : G.toCostGame.socialCost (γ 0) ≤ (Fintype.card E : ℝ) * c_max := by
      rw [G.socialCost_eq_sum_formedEdges]
      calc ∑ e ∈ G.formedEdges (γ 0), G.edgeCost e
          ≤ ∑ _e ∈ G.formedEdges (γ 0), c_max := Finset.sum_le_sum fun e _ => hc_hi e
        _ = ((G.formedEdges (γ 0)).card : ℝ) * c_max := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card E : ℝ) * c_max := by
            have hcmax_nn : 0 ≤ c_max := by
              obtain ⟨e₀, _⟩ := hne
              exact le_trans hc_min.le ((hc_lo e₀).trans (hc_hi e₀))
            exact mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Finset.card_le_univ _)) hcmax_nn
    calc G.potential (γ 0)
        ≤ (harmonic (Fintype.card ι) : ℝ) * G.toCostGame.socialCost (γ 0) :=
          G.potential_le_harmonic_mul_socialCost hc_nn (γ 0)
      _ ≤ (harmonic (Fintype.card ι) : ℝ) * ((Fintype.card E : ℝ) * c_max) :=
          mul_le_mul_of_nonneg_left hsc_le (by exact_mod_cast harmonic_nonneg _)
      _ = (harmonic (Fintype.card ι) : ℝ) * (Fintype.card E : ℝ) * c_max := by ring
  have h := substantial_steps_le_div_mul_log (div_pos hε0 hk_pos)
    ((div_lt_one hk_pos).mpr hεk) hc_min hstep hΦ_hi hΦ_lo
  rwa [one_div_div] at h

/-- Two-player fair connection game witnessing Exercise 19.12(b): player `0` has a single fixed arc
of huge cost `M`, while player `1` chooses between two private parallel arcs of costs `1` and `δ`.
-/
private def substantialTrapArcSrc : Fin 3 → Fin 4
  | 0 => 0
  | 1 => 2
  | 2 => 2

private def substantialTrapArcTgt : Fin 3 → Fin 4
  | 0 => 1
  | 1 => 3
  | 2 => 3

private theorem substantialTrapArc_tgt_ne_src (e₁ e₂ : Fin 3) :
    substantialTrapArcTgt e₁ ≠ substantialTrapArcSrc e₂ := by
  fin_cases e₁ <;> fin_cases e₂ <;> decide

private def substantialTrapGame (M δ : ℝ) : FairConnectionGame (Fin 2) (Fin 4) (Fin 3) where
  src := substantialTrapArcSrc
  tgt := substantialTrapArcTgt
  edgeCost
    | 0 => M
    | 1 => 1
    | 2 => δ
  source i := if i = 0 then 0 else 2
  sink i := if i = 0 then 1 else 3

private def trapPath0 (M δ : ℝ) : (substantialTrapGame M δ).Path 0 :=
  ⟨[0], List.isChain_singleton _, by simp [substantialTrapGame, substantialTrapArcTgt],
    fun _ h => by
      cases h
      rfl,
    by simp [substantialTrapGame],
    fun _ h => by
      cases h
      rfl⟩

private def trapPath1Expensive (M δ : ℝ) : (substantialTrapGame M δ).Path 1 :=
  ⟨[1], List.isChain_singleton _, by simp [substantialTrapGame, substantialTrapArcTgt],
    fun _ h => by
      cases h
      rfl,
    by simp [substantialTrapGame],
    fun _ h => by
      cases h
      rfl⟩

private def trapPath1Cheap (M δ : ℝ) : (substantialTrapGame M δ).Path 1 :=
  ⟨[2], List.isChain_singleton _, by simp [substantialTrapGame, substantialTrapArcTgt],
    fun _ h => by
      cases h
      rfl,
    by simp [substantialTrapGame],
    fun _ h => by
      cases h
      rfl⟩

private theorem trapPath_arcs_eq_singleton {M δ : ℝ} {i : Fin 2}
    (p : (substantialTrapGame M δ).Path i) :
    ∃ e : Fin 3, p.arcs = [e] ∧ substantialTrapArcSrc e = (substantialTrapGame M δ).source i := by
  obtain ⟨q, hchain, _, hhd, hnil, _⟩ := p
  rcases q with _ | ⟨e, qs⟩
  · exfalso
    have h0 := hnil rfl
    fin_cases i <;> simp [substantialTrapGame] at h0
  · rcases qs with _ | ⟨e₂, _⟩
    · exact ⟨e, rfl, hhd e rfl⟩
    · exact absurd (List.isChain_cons_cons.mp hchain).1 (substantialTrapArc_tgt_ne_src e e₂)

private theorem trapPath0_unique {M δ : ℝ} (p : (substantialTrapGame M δ).Path 0) :
    p = trapPath0 M δ := by
  obtain ⟨e, he, hsrc⟩ := trapPath_arcs_eq_singleton p
  cases p
  subst he
  fin_cases e
  · rfl
  · simp [substantialTrapGame, substantialTrapArcSrc] at hsrc
  · simp [substantialTrapGame, substantialTrapArcSrc] at hsrc

private theorem trapPath1_eq_or {M δ : ℝ} (p : (substantialTrapGame M δ).Path 1) :
    p = trapPath1Expensive M δ ∨ p = trapPath1Cheap M δ := by
  obtain ⟨e, he, hsrc⟩ := trapPath_arcs_eq_singleton p
  cases p
  subst he
  fin_cases e
  · simp [substantialTrapGame, substantialTrapArcSrc] at hsrc
  · exact Or.inl rfl
  · exact Or.inr rfl

private def trapProfile (M δ : ℝ) (b : Bool) : ∀ i, (substantialTrapGame M δ).Path i
  | 0 => trapPath0 M δ
  | 1 => if b then trapPath1Expensive M δ else trapPath1Cheap M δ

private theorem trapProfile_cost_and_potential (M δ : ℝ) (b : Bool) :
    (substantialTrapGame M δ).toCostGame.cost 1 (trapProfile M δ b) = (if b then 1 else δ) ∧
    (substantialTrapGame M δ).potential (trapProfile M δ b) = M + (if b then 1 else δ) := by
  let G := substantialTrapGame M δ
  have hload (e : Fin 3) : G.edgeLoad (trapProfile M δ b) e =
      match e with
      | 0 => 1
      | 1 => if b then 1 else 0
      | 2 => if b then 0 else 1 := by
    rw [FairConnectionGame.edgeLoad, Finset.card_filter, Fin.sum_univ_two]
    fin_cases e <;> cases b <;>
      simp [G, trapProfile, FairConnectionGame.pathEdges, FairConnectionGame.Path.arcs,
        trapPath0, trapPath1Expensive, trapPath1Cheap]
  constructor
  · rw [FairConnectionGame.toCostGame_cost]
    cases b
    · change ∑ e ∈ ({2} : Finset (Fin 3)), G.edgeCost e / (G.edgeLoad (trapProfile M δ false) e : ℝ)
        = δ
      rw [Finset.sum_singleton, hload 2]
      simp [G, substantialTrapGame]
    · change ∑ e ∈ ({1} : Finset (Fin 3)), G.edgeCost e / (G.edgeLoad (trapProfile M δ true) e : ℝ)
        = 1
      rw [Finset.sum_singleton, hload 1]
      simp [G, substantialTrapGame]
  · rw [FairConnectionGame.potential_eq, Fin.sum_univ_three, hload 0, hload 1, hload 2]
    cases b <;> simp [substantialTrapGame, harmonic_succ]

/-- **Exercise 19.12(b)** ([TardosWexler2007], p. 514): a terminal state of `(ε / k)`-substantial
best-response dynamics need not be an approximate Nash equilibrium — for every `ε > 0` and every
factor `R > 0`, there is a 2-player fair connection game with nonnegative edge costs and a profile
`s` admitting no `(ε / 2)`-substantial move, yet player `1` can unilaterally reduce its cost by a
factor strictly exceeding `R`. -/
theorem exists_no_substantial_move_cost_ratio_gt {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    ∃ (G : FairConnectionGame (Fin 2) (Fin 4) (Fin 3)) (s : ∀ i, G.Path i) (a : G.Path 1),
      (∀ e, 0 ≤ G.edgeCost e) ∧
      (∀ t, ¬ IsSubstantialStep G.toCostGame G.potential (ε / 2) s t) ∧
      0 < G.toCostGame.cost 1 (Function.update s 1 a) ∧
      R * G.toCostGame.cost 1 (Function.update s 1 a) < G.toCostGame.cost 1 s := by
  let M : ℝ := 2 / ε + 1
  let δ : ℝ := 1 / (R + 1)
  have hM_pos : 0 < M := by
    dsimp only [M]
    positivity
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    positivity
  let G := substantialTrapGame M δ
  let s := trapProfile M δ true
  have hupd_eq : Function.update s 1 (trapPath1Cheap M δ) = trapProfile M δ false := by
    funext i
    fin_cases i <;> rfl
  have htrue := trapProfile_cost_and_potential M δ true
  have hfalse := trapProfile_cost_and_potential M δ false
  simp only [↓reduceIte, Bool.false_eq_true] at htrue hfalse
  refine ⟨G, s, trapPath1Cheap M δ, ?_, ?_, ?_, ?_⟩
  · intro e
    fin_cases e <;> simp only [G, substantialTrapGame] <;> linarith
  · rintro t ⟨⟨i, a, rfl, himp⟩, hsub⟩
    match i with
    | 0 =>
      have hsame : Function.update s 0 a = s := by
        funext j
        fin_cases j
        · simp [s, trapProfile, trapPath0_unique a]
        · rfl
      rw [hsame] at himp
      exact lt_irrefl _ himp
    | 1 =>
      rcases trapPath1_eq_or a with rfl | rfl
      · have hsame : Function.update s 1 (trapPath1Expensive M δ) = s := by
          funext j
          fin_cases j <;> rfl
        rw [hsame] at himp
        exact lt_irrefl _ himp
      · rw [hupd_eq] at hsub
        have hΦ_s : G.potential s = M + 1 := htrue.2
        have hΦ_dev : G.potential (trapProfile M δ false) = M + δ := hfalse.2
        rw [hΦ_s, hΦ_dev] at hsub
        have hεM : (ε / 2) * (2 / ε + 2) = 1 + ε := by field_simp
        dsimp only [M] at hsub
        linarith
  · rw [hupd_eq]
    exact hfalse.1.symm ▸ hδ_pos
  · rw [hupd_eq]
    have hc_s : G.toCostGame.cost 1 s = 1 := htrue.1
    have hc_dev : G.toCostGame.cost 1 (trapProfile M δ false) = δ := hfalse.1
    rw [hc_s, hc_dev]
    dsimp only [δ]
    rw [mul_one_div, div_lt_one (by linarith)]
    linarith

end SubstantialMoves

end Cslib.GameTheory
