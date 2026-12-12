/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Algorithms.Lean.SteinerTree.Graph
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith

/-!
# Metric completion, Prim ordering, and Steiner 2-approximation over `ℝ`

Internal graph-metric and Prim-ordering lemmas supporting the nonoblivious `PoA ≤ 2` theorem
(`Cslib.GameTheory.exists_nonoblivious_costSharing_poa_le_two`) in
`CslibFrontier.GameTheory.Congestion.GeneralCostSharing`:

* Shortest-path metric completion `graphDist` on a finite simple graph with nonnegative edge costs
  (`shortestPath`, `graphDist`).
* Greedy Prim ordering (`prefixTerminals`, `exists_primOrder`) and its MST optimality bound
  (`primSum_le_mst`) via `SimpleGraph.IsMST.exists_sup_edge_of_isMOE`.
* Euler-circuit doubling and shortcutting (`exists_spanningTree_le_two_mul_steiner`), bounding the
  metric-completion MST by twice the cost of any connecting Steiner subgraph.

## References

* [TardosWexler2007], Section 19.3.5, Theorem 19.15 (p. 501).
-/

public section

namespace Cslib.GameTheory

open Finset SimpleGraph Cslib.Algorithms.Lean.Euler

section SingleSinkSteiner

variable {V : Type*}

/-- Total weight of a walk `p` in `G` under edge costs `edgeCost : Sym2 V → ℝ`. -/
private def walkCost {G : SimpleGraph V} (edgeCost : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) :
    ℝ :=
  (p.edges.map edgeCost).sum

private theorem walkCost_nonneg {G : SimpleGraph V} {edgeCost : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ edgeCost e) {u v : V} (p : G.Walk u v) :
    0 ≤ walkCost edgeCost p :=
  List.sum_nonneg fun _ hx => by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    exact hc e

private theorem walkCost_append {G : SimpleGraph V} (edgeCost : Sym2 V → ℝ) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    walkCost edgeCost (p.append q) = walkCost edgeCost p + walkCost edgeCost q := by
  simp only [walkCost, Walk.edges_append, List.map_append, List.sum_append]

private theorem walkCost_reverse {G : SimpleGraph V} (edgeCost : Sym2 V → ℝ) {u v : V}
    (p : G.Walk u v) :
    walkCost edgeCost p.reverse = walkCost edgeCost p := by
  simp only [walkCost, Walk.edges_reverse, List.map_reverse, List.sum_reverse]

private theorem walkCost_toPath_le [DecidableEq V] {G : SimpleGraph V} {edgeCost : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ edgeCost e) {u v : V} (p : G.Walk u v) :
    walkCost edgeCost p.toPath.val ≤ walkCost edgeCost p :=
  List.Sublist.sum_le_sum (p.edges_bypass_sublist_edges.map edgeCost) fun _ hx => by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    exact hc e

theorem finite_simpleGraph_path [Finite V] (G : SimpleGraph V) (u v : V) :
    Finite (G.Path u v) :=
  have := Fintype.ofFinite V
  Finite.of_injective
    (fun p : G.Path u v => (⟨p.val.support, p.property.support_nodup⟩ : {l : List V // l.Nodup}))
    fun _ _ h => Subtype.ext (Walk.support_injective
      (congrArg (Subtype.val : {l : List V // l.Nodup} → List V) h))

/-- A minimum-cost simple path between reachable vertices `u` and `v` in `G`. -/
noncomputable def shortestPath [Finite V] (G : SimpleGraph V) (edgeCost : Sym2 V → ℝ)
    {u v : V} (hr : G.Reachable u v) : G.Path u v :=
  haveI : Finite (G.Path u v) := finite_simpleGraph_path G u v
  haveI : Nonempty (G.Path u v) :=
    let ⟨p, hp⟩ := hr.exists_isPath
    ⟨⟨p, hp⟩⟩
  (Finite.exists_min fun p : G.Path u v => walkCost edgeCost p.val).choose

private theorem walkCost_shortestPath_le [Finite V] (G : SimpleGraph V) {edgeCost : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ edgeCost e) {u v : V} (hr : G.Reachable u v) (w : G.Walk u v) :
    walkCost edgeCost (shortestPath G edgeCost hr).val ≤ walkCost edgeCost w := by
  classical
  have : Finite (G.Path u v) := finite_simpleGraph_path G u v
  have : Nonempty (G.Path u v) :=
    let ⟨p, hp⟩ := hr.exists_isPath
    ⟨⟨p, hp⟩⟩
  have hmin := (Finite.exists_min fun p : G.Path u v => walkCost edgeCost p.val).choose_spec
  exact (hmin w.toPath).trans (walkCost_toPath_le hc w)

/-- Shortest-path metric completion distance `δ(u, v)` in `(G, edgeCost)` (`0` when unreachable). -/
noncomputable def graphDist [Finite V] (G : SimpleGraph V) (edgeCost : Sym2 V → ℝ)
    (u v : V) : ℝ :=
  open scoped Classical in
  if hr : G.Reachable u v then walkCost edgeCost (shortestPath G edgeCost hr).val else 0

theorem graphDist_of_reachable [Finite V] (G : SimpleGraph V) (edgeCost : Sym2 V → ℝ)
    {u v : V} (hr : G.Reachable u v) :
    graphDist G edgeCost u v = ((shortestPath G edgeCost hr).val.edges.map edgeCost).sum := by
  unfold graphDist walkCost
  rw [dite_eq_left hr]

private theorem graphDist_nonneg [Finite V] {G : SimpleGraph V} {edgeCost : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ edgeCost e) (u v : V) : 0 ≤ graphDist G edgeCost u v := by
  unfold graphDist
  split_ifs with hr
  · exact walkCost_nonneg hc _
  · exact le_rfl

private theorem graphDist_self [Finite V] {G : SimpleGraph V} {edgeCost : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ edgeCost e) (u : V) : graphDist G edgeCost u u = 0 := by
  unfold graphDist
  rw [dite_eq_left Reachable.rfl]
  exact le_antisymm (walkCost_shortestPath_le G hc Reachable.rfl Walk.nil) (walkCost_nonneg hc _)

theorem graphDist_symm [Finite V] {G : SimpleGraph V} {edgeCost : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ edgeCost e) (u v : V) :
    graphDist G edgeCost u v = graphDist G edgeCost v u := by
  unfold graphDist
  by_cases hr : G.Reachable u v
  · rw [dite_eq_left hr, dite_eq_left hr.symm]
    exact le_antisymm
      ((walkCost_shortestPath_le G hc hr (shortestPath G edgeCost hr.symm).val.reverse).trans_eq
        (walkCost_reverse edgeCost _))
      ((walkCost_shortestPath_le G hc hr.symm (shortestPath G edgeCost hr).val.reverse).trans_eq
        (walkCost_reverse edgeCost _))
  · have hr' : ¬ G.Reachable v u := fun h => hr h.symm
    rw [dite_eq_right hr, dite_eq_right hr']

private theorem graphDist_triangle [Finite V] {G : SimpleGraph V} {edgeCost : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ edgeCost e) {u v w : V} (huv : G.Reachable u v) (hvw : G.Reachable v w) :
    graphDist G edgeCost u w ≤ graphDist G edgeCost u v + graphDist G edgeCost v w := by
  have huw : G.Reachable u w := huv.trans hvw
  unfold graphDist
  rw [dite_eq_left huw, dite_eq_left huv, dite_eq_left hvw, ← walkCost_append]
  exact walkCost_shortestPath_le G hc huw _

private theorem graphDist_le_edgeCost [Finite V] {G : SimpleGraph V} {edgeCost : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ edgeCost e) {u v : V} (hadj : G.Adj u v) :
    graphDist G edgeCost u v ≤ edgeCost s(u, v) := by
  unfold graphDist
  rw [dite_eq_left hadj.reachable]
  have h := walkCost_shortestPath_le G hc hadj.reachable (Walk.cons hadj Walk.nil)
  simpa only [walkCost, Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero] using h

/-- Shortcutting a list of vertices in the same connected component does not increase the sum of
consecutive `graphDist` weights. -/
private theorem sum_consecutivePairs_le_of_sublist [Finite V] {G : SimpleGraph V}
    {edgeCost : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ edgeCost e) (sink : V) {l₁ l₂ : List V}
    (hsub : l₁.Sublist l₂) (hreach : ∀ v ∈ l₂, G.Reachable v sink) :
    (l₁.consecutivePairs.map fun e => graphDist G edgeCost e.1 e.2).sum ≤
      (l₂.consecutivePairs.map fun e => graphDist G edgeCost e.1 e.2).sum := by
  have haux : ∀ {a : V} {m₁ m₂ : List V}, m₁.Sublist m₂ →
      G.Reachable a sink → (∀ v ∈ m₂, G.Reachable v sink) →
      ((a :: m₁).consecutivePairs.map fun e => graphDist G edgeCost e.1 e.2).sum ≤
        ((a :: m₂).consecutivePairs.map fun e => graphDist G edgeCost e.1 e.2).sum := by
    intro a m₁ m₂ h
    induction h generalizing a with
    | slnil =>
      intro _ _
      exact le_rfl
    | @cons m₁ m₂ x _ ih =>
      intro ha hm
      have hx : G.Reachable x sink := hm x List.mem_cons_self
      have hm' : ∀ v ∈ m₂, G.Reachable v sink := fun v hv => hm v (List.mem_cons_of_mem x hv)
      refine (ih ha hm').trans ?_
      cases m₂ with
      | nil =>
        simp only [List.consecutivePairs_singleton, List.consecutivePairs_cons_cons, List.map_nil,
          List.map_cons, List.sum_nil, List.sum_cons, add_zero]
        exact graphDist_nonneg hc a x
      | cons y m₂' =>
        simp only [List.consecutivePairs_cons_cons, List.map_cons, List.sum_cons]
        have hy : G.Reachable y sink := hm' y List.mem_cons_self
        have htri := graphDist_triangle hc (ha.trans hx.symm) (hx.trans hy.symm)
        linarith
    | @cons_cons m₁ m₂ x _ ih =>
      intro ha hm
      have hx : G.Reachable x sink := hm x List.mem_cons_self
      have hm' : ∀ v ∈ m₂, G.Reachable v sink := fun v hv => hm v (List.mem_cons_of_mem x hv)
      simp only [List.consecutivePairs_cons_cons, List.map_cons, List.sum_cons]
      linarith [ih hx hm']
  cases l₁ with
  | nil =>
    simp only [List.consecutivePairs_nil, List.map_nil, List.sum_nil]
    exact List.sum_nonneg fun _ hx => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
      exact graphDist_nonneg hc e.1 e.2
  | cons a l₁' =>
    obtain ⟨p, q, rfl, ha_p, hsub_q⟩ := List.cons_sublist_iff.mp hsub
    obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem ha_p
    have hsub_tail : l₁'.Sublist (p₂ ++ q) := hsub_q.trans (List.sublist_append_right p₂ q)
    have hcons : ((a :: l₁').consecutivePairs.map fun e => graphDist G edgeCost e.1 e.2).sum ≤
        ((a :: (p₂ ++ q)).consecutivePairs.map fun e => graphDist G edgeCost e.1 e.2).sum :=
      haux hsub_tail (hreach a (by simp)) fun v hv => by
        rcases List.mem_append.mp hv with hv | hv
        · exact hreach v (by simp [hv])
        · exact hreach v (by simp [hv])
    have hsplit :
        (((p₁ ++ a :: p₂) ++ q).consecutivePairs.map fun e => graphDist G edgeCost e.1 e.2).sum =
        ((p₁ ++ [a]).consecutivePairs.map fun e => graphDist G edgeCost e.1 e.2).sum +
          ((a :: (p₂ ++ q)).consecutivePairs.map fun e => graphDist G edgeCost e.1 e.2).sum := by
      rw [List.append_assoc, List.cons_append, consecutivePairs_append_cons, List.map_append,
        List.sum_append]
    have hnn : 0 ≤ ((p₁ ++ [a]).consecutivePairs.map fun e => graphDist G edgeCost e.1 e.2).sum :=
      List.sum_nonneg fun _ hx => by
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
        exact graphDist_nonneg hc e.1 e.2
    linarith

/-- Terminals already connected before index `j` under prefix map `f : Fin m → ι`:
the sink together with `{source (f r) | r < j}`. -/
@[expose] def prefixTerminals {ι : Type*} [DecidableEq V] {m : ℕ}
    (source : ι → V) (sink : V) (f : Fin m → ι) (j : Fin m) : Finset V :=
  insert sink ((Finset.univ.filter fun r : Fin m => r < j).image (source ∘ f))

private theorem prefixTerminals_snoc_last {ι : Type*} [DecidableEq V] {m : ℕ}
    (source : ι → V) (sink : V) (f : Fin m → ι) (i_next : ι) :
    prefixTerminals source sink (Fin.snoc f i_next) (Fin.last m) =
      insert sink (Finset.univ.image (source ∘ f)) := by
  ext x
  simp only [prefixTerminals, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Function.comp_apply]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨r', rfl⟩ : ∃ r' : Fin m, r'.castSucc = r := ⟨⟨r.val, hr⟩, Fin.ext rfl⟩
    exact ⟨r', by simp⟩
  · rintro ⟨r, rfl⟩
    exact ⟨Fin.castSucc r, Fin.castSucc_lt_last r, by simp⟩

private theorem prefixTerminals_snoc_castSucc {ι : Type*} [DecidableEq V] {m : ℕ}
    (source : ι → V) (sink : V) (f : Fin m → ι) (i_next : ι) (j₀ : Fin m) :
    prefixTerminals source sink (Fin.snoc f i_next) j₀.castSucc =
      prefixTerminals source sink f j₀ := by
  ext x
  simp only [prefixTerminals, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Function.comp_apply]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨r', rfl⟩ : ∃ r' : Fin m, r'.castSucc = r :=
      ⟨⟨r.val, lt_trans hr j₀.isLt⟩, Fin.ext rfl⟩
    exact ⟨r', hr, by simp⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨Fin.castSucc r, hr, by simp⟩

/-- Existence of a Prim-ordered bijection `order : Fin (Fintype.card ι) ≃ ι` and parent map
`parent : Fin (Fintype.card ι) → V` such that at each step `j`, `(order j, parent j)` minimizes
`graphDist (source i) v` over all unplaced players `i = order j'` (`j ≤ j'`) and all already
connected terminals `v ∈ prefixTerminals source sink order j`. -/
theorem exists_primOrder {ι : Type*} [Finite V] [DecidableEq V] [Fintype ι]
    (G : SimpleGraph V) (edgeCost : Sym2 V → ℝ) (source : ι → V) (sink : V) :
    ∃ (order : Fin (Fintype.card ι) ≃ ι) (parent : Fin (Fintype.card ι) → V),
      ∀ j : Fin (Fintype.card ι),
        parent j ∈ prefixTerminals source sink order j ∧
        ∀ j' : Fin (Fintype.card ι), j ≤ j' → ∀ v ∈ prefixTerminals source sink order j,
          graphDist G edgeCost (source (order j)) (parent j) ≤
            graphDist G edgeCost (source (order j')) v := by
  classical
  have hprefix : ∀ m : ℕ, m ≤ Fintype.card ι →
      ∃ (f : Fin m ↪ ι) (par : Fin m → V),
        ∀ j : Fin m,
          par j ∈ prefixTerminals source sink f j ∧
          (∀ j' : Fin m, j ≤ j' → ∀ v ∈ prefixTerminals source sink f j,
            graphDist G edgeCost (source (f j)) (par j) ≤ graphDist G edgeCost (source (f j')) v) ∧
          (∀ i : ι, (∀ r : Fin m, f r ≠ i) → ∀ v ∈ prefixTerminals source sink f j,
            graphDist G edgeCost (source (f j)) (par j) ≤ graphDist G edgeCost (source i) v) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨⟨Fin.elim0, fun a => a.elim0⟩, Fin.elim0, fun j => j.elim0⟩
    | succ m ih =>
      intro hm
      obtain ⟨f, par, hspec⟩ := ih (by omega)
      let used : Finset ι := Finset.univ.image f
      have hcard_used : used.card = m := by
        rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
      let rem : Finset ι := Finset.univ \ used
      have hrem_ne : rem.Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          hcard_used]
        omega
      let Vm : Finset V := insert sink (Finset.univ.image (source ∘ f))
      obtain ⟨⟨i_next, v_next⟩, hmem_prod, hmin_prod⟩ :=
        (rem ×ˢ Vm).exists_min_image (fun p : ι × V => graphDist G edgeCost (source p.1) p.2)
          (hrem_ne.product ⟨sink, Finset.mem_insert_self _ _⟩)
      obtain ⟨hi_rem, hv_Vm⟩ := Finset.mem_product.mp hmem_prod
      have hi_fresh : ∀ r : Fin m, f r ≠ i_next := fun r hr =>
        (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
      let f' : Fin (m + 1) ↪ ι :=
        ⟨Fin.snoc f i_next,
          Fin.snoc_injective_of_injective f.injective fun ⟨r, hr⟩ => hi_fresh r hr⟩
      let par' : Fin (m + 1) → V := Fin.snoc par v_next
      refine ⟨f', par', fun j => ?_⟩
      cases j using Fin.lastCases with
      | last =>
        simp only [f', Function.Embedding.coeFn_mk]
        rw [prefixTerminals_snoc_last]
        refine ⟨by simpa [par', Vm] using hv_Vm, fun j' hj' v hv => ?_, fun i hi v hv => ?_⟩
        · have : j' = Fin.last m := le_antisymm (Fin.le_last j') hj'
          subst this
          simpa [par'] using hmin_prod (i_next, v) (Finset.mem_product.mpr ⟨hi_rem, hv⟩)
        · have hi_rem' : i ∈ rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun h => by
            obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h
            exact hi (Fin.castSucc r) (by simpa using hr)⟩
          simpa [par'] using hmin_prod (i, v) (Finset.mem_product.mpr ⟨hi_rem', hv⟩)
      | cast j₀ =>
        obtain ⟨hpar_mem, hle_in, hle_out⟩ := hspec j₀
        simp only [f', Function.Embedding.coeFn_mk]
        rw [prefixTerminals_snoc_castSucc]
        refine ⟨by simpa [par'] using hpar_mem, fun j' hj' v hv => ?_, fun i hi v hv => ?_⟩
        · cases j' using Fin.lastCases with
          | last => simpa [par'] using hle_out i_next hi_fresh v hv
          | cast j'₀ => simpa [par'] using hle_in j'₀ hj' v hv
        · have hi_out : ∀ r : Fin m, f r ≠ i := fun r hr =>
            hi (Fin.castSucc r) (by simpa using hr)
          simpa [par'] using hle_out i hi_out v hv
  obtain ⟨f, par, hspec⟩ := hprefix (Fintype.card ι) le_rfl
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, Fintype.card_fin _⟩
  exact ⟨Equiv.ofBijective f hbij, par, fun j => ⟨(hspec j).1, (hspec j).2.1⟩⟩

/-- Prefix subset of terminal vertices `U` already placed before step `m`. -/
private def prefixSub {ι : Type*} [Fintype ι] [DecidableEq V] (source : ι → V) (sink : V)
    (order : Fin (Fintype.card ι) ≃ ι) (U : Finset V) (m : ℕ) : Finset ↥U :=
  Finset.univ.filter fun u : ↥U =>
    u.val = sink ∨ ∃ r : Fin (Fintype.card ι), r.val < m ∧ source (order r) = u.val

private theorem edgeWeightSum_sup_edge {α : Type*} [Finite α]
    (H : SimpleGraph α) (w : Sym2 α → ℝ) {p x : α} (hne : p ≠ x) (hnot : s(p, x) ∉ H.edgeSet) :
    edgeWeightSum (H ⊔ SimpleGraph.edge p x) w = edgeWeightSum H w + w s(p, x) := by
  have := Fintype.ofFinite α
  classical
  rw [edgeWeightSum_eq_sum_edgeFinset, edgeWeightSum_eq_sum_edgeFinset,
    show (H ⊔ SimpleGraph.edge p x).edgeFinset = insert s(p, x) H.edgeFinset from by
      ext e
      simp only [mem_edgeFinset, edgeSet_sup, edgeSet_edge, Set.mem_union, Set.mem_sdiff,
        Set.mem_singleton_iff, Finset.mem_insert]
      exact ⟨fun h => h.elim Or.inr fun ⟨he, _⟩ => Or.inl he,
        fun h => h.elim (fun he => Or.inr ⟨he, by simpa [he] using hne⟩) Or.inl⟩,
    Finset.sum_insert (mem_edgeFinset.not.mpr hnot), add_comm]

/-- Prim's greedy sum `∑ j, graphDist (source (order j)) (parent j)` is at most the weight of any
spanning tree on the terminal set `U = {sink} ∪ {source i}`. -/
theorem primSum_le_mst {ι : Type*} [Finite V] [DecidableEq V] [Fintype ι]
    (G : SimpleGraph V) {edgeCost : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ edgeCost e)
    (source : ι → V) (sink : V) (order : Fin (Fintype.card ι) ≃ ι)
    (parent : Fin (Fintype.card ι) → V)
    (hprim : ∀ j : Fin (Fintype.card ι),
      parent j ∈ prefixTerminals source sink order j ∧
      ∀ j' : Fin (Fintype.card ι), j ≤ j' → ∀ v ∈ prefixTerminals source sink order j,
        graphDist G edgeCost (source (order j)) (parent j) ≤
          graphDist G edgeCost (source (order j')) v) :
    let U : Finset V := insert sink (Finset.univ.image source)
    let wU : Sym2 ↥U → ℝ := Sym2.lift ⟨fun a b => graphDist G edgeCost a.val b.val,
      fun a b => graphDist_symm hc a.val b.val⟩
    ∀ T : SimpleGraph ↥U, IsSpanningTree (⊤ : SimpleGraph ↥U) T →
      (∑ j : Fin (Fintype.card ι), graphDist G edgeCost (source (order j)) (parent j)) ≤
        edgeWeightSum T wU := by
  classical
  intro U wU T hT
  have hsinkU : sink ∈ U := Finset.mem_insert_self _ _
  have hsrcU : ∀ i : ι, source i ∈ U := fun i =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem source (Finset.mem_univ i))
  have : Nonempty ↥U := ⟨⟨sink, hsinkU⟩⟩
  have hind : ∀ m : ℕ, m ≤ Fintype.card ι →
      ∃ (H T_mst : SimpleGraph ↥U),
        IsMST (⊤ : SimpleGraph ↥U) wU T_mst ∧ H ≤ T_mst ∧
        (∀ ⦃x y : ↥U⦄, H.Adj x y →
          x ∈ prefixSub source sink order U m ∧ y ∈ prefixSub source sink order U m) ∧
        edgeWeightSum H wU =
          ∑ r ∈ Finset.univ.filter (fun r : Fin (Fintype.card ι) => r.val < m),
            graphDist G edgeCost (source (order r)) (parent r) := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨T₀, hT₀⟩ := exists_isMST (connected_top : (⊤ : SimpleGraph ↥U).Connected) wU
      exact ⟨⊥, T₀, hT₀, bot_le, fun _ _ h => h.elim, by simp [edgeWeightSum_eq_sum_edgeFinset]⟩
    | succ m ih =>
      intro hm
      obtain ⟨H, T_mst, hMST, hHT, hHSm, hHsum⟩ := ih (by omega)
      let jm : Fin (Fintype.card ι) := ⟨m, hm⟩
      let Sm := prefixSub source sink order U m
      let Sm' := prefixSub source sink order U (m + 1)
      have hSm_sub : Sm ⊆ Sm' := fun _ hu =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hu).2.imp id fun ⟨r, hr, heq⟩ => ⟨r, Nat.lt_succ_of_lt hr, heq⟩⟩
      have hfilt_eq : Finset.univ.filter (fun r : Fin (Fintype.card ι) => r.val < m + 1) =
          insert jm (Finset.univ.filter fun r : Fin (Fintype.card ι) => r.val < m) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, jm]
        omega
      have hjm_not : jm ∉ Finset.univ.filter (fun r : Fin (Fintype.card ι) => r.val < m) := by
        simp [jm]
      have hVm_iff (u : ↥U) : u ∈ Sm ↔ u.val ∈ prefixTerminals source sink order jm := by
        simp only [Sm, prefixSub, prefixTerminals, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_image, Function.comp_apply, Fin.lt_def, jm]
      obtain ⟨hpar_mem, hpar_min⟩ := hprim jm
      have hparU : parent jm ∈ U :=
        Finset.insert_subset_insert sink (Finset.image_subset_iff.mpr fun r _ =>
          Finset.mem_image_of_mem source (Finset.mem_univ _)) hpar_mem
      let xU : ↥U := ⟨source (order jm), hsrcU (order jm)⟩
      let pU : ↥U := ⟨parent jm, hparU⟩
      by_cases hxSm : xU ∈ Sm
      · have hd0 : graphDist G edgeCost (source (order jm)) (parent jm) = 0 :=
          le_antisymm ((hpar_min jm le_rfl xU.val ((hVm_iff xU).mp hxSm)).trans_eq
            (graphDist_self hc _)) (graphDist_nonneg hc _ _)
        refine ⟨H, T_mst, hMST, hHT, fun a b hab =>
          ⟨hSm_sub (hHSm hab).1, hSm_sub (hHSm hab).2⟩, ?_⟩
        rw [hfilt_eq, Finset.sum_insert hjm_not, hd0, zero_add, hHsum]
      · have hpSm : pU ∈ Sm := (hVm_iff pU).mpr hpar_mem
        have hpx_ne : pU ≠ xU := fun h => hxSm (h ▸ hpSm)
        have hmoe : IsMOE (⊤ : SimpleGraph ↥U) wU Sm s(pU, xU) := by
          refine ⟨isOutgoingEdge_mk.mpr ⟨hpx_ne, Or.inl ⟨hpSm, hxSm⟩⟩, ?_⟩
          rintro _ ⟨_, a, haS, b, hbS, rfl⟩
          obtain ⟨i', _, hi'⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp b.property).resolve_left
            fun h => hbS (Finset.mem_filter.mpr ⟨Finset.mem_univ b, Or.inl h⟩))
          have hj'_eq : source (order (order.symm i')) = b.val := by simpa using hi'
          have hjm_le : jm ≤ order.symm i' := le_of_not_gt fun hlt =>
            hbS (Finset.mem_filter.mpr ⟨Finset.mem_univ b, Or.inr ⟨order.symm i', hlt, hj'_eq⟩⟩)
          simpa only [wU, Sym2.lift_mk, pU, xU, hj'_eq, graphDist_symm hc a.val b.val,
            graphDist_symm hc (parent jm)] using
              hpar_min (order.symm i') hjm_le a.val ((hVm_iff a).mp haS)
        obtain ⟨T_mst', hMST', hH'_le⟩ := hMST.exists_sup_edge_of_isMOE hHT hHSm hmoe
        have hnotH : s(pU, xU) ∉ H.edgeSet := fun hmem => hxSm (hHSm (H.mem_edgeSet.mp hmem)).2
        have hxSm' : xU ∈ Sm' :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ xU, Or.inr ⟨jm, Nat.lt_succ_self m, rfl⟩⟩
        refine ⟨H ⊔ SimpleGraph.edge pU xU, T_mst', hMST', hH'_le, fun a b hab => ?_, ?_⟩
        · rcases (sup_adj _ _ _ _).mp hab with hH | hedge
          · exact ⟨hSm_sub (hHSm hH).1, hSm_sub (hHSm hH).2⟩
          · rcases ((edge_adj pU xU a b).mp hedge).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hSm_sub hpSm, hxSm'⟩
            · exact ⟨hxSm', hSm_sub hpSm⟩
        · rw [edgeWeightSum_sup_edge H wU hpx_ne hnotH, hHsum, hfilt_eq, Finset.sum_insert hjm_not,
            add_comm]
          simp only [wU, Sym2.lift_mk, pU, xU, graphDist_symm hc (parent jm)]
  obtain ⟨H, T_mst, hMST, hHT, _, hHsum⟩ := hind (Fintype.card ι) le_rfl
  rw [Finset.filter_true_of_mem fun r _ => r.isLt] at hHsum
  refine hHsum.symm.trans_le (le_trans ?_ (hMST.2 T hT))
  rw [edgeWeightSum_eq_sum_edgeFinset, edgeWeightSum_eq_sum_edgeFinset]
  exact Finset.sum_le_sum_of_subset_of_nonneg (edgeFinset_mono hHT) fun e _ _ =>
    Sym2.ind (fun a b => graphDist_nonneg hc a.val b.val) e

/-- Consecutive-pair sum along a list `L` equals the `Fin (L.length - 1)` indexed sum. -/
private theorem sum_map_consecutivePairs_eq_fin_sum {α : Type*} (f : α × α → ℝ) :
    ∀ (L : List α), (L.consecutivePairs.map f).sum =
      ∑ k : Fin (L.length - 1), f (L[k.val]'(by omega), L[k.val + 1]'(by omega))
  | [] => by simp
  | [a] => by simp
  | a :: b :: t => by
    rw [List.consecutivePairs_cons_cons, List.map_cons, List.sum_cons,
      sum_map_consecutivePairs_eq_fin_sum f (b :: t)]
    symm
    change ∑ k : Fin (t.length + 1), _ = _
    rw [Fin.sum_univ_succ]
    rfl

/-- A duplicate-free list `L` covering every element of a nonempty finite type `α` induces a path
spanning tree on `α` whose edge weight sum equals the sum of consecutive pair weights along `L`. -/
private theorem exists_path_spanningTree_of_nodup_cover {α : Type*} [Finite α] [Nonempty α]
    (w : Sym2 α → ℝ) (L : List α) (hnd : L.Nodup) (hcov : ∀ x : α, x ∈ L) :
    ∃ T : SimpleGraph α, IsSpanningTree (⊤ : SimpleGraph α) T ∧
      edgeWeightSum T w = (L.consecutivePairs.map fun e => w s(e.1, e.2)).sum := by
  have := Fintype.ofFinite α
  classical
  have hlen : L.length = Fintype.card α := by
    rw [← L.toFinset_card_of_nodup hnd]
    congr 1
    ext x
    simp [hcov x]
  have hpos : 0 < L.length := hlen ▸ Fintype.card_pos
  obtain ⟨m, hm⟩ : ∃ m, L.length = m + 1 := ⟨L.length - 1, by omega⟩
  let eL : Fin L.length ≃ α := Equiv.ofBijective (fun i : Fin L.length => L[i])
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij), by
        rw [Fintype.card_fin, hlen]⟩)
  let T : SimpleGraph α := SimpleGraph.comap eL.symm (pathGraph L.length)
  let hT_iso : pathGraph L.length ≃g T :=
    { toEquiv := eL
      map_rel_iff' := fun {i j} => by
        simp only [T, comap_adj, Equiv.symm_apply_apply] }
  have hP_tree : (pathGraph L.length).IsTree := hm ▸ isTree_pathGraph_add_one m
  have hT_tree : T.IsTree :=
    ⟨hP_tree.connected.map hT_iso.toHom hT_iso.surjective,
      fun u p hp => hP_tree.isAcyclic (p.map hT_iso.symm.toHom)
        (hp.map hT_iso.symm.injective)⟩
  refine ⟨T, ⟨le_top, hT_tree⟩, ?_⟩
  rw [edgeWeightSum_eq_sum_edgeFinset, sum_map_consecutivePairs_eq_fin_sum]
  let g : Fin (L.length - 1) → Sym2 α := fun k => s(L[k.val]'(by omega), L[k.val + 1]'(by omega))
  symm
  refine Finset.sum_nbij g ?_ ?_ ?_ fun _ _ => rfl
  · intro k _
    rw [mem_edgeFinset, mem_edgeSet]
    have hadj : (pathGraph L.length).Adj ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ :=
      pathGraph_adj.mpr (Or.inl rfl)
    simpa only [g, hT_iso, RelIso.coe_fn_mk, eL, Equiv.ofBijective_apply, Fin.getElem_fin] using
      hT_iso.map_rel_iff.mpr hadj
  · intro a _ b _ hab
    simp only [g, Sym2.eq_iff] at hab
    rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h1)
    · have := (List.Nodup.getElem_inj_iff hnd).mp h1
      have := (List.Nodup.getElem_inj_iff hnd).mp h2
      omega
  · intro e he
    rw [Finset.mem_coe, mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      have hrel : (pathGraph L.length).Adj (eL.symm x) (eL.symm y) := (mem_edgeSet _).mp he
      have hx : L[(eL.symm x).val]'(eL.symm x).isLt = x := by
        simpa only [eL, Equiv.ofBijective_apply, Fin.getElem_fin] using eL.apply_symm_apply x
      have hy : L[(eL.symm y).val]'(eL.symm y).isLt = y := by
        simpa only [eL, Equiv.ofBijective_apply, Fin.getElem_fin] using eL.apply_symm_apply y
      rcases pathGraph_adj.mp hrel with h | h
      · refine ⟨⟨(eL.symm x).val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
        have hidx : (eL.symm x).val + 1 = (eL.symm y).val := h
        simp only [g, hx, hidx, hy]
      · refine ⟨⟨(eL.symm y).val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
        have hidx : (eL.symm y).val + 1 = (eL.symm x).val := h
        simp only [g, hy, hidx, hx]
        exact Sym2.eq_swap

/-- Every edge set `F` of `G` connecting all vertices in `U` to `sink` admits a spanning tree on `U`
under metric-completion costs `graphDist` weighing at most `2 * ∑ e ∈ F, edgeCost e`. -/
theorem exists_spanningTree_le_two_mul_steiner [Finite V] {G : SimpleGraph V}
    {edgeCost : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ edgeCost e) (sink : V) {U : Finset V}
    (hsinkU : sink ∈ U) {F : Finset (Sym2 V)} (hFG : (↑F : Set (Sym2 V)) ⊆ G.edgeSet)
    (hFconn : ∀ u ∈ U, (SimpleGraph.fromEdgeSet (↑F : Set (Sym2 V))).Reachable u sink) :
    let wU : Sym2 ↥U → ℝ := Sym2.lift ⟨fun a b => graphDist G edgeCost a.val b.val,
      fun a b => graphDist_symm hc a.val b.val⟩
    ∃ T : SimpleGraph ↥U, IsSpanningTree (⊤ : SimpleGraph ↥U) T ∧
      edgeWeightSum T wU ≤ 2 * ∑ e ∈ F, edgeCost e := by
  have := Fintype.ofFinite V
  classical
  intro wU
  have : Nonempty ↥U := ⟨⟨sink, hsinkU⟩⟩
  let T_all : List (V × V) := F.toList.map Quot.out
  have hT_all_adj : ∀ e ∈ T_all, G.Adj e.1 e.2 := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    have hfG : f ∈ G.edgeSet := hFG (Finset.mem_toList.mp hf)
    have hq := Sym2.mk_fst_out_snd_out f
    exact G.mem_edgeSet.mp (hq.symm ▸ hfG)
  have hT_all_cost : (T_all.map fun e => graphDist G edgeCost e.1 e.2).sum ≤
      ∑ e ∈ F, edgeCost e := by
    rw [← Finset.sum_map_toList F edgeCost]
    simp only [T_all, List.map_map, Function.comp_def]
    refine List.sum_le_sum fun f hf => ?_
    have hfG : f ∈ G.edgeSet := hFG (Finset.mem_toList.mp hf)
    have hq := Sym2.mk_fst_out_snd_out f
    have hadj : G.Adj (Quot.out f).1 (Quot.out f).2 := G.mem_edgeSet.mp (hq.symm ▸ hfG)
    exact (graphDist_le_edgeCost hc hadj).trans_eq (congrArg edgeCost hq)
  -- Restrict `T_all` to `sink`'s component and double it for Hierholzer's Euler circuit.
  let T' : List (V × V) :=
    T_all.filter fun e => decide (Relation.EqvGen (fun x y => (x, y) ∈ T_all) e.1 sink)
  have hT'_cost : (T'.map fun e => graphDist G edgeCost e.1 e.2).sum ≤
      (T_all.map fun e => graphDist G edgeCost e.1 e.2).sum :=
    List.Sublist.sum_le_sum (List.filter_sublist.map _) fun _ hx => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
      exact graphDist_nonneg hc e.1 e.2
  have hT'_u : ∀ e ∈ T', Relation.EqvGen (fun x y => (x, y) ∈ T') e.1 sink := fun e he =>
    let he1 := of_decide_eq_true (List.mem_filter.mp he).2
    Cslib.Algorithms.Lean.SteinerTree.eqvGen_filter_component he1 he1
  have hU_T' : ∀ u ∈ U, Relation.EqvGen (fun x y => (x, y) ∈ T') u sink := fun u hu =>
    let heqv := Cslib.Algorithms.Lean.SteinerTree.eqvGen_of_reachable (hFconn u hu)
    Cslib.Algorithms.Lean.SteinerTree.eqvGen_filter_component heqv heqv
  let H_mult : List (V × V) := T' ++ T'.map Prod.swap
  let ew := eulerCircuit H_mult sink
  have hew : IsEulerCircuit H_mult sink ew := isEulerCircuit_double hT'_u
  have hH_adj : ∀ e ∈ H_mult, G.Adj e.1 e.2 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hT_all_adj e (List.mem_filter.mp he).1
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
      exact (hT_all_adj f (List.mem_filter.mp hf).1).symm
  have hew_reach : ∀ v ∈ ew, G.Reachable v sink := fun v hv =>
    (reachable_is_equivalence _).eqvGen_iff.mp
      ((eqvGen_mem_of_isEulerCircuit hew hv).mono fun a b hab => (hH_adj (a, b) hab).reachable)
  have hew_cost : (ew.consecutivePairs.map fun e => graphDist G edgeCost e.1 e.2).sum ≤
      2 * ∑ e ∈ F, edgeCost e := by
    rw [sum_map_consecutivePairs_eq (graphDist_symm hc) hew]
    have hH_sum : (H_mult.map fun e => graphDist G edgeCost e.1 e.2).sum =
        2 * (T'.map fun e => graphDist G edgeCost e.1 e.2).sum := by
      rw [sum_map_double (graphDist_symm hc), two_nsmul, two_mul]
    linarith [hT'_cost, hT_all_cost]
  -- Shortcut `ew` to the duplicate-free sublist `L_raw` of terminals in `U`.
  let L_raw : List V := ew.dedup.filter fun x => decide (x ∈ U)
  have hL_sub : L_raw.Sublist ew := (List.filter_sublist).trans (List.dedup_sublist ew)
  have hL_nd : L_raw.Nodup := (List.nodup_dedup ew).sublist List.filter_sublist
  have hL_memU : ∀ x ∈ L_raw, x ∈ U := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hU_memL : ∀ u ∈ U, u ∈ L_raw := fun u hu =>
    List.mem_filter.mpr ⟨List.mem_dedup.mpr (mem_of_isEulerCircuit hew
      ((hU_T' u hu).mono fun _ _ hxy => List.mem_append_left _ hxy)),
      decide_eq_true hu⟩
  let L : List ↥U := L_raw.pmap (fun x hx => ⟨x, hx⟩) hL_memU
  have hL_map : L.map Subtype.val = L_raw := by
    simp only [L, List.map_pmap]
    exact List.pmap_eq_self.mpr fun _ _ => rfl
  have hL_nodup : L.Nodup := List.Nodup.of_map Subtype.val (hL_map.symm ▸ hL_nd)
  have hL_cov : ∀ x : ↥U, x ∈ L := fun ⟨u, hu⟩ =>
    List.mem_pmap.mpr ⟨u, hU_memL u hu, rfl⟩
  obtain ⟨T, hT_span, hT_wt⟩ := exists_path_spanningTree_of_nodup_cover wU L hL_nodup hL_cov
  refine ⟨T, hT_span, ?_⟩
  have hL_sum_eq : (L.consecutivePairs.map fun e => wU s(e.1, e.2)).sum =
      (L_raw.consecutivePairs.map fun e => graphDist G edgeCost e.1 e.2).sum := by
    rw [← hL_map, List.consecutivePairs_map, List.map_map]
    rfl
  rw [hT_wt, hL_sum_eq]
  exact (sum_consecutivePairs_le_of_sublist hc sink hL_sub hew_reach).trans hew_cost

end SingleSinkSteiner

end Cslib.GameTheory
