/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.DFS.Basic
public import CslibFrontier.GameTheory.Network.ReverseReachability
public import CslibFrontier.Languages.Probabilistic.Oracle.EvalPure
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Languages.Probabilistic.Oracle.ReadOnce
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Reverse exploration on incoming adjacency lists

The reverse search in [BorgsBrautbarChayesLucier2016], arXiv:1212.0884v5, §§2–3, pp. 5–6,
scans incoming edges and skips failed trials. Our DFS represents a failed trial by a
step back to the current vertex, which is already marked, and pads each empty row with
one dummy self-loop. These choices preserve the visited set but can change the slot count.

## Main definitions

* `rrAdj` preserves the order of incoming lists in a single-root DFS.
* `IndependentCascadeModel.edgeBias` and `edgeTrial` supply the bias and law of a slot.

## Main results

* `visited_dfs_rrAdj` identifies the visited vertices with the reverse reachable set.
* `IndependentCascadeModel.evalWith_edgeTrials` couples adaptive trials with a live graph.
-/

public section

namespace Cslib.GameTheory.Network

open Cslib.Algorithms.Lean Cslib.Probability Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

variable (incoming : V → List V)

/-- Input slots of the transposed graph. An empty row gets one self-slot
whose trial fails with probability one under the original edge law. -/
@[expose] def rrRow (v : V) : List V :=
  if incoming v = [] then [v] else incoming v

/-- Incoming slots for reverse DFS. Pad empty rows and redirect failed edges to self. -/
@[expose] def rrAdj (H : Digraph V) [DecidableRel H.Adj] (v : V) : List V :=
  (rrRow incoming v).map fun w => if H.Adj w v then w else v

-- The only edge points from false to true. Only a successful trial
-- from the target reaches the source. Its empty row adds no further vertices.
private example :
    let incoming (v : Bool) := if v then [false] else []
    let H := Digraph.mk' (fun u v : Bool => !u && v)
    rrAdj incoming H false = [false] ∧ rrAdj incoming H true = [false] ∧
      rrAdj incoming ⊥ true = [true] ∧
      (DFS.dfs (rrAdj incoming H) 2 [true]).finished = [true, false] ∧
      (DFS.dfs (rrAdj incoming ⊥) 2 [true]).finished = [true] := by
  decide

/-- Reverse DFS visits exactly the vertices that can reach the root via live edges
when each row contains all live predecessors. Extra slots only give self-steps. -/
theorem visited_dfs_rrAdj {H : Digraph V} [DecidableRel H.Adj]
    (hadj : ∀ v w, H.Adj w v → w ∈ incoming v) (u : V) :
    (DFS.dfs (rrAdj incoming H) (Fintype.card V) [u]).visited =
      liveReachableFrom H.reverse u := by
  have h : Relation.ReflTransGen (DFS.Edge (rrAdj incoming H)) =
      Relation.ReflTransGen H.reverse.Adj := by
    apply le_antisymm
    · refine Relation.reflTransGen_closed fun v w hw => ?_
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hw
      split
      · exact .single ‹H.Adj z v›
      · exact .refl
    · refine Relation.ReflTransGen.mono fun v w (hw : H.Adj w v) => ?_
      have hm := hadj v w hw
      rw [DFS.Edge, rrAdj, rrRow, ite_eq_right (List.ne_nil_of_mem hm)]
      exact List.mem_map.mpr ⟨w, hm, ite_eq_left hw⟩
  ext v
  rw [DFS.mem_dfs_visited_iff le_rfl, h, mem_liveReachableFrom]
  simp

namespace IndependentCascadeModel

/-- Activation probability of the directed edge from `u` to `v`, as a Bernoulli bias. -/
@[expose] def edgeBias {W : Type*} {D : Digraph W} (model : IndependentCascadeModel D)
    (u v : W) : Set.Icc (0 : ℝ) 1 :=
  ⟨model.edgeProb u v, model.edgeProb_nonneg u v, model.edgeProb_le_one u v⟩

/-- Law of the reply to an ordered edge query, shared by the DFS and its simulation. -/
@[expose] noncomputable def edgeTrial {W : Type*} {D : Digraph W}
    (model : IndependentCascadeModel D) (e : W × W) : PMF Bool :=
  PMF.coin (model.edgeBias e.1 e.2)

open scoped Classical in
/-- Adaptive edge trials have the same output law as first drawing an entire live graph,
provided every ordered pair is queried at most once on each path. No assumption on the
order of the trials or on the positive support of the edge probabilities is needed. -/
theorem evalWith_edgeTrials {W α : Type} [Fintype W] [DecidableEq W] {D : Digraph W}
    (model : IndependentCascadeModel D) (prog : OracleComp (fun _ : W × W => Bool) α)
    (h : ∀ e, OracleComp.IsCostBounded (fun j => if j = e then 1 else 0) prog 1) :
    OracleComp.evalWith model.edgeTrial prog =
    (PMF.ofRealWeights ⟨liveGraphWeight_nonneg model, model.sum_liveGraphWeight⟩).map
      fun H => OracleComp.evalPure (fun e => decide (H.Adj e.1 e.2)) prog := by
  classical
  let graph (t : W × W → Bool) : Digraph W := ⟨fun u v => t (u, v) = true⟩
  have hinj : Function.Injective graph := by
    intro t t' ht
    funext ⟨u, v⟩
    have he := congrArg (fun H : Digraph W => H.Adj u v) ht
    simpa [graph] using he
  have hlaw : (PMF.pi model.edgeTrial).map graph =
      PMF.ofRealWeights ⟨liveGraphWeight_nonneg model, model.sum_liveGraphWeight⟩ := by
    ext H
    let t (e : W × W) := decide (H.Adj e.1 e.2)
    have he : H = graph t := by ext u v; simp [graph, t]
    rw [he, PMF.map_apply_of_injective _ hinj]
    ennreal_to_real
    rw [PMF.pi_apply, ENNReal.toReal_prod, PMF.ofRealWeights_toReal, liveGraphWeight]
    exact Finset.prod_congr rfl fun e _ => by
      simp [edgeTrial, edgeBias, graph, PMF.coin_apply_toReal]
  rw [OracleComp.evalWith_eq_pi_map_of_isCostBounded _ _ h, ← hlaw, PMF.map_comp]
  simp [Function.comp_def, graph]

end IndependentCascadeModel

end Cslib.GameTheory.Network
