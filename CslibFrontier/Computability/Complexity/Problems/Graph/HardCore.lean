/-
Copyright (c) 2026 Samuel Schlesinger, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.PerfectMatching
public import CslibFrontier.Logics.Propositional.CSP.HardCore
public import Mathlib.Combinatorics.SimpleGraph.Clique
import CslibFrontier.Foundations.Data.List.Blocks

/-!
# The hard-core model of a graph as a weighted CSP

The hard-core instance of a vertex and edge list `G : Graph`
(`Cslib.Complexity.Graph.hardCoreInstance`) is the instance `CSP.hardCore n E` of
`Cslib.Logic.PL.CSP.HardCore` on the positions `0, …, n - 1` of the distinct declared vertices
`G.distinctVertices`, whose edges `E = G.positionEdges` are the entries of `G.edgeList` with both
ends replaced by their positions. Under the hard-core weights with fugacity `t`, its partition
function is the sum of `t ^ |I|` over the independent sets `I` of the induced graph `G.induced`
(`Cslib.Complexity.Graph.partitionFunction_hardCoreInstance`); with `t = 1` it is the number of
independent sets.

Its variables are the `n` vertex positions (`Cslib.Complexity.Graph.numVars_hardCoreInstance`), and
the position of a vertex occurs once in its vertex constraint and once for each entry of the edge
list at the vertex. When every vertex of `G.induced` has at most `d` neighbours, every variable
therefore occurs at most `d + 1` times
(`Cslib.Complexity.Graph.count_vars_hardCoreInstance_le`).

## Main definitions

* `Cslib.Complexity.Graph.positionEdges`: the edges of `G.induced` on vertex positions.
* `Cslib.Complexity.Graph.hardCoreInstance`: the hard-core instance of a graph.

## Main results

* `Cslib.Complexity.Graph.partitionFunction_hardCoreInstance`: the hard-core partition function is
  the weighted count of independent sets of `G.induced`.
* `Cslib.Complexity.Graph.numVars_hardCoreInstance`: the instance has one variable per distinct
  declared vertex.
* `Cslib.Complexity.Graph.count_vars_hardCoreInstance_le_of_forall`,
  `Cslib.Complexity.Graph.count_vars_hardCoreInstance_le`: at maximum degree `d`, every variable
  occurs at most `d + 1` times.
-/

public section

namespace Cslib.Complexity.Graph

open Cslib.Logic.PL

/-- The edges of `G.induced` on the positions of `G.distinctVertices`: the entries of
`G.edgeList`, with both ends replaced by their positions. -/
@[expose] def positionEdges (G : Graph) : List (ℕ × ℕ) :=
  G.edgeList.map fun e => (G.distinctVertices.idxOf e.1, G.distinctVertices.idxOf e.2)

/-- The hard-core instance of `G`: a vertex constraint for every position of
`G.distinctVertices` and an edge constraint for every entry of `G.positionEdges`. -/
@[expose] def hardCoreInstance (G : Graph) : CSP Bool ℕ :=
  CSP.hardCore G.distinctVertices.length G.positionEdges

variable {G : Graph}

/-! ### Vertex positions -/

/-- A declared vertex has a position in `G.distinctVertices`. -/
private theorem idxOf_lt {v : ℕ} (hv : v ∈ G.vertices) :
    G.distinctVertices.idxOf v < G.distinctVertices.length :=
  List.idxOf_lt_length_of_mem (mem_distinctVertices.mpr hv)

/-- The entry of `G.distinctVertices` at the position of a declared vertex is the vertex. -/
private theorem getD_idxOf {v : ℕ} (hv : v ∈ G.vertices) :
    G.distinctVertices.getD (G.distinctVertices.idxOf v) 0 = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (idxOf_lt hv), Option.getD_some,
    List.getElem_idxOf]

/-- Declared vertices with the same position are equal. -/
private theorem eq_of_idxOf_eq {u v : ℕ} (hu : u ∈ G.vertices)
    (h : G.distinctVertices.idxOf u = G.distinctVertices.idxOf v) : u = v :=
  (List.idxOf_inj (mem_distinctVertices.mpr hu)).mp h

/-- The ends of the position edges are positions of distinct declared vertices. -/
theorem lt_of_mem_positionEdges {e : ℕ × ℕ} (he : e ∈ G.positionEdges) :
    e.1 < G.distinctVertices.length ∧ e.2 < G.distinctVertices.length := by
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  obtain ⟨-, -, h1, h2⟩ := of_mem_edgeList he'
  exact ⟨idxOf_lt h1, idxOf_lt h2⟩

/-- **The hard-core instance has one variable per distinct declared vertex.** -/
theorem numVars_hardCoreInstance (G : Graph) :
    G.hardCoreInstance.numVars = G.vertices.toFinset.card := by
  rw [hardCoreInstance, CSP.numVars_hardCore fun _ he => lt_of_mem_positionEdges he,
    length_distinctVertices]

/-! ### The partition function -/

/-- A set `S` of positions avoiding both ends of every position edge gives an independent set of
`G.induced`: the declared vertices whose positions lie in `S`. -/
private theorem isIndepSet_filter {S : Finset ℕ}
    (hS : ∀ e ∈ G.positionEdges, ¬(e.1 ∈ S ∧ e.2 ∈ S)) :
    G.induced.IsIndepSet
      (↑(Finset.univ.filter fun v : {v // v ∈ G.vertices} =>
        G.distinctVertices.idxOf v.val ∈ S) : Set {v // v ∈ G.vertices}) := by
  intro u hu w hw _ hadj
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hw
  rcases exists_mem_edgeList hadj with h | h
  · exact hS _ (List.mem_map.mpr ⟨_, h, rfl⟩) ⟨hu, hw⟩
  · exact hS _ (List.mem_map.mpr ⟨_, h, rfl⟩) ⟨hw, hu⟩

/-- The positions of an independent set of `G.induced` avoid both ends of every position edge. -/
private theorem not_mem_image_of_isIndepSet {I : Finset {v // v ∈ G.vertices}}
    (hI : G.induced.IsIndepSet (I : Set {v // v ∈ G.vertices})) :
    ∀ e ∈ G.positionEdges, ¬(e.1 ∈ I.image (fun v => G.distinctVertices.idxOf v.val) ∧
      e.2 ∈ I.image fun v => G.distinctVertices.idxOf v.val) := by
  intro e he ⟨h1, h2⟩
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  obtain ⟨hE, hne, he1, he2⟩ := of_mem_edgeList he'
  obtain ⟨u, hu, hue⟩ := Finset.mem_image.mp h1
  obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp h2
  have hu' : u.val = e'.1 := eq_of_idxOf_eq u.property hue
  have hw' : w.val = e'.2 := eq_of_idxOf_eq w.property hwe
  refine hI hu hw (fun h => hne (by rw [← hu', ← hw', h])) ?_
  rw [induced_adj, toSimpleGraph_adj, hu', hw']
  exact ⟨hne, Or.inl hE⟩

/-- **The hard-core partition function of a graph** is the sum of `t ^ |I|` over the independent
sets `I` of `G.induced`; with `t = 1` it is their number. -/
theorem partitionFunction_hardCoreInstance (t : ℕ) (G : Graph) :
    G.hardCoreInstance.partitionFunction (CSP.hardCoreWeight t) =
      ∑ I ∈ Finset.univ.filter (fun I : Finset {v // v ∈ G.vertices} =>
        G.induced.IsIndepSet (I : Set {v // v ∈ G.vertices})), t ^ I.card := by
  classical
  let pos : {v // v ∈ G.vertices} → ℕ := fun v => G.distinctVertices.idxOf v.val
  have hpos : Function.Injective pos := fun u w h => Subtype.ext (eq_of_idxOf_eq u.property h)
  have hsurj {k : ℕ} (hk : k < G.distinctVertices.length) :
      ∃ v : {v // v ∈ G.vertices}, pos v = k := by
    refine ⟨⟨G.distinctVertices[k], mem_distinctVertices.mp (List.getElem_mem hk)⟩, ?_⟩
    exact G.nodup_distinctVertices.idxOf_getElem k hk
  rw [hardCoreInstance, CSP.partitionFunction_hardCore t fun _ he => lt_of_mem_positionEdges he]
  refine Finset.sum_nbij' (fun S => Finset.univ.filter fun v => pos v ∈ S)
    (fun I => I.image pos) (fun S hS => ?_) (fun I hI => ?_) (fun S hS => ?_) (fun I _ => ?_)
    (fun S hS => ?_)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, isIndepSet_filter (Finset.mem_filter.mp hS).2⟩
  · simp only [Finset.mem_filter, Finset.mem_powerset] at hI ⊢
    refine ⟨fun k hk => ?_, not_mem_image_of_isIndepSet hI.2⟩
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (idxOf_lt v.property)
  · simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨v, hv, hvk⟩ => hvk ▸ hv, fun hk => ?_⟩
    obtain ⟨v, rfl⟩ := hsurj (Finset.mem_range.mp (hS.1 hk))
    exact ⟨v, hk, rfl⟩
  · ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨w, hw, hwv⟩ => hpos hwv ▸ hw, fun hv => ⟨v, hv, rfl⟩⟩
  · simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    congr 1
    rw [← Finset.card_image_of_injective _ hpos]
    congr 1
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hk => ?_, fun ⟨v, hv, hvk⟩ => hvk ▸ hv⟩
    obtain ⟨v, rfl⟩ := hsurj (Finset.mem_range.mp (hS.1 hk))
    exact ⟨v, hk, rfl⟩

/-! ### Occurrences -/

/-- The positions of the ends of a list of edges between distinct declared vertices hit `x` at
most as often as the list has entries at the vertex in position `x`. -/
private theorem count_flatMap_idxOf_le {l : List (ℕ × ℕ)}
    (hl : ∀ e ∈ l, e.1 ≠ e.2 ∧ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices) (x : ℕ) :
    (l.flatMap fun e => [G.distinctVertices.idxOf e.1, G.distinctVertices.idxOf e.2]).count x ≤
      (l.filter fun e => incident e (G.distinctVertices.getD x 0)).length := by
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨hne, h1, h2⟩ := hl e List.mem_cons_self
    have ih := ih fun e' he' => hl e' (List.mem_cons_of_mem _ he')
    have hv1 (h : G.distinctVertices.idxOf e.1 = x) : G.distinctVertices.getD x 0 = e.1 :=
      h ▸ getD_idxOf h1
    have hv2 (h : G.distinctVertices.idxOf e.2 = x) : G.distinctVertices.getD x 0 = e.2 :=
      h ▸ getD_idxOf h2
    rw [List.flatMap_cons, List.count_append, List.filter_cons]
    have hc : [G.distinctVertices.idxOf e.1, G.distinctVertices.idxOf e.2].count x ≤
        if incident e (G.distinctVertices.getD x 0) then 1 else 0 := by
      rw [List.count_cons, List.count_cons, List.count_nil]
      by_cases hx1 : G.distinctVertices.idxOf e.1 = x
      · have hx2 : G.distinctVertices.idxOf e.2 ≠ x := fun hx2 =>
          hne ((hv1 hx1).symm.trans (hv2 hx2))
        have hinc : incident e (G.distinctVertices.getD x 0) = true := by
          simp only [incident, Bool.or_eq_true, decide_eq_true_eq]
          exact Or.inl (hv1 hx1).symm
        simp only [hinc, ↓reduceIte]
        simp [hx1, hx2]
      · by_cases hx2 : G.distinctVertices.idxOf e.2 = x
        · have hinc : incident e (G.distinctVertices.getD x 0) = true := by
            simp only [incident, Bool.or_eq_true, decide_eq_true_eq]
            exact Or.inr (hv2 hx2).symm
          simp only [hinc, ↓reduceIte]
          simp [hx1, hx2]
        · simp [hx1, hx2]
    split_ifs at hc ⊢
    · rw [List.length_cons]
      omega
    · omega

/-- A number that is not a declared vertex is an end of no entry of the edge list. -/
theorem length_filter_incident_eq_zero {v : ℕ} (hv : v ∉ G.vertices) :
    (G.edgeList.filter fun e => incident e v).length = 0 := by
  refine List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun e he hinc => ?_)
  obtain ⟨-, -, h1, h2⟩ := of_mem_edgeList he
  simp only [incident, Bool.or_eq_true, decide_eq_true_eq] at hinc
  rcases hinc with rfl | rfl
  exacts [hv h1, hv h2]

/-- A vertex has at most `d` entries of the edge list at it when every vertex of `G.induced` has
at most `d` neighbours. -/
theorem length_filter_incident_le {d : ℕ} (hdeg : ∀ v, Nat.card (G.induced.neighborSet v) ≤ d)
    (v : ℕ) : (G.edgeList.filter fun e => incident e v).length ≤ d := by
  by_cases hv : v ∈ G.vertices
  · have hc := length_le_of_mem_perfectMatchingInstance hdeg
      (List.mem_map.mpr ⟨v, mem_distinctVertices.mpr hv, rfl⟩)
    refine le_of_eq_of_le ?_ hc
    exact (List.length_filter_range_getD G.edgeList (0, 0) (incident · v)).symm
  · rw [length_filter_incident_eq_zero hv]
    exact Nat.zero_le d

/-- **Every variable of the hard-core instance occurs at most `d + 1` times** when every declared
vertex has at most `d` entries of the edge list at it: once in its vertex constraint and once for
each such entry. -/
theorem count_vars_hardCoreInstance_le_of_forall {d : ℕ}
    (h : ∀ v ∈ G.vertices, (G.edgeList.filter fun e => incident e v).length ≤ d) (x : ℕ) :
    G.hardCoreInstance.vars.count x ≤ d + 1 := by
  refine (CSP.count_vars_hardCore _ _ x).trans ?_
  have hc := count_flatMap_idxOf_le (l := G.edgeList) (fun e he => (of_mem_edgeList he).2) x
  have hd : (G.edgeList.filter fun e => incident e (G.distinctVertices.getD x 0)).length ≤ d := by
    by_cases hv : G.distinctVertices.getD x 0 ∈ G.vertices
    · exact h _ hv
    · rw [length_filter_incident_eq_zero hv]
      exact Nat.zero_le d
  simp only [positionEdges, List.flatMap_map] at hc ⊢
  omega

/-- **At maximum degree `d`, every variable of the hard-core instance occurs at most `d + 1`
times.** -/
theorem count_vars_hardCoreInstance_le {d : ℕ}
    (hdeg : ∀ v, Nat.card (G.induced.neighborSet v) ≤ d) (x : ℕ) :
    G.hardCoreInstance.vars.count x ≤ d + 1 :=
  count_vars_hardCoreInstance_le_of_forall (fun v _ => length_filter_incident_le hdeg v) x

end Cslib.Complexity.Graph
