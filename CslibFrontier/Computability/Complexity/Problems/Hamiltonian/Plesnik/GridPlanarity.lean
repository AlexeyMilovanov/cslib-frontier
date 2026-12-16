/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridBounds
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Degree
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridReturnContacts
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.Range
import Mathlib.Data.List.GetD

/-!
# Planarity fields for the Plesník grid drawing

The concrete route families rule out singleton routes. The exact endpoint lookups and
nonzero outdegrees reduce certification of the drawing to its pairwise route contacts.
The closing route occurs at a unique index and already has the required contacts.

## Main results

* `directedGraph_loopless`: every numbered arc joins distinct vertices.
* `gridDrawing_existsUnique_hostReturn`: exactly one edge occurrence uses the closing route.
* `gridDrawing_planar_of_routeContacts`: endpoint contacts of distinct non-closing routes
  suffice for a planar orthogonal drawing of the numbered graph.
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

open Orthogonal
open Graph.OrthogonalDrawing (sourceRoute sourceRoute_length_ge_two sourceRoute_regular
  support_sourceRoute)

variable {n : ℕ}

private theorem length_ge_two_of_support_subset {r s : Route} (hs : s.Nodup)
    (long : 2 ≤ s.length) (sub : support s ⊆ support r) : 2 ≤ r.length := by
  rcases s with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at long
  · simp at long
  have ha := sub (Or.inl ⟨a, List.mem_cons_self, rfl⟩)
  have hb := sub (Or.inl ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
  rcases r with _ | ⟨p, _ | ⟨q, tail⟩⟩
  · simp [support, List.consecutivePairs] at ha
  · simp only [support, Set.mem_ofPred_eq, List.mem_singleton, exists_eq_left,
      List.consecutivePairs, List.tail_cons, List.zip_nil_right, List.not_mem_nil, false_and,
      exists_false, or_false] at ha hb
    exact ((List.nodup_cons.mp hs).1 (realPoint_injective (ha.trans hb.symm) ▸
      List.mem_cons_self)).elim
  · simp

private theorem length_ge_two_of_listed_support {G : Graph} {d : Graph.OrthogonalDrawing}
    (hd : G.IsPlanarOrthogonalDrawing d) {i : ℕ} (hi : i < G.edges.length) {r : Route}
    (sub : support (d.routes.getD i []) ⊆ support r) : 2 ≤ r.length :=
  length_ge_two_of_support_subset (sourceRoute_regular hd hi).2.1
    (sourceRoute_length_ge_two hd hi) (support_sourceRoute G d i ▸ sub)

private theorem PlacedPatch.Arc.length_ge_two_of_subset {V : Type} {tile : PlacedPatch V}
    {u v : ℕ} (arc : tile.Arc u v) {r : Route} (sub : support arc.route ⊆ support r) :
    2 ≤ r.length := by
  obtain ⟨i, _, trace⟩ := arc.listedSupport
  exact length_ge_two_of_listed_support tile.planar i.isLt (trace ▸ sub)

private theorem length_ge_two_of_endpoints_ne {r : Route} {a b : Point}
    (start : r.head? = some a) (finish : r.getLast? = some b) (ne : a ≠ b) :
    2 ≤ r.length := by
  rcases r with _ | ⟨p, _ | ⟨q, r⟩⟩
  · simp at start
  · simp_all
  · simp

private theorem fanRelayLinkRoute_length_ge_two (F : Formula n)
    (lane : Fin (grouped F).length) (exit : Bool) : 2 ≤ (fanRelayLinkRoute F lane exit).length := by
  have trace := (fanRelayLinkRoute_draws_arc F lane exit).2.2.1
  cases exit
  · exact ((fanPatch F lane).entryArc (fanRelayPort F lane)).length_ge_two_of_subset
      (trace ▸ Set.subset_union_right)
  · exact ((fanPatch F lane).exitArc (fanRelayPort F lane)).length_ge_two_of_subset
      (trace ▸ Set.subset_union_right)

private theorem stationFanLinkRoute_length_ge_two (F : Formula n)
    (lane : Fin (grouped F).length) (exit : Bool) :
    2 ≤ (stationFanLinkRoute F lane exit).length := by
  have trace := stationFanLinkRoute_support F lane exit
  cases exit
  · exact (fanVariableEntryArc F lane).length_ge_two_of_subset
      (trace ▸ Set.subset_union_right)
  · exact (fanVariableExitArc F lane).length_ge_two_of_subset
      (trace ▸ Set.subset_union_right)

private theorem clauseSource_length_ge_two (F : Formula n) {c : Fin F.length}
    {u : Fin 24} {r : Route} (kind : ClauseSourceRoute F c u r) : 2 ≤ r.length := by
  cases kind with
  | cap _ i _ =>
    rw [List.length_reverse]
    exact sourceRoute_length_ge_two (placedClause_planar c.val) i.isLt
  | bridge _ => simp [clauseBridge]
  | turn _ => simp [clauseTurn]
  | arm literal j _ i _ _ port _ trace =>
    exact ((columnPatch F j i).entryArc port).length_ge_two_of_subset
      (trace ▸ Set.subset_union_right)

private theorem relaySource_length_ge_two (F : Formula n)
    {station : Fin (relayNames F).length} {exit : Bool} {r : Route}
    (kind : RelaySourceRoute F station exit r) : 2 ≤ r.length := by
  cases kind with
  | columnArm j _ _ _ i _ port _ trace =>
    exact ((columnPatch F j i).entryArc port).length_ge_two_of_subset
      (trace ▸ Set.subset_union_right)
  | fan lane _ => exact fanRelayLinkRoute_length_ge_two F lane false
  | bridge j lane _ _ => split_ifs <;> simp [relayBridge]
  | turn j _ _ =>
    obtain ⟨start, finish⟩ := relayTurn_endpoints j.val (3 * F.length) (j.val % 2 == 0)
    refine length_ge_two_of_endpoints_ne start finish fun eq => ?_
    have hx := congrArg Prod.fst eq
    simp only [relayPoint] at hx
    omega
  | toStations _ =>
    obtain ⟨start, finish⟩ := relayToStations_endpoints F
    refine length_ge_two_of_endpoints_ne start finish fun eq => ?_
    have hx := congrArg Prod.fst eq
    rw [variableRailPoint_column] at hx
    simp only [relayPoint, lastCol_val] at hx
    omega

private theorem complementStationRoute_length_ge_two (F : Formula n) (v : Fin (n + 1))
    (positive exit : Bool) : 2 ≤ (complementStationRoute F v positive exit).length := by
  let tile := complementPatch F v
  let port := complementPort F v positive
  cases exit
  · simpa [complementStationRoute, tile, port] using
      (tile.entryArc port).length_ge_two_of_subset subset_rfl
  · simpa [complementStationRoute, tile, port] using
      (tile.exitArc port).length_ge_two_of_subset subset_rfl

private theorem signedSource_length_ge_two (F : Formula n) {v : Fin (n + 1)}
    {positive exit : Bool} {r : Route} (kind : SignedVariableSourceRoute F v positive exit r) :
    2 ≤ r.length := by
  cases kind with
  | complement => exact complementStationRoute_length_ge_two F v positive false
  | fan lane _ _ => exact stationFanLinkRoute_length_ge_two F lane false
  | rail _ => simp [emptyStationRoute]
  | bridge _ => simp [variableBridge]
  | returnArc _ _ =>
    obtain ⟨start, finish⟩ := hostReturn_endpoints F
    apply length_ge_two_of_endpoints_ne start finish
    split_ifs
    · exact fun eq => (variableRailPoint_lt F (by omega) false true).ne (congrArg Prod.snd eq.symm)
    · intro eq
      have hx := congrArg Prod.fst eq
      rw [variableRailPoint_column] at hx
      simp at hx
      omega

private theorem columnSource_length_ge_two (F : Formula n) {j : Fin (columns F)}
    {i : Fin (column F j).length} {u : Fin (Numbering.added (columnPatch F j i).instruction)}
    {r : Route} (kind : ColumnTileSourceRoute F j i u r) : 2 ≤ r.length := by
  cases kind with
  | internal _ _ arc => exact arc.length_ge_two_of_subset subset_rfl
  | clause port _ _ _ _ _ _ trace =>
    exact ((columnPatch F j i).exitArc port).length_ge_two_of_subset
      (trace ▸ Set.subset_union_right)
  | relay port _ _ _ _ _ trace =>
    exact ((columnPatch F j i).exitArc port).length_ge_two_of_subset
      (trace ▸ Set.subset_union_right)

private theorem fanSource_length_ge_two (F : Formula n)
    {lane : Fin (grouped F).length} {u : Fin (Numbering.added (fanPatch F lane).instruction)}
    {r : Route} (kind : FanTileSourceRoute F lane u r) : 2 ≤ r.length := by
  cases kind with
  | internal _ _ arc => exact arc.length_ge_two_of_subset subset_rfl
  | relay => exact fanRelayLinkRoute_length_ge_two F lane true
  | next b _ _ =>
    exact (fanVariableEntryArc F b).length_ge_two_of_subset
      ((fanTileLinkRoute_support F lane b) ▸ Set.subset_union_right)
  | station _ => exact stationFanLinkRoute_length_ge_two F lane true

private theorem gridSourceRoute_length_ge_two (F : Formula n) {x : ℕ} {r : Route}
    (kind : GridSourceRoute F x r) : 2 ≤ r.length := by
  cases kind with
  | clause _ _ h => exact clauseSource_length_ge_two F h
  | relay _ _ h => exact relaySource_length_ge_two F h
  | station _ _ _ h => exact signedSource_length_ge_two F h
  | column _ _ _ _ _ _ h => exact columnSource_length_ge_two F h
  | fan _ _ _ _ _ h => exact fanSource_length_ge_two F h
  | complement v _ _ _ _ h =>
    cases h with
    | internal _ _ arc => exact arc.length_ge_two_of_subset subset_rfl
    | station positive => exact complementStationRoute_length_ge_two F v positive true

private theorem directedGraph_endpoints_declared (F : Formula n) {e : ℕ × ℕ}
    (he : e ∈ (directedGraph F).edges) :
    e.1 ∈ (directedGraph F).vertices ∧ e.2 ∈ (directedGraph F).vertices := by
  rw [directedGraph_edges] at he
  obtain ⟨⟨⟨u, _⟩, v⟩, _, rfl⟩ := List.mem_map.mp he
  exact ⟨mem_listed_vertex.mpr u.isLt, mem_listed_vertex.mpr v.isLt⟩

private theorem gridDrawing_position_lookup (F : Formula n) {v : ℕ}
    (hv : v ∈ (directedGraph F).vertices) :
    (gridDrawing F).positions[v]? =
      some ((directedGraph F).drawingPosition (gridDrawing F) v) := by
  have h : v < (numbering F).size := mem_listed_vertex.mp hv
  have hi : v < (gridDrawing F).positions.length := by
    rwa [gridDrawing_positions, length_gridVertexPositions]
  rw [Graph.drawingPosition, directedGraph_vertices, List.map_coe_finRange_eq_range,
    List.idxOf_range_of_lt h, List.getD_eq_getElem _ _ hi, List.getElem?_eq_getElem hi]

private theorem gridDrawing_endpoints (F : Formula n) {i : ℕ}
    (hi : i < (directedGraph F).edges.length) :
    let G := directedGraph F
    let d := gridDrawing F
    let r := d.routes.getD i []
    r.head? = some (G.drawingPosition d G.edges[i].1) ∧
      r.getLast? = some (G.drawingPosition d G.edges[i].2) := by
  obtain ⟨hu, hv⟩ := directedGraph_endpoints_declared F (List.getElem_mem hi)
  obtain ⟨_, _, start, finish, _⟩ := gridDrawing_route F hi
  exact ⟨start.trans (gridDrawing_position_lookup F hu), finish.trans
    (gridDrawing_position_lookup F hv)⟩

private theorem head_ne_last_of_long_nodup {r : Route} (long : 2 ≤ r.length)
    (nodup : r.Nodup) : r.head? ≠ r.getLast? := by
  have hne : r ≠ [] := fun h => by simp [h] at long
  intro eq
  rw [List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne, Option.some.injEq] at eq
  obtain ⟨a, ha⟩ := (List.Nodup.head_eq_getLast_iff hne nodup).mp eq
  simp [ha] at long

/-- The endpoints of each directed arc are distinct. -/
theorem directedGraph_loopless (F : Formula n) {e : ℕ × ℕ}
    (he : e ∈ (directedGraph F).edges) : e.1 ≠ e.2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  obtain ⟨_, simple, _, _, kind⟩ := gridDrawing_route F hi
  obtain ⟨start, finish⟩ := gridDrawing_endpoints F hi
  intro loop
  exact head_ne_last_of_long_nodup (gridSourceRoute_length_ge_two F kind) simple.1
    (start.trans (loop ▸ finish).symm)

private theorem directedGraph_has_outgoing (F : Formula n) {v : ℕ}
    (hv : v ∈ (directedGraph F).vertices) :
    ∃ e ∈ (directedGraph F).edges, e.1 = v := by
  have degree := Degree.directedGraph_degree_pair F v hv
  have pos : 0 < (directedGraph F).edges.countP (fun e => e.1 == v) := by
    rcases degree with ⟨ho, _⟩ | ⟨ho, _⟩ <;> omega
  simpa only [beq_iff_eq] using List.countP_pos_iff.mp pos

private theorem gridDrawing_position_inj (F : Formula n) {u v : ℕ}
    (hu : u ∈ (directedGraph F).vertices) (hv : v ∈ (directedGraph F).vertices)
    (eq : (directedGraph F).drawingPosition (gridDrawing F) u =
      (directedGraph F).drawingPosition (gridDrawing F) v) : u = v := by
  have nodup : (gridDrawing F).positions.Nodup := by
    rw [gridDrawing_positions]
    exact gridVertexPositions_nodup F
  have hi : u < (gridDrawing F).positions.length := by
    rw [gridDrawing_positions, length_gridVertexPositions]
    exact mem_listed_vertex.mp hu
  have hj : v < (gridDrawing F).positions.length := by
    rw [gridDrawing_positions, length_gridVertexPositions]
    exact mem_listed_vertex.mp hv
  have h := (gridDrawing_position_lookup F hu).trans
    ((congrArg some eq).trans (gridDrawing_position_lookup F hv).symm)
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.some.injEq] at h
  exact nodup.getElem_inj_iff.mp h

private theorem directedGraph_count_hostReturn (F : Formula n) :
    (directedGraph F).edges.countP (fun e => e.1 == hostReturnSource F) = 1 := by
  let g := Base.base F.length (relayNames F).length n
  let a := Numbering.baseNumbering F.length (relayNames F).length n
  have size : a.size = hostReturnSource F + 1 := Numbering.base_size _ _ _
  let src : Fin a.size := ⟨a.size - 1, by omega⟩
  let u := a.decode src
  let v := (numbering F).encode ((routedGraph F).original u)
  have label : v.val = hostReturnSource F := by
    have h : v.val = src.val := (Numbering.program_old_val _ _ _ _ u).trans
      (congrArg Fin.val (a.right src))
    change v.val = a.size - 1 at h
    omega
  have flags (b : Bool) : (numberedGraph F).enabled v b = g.enabled u b := by
    change (routedGraph F).graph.enabled ((numbering F).decode v) b = _
    rw [(numbering F).left]
    exact SlotGraph.patchProgram_enabled _ _ _ _ _
  obtain ⟨basic, _, alternate⟩ := Numbering.baseReturn_basic F.length (relayNames F).length n
  have basic' : (numberedGraph F).enabled v false = true := (flags false).trans basic
  have alternate' : (numberedGraph F).enabled v true = false := (flags true).trans alternate
  rw [← label, Degree.directedGraph_count_outgoing]
  simp [basic', alternate']

private theorem GridSourceRoute.eq_hostReturn_of_source {F : Formula n} {r : Route}
    (kind : GridSourceRoute F (hostReturnSource F) r) : r = hostReturn F := by
  generalize label : hostReturnSource F = u at kind
  cases kind with
  | clause c i _ =>
    have := c.isLt
    have := i.isLt
    dsimp only [hostReturnSource] at label
    omega
  | relay station exit _ =>
    have := station.isLt
    have hb : exit.toNat ≤ 1 := by cases exit <;> decide
    dsimp only [hostReturnSource] at label
    omega
  | station v positive exit route =>
    rw [hostReturnSource, Numbering.branchNumber_signedVariable] at label
    have := v.isLt
    cases route with
    | complement | fan | rail => cases positive <;> simp at label <;> omega
    | bridge next => cases positive <;> simp_all <;> omega
    | returnArc => rfl
  | column _ _ before _ _ i _ | fan _ before _ _ i _ | complement _ before _ _ i _ =>
    dsimp only [hostReturnSource, tileVertexLabel] at label
    rw [Numbering.base_size] at label
    omega

/-- Exactly one listed edge occurrence uses the closing route. The return's source
has one enabled slot, even though the graph encoding preserves slot multiplicities. -/
theorem gridDrawing_existsUnique_hostReturn (F : Formula n) :
    ∃! i : Fin (directedGraph F).edges.length,
      (gridDrawing F).routes.getD i.val [] = hostReturn F := by
  obtain ⟨i, source, unique⟩ := List.existsUnique_fin_of_countP_eq_one
    (directedGraph_count_hostReturn F)
  have label : (directedGraph F).edges[i.val].1 = hostReturnSource F := beq_iff_eq.mp source
  have kind := (gridDrawing_route F i.isLt).2.2.2.2
  rw [label] at kind
  have route := kind.eq_hostReturn_of_source
  refine ⟨i, route, fun j hj => unique j (beq_iff_eq.mpr ?_)⟩
  obtain ⟨hi, _⟩ := directedGraph_endpoints_declared F (List.getElem_mem i.isLt)
  obtain ⟨hj', _⟩ := directedGraph_endpoints_declared F (List.getElem_mem j.isLt)
  have headI := (gridDrawing_endpoints F i.isLt).1
  have headJ := (gridDrawing_endpoints F j.isLt).1
  rw [route] at headI
  rw [hj] at headJ
  have same := gridDrawing_position_inj F hj' hi (Option.some.inj (headJ.symm.trans headI))
  exact same.trans label

/-- A planar drawing follows from endpoint contacts for distinct listed routes other
than the closing route. The closing-route case and vertex avoidance follow from the
concrete layout and the existence of an outgoing edge at each vertex. -/
theorem gridDrawing_planar_of_routeContacts (F : Formula n)
    (routeContacts : ∀ i < (directedGraph F).edges.length,
      ∀ j < (directedGraph F).edges.length, i ≠ j →
      let r := (gridDrawing F).routes.getD i []
      let s := (gridDrawing F).routes.getD j []
      r ≠ hostReturn F → s ≠ hostReturn F → ∀ p ∈ support r, p ∈ support s → ∃ a : Point,
        p = realPoint a ∧ (r.head? = some a ∨ r.getLast? = some a) ∧
          (s.head? = some a ∨ s.getLast? = some a)) :
    (directedGraph F).IsPlanarOrthogonalDrawing (gridDrawing F) := by
  let G := directedGraph F
  let d := gridDrawing F
  obtain ⟨closing, _, unique⟩ := gridDrawing_existsUnique_hostReturn F
  have endpoint {i : ℕ} (hi : i < G.edges.length) {a : Point}
      (atEnd : let r := d.routes.getD i []; r.head? = some a ∨ r.getLast? = some a) :
      ∃ v ∈ G.vertices, (v = G.edges[i].1 ∨ v = G.edges[i].2) ∧
        G.drawingPosition d v = a := by
    obtain ⟨hu, hv⟩ := directedGraph_endpoints_declared F (List.getElem_mem hi)
    obtain ⟨start, finish⟩ := gridDrawing_endpoints F hi
    rcases atEnd with start' | finish'
    · exact ⟨_, hu, Or.inl rfl, Option.some.inj (start.symm.trans start')⟩
    · exact ⟨_, hv, Or.inr rfl, Option.some.inj (finish.symm.trans finish')⟩
  have contacts (i : ℕ) (hi : i < G.edges.length) (j : ℕ) (hj : j < G.edges.length)
      (ne : i ≠ j) (p : ℝ × ℝ) (hp : p ∈ support (d.routes.getD i []))
      (hq : p ∈ support (d.routes.getD j [])) :
      ∃ v ∈ G.vertices, (v = G.edges[i].1 ∨ v = G.edges[i].2) ∧
        (v = G.edges[j].1 ∨ v = G.edges[j].2) ∧ p = realPoint (G.drawingPosition d v) := by
    let r := d.routes.getD i []
    let s := d.routes.getD j []
    have atEnds : ∃ a : Point, p = realPoint a ∧ (r.head? = some a ∨ r.getLast? = some a) ∧
        (s.head? = some a ∨ s.getLast? = some a) := by
      change p ∈ support r at hp
      change p ∈ support s at hq
      by_cases first : r = hostReturn F
      · have other : s ≠ hostReturn F := fun second =>
          ne (congrArg Fin.val ((unique ⟨i, hi⟩ first).trans (unique ⟨j, hj⟩ second).symm))
        have kind := (gridDrawing_route F hj).2.2.2.2
        obtain ⟨a, point, hs, hr⟩ := kind.hostReturn_contact other (first ▸ hp) hq
        exact ⟨a, point, first ▸ hr, hs⟩
      · by_cases second : s = hostReturn F
        · have kind := (gridDrawing_route F hi).2.2.2.2
          obtain ⟨a, point, hr, hs⟩ := kind.hostReturn_contact first (second ▸ hq) hp
          exact ⟨a, point, hr, second ▸ hs⟩
        · exact routeContacts i hi j hj ne first second p hp hq
    obtain ⟨a, rfl, hr, hs⟩ := atEnds
    obtain ⟨u, hu, ends, atA⟩ := endpoint hi hr
    obtain ⟨v, hv, ends', atA'⟩ := endpoint hj hs
    have same := gridDrawing_position_inj F hu hv (atA.trans atA'.symm)
    exact ⟨u, hu, ends, same ▸ ends', congrArg realPoint atA.symm⟩
  refine ⟨(gridDrawing_counts F).1, (gridDrawing_counts F).2, ?_, ?_,
    fun _ he => directedGraph_endpoints_declared F he, fun _ he => directedGraph_loopless F he,
    fun _ hi => Or.inl (gridDrawing_endpoints F hi),
    fun _ hi => (gridDrawing_route F hi).1, fun _ hi => (gridDrawing_route F hi).2.1, ?_, contacts⟩
  · rw [directedGraph_vertices, List.map_coe_finRange_eq_range]
    exact List.nodup_range
  · rw [gridDrawing_positions]
    exact gridVertexPositions_nodup F
  · intro i hi v hv hp
    obtain ⟨e, he, outgoing⟩ := directedGraph_has_outgoing F hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    by_cases eq : i = j
    · subst j
      exact Or.inl outgoing.symm
    · have head : (d.routes.getD j []).head? = some (G.drawingPosition d v) :=
        (gridDrawing_endpoints F hj).1.trans (by rw [outgoing])
      have hq : realPoint (G.drawingPosition d v) ∈ support (d.routes.getD j []) :=
        Or.inl ⟨_, List.mem_of_mem_head? head, rfl⟩
      obtain ⟨w, hw, ends, _, same⟩ := contacts i hi j hj eq _ hp hq
      exact (gridDrawing_position_inj F hv hw (realPoint_injective same)) ▸ ends

end Cslib.Complexity.Plesnik.Layout
