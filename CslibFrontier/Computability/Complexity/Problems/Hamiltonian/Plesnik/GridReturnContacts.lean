/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridRoutes
import CslibFrontier.Foundations.Data.List.Range
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.List.GetD

/-!
# Contacts with the Plesník closing route

On the clause side of the layout the return can only meet a route at the entrance
of the first clause. This includes a first-column bypass through its tile stub.
Routes leaving a relay or a column tile lie away from the return, including the
final relay's connector to the variable stations.

## Main results

* `ClauseSourceRoute.hostReturn_contact`: a contact with the closing route is its
  final point and an endpoint of the clause route.
* `RelaySourceRoute.disjoint_hostReturn` and `ColumnTileSourceRoute.disjoint_hostReturn`:
  relay and column tile routes are disjoint from the closing route.
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

open Orthogonal
open Graph.OrthogonalDrawing (sourceRoute sourceRoute_reverse_spec)

variable {n : ℕ}

private theorem hostReturn_clause_leg (F : Formula n) (hF : F.isEmpty = false) {p : ℝ × ℝ}
    (hp : p ∈ support (hostReturn F)) (west : -6 < p.1) (low : -2 < p.2)
    (high : p.2 ≤ 60 * (F.length : ℝ)) :
    p.1 = -1 ∧ p.2 ≤ 8 := by
  have top : p.2 < ((variableRailPoint F (2 * n + 1) true).2 : ℝ) := by
    rw [variableRailPoint_last_height]
    cast_linarith only [high]
  simpa only [hF, Bool.false_eq_true, ite_false] using
    hostReturn_contact_below_last F hp west low top

private theorem placedClause_zero_entry :
    ThreeOr.capGraph.drawingPosition (placedClause 0) 0 = (-1, 8) := by
  have vertex : 0 ∈ ThreeOr.capGraph.vertices := by simp [ThreeOr.capGraph_vertices]
  have base : ThreeOr.capGraph.drawingPosition ThreeOr.capDrawing 0 = (4, 8) := by
    rw [Graph.drawingPosition, ThreeOr.capGraph_vertices,
      List.idxOf_range_of_lt (by decide : 0 < 24), List.getD_eq_getElem?_getD,
      ThreeOr.capDrawing_entry, Option.getD_some]
  rw [placedClause, ThreeOr.capDrawing_planar.1.drawingPosition_translate _ vertex, base]
  decide

private theorem capRoute_hostReturn_contact (F : Formula n) (hF : F.isEmpty = false)
    (c : Fin F.length) (i : Fin ThreeOr.capGraph.edges.length) {p : ℝ × ℝ}
    (hp : p ∈ support (hostReturn F))
    (hq : p ∈ support (sourceRoute ThreeOr.capGraph (placedClause c.val) i.val).reverse) :
    let r := (sourceRoute ThreeOr.capGraph (placedClause c.val) i.val).reverse
    p = realPoint (-1, 8) ∧ (r.head? = some (-1, 8) ∨ r.getLast? = some (-1, 8)) := by
  have planar := placedClause_planar c.val
  obtain ⟨_, ⟨start, finish⟩, trace⟩ := sourceRoute_reverse_spec planar i.isLt
  rw [trace] at hq
  have hi : i.val < (placedClause c.val).routes.length := planar.edgeCount.symm ▸ i.isLt
  have ⟨⟨xl, _⟩, yl, yu⟩ := placedClause_band c.val (List.getElem_mem hi)
    (List.getD_eq_getElem _ _ hi ▸ hq)
  obtain ⟨hx, hy⟩ := hostReturn_clause_leg F hF hp (by linarith)
    (by cast_linarith only [yl]) (by cast_linarith only [yu, c.isLt])
  have zero : c.val = 0 := by
    by_contra ne
    cast_linarith only [yl, hy, Nat.pos_of_ne_zero ne]
  have atEntry : p = realPoint (-1, 8) := by
    apply Prod.ext
    · simpa [realPoint] using hx
    · simp only [realPoint, Int.cast_ofNat]
      cast_linarith only [yl, hy]
  have entry : ThreeOr.capGraph.drawingPosition (placedClause c.val) 0 = (-1, 8) := by
    rw [zero]
    exact placedClause_zero_entry
  have hit : realPoint (ThreeOr.capGraph.drawingPosition (placedClause c.val) 0) ∈
      support ((placedClause c.val).routes.getD i.val []) := by
    rwa [entry, ← atEntry]
  have incident := planar.avoidsVertices i.val i.isLt 0 (by simp [ThreeOr.capGraph_vertices]) hit
  refine ⟨atEntry, incident.imp ?_ ?_⟩
  · intro e
    rwa [← e, entry] at start
  · intro e
    rwa [← e, entry] at finish

private theorem hostReturn_disjoint_tile (F : Formula n) (hF : F.isEmpty = false)
    {d : Graph.OrthogonalDrawing} {w h : ℕ} (fit : Graph.drawingFits d w h)
    (height : h ≤ 60 * F.length + 40 * n) {r : Route} (hr : r ∈ d.routes) :
    Disjoint (support (hostReturn F)) (support r) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨xl, _, yl, yu⟩ := support_bounds_of_points (fit.2 r hr) hq
  exact hostReturn_outside F hp hF (by exact_mod_cast xl)
    (by cast_linarith only [yl]) (by cast_linarith only [yu, height])

private theorem hostReturn_disjoint_tileArc (F : Formula n) (hF : F.isEmpty = false)
    {V : Type} {tile : PlacedPatch V} {w h : ℕ} (fit : Graph.drawingFits tile.drawing w h)
    (height : h ≤ 60 * F.length + 40 * n) {u v : ℕ} (arc : tile.Arc u v) :
    Disjoint (support (hostReturn F)) (support arc.route) := by
  obtain ⟨s, hs, trace⟩ := arc.supporting_route
  rw [trace]
  exact hostReturn_disjoint_tile F hF fit height hs

private theorem clauseArm_hostReturn_contact (F : Formula n) (hF : F.isEmpty = false)
    (c : Fin F.length) (literal : Fin 3) {p : ℝ × ℝ}
    (hp : p ∈ support (hostReturn F)) (hq : p ∈ support (clauseArm c.val literal false)) :
    p = realPoint (-1, 8) ∧ (clauseArm c.val literal false).head? = some (-1, 8) := by
  obtain ⟨height, west, _⟩ := clauseArm_support hq
  have low : 8 ≤ laneHeight (3 * c.val + literal.val) false := by simp [laneHeight]
  have high := laneHeight_lt_of_lt (show 3 * c.val + literal.val < 3 * F.length by omega) false
  obtain ⟨hx, hlow⟩ := hostReturn_clause_leg F hF hp (by linarith)
    (by cast_linarith only [height, low]) (by cast_linarith only [height, high])
  have hy : p.2 = 8 := by cast_linarith only [height, low, hlow]
  have port : (laneHeight (3 * c.val + literal.val) false : ℤ) = 8 := by
    exact_mod_cast (height.symm.trans hy)
  refine ⟨Prod.ext (by simpa [realPoint] using hx) (by simpa [realPoint] using hy), ?_⟩
  simp [clauseArm, port]

/-- The closing route meets a clause route only at the closing route's final point,
which must be an endpoint of that clause route. -/
theorem ClauseSourceRoute.hostReturn_contact {F : Formula n} {c : Fin F.length} {u : Fin 24}
    {r : Route} (kind : ClauseSourceRoute F c u r) {p : ℝ × ℝ}
    (hp : p ∈ support (hostReturn F)) (hq : p ∈ support r) :
    (hostReturn F).getLast? = some (-1, 8) ∧ p = realPoint (-1, 8) ∧
      (r.head? = some (-1, 8) ∨ r.getLast? = some (-1, 8)) := by
  have hF : F.isEmpty = false := by
    cases F with
    | nil => exact (Nat.not_lt_zero _ c.isLt).elim
    | cons => rfl
  refine ⟨by simpa only [hF, Bool.false_eq_true, ite_false] using (hostReturn_endpoints F).2, ?_⟩
  cases kind with
  | cap _ i _ => exact capRoute_hostReturn_contact F hF c i hp hq
  | bridge next =>
    obtain ⟨hx, hy, ht⟩ := clauseBridge_support hq
    have entry := hostReturn_clause_leg F hF hp (by linarith)
      (by cast_linarith only [hy]) (by cast_linarith only [ht, next])
    exfalso
    cast_linarith only [entry.2, hy]
  | turn last =>
    obtain ⟨_, ⟨xl, _⟩, yl, yu⟩ := clauseTurn_support hq
    have entry := hostReturn_clause_leg F hF hp (by linarith)
      (by cast_linarith only [yl]) (by cast_linarith only [yu, last])
    exfalso
    cast_linarith only [entry.2, yl]
  | arm literal j _ i _ _ port _ trace =>
    rw [trace] at hq
    rcases hq with arm | stub
    · obtain ⟨point, start⟩ := clauseArm_hostReturn_contact F hF c literal hp arm
      refine ⟨point, Or.inl ?_⟩
      simpa only [clauseArm, List.cons_append, List.head?_cons] using start
    · have sep := hostReturn_disjoint_tileArc F hF (placedTile_fits F j i) (by omega)
        ((columnPatch F j i).entryArc port)
      exact (Set.disjoint_left.mp sep hp stub).elim

private theorem hostReturn_disjoint_relayArm (F : Formula n) (hF : F.isEmpty = false)
    (j lane : ℕ) (bound : lane < 3 * F.length) (upper east : Bool) :
    Disjoint (support (hostReturn F)) (support (relayArm j lane upper east)) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨xl, _, hy⟩ := relayArm_bounds hq
  have hx : 0 ≤ p.1 := by
    cases east <;> simp only [Bool.false_eq_true, ite_false, ite_true] at xl <;>
      cast_linarith only [xl]
  exact hostReturn_outside F hp hF hx (by cast_linarith only [hy])
    (by cast_linarith only [hy, laneHeight_lt_of_lt bound upper])

private theorem hostReturn_disjoint_relayBridge (F : Formula n) (hF : F.isEmpty = false)
    (j lane : ℕ) (bound : lane + 1 < 3 * F.length) :
    Disjoint (support (hostReturn F)) (support (relayBridge j lane)) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨hx, yl, yu⟩ := relayBridge_bounds hq
  exact hostReturn_outside F hp hF (by cast_linarith only [hx])
    (by cast_linarith only [yl]) (by cast_linarith only [yu, laneHeight_lt_of_lt bound false])

private theorem hostReturn_disjoint_relayTurn (F : Formula n) (hF : F.isEmpty = false)
    (j : ℕ) (down : Bool) (lanes : 0 < 3 * F.length) :
    Disjoint (support (hostReturn F)) (support (relayTurn j (3 * F.length) down)) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨⟨xl, _⟩, hy⟩ := relayTurn_bounds lanes hq
  refine hostReturn_outside F hp hF (by cast_linarith only [xl]) ?_ ?_
  · split_ifs at hy <;> cast_linarith only [hy.1, lanes]
  · split_ifs at hy <;> cast_linarith only [hy.2]

/-- The closing route is disjoint from each route leaving a relay. -/
theorem RelaySourceRoute.disjoint_hostReturn {F : Formula n}
    {station : Fin (relayNames F).length} {exit : Bool} {r : Route}
    (kind : RelaySourceRoute F station exit r) : Disjoint (support (hostReturn F)) (support r) := by
  have hF : F.isEmpty = false := by
    cases F with
    | nil =>
      have positive := station.isLt
      simp [relay_count] at positive
    | cons => rfl
  cases kind with
  | columnArm j k east _ i lane port _ trace =>
    rw [trace, Set.disjoint_union_right]
    exact ⟨hostReturn_disjoint_relayArm F hF k.val _ (columnLane_lt F j i lane) _ !east,
      hostReturn_disjoint_tileArc F hF (placedTile_fits F j i) (by omega)
        ((columnPatch F j i).entryArc port)⟩
  | fan lane _ =>
    have trace := (fanRelayLinkRoute_draws_arc F lane false).2.2.1
    simp only [Bool.false_eq_true, ite_false, Bool.not_false] at trace
    rw [trace, Set.disjoint_union_right]
    exact ⟨hostReturn_disjoint_fanRoute F lane true,
      hostReturn_disjoint_tileArc F hF (placedFanTile_fits F lane) le_rfl
        ((fanPatch F lane).entryArc (fanRelayPort F lane))⟩
  | bridge j lane near _ =>
    split_ifs <;> simpa only [support_reverse] using
      hostReturn_disjoint_relayBridge F hF j.val lane near
  | turn j next _ =>
    have hj : j.val + 1 < 2 * (3 * F.length) + 1 := (columns_eq F) ▸ next
    exact hostReturn_disjoint_relayTurn F hF j.val (j.val % 2 == 0) (by omega)
  | toStations _ => exact hostReturn_disjoint_relayToStations F hF

private theorem hostReturn_disjoint_upper_clauseArm (F : Formula n) (hF : F.isEmpty = false)
    (c : Fin F.length) (literal : Fin 3) :
    Disjoint (support (hostReturn F)) (support (clauseArm c.val literal true)) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨hy, xl, _⟩ := clauseArm_support hq
  have low : 8 < laneHeight (3 * c.val + literal.val) true := by simp [laneHeight]
  have high := laneHeight_lt_of_lt (show 3 * c.val + literal.val < 3 * F.length by omega) true
  have entry := hostReturn_clause_leg F hF hp (by linarith)
    (by cast_linarith only [hy, low]) (by cast_linarith only [hy, high])
  cast_linarith only [entry.2, hy, low]

/-- The closing route is disjoint from each route leaving a relay-column tile. -/
theorem ColumnTileSourceRoute.disjoint_hostReturn {F : Formula n}
    {j : Fin (columns F)} {i : Fin (column F j).length}
    {u : Fin (Numbering.added (columnPatch F j i).instruction)} {r : Route}
    (kind : ColumnTileSourceRoute F j i u r) : Disjoint (support (hostReturn F)) (support r) := by
  have hF : F.isEmpty = false := by
    have nonempty := columnLane_end_le F j i
    have used := ((column F j)[i.val]).before_length_pos
    cases F with
    | nil =>
      change _ ≤ 0 at nonempty
      omega
    | cons => rfl
  have stub {a b : ℕ} (arc : (columnPatch F j i).Arc a b) :
      Disjoint (support (hostReturn F)) (support arc.route) :=
    hostReturn_disjoint_tileArc F hF (placedTile_fits F j i) (by omega) arc
  cases kind with
  | internal _ _ arc => exact stub arc
  | clause port _ c literal _ _ _ trace =>
    rw [trace, Set.disjoint_union_right]
    exact ⟨hostReturn_disjoint_upper_clauseArm F hF c literal,
      stub ((columnPatch F j i).exitArc port)⟩
  | relay port lane k east _ _ trace =>
    rw [trace, Set.disjoint_union_right]
    exact ⟨hostReturn_disjoint_relayArm F hF k.val _ (columnLane_lt F j i lane) _ !east,
      stub ((columnPatch F j i).exitArc port)⟩

end Cslib.Complexity.Plesnik.Layout
