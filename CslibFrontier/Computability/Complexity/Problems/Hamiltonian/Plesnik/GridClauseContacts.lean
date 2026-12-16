/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridRoutes
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridReturnContacts
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.List.GetD

/-!
# Contacts with the Plesník clause connectors

A bridge follows the cap wall from one clause's exit to the next clause's entry.
It can meet other routes only at these two ports. The final clause's turn meets
other routes only at the cap exit or first relay entry.

## Main results

* `GridSourceRoute.clauseBridge_contact`: any intersection with a different
  classified route is a shared endpoint.
* `GridSourceRoute.clauseTurn_contact`: the turn into the relay array has the same
  endpoint-contact property.
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

open Orthogonal
open Graph.OrthogonalDrawing (sourceRoute sourceRoute_reverse_spec)

variable {n : ℕ}

private theorem clauseBridge_disjoint_east (a : ℕ) {r : Route}
    (east : ∀ p ∈ support r, 0 ≤ p.1) : Disjoint (support (clauseBridge a)) (support r) :=
  Set.disjoint_left.mpr fun p hp hq => by linarith [(clauseBridge_support hp).1, east p hq]

private theorem clauseBridge_disjoint_bounded (a : ℕ) {r : Route} {w h : ℕ}
    (bounds : ∀ p ∈ r, 0 ≤ p.1 ∧ p.1 ≤ w ∧ 0 ≤ p.2 ∧ p.2 ≤ h) :
    Disjoint (support (clauseBridge a)) (support r) :=
  clauseBridge_disjoint_east a fun _ hp => by
    exact_mod_cast (support_bounds_of_points bounds hp).1

private theorem clauseBridge_disjoint_tileArc (a : ℕ) {V : Type} {tile : PlacedPatch V}
    {w h u v : ℕ} (fit : Graph.drawingFits tile.drawing w h) (arc : tile.Arc u v) :
    Disjoint (support (clauseBridge a)) (support arc.route) :=
  arc.disjoint_of_supporting_routes fun s hs => clauseBridge_disjoint_bounded a (fit.2 s hs)

private theorem clauseBridge_disjoint_relayArm (a j lane : ℕ) (upper east : Bool) :
    Disjoint (support (clauseBridge a)) (support (relayArm j lane upper east)) :=
  clauseBridge_disjoint_east a fun _ hp => by
    have xl := (relayArm_bounds hp).1
    cases east <;> simp only [ite_true, Bool.false_eq_true, ite_false] at xl <;>
      cast_linarith only [xl]

private theorem clauseBridge_disjoint_fanRelayLink (F : Formula n) (a : ℕ)
    (lane : Fin (grouped F).length) (exit : Bool) :
    Disjoint (support (clauseBridge a)) (support (fanRelayLinkRoute F lane exit)) := by
  rw [(fanRelayLinkRoute_draws_arc F lane exit).2.2.1, Set.disjoint_union_right]
  refine ⟨clauseBridge_disjoint_bounded a (fun _ => fanRoute_fits F lane (!exit)), ?_⟩
  cases exit
  · exact clauseBridge_disjoint_tileArc a (placedFanTile_fits F lane)
      ((fanPatch F lane).entryArc (fanRelayPort F lane))
  · exact clauseBridge_disjoint_tileArc a (placedFanTile_fits F lane)
      ((fanPatch F lane).exitArc (fanRelayPort F lane))

private theorem clauseBridge_relaySource_disjoint {F : Formula n} (a : ℕ)
    {station : Fin (relayNames F).length} {exit : Bool} {r : Route}
    (kind : RelaySourceRoute F station exit r) :
    Disjoint (support (clauseBridge a)) (support r) := by
  cases kind with
  | columnArm j k east _ i lane port _ trace =>
    rw [trace, Set.disjoint_union_right]
    exact ⟨clauseBridge_disjoint_relayArm a k.val _ _ (!east),
      clauseBridge_disjoint_tileArc a (placedTile_fits F j i) ((columnPatch F j i).entryArc port)⟩
  | fan lane _ => exact clauseBridge_disjoint_fanRelayLink F a lane false
  | bridge j lane _ _ =>
    have apart : Disjoint (support (clauseBridge a)) (support (relayBridge j.val lane)) :=
      clauseBridge_disjoint_east a fun _ hp => by cast_linarith only [(relayBridge_bounds hp).1]
    split_ifs <;> simpa only [support_reverse] using apart
  | turn j next _ =>
    have pos : 0 < 3 * F.length := by
      have h := next.trans_le (columns_eq F).le
      omega
    exact clauseBridge_disjoint_east a fun _ hp => by
      cast_linarith only [(relayTurn_bounds pos hp).1.1]
  | toStations _ =>
    refine clauseBridge_disjoint_east a fun _ hp => ?_
    have xl := (support_bounds_of_points (fun _ => relayToStations_point_bounds F) hp).1
    simp only [relayPoint] at xl
    cast_linarith only [xl]

private theorem clauseBridge_fanSource_disjoint {F : Formula n} (a : ℕ)
    {lane : Fin (grouped F).length} {u : Fin (Numbering.added (fanPatch F lane).instruction)}
    {r : Route} (kind : FanTileSourceRoute F lane u r) :
    Disjoint (support (clauseBridge a)) (support r) := by
  cases kind with
  | internal _ _ arc =>
    exact clauseBridge_disjoint_tileArc a (placedFanTile_fits F lane) arc
  | relay => exact clauseBridge_disjoint_fanRelayLink F a lane true
  | next b _ _ =>
    exact clauseBridge_disjoint_bounded a (fun _ => fanTileLinkRoute_point_bounds F lane b)
  | station _ =>
    exact clauseBridge_disjoint_bounded a (fun _ => stationFanLinkRoute_point_bounds F lane true)

private theorem clauseBridge_stationSource_disjoint {F : Formula n} (a : Fin F.length)
    (next : a.val + 1 < F.length) {v : Fin (n + 1)} {positive exit : Bool} {r : Route}
    (kind : SignedVariableSourceRoute F v positive exit r) :
    Disjoint (support (clauseBridge a.val)) (support r) := by
  cases kind with
  | complement =>
    exact clauseBridge_disjoint_bounded a.val (complementStationRoute_valid F v positive false).2.2
  | fan lane _ _ =>
    exact clauseBridge_disjoint_bounded a.val
      (fun _ => stationFanLinkRoute_point_bounds F lane false)
  | rail _ =>
    exact clauseBridge_disjoint_bounded a.val (fun _ => emptyStationRoute_point_bounds F
      ⟨2 * v.val + (!positive).toNat, by have := v.isLt; cases positive <;> simp <;> omega⟩)
  | bridge after =>
    have rank : 2 * v.val + (!positive).toNat < 2 * n + 1 := by
      cases positive
      · simpa using after
      · simpa using Nat.le_of_lt_succ v.isLt
    exact clauseBridge_disjoint_bounded a.val (fun _ => variableBridge_point_bounds F ⟨_, rank⟩)
  | returnArc _ _ =>
    refine Set.disjoint_left.mpr fun p hp hq => ?_
    obtain ⟨_, point, _⟩ :=
      (ClauseSourceRoute.bridge (F := F) (c := a) next).hostReturn_contact hq hp
    have low := (clauseBridge_support hp).2.1
    rw [point] at low
    norm_num [realPoint] at low
    linarith [Nat.cast_nonneg (α := ℝ) a.val]

private abbrev ConnectorContact (t r : Route) (p : ℝ × ℝ) : Prop :=
  ∃ q : Point, p = realPoint q ∧ (r.head? = some q ∨ r.getLast? = some q) ∧
    (t.head? = some q ∨ t.getLast? = some q)

private theorem capRoute_supporting_route (c : ℕ) (i : Fin ThreeOr.capGraph.edges.length) :
    ∃ r ∈ (placedClause c).routes,
      support (sourceRoute ThreeOr.capGraph (placedClause c) i.val).reverse = support r := by
  have planar := placedClause_planar c
  have hi : i.val < (placedClause c).routes.length := planar.edgeCount.symm ▸ i.isLt
  exact ⟨_, List.getElem_mem hi, (sourceRoute_reverse_spec planar i.isLt).2.2.trans
    (congrArg support (List.getD_eq_getElem _ _ hi))⟩

private theorem clauseBridge_capRoute_contact (a c : ℕ) (i : Fin ThreeOr.capGraph.edges.length)
    {p : ℝ × ℝ} (hp : p ∈ support (clauseBridge a))
    (hq : p ∈ support (sourceRoute ThreeOr.capGraph (placedClause c) i.val).reverse) :
    ConnectorContact (clauseBridge a)
      (sourceRoute ThreeOr.capGraph (placedClause c) i.val).reverse p := by
  obtain ⟨q, listed, trace⟩ := capRoute_supporting_route c i
  rcases clauseBridge_cap_contact listed hp (trace ▸ hq) with
    ⟨hc, eq⟩ | ⟨hc, eq⟩
  · subst c
    exact ⟨_, eq, capRoute_contact_at_terminal a i true (eq ▸ hq), Or.inl rfl⟩
  · subst c
    exact ⟨_, eq, capRoute_contact_at_terminal (a + 1) i false (eq ▸ hq), Or.inr rfl⟩

private theorem clauseBridge_clauseSource_contact {F : Formula n} (a : Fin F.length)
    (next : a.val + 1 < F.length) {c : Fin F.length} {u : Fin 24} {r : Route}
    (kind : ClauseSourceRoute F c u r) (distinct : r ≠ clauseBridge a.val)
    {p : ℝ × ℝ} (hp : p ∈ support (clauseBridge a.val)) (hq : p ∈ support r) :
    ConnectorContact (clauseBridge a.val) r p := by
  cases kind with
  | cap _ i _ => exact clauseBridge_capRoute_contact a.val c.val i hp hq
  | bridge _ =>
    have ne : a.val ≠ c.val := fun eq => distinct (congrArg clauseBridge eq.symm)
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact (Set.disjoint_left.mp (clauseBridge_disjoint lt) hp hq).elim
    · exact (Set.disjoint_left.mp (clauseBridge_disjoint gt) hq hp).elim
  | turn last =>
    have below : a.val < c.val := by omega
    exact (Set.disjoint_left.mp (clauseBridge_disjoint_turn below) hp hq).elim
  | arm literal j _ i _ _ port _ trace =>
    rw [trace] at hq
    rcases hq with arm | stub
    · obtain ⟨⟨_, _, bad⟩ | ⟨hc, row, _⟩, point⟩ := clauseBridge_arm_contact hp arm
      · cases bad
      · have atEntry : p = realPoint (-1, laneHeight (3 * (a.val + 1)) false) := by
          simpa only [hc, row, Nat.add_zero] using point
        exact ⟨_, atEntry, Or.inl (by simp [clauseArm, hc, row]), Or.inr rfl⟩
    · exact (Set.disjoint_left.mp (clauseBridge_disjoint_tileArc a.val (placedTile_fits F j i)
        ((columnPatch F j i).entryArc port)) hp stub).elim

private theorem clauseBridge_columnSource_contact {F : Formula n} (a : ℕ)
    {j : Fin (columns F)} {i : Fin (column F j).length}
    {u : Fin (Numbering.added (columnPatch F j i).instruction)} {r : Route}
    (kind : ColumnTileSourceRoute F j i u r)
    {p : ℝ × ℝ} (hp : p ∈ support (clauseBridge a)) (hq : p ∈ support r) :
    ConnectorContact (clauseBridge a) r p := by
  have tile := placedTile_fits F j i
  cases kind with
  | internal _ _ arc =>
    exact (Set.disjoint_left.mp (clauseBridge_disjoint_tileArc a tile arc) hp hq).elim
  | clause port _ c literal _ _ _ trace =>
    rw [trace] at hq
    rcases hq with arm | stub
    · obtain ⟨⟨hc, row, _⟩ | ⟨_, _, bad⟩, point⟩ := clauseBridge_arm_contact hp arm
      · have atExit : p = realPoint (-1, laneHeight (3 * a + 2) true) := by
          simpa only [hc, row] using point
        exact ⟨_, atExit, Or.inr (by simp [clauseArm, List.getLast?_append, hc, row]), Or.inl rfl⟩
      · cases bad
    · exact (Set.disjoint_left.mp (clauseBridge_disjoint_tileArc a tile
        ((columnPatch F j i).exitArc port)) hp stub).elim
  | relay port lane k east _ _ trace =>
    rw [trace] at hq
    exact (hq.elim (Set.disjoint_left.mp (clauseBridge_disjoint_relayArm a k.val _ _ (!east)) hp)
      (Set.disjoint_left.mp (clauseBridge_disjoint_tileArc a tile
        ((columnPatch F j i).exitArc port)) hp)).elim

/-- The inter-clause bridge can meet another classified route only at a shared endpoint. -/
theorem GridSourceRoute.clauseBridge_contact {F : Formula n} (a : Fin F.length)
    (next : a.val + 1 < F.length) {u : ℕ} {r : Route}
    (kind : GridSourceRoute F u r) (distinct : r ≠ clauseBridge a.val)
    {p : ℝ × ℝ} (hp : p ∈ support (clauseBridge a.val)) (hq : p ∈ support r) :
    ∃ q : Point, p = realPoint q ∧ (r.head? = some q ∨ r.getLast? = some q) ∧
      ((clauseBridge a.val).head? = some q ∨ (clauseBridge a.val).getLast? = some q) := by
  cases kind with
  | clause _ _ route => exact clauseBridge_clauseSource_contact a next route distinct hp hq
  | relay _ _ route =>
    exact (Set.disjoint_left.mp (clauseBridge_relaySource_disjoint a.val route) hp hq).elim
  | station _ _ _ route =>
    exact (Set.disjoint_left.mp (clauseBridge_stationSource_disjoint a next route) hp hq).elim
  | column _ _ _ _ _ _ route => exact clauseBridge_columnSource_contact a.val route hp hq
  | fan _ _ _ _ _ route =>
    exact (Set.disjoint_left.mp (clauseBridge_fanSource_disjoint a.val route) hp hq).elim
  | complement v _ _ _ _ route =>
    cases route with
    | internal _ _ arc =>
      exact (Set.disjoint_left.mp (clauseBridge_disjoint_tileArc a.val
        (variableComplement_fits F v) arc) hp hq).elim
    | station positive =>
      exact (Set.disjoint_left.mp (clauseBridge_disjoint_bounded a.val
        (complementStationRoute_valid F v positive true).2.2) hp hq).elim

-- The third upper arm and the next first lower arm meet opposite ends of a bridge.
private example :
    realPoint (-1, 51) ∈ support (clauseBridge 0) ∩ support (clauseArm 0 2 true) ∧
      realPoint (-1, 68) ∈ support (clauseBridge 0) ∩ support (clauseArm 1 0 false) :=
  ⟨⟨Or.inl ⟨_, List.mem_cons_self, rfl⟩, Or.inl ⟨_, List.mem_cons_self, rfl⟩⟩,
    ⟨Or.inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩,
      Or.inl ⟨_, List.mem_cons_self, rfl⟩⟩⟩

private theorem clauseTurn_disjoint_east (a : ℕ) {r : Route}
    (east : ∀ p ∈ support r, 46 < p.1) : Disjoint (support (clauseTurn a)) (support r) :=
  Set.disjoint_left.mpr fun p hp hq => (east p hq).not_ge (clauseTurn_support hp).2.1.2

private theorem clauseTurn_disjoint_columnArc (F : Formula n) (a : Fin F.length)
    (last : a.val + 1 = F.length) (j : Fin (columns F)) (i : Fin (column F j).length)
    {u v : ℕ} (arc : (columnPatch F j i).Arc u v) :
    Disjoint (support (clauseTurn a.val)) (support arc.route) :=
  arc.disjoint_of_supporting_routes fun _ hr => by
    have index : F.length - 1 = a.val := by omega
    simpa only [index] using clauseTurn_disjoint_tile F j i hr

private theorem clauseTurn_disjoint_fanArc (F : Formula n) (a : ℕ)
    (lane : Fin (grouped F).length) {u v : ℕ} (arc : (fanPatch F lane).Arc u v) :
    Disjoint (support (clauseTurn a)) (support arc.route) :=
  arc.disjoint_of_supporting_routes fun _ hr => clauseTurn_disjoint_east a fun _ hp => by
    have hx := (placedFanTile_support_bounds F lane hr hp).1.1
    linarith [Nat.cast_nonneg (α := ℝ) F.length]

private theorem clauseTurn_disjoint_complementArc (F : Formula n) (a : ℕ) (v : Fin (n + 1))
    {u w : ℕ} (arc : (complementPatch F v).Arc u w) :
    Disjoint (support (clauseTurn a)) (support arc.route) :=
  arc.disjoint_of_supporting_routes fun _ hr => clauseTurn_disjoint_east a fun _ hp => by
    have hx := (variableComplement_bounds F v hr hp).1.1
    rw [variableRailPoint_column] at hx
    push_cast at hx
    linarith [Nat.cast_nonneg (α := ℝ) F.length]

private theorem clauseTurn_disjoint_fanRelayLink (F : Formula n) (a : ℕ)
    (lane : Fin (grouped F).length) (exit : Bool) :
    Disjoint (support (clauseTurn a)) (support (fanRelayLinkRoute F lane exit)) := by
  rw [(fanRelayLinkRoute_draws_arc F lane exit).2.2.1, Set.disjoint_union_right]
  refine ⟨clauseTurn_disjoint_east a fun _ hp => ?_, ?_⟩
  · have hx := (fanRoute_relay_contact F lane (!exit) hp).1
    have positive := Nat.zero_lt_of_lt lane.isLt
    rw [grouped_length] at positive
    simp only [realPoint, relayPoint, lastCol_val, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, Int.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat] at hx
    cast_linarith only [hx, show 1 ≤ F.length by omega]
  · cases exit
    · exact clauseTurn_disjoint_fanArc F a lane ((fanPatch F lane).entryArc (fanRelayPort F lane))
    · exact clauseTurn_disjoint_fanArc F a lane ((fanPatch F lane).exitArc (fanRelayPort F lane))

private theorem clauseTurn_disjoint_railPair (F : Formula n) (a : ℕ) {x y : Point}
    (hx : x.1 = (288 * F.length + 92 : ℕ)) (hy : y.1 = (288 * F.length + 92 : ℕ)) :
    Disjoint (support (clauseTurn a)) (support [x, y]) :=
  clauseTurn_disjoint_east a fun _ hp => by
    rw [support_pair] at hp
    have h := (mem_segment_bounds hp).1
    rw [hx, hy, Set.uIcc_self, Set.mem_singleton_iff] at h
    push_cast at h
    linarith [Nat.cast_nonneg (α := ℝ) F.length]

private theorem clauseTurn_disjoint_stationFanLink (F : Formula n) (a : ℕ)
    (lane : Fin (grouped F).length) (exit : Bool) :
    Disjoint (support (clauseTurn a)) (support (stationFanLinkRoute F lane exit)) := by
  rw [stationFanLinkRoute_support, Set.disjoint_union_right, stationFanConnector_points]
  cases exit
  · exact ⟨clauseTurn_disjoint_railPair F a (variableRailPoint_column F _ _)
      (variableRailPoint_column F 0 false), clauseTurn_disjoint_fanArc F a lane
      (fanVariableEntryArc F lane)⟩
  · exact ⟨clauseTurn_disjoint_railPair F a (variableRailPoint_column F 0 false)
      (variableRailPoint_column F _ _), clauseTurn_disjoint_fanArc F a lane
      (fanVariableExitArc F lane)⟩

private theorem clauseTurn_fanSource_disjoint {F : Formula n} (a : ℕ)
    {lane : Fin (grouped F).length} {u : Fin (Numbering.added (fanPatch F lane).instruction)}
    {r : Route} (kind : FanTileSourceRoute F lane u r) :
    Disjoint (support (clauseTurn a)) (support r) := by
  cases kind with
  | internal _ _ arc => exact clauseTurn_disjoint_fanArc F a lane arc
  | relay => exact clauseTurn_disjoint_fanRelayLink F a lane true
  | next b _ _ =>
    rw [fanTileLinkRoute_support, Set.disjoint_union_right, Set.disjoint_union_right]
    exact ⟨⟨clauseTurn_disjoint_fanArc F a lane (fanVariableExitArc F lane),
      clauseTurn_disjoint_railPair F a (variableRailPoint_column F 0 false)
        (variableRailPoint_column F 0 false)⟩, clauseTurn_disjoint_fanArc F a b
      (fanVariableEntryArc F b)⟩
  | station _ => exact clauseTurn_disjoint_stationFanLink F a lane true

private theorem clauseTurn_startD (a : ℕ) :
    (clauseTurn a).headD (0, 0) = (-1, (laneHeight (3 * a + 2) true : ℤ)) :=
  congrArg (fun o => o.getD (0, 0)) (clauseTurn_endpoints a).1

private theorem clauseTurn_capRoute_contact (a c : ℕ) (i : Fin ThreeOr.capGraph.edges.length)
    {p : ℝ × ℝ} (hp : p ∈ support (clauseTurn a))
    (hq : p ∈ support (sourceRoute ThreeOr.capGraph (placedClause c) i.val).reverse) :
    ConnectorContact (clauseTurn a)
      (sourceRoute ThreeOr.capGraph (placedClause c) i.val).reverse p := by
  obtain ⟨q, listed, trace⟩ := capRoute_supporting_route c i
  obtain ⟨hc, eq⟩ := clauseTurn_cap_contact listed hp (trace ▸ hq)
  subst c
  have start := (clauseTurn_endpoints a).1
  rw [clauseTurn_startD] at eq
  exact ⟨_, eq, capRoute_contact_at_terminal a i true (eq ▸ hq), Or.inl start⟩

private theorem clauseTurn_clauseSource_contact {F : Formula n} (a : Fin F.length)
    (last : a.val + 1 = F.length) {c : Fin F.length} {u : Fin 24} {r : Route}
    (kind : ClauseSourceRoute F c u r) (distinct : r ≠ clauseTurn a.val)
    {p : ℝ × ℝ} (hp : p ∈ support (clauseTurn a.val)) (hq : p ∈ support r) :
    ConnectorContact (clauseTurn a.val) r p := by
  cases kind with
  | cap _ i _ => exact clauseTurn_capRoute_contact a.val c.val i hp hq
  | bridge next =>
    exact (Set.disjoint_left.mp (clauseBridge_disjoint_turn (show c.val < a.val by omega))
      hq hp).elim
  | turn final =>
    exact (distinct (congrArg clauseTurn (show c.val = a.val by omega))).elim
  | arm literal j _ i _ _ port _ trace =>
    rw [trace] at hq
    rcases hq with arm | stub
    · exact Bool.noConfusion (clauseTurn_clauseArm_contact hp arm).2.2.1
    · exact (Set.disjoint_left.mp (clauseTurn_disjoint_columnArc F a last j i
        ((columnPatch F j i).entryArc port)) hp stub).elim

private theorem clauseTurn_relayBridge_disjoint (F : Formula n) (a : Fin F.length)
    (last : a.val + 1 = F.length) (j lane : ℕ) (near : lane + 1 < 3 * F.length) :
    Disjoint (support (clauseTurn a.val)) (support (relayBridge j lane)) := by
  refine Set.disjoint_left.mpr fun _ hp hq => ?_
  have high := (relayBridge_bounds hq).2.2
  simp only [laneHeight, Bool.false_eq_true, ite_false, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at high
  cast_linarith only [Nat.succ_le_of_lt near, last, high, (clauseTurn_support hp).2.2.1]

private theorem clauseTurn_relayTurn_disjoint (F : Formula n) (a : Fin F.length) (j : ℕ) :
    Disjoint (support (clauseTurn a.val))
      (support (relayTurn j (3 * F.length) (j % 2 == 0))) := by
  have pos : 0 < 3 * F.length := by have h := a.isLt; omega
  refine Set.disjoint_left.mpr fun _ hp hq => ?_
  obtain ⟨hx, hy⟩ := relayTurn_bounds pos hq
  by_cases hj : j = 0
  · subst j
    have upper : _ ≤ (8 : ℝ) := hy.2
    linarith [(clauseTurn_support hp).2.2.1, Nat.cast_nonneg (α := ℝ) a.val]
  · cast_linarith only [hx.1, (clauseTurn_support hp).2.1.2, Nat.pos_of_ne_zero hj]

private theorem clauseTurn_relaySource_contact {F : Formula n} (a : Fin F.length)
    (last : a.val + 1 = F.length) {station : Fin (relayNames F).length} {exit : Bool} {r : Route}
    (kind : RelaySourceRoute F station exit r) {p : ℝ × ℝ}
    (hp : p ∈ support (clauseTurn a.val)) (hq : p ∈ support r) :
    ConnectorContact (clauseTurn a.val) r p := by
  cases kind with
  | columnArm j k east _ i lane port _ trace =>
    rw [trace] at hq
    rcases hq with arm | stub
    · obtain ⟨col, row, _, point⟩ := clauseTurn_relayArm_contact hp arm
      have finish := (clauseTurn_endpoints a.val).2
      have endPoint : (clauseTurn a.val).getLastD (0, 0) = relayPoint 0 (3 * a.val + 2) true := by
        simp only [List.getLastD_eq_getLast?, finish, Option.getD_some]
      rw [endPoint] at point
      exact ⟨_, point, Or.inl (by simp [relayArm, col, row]), Or.inr finish⟩
    · exact (Set.disjoint_left.mp (clauseTurn_disjoint_columnArc F a last j i
        ((columnPatch F j i).entryArc port)) hp stub).elim
  | fan lane _ =>
    exact (Set.disjoint_left.mp (clauseTurn_disjoint_fanRelayLink F a.val lane false) hp hq).elim
  | bridge j lane near _ =>
    have sep := clauseTurn_relayBridge_disjoint F a last j.val lane near
    let bridge := relayBridge j.val lane
    have apart : Disjoint (support (clauseTurn a.val))
        (support (if j.val % 2 = 0 then bridge.reverse else bridge)) := by
      split_ifs <;> simpa only [support_reverse] using sep
    exact (Set.disjoint_left.mp apart hp hq).elim
  | turn j _ _ => exact (Set.disjoint_left.mp (clauseTurn_relayTurn_disjoint F a j.val) hp hq).elim
  | toStations _ =>
    have apart := relayToStations_disjoint_of_west F (Nat.zero_lt_of_lt a.isLt)
      (r := clauseTurn a.val)
      fun _ hit => (clauseTurn_support hit).2.1.2
    exact (Set.disjoint_left.mp apart hq hp).elim

private theorem clauseTurn_columnSource_contact {F : Formula n} (a : Fin F.length)
    (last : a.val + 1 = F.length) {j : Fin (columns F)} {i : Fin (column F j).length}
    {u : Fin (Numbering.added (columnPatch F j i).instruction)} {r : Route}
    (kind : ColumnTileSourceRoute F j i u r) {p : ℝ × ℝ}
    (hp : p ∈ support (clauseTurn a.val)) (hq : p ∈ support r) :
    ConnectorContact (clauseTurn a.val) r p := by
  have apart {x y : ℕ} (arc : (columnPatch F j i).Arc x y) :=
    clauseTurn_disjoint_columnArc F a last j i arc
  cases kind with
  | internal _ _ arc => exact (Set.disjoint_left.mp (apart arc) hp hq).elim
  | clause port _ c literal _ _ _ trace =>
    rw [trace] at hq
    rcases hq with arm | stub
    · obtain ⟨col, row, _, point⟩ := clauseTurn_clauseArm_contact hp arm
      have start := (clauseTurn_endpoints a.val).1
      rw [clauseTurn_startD] at point
      exact ⟨_, point, Or.inr (by simp [clauseArm, List.getLast?_append, col, row]), Or.inl start⟩
    · exact (Set.disjoint_left.mp (apart ((columnPatch F j i).exitArc port)) hp stub).elim
  | relay port lane k east _ _ trace =>
    rw [trace] at hq
    rcases hq with arm | stub
    · obtain ⟨col, _, upper, _⟩ := clauseTurn_relayArm_contact hp arm
      rw [col] at upper
      cases upper
    · exact (Set.disjoint_left.mp (apart ((columnPatch F j i).exitArc port)) hp stub).elim

private theorem clauseTurn_stationSource_disjoint {F : Formula n} (a : Fin F.length)
    (last : a.val + 1 = F.length) {v : Fin (n + 1)} {positive exit : Bool} {r : Route}
    (kind : SignedVariableSourceRoute F v positive exit r) :
    Disjoint (support (clauseTurn a.val)) (support r) := by
  cases kind with
  | complement =>
    exact clauseTurn_disjoint_complementArc F a.val v
      ((complementPatch F v).entryArc (complementPort F v positive))
  | fan lane _ _ => exact clauseTurn_disjoint_stationFanLink F a.val lane false
  | rail _ =>
    exact clauseTurn_disjoint_railPair F a.val (variableRailPoint_column F _ _)
      (variableRailPoint_column F _ _)
  | bridge _ =>
    exact clauseTurn_disjoint_railPair F a.val (variableRailPoint_column F _ _)
      (variableRailPoint_column F _ _)
  | returnArc _ _ =>
    refine Set.disjoint_left.mpr fun _ hp hq => ?_
    obtain ⟨_, point, _⟩ :=
      (ClauseSourceRoute.turn (F := F) (c := a) last).hostReturn_contact hq hp
    have low := (clauseTurn_support hp).2.2.1
    rw [point] at low
    norm_num [realPoint] at low
    linarith [Nat.cast_nonneg (α := ℝ) a.val]

/-- The turn from the final clause to the first relay meets another classified route
only at a shared endpoint. -/
theorem GridSourceRoute.clauseTurn_contact {F : Formula n} (a : Fin F.length)
    (last : a.val + 1 = F.length) {u : ℕ} {r : Route}
    (kind : GridSourceRoute F u r) (distinct : r ≠ clauseTurn a.val)
    {p : ℝ × ℝ} (hp : p ∈ support (clauseTurn a.val)) (hq : p ∈ support r) :
    ∃ q : Point, p = realPoint q ∧ (r.head? = some q ∨ r.getLast? = some q) ∧
      ((clauseTurn a.val).head? = some q ∨ (clauseTurn a.val).getLast? = some q) := by
  cases kind with
  | clause _ _ route => exact clauseTurn_clauseSource_contact a last route distinct hp hq
  | relay _ _ route => exact clauseTurn_relaySource_contact a last route hp hq
  | station _ _ _ route =>
    exact (Set.disjoint_left.mp (clauseTurn_stationSource_disjoint a last route) hp hq).elim
  | column _ _ _ _ _ _ route => exact clauseTurn_columnSource_contact a last route hp hq
  | fan _ _ _ _ _ route =>
    exact (Set.disjoint_left.mp (clauseTurn_fanSource_disjoint a.val route) hp hq).elim
  | complement v _ _ _ _ route =>
    cases route with
    | internal _ _ arc =>
      exact (Set.disjoint_left.mp (clauseTurn_disjoint_complementArc F a.val v arc) hp hq).elim
    | station positive =>
      exact (Set.disjoint_left.mp (clauseTurn_disjoint_complementArc F a.val v
        ((complementPatch F v).exitArc (complementPort F v positive))) hp hq).elim

-- The turn above a single clause hits its last arm and the first gap's upper relay arm.
private example :
    realPoint (-1, 51) ∈ support (clauseTurn 0) ∩ support (clauseArm 0 2 true) ∧
      realPoint (46, 51) ∈ support (clauseTurn 0) ∩ support (relayArm 0 2 true false) :=
  ⟨⟨Or.inl ⟨_, List.mem_cons_self, rfl⟩, Or.inl ⟨_, List.mem_cons_self, rfl⟩⟩,
    ⟨Or.inl ⟨_, List.mem_of_getLast? (clauseTurn_endpoints 0).2, rfl⟩,
      Or.inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩⟩⟩

end Cslib.Complexity.Plesnik.Layout
