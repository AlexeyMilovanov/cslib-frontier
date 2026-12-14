/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.PatchPorts
import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.Routes
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridArcs
import Mathlib.Data.List.GetD

/-!
# Routes joining the Plesník tiles

Orient a tile's entry and exit arcs according to the directed patch template.
On the variable fan, join consecutive tiles sharing a slot using the rail segment
between their boundary terminals. Distinct such links have disjoint supports, including
when one tile supplies an exit for one link and an entry for the other.
The first and last tiles also join to the source and exit of the signed variable station.
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

open Orthogonal SlotGraph

variable {V : Type} {n : ℕ}

/-- A directed route of a placed tile, with the support of one of its listed edge routes. -/
structure PlacedPatch.Arc (tile : PlacedPatch V) (u v : ℕ) where
  /-- The route oriented from the first endpoint to the second. -/
  route : Route
  /-- The starting point is the tile's position of the source label. -/
  start : route.head? = some (Graph.drawingPosition (patchTemplateGraph tile.instruction)
    tile.drawing u)
  /-- The ending point is the tile's position of the destination label. -/
  finish : route.getLast? = some (Graph.drawingPosition (patchTemplateGraph tile.instruction)
    tile.drawing v)
  /-- The oriented route has nondegenerate orthogonal segments. -/
  orthogonal : IsOrthogonal route
  /-- The oriented route is simple. -/
  simple : IsSimple route
  /-- An occurrence of this ordered edge has exactly this continuous route support. -/
  listedSupport : ∃ i : Fin (patchTemplateGraph tile.instruction).edges.length,
    (patchTemplateGraph tile.instruction).edges[i.val] = (u, v) ∧
      support route = support (tile.drawing.routes.getD i.val [])

private def PlacedPatch.orient (tile : PlacedPatch V) (e : ℕ × ℕ)
    (mem : e ∈ (patchTemplateGraph tile.instruction).edges) : tile.Arc e.1 e.2 := by
  let G := patchTemplateGraph tile.instruction
  let d := tile.drawing
  let i := G.edges.idxOf e
  have hi : i < G.edges.length := List.idxOf_lt_length_of_mem mem
  have index : G.edges.getD i (0, 0) = e := by
    rw [List.getD_eq_getElem _ _ hi, List.getElem_idxOf]
  let r := Graph.OrthogonalDrawing.sourceRoute G d i
  have ends := Graph.OrthogonalDrawing.sourceRoute_endpoints tile.planar hi
  have valid := Graph.OrthogonalDrawing.sourceRoute_regular tile.planar hi
  change r.head? = some (Graph.OrthogonalDrawing.sourceStart G d i) ∧
    r.getLast? = some (Graph.OrthogonalDrawing.sourceFinish G d i) at ends
  simp only [Graph.OrthogonalDrawing.sourceStart, Graph.OrthogonalDrawing.sourceFinish,
    index] at ends
  refine ⟨r.reverse, ?_, ?_, (isOrthogonal_reverse_iff _).mpr valid.1,
    (isSimple_reverse_iff _).mpr valid.2, ⟨i, hi⟩, ?_, ?_⟩
  · simpa only [List.head?_reverse] using ends.2
  · simpa only [List.getLast?_reverse] using ends.1
  · exact List.getElem_idxOf hi
  · rw [support_reverse, Graph.OrthogonalDrawing.support_sourceRoute]

private theorem PlacedPatch.Arc.supporting_route {tile : PlacedPatch V} {u v : ℕ}
    (arc : tile.Arc u v) :
    ∃ r ∈ tile.drawing.routes, support arc.route = support r := by
  obtain ⟨i, _, hs⟩ := arc.listedSupport
  have hi : i.val < tile.drawing.routes.length := tile.planar.edgeCount.symm ▸ i.isLt
  refine ⟨_, ?_, hs⟩
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

/-- The oriented arc from a port's boundary source to its internal entry. -/
def PlacedPatch.entryArc (tile : PlacedPatch V) (i : Fin tile.instruction.portCount) :
    tile.Arc (2 * i.val)
      (patchTerminalCount tile.instruction + (tile.instruction.entryOffset i).val) :=
  tile.orient _ (patchTemplate_port_edges _ i).1

/-- The oriented arc from a port's internal exit to its boundary target. -/
def PlacedPatch.exitArc (tile : PlacedPatch V) (i : Fin tile.instruction.portCount) :
    tile.Arc (patchTerminalCount tile.instruction + (tile.instruction.exitOffset i).val)
      (2 * i.val + 1) :=
  tile.orient _ (patchTemplate_port_edges _ i).2

private theorem PlacedPatch.Arc.avoids {tile : PlacedPatch V} {u v w : ℕ}
    (arc : tile.Arc u v) (hw : w ∈ (patchTemplateGraph tile.instruction).vertices)
    (hu : w ≠ u) (hv : w ≠ v) :
    realPoint (Graph.drawingPosition (patchTemplateGraph tile.instruction) tile.drawing w) ∉
      support arc.route := by
  obtain ⟨i, edge, support_eq⟩ := arc.listedSupport
  rw [support_eq]
  intro h
  have ends := tile.planar.avoidsVertices i.val i.isLt w hw h
  rw [edge] at ends
  exact ends.elim hu hv

private theorem PlacedPatch.Arc.disjoint_of_endpoints {tile : PlacedPatch V} {u v w z : ℕ}
    (r : tile.Arc u v) (s : tile.Arc w z)
    (apart : ∀ k, (k = u ∨ k = v) → (k = w ∨ k = z) → False) :
    Disjoint (support r.route) (support s.route) := by
  obtain ⟨i, ei, sri⟩ := r.listedSupport
  obtain ⟨j, ej, ssj⟩ := s.listedSupport
  have ne : i.val ≠ j.val := by
    intro h
    have eq : i = j := Fin.ext h
    subst j
    exact apart u (Or.inl rfl) (Or.inl (congrArg Prod.fst (ei.symm.trans ej)))
  rw [sri, ssj]
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨k, _, hr, hs, _⟩ := tile.planar.contacts i.val i.isLt j.val j.isLt ne p hp hq
  rw [ei] at hr
  rw [ej] at hs
  exact apart k hr hs

private theorem fanPatch_rail_position (F : Formula n) (lane : Fin (grouped F).length)
    (upper : Bool) :
    Graph.drawingPosition ExclusiveOr.slabGraph (placedFanTile F lane) (2 + upper.toNat) =
      fanRailPoint F lane upper := by
  rw [Graph.drawingPosition, ExclusiveOr.slabGraph_vertices]
  cases upper
  · change (placedFanTile F lane).positions.getD 2 (0, 0) = fanRailPoint F lane false
    have h := congrArg (fun xs : List Point => xs.getD 2 (0, 0))
      (placedFanTile_terminals F lane)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_take] using h
  · change (placedFanTile F lane).positions.getD 3 (0, 0) = fanRailPoint F lane true
    have h := congrArg (fun xs : List Point => xs.getD 3 (0, 0))
      (placedFanTile_terminals F lane)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_take] using h

private def fanVariablePort (F : Formula n) (a : Fin (grouped F).length) :
    Fin (fanPatch F a).instruction.portCount :=
  ⟨1, by change 1 < 2; decide⟩

/-- The tile arc entering from the lower terminal of the signed variable rail. -/
def fanVariableEntryArc (F : Formula n) (a : Fin (grouped F).length) :
    (fanPatch F a).Arc 2 11 :=
  (fanPatch F a).entryArc (fanVariablePort F a)

/-- The tile arc leaving through the upper terminal of the signed variable rail. -/
def fanVariableExitArc (F : Formula n) (a : Fin (grouped F).length) :
    (fanPatch F a).Arc 8 3 :=
  (fanPatch F a).exitArc (fanVariablePort F a)

private theorem fanExit_on_rail (F : Formula n) (a : Fin (grouped F).length) :
    (fanVariableExitArc F a).route.getLast? =
      some (fanRailPoint F a true) :=
  (fanVariableExitArc F a).finish.trans
    (congrArg some (fanPatch_rail_position F a true))

private theorem fanEntry_on_rail (F : Formula n) (a : Fin (grouped F).length) :
    (fanVariableEntryArc F a).route.head? =
      some (fanRailPoint F a false) :=
  (fanVariableEntryArc F a).start.trans
    (congrArg some (fanPatch_rail_position F a false))

/-- The fan rail with its two tile arcs, oriented from the lower tile's exit to
the higher tile's entry. -/
def fanTileLinkRoute (F : Formula n) (a b : Fin (grouped F).length) : Route :=
  (fanVariableExitArc F a).route ++ (fanRail F a b).tail ++
    (fanVariableEntryArc F b).route.tail

/-- The joined route occupies exactly the rail segment and its two chosen tile routes. -/
theorem fanTileLinkRoute_support (F : Formula n) (a b : Fin (grouped F).length) :
    support (fanTileLinkRoute F a b) =
      support (fanVariableExitArc F a).route ∪ support (fanRail F a b) ∪
        support (fanVariableEntryArc F b).route := by
  let x := fanVariableExitArc F a
  let y := fanVariableEntryArc F b
  let mid := fanRail F a b
  have hx : x.route.getLast? = some (fanRailPoint F a true) := fanExit_on_rail F a
  have hy : y.route.head? = some (fanRailPoint F b false) := fanEntry_on_rail F b
  have hm : mid.head? = some (fanRailPoint F a true) := rfl
  have endMid : (x.route ++ mid.tail).getLast? = some (fanRailPoint F b false) :=
    (last_join hx hm).trans rfl
  change support (x.route ++ mid.tail ++ y.route.tail) = _
  rw [support_join endMid hy, support_join hx hm]

/-- Joining consecutive fan tiles gives a simple orthogonal route with the two
internal port vertices as its endpoints. -/
theorem fanTileLinkRoute_valid (F : Formula n) (a b : Fin (grouped F).length)
    (adjacent : a.val + 1 = b.val) :
    let r := fanTileLinkRoute F a b
    r.head? = some (Graph.drawingPosition ExclusiveOr.slabGraph (placedFanTile F a) 8) ∧
      r.getLast? = some (Graph.drawingPosition ExclusiveOr.slabGraph (placedFanTile F b) 11) ∧
      IsOrthogonal r ∧ IsSimple r := by
  let x := fanVariableExitArc F a
  let y := fanVariableEntryArc F b
  let mid := fanRail F a b
  let first := x.route ++ mid.tail
  have hab : a < b := by change a.val < b.val; omega
  have hx : x.route.getLast? = some (fanRailPoint F a true) := fanExit_on_rail F a
  have hy : y.route.head? = some (fanRailPoint F b false) := fanEntry_on_rail F b
  have hs : mid.head? = some (fanRailPoint F a true) := rfl
  have ht : mid.getLast? = some (fanRailPoint F b false) := rfl
  have hm := fanRail_valid F a b hab
  obtain ⟨xr, xrMem, xrSupport⟩ := x.supporting_route
  obtain ⟨yr, yrMem, yrSupport⟩ := y.supporting_route
  have leftContact (p : ℝ × ℝ) (hp : p ∈ support x.route) (hq : p ∈ support mid) :
      p = realPoint (fanRailPoint F a true) := by
    rw [xrSupport] at hp
    exact (fanRail_tile_contact F a b a adjacent xrMem hq hp).elim And.right
      (fun h => (hab.ne h.1).elim)
  have rightContact (p : ℝ × ℝ) (hp : p ∈ support first) (hq : p ∈ support y.route) :
      p = realPoint (fanRailPoint F b false) := by
    change p ∈ support (x.route ++ mid.tail) at hp
    rw [support_join hx hs, Set.mem_union, xrSupport] at hp
    rw [yrSupport] at hq
    rcases hp with hp | hp
    · exact (Set.disjoint_left.mp (placedFanTile_disjoint F a b hab xrMem yrMem) hp hq).elim
    · exact (fanRail_tile_contact F a b b adjacent yrMem hp hq).elim
        (fun h => (hab.ne h.1.symm).elim) And.right
  have hfirst : first.getLast? = some (fanRailPoint F b false) := (last_join hx hs).trans ht
  change (first ++ y.route.tail).head? = _ ∧ (first ++ y.route.tail).getLast? = _ ∧
    IsOrthogonal (first ++ y.route.tail) ∧ IsSimple (first ++ y.route.tail)
  refine ⟨?_, (last_join hfirst hy).trans y.finish,
    isOrthogonal_join hfirst hy (isOrthogonal_join hx hs x.orthogonal hm.1) y.orthogonal,
    isSimple_join hfirst hy (isSimple_join hx hs x.simple hm.2 leftContact) y.simple
      rightContact⟩
  simp only [first, List.head?_append, x.start, Option.some_or]
  rfl

private theorem fanArc_disjoint_of_lt (F : Formula n) {a b : Fin (grouped F).length}
    (hab : a < b) {u v w z : ℕ} (r : (fanPatch F a).Arc u v) (s : (fanPatch F b).Arc w z) :
    Disjoint (support r.route) (support s.route) := by
  obtain ⟨rr, hr, sr⟩ := r.supporting_route
  obtain ⟨rs, hs, ss⟩ := s.supporting_route
  rw [sr, ss]
  exact placedFanTile_disjoint F a b hab hr hs

private theorem fanArc_avoids_rail (F : Formula n) (lane : Fin (grouped F).length)
    (upper : Bool) {u v : ℕ} (arc : (fanPatch F lane).Arc u v)
    (hu : 2 + upper.toNat ≠ u) (hv : 2 + upper.toNat ≠ v) :
    realPoint (fanRailPoint F lane upper) ∉ support arc.route := by
  have vertex : 2 + upper.toNat ∈ (patchTemplateGraph (fanPatch F lane).instruction).vertices := by
    change _ ∈ ExclusiveOr.slabGraph.vertices
    rw [ExclusiveOr.slabGraph_vertices]
    cases upper <;> decide
  rw [← fanPatch_rail_position F lane upper]
  exact arc.avoids vertex hu hv

private theorem fanRail_disjoint_fanArc (F : Formula n) (a b c : Fin (grouped F).length)
    (adjacent : a.val + 1 = b.val) {u v : ℕ} (arc : (fanPatch F c).Arc u v)
    (avoidStart : c = a → 3 ≠ u ∧ 3 ≠ v) (avoidEnd : c = b → 2 ≠ u ∧ 2 ≠ v) :
    Disjoint (support (fanRail F a b)) (support arc.route) := by
  obtain ⟨r, hr, support_eq⟩ := arc.supporting_route
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  rcases fanRail_tile_contact F a b c adjacent hr hp (support_eq ▸ hq) with
    ⟨ha, hpa⟩ | ⟨hb, hpb⟩
  · obtain ⟨hu, hv⟩ := avoidStart ha
    subst c
    exact fanArc_avoids_rail F a true arc hu hv (hpa ▸ hq)
  · obtain ⟨hu, hv⟩ := avoidEnd hb
    subst c
    exact fanArc_avoids_rail F b false arc hu hv (hpb ▸ hq)

private theorem fanVariableEntryExit_disjoint (F : Formula n)
    {a b : Fin (grouped F).length} (hab : a ≤ b) :
    Disjoint (support (fanVariableEntryArc F a).route)
      (support (fanVariableExitArc F b).route) := by
  rcases lt_or_eq_of_le hab with h | rfl
  · exact fanArc_disjoint_of_lt F h (fanVariableEntryArc F a) (fanVariableExitArc F b)
  · apply (fanVariableEntryArc F a).disjoint_of_endpoints (fanVariableExitArc F a)
    rintro _ (rfl | rfl) <;> decide

/-- Routes joining different consecutive fan lanes are disjoint. If two joins use
the same middle tile, they use its disjoint entry and exit arcs. -/
theorem fanTileLinkRoute_disjoint (F : Formula n) {a b c d : Fin (grouped F).length}
    (first : a.val + 1 = b.val) (second : c.val + 1 = d.val) (order : a < c) :
    Disjoint (support (fanTileLinkRoute F a b)) (support (fanTileLinkRoute F c d)) := by
  have hab : a < b := by change a.val < b.val; omega
  have hcd : c < d := by change c.val < d.val; omega
  have hbc : b ≤ c := by
    have h := order
    change a.val < c.val at h
    change b.val ≤ c.val
    omega
  have had := order.trans hcd
  have hbd := hbc.trans_lt hcd
  rw [fanTileLinkRoute_support, fanTileLinkRoute_support]
  simp only [Set.disjoint_union_left, Set.disjoint_union_right, and_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fanArc_disjoint_of_lt F order (fanVariableExitArc F a) (fanVariableExitArc F c)
  · exact fanRail_disjoint_fanArc F a b c first (fanVariableExitArc F c)
      (fun e => (order.ne e.symm).elim) (fun _ => by decide)
  · exact fanVariableEntryExit_disjoint F hbc
  · exact (fanRail_disjoint_fanArc F c d a second (fanVariableExitArc F a)
      (fun e => (order.ne e).elim) (fun e => (had.ne e).elim)).symm
  · exact fanRail_disjoint F hab hbc hcd
  · exact (fanRail_disjoint_fanArc F c d b second (fanVariableEntryArc F b)
      (fun _ => by decide) (fun e => (hbd.ne e).elim)).symm
  · exact fanArc_disjoint_of_lt F had (fanVariableExitArc F a) (fanVariableEntryArc F d)
  · exact fanRail_disjoint_fanArc F a b d first (fanVariableEntryArc F d)
      (fun e => (had.ne e.symm).elim) (fun e => (hbd.ne e.symm).elim)
  · exact fanArc_disjoint_of_lt F hbd (fanVariableEntryArc F b) (fanVariableEntryArc F d)

private theorem fanArc_point_bounds (F : Formula n) (a : Fin (grouped F).length)
    {u v : ℕ} (arc : (fanPatch F a).Arc u v) {p : Point} (hp : p ∈ arc.route) :
    0 ≤ p.1 ∧ p.1 ≤ (288 * F.length + 92 : ℕ) ∧
      0 ≤ p.2 ∧ p.2 ≤ (60 * F.length + 40 * n : ℕ) := by
  obtain ⟨r, hr, support_eq⟩ := arc.supporting_route
  have h : realPoint p ∈ support arc.route := Or.inl ⟨p, hp, rfl⟩
  rw [support_eq] at h
  have ⟨xlo, xhi, ylo, yhi⟩ := support_bounds_of_points
    ((placedFanTile_fits F a).2 r hr) h
  simp only [realPoint] at xlo xhi ylo yhi
  exact ⟨by exact_mod_cast xlo, by exact_mod_cast xhi,
    by exact_mod_cast ylo, by exact_mod_cast yhi⟩

/-- Joining the tile stubs along the rail keeps every listed point inside the
variable fan's linear-size rectangle. -/
theorem fanTileLinkRoute_point_bounds (F : Formula n) (a b : Fin (grouped F).length)
    {p : Point} (hp : p ∈ fanTileLinkRoute F a b) :
    0 ≤ p.1 ∧ p.1 ≤ (288 * F.length + 92 : ℕ) ∧
      0 ≤ p.2 ∧ p.2 ≤ (60 * F.length + 40 * n : ℕ) := by
  let x := fanVariableExitArc F a
  let y := fanVariableEntryArc F b
  change p ∈ x.route ++ [fanRailPoint F b false] ++ y.route.tail at hp
  simp only [List.mem_append, List.mem_singleton] at hp
  rcases hp with (hp | rfl) | hp
  · exact fanArc_point_bounds F a x hp
  · have hy : y.route.head? = some (fanRailPoint F b false) := fanEntry_on_rail F b
    exact fanArc_point_bounds F b y (List.mem_of_mem_head? hy)
  · exact fanArc_point_bounds F b y (List.mem_of_mem_tail hp)

private theorem gridVertexPositions_at_patch (F : Formula n)
    (before after : List (PlacedPatch (Name F))) (p : PlacedPatch (Name F))
    (plan : placedPatches F = before ++ p :: after) {k : ℕ}
    (hk : k < Numbering.added p.instruction) :
    let a := Numbering.baseNumbering F.length (relayNames F).length n
    let offset := a.size + ((before.map PlacedPatch.instruction).map Numbering.added).sum
    (gridVertexPositions F)[offset + k]? =
      p.drawing.positions[patchTerminalCount p.instruction + k]? := by
  have hlen : before.length < (placedPatches F).length := by
    rw [plan, List.length_append, List.length_cons]
    omega
  have item : (placedPatches F)[before.length] = p := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hlen, plan, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero]
  have pre : (routedProgram F).take before.length = before.map PlacedPatch.instruction := by
    have h := congrArg (List.map PlacedPatch.instruction) plan
    rw [placedPatches_instructions, List.map_append] at h
    rw [h, ← List.length_map (f := PlacedPatch.instruction) (as := before)]
    simp
  have h := gridVertexPositions_patch F hlen (k := k) (by simpa only [item] using hk)
  simpa only [pre, item] using h

private theorem fanTile_drawingPosition (F : Formula n) (lane : Fin (grouped F).length)
    (exit : Bool) :
    let i := if exit then 8 else 11
    (placedFanTile F lane).positions[i]? =
      some (Graph.drawingPosition ExclusiveOr.slabGraph (placedFanTile F lane) i) := by
  intro i
  have hlen := (placedFanTile_planar F lane).vertexCount
  rw [ExclusiveOr.slabGraph_vertices, List.length_range] at hlen
  have hi : i < 12 := by cases exit <;> decide
  have hp := hlen.symm ▸ hi
  have idx : (List.range 12).idxOf i = i := by cases exit <;> rfl
  rw [List.getElem?_eq_getElem hp, Graph.drawingPosition, ExclusiveOr.slabGraph_vertices,
    idx, List.getD_eq_getElem _ _ hp]

/-- The joined route traces an arc of the numbered output when consecutive fan tiles
use the same signed variable slot. Its endpoints are the corresponding global positions. -/
theorem fanTileLinkRoute_draws_arc (F : Formula n) (a b : Fin (grouped F).length)
    (adjacent : a.val + 1 = b.val)
    (same : target F (grouped F)[a.val] = target F (grouped F)[b.val]) :
    ∃ u v, (u, v) ∈ (directedGraph F).edges ∧
      (gridVertexPositions F)[u]? = (fanTileLinkRoute F a b).head? ∧
      (gridVertexPositions F)[v]? = (fanTileLinkRoute F a b).getLast? := by
  obtain ⟨before, after, plan⟩ := placedPatches_adjacent_fan F a b adjacent
  let older := (fanPatch F b).instruction
  let newer := (fanPatch F a).instruction
  let i := fanVariablePort F b
  let j := fanVariablePort F a
  have program := congrArg (List.map PlacedPatch.instruction) plan
  rw [placedPatches_instructions, List.map_append, List.map_append,
    List.map_cons, List.map_cons, List.map_nil] at program
  have tags : newer.port j = older.port i := by
    change (Base.Branch.variable (target F (grouped F)[a.val]).1
      (target F (grouped F)[a.val]).2, true) =
      (Base.Branch.variable (target F (grouped F)[b.val]).1 (target F (grouped F)[b.val]).2, true)
    rw [same]
  have edge := mem_directedGraph_tile_exit_to_entry F (before.map PlacedPatch.instruction) []
    (after.map PlacedPatch.instruction) older newer program i j tags (by simp)
  refine ⟨_, _, edge, ?_, ?_⟩
  · have hp := gridVertexPositions_at_patch F (before ++ [fanPatch F b]) after
      (fanPatch F a) plan (k := 4) (by change 4 < 8; decide)
    rw [List.map_append, List.map_cons, List.map_nil] at hp
    rw [(fanTileLinkRoute_valid F a b adjacent).1]
    exact hp.trans (fanTile_drawingPosition F a true)
  · have hp := gridVertexPositions_at_patch F before (fanPatch F a :: after)
      (fanPatch F b) (by simpa only [List.append_assoc, List.singleton_append] using plan)
      (k := 7) (by change 7 < 8; decide)
    rw [(fanTileLinkRoute_valid F a b adjacent).2.1]
    exact hp.trans (fanTile_drawingPosition F b false)

/-- Join the station terminal to its extreme fan tile, adding the tile's entry
or exit arc in the direction of the station chain. -/
def stationFanLinkRoute (F : Formula n) (lane : Fin (grouped F).length) (exit : Bool) : Route :=
  let connector := stationFanConnector F lane exit
  if exit then (fanVariableExitArc F lane).route ++ connector.tail
  else connector ++ (fanVariableEntryArc F lane).route.tail

private theorem stationFanConnector_arc_contact (F : Formula n)
    (lane : Fin (grouped F).length) (exit : Bool)
    (extreme : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[lane.val] →
      if exit then j ≤ lane else lane ≤ j)
    {u v : ℕ} (arc : (fanPatch F lane).Arc u v)
    {p : ℝ × ℝ} (hp : p ∈ support (stationFanConnector F lane exit))
    (hq : p ∈ support arc.route) : p = realPoint (fanRailPoint F lane exit) := by
  obtain ⟨r, hr, sr⟩ := arc.supporting_route
  rw [sr] at hq
  have h := (stationFanConnector_tile_contact F lane lane exit extreme hr hp hq).2
  rw [stationFanConnector_points] at h
  cases exit <;> exact h

/-- At the first tile, the station entry is joined to the internal entry of that tile.
The only contact used in joining the two pieces is the lower rail terminal. -/
theorem stationFanLinkRoute_entry_valid (F : Formula n) (lane : Fin (grouped F).length)
    (first : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[lane.val] → lane ≤ j) :
    let r := stationFanLinkRoute F lane false
    let rank := bucketRank (target F (grouped F)[lane.val])
    r.head? = some (variableRailPoint F rank false) ∧
      r.getLast? =
        some (Graph.drawingPosition ExclusiveOr.slabGraph (placedFanTile F lane) 11) ∧
      IsOrthogonal r ∧ IsSimple r := by
  let arc := fanVariableEntryArc F lane
  let connector := stationFanConnector F lane false
  let rank := bucketRank (target F (grouped F)[lane.val])
  have points : connector = [variableRailPoint F rank false, fanRailPoint F lane false] :=
    stationFanConnector_points F lane false
  have boundaryEnd : connector.getLast? = some (fanRailPoint F lane false) := by
    rw [points]
    rfl
  have boundaryStart : arc.route.head? = some (fanRailPoint F lane false) :=
    fanEntry_on_rail F lane
  have head : connector.head? = some (variableRailPoint F rank false) := by
    rw [points]
    rfl
  have valid := stationFanConnector_valid F lane false
  change (connector ++ arc.route.tail).head? = _ ∧
    (connector ++ arc.route.tail).getLast? = _ ∧
      IsOrthogonal (connector ++ arc.route.tail) ∧ IsSimple (connector ++ arc.route.tail)
  exact ⟨by
    simp only [List.head?_append, head, Option.some_or]
    rfl,
    (last_join boundaryEnd boundaryStart).trans arc.finish,
    isOrthogonal_join boundaryEnd boundaryStart valid.1 arc.orthogonal,
    isSimple_join boundaryEnd boundaryStart valid.2 arc.simple
      (fun _ hp hq => stationFanConnector_arc_contact F lane false first arc hp hq)⟩

/-- At the last tile, the internal exit is joined to the station exit.
The only contact used in joining the two pieces is the upper rail terminal. -/
theorem stationFanLinkRoute_exit_valid (F : Formula n) (lane : Fin (grouped F).length)
    (last : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[lane.val] → j ≤ lane) :
    let r := stationFanLinkRoute F lane true
    let rank := bucketRank (target F (grouped F)[lane.val])
    r.head? = some (Graph.drawingPosition ExclusiveOr.slabGraph (placedFanTile F lane) 8) ∧
      r.getLast? = some (variableRailPoint F rank true) ∧ IsOrthogonal r ∧ IsSimple r := by
  let arc := fanVariableExitArc F lane
  let connector := stationFanConnector F lane true
  let rank := bucketRank (target F (grouped F)[lane.val])
  have points : connector = [fanRailPoint F lane true, variableRailPoint F rank true] :=
    stationFanConnector_points F lane true
  have boundaryEnd : arc.route.getLast? = some (fanRailPoint F lane true) :=
    fanExit_on_rail F lane
  have boundaryStart : connector.head? = some (fanRailPoint F lane true) := by
    rw [points]
    rfl
  have finish : connector.getLast? = some (variableRailPoint F rank true) := by
    rw [points]
    rfl
  have valid := stationFanConnector_valid F lane true
  change (arc.route ++ connector.tail).head? = _ ∧
    (arc.route ++ connector.tail).getLast? = _ ∧
      IsOrthogonal (arc.route ++ connector.tail) ∧ IsSimple (arc.route ++ connector.tail)
  refine ⟨?_, (last_join boundaryEnd boundaryStart).trans finish,
    isOrthogonal_join boundaryEnd boundaryStart arc.orthogonal valid.1,
    isSimple_join boundaryEnd boundaryStart arc.simple valid.2
      (fun _ hp hq => stationFanConnector_arc_contact F lane true last arc hq hp)⟩
  simp only [List.head?_append, arc.start, Option.some_or]
  rfl

/-- The station join has the continuous support of its connector and its chosen tile arc. -/
theorem stationFanLinkRoute_support (F : Formula n) (lane : Fin (grouped F).length) (exit : Bool) :
    support (stationFanLinkRoute F lane exit) =
      support (stationFanConnector F lane exit) ∪
        if exit then support (fanVariableExitArc F lane).route
        else support (fanVariableEntryArc F lane).route := by
  cases exit
  · change support (stationFanConnector F lane false ++ (fanVariableEntryArc F lane).route.tail) =
      support (stationFanConnector F lane false) ∪ support (fanVariableEntryArc F lane).route
    have endpoint : (stationFanConnector F lane false).getLast? =
        some (fanRailPoint F lane false) := by rw [stationFanConnector_points]; rfl
    exact support_join endpoint (fanEntry_on_rail F lane)
  · change support ((fanVariableExitArc F lane).route ++ (stationFanConnector F lane true).tail) =
      support (stationFanConnector F lane true) ∪ support (fanVariableExitArc F lane).route
    have endpoint : (stationFanConnector F lane true).head? =
        some (fanRailPoint F lane true) := by rw [stationFanConnector_points]; rfl
    exact (support_join (fanExit_on_rail F lane) endpoint).trans (Set.union_comm _ _)

private theorem stationFanConnector_disjoint_arc (F : Formula n)
    (lane other : Fin (grouped F).length) (exit : Bool)
    (extreme : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[lane.val] →
      if exit then j ≤ lane else lane ≤ j)
    {u v : ℕ} (arc : (fanPatch F other).Arc u v)
    (away : other = lane → 2 + exit.toNat ≠ u ∧ 2 + exit.toNat ≠ v) :
    Disjoint (support (stationFanConnector F lane exit)) (support arc.route) := by
  obtain ⟨r, hr, sr⟩ := arc.supporting_route
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨same, point⟩ :=
    stationFanConnector_tile_contact F lane other exit extreme hr hp (sr ▸ hq)
  obtain ⟨hu, hv⟩ := away same
  subst other
  rw [stationFanConnector_points] at point
  have h : p = realPoint (fanRailPoint F lane exit) := by cases exit <;> exact point
  exact fanArc_avoids_rail F lane exit arc hu hv (h ▸ hq)

/-- The two station joins are disjoint even when the same occurrence tile is both
first and last for the signed variable. -/
theorem stationFanLinkRoute_disjoint (F : Formula n) {a b : Fin (grouped F).length}
    (hab : a ≤ b)
    (first : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[a.val] → a ≤ j)
    (last : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[b.val] → j ≤ b) :
    Disjoint (support (stationFanLinkRoute F a false))
      (support (stationFanLinkRoute F b true)) := by
  rw [stationFanLinkRoute_support, stationFanLinkRoute_support]
  simp only [Bool.false_eq_true, ite_false, ite_true, Set.disjoint_union_left,
    Set.disjoint_union_right, and_assoc]
  exact ⟨stationFanConnector_disjoint F hab,
    (stationFanConnector_disjoint_arc F b a true last (fanVariableEntryArc F a)
      (fun _ => by decide)).symm,
    stationFanConnector_disjoint_arc F a b false first (fanVariableExitArc F b)
      (fun _ => by decide),
    fanVariableEntryExit_disjoint F hab⟩

/-- The initial station join misses later joins between consecutive fan tiles,
including the one that uses the initial tile's exit. -/
theorem stationFanLinkRoute_entry_disjoint_fanLink (F : Formula n)
    {lane a b : Fin (grouped F).length} (order : lane ≤ a) (adjacent : a.val + 1 = b.val)
    (first : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[lane.val] → lane ≤ j) :
    Disjoint (support (stationFanLinkRoute F lane false)) (support (fanTileLinkRoute F a b)) := by
  have ab : a < b := by change a.val < b.val; omega
  have lb := order.trans_lt ab
  rw [stationFanLinkRoute_support, fanTileLinkRoute_support]
  simp only [Bool.false_eq_true, ite_false, Set.disjoint_union_left,
    Set.disjoint_union_right, and_assoc]
  exact ⟨stationFanConnector_disjoint_arc F lane a false first (fanVariableExitArc F a)
      (fun _ => by decide),
    fanVariableEntryExit_disjoint F order,
    stationFanConnector_entry_disjoint_fanRail F order ab,
    (fanRail_disjoint_fanArc F a b lane adjacent (fanVariableEntryArc F lane)
      (fun _ => by decide) (fun e => (lb.ne e).elim)).symm,
    stationFanConnector_disjoint_arc F lane b false first (fanVariableEntryArc F b)
      (fun e => (lb.ne e.symm).elim),
    fanArc_disjoint_of_lt F lb (fanVariableEntryArc F lane) (fanVariableEntryArc F b)⟩

/-- Joins between consecutive fan tiles miss the final station join, including
the one that uses the final tile's entry. -/
theorem fanLink_disjoint_stationFanLinkRoute_exit (F : Formula n)
    {lane a b : Fin (grouped F).length} (order : b ≤ lane) (adjacent : a.val + 1 = b.val)
    (last : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[lane.val] → j ≤ lane) :
    Disjoint (support (fanTileLinkRoute F a b)) (support (stationFanLinkRoute F lane true)) := by
  have ab : a < b := by change a.val < b.val; omega
  have al := ab.trans_le order
  rw [stationFanLinkRoute_support, fanTileLinkRoute_support]
  simp only [ite_true, Set.disjoint_union_left, Set.disjoint_union_right, and_assoc]
  exact ⟨(stationFanConnector_disjoint_arc F lane a true last (fanVariableExitArc F a)
      (fun e => (al.ne e).elim)).symm,
    fanRail_disjoint_stationFanConnector_exit F order ab,
    (stationFanConnector_disjoint_arc F lane b true last (fanVariableEntryArc F b)
      (fun _ => by decide)).symm,
    fanArc_disjoint_of_lt F al (fanVariableExitArc F a) (fanVariableExitArc F lane),
    fanRail_disjoint_fanArc F a b lane adjacent (fanVariableExitArc F lane)
      (fun e => (al.ne e.symm).elim) (fun _ => by decide),
    fanVariableEntryExit_disjoint F order⟩

private theorem targetRank_lt (key : Fin n × Bool) : bucketRank key < 2 * n := by
  have h := key.1.isLt
  unfold bucketRank
  split <;> omega

/-- The joins at the ends of a fan chain lie in the same linear-size grid box
as all variable-station terminals. -/
theorem stationFanLinkRoute_point_bounds (F : Formula n)
    (lane : Fin (grouped F).length) (exit : Bool)
    {p : Point} (hp : p ∈ stationFanLinkRoute F lane exit) :
    0 ≤ p.1 ∧ p.1 ≤ (288 * F.length + 92 : ℕ) ∧
      0 ≤ p.2 ∧ p.2 ≤ (60 * F.length + 40 * n + 36 : ℕ) := by
  let rank := bucketRank (target F (grouped F)[lane.val])
  have hrank := targetRank_lt (target F (grouped F)[lane.val])
  have railBounds : p = variableRailPoint F rank exit →
      0 ≤ p.1 ∧ p.1 ≤ (288 * F.length + 92 : ℕ) ∧
        0 ≤ p.2 ∧ p.2 ≤ (60 * F.length + 40 * n + 36 : ℕ) := by
    rintro rfl
    have hx := variableRailPoint_column F rank exit
    have hy := variableRailPoint_height F rank exit (by omega)
    exact ⟨by omega, hx.le, by omega, hy.2⟩
  have arcBounds {u v : ℕ} (arc : (fanPatch F lane).Arc u v) (h : p ∈ arc.route) :
      0 ≤ p.1 ∧ p.1 ≤ (288 * F.length + 92 : ℕ) ∧
        0 ≤ p.2 ∧ p.2 ≤ (60 * F.length + 40 * n + 36 : ℕ) := by
    obtain ⟨hx, hw, hy, hh⟩ := fanArc_point_bounds F lane arc h
    exact ⟨hx, hw, hy, by omega⟩
  cases exit
  · have points : stationFanConnector F lane false =
        [variableRailPoint F rank false, fanRailPoint F lane false] :=
      stationFanConnector_points F lane false
    simp only [stationFanLinkRoute, Bool.false_eq_true, ite_false, points, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (heq | heq) | hm
    · exact railBounds heq
    · exact arcBounds (fanVariableEntryArc F lane)
        (heq ▸ List.mem_of_mem_head? (fanEntry_on_rail F lane))
    · exact arcBounds (fanVariableEntryArc F lane) (List.mem_of_mem_tail hm)
  · have points : stationFanConnector F lane true =
        [fanRailPoint F lane true, variableRailPoint F rank true] :=
      stationFanConnector_points F lane true
    simp only [stationFanLinkRoute, ite_true, points, List.tail_cons, List.mem_append,
      List.mem_singleton] at hp
    exact hp.elim (arcBounds (fanVariableExitArc F lane)) railBounds

/-- A station join at the first or last occurrence of a signed variable draws
the corresponding boundary arc of the numbered compiler output. -/
theorem stationFanLinkRoute_draws_arc (F : Formula n) (lane : Fin (grouped F).length)
    (exit : Bool)
    (extreme : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[lane.val] →
      if exit then j ≤ lane else lane ≤ j) :
    let r := stationFanLinkRoute F lane exit
    ∃ u v, (u, v) ∈ (directedGraph F).edges ∧
      (gridVertexPositions F)[u]? = r.head? ∧ (gridVertexPositions F)[v]? = r.getLast? := by
  obtain ⟨before, after, plan, beforeAway, afterAway⟩ := placedPatches_split_fan F lane
  let tile := fanPatch F lane
  let op := tile.instruction
  let port := fanVariablePort F lane
  let key := target F (grouped F)[lane.val]
  let name : Name F := .variable key.1 key.2
  let rank : Fin (2 * n + 2) := ⟨bucketRank key, by
    have h := targetRank_lt key
    omega⟩
  let source := Numbering.branchNumber name
  have tag : op.port port = (name, true) := rfl
  have program := congrArg (List.map PlacedPatch.instruction) plan
  rw [placedPatches_instructions, List.map_append, List.map_cons] at program
  have skipRows (ps : List (PlacedPatch (Name F))) (away : ∀ p ∈ ps, op.port port ∉
      p.instruction.ports) : ∀ q ∈ ps.map PlacedPatch.instruction, op.port port ∉ q.ports := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact away p hp
  have hsource : source = 24 * F.length + 2 * (relayNames F).length + 2 * rank.val := by
    change 24 * F.length + 2 * (relayNames F).length + 4 * key.1.val +
      (if key.2 then 0 else 2) = _ + 2 * bucketRank key
    unfold bucketRank
    split <;> omega
  have stationPosition (s : Bool) :
      (gridVertexPositions F)[source + s.toNat]? = some (variableRailPoint F rank.val s) := by
    rw [hsource]
    exact gridVertexPositions_rail F rank s
  cases exit
  · have edge := mem_directedGraph_base_to_tile_entry F _ _ op program port
      (skipRows after (afterAway extreme))
    dsimp only at edge
    rw [tag, Numbering.encode_baseVertex] at edge
    have valid := stationFanLinkRoute_entry_valid F lane extreme
    refine ⟨_, _, edge, ?_, ?_⟩
    · rw [valid.1]
      exact stationPosition false
    · rw [valid.2.1]
      have hp := gridVertexPositions_at_patch F before after tile plan (k := 7)
        (by change 7 < 8; decide)
      exact hp.trans (fanTile_drawingPosition F lane false)
  · have edge := mem_directedGraph_tile_exit_to_base F _ _ op program port
      (skipRows before (beforeAway extreme))
    dsimp only at edge
    rw [tag, Numbering.encode_baseVariable_dest] at edge
    have valid := stationFanLinkRoute_exit_valid F lane extreme
    refine ⟨_, _, edge, ?_, ?_⟩
    · rw [valid.1]
      have hp := gridVertexPositions_at_patch F before after tile plan (k := 4)
        (by change 4 < 8; decide)
      exact hp.trans (fanTile_drawingPosition F lane true)
    · rw [valid.2.1]
      exact stationPosition true

-- With a single occurrence of a signed variable, both station joins attach to the same tile.
private example :
    let F : Formula 3 := [fun i => (i, true)]
    let lane : Fin (grouped F).length := ⟨0, by decide⟩
    IsSimple (stationFanLinkRoute F lane false) ∧ IsSimple (stationFanLinkRoute F lane true) ∧
      Disjoint (support (stationFanLinkRoute F lane false))
        (support (stationFanLinkRoute F lane true)) ∧
      ∀ exit : Bool, ∃ u v, (u, v) ∈ (directedGraph F).edges ∧
        (gridVertexPositions F)[u]? = (stationFanLinkRoute F lane exit).head? ∧
        (gridVertexPositions F)[v]? = (stationFanLinkRoute F lane exit).getLast? := by
  intro F lane
  have onlyLane : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[lane.val] → j = lane := by decide
  have first : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[lane.val] → lane ≤ j :=
    fun j e => (onlyLane j e).symm.le
  have last : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[lane.val] → j ≤ lane :=
    fun j e => (onlyLane j e).le
  refine ⟨(stationFanLinkRoute_entry_valid F lane first).2.2.2,
    (stationFanLinkRoute_exit_valid F lane last).2.2.2,
    stationFanLinkRoute_disjoint F le_rfl first last, ?_⟩
  intro exit
  apply stationFanLinkRoute_draws_arc F lane exit
  cases exit
  · exact first
  · exact last

-- The two joins for three copies of a literal use disjoint stubs in the middle tile.
private example :
    let F : Formula 1 := [fun _ => (0, true)]
    let a : Fin (grouped F).length := ⟨0, by decide⟩
    let b : Fin (grouped F).length := ⟨1, by decide⟩
    let c : Fin (grouped F).length := ⟨2, by decide⟩
    let r := fanTileLinkRoute F b c
    IsSimple r ∧ Disjoint (support (fanTileLinkRoute F a b)) (support r) ∧
      ∃ u v, (u, v) ∈ (directedGraph F).edges ∧
        (gridVertexPositions F)[u]? = r.head? ∧ (gridVertexPositions F)[v]? = r.getLast? := by
  intro F a b c r
  exact ⟨(fanTileLinkRoute_valid F b c rfl).2.2.2, fanTileLinkRoute_disjoint F rfl rfl (by decide),
    fanTileLinkRoute_draws_arc F b c rfl rfl⟩

end Cslib.Complexity.Plesnik.Layout
