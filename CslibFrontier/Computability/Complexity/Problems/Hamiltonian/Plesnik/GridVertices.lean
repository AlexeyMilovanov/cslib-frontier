/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.VariableGeometry
import CslibFrontier.Foundations.Data.List.FlatMapPositions
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Vertex positions of the Plesník grid layout

The base vertices are placed in the order of the clause, relay and variable stations.
Each patch contributes the internal vertices of its placed tile in installation order.
The boundary terminals of a tile locate the ends of the routes between tiles.
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

open Orthogonal SlotGraph

variable {n : ℕ}

private def clausePositions (F : Formula n) : List Point :=
  (List.finRange F.length).flatMap fun c => (placedClause c.val).positions

private def relayPositions (F : Formula n) : List Point :=
  (List.finRange (relayNames F).length).flatMap fun i =>
    [relayStationPoint F i false, relayStationPoint F i true]

private def railPositions (F : Formula n) : List Point :=
  (List.range (2 * n + 2)).flatMap fun rank =>
    [variableRailPoint F rank false, variableRailPoint F rank true]

private def stationPositions (F : Formula n) : List Point :=
  clausePositions F ++ (relayPositions F ++ railPositions F)

/-- The number of boundary terminal labels before the new vertices of a patch. -/
@[expose] def patchTerminalCount {V : Type} (op : Patch V) : ℕ := 2 * op.portCount

/-- The boundary-augmented graph used to draw a patch of the given kind. -/
@[expose] def patchTemplateGraph {V : Type} : Patch V → Graph
  | .single _ => ExclusiveOr.slabGraph
  | .crossing _ _ => Crossover.graph

/-- The local drawing at a patch instruction. It includes one boundary source
and one boundary target for each replaced slot, followed by the new vertices. -/
structure PlacedPatch (V : Type) where
  /-- The instruction whose new vertices are in the tile. -/
  instruction : Patch V
  /-- The tile coordinates in template label order. -/
  drawing : Graph.OrthogonalDrawing
  /-- The tile realizes its patch template. -/
  planar : (patchTemplateGraph instruction).IsPlanarOrthogonalDrawing drawing

private def columnPatch (F : Formula n) (j : Fin (columns F))
    (i : Fin (column F j).length) : PlacedPatch (Name F) where
  instruction := pieceOp (j.val % 2 == 0) (spanLink F j) (column F j)[i.val]
  drawing := placedTile F j i
  planar := by
    have h := placedTile_planar F j i
    cases kind : (column F j)[i.val] <;>
      simpa only [kind, ColumnPiece.tileGraph, pieceOp, patchTemplateGraph] using h

/-- The tile and patch instruction on a lane of the variable fan. -/
@[expose] def fanPatch (F : Formula n) (i : Fin (grouped F).length) : PlacedPatch (Name F) where
  instruction := .single (fanLink F (grouped F)[i.val])
  drawing := placedFanTile F i
  planar := placedFanTile_planar F i

private def complementPatch (F : Formula n) (i : Fin (n + 1)) : PlacedPatch (Name F) where
  instruction := .single (Fin.lastCases Base.spareLink Base.variableLink i)
  drawing := variableComplement F i
  planar := variableComplement_planar F i

/-- The placed tiles in the order in which the compiler installs their patches.
The fan is installed in reverse lane order. -/
def placedPatches (F : Formula n) : List (PlacedPatch (Name F)) :=
  ((List.finRange (columns F)).flatMap fun j =>
    (List.finRange (column F j).length).map (columnPatch F j)) ++
  ((List.finRange (grouped F).length).reverse.map (fanPatch F)) ++
  ((List.finRange (n + 1)).map (complementPatch F))

private theorem reversedLane_val (m : ℕ) (k : ℕ)
    (hk : k < (List.finRange m).reverse.length) :
    ((List.finRange m).reverse[k]'hk).val = m - 1 - k := by
  rw [List.getElem_reverse, List.getElem_finRange]
  simp only [Fin.val_cast, List.length_finRange]

/-- Adjacent fan lanes are adjacent in the patch list, in reverse order. -/
theorem placedPatches_adjacent_fan (F : Formula n) (a b : Fin (grouped F).length)
    (adjacent : a.val + 1 = b.val) :
    ∃ before after, placedPatches F =
      (before ++ [fanPatch F b]) ++ fanPatch F a :: after := by
  let lanes := (List.finRange (grouped F).length).reverse
  let i := (grouped F).length - 1 - b.val
  have len : lanes.length = (grouped F).length := by simp [lanes]
  have hi : i < lanes.length := by
    have hb := b.isLt
    dsimp only [i]
    omega
  have hj : i + 1 < lanes.length := by
    have hb := b.isLt
    dsimp only [i]
    omega
  have atLane (k : Fin lanes.length) (lane : Fin (grouped F).length)
      (eq : k.val + lane.val + 1 = lanes.length) : lanes[k.val] = lane := by
    apply Fin.ext
    rw [reversedLane_val]
    omega
  have old : lanes[i] = b := atLane ⟨i, hi⟩ b (by
    have hb := b.isLt
    dsimp only [i]
    omega)
  have new : lanes[i + 1] = a := atLane ⟨i + 1, hj⟩ a (by
    have hb := b.isLt
    dsimp only [i]
    omega)
  have split : lanes = lanes.take i ++ b :: a :: lanes.drop (i + 2) := by
    calc
      lanes = lanes.take (i + 2) ++ lanes.drop (i + 2) := (List.take_append_drop _ _).symm
      _ = _ := by
        rw [List.take_succ_eq_append_getElem hj, List.take_succ_eq_append_getElem hi, old, new]
        simp only [List.append_assoc, List.singleton_append]
        rfl
  let cols := (List.finRange (columns F)).flatMap fun j =>
    (List.finRange (column F j).length).map (columnPatch F j)
  let endTiles := (List.finRange (n + 1)).map (complementPatch F)
  refine ⟨cols ++ (lanes.take i).map (fanPatch F),
    (lanes.drop (i + 2)).map (fanPatch F) ++ endTiles, ?_⟩
  change (cols ++ lanes.map (fanPatch F)) ++ endTiles = _
  conv_lhs => rw [split]
  simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append,
    List.nil_append]

private theorem fanVariablePort_not_column (F : Formula n) (o : Occurrence F)
    (j : Fin (columns F)) (i : Fin (column F j).length) :
    (fanLink F o).2 ∉ (columnPatch F j i).instruction.ports := by
  have different (a : Occurrence F) : prior F j a ≠
      Base.Branch.variable (target F o).1 (target F o).2 := by
    unfold prior
    split <;> simp
  change (fanLink F o).2 ∉ (pieceOp (j.val % 2 == 0) (spanLink F j)
    (column F j)[i.val]).ports
  cases (column F j)[i.val] <;> cases (j.val % 2 == 0) <;>
    simp [pieceOp, fanLink, spanLink, Patch.ports, different, Eq.comm]

private theorem fanVariablePort_not_complement (F : Formula n) (o : Occurrence F)
    (i : Fin (n + 1)) :
    (fanLink F o).2 ∉ (complementPatch F i).instruction.ports := by
  refine Fin.lastCases ?_ (fun x => ?_) i <;>
    simp [complementPatch, fanLink, Base.variableLink, Base.spareLink, Patch.ports]

/-- Split the placed instructions at a fan tile. A geometrically last tile is the
first installed patch on its variable slot, and a geometrically first tile is the
last installed patch there. -/
theorem placedPatches_split_fan (F : Formula n) (lane : Fin (grouped F).length) :
    let key (j : Fin (grouped F).length) := target F (grouped F)[j.val]
    let t := (fanLink F (grouped F)[lane.val]).2
    ∃ before after, placedPatches F = before ++ fanPatch F lane :: after ∧
      ((∀ j, key j = key lane → j ≤ lane) → ∀ p ∈ before, t ∉ p.instruction.ports) ∧
      ((∀ j, key j = key lane → lane ≤ j) → ∀ p ∈ after, t ∉ p.instruction.ports) := by
  let lanes := (List.finRange (grouped F).length).reverse
  let k := (grouped F).length - 1 - lane.val
  let cols := (List.finRange (columns F)).flatMap fun j =>
    (List.finRange (column F j).length).map (columnPatch F j)
  let endTiles := (List.finRange (n + 1)).map (complementPatch F)
  have llen : lanes.length = (grouped F).length := by simp [lanes]
  have laneLt := lane.isLt
  have hk : k < lanes.length := by
    dsimp only [k]
    omega
  have here : lanes[k] = lane := by
    apply Fin.ext
    rw [reversedLane_val]
    dsimp only [k]
    omega
  have split : lanes = lanes.take k ++ lane :: lanes.drop (k + 1) := by
    calc
      lanes = lanes.take (k + 1) ++ lanes.drop (k + 1) := (List.take_append_drop _ _).symm
      _ = _ := by rw [List.take_succ_eq_append_getElem hk, here, List.append_assoc,
        List.singleton_append]
  have high {j : Fin (grouped F).length} (mem : j ∈ lanes.take k) : lane < j := by
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
    have val := congrArg Fin.val eq
    rw [List.getElem_take, reversedLane_val] at val
    rw [List.length_take] at hi
    change lane.val < j.val
    dsimp only [k] at val hi
    omega
  have low {j : Fin (grouped F).length} (mem : j ∈ lanes.drop (k + 1)) : j < lane := by
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
    have val := congrArg Fin.val eq
    rw [List.getElem_drop, reversedLane_val] at val
    rw [List.length_drop, llen] at hi
    change j.val < lane.val
    dsimp only [k] at val hi
    omega
  have off {j : Fin (grouped F).length}
      (h : target F (grouped F)[j.val] ≠ target F (grouped F)[lane.val]) :
      (fanLink F (grouped F)[lane.val]).2 ∉ (fanPatch F j).instruction.ports := by
    simp only [fanPatch, Patch.ports, List.mem_cons, List.not_mem_nil, or_false, fanLink,
      Prod.mk.injEq, reduceCtorEq, false_and, false_or, and_true, Base.Branch.variable.injEq]
    exact fun e => h (Prod.ext e.1.symm e.2.symm)
  refine ⟨cols ++ (lanes.take k).map (fanPatch F),
    (lanes.drop (k + 1)).map (fanPatch F) ++ endTiles, ?_, ?_, ?_⟩
  · change (cols ++ lanes.map (fanPatch F)) ++ endTiles = _
    conv_lhs => rw [split]
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
  · intro last p hp
    rcases List.mem_append.mp hp with left | right
    · obtain ⟨j, _, h⟩ := List.mem_flatMap.mp left
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      exact fanVariablePort_not_column F _ j i
    · obtain ⟨j, mem, rfl⟩ := List.mem_map.mp right
      exact off fun e => (not_le_of_gt (high mem)) (last j e)
  · intro first p hp
    rcases List.mem_append.mp hp with left | right
    · obtain ⟨j, mem, rfl⟩ := List.mem_map.mp left
      exact off fun e => (not_le_of_gt (low mem)) (first j e)
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp right
      exact fanVariablePort_not_complement F _ j

/-- The patch drawings are the column tiles, the fan tiles in reverse lane order,
and the complement tiles in variable order, ending with the spare pair. -/
theorem placedPatches_drawings (F : Formula n) :
    (placedPatches F).map PlacedPatch.drawing =
      ((List.finRange (columns F)).flatMap fun j =>
        (List.finRange (column F j).length).map (placedTile F j)) ++
      ((List.finRange (grouped F).length).reverse.map (placedFanTile F)) ++
      ((List.finRange (n + 1)).map (variableComplement F)) := by
  simp only [placedPatches, List.map_append, List.map_flatMap, List.map_map, Function.comp_def,
    columnPatch, fanPatch, complementPatch]

/-- The geometric placement uses the compiler's instructions in their original order. -/
theorem placedPatches_instructions (F : Formula n) :
    (placedPatches F).map PlacedPatch.instruction = routedProgram F := by
  have slab (j : Fin (columns F)) :
      ((List.finRange (column F j).length).map (columnPatch F j)).map PlacedPatch.instruction =
        slabOps (j.val % 2 == 0) (spanLink F j)
          ((scheduleLayers F)[j.val]?.getD []) (orderAt F j.val) := by
    have elems := List.map_getElem_finRange (column F j)
    have mapped := congrArg (List.map (pieceOp (j.val % 2 == 0) (spanLink F j))) elems
    rw [List.map_map]
    change (List.finRange (column F j).length).map (fun i =>
      pieceOp (j.val % 2 == 0) (spanLink F j) (column F j)[i.val]) = _
    simpa only [List.map_map, Function.comp_def, slabOps, column] using mapped
  have fan :
      ((List.finRange (grouped F).length).reverse.map (fanPatch F)).map PlacedPatch.instruction =
        (grouped F).reverse.map (fun o => .single (fanLink F o)) := by
    have elems := List.map_getElem_finRange (grouped F)
    have mapped := congrArg (List.map (fun o => Patch.single (fanLink F o))) elems
    simpa only [fanPatch, List.map_map, Function.comp_def, List.map_reverse] using
      congrArg List.reverse mapped
  have finish :
      ((List.finRange (n + 1)).map (complementPatch F)).map PlacedPatch.instruction =
        ((List.finRange n).map fun x => .single (Base.variableLink x)) ++
          [.single Base.spareLink] := by
    simp [complementPatch, List.finRange_succ_last, List.map_map, Function.comp_def]
  simp only [placedPatches, routedProgram, List.map_append, List.map_flatMap, slab, fan, finish,
    List.append_assoc]

private def PlacedPatch.newPositions {V : Type} (p : PlacedPatch V) : List Point :=
  p.drawing.positions.drop (patchTerminalCount p.instruction)

private theorem PlacedPatch.length_newPositions {V : Type} (p : PlacedPatch V) :
    p.newPositions.length = Numbering.added p.instruction := by
  rw [PlacedPatch.newPositions, List.length_drop, p.planar.vertexCount]
  cases p.instruction <;>
    simp [patchTemplateGraph, patchTerminalCount, Patch.portCount, Patch.ports, Numbering.added,
      ExclusiveOr.slabGraph_vertices, Crossover.graph_vertices]

/-- Coordinates in compiler vertex order. Each tile contributes only its new vertices. -/
def gridVertexPositions (F : Formula n) : List Point :=
  stationPositions F ++ (placedPatches F).flatMap PlacedPatch.newPositions

private theorem length_clause (c : ℕ) : (placedClause c).positions.length = 24 := by
  rw [(placedClause_planar c).vertexCount, ThreeOr.capGraph_vertices, List.length_range]

@[simp] private theorem length_clausePositions (F : Formula n) :
    (clausePositions F).length = 24 * F.length := by
  simp [clausePositions, List.length_flatMap, length_clause, Nat.mul_comm]

@[simp] private theorem length_relayPositions (F : Formula n) :
    (relayPositions F).length = 2 * (relayNames F).length := by
  simp [relayPositions, List.length_flatMap, Nat.mul_comm]

@[simp] private theorem length_railPositions (F : Formula n) :
    (railPositions F).length = 4 * n + 4 := by
  simp [railPositions, List.length_flatMap]
  omega

private theorem length_stationPositions (F : Formula n) :
    (stationPositions F).length = 24 * F.length + 2 * (relayNames F).length + 4 * n + 4 := by
  simp [stationPositions, Nat.add_assoc]

private theorem length_patchPositions {V : Type} (ps : List (PlacedPatch V)) :
    (ps.flatMap PlacedPatch.newPositions).length =
      ((ps.map PlacedPatch.instruction).map Numbering.added).sum := by
  rw [List.length_flatMap, List.map_map]
  congr 1
  exact List.map_congr_left fun p _ => p.length_newPositions

/-- The position list has one entry for each numbered vertex of the routed graph. -/
theorem length_gridVertexPositions (F : Formula n) :
    (gridVertexPositions F).length = (numbering F).size := by
  rw [exact_size, gridVertexPositions, List.length_append, length_stationPositions,
    length_patchPositions, placedPatches_instructions]

/-- A fresh patch label indexes the corresponding internal vertex of its tile.
The offset consists of the base numbering and the sizes of preceding instructions. -/
theorem gridVertexPositions_patch (F : Formula n) {i : ℕ} (hi : i < (placedPatches F).length)
    {k : ℕ} (hk : k < Numbering.added (placedPatches F)[i].instruction) :
    let offset := (Numbering.baseNumbering F.length (relayNames F).length n).size +
      (((routedProgram F).take i).map Numbering.added).sum
    let p := (placedPatches F)[i]
    (gridVertexPositions F)[offset + k]? =
      p.drawing.positions[patchTerminalCount p.instruction + k]? := by
  dsimp only
  have hprefix : (((placedPatches F).take i).flatMap PlacedPatch.newPositions).length =
      (((routedProgram F).take i).map Numbering.added).sum := by
    rw [length_patchPositions, List.map_take, placedPatches_instructions]
  have hbase : (stationPositions F).length =
      (Numbering.baseNumbering F.length (relayNames F).length n).size := by
    rw [length_stationPositions, Numbering.base_size]
  rw [gridVertexPositions, List.getElem?_append_right (by rw [hbase]; omega), hbase,
    Nat.add_assoc, Nat.add_sub_cancel_left, ← hprefix]
  have hnew : k < (PlacedPatch.newPositions (placedPatches F)[i]).length := by
    simpa only [PlacedPatch.length_newPositions] using hk
  have hread := List.getElem_flatMap_prefix_add (placedPatches F) PlacedPatch.newPositions hi hnew
  have hflat := List.flatMap_prefix_add_lt (placedPatches F) PlacedPatch.newPositions hi hnew
  rw [List.getElem?_eq_getElem hflat, hread, ← List.getElem?_eq_getElem hnew]
  simp [PlacedPatch.newPositions, List.getElem?_drop, Nat.add_comm]

private theorem gridVertexPositions_station (F : Formula n) (i : ℕ)
    (hi : i < (stationPositions F).length) :
    (gridVertexPositions F)[i]? = (stationPositions F)[i]? := by
  simp only [gridVertexPositions, List.getElem?_append_left hi]

/-- A clause vertex retains its local coordinate at the clause's numbered block. -/
theorem gridVertexPositions_clause (F : Formula n) (c : Fin F.length) (v : Fin 24) :
    (gridVertexPositions F)[24 * c.val + v.val]? = (placedClause c.val).positions[v.val]? := by
  have h : 24 * c.val + v.val < (clausePositions F).length := by
    rw [length_clausePositions]
    omega
  rw [gridVertexPositions_station F _ (by simp [stationPositions]; omega), stationPositions,
    List.getElem?_append_left h, clausePositions, Nat.mul_comm 24]
  have hcl := List.getElem?_flatMap_mul_add (List.finRange F.length)
    (fun c => (placedClause c.val).positions) 24 (fun c _ => length_clause c.val)
    (show c.val < (List.finRange F.length).length by simp) v.isLt
  simpa only [List.getElem_finRange, Fin.val_cast] using hcl

/-- A relay's entry and exit have the two labels reserved by the host numbering. -/
theorem gridVertexPositions_relay (F : Formula n) (i : Fin (relayNames F).length) (exit : Bool) :
    (gridVertexPositions F)[24 * F.length + 2 * i.val + exit.toNat]? =
      some (relayStationPoint F i exit) := by
  have hb : exit.toNat < 2 := by cases exit <;> decide
  have h : 2 * i.val + exit.toNat < (relayPositions F).length := by
    rw [length_relayPositions]
    omega
  rw [gridVertexPositions_station F _ (by simp [stationPositions]; omega), stationPositions,
    List.getElem?_append_right (by simp; omega), length_clausePositions,
    show 24 * F.length + 2 * i.val + exit.toNat - 24 * F.length = 2 * i.val + exit.toNat by omega,
    List.getElem?_append_left h, relayPositions, Nat.mul_comm 2]
  have hr := List.getElem?_flatMap_mul_add (List.finRange (relayNames F).length)
    (fun j => [relayStationPoint F j false, relayStationPoint F j true]) 2 (by simp)
    (show i.val < (List.finRange (relayNames F).length).length by simp) hb
  cases exit <;> simpa [List.getElem_finRange] using hr

/-- Each signed variable station, including the two spare stations, contributes an entry
and an exit in host-cycle order. -/
theorem gridVertexPositions_rail (F : Formula n) (rank : Fin (2 * n + 2)) (exit : Bool) :
    (gridVertexPositions F)[24 * F.length + 2 * (relayNames F).length +
      2 * rank.val + exit.toNat]? = some (variableRailPoint F rank.val exit) := by
  have hb : exit.toNat < 2 := by cases exit <;> decide
  rw [gridVertexPositions_station F _ (by simp [stationPositions]; omega), stationPositions,
    ← List.append_assoc, List.getElem?_append_right (by simp; omega), List.length_append,
    length_clausePositions, length_relayPositions,
    show 24 * F.length + 2 * (relayNames F).length + 2 * rank.val + exit.toNat -
      (24 * F.length + 2 * (relayNames F).length) = 2 * rank.val + exit.toNat by omega,
    railPositions, Nat.mul_comm 2 rank.val]
  have hr := List.getElem?_flatMap_mul_add (List.range (2 * n + 2))
    (fun j => [variableRailPoint F j false, variableRailPoint F j true]) 2 (by simp)
    (show rank.val < (List.range (2 * n + 2)).length by simp) hb
  cases exit <;> simpa using hr

/-- The listed vertex coordinates lie in a rectangle with linear side lengths in the
number of clauses and variables. The clause caps use five columns west of the relay array. -/
theorem gridVertexPositions_bounds (F : Formula n) {p : Point} (hp : p ∈ gridVertexPositions F) :
    -5 ≤ p.1 ∧ p.1 ≤ (288 * F.length + 100 : ℕ) ∧
      0 ≤ p.2 ∧ p.2 ≤ (60 * F.length + 40 * n + 36 : ℕ) := by
  simp only [gridVertexPositions, stationPositions, clausePositions, relayPositions, railPositions,
    List.mem_append, List.mem_flatMap] at hp
  rcases hp with ((hclause | hrelay | hrail) | ⟨tile, ht, hp⟩)
  · obtain ⟨c, _, hc⟩ := hclause
    simp only [placedClause, Graph.OrthogonalDrawing.translate] at hc
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
    have h := ThreeOr.capDrawing_planar.2.1 q hq
    have hcl := c.isLt
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  · obtain ⟨i, _, hi⟩ := hrelay
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · have h := relayStationPoint_fits F i false
      dsimp only at h
      omega
    · have h := relayStationPoint_fits F i true
      dsimp only at h
      omega
  · obtain ⟨rank, hrank, hrail⟩ := hrail
    have hrank' : rank ≤ 2 * n + 1 := by
      have := List.mem_range.mp hrank
      omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrail
    have bound (exit : Bool) :
        -5 ≤ (variableRailPoint F rank exit).1 ∧
          (variableRailPoint F rank exit).1 ≤ (288 * F.length + 100 : ℕ) ∧
          0 ≤ (variableRailPoint F rank exit).2 ∧
          (variableRailPoint F rank exit).2 ≤ (60 * F.length + 40 * n + 36 : ℕ) := by
      have hx := variableRailPoint_column F rank exit
      have hy := variableRailPoint_height F rank exit hrank'
      omega
    rcases hrail with rfl | rfl
    · exact bound false
    · exact bound true
  · have hd : tile.drawing ∈ (placedPatches F).map PlacedPatch.drawing :=
      List.mem_map.mpr ⟨tile, ht, rfl⟩
    have hm : p ∈ tile.drawing.positions := List.mem_of_mem_drop hp
    rw [placedPatches_drawings] at hd
    simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hd
    rcases hd with (⟨j, _, i, _, he⟩ | ⟨i, _, he⟩) | ⟨i, _, he⟩
    · have h := (placedTile_fits F j i).1 p (he ▸ hm)
      omega
    · have h := (placedFanTile_fits F i).1 p (he ▸ hm)
      omega
    · have h := (variableComplement_fits F i).1 p (he ▸ hm)
      omega

-- With no clauses or variables, the two spare stations still have four host labels.
private example :
    (gridVertexPositions ([] : Formula 0))[3]? =
      some (variableRailPoint ([] : Formula 0) 1 true) := by
  have h := gridVertexPositions_rail ([] : Formula 0) ⟨1, by decide⟩ true
  simpa [relay_count] using h

end Cslib.Complexity.Plesnik.Layout
