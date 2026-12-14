/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.PatchPorts
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.RoutedPorts

/-!
# Tile arcs in the Plesník grid layout

The compiler appends the internal vertices of each patch in template order.
An arc between two internal vertices of a placed tile appears in the output with the
same offset used by the grid vertex coordinates. Each tile's exit connects to the slot's
destination immediately before installation, even if later tiles replace the same slot.
A port points to the entry of the last tile installed there. The exit of each tile
points to the previous tile's entry on that slot, or to the original destination
for the first tile. Unpatched base slots keep their original arcs.
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

open SlotGraph

variable {n : ℕ}

private theorem listed_program_append {V W : Type} [DecidableEq W] (g : SlotGraph W)
    (loc : V → W) (num : Numbering W) (before after : List (Patch V)) :
    let first := patchProgram g loc before
    let firstNum := Numbering.program g loc num before
    haveI := first.decEq
    let later := patchProgram first.graph (first.original ∘ loc) after
    let laterNum := Numbering.program first.graph (first.original ∘ loc) firstNum after
    let whole := patchProgram g loc (before ++ after)
    let wholeNum := Numbering.program g loc num (before ++ after)
    listed (wholeNum.renumber whole.graph) = listed (laterNum.renumber later.graph) := by
  match before with
  | [] => rfl
  | op :: rest =>
    let step := install g (op.map loc)
    let _ := step.decEq
    exact listed_program_append step.graph (step.original ∘ loc)
      (Numbering.installNumbering g num (op.map loc)) rest after

private theorem mem_listed_program_internal_tile_arc {V W : Type} [DecidableEq W]
    (g : SlotGraph W) (num : Numbering W) (loc : V → W) (op : Patch V) (after : List (Patch V))
    (unique : Function.Injective (op.map loc).port)
    (live : ∀ i, g.enabled ((op.map loc).port i).1 ((op.map loc).port i).2 = true)
    (u v : Fin (Numbering.added op)) :
    let terminals := patchTerminalCount op
    let out := patchProgram g loc (op :: after)
    let outNum := Numbering.program g loc num (op :: after)
    (num.size + u.val, num.size + v.val) ∈ (listed (outNum.renumber out.graph)).edges ↔
      (terminals + u.val, terminals + v.val) ∈ (patchTemplateGraph op).edges := by
  let p := op.map loc
  have width : patchTerminalCount p = patchTerminalCount op := by cases op <;> rfl
  have added : Numbering.added p = Numbering.added op := by cases op <;> rfl
  have templateGraph : patchTemplateGraph op = patchTemplateGraph p := by cases op <;> rfl
  let localIndex (i : Fin (Numbering.added op)) : Fin p.templateNumbering.size :=
    ⟨patchTerminalCount op + i.val, by
      have h := i.isLt
      have hn := p.templateNumbering_size
      omega⟩
  let x := p.templateNumbering.decode (localIndex u)
  let y := p.templateNumbering.decode (localIndex v)
  let M := installPortMap g p unique
  let a := Numbering.installNumbering g num p
  let final := Numbering.program g loc num (op :: after)
  let incl := patchProgramInclusion g loc [op] after
  have fresh (i : Fin (Numbering.added op)) :
      patchTerminalCount p ≤
        (p.templateNumbering.encode (p.templateNumbering.decode (localIndex i))).val := by
    rw [p.templateNumbering.right, width]
    exact Nat.le_add_right _ _
  have installedLabel (i : Fin (Numbering.added op)) :
      (a.encode (M.point (p.templateNumbering.decode (localIndex i)))).val = num.size + i.val := by
    have hi := (installPortMap_fresh g num p unique _ false (fresh i)).2.2
    simpa only [p.templateNumbering.right, localIndex, width, Nat.add_sub_cancel_left] using hi
  have finalLabel (i : Fin (Numbering.added op)) :
      (final.encode (incl (M.point (p.templateNumbering.decode (localIndex i))))).val =
        num.size + i.val :=
    (Numbering.program_prefix_val g loc num [op] after _).trans (installedLabel i)
  dsimp only
  rw [templateGraph, patchTemplateGraph_eq_listed, ← finalLabel u, ← finalLabel v]
  change ((final.encode (incl (M.point x))).val, (final.encode (incl (M.point y))).val) ∈
      (listed (final.renumber (patchProgram g loc ([op] ++ after)).graph)).edges ↔
    ((localIndex u).val, (localIndex v).val) ∈
      (listed (p.templateNumbering.renumber p.template.graph)).edges
  simp only [mem_listed_arc, SlotGraph.adj, ← mem_arcs]
  apply exists_congr
  intro b
  have persists := mem_arcs_program_inclusion_iff g loc num [op] after (M.point x) (M.point y) b
    (Or.inl (by
      change num.size ≤ (a.encode (M.point x)).val
      exact (installedLabel u).symm ▸ Nat.le_add_right _ _))
  refine persists.trans ?_
  change ((a.encode (M.point x), b), a.encode (M.point y)) ∈
    arcs (a.renumber (install g p).graph) ↔ _
  rw [mem_arcs, mem_arcs]
  simp only [Numbering.renumber, a.left]
  have ha : Function.Injective a.encode :=
    (show Function.LeftInverse _ _ from a.left).injective
  have hp : Function.Injective p.templateNumbering.encode :=
    (show Function.LeftInverse _ _ from p.templateNumbering.left).injective
  have rightLabel : p.templateNumbering.encode y = localIndex v := p.templateNumbering.right _
  rw [← rightLabel, ha.eq_iff, hp.eq_iff]
  obtain ⟨validX, bit, _⟩ := installPortMap_fresh g num p unique x b (fresh u)
  have ⟨hd, en⟩ := installPortMap_agrees g p unique live
  have h := hd (x, b) validX
  have ev := en (x, b) validX
  simp only [PortMap.tag, bit] at h ev
  rw [ev, h]
  exact and_congr_right fun _ =>
    ⟨installPortMap_point_eq_internal g num p unique (fresh v), congrArg M.point⟩

/-- The edges between internal vertices of a placed tile appear exactly at that tile's
offset in the compiler output. The same offset is used in `gridVertexPositions_patch`. -/
theorem mem_directedGraph_internal_tile_arc_iff (F : Formula n) {i : ℕ}
    (hi : i < (placedPatches F).length)
    (u v : Fin (Numbering.added (placedPatches F)[i].instruction)) :
    let op := (placedPatches F)[i].instruction
    let terminals := patchTerminalCount op
    let offset := (Numbering.baseNumbering F.length (relayNames F).length n).size +
      (((routedProgram F).take i).map Numbering.added).sum
    (offset + u.val, offset + v.val) ∈ (directedGraph F).edges ↔
      (terminals + u.val, terminals + v.val) ∈ (patchTemplateGraph op).edges := by
  dsimp only
  let ops := routedProgram F
  let p := (placedPatches F)[i].instruction
  have ho : i < ops.length := by
    change i < (routedProgram F).length
    rw [← placedPatches_instructions, List.length_map]
    exact hi
  have hp : ops[i] = p := by
    simp only [ops, ← placedPatches_instructions, List.getElem_map, p]
  have plan : ops = ops.take i ++ p :: ops.drop (i + 1) := by
    rw [← List.singleton_append, ← List.append_assoc, ← hp,
      ← List.take_succ_eq_append_getElem ho, List.take_append_drop]
  have mem : p ∈ ops := hp ▸ List.getElem_mem ho
  let g := Base.base F.length (relayNames F).length n
  let num := Numbering.baseNumbering F.length (relayNames F).length n
  let before := ops.take i
  let first := patchProgram g Base.vertex before
  let firstNum := Numbering.program g Base.vertex num before
  let _ := first.decEq
  have ⟨unique, live⟩ := routedProgram_relocated_ports F before mem
  have hArc := mem_listed_program_internal_tile_arc first.graph firstNum
    (first.original ∘ Base.vertex) p (ops.drop (i + 1)) unique live u v
  have hOffset : firstNum.size = num.size + ((before.map Numbering.added).sum) :=
    Numbering.program_size g Base.vertex num before
  change _ ∈ (listed ((Numbering.program g Base.vertex num ops).renumber
    (patchProgram g Base.vertex ops).graph)).edges ↔ _
  rw [plan, listed_program_append]
  simpa only [hOffset] using hArc

/-- A patch exit in the complete numbered program points to the port's prior destination.
Later patches can replace that port again, while the arc out of this exit persists. -/
theorem mem_listed_program_head_port_exit {V W : Type} [DecidableEq W]
    (g : SlotGraph W) (num : Numbering W) (loc : V → W) (op : Patch V) (after : List (Patch V))
    (unique : Function.Injective (op.map loc).port)
    (live : ∀ i, g.enabled ((op.map loc).port i).1 ((op.map loc).port i).2 = true)
    (i : Fin (op.map loc).portCount) :
    let p := op.map loc
    let t := p.port i
    let out := patchProgram g loc (op :: after)
    let outNum := Numbering.program g loc num (op :: after)
    (num.size + (p.exitOffset i).val, (num.encode (g.dest t.1 t.2)).val) ∈
      (listed (outNum.renumber out.graph)).edges := by
  let p := op.map loc
  let t := p.port i
  let step := patchProgram g loc [op]
  let a := Numbering.program g loc num [op]
  let exit : Fin a.size := ⟨num.size + (p.exitOffset i).val, by
    change num.size + (p.exitOffset i).val < (Numbering.installNumbering g num p).size
    rw [Numbering.install_size]
    exact Nat.add_lt_add_left (p.exitOffset i).isLt _⟩
  let x := a.decode exit
  let y := step.original (g.dest t.1 t.2)
  let incl := patchProgramInclusion g loc [op] after
  let final := Numbering.program g loc num ([op] ++ after)
  obtain ⟨_, enabled, dest⟩ := install_numbered_port_arcs g num p unique live i
  have xLabel : (a.encode x).val = num.size + (p.exitOffset i).val :=
    congrArg Fin.val (a.right exit)
  have yLabel : (a.encode y).val = (num.encode (g.dest t.1 t.2)).val :=
    Numbering.program_old_val g loc num [op] _
  have arc : ((a.encode x, true), a.encode y) ∈ arcs (a.renumber step.graph) := by
    rw [mem_arcs, show a.encode x = exit from a.right exit]
    exact ⟨enabled, Fin.ext (dest.trans yLabel.symm)⟩
  have fresh : num.size ≤ (a.encode x).val := xLabel ▸ Nat.le_add_right _ _
  have persists := (mem_arcs_program_inclusion_iff g loc num [op] after x y true
    (Or.inl fresh)).mpr arc
  have xFinal : (final.encode (incl x)).val = num.size + (p.exitOffset i).val :=
    (Numbering.program_prefix_val g loc num [op] after x).trans xLabel
  have yFinal : (final.encode (incl y)).val = (num.encode (g.dest t.1 t.2)).val :=
    (Numbering.program_prefix_val g loc num [op] after y).trans yLabel
  dsimp only
  rw [← xFinal, ← yFinal, mem_listed_arc]
  exact ⟨true, (mem_arcs _ _ _ _).mp persists⟩

/-- A head patch's entry remains the destination of its original port when the suffix
leaves that slot untouched. -/
private theorem program_head_port_destination {V W : Type} [DecidableEq W]
    (g : SlotGraph W) (num : Numbering W) (loc : V → W) (op : Patch V) (after : List (Patch V))
    (unique : Function.Injective (op.map loc).port)
    (live : ∀ i, g.enabled ((op.map loc).port i).1 ((op.map loc).port i).2 = true)
    (i : Fin (op.map loc).portCount)
    (last : ∀ q ∈ after, (op.map loc).port i ∉ (q.map loc).ports) :
    let p := op.map loc
    let t := p.port i
    let out := patchProgram g loc (op :: after)
    let outNum := Numbering.program g loc num (op :: after)
    (outNum.encode (out.graph.dest (out.original t.1) t.2)).val =
      num.size + (p.entryOffset i).val := by
  let p := op.map loc
  let t := p.port i
  let step := patchProgram g loc [op]
  let x := step.original t.1
  have untouched (q : Patch V) (hq : q ∈ after) :
      (x, t.2) ∉ (q.map (step.original ∘ loc)).ports := by
    change (step.original t.1, t.2) ∉ _
    rw [← Patch.map_map, Patch.mem_ports_map_iff (fun _ _ => step.injective)]
    exact last q hq
  have dest := patchProgramInclusion_dest_of_not_replaced g loc [op] after (x, t.2) untouched
  change ((Numbering.program g loc num ([op] ++ after)).encode
    ((patchProgram g loc ([op] ++ after)).graph.dest
      ((patchProgram g loc ([op] ++ after)).original t.1) t.2)).val = _
  rw [← patchProgramInclusion_original g loc [op] after, dest, Numbering.program_prefix_val]
  have entry := (install_numbered_port_arcs g num p unique live i).1
  let a := Numbering.program g loc num [op]
  change ((a.renumber step.graph).dest (a.encode x) t.2).val = _ at entry
  simpa only [Numbering.renumber, a.left] using entry

private theorem mem_listed_program_old_slot {V W : Type} [DecidableEq W]
    (g : SlotGraph W) (num : Numbering W) (loc : V → W) (ops : List (Patch V))
    (t : Tag W) (enabled : g.enabled t.1 t.2 = true) :
    let out := patchProgram g loc ops
    let a := Numbering.program g loc num ops
    ((num.encode t.1).val, (a.encode (out.graph.dest (out.original t.1) t.2)).val) ∈
      (listed (a.renumber out.graph)).edges := by
  let out := patchProgram g loc ops
  let a := Numbering.program g loc num ops
  change ((num.encode t.1).val, _) ∈ (listed (a.renumber out.graph)).edges
  rw [← Numbering.program_old_val g loc num ops t.1, mem_listed_arc]
  refine ⟨t.2, ?_, ?_⟩
  · change out.graph.enabled (a.decode (a.encode (out.original t.1))) t.2 = true
    rw [a.left]
    exact (patchProgram_enabled g loc ops t.1 t.2).trans enabled
  · change a.encode (out.graph.dest (a.decode (a.encode (out.original t.1))) t.2) = _
    rw [a.left]

/-- An original port points to the head patch's entry in the complete numbered program
if no later patch replaces that same slot. -/
theorem mem_listed_program_head_port_entry {V W : Type} [DecidableEq W]
    (g : SlotGraph W) (num : Numbering W) (loc : V → W) (op : Patch V) (after : List (Patch V))
    (unique : Function.Injective (op.map loc).port)
    (live : ∀ i, g.enabled ((op.map loc).port i).1 ((op.map loc).port i).2 = true)
    (i : Fin (op.map loc).portCount)
    (last : ∀ q ∈ after, (op.map loc).port i ∉ (q.map loc).ports) :
    let p := op.map loc
    let t := p.port i
    let out := patchProgram g loc (op :: after)
    let outNum := Numbering.program g loc num (op :: after)
    ((num.encode t.1).val, num.size + (p.entryOffset i).val) ∈
      (listed (outNum.renumber out.graph)).edges := by
  have edge := mem_listed_program_old_slot g num loc (op :: after) ((op.map loc).port i) (live i)
  dsimp only at edge
  rw [program_head_port_destination g num loc op after unique live i last] at edge
  exact edge

private theorem program_append_old_destination {V W : Type} [DecidableEq W] (g : SlotGraph W)
    (loc : V → W) (num : Numbering W) (before after : List (Patch V)) (t : Tag W) :
    let first := patchProgram g loc before
    let firstNum := Numbering.program g loc num before
    haveI := first.decEq
    let later := patchProgram first.graph (first.original ∘ loc) after
    let laterNum := Numbering.program first.graph (first.original ∘ loc) firstNum after
    let whole := patchProgram g loc (before ++ after)
    let wholeNum := Numbering.program g loc num (before ++ after)
    (wholeNum.encode (whole.graph.dest (whole.original t.1) t.2)).val =
      (laterNum.encode (later.graph.dest (later.original (first.original t.1)) t.2)).val := by
  match before with
  | [] => rfl
  | op :: rest =>
    let step := install g (op.map loc)
    let _ := step.decEq
    exact program_append_old_destination step.graph (step.original ∘ loc)
      (Numbering.installNumbering g num (op.map loc)) rest after (step.original t.1, t.2)

private def mappedPortIndex {V W : Type} (op : Patch V) (f : V → W) (i : Fin op.portCount) :
    Fin (op.map f).portCount :=
  ⟨i.val, by simpa only [Patch.portCount, Patch.ports_map, List.length_map] using i.isLt⟩

private theorem patch_port_map {V W : Type} (op : Patch V) (f : V → W) (i : Fin op.portCount) :
    let j := mappedPortIndex op f i
    (op.map f).port j = (f (op.port i).1, (op.port i).2) ∧
      ((op.map f).entryOffset j).val = (op.entryOffset i).val ∧
      ((op.map f).exitOffset j).val = (op.exitOffset i).val := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [mappedPortIndex, Patch.port, Patch.ports_map, List.getElem_map]
    rfl
  all_goals cases op <;> rfl

-- Both boundary facts use the same relocated port and numbering of the prefix.
private theorem routedProgram_port_arcs (F : Formula n)
    (before after : List (Patch (Name F))) (op : Patch (Name F))
    (hop : op ∈ routedProgram F) (i : Fin op.portCount) :
    let g := Base.base F.length (relayNames F).length n
    let a := Numbering.baseNumbering F.length (relayNames F).length n
    let first := patchProgram g Base.vertex before
    let firstNum := Numbering.program g Base.vertex a before
    let t := op.port i
    let ops := before ++ op :: after
    let out := patchProgram g Base.vertex ops
    let num := Numbering.program g Base.vertex a ops
    let offset := a.size + (before.map Numbering.added).sum
    ((∀ q ∈ after, t ∉ q.ports) →
      (num.encode (out.graph.dest (out.original (Base.vertex t.1)) t.2)).val =
        offset + (op.entryOffset i).val) ∧
    (offset + (op.exitOffset i).val,
      (firstNum.encode (first.graph.dest (first.original (Base.vertex t.1)) t.2)).val) ∈
        (listed (num.renumber out.graph)).edges := by
  let g := Base.base F.length (relayNames F).length n
  let a := Numbering.baseNumbering F.length (relayNames F).length n
  let first := patchProgram g Base.vertex before
  let num := Numbering.program g Base.vertex a before
  let _ := first.decEq
  let loc := first.original ∘ Base.vertex
  let j := mappedPortIndex op loc i
  obtain ⟨tag, entry, exit⟩ := patch_port_map op loc i
  change (op.map loc).port j = (loc (op.port i).1, (op.port i).2) at tag
  change ((op.map loc).entryOffset j).val = (op.entryOffset i).val at entry
  change ((op.map loc).exitOffset j).val = (op.exitOffset i).val at exit
  have ⟨unique, live⟩ := routedProgram_relocated_ports F before hop
  have size : num.size = a.size + (before.map Numbering.added).sum :=
    Numbering.program_size g Base.vertex a before
  let later := patchProgram first.graph loc (op :: after)
  let laterNum := Numbering.program first.graph loc num (op :: after)
  dsimp only
  constructor
  · intro last
    have loc_inj : Function.Injective loc := fun _ _ e => Base.vertex_inj (first.injective e)
    have keep (q : Patch (Name F)) (hq : q ∈ after) :
        (op.map loc).port j ∉ (q.map loc).ports := by
      rw [tag, Patch.mem_ports_map_iff loc_inj]
      exact last q hq
    have dst := program_head_port_destination first.graph num loc op after unique live j keep
    refine (program_append_old_destination g Base.vertex a before (op :: after)
      (Base.vertex (op.port i).1, (op.port i).2)).trans ?_
    change (laterNum.encode (later.graph.dest (later.original (loc (op.port i).1))
      (op.port i).2)).val = a.size + (before.map Numbering.added).sum + (op.entryOffset i).val
    simpa only [tag, entry, size] using dst
  · have edge := mem_listed_program_head_port_exit first.graph num loc op after unique live j
    rw [listed_program_append]
    change (a.size + (before.map Numbering.added).sum + (op.exitOffset i).val,
      (num.encode (first.graph.dest (loc (op.port i).1) (op.port i).2)).val) ∈
        (listed (laterNum.renumber later.graph)).edges
    simpa only [tag, exit, size] using edge

/-- Two consecutive patches on a slot are joined by the arc from the newer tile's
exit to the older tile's entry. Instructions between them can replace other slots. -/
theorem mem_directedGraph_tile_exit_to_entry (F : Formula n)
    (before between after : List (Patch (Name F))) (older newer : Patch (Name F))
    (plan : routedProgram F = (before ++ older :: between) ++ newer :: after)
    (i : Fin older.portCount) (j : Fin newer.portCount) (same : newer.port j = older.port i)
    (adjacent : ∀ q ∈ between, older.port i ∉ q.ports) :
    let a := Numbering.baseNumbering F.length (relayNames F).length n
    (a.size + ((before ++ older :: between).map Numbering.added).sum + (newer.exitOffset j).val,
      a.size + (before.map Numbering.added).sum + (older.entryOffset i).val) ∈
        (directedGraph F).edges := by
  have ho : older ∈ routedProgram F := by simp [plan]
  have hn : newer ∈ routedProgram F := by simp [plan]
  have edge := (routedProgram_port_arcs F (before ++ older :: between) after newer hn j).2
  have dest := (routedProgram_port_arcs F before between older ho i).1 adjacent
  rw [same, dest] at edge
  let g := Base.base F.length (relayNames F).length n
  let a := Numbering.baseNumbering F.length (relayNames F).length n
  change _ ∈ (listed ((Numbering.program g Base.vertex a (routedProgram F)).renumber
    (patchProgram g Base.vertex (routedProgram F)).graph)).edges
  rw [plan]
  exact edge

/-- If no earlier patch uses the port, the first tile's exit reaches the destination
of the original skeleton slot. -/
theorem mem_directedGraph_tile_exit_to_base (F : Formula n)
    (before after : List (Patch (Name F))) (op : Patch (Name F))
    (plan : routedProgram F = before ++ op :: after)
    (i : Fin op.portCount) (first : ∀ q ∈ before, op.port i ∉ q.ports) :
    let g := Base.base F.length (relayNames F).length n
    let a := Numbering.baseNumbering F.length (relayNames F).length n
    let t := op.port i
    (a.size + (before.map Numbering.added).sum + (op.exitOffset i).val,
      (a.encode (g.dest (Base.vertex t.1) t.2)).val) ∈ (directedGraph F).edges := by
  let g := Base.base F.length (relayNames F).length n
  let a := Numbering.baseNumbering F.length (relayNames F).length n
  let t := op.port i
  let v : Tag (Base.Vertex F.length (relayNames F).length n) := (Base.vertex t.1, t.2)
  have keep (q : Patch (Name F)) (hq : q ∈ before) : v ∉ (q.map Base.vertex).ports :=
    fun h => first q hq ((q.mem_ports_map_iff (fun _ _ e => Base.vertex_inj e) t).mp h)
  have dest := Numbering.program_old_dest_of_not_replaced g Base.vertex a before v keep
  have hop : op ∈ routedProgram F := by simp [plan]
  have edge := (routedProgram_port_arcs F before after op hop i).2
  let out := patchProgram g Base.vertex before
  let num := Numbering.program g Base.vertex a before
  change ((num.renumber out.graph).dest (num.encode (out.original v.1)) v.2).val = _ at dest
  simp only [Numbering.renumber, num.left] at dest
  rw [dest] at edge
  change _ ∈ (listed ((Numbering.program g Base.vertex a (routedProgram F)).renumber
    (patchProgram g Base.vertex (routedProgram F)).graph)).edges
  rw [plan]
  exact edge

/-- The original skeleton slot leads to the last tile that replaces it. -/
theorem mem_directedGraph_base_to_tile_entry (F : Formula n)
    (before after : List (Patch (Name F))) (op : Patch (Name F))
    (plan : routedProgram F = before ++ op :: after)
    (i : Fin op.portCount) (last : ∀ q ∈ after, op.port i ∉ q.ports) :
    let a := Numbering.baseNumbering F.length (relayNames F).length n
    ((a.encode (Base.vertex (op.port i).1)).val,
      a.size + (before.map Numbering.added).sum + (op.entryOffset i).val) ∈
        (directedGraph F).edges := by
  let g := Base.base F.length (relayNames F).length n
  let a := Numbering.baseNumbering F.length (relayNames F).length n
  let t := op.port i
  have hop : op ∈ routedProgram F := by simp [plan]
  have edge := mem_listed_program_old_slot g a Base.vertex (before ++ op :: after)
    (Base.vertex t.1, t.2) (Base.branch_enabled t.1 t.2)
  have dest := (routedProgram_port_arcs F before after op hop i).1 last
  dsimp only at edge dest
  rw [dest] at edge
  change _ ∈ (listed ((Numbering.program g Base.vertex a (routedProgram F)).renumber
    (patchProgram g Base.vertex (routedProgram F)).graph)).edges
  rw [plan]
  exact edge

/-- A base arc at a slot unused by the routed patches retains both original endpoint labels. -/
theorem mem_directedGraph_unpatched_slot (F : Formula n)
    (t : Tag (Base.Vertex F.length (relayNames F).length n))
    (enabled : (Base.base F.length (relayNames F).length n).enabled t.1 t.2 = true)
    (unchanged : ∀ op ∈ routedProgram F, t ∉ (op.map Base.vertex).ports) :
    let g := Base.base F.length (relayNames F).length n
    let a := Numbering.baseNumbering F.length (relayNames F).length n
    ((a.encode t.1).val, (a.encode (g.dest t.1 t.2)).val) ∈ (directedGraph F).edges := by
  let g := Base.base F.length (relayNames F).length n
  let a := Numbering.baseNumbering F.length (relayNames F).length n
  let out := patchProgram g Base.vertex (routedProgram F)
  let num := Numbering.program g Base.vertex a (routedProgram F)
  have edge := mem_listed_program_old_slot g a Base.vertex (routedProgram F) t enabled
  have dest := Numbering.program_old_dest_of_not_replaced g Base.vertex a (routedProgram F)
    t unchanged
  change ((num.renumber out.graph).dest (num.encode (out.original t.1)) t.2).val = _ at dest
  simp only [Numbering.renumber, num.left] at dest
  dsimp only at edge
  rw [dest] at edge
  exact edge

/-- An arc internal to the opened clause cap appears at the corresponding clause labels. -/
theorem mem_directedGraph_clause_cap_arc (F : Formula n) (c : Fin F.length) {u v : Fin 24}
    (arc : v ∈ ThreeOr.capNext u) :
    (24 * c.val + u.val, 24 * c.val + v.val) ∈ (directedGraph F).edges := by
  obtain ⟨internal, b, enabled, dest, slot⟩ := (ThreeOr.mem_capNext_iff u v).mp arc
  let r := (relayNames F).length
  let loc := Station.atCell (V := Fin 24) (W := Base.Middle r n) F.length c
  let g := Base.base F.length r n
  have live : g.enabled (loc u) b = true := by
    simpa only [g, loc, Base.base, Station.close, Station.enabled_atCell] using enabled
  have unchanged (op : Patch (Name F)) (hop : op ∈ routedProgram F) :
      (loc u, b) ∉ (op.map Base.vertex).ports := by
    rw [Patch.ports_map]
    intro mem
    obtain ⟨tag, htag, eq⟩ := List.mem_map.mp mem
    obtain ⟨i, name, site⟩ := Base.vertex_eq_clause (congrArg Prod.fst eq)
    rcases slot with rfl | avoid
    · apply routedProgram_literal_alternate_unused F c i
      refine List.mem_flatMap.mpr ⟨op, hop, ?_⟩
      have bit : tag.2 = true := congrArg Prod.snd eq
      have tag_eq : tag = (.literal c i, true) := Prod.ext name bit
      exact tag_eq ▸ htag
    · exact avoid i site
  have target : g.dest (loc u) b = loc v := by
    dsimp only [g, loc, Base.base]
    rw [Station.close_dest_atCell _ _ _ _ _ _ internal, dest]
  have edge := mem_directedGraph_unpatched_slot F (loc u, b) live unchanged
  change (((Numbering.baseNumbering F.length r n).encode (loc u)).val,
    ((Numbering.baseNumbering F.length r n).encode (g.dest (loc u) b)).val) ∈ _ at edge
  rwa [target, Numbering.encode_baseClauseVertex, Numbering.encode_baseClauseVertex] at edge

-- Reusing both slots of a relay in a second patch preserves the orientation of the first tile.
private example :
    let g := doubleStation.close
    let op : Patch (Fin 2) := .single ((0, false), (0, true))
    let base := Numbering.fin 2
    let out := patchProgram g id [op, op]
    let num := Numbering.program g id base [op, op]
    (2, 6) ∈ (listed (num.renumber out.graph)).edges ∧
      (6, 2) ∉ (listed (num.renumber out.graph)).edges := by
  let g := doubleStation.close
  let op : Patch (Fin 2) := .single ((0, false), (0, true))
  have unique : Function.Injective (op.map id).port := by decide
  have live : ∀ i, g.enabled ((op.map id).port i).1 ((op.map id).port i).2 = true := by decide
  have tile := mem_listed_program_internal_tile_arc g (Numbering.fin 2) id op [op] unique live
  refine ⟨(tile ⟨0, by decide⟩ ⟨4, by decide⟩).mpr ?_, ?_⟩
  · change (4, 8) ∈ ExclusiveOr.slabGraph.edges
    rw [ExclusiveOr.slabGraph_eq_listed]
    exact (@mem_listed_arc 12 _ 4 8).mpr ⟨false, rfl, rfl⟩
  · intro h
    have bad := (tile ⟨4, by decide⟩ ⟨0, by decide⟩).mp h
    change (8, 4) ∈ ExclusiveOr.slabGraph.edges at bad
    rw [ExclusiveOr.slabGraph_eq_listed] at bad
    rcases (@mem_listed_arc 12 _ 8 4).mp bad with ⟨b, _, eq⟩
    cases b <;> contradiction

-- The later tile's exit targets the earlier tile's entry when both replace that slot.
private example :
    let g := doubleStation.close
    let op : Patch (Fin 2) := .single ((0, false), (0, true))
    let out := patchProgram g id [op, op]
    let num := Numbering.program g id (Numbering.fin 2) [op, op]
    (0, 10) ∈ (listed (num.renumber out.graph)).edges ∧
      (13, 2) ∈ (listed (num.renumber out.graph)).edges ∧
      (5, 1) ∈ (listed (num.renumber out.graph)).edges := by
  let g := doubleStation.close
  let op : Patch (Fin 2) := .single ((0, false), (0, true))
  let base := Numbering.fin 2
  let first := patchProgram g id [op]
  let firstNum := Numbering.program g id base [op]
  let _ := first.decEq
  let loc := first.original ∘ id
  have unique : Function.Injective (op.map id).port := by decide
  have live : ∀ i, g.enabled ((op.map id).port i).1 ((op.map id).port i).2 = true := by decide
  have unique' : Function.Injective (op.map loc).port := by decide
  have live' : ∀ i, first.graph.enabled ((op.map loc).port i).1 ((op.map loc).port i).2 = true :=
    by decide
  exact ⟨mem_listed_program_head_port_entry first.graph firstNum loc op [] unique' live'
      ⟨0, by decide⟩ (by simp),
    mem_listed_program_head_port_exit first.graph firstNum loc op [] unique' live' ⟨0, by decide⟩,
    mem_listed_program_head_port_exit g base id op [op] unique live ⟨0, by decide⟩⟩

-- In a clause with three copies of one literal, the middle fan tile exits to the
-- tile for the last occurrence, as both replace the positive variable's alternate slot.
private example :
    let F : Formula 1 := [fun _ => (0, true)]
    let before := (List.finRange (columns F)).flatMap fun k =>
      slabOps (k.val % 2 == 0) (spanLink F k)
        ((scheduleLayers F)[k.val]?.getD []) (orderAt F k.val)
    let a := Numbering.baseNumbering F.length (relayNames F).length 1
    let fanOffset := a.size + (before.map Numbering.added).sum
    (fanOffset + 12, fanOffset + 7) ∈ (directedGraph F).edges := by
  intro F before a fanOffset
  let older : Patch (Name F) := .single (fanLink F (⟨0, by decide⟩, 2))
  let newer : Patch (Name F) := .single (fanLink F (⟨0, by decide⟩, 1))
  let after : List (Patch (Name F)) :=
    [.single (fanLink F (⟨0, by decide⟩, 0)), .single (Base.variableLink 0), .single Base.spareLink]
  have plan : routedProgram F = (before ++ [older]) ++ newer :: after := by
    change ((before ++ (grouped F).reverse.map (fun o => .single (fanLink F o))) ++ _) ++ _ =
      (before ++ [older]) ++ newer :: after
    simp only [List.append_assoc]
    rfl
  have edge := mem_directedGraph_tile_exit_to_entry F before [] after older newer plan
    ⟨1, by decide⟩ ⟨1, by decide⟩ rfl (by simp)
  change (a.size + ((before ++ [older]).map Numbering.added).sum + 4,
    a.size + (before.map Numbering.added).sum + 7) ∈ _ at edge
  simpa only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, older, Numbering.added, Nat.add_zero, Nat.add_assoc, fanOffset] using edge

end Cslib.Complexity.Plesnik.Layout
