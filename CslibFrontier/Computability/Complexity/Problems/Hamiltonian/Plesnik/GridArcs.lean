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
A port points to the entry of the last tile installed there.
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
  let p := op.map loc
  let t := p.port i
  let step := patchProgram g loc [op]
  let a := Numbering.program g loc num [op]
  let x := step.original t.1
  let y := step.graph.dest x t.2
  let incl := patchProgramInclusion g loc [op] after
  let final := Numbering.program g loc num ([op] ++ after)
  have xLabel : (a.encode x).val = (num.encode t.1).val :=
    Numbering.program_old_val g loc num [op] t.1
  have encoded := (install_numbered_port_arcs g num p unique live i).1
  have yLabel : (a.encode y).val = num.size + (p.entryOffset i).val := by
    change ((a.renumber step.graph).dest (a.encode x) t.2).val = _ at encoded
    simpa only [Numbering.renumber, a.left] using encoded
  have arc : ((a.encode x, t.2), a.encode y) ∈ arcs (a.renumber step.graph) := by
    simp only [mem_arcs, Numbering.renumber, a.left]
    exact ⟨(patchProgram_enabled g loc [op] t.1 t.2).trans (live i), rfl⟩
  have untouched (q : Patch V) (hq : q ∈ after) :
      (x, t.2) ∉ (q.map (step.original ∘ loc)).ports := by
    change (step.original t.1, t.2) ∉ _
    rw [← Patch.map_map, Patch.mem_ports_map_iff (fun _ _ => step.injective)]
    exact last q hq
  have persists := (mem_arcs_program_inclusion_iff g loc num [op] after x y t.2
    (Or.inr untouched)).mpr arc
  have xFinal : (final.encode (incl x)).val = (num.encode t.1).val :=
    (Numbering.program_prefix_val g loc num [op] after x).trans xLabel
  have yFinal : (final.encode (incl y)).val = num.size + (p.entryOffset i).val :=
    (Numbering.program_prefix_val g loc num [op] after y).trans yLabel
  dsimp only
  rw [← xFinal, ← yFinal, mem_listed_arc]
  exact ⟨t.2, (mem_arcs _ _ _ _).mp persists⟩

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

end Cslib.Complexity.Plesnik.Layout
