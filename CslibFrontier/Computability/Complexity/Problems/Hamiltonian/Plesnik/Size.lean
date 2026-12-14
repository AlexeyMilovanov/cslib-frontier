/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Numbering
import CslibFrontier.Foundations.Data.List.Counting

/-!
# Vertex and arc counts for the routed graph

Adapted from Luka Uljaj's rolling-die-np, commit
e66bec0db4b21567cfb6b5411a1b718ccc0cec54, DiceReduction/PlesnikSize.lean.
-/

public section

namespace Cslib.Complexity.Plesnik

variable {A V : Type} {m n k : ℕ}
open SlotGraph

namespace Layout

private theorem slab_length (mirror : Bool) (join : A → Coupling V)
    (ks : List Nat) (xs : List A) :
    (slabOps mirror join ks xs).length ≤ xs.length := by
  simp only [slabOps, List.length_map]
  calc
    (columnPieces ks xs).length ≤ ((columnPieces ks xs).flatMap ColumnPiece.before).length := by
      induction columnPieces ks xs with
      | nil => simp
      | cons p ps ih =>
        cases p <;> simp [ColumnPiece.before] at * <;> omega
    _ = _ := congrArg List.length (columnPieces_before ks xs)

private theorem occurrence_count (F : Formula n) : (occurrences F).length = (3 * F.length) := by
  simp [occurrences, List.length_flatMap, List.map_const', Nat.mul_comm]

theorem program_length (F : Formula n) :
    (routedProgram F).length ≤ columns F * (3 * F.length) + (3 * F.length) + n + 1 := by
  let ops := fun j : Fin (columns F) =>
    slabOps (j.val % 2 == 0) (spanLink F j) ((scheduleLayers F)[j.val]?.getD []) (orderAt F j.val)
  have bound (j) : (ops j).length ≤ (3 * F.length) := by
    have eq : (orderAt F j.val).length = (3 * F.length) := (route_perm _ _).length_eq.trans
      (occurrence_count F)
    rw [←eq];exact slab_length _ _ _ _
  have union := List.length_flatMap_le (l := List.finRange (columns F))
    (fun j _ => bound j)
  have targets := (grouped_perm F).length_eq.trans (occurrence_count F)
  simp only [List.length_finRange] at union
  dsimp only [ops] at union
  simp only [routedProgram, List.length_append, List.length_map, List.length_reverse,
    List.length_finRange, targets, List.length_singleton]
  omega

/-- A polynomial in the two explicit input parameters, the number of variable
    names and the number of three-literal clauses. -/
@[expose] def vertexBound (n m : Nat) :=
  let lanes := 3 * m
  let relays := (2 * lanes + 1) * lanes
  24 * m + 2 * relays + 4 * n + 4 + 56 * (relays + lanes + n + 1)

theorem numbered_vertex_bound (F : Formula n) : (numbering F).size ≤ vertexBound n F.length := by
  have sum (ops : List (Patch (Name F))) : (ops.map Numbering.added).sum ≤ 56 * ops.length := by
    induction ops with
    | nil => simp
    | cons op rest ih => cases op <;> simp [Numbering.added, Nat.mul_succ] <;> omega
  let lanes := 3 * F.length
  let relays := (2 * lanes + 1) * lanes
  have hcols : columns F = 2 * lanes + 1 := columns_eq F
  have hcount : (relayNames F).length = relays :=
    (relay_count F).trans (congrArg (· * lanes) hcols)
  have hlen : (routedProgram F).length ≤ relays + lanes + n + 1 := by
    have h := program_length F
    change (routedProgram F).length ≤ columns F * lanes + lanes + n + 1 at h
    calc
      _ ≤ columns F * lanes + lanes + n + 1 := h
      _ = _ := congrArg (fun c => c * lanes + lanes + n + 1) hcols
  have hsum := (sum _).trans (Nat.mul_le_mul_left 56 hlen)
  change _ ≤ 24 * F.length + 2 * relays + 4 * n + 4 + 56 * (relays + lanes + n + 1)
  rw [exact_size]
  omega

/-- The emitted directed arc list retains the slot, and hence parallel arcs,
    as well as both numeric endpoints. No undecidable graph search is used. -/
@[expose] def arcs (g : SlotGraph (Fin k)) : List ((Fin k × Bool) × Fin k) :=
  (List.finRange k).flatMap fun u =>
    ([false, true].filter (fun b => g.enabled u b)).map (fun b => ((u, b), g.dest u b))

theorem mem_arcs (g : SlotGraph (Fin k)) (u v : Fin k) (b : Bool) :
    ((u, b), v) ∈ arcs g ↔ g.enabled u b = true ∧ g.dest u b = v := by
  constructor
  · intro mem
    obtain ⟨x, _, more⟩ := List.mem_flatMap.mp mem
    obtain ⟨s, stored, e⟩ := List.mem_map.mp more
    cases e; exact ⟨(List.mem_filter.mp stored).2, rfl⟩
  · rintro ⟨en, rfl⟩
    exact List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
      List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨by cases b <;> simp, en⟩, rfl⟩⟩

/-- An arc in the prefix persists after the suffix when the suffix leaves its source slot
untouched or the prefix introduced its source. -/
theorem mem_arcs_program_inclusion_iff {V W : Type} [DecidableEq W]
    (g : SlotGraph W) (loc : V → W) (num : Numbering W) (before after : List (Patch V))
    (u v : (patchProgram g loc before).Vertex) (b : Bool)
    (keep : num.size ≤ ((Numbering.program g loc num before).encode u).val ∨
      ∀ op ∈ after, (u, b) ∉ (op.map ((patchProgram g loc before).original ∘ loc)).ports) :
    let first := patchProgram g loc before
    let whole := patchProgram g loc (before ++ after)
    let firstNum := Numbering.program g loc num before
    let wholeNum := Numbering.program g loc num (before ++ after)
    let incl := patchProgramInclusion g loc before after
    ((wholeNum.encode (incl u), b), wholeNum.encode (incl v)) ∈
        arcs (wholeNum.renumber whole.graph) ↔
      ((firstNum.encode u, b), firstNum.encode v) ∈ arcs (firstNum.renumber first.graph) := by
  dsimp only
  simp only [mem_arcs, Numbering.renumber, Numbering.left]
  rw [patchProgramInclusion_enabled]
  have hd := keep.elim
    (Numbering.program_prefix_fresh_dest g loc num before after (u, b))
    (patchProgramInclusion_dest_of_not_replaced g loc before after (u, b))
  rw [hd]
  have numInj (xs : List (Patch V)) :
      Function.Injective (Numbering.program g loc num xs).encode :=
    (show Function.LeftInverse _ _ from (Numbering.program g loc num xs).left).injective
  rw [(numInj (before ++ after)).eq_iff,
    (patchProgramInclusion_injective g loc before after).eq_iff, (numInj before).eq_iff]

-- A later XOR rewrites the same original slots and leaves the first tile's internal arc.
private example :
    let g := doubleStation.close
    let op : Patch (Fin 2) := .single ((0, false), (0, true))
    let oldNum := Numbering.fin 2
    let num := Numbering.program g id oldNum [op, op]
    ((⟨2, by decide⟩, false), ⟨6, by decide⟩) ∈
      arcs (num.renumber (patchProgram g id [op, op]).graph) := by
  let g := doubleStation.close
  let op : Patch (Fin 2) := .single ((0, false), (0, true))
  let oldNum := Numbering.fin 2
  let u : (patchProgram g id [op]).Vertex := Sum.inr (0 : Fin 8)
  let v : (patchProgram g id [op]).Vertex := Sum.inr (4 : Fin 8)
  exact (mem_arcs_program_inclusion_iff g id oldNum [op] [op] u v false (Or.inl (by decide))).mpr
    ((mem_arcs _ _ _ _).mpr ⟨rfl, rfl⟩)

theorem arc_bound (g : SlotGraph (Fin k)) : (arcs g).length ≤ 2 * k := by
  calc
    _ ≤ (List.finRange k).length * 2 := by
      unfold arcs
      apply List.length_flatMap_le
      intro u _
      simpa only [List.length_map, List.length_cons, List.length_nil, Nat.reduceAdd] using
        List.length_filter_le (fun b => g.enabled u b)
        [false, true]
    _ = 2 * k := by rw [List.length_finRange, Nat.mul_comm]

end Layout
end Cslib.Complexity.Plesnik
