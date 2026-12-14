/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Routed

/-!
# Distinct and enabled ports of the routed patches

Two occurrence lanes in the same crossing name distinct original slots.
Every original port stays enabled through the preceding patches. These facts
let the local tile correspondence apply to every instruction of the routed program.
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

open SlotGraph

variable {n : ℕ}

private theorem relayId_injective (F : Formula n) (j : Fin (columns F)) :
    Function.Injective (relayId F j) := by
  intro a b eq
  have h := congrArg (fun k : Fin (relayNames F).length => (relayNames F)[k.val]) eq
  rw [relay_lookup, relay_lookup] at h
  exact congrArg Prod.snd h

private theorem prior_injective (F : Formula n) (j : Fin (columns F)) :
    Function.Injective (prior F j) := by
  intro a b eq
  by_cases hj : j.val = 0
  · simpa [prior, hj, Prod.ext_iff] using eq
  · have hpre : j.val - 1 < columns F := by
      have := j.isLt
      omega
    apply relayId_injective F ⟨j.val - 1, hpre⟩
    simpa [prior, hj] using eq

private theorem crossing_ports_nodup (F : Formula n) (j : Fin (columns F))
    {a b : Occurrence F} (hab : a ≠ b) (flip : Bool) :
    (pieceOp flip (spanLink F j) (.crossing a b)).ports.Nodup := by
  have ha : prior F j a ≠ prior F j b := fun eq => hab (prior_injective F j eq)
  have hb : relayId F j a ≠ relayId F j b := fun eq => hab (relayId_injective F j eq)
  cases flip <;> simp [pieceOp, spanLink, Patch.ports, List.nodup_cons, ha, hb]

private theorem crossing_ne_of_mem {A : Type} {ks : List ℕ} {xs : List A} {a b : A}
    (nd : xs.Nodup) (h : ColumnPiece.crossing a b ∈ columnPieces ks xs) : a ≠ b := by
  have all : ((columnPieces ks xs).flatMap ColumnPiece.before).Nodup :=
    (columnPieces_before ks xs).symm ▸ nd
  simpa [ColumnPiece.before] using (List.nodup_flatMap.mp all).1 _ h

/-- The routed instructions have distinct slot tags across all their ports. -/
theorem routedProgram_ports_nodup (F : Formula n) {op : Patch (Name F)}
    (hop : op ∈ routedProgram F) : op.ports.Nodup := by
  cases op with
  | single a =>
    have dif : a.1 ≠ a.2 := routed_valid F _ hop
    simpa [Patch.ports] using dif
  | crossing a b =>
    simp only [routedProgram, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_singleton,
      reduceCtorEq, and_false, exists_false, or_false] at hop
    obtain ⟨j, _, hj⟩ := hop
    rw [slabOps] at hj
    obtain ⟨piece, hp, eq⟩ := List.mem_map.mp hj
    rw [← eq]
    cases piece with
    | straight o => cases eq
    | crossing a b =>
      exact crossing_ports_nodup F j (crossing_ne_of_mem (orderAt_nodup F j.val) hp) _

/-- The ports of a routed instruction are distinct and enabled when mapped into the
current installation state. The preceding patches can be any list on the same host. -/
theorem routedProgram_relocated_ports (F : Formula n) (before : List (Patch (Name F)))
    {op : Patch (Name F)} (hop : op ∈ routedProgram F) :
    let g := Base.base F.length (relayNames F).length n
    let out := patchProgram g Base.vertex before
    let relocated := op.map (out.original ∘ Base.vertex)
    Function.Injective relocated.port ∧
      ∀ i, out.graph.enabled (relocated.port i).1 (relocated.port i).2 = true := by
  dsimp only
  let g := Base.base F.length (relayNames F).length n
  let out := patchProgram g Base.vertex before
  let f := out.original ∘ Base.vertex
  have hf : Function.Injective f := fun _ _ eq => Base.vertex_inj (out.injective eq)
  have nd : (op.map f).ports.Nodup := by
    rw [Patch.ports_map]
    exact (routedProgram_ports_nodup F hop).map fun _ _ eq =>
      Prod.ext (hf (congrArg Prod.fst eq)) (congrArg (Prod.snd : Tag out.Vertex → Bool) eq)
  change Function.Injective (op.map f).port ∧
    ∀ i, out.graph.enabled ((op.map f).port i).1 ((op.map f).port i).2 = true
  refine ⟨fun _ _ eq => Fin.ext (nd.getElem_inj_iff.mp eq), ?_⟩
  intro i
  have hi : (op.map f).port i ∈ (op.map f).ports := List.getElem_mem i.isLt
  rw [Patch.ports_map] at hi
  obtain ⟨t, _, eq⟩ := List.mem_map.mp hi
  rw [← eq]
  exact (patchProgram_enabled g Base.vertex before (Base.vertex t.1) t.2).trans
    (Base.branch_enabled _ _)

private theorem slabPorts_nodup (F : Formula n) (j : Fin (columns F)) :
    ((slabOps (j.val % 2 == 0) (spanLink F j) ((scheduleLayers F)[j.val]?.getD [])
      (orderAt F j.val)).flatMap Patch.ports).Nodup := by
  apply (slabOps_ports_perm _ _ _ _).nodup_iff.mpr
  refine List.nodup_flatMap.mpr ⟨?_, (orderAt_nodup F j.val).imp ?_⟩
  · intro o _
    simp [spanLink]
  · intro a b distinct t left right
    simp only [spanLink, List.mem_cons, List.not_mem_nil, or_false] at left right
    rcases left with left | left <;> rcases right with right | right
    · exact distinct (prior_injective F j (congrArg Prod.fst (left.symm.trans right)))
    · exact Bool.false_ne_true (congrArg Prod.snd (left.symm.trans right))
    · exact Bool.false_ne_true (congrArg Prod.snd (right.symm.trans left))
    · exact distinct (relayId_injective F j (Base.Branch.relay.inj
        (congrArg Prod.fst (left.symm.trans right))))

/-- Across the complete compiler program, a literal's bypass slot is used by
at most one patch port. Only the first relay slab can use a literal slot. -/
theorem routedProgram_literal_port_count_le_one (F : Formula n) (c : Fin F.length) (i : Fin 3) :
    ((routedProgram F).flatMap Patch.ports).count (.literal c i, false) ≤ 1 := by
  let tag : Tag (Name F) := (.literal c i, false)
  let slab (j : Fin (columns F)) := slabOps (j.val % 2 == 0) (spanLink F j)
    ((scheduleLayers F)[j.val]?.getD []) (orderAt F j.val)
  let js := List.finRange (columns F)
  let first : Fin (columns F) := ⟨0, by rw [columns_eq]; omega⟩
  have avoid (j : Fin (columns F)) (later : j.val ≠ 0) :
      tag ∉ (slab j).flatMap Patch.ports := by
    rw [(slabOps_ports_perm _ _ _ _).mem_iff]
    simp [tag, spanLink, prior, later]
  have atFirst : js.head? = some first := by
    have h : 0 < js.length := by
      change 0 < (List.finRange (columns F)).length
      rw [List.length_finRange]
      exact first.isLt
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h]
    change some ((List.finRange (columns F))[0]'h) = some first
    rw [List.getElem_finRange]
    exact congrArg some (Fin.ext rfl)
  have columnsSplit : js = first :: js.tail := List.eq_cons_of_mem_head? (by rw [atFirst]; simp)
  have noFirst : first ∉ js.tail := by
    have nd : js.Nodup := List.nodup_finRange _
    rw [columnsSplit] at nd
    exact (List.nodup_cons.mp nd).1
  have rest : (js.tail.flatMap fun j => (slab j).flatMap Patch.ports).count tag = 0 := by
    apply List.count_eq_zero.mpr
    intro h
    obtain ⟨j, hj, htag⟩ := List.mem_flatMap.mp h
    refine avoid j (fun eq => noFirst ?_) htag
    rwa [show first = j from Fin.ext eq.symm]
  have fan : (((grouped F).reverse.map (fun o => Patch.single (fanLink F o))).flatMap
      Patch.ports).count tag = 0 := by
    apply List.count_eq_zero.mpr
    simp [tag, fanLink, Patch.ports]
  have endTiles : (((List.finRange n).map (fun x => Patch.single (Base.variableLink x))).flatMap
      Patch.ports).count tag = 0 := by
    apply List.count_eq_zero.mpr
    simp [tag, Base.variableLink, Patch.ports]
  have spare : (Patch.single (Base.spareLink (m := F.length) (r := (relayNames F).length)
      (n := n))).ports.count tag = 0 := by
    apply List.count_eq_zero.mpr
    simp [tag, Base.spareLink, Patch.ports]
  change (((js.flatMap slab) ++ _ ++ _ ++ [Patch.single Base.spareLink]).flatMap
    Patch.ports).count tag ≤ 1
  simp only [List.flatMap_append, List.count_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, fan, endTiles, spare, Nat.add_zero, List.flatMap_assoc]
  rw [columnsSplit, List.flatMap_cons, List.count_append, rest, Nat.add_zero]
  exact List.nodup_iff_count_le_one.mp (slabPorts_nodup F first) tag

-- Repeating a literal does not identify the original sources of its two positions.
private example :
    let F : Formula 1 := [fun _ => (0, true)]
    let j : Fin (columns F) := ⟨0, by simp [columns_eq]⟩
    prior F j (⟨0, by decide⟩, 0) ≠ prior F j (⟨0, by decide⟩, 1) := by
  dsimp only
  intro e
  have h := congrArg Prod.snd (prior_injective _ _ e)
  exact (by decide : (0 : Fin 3) ≠ 1) h

end Cslib.Complexity.Plesnik.Layout
