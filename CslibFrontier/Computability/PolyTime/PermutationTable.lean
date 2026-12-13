/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.GroupTheory.Perm.Table
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Native polynomial time for successor tables

The walk reads binary indices from a framed list and uses a unary step count. Each lookup
returns an encoded table entry or zero, which bounds the state even on malformed inputs.
The orbit scan uses the same walk at each step in its unary search interval.

To complete a partial matching, append the unused indices in increasing order to
each endpoint column, then read the corresponding target at each source.

## Main results

* `Cslib.PermutationTable.computableInPolyTime_walk`: native iteration of successor-table lookup.
* `Cslib.PermutationTable.computableInPolyTime_orbitBool`: native bounded orbit membership.
* `Cslib.PermutationTable.complete_spec`: completion extends the supplied pairs to a permutation.
* `Cslib.PermutationTable.computableInPolyTime_complete`: native completion over a unary range.
-/

public section

namespace Cslib.PermutationTable

open Turing.MultiTapeTM

/-- The table and unary iteration count are paired and framed before the binary start index. -/
abbrev encWalk := encProd (encProd (encList encNat) encUnary) encNat

/-- Iterating a binary-indexed successor table has a native polynomial-time implementation
for a unary number of steps, including invalid and oversized table indices. -/
theorem computableInPolyTime_walk :
    ComputableInPolyTime (fun x : (List ℕ × ℕ) × ℕ => walk x.1.1 x.1.2 x.2)
      encWalk encNat := by
  have hpar : ComputableInPolyTime
      (fun x : (List ℕ × ℕ) × ℕ => x.1.1) encWalk (encList encNat) := by
    polytime [encWalk]
  unfold walk
  refine ComputableInPolyTime.iterateWith_of_bounded_growth
    (count := fun x => x.1.2) (init := fun x => x.2)
    (step := fun table i => table.getD i 0) (encState := encNat) hpar
    (by polytime [encWalk]) (by polytime [encWalk])
    (ComputableInPolyTime.listGetD_binary 0 (by polytime) (by polytime))
    hpar.polyBounded_length fun x state => ?_
  by_cases hi : state < x.1.1.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
      x.1.1 _ (List.getElem_mem hi)).trans (Nat.le_add_left _ _)
  · rw [List.getD_eq_default _ _ (by omega)]
    simp [encNat_apply]

/-- Iterating a computed binary-indexed successor table for a computed unary step count from a
computed binary start index is native polynomial-time. -/
@[fun_prop] theorem computableInPolyTime_walk_comp {α : Type} {enc : α ↪ List Bool}
    {table : α → List ℕ} {steps start : α → ℕ}
    (ht : ComputableInPolyTime table enc (encList encNat))
    (hs : ComputableInPolyTime steps enc encUnary)
    (hi : ComputableInPolyTime start enc encNat) :
    ComputableInPolyTime (fun x => walk (table x) (steps x) (start x)) enc encNat :=
  computableInPolyTime_walk.comp (g := fun x => ((table x, steps x), start x))
    (by polytime [encWalk])

/-- Orbit input: unary step count, binary successor list, then two binary indices.
Each left part is framed by its enclosing pair. -/
abbrev encOrbit :=
  encProd (encProd encUnary (encList encNat)) (encProd encNat encNat)

/-- Bounded orbit membership is native polynomial-time on all tables. -/
theorem computableInPolyTime_orbitBool :
    ComputableInPolyTime (fun x : (ℕ × List ℕ) × (ℕ × ℕ) =>
      orbitBool x.1.1 x.1.2 x.2.1 x.2.2)
      encOrbit encBool := by
  unfold orbitBool encOrbit
  fun_prop

/-- Bounded orbit scanning composes native table, binary endpoint and unary clock computations.
The supplied clock bounds the search on every raw table and index. -/
theorem orbitBool_polyTime {α : Type} {enc : α ↪ List Bool}
    {n i j : α → ℕ} {table : α → List ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (ht : ComputableInPolyTime table enc (encList encNat))
    (hi : ComputableInPolyTime i enc encNat) (hj : ComputableInPolyTime j enc encNat) :
    ComputableInPolyTime (fun x => orbitBool (n x) (table x) (i x) (j x)) enc encBool :=
  computableInPolyTime_orbitBool.comp (g := fun x => ((n x, table x), (i x, j x)))
    (by polytime [encOrbit])

/-- Append the unused indices in ascending order. -/
private def completeColumn (n : ℕ) (used : List ℕ) : List ℕ :=
  used ++ (List.range n).filter fun i => !(used.contains i)

private theorem completeColumn_perm {n : ℕ} {used : List ℕ} (hnodup : used.Nodup)
    (hbound : ∀ i ∈ used, i < n) : (completeColumn n used).Perm (List.range n) := by
  have hdisjoint : used.Disjoint ((List.range n).filter fun i => !(used.contains i)) :=
    List.disjoint_left.mpr fun i hi hj => by simp [List.mem_filter, hi] at hj
  refine (List.perm_ext_iff_of_nodup
    (hnodup.append (List.nodup_range.filter _) hdisjoint) List.nodup_range).mpr fun i => ?_
  simp only [List.mem_append, List.mem_filter, List.mem_range, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
  exact ⟨fun h => h.elim (hbound i) And.left, fun hi => or_iff_not_imp_left.mpr (And.intro hi)⟩

/-- Complete a list of source–target pairs to a successor table of length `n`.
Unused sources and unused targets are paired in increasing order. An out-of-range
target position on malformed input reads as zero. -/
def complete (n : ℕ) (pairs : List (ℕ × ℕ)) : List ℕ :=
  let sources := completeColumn n (pairs.map Prod.fst)
  let targets := completeColumn n (pairs.map Prod.snd)
  (List.range n).map fun i => targets.getD (sources.idxOf i) 0

/-- If both columns are duplicate-free and in range, completion represents a
permutation of `Fin n` extending every given pair. -/
theorem complete_spec (n : ℕ) (pairs : List (ℕ × ℕ))
    (hsource : (pairs.map Prod.fst).Nodup) (htarget : (pairs.map Prod.snd).Nodup)
    (hbound : ∀ p ∈ pairs, p.1 < n ∧ p.2 < n) :
    let table := complete n pairs
    ∃ σ : Equiv.Perm (Fin n), table.length = n ∧
      (∀ i : Fin n, table.getD i.val 0 = (σ i).val) ∧
      ∀ p ∈ pairs, table.getD p.1 0 = p.2 := by
  intro table
  let sources := completeColumn n (pairs.map Prod.fst)
  let targets := completeColumn n (pairs.map Prod.snd)
  have hs : sources.Perm (List.range n) :=
    completeColumn_perm hsource fun _ h => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      exact (hbound p hp).1
  have ht : targets.Perm (List.range n) :=
    completeColumn_perm htarget fun _ h => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      exact (hbound p hp).2
  have hmem (i : Fin n) : i.val ∈ sources := hs.mem_iff.mpr (List.mem_range.mpr i.isLt)
  have hpos (i : Fin n) : sources.idxOf i.val < targets.length := by
    rw [ht.length_eq, ← hs.length_eq]
    exact List.idxOf_lt_length_of_mem (hmem i)
  let image (i : Fin n) : Fin n := ⟨targets[sources.idxOf i.val]'(hpos i),
    List.mem_range.mp (ht.mem_iff.mp (List.getElem_mem (hpos i)))⟩
  have hinj : Function.Injective image := by
    intro i j he
    exact Fin.ext ((List.idxOf_inj (hmem i)).mp
      ((ht.nodup_iff.mpr List.nodup_range).getElem_inj_iff.mp (congrArg Fin.val he)))
  refine ⟨Equiv.ofBijective image hinj.bijective_of_finite, by simp [table, complete], ?_, ?_⟩
  · intro i
    change ((List.range n).map fun j => targets.getD (sources.idxOf j) 0).getD i.val 0 = _
    rw [List.getD_map_range _ _ i.isLt, List.getD_eq_getElem _ _ (hpos i)]
    rfl
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    have hj' (f : ℕ × ℕ → ℕ) : j < (pairs.map f).length := by simpa only [List.length_map]
    have hlen (f : ℕ × ℕ → ℕ) : j < (completeColumn n (pairs.map f)).length := by
      simp only [completeColumn, List.length_append]
      exact (hj' f).trans_le (Nat.le_add_right _ _)
    have hget (f : ℕ × ℕ → ℕ) :
        (completeColumn n (pairs.map f))[j]'(hlen f) = f pairs[j] := by
      simp only [completeColumn, List.getElem_append_left (hj' f), List.getElem_map]
    have hi := (hbound _ (List.getElem_mem hj)).1
    change ((List.range n).map fun k => targets.getD (sources.idxOf k) 0).getD _ 0 = _
    rw [List.getD_map_range _ _ hi, ← hget Prod.fst,
      (hs.nodup_iff.mpr List.nodup_range).idxOf_getElem]
    exact (List.getD_eq_getElem _ _ (hlen Prod.snd)).trans (hget Prod.snd)

private theorem completeColumn_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {n : γ → ℕ} {used : γ → List ℕ} (hn : ComputableInPolyTime n enc encUnary)
    (hu : ComputableInPolyTime used enc (encList encNat)) :
    ComputableInPolyTime (fun x => completeColumn (n x) (used x)) enc (encList encNat) := by
  unfold completeColumn
  exact (ComputableInPolyTime.listAppend encNat).comp (hu.prod
    (ComputableInPolyTime.filterWith (test := fun p : List ℕ × ℕ => !p.1.contains p.2)
      (by polytime) hu (ComputableInPolyTime.range_binary.comp hn)))

/-- Completion takes native polynomial time in the unary range size and the
framed list of binary source–target pairs, including malformed matchings. -/
theorem computableInPolyTime_complete :
    ComputableInPolyTime (fun x : ℕ × List (ℕ × ℕ) => complete x.1 x.2)
      (encProd encUnary (encList (encProd encNat encNat))) (encList encNat) := by
  have hcount := ComputableInPolyTime.fst encUnary (encList (encProd encNat encNat))
  unfold complete
  refine ComputableInPolyTime.mapWith
    (f := fun p : (List ℕ × List ℕ) × ℕ => p.1.2.getD (p.1.1.idxOf p.2) 0)
    (par := fun x => (completeColumn x.1 (x.2.map Prod.fst), completeColumn x.1 (x.2.map Prod.snd)))
    (encP := encProd (encList encNat) (encList encNat)) (encA := encNat) (encB := encNat)
    ?_ ?_ (ComputableInPolyTime.range_binary.comp hcount)
  · exact ComputableInPolyTime.listGetDWithInput (by polytime)
      (ComputableInPolyTime.idxOfWithInput (by polytime) (by polytime)) 0
  · exact (completeColumn_polyTime hcount (by polytime)).prod
      (completeColumn_polyTime hcount (by polytime))

/-- Asymmetric prescribed pairs extend by matching the two unused columns in
their own increasing orders. -/
private example : complete 5 [(3, 0), (0, 4)] = [4, 1, 2, 0, 3] := by decide

end Cslib.PermutationTable
