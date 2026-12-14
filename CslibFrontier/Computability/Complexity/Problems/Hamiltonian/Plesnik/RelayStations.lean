/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.RelayGeometry
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Positions of the relay stations of the routed graph

The relay station labels are in host-cycle order. This file places their two
vertices in the gaps of the tile array and identifies the lane at either end.
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

open Orthogonal

variable {n : ℕ}

/-- Each occurrence labels at most one relay in a given column. -/
theorem relayNames_nodup (F : Formula n) : (relayNames F).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun j _ => ?_, ?_⟩
  · have h : (serpent F j).Nodup := by
      unfold serpent
      split <;> simpa using orderAt_nodup F (j.val + 1)
    exact h.map (fun _ _ e => congrArg Prod.snd e)
  · apply (List.nodup_finRange (columns F)).imp
    intro j k h a ha b hb
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
    exact fun e => h (congrArg Prod.fst e)

/-- Looking up the occurrence and column of a relay recovers its original station index. -/
theorem relayId_lookup (F : Formula n) (i : Fin (relayNames F).length) :
    relayId F (relayNames F)[i.val].1 (relayNames F)[i.val].2 = i := by
  apply Fin.ext
  change (relayNames F).idxOf ((relayNames F)[i.val].1, (relayNames F)[i.val].2) = i.val
  rw [Prod.mk.eta, (relayNames_nodup F).idxOf_getElem]

/-- Relay labels are consecutive within each column, in the column's host traversal order. -/
private theorem relayId_at_serpent (F : Formula n) (j : Fin (columns F))
    (k : Fin (serpent F j).length) :
    (relayId F j (serpent F j)[k.val]).val = j.val * (3 * F.length) + k.val := by
  let lanes (t : Fin (columns F)) := (serpent F t).map (t, ·)
  have hl (t : Fin (columns F)) : (lanes t).length = 3 * F.length := by
    simp only [lanes, List.length_map, serpent_length]
  have hj : j.val < (List.finRange (columns F)).length := by simp
  have hk : k.val < 3 * F.length := (serpent_length F j) ▸ k.isLt
  have atLabel := List.getElem?_flatMap_mul_add (List.finRange (columns F)) lanes
    (3 * F.length) (fun t _ => hl t) hj hk
  have laneEq : (List.finRange (columns F))[j.val] = j := by
    apply Fin.ext
    rw [List.getElem_finRange, Fin.val_cast]
  rw [laneEq] at atLabel
  let i := j.val * (3 * F.length) + k.val
  have hi : i < (relayNames F).length := by
    rw [relay_count]
    have col := j.isLt
    unfold i
    calc
      j.val * (3 * F.length) + k.val < (j.val + 1) * (3 * F.length) := by
        rw [Nat.add_mul]
        omega
      _ ≤ columns F * (3 * F.length) := Nat.mul_le_mul_right _ col
  have known : (relayNames F)[i] = (j, (serpent F j)[k.val]) := by
    change (relayNames F)[i]? = (lanes j)[k.val]? at atLabel
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by rw [hl]; exact hk)] at atLabel
    have h := Option.some.inj atLabel
    simpa only [lanes, List.getElem_map] using h
  have e := relayId_lookup F (⟨i, hi⟩ : Fin (relayNames F).length)
  change relayId F (relayNames F)[i].1 (relayNames F)[i].2 = _ at e
  rw [known] at e
  exact congrArg Fin.val e

/-- The host index of an outgoing lane is reversed inside a downward column. -/
theorem relayId_atLane (F : Formula n) (j : Fin (columns F))
    (lane : Fin (orderAt F (j.val + 1)).length) :
    (relayId F j (orderAt F (j.val + 1))[lane.val]).val =
      j.val * (3 * F.length) +
        (if j.val % 2 = 0 then 3 * F.length - 1 - lane.val else lane.val) := by
  have hl : lane.val < 3 * F.length := (orderAt_length F (j.val + 1)) ▸ lane.isLt
  let rank := if j.val % 2 = 0 then 3 * F.length - 1 - lane.val else lane.val
  let k : Fin (serpent F j).length := ⟨rank, by
    rw [serpent_length]
    dsimp only [rank]
    split <;> omega⟩
  have read : (serpent F j)[k.val] = (orderAt F (j.val + 1))[lane.val] := by
    by_cases down : j.val % 2 = 0
    · have h : serpent F j = (orderAt F (j.val + 1)).reverse := by simp [serpent, down]
      have hr := congrArg (fun l : List (Occurrence F) => l[k.val]?) h
      rw [List.getElem?_eq_getElem k.isLt,
        List.getElem?_eq_getElem (h ▸ k.isLt)] at hr
      refine (Option.some.inj hr).trans ?_
      rw [List.getElem_reverse]
      have index : (orderAt F (j.val + 1)).length - 1 - k.val = lane.val := by
        change (orderAt F (j.val + 1)).length - 1 - rank = lane.val
        have len := orderAt_length F (j.val + 1)
        simp only [rank, down, ite_true]
        omega
      simp only [index]
    · have h : serpent F j = orderAt F (j.val + 1) := by simp [serpent, down]
      have hr := congrArg (fun l : List (Occurrence F) => l[k.val]?) h
      rw [List.getElem?_eq_getElem k.isLt] at hr
      have index : k.val = lane.val := by simp [k, rank, down]
      rw [List.getElem?_eq_getElem (h ▸ k.isLt)] at hr
      refine (Option.some.inj hr).trans ?_
      simp only [index]
  have h := relayId_at_serpent F j k
  rw [read] at h
  exact h

/-- With at least one clause, the final relay is the first outgoing lane of the
downward final column. -/
theorem relayId_final_first (F : Formula n) (nonempty : F ≠ []) :
    let lane : Fin (grouped F).length := ⟨0, by
      rw [grouped_length]
      have := List.length_pos_iff.mpr nonempty
      omega⟩
    (relayId F (lastCol F) (grouped F)[lane.val]).val = (relayNames F).length - 1 := by
  let j := lastCol F
  have clausePos := List.length_pos_iff.mpr nonempty
  have hcol : j.val + 1 = columns F := by
    change (lastCol F).val + 1 = _
    rw [lastCol_val, columns_eq]
    omega
  have even : j.val % 2 = 0 := by
    change (lastCol F).val % 2 = 0
    rw [lastCol_val]
    omega
  let lane : Fin (orderAt F (j.val + 1)).length := ⟨0, by rw [orderAt_length]; omega⟩
  have h := relayId_atLane F j lane
  have order : orderAt F (j.val + 1) = grouped F := by rw [hcol, final_order]
  have laneEq : (orderAt F (j.val + 1))[lane.val] =
      (grouped F)[0]'(by rw [grouped_length]; omega) := by
    apply Option.some.inj
    have h0 := congrArg (fun l : List (Occurrence F) => l[0]?) order
    rw [List.getElem?_eq_getElem lane.isLt,
      List.getElem?_eq_getElem (by rw [grouped_length]; omega)] at h0
    exact h0
  simp only [laneEq, even, ite_true] at h
  have span := congrArg (fun l => l * (3 * F.length)) hcol
  rw [Nat.add_mul, Nat.one_mul] at span
  dsimp only
  rw [h, relay_count, ← span]
  change j.val * (3 * F.length) + (3 * F.length - 1 - 0) = _
  omega

/-- Position the entry or exit of the relay labelled by its index in host-cycle order. -/
def relayStationPoint (F : Formula n) (station : Fin (relayNames F).length) (exit : Bool) :
    Point :=
  let key := (relayNames F)[station.val]
  let column := key.1.val
  let lane := (orderAt F (column + 1)).idxOf key.2
  relayPoint column lane ((column % 2 == 0) != exit)

/-- The relay identified by an occurrence in the outgoing column order sits in that lane.
Downward columns enter at the upper port and upward columns at the lower port. -/
theorem relayStationPoint_atLane (F : Formula n) (j : Fin (columns F))
    (lane : Fin (orderAt F (j.val + 1)).length) (exit : Bool) :
    relayStationPoint F (relayId F j (orderAt F (j.val + 1))[lane.val]) exit =
      relayPoint j.val lane.val ((j.val % 2 == 0) != exit) := by
  simp only [relayStationPoint, relay_lookup, (orderAt_nodup F _).idxOf_getElem]

/-- The final column is downward and has the signed-variable order on its outgoing side. -/
theorem relayStationPoint_final (F : Formula n) (lane : Fin (grouped F).length) (exit : Bool) :
    relayStationPoint F (relayId F (lastCol F) (grouped F)[lane.val]) exit =
      relayPoint (lastCol F).val lane.val (!exit) := by
  have hos : orderAt F ((lastCol F).val + 1) = grouped F := by
    rw [show (lastCol F).val + 1 = columns F by rw [lastCol_val, columns_eq]; omega, final_order]
  have hn : (grouped F).Nodup := final_order F ▸ orderAt_nodup F (columns F)
  have hEven : ((lastCol F).val % 2 == 0) = true := by
    rw [lastCol_val, beq_iff_eq]
    omega
  cases exit <;> simp [relayStationPoint, relay_lookup, hos, hn.idxOf_getElem, hEven]

/-- The relay station vertices stay in the column array's linear rectangle. -/
theorem relayStationPoint_fits (F : Formula n) (station : Fin (relayNames F).length)
    (exit : Bool) :
    let p := relayStationPoint F station exit
    0 ≤ p.1 ∧ p.1 ≤ (47 * (6 * F.length + 1) : ℕ) ∧
      0 ≤ p.2 ∧ p.2 ≤ (60 * F.length : ℕ) := by
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp (List.getElem_mem station.isLt)
  obtain ⟨o, ho, he⟩ := List.mem_map.mp hj
  have ho' : o ∈ orderAt F (j.val + 1) := by
    unfold serpent at ho
    split at ho <;> simpa using ho
  have hcol : j.val < 6 * F.length + 1 := by
    have h := j.isLt
    simp only [columns_eq F] at h
    omega
  have hlane := List.idxOf_lt_length_of_mem ho'
  rw [orderAt_length] at hlane
  simp only [relayStationPoint, ← he, relayPoint, laneHeight]
  split <;> omega

end Cslib.Complexity.Plesnik.Layout
