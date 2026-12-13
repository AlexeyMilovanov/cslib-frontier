/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.RelayGeometry

/-!
# Positions of the relay stations of the routed graph

The relay station labels are in host-cycle order. This file places their two
vertices in the gaps of the tile array and identifies the lane at either end.
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

open Orthogonal

variable {n : ℕ}

private theorem occurrence_order_nodup (F : Formula n) : (occurrences F).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun _ _ => (List.nodup_finRange 3).map ?_, ?_⟩
  · intro a b e
    exact congrArg Prod.snd e
  · apply (List.nodup_finRange F.length).imp
    intro j k h a ha b hb
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
    exact fun e => h (congrArg Prod.fst e)

private theorem orderAt_nodup (F : Formula n) (j : ℕ) : (orderAt F j).Nodup :=
  (route_perm _ _).nodup_iff.mpr (occurrence_order_nodup F)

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
  have hcol : (lastCol F).val = 6 * F.length := by simp [lastCol, columns_eq]; omega
  have hos : orderAt F ((lastCol F).val + 1) = grouped F := by
    rw [show (lastCol F).val + 1 = columns F by rw [hcol, columns_eq]; omega, final_order]
  have hn : (grouped F).Nodup := (grouped_perm F).nodup_iff.mpr (occurrence_order_nodup F)
  have hEven : ((lastCol F).val % 2 == 0) = true := by
    rw [hcol, beq_iff_eq]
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
