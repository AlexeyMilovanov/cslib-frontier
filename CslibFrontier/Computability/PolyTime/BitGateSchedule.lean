/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.BitGateLooping
public import CslibFrontier.Foundations.Combinatorics.BitGateProduct
public import Mathlib.Data.List.Forall2

/-!
# Executable V-shaped bit-gate schedules

For a permutation that fixes the coordinates outside a given list of targets,
`bitGateVShapeTables` constructs the table of each gate in the V-shaped split. The
recursive step uses the computed middle permutation, and the singleton step uses the
remaining permutation directly as a gate.

## Main results

* `Cslib.bitGateVShapeTables_spec`: the emitted rows implement single-target gates
  whose successive lookups realize the input permutation.
-/

public section

namespace Cslib

/-- Emit gate tables in application order, on the coordinates `vShape targets`.
The permutation and gate tables contain little-endian word indices. -/
@[expose] def bitGateVShapeTables (perm : List ℕ) : (targets : List ℕ) → List (List ℕ)
  | [] => []
  | [_] => [perm]
  | t :: s :: ts =>
    let split := bitGateSplitTables perm t
    split.before :: (bitGateVShapeTables split.middle (s :: ts) ++ [split.after])

/-- If the input table represents `π` on all width-`n` words, each emitted row has
the same length and implements a gate on its corresponding V-shaped target.
Successive row lookups send each word index to its image under `π`. -/
theorem bitGateVShapeTables_spec {n : ℕ} (ts : List (Fin n))
    (π : Equiv.Perm (Fin n → ZMod 2)) (perm : List ℕ) (hlen : perm.length = 2 ^ n)
    (hπ : ∀ j, j ∉ ts → ∀ w, π w j = w j) :
    let idx := (Equiv.piCongrRight fun _ : Fin n => BitString.bitEquiv.toEquiv).trans
      (BitString.equivFin n)
    (∀ w, perm.getD (idx w).val 0 = (idx (π w)).val) →
      let rows := bitGateVShapeTables perm (ts.map Fin.val)
      List.Forall₂ (fun i table =>
        table.length = perm.length ∧
          ∃ G, IsBitGate i G ∧ ∀ w, table.getD (idx w).val 0 = (idx (G w)).val)
        (vShape ts) rows ∧
      ∀ w, rows.foldl (fun j table => table.getD j 0) (idx w).val = (idx (π w)).val := by
  induction ts generalizing π perm with
  | nil =>
    intro idx _
    exact ⟨.nil, fun w => congrArg (fun v => (idx v).val)
      (funext fun j => (hπ j (List.not_mem_nil) w).symm)⟩
  | cons t rest ih =>
    intro idx hperm
    rcases rest with _ | ⟨s, rest⟩
    · have hgate := isBitGate_of_forall_ne π t fun j hj => hπ j (by simp [hj])
      exact ⟨.cons ⟨rfl, π, hgate, hperm⟩ .nil, hperm⟩
    · let split := bitGateSplitTables perm t.val
      obtain ⟨A, B, C, hA, hC, hB, hBt, hBk, hcompose, hlenC, hlenB, hlenA, hrows⟩ :=
        bitGateSplitTables_spec π t perm hlen hperm
      let middle := Equiv.ofBijective B hB
      have hkeep (j : Fin n) (hj : j ∉ s :: rest) (w) : middle w j = w j := by
        rcases eq_or_ne j t with rfl | hjt
        · exact hBt w
        · exact hBk j (hπ j (by simp [hjt, hj])) w
      obtain ⟨hmid, hrun⟩ := ih middle split.middle (hlenB.trans hlen) hkeep fun w =>
        (hrows w).2.1
      refine ⟨.cons ⟨hlenC, C, hC, fun w => (hrows w).1⟩
        (List.rel_append ?_ (.cons ⟨hlenA, A, hA, fun w => (hrows w).2.2⟩ .nil)), ?_⟩
      · exact hmid.imp fun _ _ ⟨h, hgate⟩ => ⟨h.trans hlenB, hgate⟩
      · intro w
        change ∀ v, (bitGateVShapeTables (bitGateSplitTables perm t.val).middle
          (s.val :: rest.map Fin.val)).foldl (fun j table => table.getD j 0) (idx v).val =
            (idx (B v)).val at hrun
        simp only [bitGateVShapeTables, List.map_cons, List.foldl_cons, List.foldl_append,
          List.foldl_nil]
        rw [(hrows w).1, hrun (C w), (hrows (B (C w))).2.2, ← hcompose]

end Cslib
