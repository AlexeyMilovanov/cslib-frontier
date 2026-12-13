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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Executable V-shaped bit-gate schedules

For a permutation that fixes the coordinates outside a given list of targets,
`bitGateVShapeTables` constructs the table of each gate in the V-shaped split. The
recursive step uses the computed middle permutation, and the singleton step uses the
remaining permutation directly as a gate.

## Main results

* `Cslib.bitGateVShapeTables_spec`: the emitted rows implement single-target gates
  whose successive lookups realize the input permutation.
* `Cslib.computableInPolyTime_bitGateVShapeTables`: native polynomial time in the
  explicit input table and unary target indices.
-/

public section

namespace Cslib

open Turing.MultiTapeTM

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

/-- The accumulated outer gates and the permutation still to split. -/
private structure GateScheduleState where
  /-- Gates from the input side in reverse application order. -/
  beforeRev : List (List ℕ)
  /-- The permutation left by the splits so far. -/
  middle : List ℕ
  /-- Gates from the output side in application order. -/
  after : List (List ℕ)

private def GateScheduleState.split (state : GateScheduleState) (target : ℕ) :
    GateScheduleState :=
  let tables := bitGateSplitTables state.middle target
  ⟨tables.before :: state.beforeRev, tables.middle, tables.after :: state.after⟩

private def GateScheduleState.finish (state : GateScheduleState) : List (List ℕ) :=
  state.beforeRev.reverse ++ state.middle :: state.after

private theorem GateScheduleState.finish_fold (targets : List ℕ) (state : GateScheduleState)
    (hne : targets ≠ []) :
    (targets.dropLast.foldl GateScheduleState.split state).finish =
      state.beforeRev.reverse ++ bitGateVShapeTables state.middle targets ++ state.after := by
  induction targets generalizing state with
  | nil => exact (hne rfl).elim
  | cons t ts ih =>
    cases ts with
    | nil => simp [bitGateVShapeTables, GateScheduleState.finish]
    | cons s ts =>
      rw [List.dropLast_cons_cons, List.foldl_cons, ih _ (List.cons_ne_nil _ _)]
      simp [GateScheduleState.split, bitGateVShapeTables, List.append_assoc]

private enc_structure encGateScheduleState : GateScheduleState where
  beforeRev : (encList (encList encNat)),
  middle : (encList encNat),
  after : (encList (encList encNat))

private abbrev encVShapeInput := encProd (encList encNat) (encList encUnary)

private def gateTableFits (count width : ℕ) (row : List ℕ) : Prop :=
  row.length = count ∧ ∀ j ∈ row, j < 2 ^ width

private structure GateScheduleState.Fits (count width steps : ℕ) (state : GateScheduleState) :
    Prop where
  middle : gateTableFits count width state.middle
  before : ∀ row ∈ state.beforeRev, gateTableFits count width row
  after : ∀ row ∈ state.after, gateTableFits count width row
  beforeLength : state.beforeRev.length = steps
  afterLength : state.after.length = steps

private theorem GateScheduleState.Fits.split {count width steps target : ℕ}
    {state : GateScheduleState} (h : state.Fits count width steps)
    (hcount : count ≤ 2 ^ width) (htarget : target < width) :
    (state.split target).Fits count width (steps + 1) := by
  let tables := bitGateSplitTables state.middle target
  obtain ⟨hb, hm, ha⟩ := length_bitGateSplitTables state.middle target
  have hentry := bitGateSplitTables_lt_two_pow state.middle (h.middle.1 ▸ hcount) htarget
  have htable {row} (hlen : row.length = state.middle.length)
      (hmem : row ∈ [tables.before, tables.middle, tables.after]) :
      gateTableFits count width row := ⟨hlen.trans h.middle.1, hentry row hmem⟩
  refine ⟨htable hm (by simp [GateScheduleState.split, tables]), ?_, ?_,
    congrArg (· + 1) h.beforeLength,
    congrArg (· + 1) h.afterLength⟩
  · intro row hrow
    rcases List.mem_cons.mp hrow with rfl | hrow
    · exact htable hb (by simp [tables])
    · exact h.before row hrow
  · intro row hrow
    rcases List.mem_cons.mp hrow with rfl | hrow
    · exact htable ha (by simp [tables])
    · exact h.after row hrow

/-- Bound the encoded accumulator when the table length, index width, and number of
emitted gates on each side are all at most `width`. -/
private def gateScheduleEncodingBound (width : ℕ) : ℕ :=
  let row := width * (2 * width + 1)
  let side := width * (2 * row + 1)
  3 * side + 2 * row + 2

private theorem GateScheduleState.Fits.encodedLength {state : GateScheduleState}
    {count width steps : ℕ} (h : state.Fits count width steps)
    (hc : count ≤ width) (hs : steps ≤ width) :
    (encGateScheduleState state).length ≤ gateScheduleEncodingBound width := by
  have hrow {row} (hr : gateTableFits count width row) :
      (encList encNat row).length ≤ width * (2 * width + 1) :=
    length_encList_le_mul encNat (hr.1.trans_le hc) (fun j hj => by
      simpa only [encNat_apply, ← Nat.size_eq_bits_len] using Nat.size_le.mpr (hr.2 j hj))
  have hbefore := length_encList_le_mul (encList encNat) (h.beforeLength.trans_le hs)
    fun row hr => hrow (h.before row hr)
  have hafter := length_encList_le_mul (encList encNat) (h.afterLength.trans_le hs)
    fun row hr => hrow (h.after row hr)
  have hmiddle := hrow h.middle
  rcases state with ⟨beforeRev, middle, after⟩
  dsimp only at hbefore hmiddle hafter
  enc_len [encGateScheduleState_apply, encGateScheduleStateFields, gateScheduleEncodingBound]

/-- The executable V-shaped schedule is native polynomial-time in a framed table of binary
word indices and a framed list of unary target coordinates, including on malformed tables.
The fold stores two lists of emitted gates around the current middle table. -/
theorem computableInPolyTime_bitGateVShapeTables :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => bitGateVShapeTables p.1 p.2)
      (encProd (encList encNat) (encList encUnary)) (encList (encList encNat)) := by
  let initial (p : List ℕ × List ℕ) : GateScheduleState := ⟨[], p.1, []⟩
  let width (p : List ℕ × List ℕ) := (encVShapeInput p).length + 1
  have hinput (p : List ℕ × List ℕ) :
      (encList encNat p.1).length < width p ∧ (encList encUnary p.2).length < width p := by
    enc_len [width, encVShapeInput]
  have hinit : ComputableInPolyTime initial encVShapeInput encGateScheduleState := by
    polytime [initial, encVShapeInput]
  have htargets : ComputableInPolyTime (fun p => p.2.dropLast)
      encVShapeInput (encList encUnary) := by
    simp only [List.dropLast_eq_take]
    polytime [encVShapeInput]
  have hstep : ComputableInPolyTime (fun p : GateScheduleState × ℕ => p.1.split p.2)
      (encProd encGateScheduleState encUnary) encGateScheduleState := by
    have htables := computableInPolyTime_bitGateSplitTables.comp
      (g := fun p : GateScheduleState × ℕ => (p.1.middle, p.2))
      (by polytime : ComputableInPolyTime _ (encProd encGateScheduleState encUnary) _)
    have hfront := encBitGateSplitTables_before_polyTime htables
    have hmid := encBitGateSplitTables_middle_polyTime htables
    have hback := encBitGateSplitTables_after_polyTime htables
    polytime [GateScheduleState.split]
  have hfold := (ComputableInPolyTime.foldl_spec htargets hinit hstep
    (fun p consumed state => state.Fits p.1.length (width p) consumed.length)
    (fun p => ⟨⟨rfl, fun j hj => Nat.size_le.mp (by
      have hjlen := SizedListEncoding.length_elem_le (encA := encNat)
        (encL := encList encNat) p.1 j hj
      simpa only [encNat_apply, ← Nat.size_eq_bits_len] using hjlen.trans (hinput p).1.le)⟩,
      by simp [initial], by simp [initial], rfl, rfl⟩)
    (fun p consumed state target hp hs => by
      have hmember := List.mem_of_mem_dropLast (hp.subset (by simp : target ∈ consumed ++ [target]))
      have ht : target < width p := by
        have hel := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
          p.2 target hmember
        simpa only [encUnary_apply, List.length_replicate] using hel.trans_lt (hinput p).2
      have hc := (Cslib.Encoding.length_le_length_encList encNat p.1).trans (hinput p).1.le
      simpa only [List.length_append, List.length_singleton] using
        hs.split (hc.trans Nat.lt_two_pow_self.le) ht)
    (size := fun p => gateScheduleEncodingBound (width p)) (by growth_poly)
    (fun p consumed state hp hs => hs.encodedLength
      ((Cslib.Encoding.length_le_length_encList encNat p.1).trans (hinput p).1.le)
      ((hp.trans p.2.dropLast_prefix).length_le.trans
        ((Cslib.Encoding.length_le_length_encList encUnary p.2).trans (hinput p).2.le)))).1
  have hfinish : ComputableInPolyTime GateScheduleState.finish encGateScheduleState
      (encList (encList encNat)) := by
    polytime [GateScheduleState.finish]
  have hresult : ComputableInPolyTime
      (fun p => if p.2.isEmpty then [] else (p.2.dropLast.foldl GateScheduleState.split
        (initial p)).finish) encVShapeInput (encList (encList encNat)) := by
    have hrows := hfinish.comp hfold
    polytime [encVShapeInput]
  convert hresult using 1
  funext p
  rcases p with ⟨perm, targets⟩
  cases targets with
  | nil => rfl
  | cons t ts =>
    simpa [initial] using
      (GateScheduleState.finish_fold (t :: ts) (initial (perm, t :: ts))
        (List.cons_ne_nil t ts)).symm

end Cslib
