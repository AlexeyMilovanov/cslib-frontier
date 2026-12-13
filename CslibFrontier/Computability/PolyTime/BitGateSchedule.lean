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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Executable bit-gate schedules

For a permutation that fixes the coordinates outside a given list of targets,
`bitGateVShapeTables` constructs the table of each gate in the V-shaped split. The
recursive step uses the computed middle permutation, and the singleton step uses the
remaining permutation directly as a gate.

`bitGateDownTables` inserts identity tables to fit the V-shaped split into repeated
descending cycles of all coordinates.

## Main results

* `Cslib.bitGateVShapeTables_spec`: the emitted rows implement single-target gates
  whose successive lookups realize the input permutation.
* `Cslib.computableInPolyTime_bitGateVShapeTables`: native polynomial time in the
  explicit input table and unary target indices.
* `Cslib.bitGateDownTables_spec`: the padded tables follow the descending schedule
  and realize the same permutation.
* `Cslib.computableInPolyTime_bitGateDownTables`: native polynomial time for
  generating the descending schedule and padding its V-shaped split.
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

/-- Consume the next row at the first matching target, filling the other slots
with the supplied identity table. -/
private def padBitGateTables (identity : List ℕ) :
    List ℕ → List ℕ → List (List ℕ) → List (List ℕ)
  | [], _, _ => []
  | i :: schedule, t :: targets, row :: rows =>
    if i = t then row :: padBitGateTables identity schedule targets rows
    else identity :: padBitGateTables identity schedule (t :: targets) (row :: rows)
  | _ :: schedule, targets, rows => identity :: padBitGateTables identity schedule targets rows

private theorem padBitGateTables_spec {n count : ℕ} {R : Fin n → List ℕ → Prop}
    (identity : List ℕ) (hid : ∀ i, R i identity)
    (hidRun : ∀ j < count, identity.getD j 0 = j)
    (hrowRun : ∀ {i row}, R i row → ∀ j < count, row.getD j 0 < count)
    {schedule targets : List (Fin n)} {rows : List (List ℕ)}
    (hsub : targets.Sublist schedule) (hrows : List.Forall₂ R targets rows) :
    let padded := padBitGateTables identity (schedule.map Fin.val) (targets.map Fin.val) rows
    List.Forall₂ R schedule padded ∧
      ∀ j < count, padded.foldl (fun k row => row.getD k 0) j =
        rows.foldl (fun k row => row.getD k 0) j := by
  induction schedule generalizing targets rows with
  | nil =>
    have ht := List.eq_nil_of_sublist_nil hsub
    subst targets
    cases hrows
    exact ⟨.nil, fun _ _ => rfl⟩
  | cons i schedule ih =>
    cases hrows with
    | nil =>
      obtain ⟨hs, hfold⟩ := ih (List.nil_sublist schedule) List.Forall₂.nil
      refine ⟨.cons (hid i) hs, ?_⟩
      intro j hj
      simpa only [List.map_nil, List.map_cons, padBitGateTables, List.foldl_cons, hidRun j hj] using
        hfold j hj
    | @cons t row targets rows hrow hrows =>
      by_cases hit : i = t
      · subst t
        obtain ⟨hs, hfold⟩ := ih (List.cons_sublist_cons.mp hsub) hrows
        simp only [List.map_cons, padBitGateTables, ↓reduceIte, List.foldl_cons]
        exact ⟨.cons hrow hs, fun j hj => hfold _ (hrowRun hrow j hj)⟩
      · obtain ⟨hs, hfold⟩ := ih (hsub.of_cons_of_ne (Ne.symm hit)) (.cons hrow hrows)
        have hval : i.val ≠ t.val := fun h => hit (Fin.ext h)
        simp only [List.map_cons, padBitGateTables, hval, ↓reduceIte, List.foldl_cons]
        refine ⟨.cons (hid i) hs, fun j hj => ?_⟩
        rw [hidRun j hj]
        exact hfold j hj

/-- Emit the tables for `n` cycles of the descending targets on width-`n` words.
The identity rows use the length of the given permutation table. -/
def bitGateDownTables (n : ℕ) (perm : List ℕ) : List (List ℕ) :=
  let targets := (List.finRange n).reverse
  padBitGateTables (List.range perm.length) ((downSchedule n).map Fin.val)
    ((vShape targets).map Fin.val) (bitGateVShapeTables perm (targets.map Fin.val))

/-- On a full width-`n` permutation table, every row implements a gate on the
corresponding descending target. Successive lookups recover the input permutation. -/
theorem bitGateDownTables_spec {n : ℕ} (π : Equiv.Perm (Fin n → ZMod 2))
    (perm : List ℕ) (hlen : perm.length = 2 ^ n) :
    let idx := (Equiv.piCongrRight fun _ : Fin n => BitString.bitEquiv.toEquiv).trans
      (BitString.equivFin n)
    (∀ w, perm.getD (idx w).val 0 = (idx (π w)).val) →
      List.Forall₂ (fun i table =>
        table.length = perm.length ∧
          ∃ G, IsBitGate i G ∧ ∀ w, table.getD (idx w).val 0 = (idx (G w)).val)
        (downSchedule n) (bitGateDownTables n perm) ∧
      ∀ w, (bitGateDownTables n perm).foldl (fun j table => table.getD j 0) (idx w).val =
        (idx (π w)).val := by
  intro idx hperm
  let targets := (List.finRange n).reverse
  obtain ⟨hrows, hrun⟩ := bitGateVShapeTables_spec targets π perm hlen
    (fun j hj _ => absurd (by simp [targets]) hj) hperm
  have hsub : (vShape targets).Sublist (downSchedule n) := by
    simpa [targets, downSchedule] using vShape_sublist_flatten_replicate targets
  have hid (j : ℕ) (hj : j < 2 ^ n) : (List.range perm.length).getD j 0 = j := by
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_range, hlen] using hj),
      List.getElem_range]
  have hfits {i : Fin n} {row : List ℕ}
      (h : row.length = perm.length ∧ ∃ G, IsBitGate i G ∧
        ∀ w, row.getD (idx w).val 0 = (idx (G w)).val) (j : ℕ) (hj : j < 2 ^ n) :
      row.getD j 0 < 2 ^ n := by
    obtain ⟨v, hv⟩ := idx.surjective ⟨j, hj⟩
    obtain ⟨_, G, _, hG⟩ := h
    have he := hG v
    rw [hv] at he
    exact he ▸ (idx (G v)).isLt
  obtain ⟨hp, hfold⟩ := padBitGateTables_spec (List.range perm.length)
    (fun i => ⟨List.length_range, id, isBitGate_id i, fun w => hid _ (idx w).isLt⟩)
    hid hfits hsub hrows
  exact ⟨hp, fun w => (hfold _ (idx w).isLt).trans (hrun w)⟩

/-- At width three the ascent uses the second and third cycles, with identity
rows between its gates. The padded schedule still implements the eight-cycle. -/
private example :
    let perm := [1, 2, 3, 4, 5, 6, 7, 0]
    let gates := bitGateVShapeTables perm [2, 1, 0]
    let identity := List.range 8
    let rows := bitGateDownTables 3 perm
    rows = gates.take 3 ++
        [identity, gates.getD 3 [], identity, gates.getD 4 [], identity, identity] ∧
      identity.map (fun j => rows.foldl (fun i table => table.getD i 0) j) = perm := by decide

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

/-- The unconsumed V-shaped targets and tables, followed by the reversed output. -/
private structure GatePaddingState where
  targets : List ℕ
  rows : List (List ℕ)
  outputRev : List (List ℕ)

private abbrev encGateRow := encList encNat

private enc_structure encGatePaddingState : GatePaddingState where
  targets : (encList encUnary),
  rows : (encList encGateRow),
  outputRev : (encList encGateRow)

/-- Fill the next slot, consuming the next gate only when its target matches. -/
private def GatePaddingState.push (identity : List ℕ) (state : GatePaddingState)
    (target : ℕ) : GatePaddingState :=
  if state.targets.head? == some target && !state.rows.isEmpty then
    ⟨state.targets.tail, state.rows.tail, state.rows.headD [] :: state.outputRev⟩
  else
    ⟨state.targets, state.rows, identity :: state.outputRev⟩

private theorem GatePaddingState.reverse_fold (identity schedule : List ℕ)
    (state : GatePaddingState) :
    (schedule.foldl (GatePaddingState.push identity) state).outputRev.reverse =
      state.outputRev.reverse ++ padBitGateTables identity schedule state.targets state.rows := by
  induction schedule generalizing state with
  | nil => simp [padBitGateTables]
  | cons target schedule ih =>
    rw [List.foldl_cons, ih]
    rcases state with ⟨_ | ⟨t, ts⟩, _ | ⟨row, rows⟩, output⟩
    · simp [GatePaddingState.push, padBitGateTables, List.append_assoc]
    · simp [GatePaddingState.push, padBitGateTables, List.append_assoc]
    · simp [GatePaddingState.push, padBitGateTables, List.append_assoc]
    · by_cases ht : target = t
      · subst t
        simp [GatePaddingState.push, padBitGateTables, List.append_assoc]
      · simp [GatePaddingState.push, padBitGateTables, ht, Ne.symm ht, List.append_assoc]

private theorem GatePaddingState.push_size (identity : List ℕ) (state : GatePaddingState)
    (target : ℕ) :
    (encGatePaddingState (state.push identity target)).length ≤
      (encGatePaddingState state).length + (2 * (encGateRow identity).length + 1) := by
  rcases state with ⟨targets, _ | ⟨row, rows⟩, output⟩
  · simp only [GatePaddingState.push, List.isEmpty_nil, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
    enc_len [encGatePaddingState_apply, encGatePaddingStateFields]
  · have htail := length_encList_sublist encUnary (List.tail_sublist targets)
    by_cases ht : (targets.head? == some target) = true
    · simp only [GatePaddingState.push, List.isEmpty_cons, Bool.not_false, Bool.and_true, ht,
        ↓reduceIte, List.tail_cons, List.headD_cons]
      enc_len [encGatePaddingState_apply, encGatePaddingStateFields]
    · simp only [GatePaddingState.push, List.isEmpty_cons, Bool.not_false, Bool.and_true, ht,
        Bool.false_eq_true, ↓reduceIte]
      enc_len [encGatePaddingState_apply, encGatePaddingStateFields]

private theorem padBitGateTables_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {identity schedule targets : γ → List ℕ} {rows : γ → List (List ℕ)}
    (hid : ComputableInPolyTime identity enc encGateRow)
    (hs : ComputableInPolyTime schedule enc (encList encUnary))
    (ht : ComputableInPolyTime targets enc (encList encUnary))
    (hr : ComputableInPolyTime rows enc (encList encGateRow)) :
    ComputableInPolyTime (fun x => padBitGateTables (identity x) (schedule x) (targets x) (rows x))
      enc (encList encGateRow) := by
  let init (x : γ) : GatePaddingState := ⟨targets x, rows x, []⟩
  have hinit : ComputableInPolyTime init enc encGatePaddingState := by polytime [init]
  let stepEnc := encProd (encProd encGateRow encGatePaddingState) encUnary
  have hstep : ComputableInPolyTime
      (fun p : (List ℕ × GatePaddingState) × ℕ => p.1.2.push p.1.1 p.2)
      stepEnc encGatePaddingState := by
    have htargets : ComputableInPolyTime (fun p => p.1.2.targets) stepEnc (encList encUnary) := by
      polytime [stepEnc]
    have hrows : ComputableInPolyTime (fun p => p.1.2.rows) stepEnc (encList encGateRow) := by
      polytime [stepEnc]
    have htarget := ComputableInPolyTime.snd (encProd encGateRow encGatePaddingState) encUnary
    have hmatch := ComputableInPolyTime.beq
      ((ComputableInPolyTime.head? encUnary).comp htargets)
      ((ComputableInPolyTime.optionSome encUnary).comp htarget)
    have hremaining := ComputableInPolyTime.bool_not.comp
      ((ComputableInPolyTime.listIsEmpty' encGateRow).comp hrows)
    have hhead := (ComputableInPolyTime.headD (encA := encGateRow) []).comp hrows
    unfold GatePaddingState.push
    exact (ComputableInPolyTime.bool_and' hmatch hremaining).ite (by polytime [stepEnc])
      (by polytime [stepEnc])
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (step := GatePaddingState.push) hid hs hinit hstep
    (((PolyBounded.const 2).mul hid.polyBounded_length).add (.const 1))
    (fun x state target _ => state.push_size (identity x) target)
  have hreverse : ComputableInPolyTime (fun state : GatePaddingState => state.outputRev.reverse)
      encGatePaddingState (encList encGateRow) := by polytime
  exact (hreverse.comp hfold).of_enc_eq fun x => by
    rw [Function.comp_apply, GatePaddingState.reverse_fold]
    rfl

private theorem vShape_eq_append_reverse_dropLast {α : Type*} (targets : List α) :
    vShape targets = targets ++ targets.dropLast.reverse := by
  induction targets with
  | nil => rfl
  | cons t ts ih =>
    cases ts with
    | nil => rfl
    | cons s ts =>
      rw [vShape, ih, List.dropLast_cons_cons, List.reverse_cons]
      simp [List.append_assoc]

/-- The descending gate schedule is native polynomial-time in the unary word
width and framed binary permutation table. Each padding step either transfers
an existing gate row to the output or copies the fixed identity row. -/
theorem computableInPolyTime_bitGateDownTables :
    ComputableInPolyTime (fun p : ℕ × List ℕ => bitGateDownTables p.1 p.2)
      (encProd encUnary (encList encNat)) (encList (encList encNat)) := by
  let e := encProd encUnary encGateRow
  let descending (p : ℕ × List ℕ) := (List.range p.1).reverse
  let shape (p : ℕ × List ℕ) := descending p ++ (descending p).dropLast.reverse
  have hw := ComputableInPolyTime.fst encUnary encGateRow
  have hp := ComputableInPolyTime.snd encUnary encGateRow
  have hdesc : ComputableInPolyTime descending e (encList encUnary) :=
    (ComputableInPolyTime.listReverse encUnary).comp (ComputableInPolyTime.range.comp hw)
  have hshape : ComputableInPolyTime shape e (encList encUnary) := by
    simp only [shape, List.dropLast_eq_take]
    polytime
  have hs := (ComputableInPolyTime.flatten encUnary).comp
    (ComputableInPolyTime.replicate hw hdesc)
  have hid := ComputableInPolyTime.range_binary.comp
    ((ComputableInPolyTime.length_list encNat).comp hp)
  have hrows := computableInPolyTime_bitGateVShapeTables.comp (hp.prod hdesc)
  refine (padBitGateTables_polyTime hid hs hshape hrows).of_enc_eq fun p => ?_
  congr 1
  simp [bitGateDownTables, downSchedule, descending, shape, vShape_eq_append_reverse_dropLast,
    List.dropLast_eq_take, List.map_coe_finRange_eq_range]

end Cslib
