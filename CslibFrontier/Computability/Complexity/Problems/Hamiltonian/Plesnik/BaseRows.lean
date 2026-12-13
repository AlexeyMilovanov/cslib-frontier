/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.PatchRows
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Numbered rows of the Plesník host cycle

Write each station in order, with the exit slots directed to the next station's
entry. The two spare signed variable stations remain even for an empty formula.
This implementation uses the station and vertex order of the attributed host
cycle in `Base.base`.
-/

public section

namespace Cslib.Complexity.Plesnik.Base

open SlotGraph Station Turing.MultiTapeTM ComputableInPolyTime

private def stationRow {V : Type} [DecidableEq V] (num : Numbering V) (g : Station V)
    (offset next : ℕ) (i : Fin num.size) : SlotRow :=
  let u := num.decode i
  let slot (s : Bool) :=
    (if u = g.exit then next else offset + (num.encode (g.dest u s)).val, g.enabled u s)
  ⟨slot false, slot true⟩

private def stationRows {V : Type} [DecidableEq V] (num : Numbering V) (g : Station V)
    (offset next : ℕ) : List SlotRow :=
  List.ofFn (stationRow num g offset next)

private theorem stationRows_append {V W : Type} [DecidableEq V] [DecidableEq W]
    (a : Numbering V) (b : Numbering W) (g : Station V) (h : Station W) (offset next : ℕ) :
    stationRows (a.sum b) (g.append h) offset next =
      stationRows a g offset (offset + a.size + (b.encode h.entry).val) ++
        stationRows b h (offset + a.size) next := by
  unfold stationRows
  let f (i : Fin (a.size + b.size)) : SlotRow := stationRow (a.sum b) (g.append h) offset next i
  change List.ofFn f = _
  rw [List.ofFn_add]
  congr 1
  · congr 1
    funext i
    change f (i.castAdd b.size) = _
    by_cases hi : a.decode i = g.exit <;>
      simp [f, stationRow, Numbering.sum, Station.append, hi, Nat.add_assoc]
  · congr 1
    funext i
    simp [f, stationRow, Numbering.sum, Station.append, Nat.add_assoc]

private def repeatRows {V : Type} [DecidableEq V] (a : Numbering V) (g : Station V)
    (count offset next : ℕ) : List SlotRow :=
  (List.range count).flatMap fun j =>
    stationRows a g (offset + a.size * j)
      (if j + 1 < count then offset + a.size * (j + 1) + (a.encode g.entry).val else next)

private theorem line_entry {V W : Type} [DecidableEq V] (a : Numbering V) (b : Numbering W)
    (g : Station V) (h : Station W) (count : ℕ) :
    (((a.line b count).encode ((line g h count).entry)).val) =
      if count = 0 then (b.encode h.entry).val else (a.encode g.entry).val := by
  cases count <;> rfl

private theorem stationRows_line {V W : Type} [DecidableEq V] [DecidableEq W]
    (a : Numbering V) (b : Numbering W) (g : Station V) (h : Station W)
    (count offset next : ℕ) :
    stationRows (a.line b count) (line g h count) offset next =
      repeatRows a g count offset (offset + a.size * count + (b.encode h.entry).val) ++
        stationRows b h (offset + a.size * count) next := by
  induction count generalizing offset with
  | zero => change stationRows b h offset next = _; simp [repeatRows]
  | succ count ih =>
    change stationRows (a.sum (a.line b count)) (g.append (g.line h count)) offset next = _
    rw [stationRows_append, ih, line_entry]
    simp only [repeatRows, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      Nat.mul_zero, Nat.add_zero, List.append_assoc]
    congr 1
    · cases count <;> simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · have shift (j : ℕ) : offset + a.size + a.size * j = offset + a.size * (j + 1) := by
        simp [Nat.mul_succ, Nat.add_assoc, Nat.add_comm]
      simp only [← shift, Nat.add_assoc, Nat.succ_lt_succ_iff]

private theorem stationRows_close {V : Type} [DecidableEq V]
    (num : Numbering V) (g : Station V) :
    stationRows num g 0 (num.encode g.entry).val = slotRows (num.renumber g.close) := by
  rw [stationRows, List.ofFn_eq_map, slotRows]
  apply List.map_congr_left
  intro i _
  simp only [stationRow, Numbering.renumber, Station.close, Nat.zero_add]
  split <;> rfl

private def pairNumbering : Numbering Pair := (Numbering.fin 2).sum (Numbering.fin 2)

/-- The clause stations, relay stations, variable stations and spare pair in host-cycle order. -/
def baseRows (clauses relays n : ℕ) : List SlotRow :=
  let relayOffset := 24 * clauses
  let varOffset := relayOffset + 2 * relays
  let spareOffset := varOffset + 4 * n
  repeatRows (Numbering.fin 24) ThreeOr.clauseStation clauses 0 relayOffset ++
    repeatRows (Numbering.fin 2) doubleStation relays relayOffset varOffset ++
    repeatRows pairNumbering varPair n varOffset spareOffset ++
    stationRows pairNumbering varPair spareOffset 0

/-- The initial slot table is exactly the host graph under the base numbering. -/
theorem baseRows_eq (clauses relays n : ℕ) :
    baseRows clauses relays n =
      slotRows ((Numbering.baseNumbering clauses relays n).renumber
        (base clauses relays n)) := by
  let a := Numbering.fin 24
  let b := Numbering.fin 2
  let midNum := b.line (pairNumbering.line pairNumbering n) relays
  let mid := doubleStation.line (varPair.line varPair n) relays
  change _ = slotRows ((a.line midNum clauses).renumber
    (ThreeOr.clauseStation.line mid clauses).close)
  have hpair : (pairNumbering.encode varPair.entry).val = 0 := rfl
  have hvar : ((pairNumbering.line pairNumbering n).encode (varPair.line varPair n).entry).val =
      0 := by rw [line_entry, hpair, ite_self]
  have hrelay : (b.encode doubleStation.entry).val = 0 := rfl
  have hmid : (midNum.encode mid.entry).val = 0 := by
    change ((b.line (pairNumbering.line pairNumbering n) relays).encode
      (doubleStation.line (varPair.line varPair n) relays).entry).val = _
    rw [line_entry, hvar, hrelay, ite_self]
  have hclause : (a.encode ThreeOr.clauseStation.entry).val = 0 := rfl
  have hroot : ((a.line midNum clauses).encode (ThreeOr.clauseStation.line mid clauses).entry).val =
      0 := by rw [line_entry a midNum ThreeOr.clauseStation mid, hmid, hclause, ite_self]
  rw [← stationRows_close, hroot, stationRows_line, hmid]
  unfold midNum mid
  rw [stationRows_line, stationRows_line, hvar, hpair]
  simp only [baseRows, Nat.add_zero, Nat.zero_add, List.append_assoc]
  rfl

private theorem computableInPolyTime_stationRows {X V : Type} [DecidableEq V]
    {enc : X ↪ List Bool} {offset next : X → ℕ} (num : Numbering V) (g : Station V)
    (hoffset : ComputableInPolyTime offset enc encNat)
    (hnext : ComputableInPolyTime next enc encNat) :
    ComputableInPolyTime (fun x => stationRows num g (offset x) (next x)) enc encSlotRows := by
  let names := Cslib.Encoding.encFin num.size
  let input := encProd enc names
  have x := fst enc names
  have i := snd enc names
  have isExit := ((of_finite (fun j => decide (num.decode j = g.exit))) :
    ComputableInPolyTime _ names encBool).comp i
  have slot (side : Bool) : ComputableInPolyTime
      (fun p : X × Fin num.size =>
        (if num.decode p.2 = g.exit then next p.1
          else offset p.1 + (num.encode (g.dest (num.decode p.2) side)).val,
          g.enabled (num.decode p.2) side)) input (encProd encNat encBool) := by
    have localDest : ComputableInPolyTime
        (fun j => (num.encode (g.dest (num.decode j) side)).val) names encNat := of_finite _
    have enabled : ComputableInPolyTime
        (fun j => g.enabled (num.decode j) side) names encBool := of_finite _
    have dest := isExit.ite (hnext.comp x) (binary_add' (hoffset.comp x) (localDest.comp i))
    exact (dest.prod (enabled.comp i)).of_enc_eq (by rintro ⟨x, j⟩; simp)
  simp only [stationRows, List.ofFn_eq_map]
  exact mapWithInput (f := fun x j => stationRow num g (offset x) (next x) j)
    (const (List.finRange num.size)) (encSlotRow_mk_polyTime (slot false) (slot true))

private theorem computableInPolyTime_repeatRows {X V : Type} [DecidableEq V]
    {enc : X ↪ List Bool} {count offset next : X → ℕ} (num : Numbering V) (g : Station V)
    (hcount : ComputableInPolyTime count enc encUnary)
    (hoffset : ComputableInPolyTime offset enc encNat)
    (hnext : ComputableInPolyTime next enc encNat) :
    ComputableInPolyTime (fun x => repeatRows num g (count x) (offset x) (next x))
      enc encSlotRows := by
  have x := fst enc encNat
  have j := snd enc encNat
  have offset' := hoffset.comp x
  have after := binary_add' j (const 1)
  have inside := binary_lt' after (unary_to_binary.comp (hcount.comp x))
  have home := binary_add' offset' (binary_mul' (const num.size) j)
  have nextHome := binary_add' (binary_add' offset' (binary_mul' (const num.size) after))
    (const (num.encode g.entry).val)
  have target := inside.ite nextHome (hnext.comp x)
  refine flatMapWithInput (range_binary.comp hcount)
    (computableInPolyTime_stationRows num g home ?_)
  exact target.of_enc_eq (by rintro ⟨x, j⟩; simp)

/-- Build the initial slot table in polynomial time from unary station counts.
Vertex labels in the result are binary. -/
theorem computableInPolyTime_baseRows {X : Type} {enc : X ↪ List Bool}
    {clauses relays n : X → ℕ}
    (hc : ComputableInPolyTime clauses enc encUnary)
    (hr : ComputableInPolyTime relays enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x => baseRows (clauses x) (relays x) (n x)) enc encSlotRows := by
  have relayOffset := binary_mul' (const 24) (unary_to_binary.comp hc)
  have varOffset := binary_add' relayOffset (binary_mul' (const 2) (unary_to_binary.comp hr))
  have spareOffset := binary_add' varOffset (binary_mul' (const 4) (unary_to_binary.comp hn))
  have first := computableInPolyTime_repeatRows (Numbering.fin 24) ThreeOr.clauseStation
    hc (const 0) relayOffset
  have middle := computableInPolyTime_repeatRows (Numbering.fin 2) doubleStation
    hr relayOffset varOffset
  have penultimate := computableInPolyTime_repeatRows pairNumbering varPair hn varOffset spareOffset
  have last := computableInPolyTime_stationRows pairNumbering varPair spareOffset (const 0)
  let appendRows {f g : X → List SlotRow} (hf : ComputableInPolyTime f enc encSlotRows)
      (hg : ComputableInPolyTime g enc encSlotRows) := (listAppend encSlotRow).comp (hf.prod hg)
  exact appendRows (appendRows (appendRows first middle) penultimate) last

end Cslib.Complexity.Plesnik.Base
