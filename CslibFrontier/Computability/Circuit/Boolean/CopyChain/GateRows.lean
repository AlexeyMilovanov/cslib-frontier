/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.CopyChain.PortTable
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Executable gate rows for copy chains

A raw De Morgan circuit supplies the operation and the wire numbers read by each gate.
Allocate two pins per operation, padding short argument lists with label zero. Keep the
original operations at their original labels and follow them with the copy gates, using the
shared supplying-port table for both groups. Inputs and dedicated spare labels are free.

## Main results

* `Cslib.Circuits.Boolean.getD_copyChainSourcePins`: the two source labels of a raw gate.
* `Cslib.Circuits.Boolean.getD_copyChainGateRows_original`: the original operation and its
  two supplying ports.
* `Cslib.Circuits.Boolean.getD_copyChainGateRows_copy`: the predecessor and spare for a copy.
* `Cslib.Circuits.Boolean.copyChainGateRows_supply_spec`: bounded, distinct supplying ports
  across the occupied rows.
* `Cslib.Circuits.Boolean.computableInPolyTime_copyChainGateRows`: native row emission for #8457.
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM ComputableInPolyTime

/-- The operation and supplying ports at one occupied label in a normalized circuit. -/
structure CopyChainGateRow where
  /-- An original De Morgan operation, or `none` for the projection onto the first input. -/
  op : Option Op
  /-- Supplying label and port bit for the zero input. -/
  inputZero : ℕ × Bool
  /-- Supplying label and port bit for the one input. -/
  inputOne : ℕ × Bool
  deriving DecidableEq

/-- The supplying port for the input selected by `pin`. -/
@[expose] def CopyChainGateRow.supply (row : CopyChainGateRow) (pin : Bool) : ℕ × Bool :=
  if pin then row.inputOne else row.inputZero

/-- Encode the silent optional operation, then the two input ports in order. Each port
contains a binary label followed by its bit. -/
enc_structure encCopyChainGateRow : CopyChainGateRow where
  op : (encSilentOption encOp), inputZero : (encProd encNat encBool),
  inputOne : (encProd encNat encBool)

/-- List two source labels per raw gate, taking a missing argument to be label zero. -/
@[expose] def copyChainSourcePins (gates : List (Op × List ℕ)) : List ℕ :=
  gates.flatMap fun gate => [gate.2.getD 0 0, gate.2.getD 1 0]

/-- The source list has one pair per original gate. -/
theorem length_copyChainSourcePins (gates : List (Op × List ℕ)) :
    (copyChainSourcePins gates).length = 2 * gates.length := calc
  (copyChainSourcePins gates).length = gates.length * 2 :=
    List.length_flatMap_of_forall_length_eq fun _ _ => rfl
  _ = 2 * gates.length := Nat.mul_comm _ _

/-- Each pair in the source list reads the first two argument labels, using zero for an
absent argument. -/
theorem getD_copyChainSourcePins {gates : List (Op × List ℕ)} {j : ℕ} (hj : j < gates.length)
    (s : Fin 2) : (copyChainSourcePins gates).getD (2 * j + s.val) 0 = gates[j].2.getD s.val 0 := by
  rw [copyChainSourcePins, List.getD_eq_getElem?_getD, Nat.mul_comm 2 j,
    List.getElem?_flatMap_mul_add gates (fun g => [g.2.getD 0 0, g.2.getD 1 0]) 2
      (fun _ _ => rfl) hj s.isLt]
  fin_cases s <;> rfl

private def rowsOfPorts (gates : List (Op × List ℕ)) (ports : List (ℕ × Bool)) :
    List CopyChainGateRow :=
  let count := 2 * gates.length
  ((List.range gates.length).map fun j =>
    ⟨some (gates.getD j (.const false, [])).1,
      ports.getD (2 * j) (0, false), ports.getD (2 * j + 1) (0, false)⟩) ++
  (List.range count).map fun p =>
    ⟨none, ports.getD (count + p) (0, false), ports.getD (count + (count + p)) (0, false)⟩

/-- Emit the occupied rows in label order, starting at `inputs`. Original gates come first,
then the two copies per original gate. The output wire keeps its original label. -/
def copyChainGateRows (inputs : ℕ) (gates : List (Op × List ℕ)) : List CopyChainGateRow :=
  rowsOfPorts gates (copyChainPortTable (copyChainSourcePins gates) (inputs + gates.length))

/-- The occupied rows consist of each original gate and one copy for each of its two pins. -/
theorem length_copyChainGateRows (inputs : ℕ) (gates : List (Op × List ℕ)) :
    (copyChainGateRows inputs gates).length = 3 * gates.length := by
  simp only [copyChainGateRows, rowsOfPorts, List.length_append, List.length_map, List.length_range]
  omega

/-- Each original gate keeps its operation and reads port zero of both of its copies. -/
theorem getD_copyChainGateRows_original (inputs : ℕ) {gates : List (Op × List ℕ)}
    {j : ℕ} (hj : j < gates.length) (fallback : CopyChainGateRow) :
    (copyChainGateRows inputs gates).getD j fallback =
      ⟨some gates[j].1, (inputs + gates.length + 2 * j, false),
        (inputs + gates.length + (2 * j + 1), false)⟩ := by
  have hzero : 2 * j < (copyChainSourcePins gates).length := by
    rw [length_copyChainSourcePins]
    omega
  have hone : 2 * j + 1 < (copyChainSourcePins gates).length := by
    rw [length_copyChainSourcePins]
    omega
  rw [copyChainGateRows, rowsOfPorts, List.getD_append _ _ _ _ (by simpa using hj),
    List.getD_map_range _ _ hj, List.getD_eq_getElem _ _ hj,
    (getD_copyChainPortTable _ hzero _).1, (getD_copyChainPortTable _ hone _).1]

/-- Each added row copies its predecessor and reads its own spare on the ignored input. -/
theorem getD_copyChainGateRows_copy (inputs : ℕ) {gates : List (Op × List ℕ)}
    {p : ℕ} (hp : p < 2 * gates.length) (fallback : CopyChainGateRow) :
    (copyChainGateRows inputs gates).getD (gates.length + p) fallback =
      ⟨none, copyChainPredecessor (copyChainSourcePins gates) (inputs + gates.length) p,
        (inputs + gates.length + 2 * gates.length + p, false)⟩ := by
  rw [copyChainGateRows, rowsOfPorts, List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left]
  rw [List.getD_map_range _ _ hp]
  have hp' : p < (copyChainSourcePins gates).length := by rwa [length_copyChainSourcePins]
  have h := (getD_copyChainPortTable (inputs + gates.length) hp' (0, false)).2
  rw [length_copyChainSourcePins] at h
  rw [h.1, h.2]

private def rowSupplyIndex (count row : ℕ) (pin : Bool) : ℕ :=
  if row < count then 2 * row + pin.toNat
  else 2 * count + (2 * count * pin.toNat + (row - count))

private theorem rowSupplyIndex_lt {count row : ℕ} (hrow : row < 3 * count) (pin : Bool) :
    rowSupplyIndex count row pin < 3 * (2 * count) := by
  cases pin <;> unfold rowSupplyIndex <;> split <;> simp only [Bool.toNat_false,
    Bool.toNat_true, Nat.mul_zero, Nat.mul_one] <;> omega

private theorem rowSupplyIndex_inj {count row row' : ℕ} {pin pin' : Bool}
    (hrow : row < 3 * count) (hrow' : row' < 3 * count)
    (heq : rowSupplyIndex count row pin = rowSupplyIndex count row' pin') :
    row = row' ∧ pin = pin' := by
  cases pin <;> cases pin' <;> unfold rowSupplyIndex at heq <;> split at heq <;>
    split at heq <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.mul_zero,
      Nat.mul_one] at heq <;> first | exact ⟨by omega, rfl⟩ | omega

private theorem copyChainGateRows_supply_eq (inputs : ℕ) {gates : List (Op × List ℕ)}
    (row : Fin (copyChainGateRows inputs gates).length) (pin : Bool) :
    (copyChainGateRows inputs gates)[row.val].supply pin =
      (copyChainPortTable (copyChainSourcePins gates) (inputs + gates.length)).getD
        (rowSupplyIndex gates.length row.val pin) (0, false) := by
  let fallback : CopyChainGateRow := ⟨none, (0, false), (0, false)⟩
  let ports := copyChainPortTable (copyChainSourcePins gates) (inputs + gates.length)
  rw [← List.getD_eq_getElem _ fallback row.isLt]
  change ((rowsOfPorts gates ports).getD row.val fallback).supply pin = _
  rw [rowsOfPorts]
  by_cases h : row.val < gates.length
  · rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_map_range _ _ h,
      rowSupplyIndex, ite_eq_left h]
    cases pin <;> rfl
  · have hp : row.val - gates.length < 2 * gates.length := by
      have := row.isLt.trans_le (length_copyChainGateRows inputs gates).le
      omega
    rw [List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h)]
    simp only [List.length_map, List.length_range]
    rw [List.getD_map_range _ _ hp, rowSupplyIndex, ite_eq_right h]
    cases pin <;> simp [CopyChainGateRow.supply, ports]

/-- If all listed source labels are original wires, the occupied rows use each supplying
port at most once. Every supplying label is among the inputs, gates, copies, and spares.
The source-pin list uses original label zero for absent arguments. -/
theorem copyChainGateRows_supply_spec (inputs : ℕ) (gates : List (Op × List ℕ))
    (hargs : ∀ gate ∈ gates, ∀ j ∈ gate.2, j < inputs + gates.length) :
    let rows := copyChainGateRows inputs gates
    let supply := fun p : Fin rows.length × Bool => rows[p.1.val].supply p.2
    Function.Injective supply ∧ ∀ p, (supply p).1 < inputs + 5 * gates.length := by
  intro rows supply
  let qs := copyChainSourcePins gates
  let ports := copyChainPortTable qs (inputs + gates.length)
  have hqs : ∀ p < qs.length, qs.getD p 0 < inputs + gates.length := by
    intro p hp
    rw [List.getD_eq_getElem _ _ hp]
    obtain ⟨gate, hg, hpin⟩ := List.mem_flatMap.mp (List.getElem_mem hp)
    have hzero : 0 < inputs + gates.length :=
      Nat.add_pos_right inputs (List.length_pos_of_mem hg)
    have hread (j : ℕ) : gate.2.getD j 0 < inputs + gates.length :=
      (List.getD_mem_or gate.2 j 0).elim (hargs gate hg _) (fun h => by rwa [h])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpin
    rcases hpin with h | h
    · rw [h]
      exact hread 0
    · rw [h]
      exact hread 1
  have hlen := length_copyChainGateRows inputs gates
  have hidx (p : Fin rows.length × Bool) : rowSupplyIndex gates.length p.1.val p.2 <
      ports.length := by
    rw [show ports.length = 3 * (2 * gates.length) by
      simp only [ports, qs, length_copyChainPortTable, length_copyChainSourcePins]]
    exact rowSupplyIndex_lt (p.1.isLt.trans_le hlen.le) p.2
  have hget (p : Fin rows.length × Bool) :
      supply p = ports[rowSupplyIndex gates.length p.1.val p.2]'(hidx p) := by
    rw [← List.getD_eq_getElem _ (0, false) (hidx p)]
    exact copyChainGateRows_supply_eq inputs p.1 p.2
  constructor
  · intro p q heq
    rw [hget p, hget q] at heq
    have hi := List.nodup_iff_injective_getElem.mp (copyChainPortTable_nodup hqs)
      (a₁ := ⟨_, hidx p⟩) (a₂ := ⟨_, hidx q⟩) heq
    obtain ⟨hrow, hpin⟩ := rowSupplyIndex_inj (p.1.isLt.trans_le hlen.le)
      (q.1.isLt.trans_le hlen.le)
      (congrArg Fin.val hi)
    exact Prod.ext (Fin.ext hrow) hpin
  · intro p
    rw [hget p]
    have hb := fst_lt_of_mem_copyChainPortTable hqs (List.getElem_mem (hidx p))
    rw [show qs.length = 2 * gates.length from length_copyChainSourcePins gates] at hb
    omega

private theorem computableInPolyTime_copyChainSourcePins :
    ComputableInPolyTime copyChainSourcePins (encList encGate) (encList encNat) := by
  polytime [copyChainSourcePins]

private theorem computableInPolyTime_rowsOfPorts :
    ComputableInPolyTime (fun x => rowsOfPorts x.1 x.2)
      (encProd (encList encGate) (encList (encProd encNat encBool)))
      (encList encCopyChainGateRow) := by
  let encPort := encProd encNat encBool
  let inp := encProd (encList encGate) (encList encPort)
  have horiginal : ComputableInPolyTime
      (fun x : List (Op × List ℕ) × List (ℕ × Bool) => List.range x.1.length)
      inp (encList encUnary) := by polytime [inp]
  have hcopyCount : ComputableInPolyTime (fun x : List (Op × List ℕ) × List (ℕ × Bool) =>
      2 * x.1.length) inp encUnary := by polytime [inp]
  have hcopyRange := range.comp hcopyCount
  have hcopyContext := hcopyCount.prod (snd (encList encGate) (encList encPort))
  have hcopyRow : ComputableInPolyTime (fun x : (ℕ × List (ℕ × Bool)) × ℕ =>
      (⟨none, x.1.2.getD (x.1.1 + x.2) (0, false),
        x.1.2.getD (x.1.1 + (x.1.1 + x.2)) (0, false)⟩ : CopyChainGateRow))
      (encProd (encProd encUnary (encList encPort)) encUnary) encCopyChainGateRow := by
    polytime [encPort]
  have hcopy := mapWith hcopyRow hcopyContext hcopyRange
  have hrow : ComputableInPolyTime (fun x : (List (Op × List ℕ) × List (ℕ × Bool)) × ℕ =>
      (⟨some (x.1.1.getD x.2 (.const false, [])).1,
        x.1.2.getD (2 * x.2) (0, false),
        x.1.2.getD (2 * x.2 + 1) (0, false)⟩ : CopyChainGateRow))
      (encProd inp encUnary) encCopyChainGateRow := by
    polytime [inp, encPort]
  have hold := mapWithInput
    (f := fun x j => (⟨some (x.1.getD j (.const false, [])).1,
      x.2.getD (2 * j) (0, false), x.2.getD (2 * j + 1) (0, false)⟩ : CopyChainGateRow))
    horiginal hrow
  polytime [rowsOfPorts]

/-- Emit the gate rows in native polynomial time from the unary input count and the
framed raw gate list. The supplying-port table is computed before emitting either block. -/
theorem computableInPolyTime_copyChainGateRows :
    ComputableInPolyTime (fun x => copyChainGateRows x.1 x.2)
      (encProd encUnary (encList encGate)) (encList encCopyChainGateRow) := by
  have hgates := snd encUnary (encList encGate)
  have hlabels : ComputableInPolyTime (fun x : ℕ × List (Op × List ℕ) => x.1 + x.2.length)
      (encProd encUnary (encList encGate)) encNat := unary_to_binary.comp (by polytime)
  have hsources := computableInPolyTime_copyChainSourcePins.comp hgates
  have hports := computableInPolyTime_copyChainPortTable.comp (hsources.prod hlabels)
  exact computableInPolyTime_rowsOfPorts.comp (hgates.prod hports)

/-- A two-input gate reading one wire twice retains its operation and gets two copy rows. -/
private example : copyChainGateRows 1 [(.and, [0, 0])] =
    [⟨some .and, (2, false), (3, false)⟩, ⟨none, (0, false), (4, false)⟩,
      ⟨none, (2, true), (5, false)⟩] := by decide

end Cslib.Circuits.Boolean
