/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.CopyChain.GateRows
public import CslibFrontier.Computability.Circuit.Encoding.ArgumentBounds
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.BitString.ZModTwo.EquivFin
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Word labels for executable copy-chain gates

The occupied gate rows occupy consecutive labels starting just after the inputs. An
indexing equivalence turns those labels into words. Inputs and labels beyond the
occupied rows have no gate. The supplier of a gate pin comes from the executable
row and retains both its label and its port bit.

## Main results

* `Cslib.Circuits.Boolean.copyChainWordGate_at`: the word at an occupied label
  implements that row's operation.
* `Cslib.Circuits.Boolean.computableInPolyTime_copyChainGateRowAt`: native lookup at
  a binary label amongst the occupied rows.
* `Cslib.Circuits.Boolean.copyChainActiveWordEquiv`: occupied words are indexed
  by the finite row positions. `copyChainActiveWordEquiv_index` recovers the numeric label.
* `Cslib.Circuits.Boolean.copyChainWordSupply_at`: decoding the injective word supplier
  recovers the row's supplying port.
* `Cslib.Circuits.Boolean.copyChainWordGate_equations_iff`: the word equations are
  exactly the emitted row equations under the indexing equivalence.
* `Cslib.Circuits.Program.exists_copyChainWordValuation_iff`: word valuations
  extend exactly the original program traces.
-/

public section

namespace Cslib.Circuits.Boolean

/-- Look up a row at its numeric label. The gate rows follow the inputs. -/
@[expose] def copyChainGateRowAt (inputs : ℕ) (rows : List CopyChainGateRow) (label : ℕ) :
    Option CopyChainGateRow :=
  if inputs ≤ label then rows[label - inputs]? else none

open Turing.MultiTapeTM ComputableInPolyTime in
/-- Lookup is polynomial time in the encoded input count, rows, and binary label. -/
theorem computableInPolyTime_copyChainGateRowAt :
    ComputableInPolyTime (fun q => copyChainGateRowAt q.1 q.2.1 q.2.2)
      (encProd encNat (encProd (encList encCopyChainGateRow) encNat))
      (encSilentOption encCopyChainGateRow) := by
  let encRows := encList encCopyChainGateRow
  let encQuery := encProd encRows encNat
  have hinputs := fst encNat encQuery
  have hquery := snd encNat encQuery
  have hlabel := hquery.snd'
  have hrow := listGetElem?_binary_with hquery.fst' (binary_sub' hlabel hinputs)
  unfold copyChainGateRowAt
  simpa only [decide_eq_true_eq] using
    (ite (binary_le' hinputs hlabel) hrow (const none))

/-- Interpret the row at the word's label, when the label lies in the occupied interval. -/
@[expose] def copyChainWordGate {w : ℕ} (index : (Fin w → ZMod 2) ≃ Fin (2 ^ w))
    (inputs : ℕ) (rows : List CopyChainGateRow) (word : Fin w → ZMod 2) :
    Option (Bool → Bool → Bool) :=
  (copyChainGateRowAt inputs rows (index word).val).map CopyChainGateRow.eval

/-- A word names an occupied gate exactly when its label is in the row interval. -/
theorem copyChainWordGate_isSome_iff {w : ℕ} (index : (Fin w → ZMod 2) ≃ Fin (2 ^ w))
    (inputs : ℕ) (rows : List CopyChainGateRow) (word : Fin w → ZMod 2) :
    (copyChainWordGate index inputs rows word).isSome ↔
      inputs ≤ (index word).val ∧ (index word).val - inputs < rows.length := by
  by_cases h : inputs ≤ (index word).val <;> simp [copyChainWordGate, copyChainGateRowAt, h]

/-- At an occupied label the word gate is the corresponding row operation. -/
theorem copyChainWordGate_at {w : ℕ} (index : (Fin w → ZMod 2) ≃ Fin (2 ^ w))
    (inputs : ℕ) (rows : List CopyChainGateRow) (hroom : inputs + rows.length ≤ 2 ^ w)
    (row : Fin rows.length) :
    copyChainWordGate index inputs rows (index.symm ((Fin.natAdd inputs row).castLE hroom)) =
      some rows[row.val].eval := by
  simp [copyChainWordGate, copyChainGateRowAt]

/-- With room for all rows, row positions correspond exactly to words carrying gates. -/
@[expose] def copyChainActiveWordEquiv {w : ℕ} (index : (Fin w → ZMod 2) ≃ Fin (2 ^ w))
    (inputs : ℕ) (rows : List CopyChainGateRow) (hroom : inputs + rows.length ≤ 2 ^ w) :
    Fin rows.length ≃ {word // (copyChainWordGate index inputs rows word).isSome} where
  toFun row := ⟨index.symm ((Fin.natAdd inputs row).castLE hroom), by
    rw [copyChainWordGate_at index inputs rows hroom row]
    rfl⟩
  invFun word := ⟨(index word.val).val - inputs,
    ((copyChainWordGate_isSome_iff index inputs rows word.val).mp word.property).2⟩
  left_inv row := Fin.ext (by simp)
  right_inv word := by
    have h := ((copyChainWordGate_isSome_iff index inputs rows word.val).mp word.property).1
    apply Subtype.ext (index.injective (Fin.ext ?_))
    rw [Equiv.apply_symm_apply]
    exact Nat.add_sub_of_le h

/-- The occupied word encodes its row label, offset by the input count. -/
theorem copyChainActiveWordEquiv_index {w : ℕ} (index : (Fin w → ZMod 2) ≃ Fin (2 ^ w))
    (inputs : ℕ) (rows : List CopyChainGateRow) (hroom : inputs + rows.length ≤ 2 ^ w)
    (row : Fin rows.length) :
    (index (copyChainActiveWordEquiv index inputs rows hroom row).val).val = inputs + row.val :=
  congrArg Fin.val (index.apply_symm_apply ((Fin.natAdd inputs row).castLE hroom))

/-- Assign the supplying word and bit to every occupied pin. The bounds on the original
arguments and on the word capacity ensure that the row suppliers fit and are injective. -/
def copyChainWordSupply {w : ℕ} (index : (Fin w → ZMod 2) ≃ Fin (2 ^ w))
    (inputs : ℕ) (gates : List (Op × List ℕ))
    (hargs : ∀ gate ∈ gates, ∀ j ∈ gate.2, j < inputs + gates.length)
    (hroom : inputs + 5 * gates.length ≤ 2 ^ w) :
    ({word // (copyChainWordGate index inputs (copyChainGateRows inputs gates) word).isSome} ×
      ZMod 2) ↪ ((Fin w → ZMod 2) × ZMod 2) :=
  let rows := copyChainGateRows inputs gates
  have hrows : inputs + rows.length ≤ 2 ^ w := by
    rw [show rows.length = 3 * gates.length from length_copyChainGateRows inputs gates]
    omega
  have hs := copyChainGateRows_supply_spec inputs gates hargs
  let numericSupply : (Fin rows.length × Bool) ↪ (Fin (2 ^ w) × Bool) :=
    ⟨fun p => (⟨(rows[p.1.val].supply p.2).1, (hs.2 p).trans_le hroom⟩,
        (rows[p.1.val].supply p.2).2),
      fun a b h => hs.1 (Prod.ext (congrArg (Fin.val ∘ Prod.fst) h)
        (congrArg (Prod.snd : Fin (2 ^ w) × Bool → Bool) h))⟩
  ((copyChainActiveWordEquiv index inputs rows hrows).symm.toEmbedding.prodMap
    BitString.bitEquiv.toEquiv.toEmbedding
    |>.trans numericSupply).trans
      (index.symm.toEmbedding.prodMap BitString.bitEquiv.symm.toEquiv.toEmbedding)

/-- At the word for an occupied row, the supplying word decodes to that row's supplying
label, and its supplying bit is the bit recorded in the row. -/
theorem copyChainWordSupply_at {w : ℕ} (index : (Fin w → ZMod 2) ≃ Fin (2 ^ w))
    (inputs : ℕ) (gates : List (Op × List ℕ))
    (hargs : ∀ gate ∈ gates, ∀ j ∈ gate.2, j < inputs + gates.length)
    (hroom : inputs + 5 * gates.length ≤ 2 ^ w)
    (row : Fin (copyChainGateRows inputs gates).length) (pin : ZMod 2) :
    let rows := copyChainGateRows inputs gates
    let hrows : inputs + rows.length ≤ 2 ^ w := by
      rw [length_copyChainGateRows]
      omega
    let word := index.symm ((Fin.natAdd inputs row).castLE hrows)
    let active : (copyChainWordGate index inputs rows word).isSome := by
      rw [copyChainWordGate_at]
      rfl
    let supply := copyChainWordSupply index inputs gates hargs hroom (⟨word, active⟩, pin)
    ((index supply.1).val, BitString.bitEquiv supply.2) =
      rows[row.val].supply (BitString.bitEquiv pin) := by
  intro rows hrows word active supply
  let positions := copyChainActiveWordEquiv index inputs rows hrows
  let slot := positions.symm ⟨word, active⟩
  have hslot : slot = row := positions.symm_apply_apply row
  calc
    _ = rows[slot.val].supply (BitString.bitEquiv pin) := by
      let source := rows[slot.val].supply (BitString.bitEquiv pin)
      have hsource : source.1 < 2 ^ w :=
        ((copyChainGateRows_supply_spec inputs gates hargs).2
          (slot, BitString.bitEquiv pin)).trans_le hroom
      change ((index (index.symm ⟨source.1, hsource⟩)).val,
        BitString.bitEquiv (BitString.bitEquiv.symm source.2)) = source
      simp
    _ = _ := congrArg (fun j : Fin rows.length => rows[j.val].supply (BitString.bitEquiv pin)) hslot

/-- Evaluating words by their numeric labels satisfies the word gate equations exactly
when the numeric valuation satisfies every emitted row. -/
theorem copyChainWordGate_equations_iff {w : ℕ} (index : (Fin w → ZMod 2) ≃ Fin (2 ^ w))
    (inputs : ℕ) (gates : List (Op × List ℕ))
    (hargs : ∀ gate ∈ gates, ∀ j ∈ gate.2, j < inputs + gates.length)
    (hroom : inputs + 5 * gates.length ≤ 2 ^ w) (val : ℕ → Bool) :
    let rows := copyChainGateRows inputs gates
    let gate := copyChainWordGate index inputs rows
    let supply := copyChainWordSupply index inputs gates hargs hroom
    (∀ g f (hf : gate g = some f),
      val (index g).val =
        f (val (index (supply (⟨g, congrArg Option.isSome hf⟩, 0)).1).val)
          (val (index (supply (⟨g, congrArg Option.isSome hf⟩, 1)).1).val)) ↔
    ∀ r : Fin rows.length, let row := rows[r.val]
      val (inputs + r.val) = row.eval (val row.inputZero.1) (val row.inputOne.1) := by
  intro rows gate supply
  have hrows : inputs + rows.length ≤ 2 ^ w := by
    change inputs + (copyChainGateRows inputs gates).length ≤ _
    rw [length_copyChainGateRows]
    omega
  let positions := copyChainActiveWordEquiv index inputs rows hrows
  let word (r : Fin rows.length) := (positions r).val
  have hgate (r : Fin rows.length) : gate (word r) = some rows[r.val].eval :=
    copyChainWordGate_at index inputs rows hrows r
  have hindex (r : Fin rows.length) : (index (word r)).val = inputs + r.val :=
    copyChainActiveWordEquiv_index index inputs rows hrows r
  have hport (r : Fin rows.length) (b : ZMod 2) :
      (index (supply (⟨word r, congrArg Option.isSome (hgate r)⟩, b)).1).val =
        (rows[r.val].supply (BitString.bitEquiv b)).1 :=
    congrArg Prod.fst (copyChainWordSupply_at index inputs gates hargs hroom r b)
  have hrow (r : Fin rows.length) :
      (val (index (word r)).val =
        rows[r.val].eval
          (val (index (supply (⟨word r, congrArg Option.isSome (hgate r)⟩, 0)).1).val)
          (val (index (supply (⟨word r, congrArg Option.isSome (hgate r)⟩, 1)).1).val)) ↔
      val (inputs + r.val) =
        rows[r.val].eval (val rows[r.val].inputZero.1) (val rows[r.val].inputOne.1) := by
    rw [hindex, hport, hport]
    rfl
  constructor
  · intro hg r
    exact (hrow r).mp (hg _ _ (hgate r))
  · intro hr g f hf
    have hg : (gate g).isSome := congrArg Option.isSome hf
    obtain ⟨r, he⟩ := positions.surjective ⟨g, hg⟩
    obtain ⟨r', rfl⟩ : ∃ r', word r' = g := ⟨r, congrArg Subtype.val he⟩
    have he : rows[r'.val].eval = f := Option.some.inj ((hgate r').symm.trans hf)
    subst f
    exact (hrow r').mpr (hr r')

/-- The input and spare have no gate. The original AND uses both inputs, while a copy
keeps its first input even when the second is false. -/
private example :
    let index := BitString.zmodEquivFin 3
    let rows : List CopyChainGateRow :=
      [⟨some .and, (2, false), (0, true)⟩, ⟨none, (0, false), (3, false)⟩]
    let gate := copyChainWordGate index 1 rows
    (gate (index.symm 0)).isNone ∧ (gate (index.symm 3)).isNone ∧
      (gate (index.symm 1)).map (fun f => f true false) = some false ∧
      (gate (index.symm 2)).map (fun f => f true false) = some true := by
  simp only [copyChainWordGate, copyChainGateRowAt, Equiv.apply_symm_apply]
  decide

end Cslib.Circuits.Boolean

namespace Cslib.Circuits

open Boolean

/-- A width that fits the copy-chain budget also fits the original program wires. -/
theorem Program.copyChainWordRoom {σ : Signature} {n k w : ℕ} (p : Program σ n k)
    (hroom : n + 5 * p.code.length ≤ 2 ^ w) : n + k ≤ 2 ^ w := by
  rw [p.length_code] at hroom
  omega

/-- With enough word labels for the emitted rows and spares, a valuation of the
program wires extends to the executable word equations exactly when it is the program
trace at its input values. -/
theorem Program.exists_copyChainWordValuation_iff {n k w : ℕ}
    (p : Program signature n k)
    (index : (Fin w → ZMod 2) ≃ Fin (2 ^ w))
    (hroom : n + 5 * p.code.length ≤ 2 ^ w) (v : Wire n k → Bool) :
    let gates := p.code
    let rows := copyChainGateRows n gates
    let hargs := p.code_arguments_lt
    let gate := copyChainWordGate index n rows
    let supply := copyChainWordSupply index n gates hargs hroom
    let room := p.copyChainWordRoom hroom
    let word (i : Wire n k) := index.symm ((Wire.equivFin n k i).castLE room)
    (∃ val : (Fin w → ZMod 2) → Bool, (∀ i, val (word i) = v i) ∧
      ∀ g f (hf : gate g = some f),
        val g = f (val (supply (⟨g, congrArg Option.isSome hf⟩, 0)).1)
          (val (supply (⟨g, congrArg Option.isSome hf⟩, 1)).1)) ↔
      v = p.trace interpretation (fun i => v (.input i)) := by
  intro gates rows hargs gate supply room word
  have hsize : gates.length = k := Program.length_code p
  let raw (i : ℕ) := if hi : i < n + k then v (Wire.ofNat i hi) else false
  have hraw (i : Wire n k) : raw i.toNat = v i := by simp [raw, Wire.toNat_lt]
  have hline (j : Fin gates.length) : gates[j.val] =
      (p.lines (j.cast hsize)).code := by
    simp only [gates, Program.code_eq_ofFn_lines, List.getElem_ofFn]
    rfl
  have heval (j : Fin gates.length) :
      (raw (n + j.val) =
        interpretation gates[j.val].1 (fun a => raw (gates[j.val].2.getD a.val 0))) ↔
      (v (.gate (j.cast hsize)) =
        interpretation (p.lines (j.cast hsize)).op
          (fun a => v ((p.lines (j.cast hsize)).wires a))) := by
    have hread : raw (n + j.val) = v (.gate (j.cast hsize)) := hraw (.gate (j.cast hsize))
    generalize hcode : gates[j.val] = code
    rw [hline j] at hcode
    subst code
    simp only [Line.code, List.getD_ofFn, hraw, hread]
  have htrace :
      (∀ j : Fin gates.length, raw (n + j.val) =
        interpretation gates[j.val].1 (fun a => raw (gates[j.val].2.getD a.val 0))) ↔
        v = p.trace interpretation (fun i => v (.input i)) :=
    ⟨fun hv => Program.eq_trace_of_forall_gate (fun _ => rfl) fun j =>
      (heval (j.cast hsize.symm)).mp (hv (j.cast hsize.symm)),
      fun hv j => (heval j).mpr (hv.symm ▸ p.trace_gate interpretation _ _)⟩
  have hword (i : Wire n k) : (index (word i)).val = i.toNat := by
    simp [word, Wire.toNat]
  refine Iff.trans ?_ ((exists_copyChainGateRows_valuation_iff n gates hargs raw).trans htrace)
  constructor
  · rintro ⟨val, hv, hg⟩
    let num (i : ℕ) := if hi : i < 2 ^ w then val (index.symm ⟨i, hi⟩) else false
    have hnum (g : Fin w → ZMod 2) : num (index g).val = val g := by
      simp [num, (index g).isLt]
    refine ⟨num, ?_, (copyChainWordGate_equations_iff index n gates hargs hroom num).mp ?_⟩
    · intro i hi
      rw [hsize] at hi
      let wire : Wire n k := Wire.ofNat i hi
      have hw : wire.toNat = i := Wire.toNat_ofNat i hi
      rw [← hw, ← hword wire, hnum, hv, hword, hraw]
    · intro g f hf
      simpa only [hnum] using hg g f hf
  · rintro ⟨num, hn, hg⟩
    refine ⟨fun g => num (index g).val, ?_,
      (copyChainWordGate_equations_iff index n gates hargs hroom num).mpr hg⟩
    intro i
    change num (index (word i)).val = v i
    rw [hword, hn _ (by simpa only [hsize] using i.toNat_lt), hraw]

/-- A one-gate program reading the same true input twice admits exactly its true output. -/
private example :
    let p : Program signature 1 1 := Program.empty.gate ⟨.and, fun _ => .input 0⟩
    let index := BitString.zmodEquivFin 3
    let gates := p.code
    let gate := copyChainWordGate index 1 (copyChainGateRows 1 gates)
    let supply := copyChainWordSupply index 1 gates (by decide) (by decide)
    let word (i : Wire 1 1) :=
      index.symm ((Wire.equivFin 1 1 i).castLE (by decide))
    let admits (out : Bool) := ∃ val : (Fin 3 → ZMod 2) → Bool,
      (∀ i, val (word i) = Wire.elim (fun _ => true) (fun _ => out) i) ∧
      ∀ g f (hf : gate g = some f),
        val g = f (val (supply (⟨g, congrArg Option.isSome hf⟩, 0)).1)
          (val (supply (⟨g, congrArg Option.isSome hf⟩, 1)).1)
    admits true ∧ ¬ admits false := by
  intro p index gates gate supply word admits
  have he (out : Bool) :
      admits out ↔
        (Wire.elim (fun _ => true) (fun _ => out) : Wire 1 1 → Bool) =
          p.trace interpretation (fun _ => true) :=
    p.exists_copyChainWordValuation_iff index (by decide) _
  refine ⟨(he true).mpr ?_, fun h => Bool.false_ne_true
    (congrFun ((he false).mp h) (.gate 0))⟩
  funext i
  cases i with
  | input j => rfl
  | gate j =>
    have hj : j = 0 := Fin.eq_zero j
    subst j
    rfl

end Cslib.Circuits
