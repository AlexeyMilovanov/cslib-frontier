/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.CopyChain.GateRows
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# Word labels for executable copy-chain gates

The occupied gate rows occupy consecutive labels starting just after the inputs. An
indexing equivalence turns those labels into words. Inputs and labels beyond the
occupied rows have no gate. The supplier of a gate pin comes from the executable
row and retains both its label and its port bit.

## Main results

* `Cslib.Circuits.Boolean.copyChainWordGate_at`: the word at an occupied label
  implements that row's operation.
* `Cslib.Circuits.Boolean.copyChainWordSupply_at`: decoding the injective word supplier
  recovers the row's supplying port.
* `Cslib.Circuits.Boolean.copyChainWordGate_equations_iff`: the word equations are
  exactly the emitted row equations under the indexing equivalence.
-/

public section

namespace Cslib.Circuits.Boolean

/-- Interpret the row at the word's label, when the label lies in the occupied interval. -/
@[expose] def copyChainWordGate {w : ℕ} (index : (Fin w → ZMod 2) ≃ Fin (2 ^ w))
    (inputs : ℕ) (rows : List CopyChainGateRow) (word : Fin w → ZMod 2) :
    Option (Bool → Bool → Bool) :=
  if inputs ≤ (index word).val then rows[(index word).val - inputs]?.map CopyChainGateRow.eval
  else none

/-- A word names an occupied gate exactly when its label is in the row interval. -/
theorem copyChainWordGate_isSome_iff {w : ℕ} (index : (Fin w → ZMod 2) ≃ Fin (2 ^ w))
    (inputs : ℕ) (rows : List CopyChainGateRow) (word : Fin w → ZMod 2) :
    (copyChainWordGate index inputs rows word).isSome ↔
      inputs ≤ (index word).val ∧ (index word).val - inputs < rows.length := by
  by_cases h : inputs ≤ (index word).val <;> simp [copyChainWordGate, h]

/-- At an occupied label the word gate is the corresponding row operation. -/
theorem copyChainWordGate_at {w : ℕ} (index : (Fin w → ZMod 2) ≃ Fin (2 ^ w))
    (inputs : ℕ) (rows : List CopyChainGateRow) (hroom : inputs + rows.length ≤ 2 ^ w)
    (row : Fin rows.length) :
    copyChainWordGate index inputs rows (index.symm ((Fin.natAdd inputs row).castLE hroom)) =
      some rows[row.val].eval := by
  simp [copyChainWordGate]

private def copyChainActiveRow {w : ℕ} (index : (Fin w → ZMod 2) ≃ Fin (2 ^ w))
    (inputs : ℕ) (rows : List CopyChainGateRow) :
    {word // (copyChainWordGate index inputs rows word).isSome} ↪ Fin rows.length where
  toFun word := ⟨(index word.val).val - inputs,
    ((copyChainWordGate_isSome_iff index inputs rows word.val).mp word.property).2⟩
  inj' := by
    intro a b h
    have ha := ((copyChainWordGate_isSome_iff index inputs rows a.val).mp a.property).1
    have hb := ((copyChainWordGate_isSome_iff index inputs rows b.val).mp b.property).1
    have he : (index a.val).val - inputs = (index b.val).val - inputs := congrArg Fin.val h
    exact Subtype.ext (index.injective (Fin.ext (by omega)))

/-- Assign the supplying word and bit to every occupied pin. The bounds on the original
arguments and on the word capacity ensure that the row suppliers fit and are injective. -/
def copyChainWordSupply {w : ℕ} (index : (Fin w → ZMod 2) ≃ Fin (2 ^ w))
    (inputs : ℕ) (gates : List (Op × List ℕ))
    (hargs : ∀ gate ∈ gates, ∀ j ∈ gate.2, j < inputs + gates.length)
    (hroom : inputs + 5 * gates.length ≤ 2 ^ w) :
    ({word // (copyChainWordGate index inputs (copyChainGateRows inputs gates) word).isSome} ×
      ZMod 2) ↪ ((Fin w → ZMod 2) × ZMod 2) :=
  let rows := copyChainGateRows inputs gates
  have hs := copyChainGateRows_supply_spec inputs gates hargs
  let numericSupply : (Fin rows.length × Bool) ↪ (Fin (2 ^ w) × Bool) :=
    ⟨fun p => (⟨(rows[p.1.val].supply p.2).1, (hs.2 p).trans_le hroom⟩,
        (rows[p.1.val].supply p.2).2),
      fun a b h => hs.1 (Prod.ext (congrArg (Fin.val ∘ Prod.fst) h)
        (congrArg (Prod.snd : Fin (2 ^ w) × Bool → Bool) h))⟩
  ((copyChainActiveRow index inputs rows).prodMap BitString.bitEquiv.toEquiv.toEmbedding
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
  let slot := copyChainActiveRow index inputs rows ⟨word, active⟩
  have hslot : slot = row := Fin.ext (by
    change (index word).val - inputs = row.val
    simp [word])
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
  let word (r : Fin rows.length) := index.symm ((Fin.natAdd inputs r).castLE hrows)
  have hgate (r : Fin rows.length) : gate (word r) = some rows[r.val].eval :=
    copyChainWordGate_at index inputs rows hrows r
  have hindex (r : Fin rows.length) : (index (word r)).val = inputs + r.val := by
    simp [word]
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
    have hb := (copyChainWordGate_isSome_iff index inputs rows g).mp hg
    let r : Fin rows.length := ⟨(index g).val - inputs, hb.2⟩
    have hw : word r = g := index.injective (Fin.ext (by
      rw [hindex]
      exact Nat.add_sub_of_le hb.1))
    obtain ⟨r', rfl⟩ : ∃ r', word r' = g := ⟨r, hw⟩
    have he : rows[r'.val].eval = f := Option.some.inj ((hgate r').symm.trans hf)
    subst f
    exact (hrow r').mpr (hr r')

/-- The input and spare have no gate. The original AND uses both inputs, while a copy
keeps its first input even when the second is false. -/
private example :
    let index := (Equiv.piCongrRight fun _ : Fin 3 => BitString.bitEquiv.toEquiv).trans
      (BitString.equivFin 3)
    let rows : List CopyChainGateRow :=
      [⟨some .and, (2, false), (0, true)⟩, ⟨none, (0, false), (3, false)⟩]
    let gate := copyChainWordGate index 1 rows
    (gate (index.symm 0)).isNone ∧ (gate (index.symm 3)).isNone ∧
      (gate (index.symm 1)).map (fun f => f true false) = some false ∧
      (gate (index.symm 2)).map (fun f => f true false) = some true := by
  simp only [copyChainWordGate, Equiv.apply_symm_apply]
  decide

end Cslib.Circuits.Boolean
