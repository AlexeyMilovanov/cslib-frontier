/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.CopyChain.WordGates
public import CslibFrontier.Computability.PCP.WrappedDeBruijnSwitchSchedule
public import CslibFrontier.Foundations.Data.BitString.List.ZModTwo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.PolyTime.PermutationTable
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.Nat.Doubling
import CslibFrontier.Tactic.PolyTime

/-!
# Executable port pairs for wrapped de Bruijn routing

`wrappedDeBruijnCopyChainPairs` lists the input and supplying output endpoints
of each occupied copy-chain pin as little-endian indices. Each pair specifies a
route from a gate's input port to the output port supplying that argument.
`wrappedDeBruijnCopyChainTable` completes these pairs to a permutation table on
all routing words. `wrappedDeBruijnCopyChainWidth` chooses the label width from
the circuit's label budget. `wrappedDeBruijnCopyChainCircuitTable` uses that
width to compile the normalized rows of a raw circuit to a routing table.

## Main results

* `Cslib.PCP.wrappedDeBruijnCopyChainPairs_spec`: the bounded, injective endpoint
  lists match the ports of the word-indexed copy-chain circuit.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnCopyChainPairs`: native port-pair
  emission from the unary width, binary input count and framed gate rows.
* `Cslib.PCP.wrappedDeBruijnCopyChainTable_spec`: the completed table routes each
  occupied pin to its supplying port.
* `Cslib.PCP.mem_wrappedDeBruijnCopyChainSources`: the routing sources are
  exactly the input words of occupied pins.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnCopyChainSources`: native emission of the
  little-endian source words consumed by routing queries.
* `Cslib.PCP.wrappedDeBruijnCopyChainWidth_spec`: the chosen width fits every label
  and gives a linear bound on the number of routing words.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnCopyChainCapacity`: compute the
  number of routing words in unary from the input and gate counts.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnCopyChainCircuitTable`: native
  construction of the completed table from a raw circuit.
-/

public section

namespace Cslib.PCP

open Cslib.Circuits.Boolean
open Turing.MultiTapeTM ComputableInPolyTime

private def pinIndex (n : ℕ) : Fin (n * 2) ≃ Fin n × Bool :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)

private def portPair (highBit label : ℕ) (row : CopyChainGateRow) (pin : Bool) : ℕ × ℕ :=
  let supply := row.supply pin
  (4 * label + pin.toNat, supply.1 + highBit * supply.2.toNat)

private def rowPairs (highBit label : ℕ) (row : CopyChainGateRow) : List (ℕ × ℕ) :=
  [portPair highBit label row false, portPair highBit label row true]

/-- List the endpoint pairs in row order, with the zero pin before the one pin.
The words have `width` label bits and two additional port bits. -/
def wrappedDeBruijnCopyChainPairs (width inputs : ℕ) (rows : List CopyChainGateRow) :
    List (ℕ × ℕ) :=
  let highBit := 2 ^ (width + 1)
  rows.zipIdx.flatMap fun (row, i) => rowPairs highBit (inputs + i) row

private theorem wrappedDeBruijnCopyChainPairs_eq_ofFn (width inputs : ℕ)
    (rows : List CopyChainGateRow) :
    wrappedDeBruijnCopyChainPairs width inputs rows = List.ofFn (fun i =>
      let pin := pinIndex rows.length i
      portPair (2 ^ (width + 1)) (inputs + pin.1.val) rows[pin.1.val] pin.2) := by
  let block (i : ℕ) (row : CopyChainGateRow) := rowPairs (2 ^ (width + 1)) (inputs + i) row
  have hblock (i : Fin rows.length) : block i.val rows[i] =
      List.ofFn (fun j : Fin 2 =>
        portPair (2 ^ (width + 1)) (inputs + i.val) rows[i] (finTwoEquiv j)) := rfl
  calc
    wrappedDeBruijnCopyChainPairs width inputs rows = (rows.mapIdx block).flatten := by
      simp only [wrappedDeBruijnCopyChainPairs, List.mapIdx_eq_zipIdx_map,
        List.flatten_eq_flatMap, List.flatMap_map, block, id_eq]
    _ = _ := by
      rw [List.mapIdx_eq_mapFinIdx, List.mapFinIdx_eq_ofFn, List.ofFn_eq_map,
        List.flatten_eq_flatMap, List.flatMap_map]
      simp only [id_eq, hblock, List.flatMap_ofFn_prod]
      rfl

/-- Emit the port pairs in native polynomial time from the unary label width, binary input
count and framed gate rows. The high port bit is computed once, in binary, before scanning
the rows. -/
theorem computableInPolyTime_wrappedDeBruijnCopyChainPairs :
    ComputableInPolyTime
      (fun x => wrappedDeBruijnCopyChainPairs x.1 x.2.1 x.2.2)
      (encProd encUnary (encProd encNat (encList encCopyChainGateRow)))
      (encList (encProd encNat encNat)) := by
  let encRows := encList encCopyChainGateRow
  let encIn := encProd encUnary (encProd encNat encRows)
  have hwidth : ComputableInPolyTime (fun x => x.1 + 1) encIn encUnary := by polytime [encIn]
  have hinputs : ComputableInPolyTime (fun x => x.2.1) encIn encNat := by polytime [encIn]
  have hrows : ComputableInPolyTime (fun x => x.2.2) encIn encRows := by polytime [encIn]
  unfold wrappedDeBruijnCopyChainPairs
  refine flatMapWith
    (f := fun x : (ℕ × ℕ) × (CopyChainGateRow × ℕ) =>
      rowPairs x.1.1 (x.1.2 + x.2.2) x.2.1)
    (encP := encProd encNat encNat) (encA := encProd encCopyChainGateRow encUnary)
    ?_ ((binary_two_pow.comp hwidth).prod hinputs) ((zipIdx encCopyChainGateRow).comp hrows)
  let encEntry := encProd (encProd encNat encNat) (encProd encCopyChainGateRow encUnary)
  have hlabel : ComputableInPolyTime (fun x => x.1.2 + x.2.2) encEntry encNat :=
    binary_add' (by polytime [encEntry]) (unary_to_binary.comp (by polytime [encEntry]))
  have hbase : ComputableInPolyTime (fun x => 4 * (x.1.2 + x.2.2)) encEntry encNat :=
    binary_mul' (const 4) hlabel
  simp only [rowPairs, portPair, CopyChainGateRow.supply, Bool.false_eq_true, ite_false,
    ite_true, Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
  polytime

private theorem index_gateInput {w : ℕ} (g : Fin w → ZMod 2) (b : ZMod 2) :
    (BitString.zmodEquivFin (w + 2) (wrappedDeBruijnGateInputWord w (g, b))).val =
      4 * (BitString.zmodEquivFin w g).val + (BitString.bitEquiv b).toNat := by
  change (BitString.equivFin _
    (BitString.bitEquiv ∘ (Fin.cons b (Fin.cons 0 g) : Fin (w + 2) → ZMod 2))).val = _
  rw [Fin.comp_cons, Fin.comp_cons, map_zero,
    BitString.val_equivFin_cons, BitString.val_equivFin_cons]
  change (BitString.bitEquiv b).toNat + 2 * (0 + 2 * (BitString.zmodEquivFin w g).val) = _
  omega

private theorem index_gateOutput {w : ℕ} (port : (Fin w → ZMod 2) × ZMod 2) :
    (BitString.zmodEquivFin (w + 2) (wrappedDeBruijnGateOutputWord w port)).val =
      (BitString.zmodEquivFin w port.1).val +
        2 ^ (w + 1) * (BitString.bitEquiv port.2).toNat := by
  obtain ⟨g, b⟩ := port
  change (BitString.equivFin _
    (BitString.bitEquiv ∘ (Fin.snoc (Fin.snoc g 0) (-b) : Fin (w + 2) → ZMod 2))).val = _
  rw [ZMod.neg_eq_self_mod_two, Fin.comp_snoc, Fin.comp_snoc, map_zero,
    BitString.val_equivFin_succ, Fin.init_snoc, Fin.snoc_last,
    BitString.val_equivFin_succ, Fin.init_snoc, Fin.snoc_last]
  change (BitString.zmodEquivFin w g).val + 0 * 2 ^ w + _ = _
  rw [Nat.zero_mul, Nat.add_zero, Nat.mul_comm _ (2 ^ (w + 1))]

/-- The endpoint columns are injective and fit the routing word width. A pair is
present exactly when it connects an occupied input pin to its supplying port. -/
theorem wrappedDeBruijnCopyChainPairs_spec {width : ℕ} (inputs : ℕ)
    (gates : List (Op × List ℕ))
    (hargs : ∀ gate ∈ gates, ∀ j ∈ gate.2, j < inputs + gates.length)
    (hroom : inputs + 5 * gates.length ≤ 2 ^ width) :
    let rows := copyChainGateRows inputs gates
    let pairs := wrappedDeBruijnCopyChainPairs width inputs rows
    let gate := copyChainWordGate (BitString.zmodEquivFin width) inputs rows
    let supply := copyChainWordSupply (BitString.zmodEquivFin width) inputs gates hargs hroom
    let index := BitString.zmodEquivFin (width + 2)
    (pairs.map Prod.fst).Nodup ∧ (pairs.map Prod.snd).Nodup ∧
      (∀ p ∈ pairs, p.1 < 2 ^ (width + 2) ∧ p.2 < 2 ^ (width + 2)) ∧
      ∀ p, p ∈ pairs ↔
        ∃ (g : Fin width → ZMod 2) (hg : (gate g).isSome) (b : ZMod 2),
          p = ((index (wrappedDeBruijnGateInputWord width (g, b))).val,
            (index (wrappedDeBruijnGateOutputWord width (supply (⟨g, hg⟩, b)))).val) := by
  intro rows pairs gate supply index
  have hrows : inputs + rows.length ≤ 2 ^ width := by
    change inputs + (copyChainGateRows inputs gates).length ≤ _
    rw [length_copyChainGateRows]
    omega
  let positions := copyChainActiveWordEquiv (BitString.zmodEquivFin width) inputs rows hrows
  let pin := Equiv.prodCongr positions BitString.bitEquiv.symm.toEquiv
  let src := (wrappedDeBruijnGateInputWord width).trans index.toEmbedding
  let dst := (wrappedDeBruijnGateOutputWord width).trans index.toEmbedding
  let fromPin (p : {g // (gate g).isSome} × ZMod 2) := src (p.1.val, p.2)
  have he (p : Fin rows.length × Bool) :
      portPair (2 ^ (width + 1)) (inputs + p.1.val) rows[p.1.val] p.2 =
        ((fromPin (pin p)).val, (dst (supply (pin p))).val) := by
    have hs := copyChainWordSupply_at (BitString.zmodEquivFin width)
      inputs gates hargs hroom p.1 (pin p).2
    change ((BitString.zmodEquivFin width (supply (pin p)).1).val,
      BitString.bitEquiv (supply (pin p)).2) =
      rows[p.1.val].supply (BitString.bitEquiv (pin p).2) at hs
    have hbit : BitString.bitEquiv (pin p).2 = p.2 := BitString.bitEquiv.apply_symm_apply _
    rw [hbit] at hs
    have hword : (BitString.zmodEquivFin width (positions p.1).val).val = inputs + p.1.val :=
      copyChainActiveWordEquiv_index (BitString.zmodEquivFin width) inputs rows hrows p.1
    simp only [portPair, fromPin, src, dst, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, pin, Equiv.prodCongr_apply, Prod.map, index, index_gateInput,
      index_gateOutput, hword, ← hs]
    exact Prod.ext (congrArg (fun b : Bool => 4 * (inputs + p.1.val) + b.toNat) hbit.symm) rfl
  have hfrom : Function.Injective fromPin := by
    intro a b hab
    obtain ⟨hword, hbit⟩ := Prod.ext_iff.mp (src.injective hab)
    exact Prod.ext (Subtype.ext hword) hbit
  have hpairs : pairs = List.ofFn (fun i =>
      let p := pin (pinIndex rows.length i)
      ((fromPin p).val, (dst (supply p)).val)) := by
    unfold pairs
    rw [wrappedDeBruijnCopyChainPairs_eq_ofFn]
    exact congrArg List.ofFn (funext fun i => he (pinIndex rows.length i))
  rw [hpairs, List.map_ofFn, List.map_ofFn]
  simp only [List.mem_ofFn]
  refine ⟨List.nodup_ofFn_ofInjective (Fin.val_injective.comp
      (hfrom.comp (pin.injective.comp (pinIndex rows.length).injective))),
    List.nodup_ofFn_ofInjective (Fin.val_injective.comp
      (dst.injective.comp (supply.injective.comp (pin.injective.comp
        (pinIndex rows.length).injective)))),
    ?_, fun p => ?_⟩
  · rintro p ⟨i, rfl⟩
    exact ⟨(fromPin _).isLt, (dst (supply _)).isLt⟩
  constructor
  · rintro ⟨i, rfl⟩
    let port := pin (pinIndex rows.length i)
    exact ⟨port.1.val, port.1.property, port.2, rfl⟩
  · rintro ⟨g, hg, b, rfl⟩
    obtain ⟨a, ha⟩ := pin.surjective (⟨g, hg⟩, b)
    exact ⟨(pinIndex rows.length).symm a, by
      simp only [Equiv.apply_symm_apply, ha]
      rfl⟩

/-- Complete the occupied port matching to a table on all width-`width + 2` words. -/
def wrappedDeBruijnCopyChainTable (width inputs : ℕ) (rows : List CopyChainGateRow) : List ℕ :=
  PermutationTable.complete (2 ^ (width + 2)) (wrappedDeBruijnCopyChainPairs width inputs rows)

/-- The completed table implements a word permutation that sends each occupied
gate's input port to the recorded supplier's output port. -/
theorem wrappedDeBruijnCopyChainTable_spec {width : ℕ} (inputs : ℕ)
    (gates : List (Op × List ℕ))
    (hargs : ∀ gate ∈ gates, ∀ j ∈ gate.2, j < inputs + gates.length)
    (hroom : inputs + 5 * gates.length ≤ 2 ^ width) :
    let rows := copyChainGateRows inputs gates
    let table := wrappedDeBruijnCopyChainTable width inputs rows
    let gate := copyChainWordGate (BitString.zmodEquivFin width) inputs rows
    let supply := copyChainWordSupply (BitString.zmodEquivFin width) inputs gates hargs hroom
    let index := BitString.zmodEquivFin (width + 2)
    ∃ π : Equiv.Perm (Fin (width + 2) → ZMod 2), table.length = 2 ^ (width + 2) ∧
      (∀ w, table.getD (index w).val 0 = (index (π w)).val) ∧
      ∀ (g : Fin width → ZMod 2) (hg : (gate g).isSome) (b : ZMod 2),
        π (wrappedDeBruijnGateInputWord width (g, b)) =
          wrappedDeBruijnGateOutputWord width (supply (⟨g, hg⟩, b)) := by
  intro rows table gate supply index
  let pairs := wrappedDeBruijnCopyChainPairs width inputs rows
  obtain ⟨hs, ht, hbounds, hmem⟩ := wrappedDeBruijnCopyChainPairs_spec inputs gates hargs hroom
  obtain ⟨σ, hlen, hlookup, hfixed⟩ :=
    PermutationTable.complete_spec (2 ^ (width + 2)) pairs hs ht hbounds
  refine ⟨(index.trans σ).trans index.symm, hlen, ?_, ?_⟩
  · intro w
    change table.getD (index w).val 0 = (index (index.symm (σ (index w)))).val
    rw [Equiv.apply_symm_apply]
    exact hlookup (index w)
  · intro g hg b
    let src := wrappedDeBruijnGateInputWord width (g, b)
    let dst := wrappedDeBruijnGateOutputWord width (supply (⟨g, hg⟩, b))
    let p := ((index src).val, (index dst).val)
    have hp : p ∈ pairs := (hmem p).mpr ⟨g, hg, b, rfl⟩
    apply index.injective
    change index (index.symm (σ (index src))) = index dst
    rw [Equiv.apply_symm_apply]
    exact Fin.ext ((hlookup (index src)).symm.trans (hfixed p hp))

/-- Decode the source column of the occupied port pairs as little-endian words. -/
def wrappedDeBruijnCopyChainSources (width inputs : ℕ) (rows : List CopyChainGateRow) :
    List (Fin (width + 2) → ZMod 2) :=
  (wrappedDeBruijnCopyChainPairs width inputs rows).map fun p =>
    (BitString.zmodEquivFin (width + 2)).symm (Fin.ofNat _ p.1)

/-- Write the selected source words as fixed-width little-endian bit lists in native polynomial
time. The label width is unary, the input count is binary, and the gate rows are framed. -/
theorem computableInPolyTime_wrappedDeBruijnCopyChainSources :
    ComputableInPolyTime
      (fun x => (wrappedDeBruijnCopyChainSources x.1 x.2.1 x.2.2).map BitString.zmodToBits)
      (encProd encUnary (encProd encNat (encList encCopyChainGateRow))) (encList encBits) := by
  let encIn := encProd encUnary (encProd encNat (encList encCopyChainGateRow))
  have hwidth : ComputableInPolyTime (fun x => x.1 + 2) encIn encUnary := by polytime [encIn]
  have hbits : ComputableInPolyTime
      (fun q : ℕ × (ℕ × ℕ) => BitString.lowBits q.1 q.2.1)
      (encProd encUnary (encProd encNat encNat)) encBits := by polytime
  refine (mapWith hbits hwidth computableInPolyTime_wrappedDeBruijnCopyChainPairs).of_enc_eq ?_
  intro x
  congr 1
  simp only [wrappedDeBruijnCopyChainSources, List.map_map]
  apply List.map_congr_left
  intro p _
  change BitString.zmodToBits ((BitString.zmodEquivFin (x.1 + 2)).symm (Fin.ofNat _ p.1)) = _
  rw [BitString.zmodToBits_zmodEquivFin_symm, Fin.val_ofNat, BitString.lowBits_mod_two_pow]

/-- The selected source words are exactly the input ports of occupied gates. -/
theorem mem_wrappedDeBruijnCopyChainSources {width : ℕ} (inputs : ℕ)
    (gates : List (Op × List ℕ))
    (hargs : ∀ gate ∈ gates, ∀ j ∈ gate.2, j < inputs + gates.length)
    (hroom : inputs + 5 * gates.length ≤ 2 ^ width) (w : Fin (width + 2) → ZMod 2) :
    let rows := copyChainGateRows inputs gates
    let gate := copyChainWordGate (BitString.zmodEquivFin width) inputs rows
    w ∈ wrappedDeBruijnCopyChainSources width inputs rows ↔
      ∃ g, (gate g).isSome ∧ ∃ b, w = wrappedDeBruijnGateInputWord width (g, b) := by
  intro rows gate
  let index := BitString.zmodEquivFin (width + 2)
  let supply := copyChainWordSupply (BitString.zmodEquivFin width) inputs gates hargs hroom
  obtain ⟨_, _, _, hpairs⟩ := wrappedDeBruijnCopyChainPairs_spec inputs gates hargs hroom
  have hdecode (v : Fin (width + 2) → ZMod 2) : index.symm (Fin.ofNat _ (index v).val) = v := by
    rw [show Fin.ofNat _ (index v).val = index v from
      Fin.ext (Nat.mod_eq_of_lt (index v).isLt), Equiv.symm_apply_apply]
  rw [wrappedDeBruijnCopyChainSources, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨g, hg, b, rfl⟩ := (hpairs p).mp hp
    exact ⟨g, hg, b, hdecode _⟩
  · rintro ⟨g, hg, b, rfl⟩
    let p := ((index (wrappedDeBruijnGateInputWord width (g, b))).val,
      (index (wrappedDeBruijnGateOutputWord width (supply (⟨g, hg⟩, b)))).val)
    exact ⟨p, (hpairs p).mpr ⟨g, hg, b, rfl⟩, hdecode _⟩

/-- Choose the binary length of the label budget. The routing words have two more bits. -/
@[expose] def wrappedDeBruijnCopyChainWidth (inputs gateCount : ℕ) : ℕ :=
  (inputs + 5 * gateCount).size

/-- Compute the chosen label width in unary from the unary input and gate counts. -/
theorem computableInPolyTime_wrappedDeBruijnCopyChainWidth :
    ComputableInPolyTime (fun q : ℕ × ℕ => wrappedDeBruijnCopyChainWidth q.1 q.2)
      (encProd encUnary encUnary) encUnary :=
  binary_size.comp (unary_to_binary.comp (by polytime))

/-- The chosen width has room for all inputs, gates, copies and spares. There are
at most eight routing words per allocated label, plus four. -/
theorem wrappedDeBruijnCopyChainWidth_spec (inputs gateCount : ℕ) :
    let width := wrappedDeBruijnCopyChainWidth inputs gateCount
    inputs + 5 * gateCount ≤ 2 ^ width ∧
      2 ^ (width + 2) ≤ 8 * (inputs + 5 * gateCount) + 4 := by
  dsimp only [wrappedDeBruijnCopyChainWidth]
  refine ⟨(Nat.lt_size_self _).le, ?_⟩
  have h := Nat.two_pow_size_le (inputs + 5 * gateCount)
  rw [pow_add]
  omega

/-- Compute the number of routing words, including both port bits, in native polynomial time.
The input count, gate count, and result are unary. -/
theorem computableInPolyTime_wrappedDeBruijnCopyChainCapacity :
    ComputableInPolyTime (fun q : ℕ × ℕ => 2 ^ (wrappedDeBruijnCopyChainWidth q.1 q.2 + 2))
      (encProd encUnary encUnary) encUnary := by
  have hbits := unary_add' computableInPolyTime_wrappedDeBruijnCopyChainWidth (const 2)
  have hcap : ComputableInPolyTime (fun q : ℕ × ℕ => 8 * (q.1 + 5 * q.2) + 4)
      (encProd encUnary encUnary) encUnary := by polytime
  exact binary_to_unary_bounded (binary_two_pow.comp hbits) hcap
    (fun q => (wrappedDeBruijnCopyChainWidth_spec q.1 q.2).2)

/-- Emit the normalized rows and complete their port pairs at the circuit's chosen width. -/
@[expose] def wrappedDeBruijnCopyChainCircuitTable (inputs : ℕ)
    (gates : List (Op × List ℕ)) : List ℕ :=
  wrappedDeBruijnCopyChainTable (wrappedDeBruijnCopyChainWidth inputs gates.length)
    inputs (copyChainGateRows inputs gates)

/-- The explicit routing table is computable in native polynomial time from the unary
input count and framed raw gates. The linear capacity bound pays for enumerating all
routing words, including on raw gates with out-of-range argument labels. -/
theorem computableInPolyTime_wrappedDeBruijnCopyChainCircuitTable :
    ComputableInPolyTime (fun x => wrappedDeBruijnCopyChainCircuitTable x.1 x.2)
      (encProd encUnary (encList encGate)) (encList encNat) := by
  let encIn := encProd encUnary (encList encGate)
  have hcounts : ComputableInPolyTime (fun x => (x.1, x.2.length)) encIn
      (encProd encUnary encUnary) := by polytime [encIn]
  have hwidth := computableInPolyTime_wrappedDeBruijnCopyChainWidth.comp hcounts
  have hsize := computableInPolyTime_wrappedDeBruijnCopyChainCapacity.comp hcounts
  have hinputs := unary_to_binary.comp (fst encUnary (encList encGate))
  have hpairs := computableInPolyTime_wrappedDeBruijnCopyChainPairs.comp
    (hwidth.prod (hinputs.prod computableInPolyTime_copyChainGateRows))
  exact PermutationTable.computableInPolyTime_complete.comp (hsize.prod hpairs)

/-- Two width-two rows use the low input-port bit and the high output-port bit.
The selected source words preserve the two pins of each row in order. -/
private example :
    let rows : List CopyChainGateRow :=
      [⟨some .and, (1, true), (0, false)⟩, ⟨none, (2, false), (3, true)⟩]
    wrappedDeBruijnCopyChainPairs 2 1 rows = [(4, 9), (5, 0), (8, 2), (9, 11)] ∧
      (wrappedDeBruijnCopyChainSources 2 1 rows).map
        (fun w => (BitString.zmodEquivFin 4 w).val) = [4, 5, 8, 9] := by decide

/-- One input and a repeated-wire gate need six labels. The selected width gives
three label bits and two port bits for the completed table. -/
private example : (wrappedDeBruijnCopyChainCircuitTable 1 [(.and, [0, 0])]).length = 32 := by
  let gates : List (Op × List ℕ) := [(.and, [0, 0])]
  have hargs : ∀ gate ∈ gates, ∀ j ∈ gate.2, j < 1 + gates.length := by
    simp [gates]
  obtain ⟨_, hlen, _, _⟩ := wrappedDeBruijnCopyChainTable_spec 1 gates hargs
    (wrappedDeBruijnCopyChainWidth_spec 1 gates.length).1
  rw [wrappedDeBruijnCopyChainCircuitTable, hlen]
  decide

end Cslib.PCP
