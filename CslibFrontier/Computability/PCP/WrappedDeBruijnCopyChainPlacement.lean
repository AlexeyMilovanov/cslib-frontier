/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.WrappedDeBruijnCopyChainPorts
public import CslibFrontier.Computability.PCP.WrappedDeBruijnEncodedClause
public import CslibFrontier.Computability.PCP.WrappedDeBruijnTableRoute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Last
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime

/-!
# Placing copy-chain wires on a wrapped de Bruijn graph

The completed copy-chain port table determines the routing switches, and its
source column selects exactly the routes needed by occupied input pins. These
wires run from layer zero to layer `m - 1`, leaving the last layer for gates.
The clause compiler also checks that the designated original wire is true on
that last layer. The native compiler emits the full encoded clause list in the same
order as the typed compiler.

## Main definitions

* `Cslib.PCP.wrappedDeBruijnCopyChainAccepts`: the local wire and gate predicate
  on the circuit's three queried colors.
* `Cslib.PCP.wrappedDeBruijnCopyChainColoring`: the compiled coloring
  instance with copy-chain gates and wires to their suppliers.
* `Cslib.PCP.wrappedDeBruijnCopyChainClauses`: the local clauses of the compiled gate code,
  with a designated label required to be true.
* `Cslib.PCP.wrappedDeBruijnCopyChainEncodedClauses`: the same ordered clauses with
  serialized anchors and unary layers.
* `Cslib.PCP.wrappedDeBruijnCopyChainSegmentWire`: the native query for outgoing wires
  inside the routing segment.
* `Cslib.PCP.wrappedDeBruijnCopyChainWireBit`: the native wire query including the return
  edges at the routing endpoint.
* `Cslib.PCP.wrappedDeBruijnCopyChainGateRow`: read a gate row from a raw word of
  the selected width with zero end bits. The typed placement checks the layer.
  Use `Cslib.PCP.wrappedDeBruijnCopyChainGateRow_apply` to rewrite a query to
  the word checks and numeric row lookup.
* `Cslib.PCP.wrappedDeBruijnCopyChainClausePolarities`: emit the polarities for
  one queried vertex, with a separate layer for evaluating gates.

## Main results

* `Cslib.PCP.exists_color_wrappedDeBruijnCopyChainWires`: arbitrary colors on
  occupied input pins extend along compiled wires to their supplying ports.
* `Cslib.PCP.exists_color_wrappedDeBruijnCopyChainColoring_iff`: the compiled
  wires and gates admit precisely the assignments satisfying the copy-chain
  gate equations.
* `Cslib.PCP.exists_color_wrappedDeBruijnCopyChainProgram_iff`: restricting a
  valid coloring to the original wire labels recovers the program trace.
* `Cslib.PCP.satisfiable_wrappedDeBruijnCopyChainClauses_iff`: the compiled clauses are
  satisfiable exactly when some input makes the designated wire true.
* `Cslib.PCP.length_wrappedDeBruijnCopyChainClauses_le`: at most eight clauses per vertex,
  plus eight for the designated output.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnCopyChainSegmentWire`: native polynomial
  time for querying the compiled routing segment.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnCopyChainWireBit`: native polynomial
  time for querying the complete copy-chain wiring.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnCopyChainGateRow`: native polynomial
  time for reading the gate row of a raw word.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnCopyChainGateValue`: native polynomial
  time for reading and evaluating a gate at a raw word on two supplied bits.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnCopyChainClausePolarities`: native
  compilation of the polarities at one queried vertex.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnCopyChainEncodedClauses`: native
  compilation of the full encoded clause list.
-/

public section

namespace Cslib.PCP

open Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM ComputableInPolyTime

private def copyChainSourceWord {width : ℕ}
    (gate : (Fin width → ZMod 2) → Option (Bool → Bool → Bool)) :
    ({g // (gate g).isSome} × ZMod 2) ↪ (Fin (width + 2) → ZMod 2) :=
  ((Function.Embedding.subtype _).prodMap (Function.Embedding.refl _)).trans
    (wrappedDeBruijnGateInputWord width)

private theorem mem_copyChainSourceWord_iff {width : ℕ} (inputs : ℕ)
    (gates : List (Op × List ℕ))
    (hargs : ∀ gate ∈ gates, ∀ j ∈ gate.2, j < inputs + gates.length)
    (hroom : inputs + 5 * gates.length ≤ 2 ^ width) (w : Fin (width + 2) → ZMod 2) :
    let rows := copyChainGateRows inputs gates
    let gate := copyChainWordGate (BitString.zmodEquivFin width) inputs rows
    w ∈ wrappedDeBruijnCopyChainSources width inputs rows ↔
      ∃ p, copyChainSourceWord gate p = w := by
  intro rows gate
  refine (mem_wrappedDeBruijnCopyChainSources inputs gates hargs hroom w).trans ?_
  exact ⟨fun ⟨g, hg, b, hw⟩ => ⟨(⟨g, hg⟩, b), hw.symm⟩,
    fun ⟨p, hw⟩ => ⟨p.1.val, p.1.property, p.2, hw.symm⟩⟩

/-- Compile the routing segment of the copy-chain circuit. At each occupied pin,
the color at its input port on layer zero equals the color at its supplier's
output port on layer `m - 1`. The selected wire constraints permit any assignment
of colors to the occupied pins. The gate constraints belong to the last layer. -/
theorem exists_color_wrappedDeBruijnCopyChainWires {A : Type*} [Inhabited A] {m : ℕ}
    (inputs : ℕ) (gates : List (Op × List ℕ))
    (hargs : ∀ gate ∈ gates, ∀ j ∈ gate.2, j < inputs + gates.length)
    (hclock : (wrappedDeBruijnCopyChainWidth inputs gates.length + 2) ^ 2 + 1 ≤ m) :
    let width := wrappedDeBruijnCopyChainWidth inputs gates.length
    let index := BitString.zmodEquivFin width
    let rows := copyChainGateRows inputs gates
    let gate := copyChainWordGate index inputs rows
    let supply := copyChainWordSupply index inputs gates hargs
      (wrappedDeBruijnCopyChainWidth_spec inputs gates.length).1
    let sources := wrappedDeBruijnCopyChainSources width inputs rows
    let table := wrappedDeBruijnCopyChainCircuitTable inputs gates
    let switches := wrappedDeBruijnRoutingTables (width + 2) (m - 1) table
    let wire := wrappedDeBruijnSelectedWire switches sources (0 : Fin (m + 1)) (m - 1)
    ∀ val : ({g // (gate g).isSome} × ZMod 2) → A,
      ∃ color : WrappedDeBruijnVertex (width + 1) m → A,
        (∀ v, (wrappedDeBruijnWireInstance A (width + 1) m wire).Valid color v) ∧
        ∀ p : {g // (gate g).isSome} × ZMod 2,
          color ⟨wrappedDeBruijnGateInputWord width (p.1.val, p.2), 0⟩ = val p ∧
            color ⟨wrappedDeBruijnGateOutputWord width (supply p), Fin.ofNat _ (m - 1)⟩ =
              val p := by
  intro width index rows gate supply sources table switches wire val
  let Port := {g // (gate g).isSome} × ZMod 2
  let src := copyChainSourceWord gate
  have hroom := (wrappedDeBruijnCopyChainWidth_spec inputs gates.length).1
  have hmin : (width + 2) ^ 2 ≤ m - 1 := by
    change (width + 2) ^ 2 + 1 ≤ m at hclock
    omega
  obtain ⟨π, hlen, hlookup, hports⟩ :=
    wrappedDeBruijnCopyChainTable_spec inputs gates hargs hroom
  have hsrc (p : Port) : src p ∈ sources :=
    (mem_copyChainSourceWord_iff inputs gates hargs hroom (src p)).mpr ⟨p, rfl⟩
  let values := Function.extend src val (fun _ => default)
  have hvalues (p : Port) : values (src p) = val p := src.injective.extend_apply _ _ p
  obtain ⟨color, hstart, hvalid, hfinish⟩ :=
    exists_color_wrappedDeBruijnSelectedWire table π sources (0 : Fin (m + 1)) (m - 1)
      hmin (Nat.sub_le _ _) hlen hlookup (fun w => values w.val)
  refine ⟨color, hvalid, fun p => ⟨(hstart ⟨src p, hsrc p⟩).trans (hvalues p), ?_⟩⟩
  have h := (hfinish ⟨src p, hsrc p⟩).trans (hvalues p)
  change color ⟨π (src p), (0 : Fin (m + 1)) + Fin.ofNat _ (m - 1)⟩ = val p at h
  rw [show π (src p) = wrappedDeBruijnGateOutputWord width (supply p) from
    hports p.1.val p.1.property p.2, zero_add] at h
  exact h

private def copyChainReturnWireBits (pairs : List (ℕ × ℕ)) (word : List Bool) : Option Bool :=
  if pairs.any (fun p => decide (p.2 = ofBits word)) then some (word.getLastD false)
  else none

/-- A supplying port carries a wire along the bit that returns to its gate. -/
private def copyChainReturnWire {width : ℕ} (pairs : List (ℕ × ℕ))
    (word : Fin (width + 2) → ZMod 2) : Option (ZMod 2) :=
  (copyChainReturnWireBits pairs (BitString.zmodToBits word)).map BitString.bitEquiv.symm

private theorem copyChainReturnWire_apply {width : ℕ} (pairs : List (ℕ × ℕ))
    (word : Fin (width + 2) → ZMod 2) : copyChainReturnWire pairs word =
  if pairs.any (fun p => decide (p.2 = (BitString.zmodEquivFin (width + 2) word).val)) then
    some (-word (Fin.last (width + 1)))
  else none := by
  have hkey : ofBits (BitString.zmodToBits word) =
      (BitString.zmodEquivFin (width + 2) word).val :=
    ofBits_ofFn (fun j => BitString.bitEquiv (word j))
  unfold copyChainReturnWire copyChainReturnWireBits
  rw [hkey, BitString.zmodToBits_getLastD, ZMod.neg_eq_self_mod_two]
  split <;> simp_all

private theorem computableInPolyTime_copyChainReturnWireBits :
    ComputableInPolyTime (fun q => copyChainReturnWireBits q.1 q.2)
      (encProd (encList (encProd encNat encNat)) encBits) (encOption encBool) := by
  let encPair := encProd encNat encNat
  let encPairs := encList encPair
  have hword := snd encPairs encBits
  have htest : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => decide (p.2.2 = p.1))
      (encProd encNat encPair) encBool := decide_eq' (by polytime [encPair]) (by polytime [encPair])
  have hmatch := anyWith htest (bitsToNat.comp hword) (fst encPairs encBits)
  have hlast := (bitsGetLastD false).comp hword
  exact ite hmatch ((optionSome encBool).comp hlast) (const none)

private theorem copyChainReturnWire_eq_some_iff {width : ℕ} (inputs : ℕ)
    (gates : List (Op × List ℕ))
    (hargs : ∀ gate ∈ gates, ∀ j ∈ gate.2, j < inputs + gates.length)
    (hroom : inputs + 5 * gates.length ≤ 2 ^ width)
    (word : Fin (width + 2) → ZMod 2) (b : ZMod 2) :
    let rows := copyChainGateRows inputs gates
    let pairs := wrappedDeBruijnCopyChainPairs width inputs rows
    let index := BitString.zmodEquivFin width
    let gate := copyChainWordGate index inputs rows
    let supply := copyChainWordSupply index inputs gates hargs hroom
    copyChainReturnWire pairs word = some b ↔
      ∃ p : {g // (gate g).isSome} × ZMod 2,
        wrappedDeBruijnGateOutputWord width (supply p) = word ∧ b = (supply p).2 := by
  intro rows pairs index gate supply
  let Port := {g // (gate g).isSome} × ZMod 2
  let idx := BitString.zmodEquivFin (width + 2)
  let out (p : Port) := wrappedDeBruijnGateOutputWord width (supply p)
  obtain ⟨_, _, _, hpairs⟩ := wrappedDeBruijnCopyChainPairs_spec inputs gates hargs hroom
  have htest :
      pairs.any (fun p => decide (p.2 = (idx word).val)) = true ↔ ∃ p : Port, out p = word := by
    simp only [List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨p, hp, hw⟩
      obtain ⟨g, hg, bit, rfl⟩ := (hpairs p).mp hp
      exact ⟨(⟨g, hg⟩, bit), idx.injective (Fin.val_injective hw)⟩
    · rintro ⟨⟨g, bit⟩, rfl⟩
      refine ⟨((idx (wrappedDeBruijnGateInputWord width (g.val, bit))).val,
        (idx (out (g, bit))).val), ?_, rfl⟩
      exact (hpairs _).mpr ⟨g.val, g.property, bit, rfl⟩
  have hbit (p : Port) (hp : out p = word) : -word (Fin.last (width + 1)) = (supply p).2 := by
    rw [← hp]
    change -((Fin.snoc (Fin.snoc (supply p).1 0) (-(supply p).2) :
      Fin (width + 2) → ZMod 2) (Fin.last _)) = _
    rw [Fin.snoc_last, neg_neg]
  rw [copyChainReturnWire_apply]
  split_ifs with h
  · obtain ⟨p, hp⟩ := htest.mp h
    exact ⟨fun hb => ⟨p, hp, (Option.some.inj hb).symm.trans (hbit p hp)⟩,
      fun ⟨q, hq, hb⟩ => congrArg some ((hbit q hq).trans hb.symm)⟩
  · constructor
    · intro hb
      exact nomatch hb
    · rintro ⟨p, hp, _⟩
      exact (h (htest.mpr ⟨p, hp⟩)).elim

/-- A raw wire query for a copy-chain routing segment starting at layer zero,
including its return layer. -/
structure WrappedDeBruijnCopyChainWireQuery where
  /-- The input count of the Boolean program. -/
  inputs : ℕ
  /-- The gate code, with binary wire indices. -/
  gates : List (Op × List ℕ)
  /-- The number of steps in the routing segment. -/
  steps : ℕ
  /-- The layer at the queried vertex. -/
  stage : ℕ
  /-- The physical word at the queried vertex, least significant bit first. -/
  word : List Bool

/-- Frame the unary input count, gate code, unary segment length and stage, and queried bits. -/
enc_structure encWrappedDeBruijnCopyChainWireQuery : WrappedDeBruijnCopyChainWireQuery where
  inputs : encUnary, gates : (encList encGate), steps : encUnary, stage : encUnary, word : encBits

private theorem computableInPolyTime_copyChainWireParams :
    ComputableInPolyTime (fun q => (wrappedDeBruijnCopyChainWidth q.inputs q.gates.length,
      q.inputs, copyChainGateRows q.inputs q.gates)) encWrappedDeBruijnCopyChainWireQuery
      (encProd encUnary (encProd encNat (encList encCopyChainGateRow))) := by
  let encQ := encWrappedDeBruijnCopyChainWireQuery
  have hwidth := computableInPolyTime_wrappedDeBruijnCopyChainWidth.comp
    (by polytime [encQ] : ComputableInPolyTime (fun q => (q.inputs, q.gates.length)) encQ
      (encProd encUnary encUnary))
  have hinputs := unary_to_binary.comp (encWrappedDeBruijnCopyChainWireQuery_inputs_polyTime id')
  have hrows := computableInPolyTime_copyChainGateRows.comp
    (by polytime [encQ] : ComputableInPolyTime (fun q => (q.inputs, q.gates)) encQ
      (encProd encUnary (encList encGate)))
  exact hwidth.prod (hinputs.prod hrows)

/-- Query the outgoing wire on a selected route, strictly before the segment endpoint. -/
def wrappedDeBruijnCopyChainSegmentWire (inputs : ℕ) (gates : List (Op × List ℕ)) (steps : ℕ) :
    ℕ → List Bool → Option Bool :=
  let width := wrappedDeBruijnCopyChainWidth inputs gates.length
  let rows := copyChainGateRows inputs gates
  let table := wrappedDeBruijnCopyChainCircuitTable inputs gates
  let switches := wrappedDeBruijnRoutingTables (width + 2) steps table
  let sources := (wrappedDeBruijnCopyChainSources width inputs rows).map BitString.zmodToBits
  fun stage word => wrappedDeBruijnTableWire ⟨switches, sources, steps, stage, word⟩

/-- The raw query on a serialized vertex is the selected-route wire lookup starting at zero. -/
theorem wrappedDeBruijnCopyChainSegmentWire_eq {m : ℕ} (inputs : ℕ) (gates : List (Op × List ℕ))
    (steps : ℕ)
    (v : WrappedDeBruijnVertex (wrappedDeBruijnCopyChainWidth inputs gates.length + 1) m) :
    let width := wrappedDeBruijnCopyChainWidth inputs gates.length
    let table := wrappedDeBruijnCopyChainCircuitTable inputs gates
    let sources := wrappedDeBruijnCopyChainSources width inputs (copyChainGateRows inputs gates)
    (wrappedDeBruijnCopyChainSegmentWire inputs gates steps v.layer.val
      (BitString.zmodToBits v.word)).map BitString.bitEquiv.symm =
      wrappedDeBruijnSelectedWire (wrappedDeBruijnRoutingTables (width + 2) steps table)
        sources 0 steps v := by
  simp [wrappedDeBruijnCopyChainSegmentWire, wrappedDeBruijnSelectedWire_apply]

/-- Compile the routing tables and query a segment wire in native polynomial time. The
certificate also covers raw gate codes and stages outside the segment. -/
theorem computableInPolyTime_wrappedDeBruijnCopyChainSegmentWire :
    ComputableInPolyTime
      (fun q => wrappedDeBruijnCopyChainSegmentWire q.inputs q.gates q.steps q.stage q.word)
      encWrappedDeBruijnCopyChainWireQuery (encOption encBool) := by
  let encQ := encWrappedDeBruijnCopyChainWireQuery
  have hparams : ComputableInPolyTime (fun q => (q.inputs, q.gates)) encQ
      (encProd encUnary (encList encGate)) := by polytime [encQ]
  have hwidth := computableInPolyTime_copyChainWireParams.fst'
  have hsteps := encWrappedDeBruijnCopyChainWireQuery_steps_polyTime id'
  have hstage := encWrappedDeBruijnCopyChainWireQuery_stage_polyTime id'
  have hword := encWrappedDeBruijnCopyChainWireQuery_word_polyTime id'
  have htable := computableInPolyTime_wrappedDeBruijnCopyChainCircuitTable.comp hparams
  have hsources := computableInPolyTime_wrappedDeBruijnCopyChainSources.comp
    computableInPolyTime_copyChainWireParams
  have hrouting := computableInPolyTime_wrappedDeBruijnRoutingTables.comp
    (((unary_add' hwidth (const 2)).prod hsteps).prod htable)
  exact computableInPolyTime_wrappedDeBruijnTableWire.comp
    ((hrouting.prod (hsources.prod (hsteps.prod (hstage.prod hword)))).of_enc_eq fun _ => rfl)

/-- Query a wire along the compiled segment or across its return edge. At the endpoint,
the queried bit list must have the routing word width. -/
def wrappedDeBruijnCopyChainWireBit (inputs : ℕ) (gates : List (Op × List ℕ)) (steps : ℕ) :
    ℕ → List Bool → Option Bool :=
  let width := wrappedDeBruijnCopyChainWidth inputs gates.length
  let rows := copyChainGateRows inputs gates
  let pairs := wrappedDeBruijnCopyChainPairs width inputs rows
  let segmentWire := wrappedDeBruijnCopyChainSegmentWire inputs gates steps
  fun stage word => if stage = steps then
    if word.length = width + 2 then copyChainReturnWireBits pairs word else none
  else segmentWire stage word

/-- At the endpoint a correctly sized word follows the high bit of its supplying port.
At other layers the query uses the routing segment. -/
theorem wrappedDeBruijnCopyChainWireBit_apply (inputs : ℕ) (gates : List (Op × List ℕ))
    (steps stage : ℕ) (word : List Bool) :
    let width := wrappedDeBruijnCopyChainWidth inputs gates.length
    let pairs := wrappedDeBruijnCopyChainPairs width inputs (copyChainGateRows inputs gates)
    wrappedDeBruijnCopyChainWireBit inputs gates steps stage word =
      if stage = steps then
        if word.length = width + 2 then
          if pairs.any (fun p => decide (p.2 = ofBits word)) then some (word.getLastD false)
          else none
        else none
      else wrappedDeBruijnCopyChainSegmentWire inputs gates steps stage word := by
  unfold wrappedDeBruijnCopyChainWireBit copyChainReturnWireBits
  rfl

/-- The native polynomial-time query handles both routing-segment and return wires. -/
theorem computableInPolyTime_wrappedDeBruijnCopyChainWireBit :
    ComputableInPolyTime
      (fun q => wrappedDeBruijnCopyChainWireBit q.inputs q.gates q.steps q.stage q.word)
      encWrappedDeBruijnCopyChainWireQuery (encOption encBool) := by
  have hwidth := computableInPolyTime_copyChainWireParams.fst'
  have hpairs := computableInPolyTime_wrappedDeBruijnCopyChainPairs.comp
    computableInPolyTime_copyChainWireParams
  have hword := encWrappedDeBruijnCopyChainWireQuery_word_polyTime id'
  have hwidthValid := decide_eq' hword.length_bits_comp (unary_add' hwidth (const 2))
  have hreturn := computableInPolyTime_copyChainReturnWireBits.comp (hpairs.prod hword)
  have hend := decide_eq' (encWrappedDeBruijnCopyChainWireQuery_stage_polyTime id')
    (encWrappedDeBruijnCopyChainWireQuery_steps_polyTime id')
  unfold wrappedDeBruijnCopyChainWireBit
  simpa only [decide_eq_true_eq, Function.comp_def] using
    (ite hend (ite hwidthValid hreturn (const none))
      computableInPolyTime_wrappedDeBruijnCopyChainSegmentWire)

/-- Use the certified raw lookup on the serialization of a typed vertex. -/
private def wrappedDeBruijnCopyChainWire {m : ℕ} (inputs : ℕ) (gates : List (Op × List ℕ)) :
    WrappedDeBruijnVertex (wrappedDeBruijnCopyChainWidth inputs gates.length + 1) m →
      Option (ZMod 2) :=
  let wire := wrappedDeBruijnCopyChainWireBit inputs gates (m - 1)
  fun v => (wire v.layer.val (BitString.zmodToBits v.word)).map BitString.bitEquiv.symm

/-- Read a gate row from a raw vertex word. The word must have the selected label width
plus two bits, both end bits must be zero, and the little-endian label between them
must name an occupied row. All other words return `none`. -/
def wrappedDeBruijnCopyChainGateRow (inputs : ℕ) (gates : List (Op × List ℕ)) :
    List Bool → Option CopyChainGateRow :=
  let width := wrappedDeBruijnCopyChainWidth inputs gates.length
  let rows := copyChainGateRows inputs gates
  fun word => if decide (word.length = width + 2) && !word.headD false && !word.getLastD false then
    copyChainGateRowAt inputs rows (ofBits word.dropLast.tail)
  else none

/-- At the selected width with zero end bits, the interior label indexes the gate table.
Words of other lengths or with a nonzero end bit return `none`. -/
theorem wrappedDeBruijnCopyChainGateRow_apply (inputs : ℕ) (gates : List (Op × List ℕ))
    (word : List Bool) :
    wrappedDeBruijnCopyChainGateRow inputs gates word =
      if word.length = wrappedDeBruijnCopyChainWidth inputs gates.length + 2 ∧
          word.headD false = false ∧ word.getLastD false = false then
        copyChainGateRowAt inputs (copyChainGateRows inputs gates) (ofBits word.dropLast.tail)
      else none := by
  simp [wrappedDeBruijnCopyChainGateRow, Bool.and_assoc]

/-- Read a gate row in native polynomial time from the unary input count, the gate code,
and a raw vertex word. -/
theorem computableInPolyTime_wrappedDeBruijnCopyChainGateRow :
    ComputableInPolyTime (fun p => wrappedDeBruijnCopyChainGateRow p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encList encGate)) encBits)
      (encSilentOption encCopyChainGateRow) := by
  let encCircuit := encProd encUnary (encList encGate)
  have hcircuit := fst encCircuit encBits
  have hword := snd encCircuit encBits
  have hwidth := computableInPolyTime_wrappedDeBruijnCopyChainWidth.comp
    (by polytime [encCircuit] : ComputableInPolyTime (fun p => (p.1.1, p.1.2.length))
      (encProd encCircuit encBits) (encProd encUnary encUnary))
  have hwidthOK := decide_eq' hword.length_bits_comp (unary_add' hwidth (const 2))
  have hfirst := (headD (encA := encBool) false).comp hword
  have hlast := (bitsGetLastD false).comp hword
  have htag := bool_and' (bool_not.comp hfirst) (bool_not.comp hlast)
  have hlabel := bitsToNat.comp (bitsTail.comp
    (ComputableInDegree.bitsDropLast.computableInPolyTime.comp hword))
  have hrow := computableInPolyTime_copyChainGateRowAt.comp
    ((unary_to_binary.comp hcircuit.fst').prod
      ((computableInPolyTime_copyChainGateRows.comp hcircuit).prod hlabel))
  unfold wrappedDeBruijnCopyChainGateRow
  simpa only [Bool.and_assoc, Function.comp_def] using
    (ite (bool_and' hwidthOK htag) hrow (const none))

/-- Read and evaluate a gate from the unary input count, gate code, raw word and two
supplied input bits. An absent row gives `none`. -/
theorem computableInPolyTime_wrappedDeBruijnCopyChainGateValue :
    ComputableInPolyTime
      (fun p => (wrappedDeBruijnCopyChainGateRow p.1.1.1 p.1.1.2 p.1.2).map
        (fun row => row.eval p.2.1 p.2.2))
      (encProd (encProd (encProd encUnary (encList encGate)) encBits) (encProd encBool encBool))
      (encSilentOption encBool) := by
  let encQuery := encProd (encProd encUnary (encList encGate)) encBits
  let encInputs := encProd encBool encBool
  let encIn := encProd encQuery encInputs
  have hrow := computableInPolyTime_wrappedDeBruijnCopyChainGateRow.comp (fst encQuery encInputs)
  have hargs := (snd encIn encCopyChainGateRow).prod (fst encIn encCopyChainGateRow).snd'
  exact optionMapWithInput hrow (computableInPolyTime_copyChainGateRowEval.comp hargs)

/-- Evaluate the decoded gate row when the vertex lies on the final layer. -/
private def wrappedDeBruijnCopyChainGate {m : ℕ}
    (inputs : ℕ) (gates : List (Op × List ℕ)) :
    WrappedDeBruijnVertex (wrappedDeBruijnCopyChainWidth inputs gates.length + 1) m →
      Option (Bool → Bool → Bool) :=
  let row := wrappedDeBruijnCopyChainGateRow inputs gates
  fun v => if v.layer = Fin.last m then
    (row (BitString.zmodToBits v.word)).map CopyChainGateRow.eval
  else none

private theorem wrappedDeBruijnCopyChainGate_eq {m : ℕ}
    (inputs : ℕ) (gates : List (Op × List ℕ)) :
    let width := wrappedDeBruijnCopyChainWidth inputs gates.length
    let rows := copyChainGateRows inputs gates
    let gate := copyChainWordGate (BitString.zmodEquivFin width) inputs rows
    wrappedDeBruijnCopyChainGate (m := m) inputs gates = wrappedDeBruijnGateAt gate := by
  intro width rows gate
  funext v
  obtain ⟨word, layer⟩ := v
  let label := Fin.tail (Fin.init word)
  have hzero (b : ZMod 2) : BitString.bitEquiv b = false ↔ b = 0 := by
    change BitString.bitEquiv b = BitString.bitEquiv 0 ↔ _
    exact BitString.bitEquiv.apply_eq_iff_eq
  have hshape : wrappedDeBruijnGateWord width label = word ↔
      BitString.bitEquiv (word 0) = false ∧
        BitString.bitEquiv (word (Fin.last (width + 1))) = false := by
    simp only [hzero]
    change (Fin.snoc (Fin.cons 0 label) 0 : Fin (width + 2) → ZMod 2) = word ↔ _
    constructor
    · rintro h
      exact ⟨(congrFun h.symm 0).trans (by rw [Fin.snoc_apply_zero, Fin.cons_zero]),
        (congrFun h.symm _).trans (Fin.snoc_last ..)⟩
    · rintro ⟨hfirst, hlast⟩
      change Fin.init word 0 = 0 at hfirst
      have hinit : Fin.cons 0 label = Fin.init word :=
        calc
          Fin.cons 0 label = Fin.cons (Fin.init word 0) label := by rw [hfirst]
          _ = Fin.init word := Fin.cons_self_tail _
      rw [hinit, ← hlast, Fin.snoc_init_self]
  have hfirst : (BitString.zmodToBits word).headD false = BitString.bitEquiv (word 0) := by
    rw [BitString.zmodToBits_splitEnds]
    rfl
  have hlabel : ofBits (BitString.zmodToBits label) =
      (BitString.zmodEquivFin width label).val :=
    ofBits_ofFn (fun i => BitString.bitEquiv (label i))
  have hdecode : (BitString.zmodToBits word).dropLast.tail = BitString.zmodToBits label := by
    rw [BitString.zmodToBits_splitEnds, ← List.cons_append, List.dropLast_concat]
    rfl
  have hguard : (BitString.zmodToBits word).length =
        wrappedDeBruijnCopyChainWidth inputs gates.length + 2 ∧
      (BitString.zmodToBits word).headD false = false ∧
      (BitString.zmodToBits word).getLastD false = false ↔
      wrappedDeBruijnGateWord width label = word := by
    rw [hfirst, BitString.zmodToBits_getLastD, hshape]
    simp [BitString.length_zmodToBits, width]
  have hrow : (wrappedDeBruijnCopyChainGateRow inputs gates (BitString.zmodToBits word)).map
      CopyChainGateRow.eval =
      if wrappedDeBruijnGateWord width label = word then gate label else none := by
    simp only [wrappedDeBruijnCopyChainGateRow_apply, hguard, hdecode, hlabel]
    split <;> rfl
  apply Option.ext
  intro f
  rw [wrappedDeBruijnGateAt_eq_some_iff]
  have hlabelUnique (g : Fin width → ZMod 2)
      (h : wrappedDeBruijnGateWord width g = word) : g = label := by
    change g = Fin.tail (Fin.init word)
    rw [← h, tail_init_wrappedDeBruijnGateWord]
  simp only [WrappedDeBruijnVertex.ext_iff]
  rw [show (∃ g, (wrappedDeBruijnGateWord width g = word ∧ Fin.last m = layer) ∧
      gate g = some f) ↔ (wrappedDeBruijnGateWord width label = word ∧ Fin.last m = layer) ∧
      gate label = some f from
    ⟨fun ⟨g, ⟨h, hl⟩, hf⟩ => hlabelUnique g h ▸ ⟨⟨h, hl⟩, hf⟩,
      fun ⟨h, hf⟩ => ⟨label, h, hf⟩⟩]
  by_cases hlayer : Fin.last m = layer
  · subst layer
    simp only [wrappedDeBruijnCopyChainGate, ite_eq_left rfl, hrow, and_true]
    by_cases hword : wrappedDeBruijnGateWord width label = word <;> simp [hword]
  · simp [wrappedDeBruijnCopyChainGate, hlayer, Ne.symm hlayer]

/-- A constant gate at label zero is found only at the full width with both end bits zero. -/
private example :
    let gates : List (Op × List ℕ) := [(.const true, [])]
    let row := wrappedDeBruijnCopyChainGateRow 0 gates
    (row (List.replicate 5 false)).isSome ∧
      row (List.replicate 4 false) = none ∧
      row (List.replicate 6 false) = none ∧
      row (true :: List.replicate 4 false) = none ∧
      row (List.replicate 4 false ++ [true]) = none := by
  have hwidth : wrappedDeBruijnCopyChainWidth 0 1 = 3 := by decide
  dsimp only
  simp [wrappedDeBruijnCopyChainGateRow_apply, hwidth, copyChainGateRowAt, length_copyChainGateRows,
    List.replicate_succ, ofBits]

/-- Check the compiled wire and gate at the queried vertex. -/
def wrappedDeBruijnCopyChainAccepts (inputs : ℕ) (gates : List (Op × List ℕ))
    (m : ℕ) :
    WrappedDeBruijnVertex (wrappedDeBruijnCopyChainWidth inputs gates.length + 1) m →
      (Fin 3 → Bool) → Prop :=
  let width := wrappedDeBruijnCopyChainWidth inputs gates.length
  (wrappedDeBruijnWireGateInstance (width + 1) m (wrappedDeBruijnCopyChainWire inputs gates)
    (wrappedDeBruijnCopyChainGate inputs gates)).accepts

private def copyChainAcceptsBits (q : WrappedDeBruijnCopyChainWireQuery) (gateLayer : ℕ)
    (colors : BitString 3) : Bool :=
  let wire := wrappedDeBruijnCopyChainWireBit q.inputs q.gates q.steps q.stage q.word
  let gate := if q.stage = gateLayer then
    (wrappedDeBruijnCopyChainGateRow q.inputs q.gates q.word).map
      (fun row => row.eval (colors 1) (colors 2))
  else none
  wrappedDeBruijnLocalAccepts (wire.map BitString.bitEquiv.symm) gate colors

private theorem computableInPolyTime_copyChainAcceptsBits :
    ComputableInPolyTime
      (fun a => copyChainAcceptsBits a.1.1 a.1.2 a.2)
      (encProd (encProd encWrappedDeBruijnCopyChainWireQuery encUnary) (encPi encBool))
      encBool := by
  let encParams := encProd encWrappedDeBruijnCopyChainWireQuery encUnary
  let encColors := encPi (Index := Fin 3) encBool
  let encInputs := encProd encBool encBool
  have hparams := fst encParams encColors
  have hquery := hparams.fst'
  have hcolors := snd encParams encColors
  have hwire := computableInPolyTime_wrappedDeBruijnCopyChainWireBit.comp hquery
  have hgateQuery := (encWrappedDeBruijnCopyChainWireQuery_inputs_polyTime hquery).prod
    (encWrappedDeBruijnCopyChainWireQuery_gates_polyTime hquery)
  have hword := encWrappedDeBruijnCopyChainWireQuery_word_polyTime hquery
  have hargs : ComputableInPolyTime (fun c : BitString 3 => (c 1, c 2)) encColors encInputs :=
    of_finite _
  have hvalue := computableInPolyTime_wrappedDeBruijnCopyChainGateValue.comp
    ((hgateQuery.prod hword).prod (hargs.comp hcolors))
  have hgate := ite (decide_eq'
    (encWrappedDeBruijnCopyChainWireQuery_stage_polyTime hquery) hparams.snd') hvalue (const none)
  have haccept : ComputableInPolyTime (fun p : Option Bool × Option Bool × BitString 3 =>
      wrappedDeBruijnLocalAccepts (p.1.map BitString.bitEquiv.symm) p.2.1 p.2.2)
      (encProd (encOption encBool) (encProd (encSilentOption encBool) encColors)) encBool :=
    of_finite _
  simpa only [copyChainAcceptsBits, Function.comp_def, decide_eq_true_eq] using
    (haccept.comp (hwire.prod (hgate.prod hcolors)))

/-- Emit the polarities for the requested word and layer. The wire query selects the
routing segment and its return edge. A gate is evaluated at the supplied gate layer. -/
def wrappedDeBruijnCopyChainClausePolarities (q : WrappedDeBruijnCopyChainWireQuery)
    (gateLayer : ℕ) : List (BitString 3) :=
  wrappedDeBruijnClausePolarities (copyChainAcceptsBits q gateLayer)

/-- The eight local color tests and the resulting clause polarities take native polynomial time
in the wire query and the unary gate layer. -/
theorem computableInPolyTime_wrappedDeBruijnCopyChainClausePolarities :
    ComputableInPolyTime (fun p => wrappedDeBruijnCopyChainClausePolarities p.1 p.2)
      (encProd encWrappedDeBruijnCopyChainWireQuery encUnary) (encList (encPi encBool)) :=
  computableInPolyTime_wrappedDeBruijnClausePolarities computableInPolyTime_copyChainAcceptsBits

private theorem copyChainAcceptsBits_of_vertex {m : ℕ}
    (inputs : ℕ) (gates : List (Op × List ℕ))
    (v : WrappedDeBruijnVertex (wrappedDeBruijnCopyChainWidth inputs gates.length + 1) m)
    (colors : BitString 3) :
    copyChainAcceptsBits ⟨inputs, gates, m - 1, v.layer.val, BitString.zmodToBits v.word⟩ m colors =
      wrappedDeBruijnLocalAccepts (wrappedDeBruijnCopyChainWire inputs gates v)
        ((wrappedDeBruijnCopyChainGate inputs gates v).map (fun f => f (colors 1) (colors 2)))
        colors := by
  have hlayer : v.layer.val = m ↔ v.layer = Fin.last m :=
    ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  by_cases h : v.layer = Fin.last m <;>
    simp [copyChainAcceptsBits, wrappedDeBruijnCopyChainWire, wrappedDeBruijnCopyChainGate,
      hlayer, h, Option.map_map, Function.comp_def]

/-- At a serialized vertex, the local emitter forbids precisely the color triples
that violate the compiled wire or gate condition. -/
theorem mem_wrappedDeBruijnCopyChainClausePolarities_iff {m : ℕ}
    (inputs : ℕ) (gates : List (Op × List ℕ))
    (v : WrappedDeBruijnVertex (wrappedDeBruijnCopyChainWidth inputs gates.length + 1) m)
    (colors : BitString 3) :
    (fun i => !colors i) ∈ wrappedDeBruijnCopyChainClausePolarities
      ⟨inputs, gates, m - 1, v.layer.val, BitString.zmodToBits v.word⟩ m ↔
      ¬wrappedDeBruijnCopyChainAccepts inputs gates m v colors := by
  rw [wrappedDeBruijnCopyChainClausePolarities, mem_wrappedDeBruijnClausePolarities_iff,
    Bool.eq_false_iff, copyChainAcceptsBits_of_vertex]
  exact not_congr (wrappedDeBruijnLocalAccepts_iff _ _ _ _)

/-- Put the copy-chain gates on the last layer and connect every occupied pin
to its supplier using the compiled permutation table. -/
@[expose] def wrappedDeBruijnCopyChainColoring (inputs : ℕ) (gates : List (Op × List ℕ))
    (m : ℕ) : WrappedDeBruijnColoringInstance Bool :=
  ⟨wrappedDeBruijnCopyChainWidth inputs gates.length + 1, m,
    wrappedDeBruijnCopyChainAccepts inputs gates m⟩

/-- The compiled coloring extends exactly the copy-chain gate assignments.
The clock allows the full routing schedule and leaves one layer for gates. -/
theorem exists_color_wrappedDeBruijnCopyChainColoring_iff {m : ℕ}
    (inputs : ℕ) (gates : List (Op × List ℕ))
    (hargs : ∀ gate ∈ gates, ∀ j ∈ gate.2, j < inputs + gates.length)
    (hclock : (wrappedDeBruijnCopyChainWidth inputs gates.length + 2) ^ 2 + 1 ≤ m) :
    let width := wrappedDeBruijnCopyChainWidth inputs gates.length
    let index := BitString.zmodEquivFin width
    let rows := copyChainGateRows inputs gates
    let gate := copyChainWordGate index inputs rows
    let supply := copyChainWordSupply index inputs gates hargs
      (wrappedDeBruijnCopyChainWidth_spec inputs gates.length).1
    ∀ val : (Fin width → ZMod 2) → Bool,
      (∃ color : WrappedDeBruijnVertex (width + 1) m → Bool,
        (∀ g, color ⟨wrappedDeBruijnGateWord width g, Fin.last m⟩ = val g) ∧
          ∀ v, (wrappedDeBruijnCopyChainColoring inputs gates m).Valid color v) ↔
        ∀ g f (hf : gate g = some f),
          val g = f (val (supply (⟨g, congrArg Option.isSome hf⟩, 0)).1)
            (val (supply (⟨g, congrArg Option.isSome hf⟩, 1)).1) := by
  intro width index rows gate supply val
  let d := m - 1
  let Port := {g // (gate g).isSome} × ZMod 2
  let Vertex := WrappedDeBruijnVertex (width + 1) m
  let srcWord := copyChainSourceWord gate
  let src (p : Port) : Vertex := ⟨srcWord p, 0⟩
  let dst (p : Port) : Vertex :=
    ⟨wrappedDeBruijnGateOutputWord width (supply p), Fin.ofNat _ d⟩
  let sources := wrappedDeBruijnCopyChainSources width inputs rows
  let table := wrappedDeBruijnCopyChainCircuitTable inputs gates
  let switches := wrappedDeBruijnRoutingTables (width + 2) d table
  let dir := wrappedDeBruijnTableSwitch (BitString.zmodEquivFin (width + 2))
    switches (0 : Fin (m + 1))
  let wire : Vertex → Option (ZMod 2) := wrappedDeBruijnCopyChainWire inputs gates
  let path (p : Port × Fin (d + 1)) := wrappedDeBruijnRoute dir (src p.1) p.2.val
  let edge (p : Port × Fin (d + 1)) := if p.2.val < d then dir (path p) else (supply p.1).2
  have hroom := (wrappedDeBruijnCopyChainWidth_spec inputs gates.length).1
  have hm : 0 < m := by omega
  have hd : d ≤ m := Nat.sub_le _ _
  have hcycle : d ≤ m + 1 := hd.trans (Nat.le_succ _)
  have hmin : (width + 2) ^ 2 ≤ d := Nat.le_sub_of_add_le hclock
  obtain ⟨π, hlen, hlookup, hports⟩ :=
    wrappedDeBruijnCopyChainTable_spec inputs gates hargs hroom
  have hroute := wrappedDeBruijnRoute_rotateTable table π (0 : Fin (m + 1)) d
    hmin hcycle hlen hlookup
  have hend (p : Port) : path (p, Fin.last d) = dst p := by
    refine WrappedDeBruijnVertex.ext ((hroute.1 _).trans (hports p.1.val p.1.property p.2)) ?_
    simpa only [path, src, Fin.val_last, zero_add] using wrappedDeBruijnRoute_layer dir (src p) d
  have hPathInj : Function.Injective path :=
    wrappedDeBruijnRoute_injective_prod hd (fun _ _ => rfl)
      (fun s hs => (hroute.2 s hs).comp srcWord.injective)
  have hLayer (p : Port) (s : Fin (d + 1)) : (path (p, s)).layer.val = s.val :=
    val_wrappedDeBruijnRoute_layer_of_zero dir (src p) rfl
      ((Nat.le_of_lt_succ s.isLt).trans hd)
  simp only [wrappedDeBruijnCopyChainColoring, WrappedDeBruijnColoringInstance.Valid,
    wrappedDeBruijnCopyChainAccepts]
  rw [wrappedDeBruijnCopyChainGate_eq (m := m) inputs gates]
  refine wrappedDeBruijnWireGateInstance_gatePorts_iff gate supply hm dir wire
    hend hPathInj ?_ val
  intro v b
  by_cases hv : v.layer.val = d
  · have hreturn := copyChainReturnWire_eq_some_iff inputs gates hargs hroom v.word b
    dsimp only at hreturn
    have hwire : wire v =
        copyChainReturnWire (wrappedDeBruijnCopyChainPairs width inputs rows) v.word := by
      simp [wire, wrappedDeBruijnCopyChainWire, wrappedDeBruijnCopyChainWireBit_apply, hv, d,
        copyChainReturnWire, copyChainReturnWireBits, width, rows]
    rw [hwire, hreturn]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have he : dst p = v :=
        WrappedDeBruijnVertex.ext hp (Fin.ext ((Nat.mod_eq_of_lt (Nat.lt_succ_of_le hd)).trans
          hv.symm))
      exact ⟨(p, Fin.last d), (hend p).trans he, ite_eq_right (Nat.lt_irrefl _)⟩
    · rintro ⟨⟨p, s⟩, hp, hb⟩
      have hs : s = Fin.last d := Fin.ext ((hLayer p s).symm.trans
        ((congrArg (Fin.val ∘ WrappedDeBruijnVertex.layer) hp).trans hv))
      subst s
      exact ⟨p, congrArg WrappedDeBruijnVertex.word ((hend p).symm.trans hp),
        hb.symm.trans (ite_eq_right (Nat.lt_irrefl _))⟩
  · have hselected := wrappedDeBruijnSelectedWire_eq_some_iff switches sources 0 d hcycle v b
    dsimp only at hselected
    have hwire : wire v = wrappedDeBruijnSelectedWire switches sources 0 d v := by
      dsimp only [wire, wrappedDeBruijnCopyChainWire]
      rw [wrappedDeBruijnCopyChainWireBit_apply, ite_eq_right hv]
      exact wrappedDeBruijnCopyChainSegmentWire_eq inputs gates d v
    rw [hwire, hselected]
    have hsource := mem_copyChainSourceWord_iff inputs gates hargs hroom
    constructor
    · rintro ⟨⟨w, hw, s, hs, hp⟩, rfl⟩
      obtain ⟨p, rfl⟩ := (hsource w).mp hw
      exact ⟨(p, ⟨s, Nat.lt_succ_of_lt hs⟩), hp,
        (ite_eq_left hs).trans (congrArg dir hp)⟩
    · rintro ⟨⟨p, s⟩, hp, hb⟩
      have hstep := (congrArg (Fin.val ∘ WrappedDeBruijnVertex.layer) hp).symm.trans (hLayer p s)
      change v.layer.val = s.val at hstep
      have hs : s.val < d := by
        have hbound := s.isLt
        omega
      have hsrc : srcWord p ∈ sources := (hsource (srcWord p)).mpr ⟨p, rfl⟩
      exact ⟨⟨srcWord p, hsrc, s.val, hs, hp⟩,
        hb.symm.trans ((ite_eq_left hs).trans (congrArg dir hp))⟩

/-- A valuation of the original wires extends to the compiled coloring exactly
when it is the Boolean program trace at its input values. -/
theorem exists_color_wrappedDeBruijnCopyChainProgram_iff {n k m : ℕ}
    (p : Program signature n k)
    (hclock : (wrappedDeBruijnCopyChainWidth n p.code.length + 2) ^ 2 + 1 ≤ m)
    (v : Wire n k → Bool) :
    let width := wrappedDeBruijnCopyChainWidth n p.code.length
    let index := BitString.zmodEquivFin width
    let room := p.copyChainWordRoom (wrappedDeBruijnCopyChainWidth_spec n p.code.length).1
    let word (i : Wire n k) := index.symm ((Wire.equivFin n k i).castLE room)
    (∃ color : WrappedDeBruijnVertex (width + 1) m → Bool,
      (∀ i, color ⟨wrappedDeBruijnGateWord width (word i), Fin.last m⟩ = v i) ∧
        ∀ q, (wrappedDeBruijnCopyChainColoring n p.code m).Valid color q) ↔
      v = p.trace interpretation (fun i => v (.input i)) := by
  intro width index room word
  have hc := exists_color_wrappedDeBruijnCopyChainColoring_iff n p.code p.code_arguments_lt hclock
  have ht := p.exists_copyChainWordValuation_iff index
    (wrappedDeBruijnCopyChainWidth_spec n p.code.length).1 v
  constructor
  · rintro ⟨color, hlabels, hvalid⟩
    let val (w : Fin width → ZMod 2) := color ⟨wrappedDeBruijnGateWord width w, Fin.last m⟩
    exact ht.mp ⟨val, hlabels, (hc val).mp ⟨color, fun _ => rfl, hvalid⟩⟩
  · intro htrace
    obtain ⟨val, hlabels, hgates⟩ := ht.mpr htrace
    obtain ⟨color, hcolor, hvalid⟩ := (hc val).mpr hgates
    exact ⟨color, fun i => (hcolor (word i)).trans (hlabels i), hvalid⟩

private def copyChainClauseVertices (k m : ℕ) : List (WrappedDeBruijnVertex k m) :=
  List.ofFn fun i : Fin (2 ^ (k + 1) * (m + 1)) =>
    let vertex := finProdFinEquiv.symm i
    ⟨(BitString.zmodEquivFin (k + 1)).symm vertex.1, vertex.2⟩

private theorem mem_copyChainClauseVertices {k m : ℕ} (v : WrappedDeBruijnVertex k m) :
    v ∈ copyChainClauseVertices k m := by
  unfold copyChainClauseVertices
  exact List.mem_ofFn.mpr ⟨finProdFinEquiv ((BitString.zmodEquivFin (k + 1)) v.word, v.layer),
    by simp⟩

/-- Compile the copy-chain wires and gates to successor-supported clauses. Require the
last-layer color of the designated label to be true. The label is read modulo `2 ^ width`.
Vertices are listed in word-index order, with layers varying within each word. -/
def wrappedDeBruijnCopyChainClauses (inputs : ℕ) (gates : List (Op × List ℕ)) (output m : ℕ) :
    List (WrappedDeBruijnClause (wrappedDeBruijnCopyChainWidth inputs gates.length + 1) m) :=
  let width := wrappedDeBruijnCopyChainWidth inputs gates.length
  let index := BitString.zmodEquivFin width
  let word := index.symm (Fin.ofNat _ output)
  let out := ⟨wrappedDeBruijnGateWord width word, Fin.last m⟩
  wrappedDeBruijnWireGateClausesWithOutput (copyChainClauseVertices (width + 1) m)
    (wrappedDeBruijnCopyChainWire inputs gates) (wrappedDeBruijnCopyChainGate inputs gates) out

/-- The code and output label of a copy-chain circuit and the depth of its wrapped graph. -/
structure WrappedDeBruijnCopyChainClauseInput where
  /-- The number of original inputs. -/
  inputs : ℕ
  /-- The gates, in order, with their input wire labels. -/
  gates : List (Op × List ℕ)
  /-- The label required to be true on the final layer. -/
  output : ℕ
  /-- The final layer of the graph. -/
  depth : ℕ

/-- Frame the unary input count, gate code, binary output label, and unary depth in order. -/
enc_structure encWrappedDeBruijnCopyChainClauseInput : WrappedDeBruijnCopyChainClauseInput where
  inputs : encUnary, gates : (encList encGate), output : encNat, depth : encUnary

private def copyChainEncodedAnchors (wordWidth depth : ℕ) : List (List Bool × ℕ) :=
  (BitString.enumList wordWidth).flatMap fun word => (List.range (depth + 1)).map (word, ·)

private def copyChainOutputWord (width label : ℕ) : List Bool :=
  false :: (BitString.lowBits width label ++ [false])

private def copyChainAttachPolarities (anchor : List Bool × ℕ) (polarities : List (BitString 3)) :
    List WrappedDeBruijnEncodedClause :=
  polarities.map fun p => ⟨anchor.1, anchor.2, p⟩

/-- Compile encoded successor-triple clauses in word-index order, varying the layer inside
each word, then require the designated output label on the last layer. -/
def wrappedDeBruijnCopyChainEncodedClauses (q : WrappedDeBruijnCopyChainClauseInput) :
    List WrappedDeBruijnEncodedClause :=
  let width := wrappedDeBruijnCopyChainWidth q.inputs q.gates.length
  let localClauses := (copyChainEncodedAnchors (width + 2) q.depth).flatMap fun anchor =>
    copyChainAttachPolarities anchor
      (wrappedDeBruijnCopyChainClausePolarities
        ⟨q.inputs, q.gates, q.depth - 1, anchor.2, anchor.1⟩ q.depth)
  localClauses ++ copyChainAttachPolarities (copyChainOutputWord width q.output, q.depth)
    (wrappedDeBruijnClausePolarities fun c => c 0)

private theorem copyChainEncodedAnchors_eq (k m : ℕ) :
    copyChainEncodedAnchors (k + 1) m =
      (copyChainClauseVertices k m).map (fun v => (BitString.zmodToBits v.word, v.layer.val)) := by
  rw [copyChainEncodedAnchors, copyChainClauseVertices, List.map_ofFn, Function.comp_def]
  rw [← List.flatMap_ofFn_prod (fun w (l : Fin (m + 1)) =>
    (BitString.zmodToBits ((BitString.zmodEquivFin (k + 1)).symm w), l.val))]
  rw [BitString.enumList_eq_ofFn, List.ofFn_eq_map]
  simp only [List.flatMap_map]
  congr 1
  funext j
  rw [List.map_range_eq_ofFn]
  rw [BitString.zmodToBits_zmodEquivFin_symm, BitString.lowBits_eq_ofFn_equivFin_symm]

private theorem copyChainOutputWord_eq (width label : ℕ) :
    copyChainOutputWord width label =
      BitString.zmodToBits
        (wrappedDeBruijnGateWord width
          ((BitString.zmodEquivFin width).symm (Fin.ofNat _ label))) := by
  let i := Fin.ofNat (2 ^ width) label
  let word := (BitString.zmodEquivFin width).symm i
  have hmiddle : BitString.zmodToBits word = BitString.lowBits width label := by
    rw [show word = (BitString.zmodEquivFin width).symm i from rfl,
      BitString.zmodToBits_zmodEquivFin_symm]
    exact BitString.lowBits_mod_two_pow width label
  have hfirst : wrappedDeBruijnGateWord width word 0 = 0 := by
    change (Fin.snoc (Fin.cons 0 word) 0 : Fin (width + 2) → ZMod 2) 0 = 0
    rw [Fin.snoc_apply_zero, Fin.cons_zero]
  have hlast : wrappedDeBruijnGateWord width word (Fin.last (width + 1)) = 0 := by
    change (Fin.snoc (Fin.cons 0 word) 0 : Fin (width + 2) → ZMod 2) (Fin.last _) = 0
    exact Fin.snoc_last ..
  rw [copyChainOutputWord, BitString.zmodToBits_splitEnds, tail_init_wrappedDeBruijnGateWord,
    hfirst, hlast, hmiddle]
  rfl

/-- Encoding the typed clause list gives exactly the native compiler's list, in the
same order and with the same output clauses. -/
theorem wrappedDeBruijnCopyChainEncodedClauses_eq (q : WrappedDeBruijnCopyChainClauseInput) :
    wrappedDeBruijnCopyChainEncodedClauses q =
      (wrappedDeBruijnCopyChainClauses q.inputs q.gates q.output q.depth).map
        wrappedDeBruijnEncodedClauseOf := by
  unfold wrappedDeBruijnCopyChainEncodedClauses wrappedDeBruijnCopyChainClauses
  dsimp only
  rw [copyChainEncodedAnchors_eq (wrappedDeBruijnCopyChainWidth q.inputs q.gates.length + 1),
    copyChainOutputWord_eq,
    wrappedDeBruijnWireGateClausesWithOutput_apply]
  simp only [List.map_append, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]
  congr 1
  apply List.flatMap_congr
  intro v _
  have htest : copyChainAcceptsBits
        ⟨q.inputs, q.gates, q.depth - 1, v.layer.val, BitString.zmodToBits v.word⟩ q.depth =
      fun colors => wrappedDeBruijnLocalAccepts (wrappedDeBruijnCopyChainWire q.inputs q.gates v)
        ((wrappedDeBruijnCopyChainGate q.inputs q.gates v).map fun f => f (colors 1) (colors 2))
        colors :=
    funext (copyChainAcceptsBits_of_vertex q.inputs q.gates v)
  simp only [copyChainAttachPolarities, wrappedDeBruijnCopyChainClausePolarities, htest]
  rfl

private theorem computableInPolyTime_copyChainClauseCounts :
    ComputableInPolyTime (fun q : WrappedDeBruijnCopyChainClauseInput =>
      (q.inputs, q.gates.length)) encWrappedDeBruijnCopyChainClauseInput
      (encProd encUnary encUnary) := by polytime

private theorem computableInPolyTime_copyChainClauseWidth :
    ComputableInPolyTime (fun q : WrappedDeBruijnCopyChainClauseInput =>
      wrappedDeBruijnCopyChainWidth q.inputs q.gates.length)
      encWrappedDeBruijnCopyChainClauseInput encUnary :=
  computableInPolyTime_wrappedDeBruijnCopyChainWidth.comp
    computableInPolyTime_copyChainClauseCounts

private theorem computableInPolyTime_copyChainClauseWords :
    ComputableInPolyTime (fun q : WrappedDeBruijnCopyChainClauseInput =>
      BitString.enumList (wrappedDeBruijnCopyChainWidth q.inputs q.gates.length + 2))
      encWrappedDeBruijnCopyChainClauseInput (encList encBits) := by
  have hcapacity := computableInPolyTime_wrappedDeBruijnCopyChainCapacity.comp
    computableInPolyTime_copyChainClauseCounts
  apply bitsEnumList_of_polyBounded
    (unary_add' computableInPolyTime_copyChainClauseWidth (const 2))
  simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
    hcapacity.polyBounded_length

private theorem computableInPolyTime_copyChainEncodedAnchors :
    ComputableInPolyTime (fun q : WrappedDeBruijnCopyChainClauseInput =>
      copyChainEncodedAnchors (wrappedDeBruijnCopyChainWidth q.inputs q.gates.length + 2) q.depth)
      encWrappedDeBruijnCopyChainClauseInput (encList (encProd encBits encUnary)) := by
  let encInput := encWrappedDeBruijnCopyChainClauseInput
  let encWordContext := encProd encInput encBits
  have hdepth := encWrappedDeBruijnCopyChainClauseInput_depth_polyTime
    (fst encInput encBits)
  have hrows : ComputableInPolyTime (fun a : WrappedDeBruijnCopyChainClauseInput × List Bool =>
      (List.range (a.1.depth + 1)).map (a.2, ·)) encWordContext
      (encList (encProd encBits encUnary)) :=
    mapWith (id' (encIn := encProd encBits encUnary)) (snd encInput encBits)
      (range.comp (unary_add' hdepth (const 1)))
  exact flatMapWithInput (f := fun q word => (List.range (q.depth + 1)).map (word, ·))
    computableInPolyTime_copyChainClauseWords hrows

private theorem computableInPolyTime_copyChainAttachPolarities :
    ComputableInPolyTime (fun p => copyChainAttachPolarities p.1 p.2)
      (encProd (encProd encBits encUnary) (encList (encPi encBool)))
      (encList WrappedDeBruijnEncodedClause.enc) := by
  let encAnchor := encProd encBits encUnary
  let encPolarity := encPi (Index := Fin 3) encBool
  have han := fst encAnchor encPolarity
  have hmk := WrappedDeBruijnEncodedClause.enc_mk_polyTime han.fst' han.snd'
    (snd encAnchor encPolarity)
  exact mapWith hmk (fst encAnchor (encList encPolarity)) (snd encAnchor (encList encPolarity))

private theorem computableInPolyTime_copyChainLocalEncodedClauses :
    ComputableInPolyTime (fun p : WrappedDeBruijnCopyChainClauseInput × (List Bool × ℕ) =>
      copyChainAttachPolarities p.2 (wrappedDeBruijnCopyChainClausePolarities
        ⟨p.1.inputs, p.1.gates, p.1.depth - 1, p.2.2, p.2.1⟩ p.1.depth))
      (encProd encWrappedDeBruijnCopyChainClauseInput (encProd encBits encUnary))
      (encList WrappedDeBruijnEncodedClause.enc) := by
  let encInput := encWrappedDeBruijnCopyChainClauseInput
  let encAnchor := encProd encBits encUnary
  have hx := fst encInput encAnchor
  have ha := snd encInput encAnchor
  have hdepth := encWrappedDeBruijnCopyChainClauseInput_depth_polyTime hx
  have hquery := encWrappedDeBruijnCopyChainWireQuery_mk_polyTime
    (encWrappedDeBruijnCopyChainClauseInput_inputs_polyTime hx)
    (encWrappedDeBruijnCopyChainClauseInput_gates_polyTime hx)
    (unary_sub' hdepth (const 1)) ha.snd' ha.fst'
  have hpolarity := computableInPolyTime_wrappedDeBruijnCopyChainClausePolarities.comp
    (hquery.prod hdepth)
  exact computableInPolyTime_copyChainAttachPolarities.comp (ha.prod hpolarity)

private theorem computableInPolyTime_copyChainOutputWord :
    ComputableInPolyTime (fun q : WrappedDeBruijnCopyChainClauseInput =>
      copyChainOutputWord (wrappedDeBruijnCopyChainWidth q.inputs q.gates.length) q.output)
      encWrappedDeBruijnCopyChainClauseInput encBits := by
  have hdecoded := bitsLow computableInPolyTime_copyChainClauseWidth
    (encWrappedDeBruijnCopyChainClauseInput_output_polyTime id')
  have hpadded := bitsCons (const false) (bitsAppend hdecoded (const [false]))
  exact hpadded

/-- Emit the full encoded clause list in native polynomial time from the unary input count,
gate code, binary designated label and unary depth. -/
theorem computableInPolyTime_wrappedDeBruijnCopyChainEncodedClauses :
    ComputableInPolyTime wrappedDeBruijnCopyChainEncodedClauses
      encWrappedDeBruijnCopyChainClauseInput (encList WrappedDeBruijnEncodedClause.enc) := by
  have hlocal := flatMapWithInput
    (f := fun q anchor => copyChainAttachPolarities anchor
      (wrappedDeBruijnCopyChainClausePolarities ⟨q.inputs, q.gates, q.depth - 1, anchor.2, anchor.1⟩
        q.depth))
    computableInPolyTime_copyChainEncodedAnchors computableInPolyTime_copyChainLocalEncodedClauses
  have houtput := computableInPolyTime_copyChainAttachPolarities.comp
    ((computableInPolyTime_copyChainOutputWord.prod
      (encWrappedDeBruijnCopyChainClauseInput_depth_polyTime id')).prod
        (const (wrappedDeBruijnClausePolarities fun c => c 0)))
  unfold wrappedDeBruijnCopyChainEncodedClauses
  simpa only [Function.comp_def] using
    ((listAppend WrappedDeBruijnEncodedClause.enc).comp (hlocal.prod houtput))

/-- Compiling a copy-chain program uses at most eight clauses per vertex plus eight for
the output. -/
theorem length_wrappedDeBruijnCopyChainClauses_le (inputs : ℕ) (gates : List (Op × List ℕ))
    (output m : ℕ) :
    let width := wrappedDeBruijnCopyChainWidth inputs gates.length
    (wrappedDeBruijnCopyChainClauses inputs gates output m).length ≤
      (Fintype.card (WrappedDeBruijnVertex (width + 1) m) + 1) * 8 := by
  intro width
  unfold wrappedDeBruijnCopyChainClauses
  exact (length_wrappedDeBruijnWireGateClausesWithOutput_le _ _ _ _).trans_eq
    (by simp [copyChainClauseVertices, width])

/-- With enough routing layers, the compiled clauses are satisfiable exactly when the
program makes its designated wire true on some input. -/
theorem satisfiable_wrappedDeBruijnCopyChainClauses_iff {n k m : ℕ} (p : Program signature n k)
    (output : Wire n k)
    (hclock : (wrappedDeBruijnCopyChainWidth n p.code.length + 2) ^ 2 + 1 ≤ m) :
    (wrappedDeBruijnCNFOfClauses
      (wrappedDeBruijnCopyChainClauses n p.code output.toNat m)).Satisfiable ↔
      ∃ x : BitString n, p.trace interpretation x output = true := by
  let width := wrappedDeBruijnCopyChainWidth n p.code.length
  let index := BitString.zmodEquivFin width
  let room := p.copyChainWordRoom (wrappedDeBruijnCopyChainWidth_spec n p.code.length).1
  let label (i : Wire n k) : WrappedDeBruijnVertex (width + 1) m :=
    ⟨wrappedDeBruijnGateWord width (index.symm ((Wire.equivFin n k i).castLE room)), Fin.last m⟩
  have heval (color : WrappedDeBruijnVertex (width + 1) m → Bool) :
      (wrappedDeBruijnCNFOfClauses
        (wrappedDeBruijnCopyChainClauses n p.code output.toNat m)).eval color = true ↔
        (∀ v, (wrappedDeBruijnCopyChainColoring n p.code m).Valid color v) ∧
          color (label output) = true := by
    have hout : Fin.ofNat (2 ^ width) output.toNat = (Wire.equivFin n k output).castLE room :=
      Fin.ext (Nat.mod_eq_of_lt (output.toNat_lt.trans_le room))
    unfold wrappedDeBruijnCopyChainClauses label
    rw [eval_wrappedDeBruijnWireGateClausesWithOutput_iff, hout]
    simp only [mem_copyChainClauseVertices, true_implies]
    rfl
  constructor
  · rintro ⟨color, hcolor⟩
    obtain ⟨hvalid, hout⟩ := (heval color).mp hcolor
    have htrace := (exists_color_wrappedDeBruijnCopyChainProgram_iff p hclock (color ∘ label)).mp
      ⟨color, fun _ => rfl, hvalid⟩
    exact ⟨fun i => color (label (.input i)), (congrFun htrace output).symm.trans hout⟩
  · rintro ⟨x, hx⟩
    obtain ⟨color, hlabels, hvalid⟩ := (exists_color_wrappedDeBruijnCopyChainProgram_iff
      p hclock (p.trace interpretation x)).mpr (by simp only [Program.trace_input])
    exact ⟨color, (heval color).mpr ⟨hvalid, (hlabels output).trans hx⟩⟩

/-- At its minimum clock, a compiled constant program is satisfiable for `true` and
unsatisfiable for `false` when its only gate is the designated output. -/
private example (b : Bool) :
    let p : Program signature 0 1 := Program.empty.gate ⟨.const b, Fin.elim0⟩
    (wrappedDeBruijnCNFOfClauses (wrappedDeBruijnCopyChainClauses 0 p.code 0 26)).Satisfiable ↔
      b = true := by
  intro p
  have hclock : (wrappedDeBruijnCopyChainWidth 0 p.code.length + 2) ^ 2 + 1 ≤ 26 := by
    rw [p.length_code]
    decide
  have hsat := satisfiable_wrappedDeBruijnCopyChainClauses_iff p (.gate 0) hclock
  simp only [Wire.toNat_gate, Nat.zero_add, Fin.val_zero] at hsat
  exact hsat.trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨Fin.elim0, h⟩⟩

/-- With inputs `true` and `false`, the compiled AND circuit admits the false
output and rejects the true output at the minimum routing clock. -/
private example :
    let p : Program signature 2 1 := Program.empty.gate ⟨.and, fun i => .input i⟩
    let width := wrappedDeBruijnCopyChainWidth 2 p.code.length
    let room := p.copyChainWordRoom (wrappedDeBruijnCopyChainWidth_spec 2 p.code.length).1
    let word (i : Wire 2 1) :=
      (BitString.zmodEquivFin width).symm ((Wire.equivFin 2 1 i).castLE room)
    let input (i : Fin 2) := decide (i = 0)
    let admits (out : Bool) := ∃ color : WrappedDeBruijnVertex (width + 1) 26 → Bool,
      (∀ i, color ⟨wrappedDeBruijnGateWord width (word i), Fin.last 26⟩ =
        Wire.elim input (fun _ => out) i) ∧
      ∀ q, (wrappedDeBruijnCopyChainColoring 2 p.code 26).Valid color q
    admits false ∧ ¬ admits true := by
  intro p width room word input admits
  have hclock : (wrappedDeBruijnCopyChainWidth 2 p.code.length + 2) ^ 2 + 1 ≤ 26 := by
    rw [p.length_code]
    decide
  have he (out : Bool) : admits out ↔
      (Wire.elim input (fun _ => out) : Wire 2 1 → Bool) = p.trace interpretation input :=
    exists_color_wrappedDeBruijnCopyChainProgram_iff p hclock _
  refine ⟨(he false).mpr ?_, fun h => Bool.false_ne_true
    (congrFun ((he true).mp h) (.gate 0)).symm⟩
  funext i
  cases i with
  | input j => rfl
  | gate j =>
    have hj := Fin.eq_zero j
    subst j
    rfl

/-- A supplying port with the high bit set returns along edge one.
The adjacent word is absent from the port table. -/
private example :
    let index := BitString.zmodEquivFin 5
    copyChainReturnWire (width := 3) [(12, 18)] (index.symm 18) = some 1 ∧
      copyChainReturnWire (width := 3) [(12, 18)] (index.symm 19) = none := by decide

/-- The return lookup rejects an empty bit list rather than reading it as the zero word. -/
private example :
    wrappedDeBruijnCopyChainWireBit 1 [(.and, [0, 0])] 25 25 [] = none := by
  simp [wrappedDeBruijnCopyChainWireBit_apply]

end Cslib.PCP
