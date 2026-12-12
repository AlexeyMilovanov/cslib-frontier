/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.OctahedralTucker.Basic
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.OctahedralTucker.AltSeq
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Tactic.PolyTime

/-!
# Bit-Level Flag Graph Primitives and Polynomial-Time Certificates

This module defines the bit-level encoding, validity predicate, neighbor functions (`tuckerN₁`,
`tuckerN₂`), complementary-pair extractor (`tuckerExtractSolution`), and polynomial-time verifier
(`verifyTucker`) for the octahedral Tucker flag graph `G_Tucker`, together with modular
`ComputableInPolyTime` certificates for every primitive.

## Main definitions

* `Cslib.Complexity.OctahedralTucker.tuckerVertexWidth`: fixed bit width `1 + b + n * b + n` of
  encoded flag vertices (`n = inst.dim + 2`, `b = n.size`).
* `Cslib.Complexity.OctahedralTucker.encodeFlagLists`, `flagDim`, `flagPerm`, `flagSigns`,
  `isValidFlagBits`: fixed-width bit representation and syntactic validator for simplex flags.
* `Cslib.Complexity.OctahedralTucker.tuckerFlagPortsBits`, `tuckerN₁`, `tuckerN₂`: the degree-`≤ 2`
  port list and neighbor functions defining the undirected parity graph `G_Tucker`.
* `Cslib.Complexity.OctahedralTucker.tuckerCompPairs`, `tuckerExtractSolution`: extraction of a
  `4 * (inst.dim + 2)`-bit complementary pair from an odd-degree vertex.
* `Cslib.Complexity.OctahedralTucker.verifyTucker`: polynomial-time verifier for `OctahedralTucker`.

## Main results

* `Cslib.Complexity.OctahedralTucker.computableInPolyTime_tuckerVertexWidth`,
  `computableInPolyTime_tuckerN₁`, `computableInPolyTime_tuckerN₂`,
  `computableInPolyTime_tuckerExtractSolution`, `computableInPolyTime_verifyTucker`: polynomial-time
  computability certificates for the reduction and FNP verifier.

## Implementation notes

Each flag of dimension `k ∈ {1, …, n}` is encoded in `1 + b + n * b + n` bits (`b = n.size`), with
the dimension-`1` canonical root mapped to the all-zero bit string (`zeroVertex`). All
`ComputableInPolyTime` helper rules stay `private` with `@[local fun_prop]`, exporting only the five
top-level certificates needed by `OctahedralTucker.Reduction`.

## References

* [J. Aisenberg, M. L. Bonet, and S. Buss, *2-D Tucker is PPA complete*][AisenbergBonetBuss2020].
* [R. M. Freund and M. J. Todd, *A constructive proof of Tucker's combinatorial
  lemma*][FreundTodd1981].
* [C. H. Papadimitriou, *On the complexity of the parity argument and other inefficient proofs
  of existence*][Papadimitriou1994PPAD].
-/

public section

namespace Cslib.Complexity.OctahedralTucker

open Cslib Cslib.BitString Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### Bit-level graph primitives -/

/-- Bit width `n.size` used to encode each coordinate index in `{0, …, n}`. -/
@[expose] def chunkBits (n : ℕ) : ℕ := n.size

theorem lt_two_pow_chunkBits (n : ℕ) : n < 2 ^ chunkBits n :=
  Nat.lt_size_self n

/-- Bit width of vertices in the dimensional flag graph for `inst`: `1 + b + n * b + n` where
`n = inst.dim + 2` and `b = n.size`. -/
@[expose] def tuckerVertexWidth (inst : OctahedralTuckerInstance) : ℕ :=
  let n := inst.dim + 2
  let b := chunkBits n
  1 + b + n * b + n

/-- Raw decoded dimension field `k` of a flag bit string `w` (`1` when the leading tag bit is
`false`). -/
@[expose] def flagK (n : ℕ) (w : List Bool) : ℕ :=
  if w.headD false then binaryValue ((w.drop 1).take (chunkBits n)) else 1

/-- Decoded `n`-element list of permutation entries from a flag bit string `w`. -/
@[expose] def flagPerm (n : ℕ) (w : List Bool) : List ℕ :=
  let b := chunkBits n
  if w.headD false then
    (List.range n).map fun i => binaryValue ((w.drop (1 + b + i * b)).take b)
  else List.replicate n 0

/-- Decoded `n`-element sign list from a flag bit string `w`. -/
@[expose] def flagSigns (n : ℕ) (w : List Bool) : List Bool :=
  let b := chunkBits n
  if w.headD false then (w.drop (1 + b + n * b)).take n
  else [true] ++ List.replicate (n - 1) false

/-- Encode a dimension `k`, permutation list `ps`, and sign list `sgs` into `1 + b + n * b + n`
bits, sending `k = 1` to the all-`false` root word. -/
@[expose] def encodeFlagLists (n k : ℕ) (ps : List ℕ) (sgs : List Bool) : List Bool :=
  let b := chunkBits n
  if k == 1 then List.replicate (1 + b + n * b + n) false
  else
    [true] ++ binaryWord b k ++
      ((List.range n).flatMap fun i => binaryWord b (ps.getD i 0)) ++
      ((List.range n).map fun i => sgs.getD i false)

/-- Clamped decoded flag dimension `min (n + 1) (flagK n w)` computable in `encUnary`. -/
@[expose] def flagDim (n : ℕ) (w : List Bool) : ℕ := min (n + 1) (flagK n w)

/-- `2 * n`-bit sign-vector encoding of the `r`-th flag vertex of `(k, ps, sgs)`. -/
@[expose] def flagVecBits (n k r : ℕ) (ps : List ℕ) (sgs : List Bool) : List Bool :=
  (List.range n).flatMap fun c =>
    if decide (c < k) && (List.range (r + 1)).any (fun q => decide (ps.getD q 0 = c)) then
      [true, sgs.getD c false]
    else [false, false]

/-- Label magnitudes along the `k` flag vertices of `(k, ps, sgs)`. -/
@[expose] def flagMags (inst : OctahedralTuckerInstance) (n k : ℕ)
    (ps : List ℕ) (sgs : List Bool) : List ℕ :=
  (List.range k).map fun r => labelMagUnary inst (flagVecBits n k r ps sgs)

/-- Label sign bits along the `k` flag vertices of `(k, ps, sgs)`. -/
@[expose] def flagLabSigns (inst : OctahedralTuckerInstance) (n k : ℕ)
    (ps : List ℕ) (sgs : List Bool) : List Bool :=
  (List.range k).map fun r => labelSignBits inst (flagVecBits n k r ps sgs)

/-- Magnitude rank of entry `i` among `{0, …, k - 1} \ {skip}`. -/
@[expose] def altSkipRank (k : ℕ) (mags : List ℕ) (skip i : ℕ) : ℕ :=
  ((List.range k).filter fun j =>
    decide (j ≠ skip) && decide (mags.getD j 0 < mags.getD i 0)).length

/-- Decidable bit-level alternating-sequence check on `{0, …, k - 1} \ {skip}`. -/
@[expose] def isAltSkipping (startPos : Bool) (k : ℕ) (mags : List ℕ) (sgns : List Bool)
    (skip : ℕ) : Bool :=
  (List.range k).all fun i =>
    if i == skip then true
    else
      decide (0 < mags.getD i 0) &&
      ((List.range k).all fun j =>
        if j == skip || j == i then true
        else decide (mags.getD i 0 ≠ mags.getD j 0)) &&
      (sgns.getD i false == altSign startPos (altSkipRank k mags skip i))

/-- Syntactic validity check for a canonical encoded flag vertex in ambient dimension `n`. -/
@[expose] def isValidFlagBits (n : ℕ) (w : List Bool) : Bool :=
  let b := chunkBits n
  let k := flagDim n w
  let ps := flagPerm n w
  let sgs := flagSigns n w
  decide (w.length = 1 + b + n * b + n) &&
  decide (1 ≤ k) &&
  decide (k ≤ n) &&
  ((List.range k).all fun i =>
    decide (min n (ps.getD i 0) + 1 ≤ k) &&
    ((List.range i).all fun j => decide (ps.getD j 0 ≠ ps.getD i 0))) &&
  ((List.range n).all fun i =>
    if decide (i < k) then true else decide (ps.getD i 0 = 0) && !(sgs.getD i false)) &&
  sgs.getD (k - 1) false &&
  (w == encodeFlagLists n k ps sgs)

/-- Swap adjacent entries `r` and `r + 1` in a list of natural numbers. -/
@[expose] def swapInList (l : List ℕ) (r : ℕ) : List ℕ :=
  (List.range l.length).map fun i =>
    if i == r then l.getD (r + 1) 0
    else if i == r + 1 then l.getD r 0
    else l.getD i 0

/-- Flip the Boolean entry at index `pos` in a sign list. -/
@[expose] def flipBitAt (sgs : List Bool) (pos : ℕ) : List Bool :=
  (List.range sgs.length).map fun i =>
    if i == pos then !(sgs.getD pos false) else sgs.getD i false

/-- Truncate a permutation list from dimension `k` down to `k - 1`. -/
@[expose] def downPermList (n k : ℕ) (ps : List ℕ) : List ℕ :=
  (List.range n).map fun i => if decide (i < k - 1) then ps.getD i 0 else 0

/-- Truncate and re-normalize a sign list from dimension `k` down to `k - 1`. -/
@[expose] def downSignList (n k : ℕ) (sgs : List Bool) : List Bool :=
  let flip := !(sgs.getD (k - 2) false)
  (List.range n).map fun i =>
    if decide (i < k - 1) then
      if flip then !(sgs.getD i false) else sgs.getD i false
    else false

/-- Extend a permutation list from dimension `k` up to `k + 1` by fixing index `k`. -/
@[expose] def upPermList (n k : ℕ) (ps : List ℕ) : List ℕ :=
  (List.range n).map fun i =>
    if decide (i < k) then ps.getD i 0 else if i == k then k else 0

/-- Extend a sign list from dimension `k` up to `k + 1`, flipping existing signs if `¬ posAlt`. -/
@[expose] def upSignList (n k : ℕ) (sgs : List Bool) (posAlt : Bool) : List Bool :=
  (List.range n).map fun i =>
    if decide (i < k) then if posAlt then sgs.getD i false else !(sgs.getD i false)
    else if i == k then true else false

/-- Neighbor list contributed by ridge `r` of a decoded flag `(k, ps, sgs)` (`swap`, `down`, or
`flip`). -/
@[expose] def tuckerRidgePort (n k : ℕ) (ps : List ℕ) (sgs : List Bool) (r : ℕ) :
    List (List Bool) :=
  if decide (r + 1 < k) then [encodeFlagLists n k (swapInList ps r) sgs]
  else if decide (ps.getD (k - 1) 0 = k - 1) then
    if decide (2 ≤ k) then
      [encodeFlagLists n (k - 1) (downPermList n k ps) (downSignList n k sgs)]
    else []
  else [encodeFlagLists n k ps (flipBitAt sgs (min n (ps.getD (k - 1) 0)))]

/-- Up-dimension neighbor list contributed when the full flag is alternating and `k < n`. -/
@[expose] def upPortList (inst : OctahedralTuckerInstance) (n k : ℕ)
    (ps : List ℕ) (sgs : List Bool) : List (List Bool) :=
  let mags := flagMags inst n k ps sgs
  let lsgs := flagLabSigns inst n k ps sgs
  let upPos := isAltSkipping true k mags lsgs k
  let upNeg := isAltSkipping false k mags lsgs k
  if decide (k < n) && (upPos || upNeg) then
    [encodeFlagLists n (k + 1) (upPermList n k ps) (upSignList n k sgs upPos)]
  else []

/-- Full list of incident neighbor bit-strings of vertex `w` in the flag graph `G_Tucker`. -/
@[expose] def tuckerFlagPortsBits (inst : OctahedralTuckerInstance) (w : List Bool) :
    List (List Bool) :=
  let n := inst.dim + 2
  if !isValidFlagBits n w then []
  else
    let k := flagDim n w
    let ps := flagPerm n w
    let sgs := flagSigns n w
    let mags := flagMags inst n k ps sgs
    let lsgs := flagLabSigns inst n k ps sgs
    let ridgePorts := (List.range k).flatMap fun r =>
      if isAltSkipping true k mags lsgs r then tuckerRidgePort n k ps sgs r else []
    ridgePorts ++ upPortList inst n k ps sgs

/-- First neighbor function of the octahedral Tucker flag graph `G_Tucker`. -/
@[expose] def tuckerN₁ (p : OctahedralTuckerInstance × List Bool) : List Bool :=
  let ports := tuckerFlagPortsBits p.1 p.2
  if ports.length == 0 then p.2 else ports.getD 0 []

/-- Second neighbor function of the octahedral Tucker flag graph `G_Tucker`. -/
@[expose] def tuckerN₂ (p : OctahedralTuckerInstance × List Bool) : List Bool :=
  let ports := tuckerFlagPortsBits p.1 p.2
  if decide (ports.length ≤ 1) then p.2 else ports.getD 1 []

/-- Ordered pairs `(a, b)` (`a < b < k`) of flag indices carrying opposite labels. -/
@[expose] def tuckerCompPairs (inst : OctahedralTuckerInstance) (n k : ℕ)
    (ps : List ℕ) (sgs : List Bool) : List (ℕ × ℕ) :=
  let mags := flagMags inst n k ps sgs
  let lsgs := flagLabSigns inst n k ps sgs
  (List.range k).flatMap fun a =>
    ((List.range k).filter fun b =>
      decide (a < b) && (mags.getD a 0 == mags.getD b 0) &&
        (lsgs.getD a false != lsgs.getD b false)).map fun b => (a, b)

/-- Extract a `4 * (p.1.dim + 2)`-bit complementary pair from an odd-degree vertex of
`G_Tucker`. -/
@[expose] def tuckerExtractSolution (p : OctahedralTuckerInstance × List Bool) : List Bool :=
  let inst := p.1
  let w := p.2
  let n := inst.dim + 2
  let k := flagDim n w
  let ps := flagPerm n w
  let sgs := flagSigns n w
  let ab := (tuckerCompPairs inst n k ps sgs).getD 0 (0, 0)
  flagVecBits n k ab.1 ps sgs ++ flagVecBits n k ab.2 ps sgs

/-- Polynomial-time Boolean verifier for `OctahedralTucker`. -/
@[expose] def verifyTucker (p : OctahedralTuckerInstance × List Bool) : Bool :=
  let inst := p.1
  let w := p.2
  let n := inst.dim + 2
  let xb := w.take (2 * n)
  let yb := w.drop (2 * n)
  decide (w.length = 4 * n) &&
  decide ((nonzeroIndices n xb).length ≠ 0) &&
  decide ((nonzeroIndices n yb).length ≠ 0) &&
  ((List.range n).all fun i =>
    if xb.getD (2 * i) false then
      yb.getD (2 * i) false && (xb.getD (2 * i + 1) false == yb.getD (2 * i + 1) false)
    else true) &&
  (labelMagUnary inst xb == labelMagUnary inst yb) &&
  (labelSignBits inst xb != labelSignBits inst yb)

/-! ### Modular `ComputableInPolyTime` proofs -/

section PolyTime

variable {α : Type} {enc : α ↪ List Bool}

attribute [local fun_prop, local program_certificate] binaryWord_polyTime

@[local fun_prop]
private theorem chunkBits_polyTime {n : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun a => chunkBits (n a)) enc encUnary :=
  ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp hn)

private theorem signBitsMap_polyTime {n : α → ℕ} {u : α → List Bool} {g : Bool → Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hu : ComputableInPolyTime u enc encBits)
    (hg : ComputableInPolyTime (fun p : α × ℕ => g ((u p.1).getD (2 * p.2 + 1) false))
      (encProd enc encUnary) encBool) :
    ComputableInPolyTime
      (fun a => (List.range (n a)).flatMap fun i =>
        if (u a).getD (2 * i) false then [true, g ((u a).getD (2 * i + 1) false)]
        else [false, false])
      enc encBits := by
  apply ComputableInPolyTime.flatMapToBitsWithInput (by fun_prop)
  have heq : (fun p : α × ℕ =>
      if (u p.1).getD (2 * p.2) false then [true, g ((u p.1).getD (2 * p.2 + 1) false)]
      else [false, false]) =
      (fun p : α × ℕ =>
      if (u p.1).getD (2 * p.2) false then
        if g ((u p.1).getD (2 * p.2 + 1) false) then [true, true] else [true, false]
      else [false, false]) :=
    funext fun p => by
      cases (u p.1).getD (2 * p.2) false <;> cases g ((u p.1).getD (2 * p.2 + 1) false) <;> rfl
  rw [heq]
  exact ComputableInPolyTime.ite (by fun_prop)
    (ComputableInPolyTime.ite hg
      (ComputableInPolyTime.const [true, true])
      (ComputableInPolyTime.const [true, false]))
    (ComputableInPolyTime.const [false, false])

@[local fun_prop]
private theorem normSignBits_polyTime {n : α → ℕ} {u : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun a => normSignBits (n a) (u a)) enc encBits :=
  signBitsMap_polyTime (g := id) hn hu (by fun_prop)

@[local fun_prop]
private theorem flipSignBits_polyTime {n : α → ℕ} {u : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun a => flipSignBits (n a) (u a)) enc encBits :=
  signBitsMap_polyTime (g := (!·)) hn hu (by fun_prop)

@[local fun_prop]
private theorem nonzeroIndices_polyTime {n : α → ℕ} {u : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun a => nonzeroIndices (n a) (u a)) enc (encList encUnary) := by
  polytime [nonzeroIndices]

@[local fun_prop]
private theorem leadSignBits_polyTime {n : α → ℕ} {u : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun a => leadSignBits (n a) (u a)) enc encBool := by
  unfold leadSignBits
  fun_prop

@[local fun_prop]
private theorem posRepBits_polyTime {n : α → ℕ} {u : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun a => posRepBits (n a) (u a)) enc encBits := by
  unfold posRepBits
  fun_prop

@[local fun_prop]
private theorem labelMagUnary_polyTime {inst : α → OctahedralTuckerInstance} {u : α → List Bool}
    (hinst : ComputableInPolyTime inst enc encOctahedralTucker)
    (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun a => labelMagUnary (inst a) (u a)) enc encUnary := by
  unfold labelMagUnary labelMagRaw
  have heval : ComputableInPolyTime
      (fun a => evalCircuitOutputs (inst a).circuit
        (posRepBits ((inst a).dim + 2) (u a))) enc encBits :=
    computableInPolyTime_evalCircuitOutputs (encOctahedralTucker_circuit_polyTime hinst)
      (posRepBits_polyTime (by fun_prop) hu)
  have htail : ComputableInPolyTime
      (fun a => (evalCircuitOutputs (inst a).circuit
        (posRepBits ((inst a).dim + 2) (u a))).tail) enc encBits := by
    have heq : (fun a => (evalCircuitOutputs (inst a).circuit
        (posRepBits ((inst a).dim + 2) (u a))).tail) =
        (fun a => (evalCircuitOutputs (inst a).circuit
          (posRepBits ((inst a).dim + 2) (u a))).drop 1) := by
      funext a
      cases evalCircuitOutputs (inst a).circuit (posRepBits ((inst a).dim + 2) (u a)) <;> rfl
    rw [heq]
    fun_prop
  have hbin := computableInPolyTime_binaryValue_comp htail
  have hraw : ComputableInPolyTime
      (fun a => 1 + binaryValue (evalCircuitOutputs (inst a).circuit
        (posRepBits ((inst a).dim + 2) (u a))).tail % ((inst a).dim + 1)) enc encNat :=
    ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.binary_mod' hbin
        (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)))
  exact ComputableInPolyTime.binary_min_unary' (by fun_prop) hraw

@[local fun_prop]
private theorem labelSignBits_polyTime {inst : α → OctahedralTuckerInstance} {u : α → List Bool}
    (hinst : ComputableInPolyTime inst enc encOctahedralTucker)
    (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun a => labelSignBits (inst a) (u a)) enc encBool := by
  unfold labelSignBits
  have heval : ComputableInPolyTime
      (fun a => evalCircuitOutputs (inst a).circuit
        (posRepBits ((inst a).dim + 2) (u a))) enc encBits :=
    computableInPolyTime_evalCircuitOutputs (encOctahedralTucker_circuit_polyTime hinst)
      (posRepBits_polyTime (by fun_prop) hu)
  have hhead : ComputableInPolyTime
      (fun a => (evalCircuitOutputs (inst a).circuit
        (posRepBits ((inst a).dim + 2) (u a))).headD true) enc encBool := by
    have heq : (fun a => (evalCircuitOutputs (inst a).circuit
        (posRepBits ((inst a).dim + 2) (u a))).headD true) =
        (fun a => (evalCircuitOutputs (inst a).circuit
          (posRepBits ((inst a).dim + 2) (u a))).getD 0 true) := by
      funext a
      cases evalCircuitOutputs (inst a).circuit (posRepBits ((inst a).dim + 2) (u a)) <;> rfl
    rw [heq]
    fun_prop
  fun_prop

@[local fun_prop]
private theorem flagK_polyTime {n : α → ℕ} {w : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => flagK (n a) (w a)) enc encNat := by
  unfold flagK
  exact ComputableInPolyTime.ite (by fun_prop)
    (computableInPolyTime_binaryValue_comp (by fun_prop)) (ComputableInPolyTime.const 1)

@[local fun_prop]
private theorem flagPerm_polyTime {n : α → ℕ} {w : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => flagPerm (n a) (w a)) enc (encList encNat) := by
  unfold flagPerm
  have hmap : ComputableInPolyTime
      (fun a => (List.range (n a)).map fun i =>
        binaryValue (((w a).drop (1 + chunkBits (n a) + i * chunkBits (n a))).take
          (chunkBits (n a)))) enc (encList encNat) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hn)
      (computableInPolyTime_binaryValue_comp (by fun_prop))
  exact ComputableInPolyTime.ite (by fun_prop) hmap
    (ComputableInPolyTime.replicate hn (ComputableInPolyTime.const 0))

@[local fun_prop]
private theorem flagSigns_polyTime {n : α → ℕ} {w : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => flagSigns (n a) (w a)) enc encBits := by
  polytime [flagSigns]

@[local fun_prop]
private theorem encodeFlagLists_polyTime {n k : α → ℕ} {ps : α → List ℕ} {sgs : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hps : ComputableInPolyTime ps enc (encList encNat))
    (hsgs : ComputableInPolyTime sgs enc encBits) :
    ComputableInPolyTime (fun a => encodeFlagLists (n a) (k a) (ps a) (sgs a)) enc encBits := by
  have hchunks : ComputableInPolyTime
      (fun a => (List.range (n a)).flatMap fun i =>
        binaryWord (chunkBits (n a)) ((ps a).getD i 0)) enc encBits :=
    ComputableInPolyTime.flatMapToBitsWithInput (by fun_prop)
      (binaryWord_polyTime (by fun_prop) (by fun_prop))
  unfold encodeFlagLists
  exact ComputableInPolyTime.ite (by fun_prop) (by fun_prop) (by fun_prop)

@[local fun_prop]
private theorem flagVecBits_polyTime {n k r : α → ℕ} {ps : α → List ℕ} {sgs : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary)
    (hps : ComputableInPolyTime ps enc (encList encNat))
    (hsgs : ComputableInPolyTime sgs enc encBits) :
    ComputableInPolyTime (fun a => flagVecBits (n a) (k a) (r a) (ps a) (sgs a))
      enc encBits := by
  unfold flagVecBits
  refine ComputableInPolyTime.flatMapToBitsWithInput (by fun_prop) ?_
  have := ComputableInPolyTime.anyWithInput
    (test := fun (p : α × ℕ) (q : ℕ) => decide ((ps p.1).getD q 0 = p.2))
    (by fun_prop : ComputableInPolyTime (fun p : α × ℕ => List.range (r p.1 + 1))
      (encProd enc encUnary) (encList encUnary)) (by fun_prop)
  exact ComputableInPolyTime.ite (by fun_prop) (by fun_prop) (by fun_prop)

@[local fun_prop]
private theorem flagMags_polyTime {inst : α → OctahedralTuckerInstance} {n k : α → ℕ}
    {ps : α → List ℕ} {sgs : α → List Bool}
    (hinst : ComputableInPolyTime inst enc encOctahedralTucker)
    (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hps : ComputableInPolyTime ps enc (encList encNat))
    (hsgs : ComputableInPolyTime sgs enc encBits) :
    ComputableInPolyTime (fun a => flagMags (inst a) (n a) (k a) (ps a) (sgs a))
      enc (encList encUnary) := by
  polytime [flagMags]

@[local fun_prop]
private theorem flagLabSigns_polyTime {inst : α → OctahedralTuckerInstance} {n k : α → ℕ}
    {ps : α → List ℕ} {sgs : α → List Bool}
    (hinst : ComputableInPolyTime inst enc encOctahedralTucker)
    (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hps : ComputableInPolyTime ps enc (encList encNat))
    (hsgs : ComputableInPolyTime sgs enc encBits) :
    ComputableInPolyTime (fun a => flagLabSigns (inst a) (n a) (k a) (ps a) (sgs a))
      enc encBits := by
  polytime [flagLabSigns]

@[local fun_prop]
private theorem altSign_polyTime (startPos : Bool) {r : α → ℕ}
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun a => altSign startPos (r a)) enc encBool := by
  have heq : (fun a => altSign startPos (r a)) =
      (fun a => if r a % 2 = 0 then startPos else !startPos) := rfl
  rw [heq]
  fun_prop

@[local fun_prop]
private theorem flagDim_polyTime {n : α → ℕ} {w : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => flagDim (n a) (w a)) enc encUnary := by
  unfold flagDim
  exact ComputableInPolyTime.binary_min_unary' (by fun_prop) (flagK_polyTime hn hw)

@[local fun_prop]
private theorem altSkipRank_polyTime {k skip i : α → ℕ} {mags : α → List ℕ}
    (hk : ComputableInPolyTime k enc encUnary)
    (hmags : ComputableInPolyTime mags enc (encList encUnary))
    (hskip : ComputableInPolyTime skip enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => altSkipRank (k a) (mags a) (skip a) (i a)) enc encUnary := by
  polytime [altSkipRank]

@[local fun_prop]
private theorem isAltSkipping_polyTime (startPos : Bool) {k skip : α → ℕ}
    {mags : α → List ℕ} {sgns : α → List Bool}
    (hk : ComputableInPolyTime k enc encUnary)
    (hmags : ComputableInPolyTime mags enc (encList encUnary))
    (hsgns : ComputableInPolyTime sgns enc encBits)
    (hskip : ComputableInPolyTime skip enc encUnary) :
    ComputableInPolyTime (fun a => isAltSkipping startPos (k a) (mags a) (sgns a) (skip a))
      enc encBool := by
  polytime [isAltSkipping]

@[local fun_prop]
private theorem isValidFlagBits_polyTime {n : α → ℕ} {w : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => isValidFlagBits (n a) (w a)) enc encBool := by
  polytime [isValidFlagBits]

@[local fun_prop]
private theorem swapInList_polyTime {l : α → List ℕ} {r : α → ℕ}
    (hl : ComputableInPolyTime l enc (encList encNat))
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun a => swapInList (l a) (r a)) enc (encList encNat) := by
  polytime [swapInList]

@[local fun_prop]
private theorem flipBitAt_polyTime {sgs : α → List Bool} {pos : α → ℕ}
    (hsgs : ComputableInPolyTime sgs enc encBits)
    (hpos : ComputableInPolyTime pos enc encUnary) :
    ComputableInPolyTime (fun a => flipBitAt (sgs a) (pos a)) enc encBits := by
  polytime [flipBitAt]

@[local fun_prop]
private theorem downPermList_polyTime {n k : α → ℕ} {ps : α → List ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hps : ComputableInPolyTime ps enc (encList encNat)) :
    ComputableInPolyTime (fun a => downPermList (n a) (k a) (ps a)) enc (encList encNat) := by
  polytime [downPermList]

@[local fun_prop]
private theorem downSignList_polyTime {n k : α → ℕ} {sgs : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hsgs : ComputableInPolyTime sgs enc encBits) :
    ComputableInPolyTime (fun a => downSignList (n a) (k a) (sgs a)) enc encBits := by
  polytime [downSignList]

@[local fun_prop]
private theorem upPermList_polyTime {n k : α → ℕ} {ps : α → List ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hps : ComputableInPolyTime ps enc (encList encNat)) :
    ComputableInPolyTime (fun a => upPermList (n a) (k a) (ps a)) enc (encList encNat) := by
  unfold upPermList
  exact ComputableInPolyTime.mapWithInput (by fun_prop)
    (ComputableInPolyTime.ite (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.ite (by fun_prop)
        (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
        (ComputableInPolyTime.const 0)))

@[local fun_prop]
private theorem upSignList_polyTime {n k : α → ℕ} {sgs : α → List Bool} {posAlt : α → Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hsgs : ComputableInPolyTime sgs enc encBits)
    (hpos : ComputableInPolyTime posAlt enc encBool) :
    ComputableInPolyTime (fun a => upSignList (n a) (k a) (sgs a) (posAlt a)) enc encBits := by
  polytime [upSignList]

@[local fun_prop]
private theorem tuckerRidgePort_polyTime {n k r : α → ℕ} {ps : α → List ℕ} {sgs : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hps : ComputableInPolyTime ps enc (encList encNat))
    (hsgs : ComputableInPolyTime sgs enc encBits)
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun a => tuckerRidgePort (n a) (k a) (ps a) (sgs a) (r a))
      enc (encList encBits) := by
  unfold tuckerRidgePort
  refine ComputableInPolyTime.ite (by fun_prop) (by fun_prop)
    (ComputableInPolyTime.ite (by fun_prop)
      (ComputableInPolyTime.ite (by fun_prop) (by fun_prop) (by fun_prop)) ?_)
  have _ : ComputableInPolyTime (fun a => min (n a) ((ps a).getD (k a - 1) 0)) enc encUnary :=
    ComputableInPolyTime.binary_min_unary' hn (by fun_prop)
  fun_prop

@[local fun_prop]
private theorem upPortList_polyTime {inst : α → OctahedralTuckerInstance} {n k : α → ℕ}
    {ps : α → List ℕ} {sgs : α → List Bool}
    (hinst : ComputableInPolyTime inst enc encOctahedralTucker)
    (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hps : ComputableInPolyTime ps enc (encList encNat))
    (hsgs : ComputableInPolyTime sgs enc encBits) :
    ComputableInPolyTime (fun a => upPortList (inst a) (n a) (k a) (ps a) (sgs a))
      enc (encList encBits) := by
  polytime [upPortList]

@[local fun_prop]
private theorem tuckerFlagPortsBits_polyTime :
    ComputableInPolyTime (fun p : OctahedralTuckerInstance × List Bool =>
      tuckerFlagPortsBits p.1 p.2) (encProd encOctahedralTucker encBits) (encList encBits) := by
  polytime [tuckerFlagPortsBits]

@[local fun_prop]
private theorem tuckerCompPairs_polyTime {inst : α → OctahedralTuckerInstance} {n k : α → ℕ}
    {ps : α → List ℕ} {sgs : α → List Bool}
    (hinst : ComputableInPolyTime inst enc encOctahedralTucker)
    (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hps : ComputableInPolyTime ps enc (encList encNat))
    (hsgs : ComputableInPolyTime sgs enc encBits) :
    ComputableInPolyTime (fun a => tuckerCompPairs (inst a) (n a) (k a) (ps a) (sgs a))
      enc (encList (encProd encUnary encUnary)) := by
  polytime [tuckerCompPairs]

theorem computableInPolyTime_tuckerVertexWidth :
    ComputableInPolyTime tuckerVertexWidth encOctahedralTucker encUnary := by
  polytime [tuckerVertexWidth]

theorem computableInPolyTime_tuckerN₁ :
    ComputableInPolyTime tuckerN₁ (encProd encOctahedralTucker encBits) encBits := by
  polytime [tuckerN₁]

theorem computableInPolyTime_tuckerN₂ :
    ComputableInPolyTime tuckerN₂ (encProd encOctahedralTucker encBits) encBits := by
  polytime [tuckerN₂]

theorem computableInPolyTime_tuckerExtractSolution :
    ComputableInPolyTime tuckerExtractSolution (encProd encOctahedralTucker encBits) encBits := by
  polytime [tuckerExtractSolution]

theorem computableInPolyTime_verifyTucker :
    ComputableInPolyTime verifyTucker (encProd encOctahedralTucker encBits) encBool := by
  polytime [verifyTucker]

end PolyTime

end Cslib.Complexity.OctahedralTucker
