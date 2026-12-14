/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.IntThreshold
public import CslibFrontier.Computability.Circuit.Boolean.Threshold
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Hofmeister.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Hofmeister.SinglePrime
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Encoding.DepthPolyTime
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Executable DAG-shared depth-`d` Hofmeister compiler (`THR^d → MAJ^{d+1}`)

Formalizes the executable polynomial-time (`Turing.MultiTapeTM.ComputableInPolyTime`) single-prime
DAG-shared Hofmeister weight-reduction compiler from binary-encoded depth-`d` integer-weight
threshold circuits (`Circuit IntThreshold.signature n 1`) to unweighted depth-`(d + 1)` threshold
circuits (`Circuit Threshold.signature n 1`) and majority circuits
(`Circuit Unbounded.extSignature n 1`):

* Each source gate at raw depth `ℓ ∈ {1, …, d}` is compiled once per DAG node into a precision-`t_ℓ`
  dual-pair bundle of unweighted `Threshold` gates (`hofEmitGateBundle`), with skip-wire exact
  collapse pairs (`collapseBlocks`) materialized one layer later so every fan-in wire of a layer-`ℓ`
  gate comes either from an exact pair (depth `≤ ℓ - 2`) or a precision-`t_{ℓ - 1}` bundle
  (depth `ℓ - 1`), handled via `signed_perturbation_threshold_iff`.
* For circuits of depth `≤ d`, `compileIntThrDepth d` preserves exact Boolean evaluation
  (`eval_compileIntThrDepth`), achieves `thresholdCost`-depth `≤ d + 1`
  (`thresholdDepth_compileIntThrDepth_le`) and raw depth `≤ d + 2` (`depth_compileIntThrDepth_le`),
  satisfies the `O(d)`-degree gate-count and wire-count bounds `hofDagSizeBound` and
  `hofDagWireBound` (`size_compileIntThrDepth_le`, `totalFanIn_compileIntThrDepth_le`), and runs
  in native `MultiTapeTM` polynomial time (`computableInPolyTime_compileIntThrDepth`).
* Composing with `thresholdToMajoritySigma` yields `compileIntThrDepthMajority d` targeting
  `Unbounded.extSignature` (`majority`) with `majorityCost`-depth `≤ d + 1`, raw depth
  `≤ 2 * (d + 2)`, and polynomial-time computability.

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.compileIntThrDepth`: executable DAG-shared depth-`d`
  Hofmeister compiler targeting unweighted `Threshold.signature`.
* `Cslib.Circuits.Boolean.WeightedThreshold.compileIntThrDepthMajority`: composed compiler
  targeting `Unbounded.extSignature` (`majority`).

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.eval_compileIntThrDepth`,
  `Cslib.Circuits.Boolean.WeightedThreshold.thresholdDepth_compileIntThrDepth_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.depth_compileIntThrDepth_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.size_compileIntThrDepth_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.totalFanIn_compileIntThrDepth_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.computableInPolyTime_compileIntThrDepth`.
* `Cslib.Circuits.Boolean.WeightedThreshold.eval_compileIntThrDepthMajority`,
  `Cslib.Circuits.Boolean.WeightedThreshold.majorityDepth_compileIntThrDepthMajority_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.depth_compileIntThrDepthMajority_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.computableInPolyTime_compileIntThrDepthMajority`.

## References

* [T. Hofmeister, *A Note on the Simulation of Exponential Threshold Weights*, COCOON 1996,
  LNCS 1090, pp. 136–141][Hofmeister1996]
* [M. Goldmann, J. Håstad, A. Razborov, *Majority Gates vs. General Weighted Threshold Gates*,
  Computational Complexity 2(4), 1992, pp. 277–300][GoldmannHastadRazborov1992]
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset Turing.MultiTapeTM

/-! ### 1. Executable DAG-shared layer compiler definitions -/

/-- Maximum bit-width across a raw `IntThreshold` gate list. -/
private def hofRawMaxBitWidth (gates : List (IntThreshold.Op × List ℕ)) : ℕ :=
  gates.foldl (fun acc g => max acc (intThresholdBitWidth g.fst)) 0

/-- Maximum arity across a raw `IntThreshold` gate list. -/
private def hofRawMaxFanIn (gates : List (IntThreshold.Op × List ℕ)) : ℕ :=
  gates.foldl (fun acc g => max acc g.fst.arity) 0

/-- Maximum collision bound `hofCollisionBound g.arity B` across a raw gate list. -/
private def hofRawMaxCollision (B : ℕ) (gates : List (IntThreshold.Op × List ℕ)) : ℕ :=
  gates.foldl (fun acc g => max acc (hofCollisionBound g.fst.arity B)) 0

/-- Prefix sums starting at `start` of a list of block lengths. -/
private def hofPrefixSums (start : ℕ) : List ℕ → List ℕ
  | [] => []
  | sz :: rest => start :: hofPrefixSums (start + sz) rest

/-- Wire-list chunk emitted by `hofEmitSignedGate` for a single `(wire, weight)` pair. -/
private def hofSignedWireChunk (ℓ tPrev : ℕ) (depthTab : List ℕ)
    (exactTab bundleTab : List (ℕ × ℕ)) (p : ℕ × ℤ) : List ℕ :=
  let u := p.fst
  let α := p.snd
  if 2 ≤ ℓ ∧ depthTab.getD u 0 = ℓ - 1 then
    let b := bundleTab.getD u (0, 0)
    let lane :=
      if 0 ≤ α then (List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx
      else (List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx + 1
    (List.replicate α.natAbs lane).flatten
  else
    let ex := exactTab.getD u (0, 0)
    let w : ℤ := (tPrev : ℤ) * α
    if 0 ≤ w then List.replicate w.natAbs ex.fst else List.replicate w.natAbs ex.snd

/-- Threshold adjustment term contributed by a single `(wire, weight)` pair in
`hofEmitSignedGate`. -/
private def hofSignedAdj (ℓ tPrev : ℕ) (depthTab : List ℕ) (bundleTab : List (ℕ × ℕ))
    (p : ℕ × ℤ) : ℤ :=
  let u := p.fst
  let α := p.snd
  if 2 ≤ ℓ ∧ depthTab.getD u 0 = ℓ - 1 then
    ((α.natAbs * (bundleTab.getD u (0, 0)).snd : ℕ) : ℤ)
  else
    let w : ℤ := (tPrev : ℤ) * α
    if 0 ≤ w then 0 else (w.natAbs : ℤ)

/-- Emit a single unweighted `.threshold` gate implementing `∑ i, α_i * y_{ws[i]} ≥ θ` at layer
`ℓ ≥ 1`, reading exact literal pairs from `exactTab` for depth `≤ ℓ - 2` and precision-`tPrev`
bundles from `bundleTab` for depth `ℓ - 1`. -/
private def hofEmitSignedGate (ℓ tPrev errMargin : ℕ) (depthTab : List ℕ)
    (exactTab bundleTab : List (ℕ × ℕ)) (ws : List ℕ) (weights : List ℤ) (θ : ℤ) :
    Threshold.Op × List ℕ :=
  let pairs := ws.zip weights
  let allWires := pairs.flatMap (hofSignedWireChunk ℓ tPrev depthTab exactTab bundleTab)
  let adj := (pairs.map (hofSignedAdj ℓ tPrev depthTab bundleTab)).sum
  let M := allWires.length
  let rhs : ℤ := (tPrev : ℤ) * θ - (errMargin : ℤ) + adj
  let cutoff : ℕ := if rhs ≤ 0 then 0 else if (M : ℤ) < rhs then M + 1 else rhs.toNat
  (.threshold M cutoff, allWires)

/-- Quad of dual-pair unweighted `.threshold` gates emitted for a single `(p, j, idx, q)` block. -/
private def hofQuadGates (ℓ tPrev errMargin : ℕ) (depthTab : List ℕ)
    (exactTab bundleTab : List (ℕ × ℕ)) (op : IntThreshold.Op) (ws : List ℕ)
    (p j idx q : ℕ) : List (Threshold.Op × List ℕ) :=
  let k := op.arity
  let r0 : ℕ := (hofMixedCoeff k (hofCoeff0 k op.bias) j % (p : ℤ)).toNat
  let posW : List ℤ := (List.ofFn fun i => hofCoeffW k (op.weight i)).map fun c =>
    ((hofMixedCoeff k c j % (p : ℤ)).toNat : ℤ)
  let negW : List ℤ := posW.map (-·)
  let θPos : ℤ := ((q * p + hofIntervalLo k (idx + 1) : ℕ) : ℤ) - (r0 : ℤ)
  let θNeg : ℤ := (r0 : ℤ) - ((q * p + hofIntervalHi k (idx + 1) : ℕ) : ℤ)
  [hofEmitSignedGate ℓ tPrev errMargin depthTab exactTab bundleTab ws posW θPos,
   hofEmitSignedGate ℓ tPrev errMargin depthTab exactTab bundleTab ws negW (1 - θPos),
   hofEmitSignedGate ℓ tPrev errMargin depthTab exactTab bundleTab ws negW θNeg,
   hofEmitSignedGate ℓ tPrev errMargin depthTab exactTab bundleTab ws posW (1 - θNeg)]

/-- Pair of atomic signed-weight gates corresponding to `hofQuadGates` at `(p, j, idx, q)`. -/
private def hofAtomicPair (op : IntThreshold.Op) (p j idx q : ℕ) :
    List (HofAtomicGate op.arity) :=
  let k := op.arity
  let r0 : ℕ := (hofMixedCoeff k (hofCoeff0 k op.bias) j % (p : ℤ)).toNat
  let rw : Fin k → ℕ := fun i =>
    (hofMixedCoeff k (hofCoeffW k (op.weight i)) j % (p : ℤ)).toNat
  [⟨fun i => (rw i : ℤ), Int.ofNat (q * p + hofIntervalLo k (idx + 1)) - Int.ofNat r0⟩,
   ⟨fun i => -((rw i : ℤ)), Int.ofNat r0 - Int.ofNat (q * p + hofIntervalHi k (idx + 1))⟩]

/-- Emit the `4 * t * J * (k + 1) ^ 2` dual-pair unweighted `.threshold` gates for a single
`IntThreshold` gate at layer `ℓ`. -/
private def hofEmitGateBundle (ℓ B t tPrev errMargin : ℕ) (depthTab : List ℕ)
    (exactTab bundleTab : List (ℕ × ℕ)) (op : IntThreshold.Op) (ws : List ℕ) :
    List (Threshold.Op × List ℕ) :=
  let k := op.arity
  let J := hofShiftCount k B
  let P := hofPrimePool k t
  let c0 := hofCoeff0 k op.bias
  let cw := List.ofFn fun i => hofCoeffW k (op.weight i)
  P.flatMap fun (p : ℕ) =>
    (List.range J).flatMap fun (j : ℕ) =>
      let r0 : ℕ := (hofMixedCoeff k c0 j % (p : ℤ)).toNat
      let posW : List ℤ := cw.map fun c => ((hofMixedCoeff k c j % (p : ℤ)).toNat : ℤ)
      let negW : List ℤ := posW.map fun r => -r
      (List.range (k + 1)).flatMap fun (idx : ℕ) =>
        let lo : ℕ := hofIntervalLo k (idx + 1)
        let hi : ℕ := hofIntervalHi k (idx + 1)
        (List.range (k + 1)).flatMap fun (q : ℕ) =>
          let θPos : ℤ := ((q * p + lo : ℕ) : ℤ) - (r0 : ℤ)
          let θNeg : ℤ := (r0 : ℤ) - ((q * p + hi : ℕ) : ℤ)
          [hofEmitSignedGate ℓ tPrev errMargin depthTab exactTab bundleTab ws posW θPos,
           hofEmitSignedGate ℓ tPrev errMargin depthTab exactTab bundleTab ws negW (1 - θPos),
           hofEmitSignedGate ℓ tPrev errMargin depthTab exactTab bundleTab ws negW θNeg,
           hofEmitSignedGate ℓ tPrev errMargin depthTab exactTab bundleTab ws posW (1 - θNeg)]

/-- Mutable layer-by-layer compilation state across layers `0, 1, …, d`. -/
private structure HofLayerState where
  /-- Accumulated unweighted `Threshold` gates emitted so far. -/
  accGates : List (Threshold.Op × List ℕ)
  /-- Exact `(posWire, negWire)` literal pair for each original wire `u < n + s`. -/
  exactTab : List (ℕ × ℕ)
  /-- Layer-`ℓ` bundle descriptor `(baseWire, offset)` for each original wire `u < n + s`. -/
  bundleTab : List (ℕ × ℕ)

/-- Emit one parallel threshold layer `ℓ` (`1 ≤ ℓ ≤ d`): skip-wire exact collapse pairs for
depth-`(ℓ - 1)` gates (when `2 ≤ ℓ`) together with precision-`tCur` Hofmeister bundles for all
depth-`ℓ` gates. -/
private def hofEmitLayer (n B E ℓ tCur tPrev errMargin : ℕ)
    (gates : List (IntThreshold.Op × List ℕ)) (depthTab : List ℕ)
    (st : HofLayerState) : HofLayerState :=
  let s := gates.length
  let startCollapse := n + st.accGates.length
  let collapseBlocks : List (List (Threshold.Op × List ℕ)) :=
    (List.range s).map fun g =>
      let u := n + g
      if 2 ≤ ℓ ∧ depthTab.getD u 0 = ℓ - 1 then
        let b := st.bundleTab.getD u (0, 0)
        [(.threshold (2 * b.snd) (b.snd + E + 1),
          (List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx),
         (.threshold (2 * b.snd) (b.snd - E),
          (List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx + 1)]
      else []
  let collapseBases := hofPrefixSums startCollapse (collapseBlocks.map List.length)
  let collapseFlat := collapseBlocks.flatten
  let exactGatesPart : List (ℕ × ℕ) :=
    (List.range s).map fun g =>
      let u := n + g
      if 2 ≤ ℓ ∧ depthTab.getD u 0 = ℓ - 1 then
        let b := collapseBases.getD g 0
        (b, b + 1)
      else st.exactTab.getD u (0, 0)
  let exactTab' := st.exactTab.take n ++ exactGatesPart
  let startBundle := startCollapse + collapseFlat.length
  let bundleBlocks : List (List (Threshold.Op × List ℕ)) :=
    gates.zipIdx.map fun ((op, ws), g) =>
      if depthTab.getD (n + g) 0 = ℓ then
        hofEmitGateBundle ℓ B tCur tPrev errMargin depthTab st.exactTab st.bundleTab op ws
      else []
  let bundleBases := hofPrefixSums startBundle (bundleBlocks.map List.length)
  let bundleFlat := bundleBlocks.flatten
  let bundleGatesPart : List (ℕ × ℕ) :=
    gates.zipIdx.map fun ((op, _), g) =>
      if depthTab.getD (n + g) 0 = ℓ then
        (bundleBases.getD g 0, tCur * hofShiftCount op.arity B * (op.arity + 1) ^ 2)
      else (0, 0)
  let bundleTab' := List.replicate n (0, 0) ++ bundleGatesPart
  ⟨st.accGates ++ collapseFlat ++ bundleFlat, exactTab', bundleTab'⟩

/-- Emit layers `1, 2, …, m` of a depth-`d` compilation (`m ≤ d`). -/
private def hofEmitLayers (d n K B E : ℕ) (gates : List (IntThreshold.Op × List ℕ))
    (depthTab : List ℕ) : ℕ → HofLayerState
  | 0 =>
    ⟨(List.range n).map fun i => (.not, [i]),
     (List.range n).map (fun i => (i, n + i)) ++ List.replicate gates.length (0, 0),
     List.replicate (n + gates.length) (0, 0)⟩
  | m + 1 =>
    let prev := hofEmitLayers d n K B E gates depthTab m
    let ℓ := m + 1
    let tCur := hofLayerPrecision K E (d - ℓ)
    let tPrev := if ℓ = 1 then 1 else hofLayerPrecision K E (d - m)
    let errMargin := if ℓ = 1 then 0 else hofLayerWeightCap K E (d - ℓ) * E
    hofEmitLayer n B E ℓ tCur tPrev errMargin gates depthTab prev

/-- Raw circuit code emitted by the DAG-shared depth-`d` Hofmeister compiler. Falls back to the
1-gate constant `false` circuit `[(.threshold 0 1, [])]` on depth `> d`. -/
private def compileIntThrCode (d n : ℕ) (gates : List (IntThreshold.Op × List ℕ)) (outs : List ℕ) :
    List (Threshold.Op × List ℕ) × List ℕ :=
  let depthTab := Circuit.rawDepthTable (σ := IntThreshold.signature) n gates
  let outWire := outs.getD 0 0
  let outDepth := depthTab.getD outWire 0
  if d < outDepth then
    ([(.threshold 0 1, [])], [n])
  else if outDepth = 0 then
    if outWire < n then ([], [outWire]) else ([(.threshold 0 1, [])], [n])
  else
    let B := hofRawMaxBitWidth gates
    let K := hofRawMaxFanIn gates
    let E := hofRawMaxCollision B gates
    let st := hofEmitLayers d n K B E gates depthTab d
    if outDepth = d then
      let b := st.bundleTab.getD outWire (0, 0)
      let posWires := (List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx
      (st.accGates ++ [(.threshold (2 * b.snd) (b.snd + E + 1), posWires)],
        [n + st.accGates.length])
    else
      (st.accGates, [(st.exactTab.getD outWire (0, 0)).fst])

/-! ### 2. Metadata, prefix-sum, and signed-gate/bundle correctness helpers -/

private theorem hofRawMaxBitWidth_eq {n m : ℕ} (c : Circuit IntThreshold.signature n m) :
    hofRawMaxBitWidth c.code.1 = intThresholdMaxBitWidth c := by
  unfold hofRawMaxBitWidth intThresholdMaxBitWidth
  rw [← List.foldl_map]
  change ((c.program.code.map fun g => intThresholdBitWidth g.1).foldl max 0) = _
  rw [Program.code_eq_ofFn_lines, List.map_ofFn]; rfl

private theorem hofRawMaxFanIn_eq {n m : ℕ} (c : Circuit IntThreshold.signature n m) :
    hofRawMaxFanIn c.code.1 = intThresholdMaxFanIn c := by
  unfold hofRawMaxFanIn intThresholdMaxFanIn
  rw [← List.foldl_map]
  change ((c.program.code.map fun g => g.1.arity).foldl max 0) = _
  rw [Program.code_eq_ofFn_lines, List.map_ofFn]; rfl

private theorem intThresholdBitWidth_le_hofRawMaxBitWidth
    {gates : List (IntThreshold.Op × List ℕ)} {g : IntThreshold.Op × List ℕ} (hg : g ∈ gates) :
    intThresholdBitWidth g.1 ≤ hofRawMaxBitWidth gates := by
  unfold hofRawMaxBitWidth; rw [← List.foldl_map]
  exact List.mem_le_foldl_max (List.mem_map_of_mem (f := fun g => intThresholdBitWidth g.1) hg)

private theorem arity_le_hofRawMaxFanIn
    {gates : List (IntThreshold.Op × List ℕ)} {g : IntThreshold.Op × List ℕ} (hg : g ∈ gates) :
    g.1.arity ≤ hofRawMaxFanIn gates := by
  unfold hofRawMaxFanIn; rw [← List.foldl_map]
  exact List.mem_le_foldl_max (List.mem_map_of_mem (f := fun g => g.1.arity) hg)

private theorem hofCollisionBound_le_hofRawMaxCollision (B : ℕ)
    {gates : List (IntThreshold.Op × List ℕ)} {op : IntThreshold.Op} {ws : List ℕ}
    (hg : (op, ws) ∈ gates) :
    hofCollisionBound op.arity B ≤ hofRawMaxCollision B gates := by
  unfold hofRawMaxCollision
  rw [← List.foldl_map]
  have hmem : hofCollisionBound op.arity B ∈
      gates.map (fun g => hofCollisionBound g.1.arity B) :=
    List.mem_map.mpr ⟨(op, ws), hg, rfl⟩
  exact List.mem_le_foldl_max hmem

private theorem hofRawMaxCollision_le_cap (B : ℕ) (gates : List (IntThreshold.Op × List ℕ)) :
    hofRawMaxCollision B gates ≤ hofCollisionCap (hofRawMaxFanIn gates) B := by
  unfold hofRawMaxCollision; rw [← List.foldl_map]
  refine List.foldl_max_le (Nat.zero_le _) fun x hx => ?_
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
  exact hofCollisionBound_le_cap (arity_le_hofRawMaxFanIn hg)

private theorem hofPrimeFloor_mono {a b : ℕ} (h : a ≤ b) : hofPrimeFloor a ≤ hofPrimeFloor b :=
  Nat.mul_le_mul (by omega) (by omega)

private theorem hofShiftCount_mono {a b B : ℕ} (h : a ≤ b) :
    hofShiftCount a B ≤ hofShiftCount b B := by
  unfold hofShiftCount
  have := Nat.log_mono_right (b := 2) (show 3 * a + 6 ≤ 3 * b + 6 by omega)
  omega

private theorem hofLayerPrecision_ge (K E r : ℕ) : E + 1 ≤ hofLayerPrecision K E r := by
  cases r <;> [exact le_rfl; exact le_max_left _ _]

private theorem hofLayerPrecision_step_ge (K E r : ℕ) :
    2 * hofLayerWeightCap K E r * E + 1 ≤ hofLayerPrecision K E (r + 1) :=
  le_max_right _ _

private theorem hofLayerPrecision_mono_step (K E r : ℕ) :
    hofLayerPrecision K E r ≤ hofLayerPrecision K E (r + 1) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · induction r <;> simp [hofLayerPrecision]
  · rcases Nat.eq_zero_or_pos E with rfl | hE
    · induction r <;> simp [hofLayerPrecision]
    · set t := hofLayerPrecision K E r
      have hch : t ≤ Nat.chebyshevPrimeBound (hofPrimeFloor K + t) := by
        unfold Nat.chebyshevPrimeBound
        have := Nat.le_mul_of_pos_right (hofPrimeFloor K + t + 1)
          (by omega : 1 ≤ 2 * Nat.log 2 (hofPrimeFloor K + t + 1) + 4)
        omega
      have htE : t ≤ K * Nat.chebyshevPrimeBound (hofPrimeFloor K + t) * E :=
        (hch.trans (Nat.le_mul_of_pos_left _ hK)).trans (Nat.le_mul_of_pos_right _ hE)
      exact (by linarith :
        t ≤ 2 * (K * Nat.chebyshevPrimeBound (hofPrimeFloor K + t)) * E + 1).trans
        (le_max_right _ _)

private theorem hofLayerPrecision_mono {K E r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    hofLayerPrecision K E r₁ ≤ hofLayerPrecision K E r₂ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  induction m with
  | zero => simp
  | succ m ih => exact (ih (Nat.le_add_right r₁ m)).trans (hofLayerPrecision_mono_step K E (r₁ + m))

private theorem length_hofPrefixSums (start : ℕ) (ls : List ℕ) :
    (hofPrefixSums start ls).length = ls.length := by
  induction ls generalizing start with
  | nil => rfl
  | cons sz rest ih => simp only [hofPrefixSums, List.length_cons, ih]

private theorem getD_hofPrefixSums (start : ℕ) (ls : List ℕ) {i : ℕ} (hi : i < ls.length) :
    (hofPrefixSums start ls).getD i 0 = start + (ls.take i).sum := by
  induction ls generalizing start i with
  | nil => simp at hi
  | cons sz rest ih =>
    cases i with
    | zero => simp [hofPrefixSums]
    | succ j =>
      simp only [hofPrefixSums, List.getD_cons_succ, List.take_succ_cons, List.sum_cons]
      rw [ih (start + sz) (by simpa using hi)]; omega

private theorem prefixSum_add_length_le_flatten {α : Type*} (blocks : List (List α))
    {g : ℕ} (hg : g < blocks.length) :
    ((blocks.map List.length).take g).sum + blocks[g].length ≤ blocks.flatten.length := by
  have hsub := List.Sublist.sum_le_sum
    (List.take_sublist (g + 1) (blocks.map List.length)) (fun _ _ => Nat.zero_le _)
  rw [List.take_succ_eq_append_getElem (by simpa using hg), List.sum_append,
    List.sum_singleton, List.getElem_map] at hsub
  simpa [List.length_flatten] using hsub

private theorem mem_hofPosLane_lt {base off bound w : ℕ}
    (hbound : base + 4 * off ≤ bound)
    (hw : w ∈ (List.range (2 * off)).map fun idx => base + 2 * idx) :
    w < bound := by
  obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hw
  have := List.mem_range.mp hidx
  omega

private theorem getElem?_flatten_block {α : Type*} (blocks : List (List α))
    {i r : ℕ} (hi : i < blocks.length) (hr : r < blocks[i].length) :
    blocks.flatten[((blocks.map List.length).take i).sum + r]? = some blocks[i][r] := by
  induction blocks generalizing i with
  | nil => simp at hi
  | cons blk rest ih =>
    cases i with
    | zero =>
      simp only [List.flatten_cons, List.map_cons, List.take_zero, List.sum_nil, zero_add,
        List.getElem_cons_zero] at hr ⊢
      rw [List.getElem?_append_left hr, List.getElem?_eq_getElem hr]
    | succ j =>
      simp only [List.flatten_cons, List.map_cons, List.take_succ_cons, List.sum_cons,
        List.getElem_cons_succ] at hr ⊢
      rw [Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact ih (by simpa using hi) hr

private theorem eval_threshold_rawGate (ev : List Bool) (ws : List ℕ) (cutoff : ℕ) :
    Threshold.interpretation (.threshold ws.length cutoff)
      (fun a => ws[a.val]?.elim false (ev.getD · false)) =
      decide (cutoff ≤ (ws.map fun w => (ev.getD w false).toNat).sum) := by
  simp only [Threshold.interpretation_threshold, threshold_apply, BitString.weight_eq_sum_toNat]
  congr 2; rw [← List.sum_ofFn]; congr 1
  exact List.ext_getElem (by simp) fun i _ h₂ => by
    have hi : i < ws.length := by simpa using h₂
    simp

private theorem eval_threshold_rangeMap (ev : List Bool) (f : ℕ → ℕ) (m cutoff : ℕ) :
    Threshold.interpretation (.threshold m cutoff)
      (fun a => ((List.range m).map f)[a.val]?.elim false (ev.getD · false)) =
      decide (cutoff ≤ ((List.range m).map fun idx => (ev.getD (f idx) false).toNat).sum) := by
  have h := eval_threshold_rawGate ev ((List.range m).map f) cutoff
  rw [show ((List.range m).map f).length = m by simp] at h
  simpa only [List.map_map, Function.comp_def] using h

private theorem decide_cutoff_eq (M : ℕ) (rhs : ℤ) {s : ℕ} (hs : s ≤ M) :
    decide ((if rhs ≤ 0 then 0 else if (M : ℤ) < rhs then M + 1 else rhs.toNat) ≤ s) =
      decide (rhs ≤ (s : ℤ)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  split_ifs with h1 h2
  · simp only [Nat.zero_le, true_iff]; omega
  · constructor <;> intro h <;> omega
  · have : (rhs.toNat : ℤ) = rhs := Int.toNat_of_nonneg (by omega); omega

private theorem sum_map_toNat_le_length (ev : List Bool) (ws : List ℕ) :
    (ws.map fun w => (ev.getD w false).toNat).sum ≤ ws.length := by
  induction ws with
  | nil => simp
  | cons w rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    cases ev.getD w false <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem sum_map_toNat_neg_pair (ev : List Bool) (base off : ℕ)
    (hneg : ∀ idx < 2 * off, ev.getD (base + 2 * idx + 1) false = !ev.getD (base + 2 * idx) false) :
    (((List.range (2 * off)).map fun idx => base + 2 * idx + 1).map fun w =>
        (ev.getD w false).toNat).sum +
      (((List.range (2 * off)).map fun idx => base + 2 * idx).map fun w =>
        (ev.getD w false).toNat).sum = 2 * off := by
  suffices ∀ m,
      (∀ idx < m, ev.getD (base + 2 * idx + 1) false = !ev.getD (base + 2 * idx) false) →
      (((List.range m).map fun idx => base + 2 * idx + 1).map fun w =>
          (ev.getD w false).toNat).sum +
        (((List.range m).map fun idx => base + 2 * idx).map fun w =>
          (ev.getD w false).toNat).sum = m
    from this (2 * off) hneg
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, hm m (Nat.lt_succ_self m)]
    have hih := ih fun idx hidx => hm idx (hidx.trans (Nat.lt_succ_self m))
    cases ev.getD (base + 2 * m) false <;>
      simp only [Bool.not_false, Bool.not_true, Bool.toNat_false, Bool.toNat_true] at hih ⊢ <;>
      omega

private theorem totalFanIn_eq_sum_code {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    c.totalFanIn = (c.code.1.map fun g => σ.Arity g.1).sum := by
  unfold Circuit.totalFanIn; rw [Program.cost_eq_sum]
  change (∑ i : Fin c.size, σ.Arity (c.program.lines i).op) =
    (c.program.code.map fun g => σ.Arity g.1).sum
  rw [Program.code_eq_ofFn_lines, List.map_ofFn, List.sum_ofFn]; rfl

private theorem length_hofEmitGateBundle (ℓ B tCur tPrev errMargin : ℕ) (depthTab : List ℕ)
    (exactTab bundleTab : List (ℕ × ℕ)) (op : IntThreshold.Op) (ws : List ℕ) :
    (hofEmitGateBundle ℓ B tCur tPrev errMargin depthTab exactTab bundleTab op ws).length =
      4 * (tCur * hofShiftCount op.arity B * (op.arity + 1) ^ 2) := by
  unfold hofEmitGateBundle
  simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
    List.sum_replicate, smul_eq_mul, List.length_range, length_hofPrimePool]
  ring

private theorem hofEmitSignedGate_wf_and_fanIn {n s K B ℓ tPrev errMargin accLen pMax : ℕ}
    {depthTab : List ℕ} {exactTab bundleTab : List (ℕ × ℕ)}
    {ws : List ℕ} {weights : List ℤ} {θ : ℤ}
    (hws_len : ws.length = weights.length)
    (hws_lt : ∀ u ∈ ws, u < n + s) (hws_depth : ∀ u ∈ ws, depthTab.getD u 0 < ℓ)
    (hexact : ∀ u < n + s, depthTab.getD u 0 = 0 ∨
        (1 ≤ depthTab.getD u 0 ∧ depthTab.getD u 0 + 1 ≤ ℓ - 1) →
      (exactTab.getD u (0, 0)).fst < n + accLen ∧ (exactTab.getD u (0, 0)).snd < n + accLen)
    (hbundle : ∀ u < n + s, 2 ≤ ℓ → depthTab.getD u 0 = ℓ - 1 →
      (bundleTab.getD u (0, 0)).fst + 4 * (bundleTab.getD u (0, 0)).snd ≤ n + accLen ∧
      (bundleTab.getD u (0, 0)).snd ≤ tPrev * hofShiftCount K B * (K + 1) ^ 2)
    (hpMax : ∀ α ∈ weights, α.natAbs ≤ pMax) :
    let g := hofEmitSignedGate ℓ tPrev errMargin depthTab exactTab bundleTab ws weights θ
    g.2.length = Threshold.signature.Arity g.1 ∧ (∀ w ∈ g.2, w < n + accLen) ∧
    Threshold.thresholdCost g.1 = 1 ∧
    g.2.length ≤ ws.length * pMax * max tPrev (2 * tPrev * hofShiftCount K B * (K + 1) ^ 2) := by
  dsimp only [hofEmitSignedGate]
  refine ⟨rfl, ?_, rfl, ?_⟩
  · intro w hw
    obtain ⟨p, hp, hw'⟩ := List.mem_flatMap.mp hw
    by_cases hbun : 2 ≤ ℓ ∧ depthTab.getD p.fst 0 = ℓ - 1
    · simp only [hofSignedWireChunk, hbun, and_self, ↓reduceIte, List.mem_flatten,
        List.mem_replicate] at hw'
      obtain ⟨_, ⟨_, rfl⟩, hwl⟩ := hw'
      have hbu := (hbundle p.fst (hws_lt p.fst (List.of_mem_zip hp).1) hbun.1 hbun.2).1
      split_ifs at hwl
      · exact mem_hofPosLane_lt hbu hwl
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hwl; have := List.mem_range.mp hidx; omega
    · have hex := hexact p.fst (hws_lt p.fst (List.of_mem_zip hp).1)
        (by have := hws_depth p.fst (List.of_mem_zip hp).1; omega)
      simp only [hofSignedWireChunk, hbun, ↓reduceIte] at hw'
      split_ifs at hw' <;> (rw [(List.mem_replicate.mp hw').2]; first | exact hex.1 | exact hex.2)
  · rw [List.length_flatMap]
    refine (List.sum_le_sum
      (g := fun _ => pMax * max tPrev (2 * tPrev * hofShiftCount K B * (K + 1) ^ 2))
      fun p hp => ?_).trans_eq (by simp [hws_len, List.map_const', mul_assoc])
    have hα := hpMax p.snd (List.of_mem_zip hp).2
    dsimp only [hofSignedWireChunk]
    by_cases hbun : 2 ≤ ℓ ∧ depthTab.getD p.fst 0 = ℓ - 1
    · have hbu := (hbundle p.fst (hws_lt p.fst (List.of_mem_zip hp).1) hbun.1 hbun.2).2
      simp only [hbun, and_self, ↓reduceIte]
      split_ifs <;>
      · rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
          List.length_map, List.length_range]
        exact Nat.mul_le_mul hα ((by nlinarith : 2 * (bundleTab.getD p.fst (0, 0)).snd ≤
          2 * tPrev * hofShiftCount K B * (K + 1) ^ 2).trans (le_max_right _ _))
    · simp only [hbun, ↓reduceIte]
      split_ifs <;>
      · rw [List.length_replicate, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
        exact Nat.mul_le_mul hα (le_max_left _ _)

private theorem eval_hofEmitSignedGate {n s E ℓ tPrev errMargin W : ℕ}
    {depthTab : List ℕ} {exactTab bundleTab : List (ℕ × ℕ)}
    {ws : List ℕ} {weights : List ℤ} {θ : ℤ} {ev orig : List Bool}
    (hws_len : ws.length = weights.length)
    (hws_lt : ∀ u ∈ ws, u < n + s) (hws_depth : ∀ u ∈ ws, depthTab.getD u 0 < ℓ)
    (hexact : ∀ u < n + s, depthTab.getD u 0 = 0 ∨
        (1 ≤ depthTab.getD u 0 ∧ depthTab.getD u 0 + 1 ≤ ℓ - 1) →
      ev.getD (exactTab.getD u (0, 0)).fst false = orig.getD u false ∧
      ev.getD (exactTab.getD u (0, 0)).snd false = !orig.getD u false)
    (hbundle : ∀ u < n + s, 2 ≤ ℓ → depthTab.getD u 0 = ℓ - 1 →
      let b := bundleTab.getD u (0, 0)
      (∀ idx < 2 * b.snd, ev.getD (b.fst + 2 * idx + 1) false = !ev.getD (b.fst + 2 * idx) false) ∧
      (let rawSum := ((List.range (2 * b.snd)).map fun idx =>
          (ev.getD (b.fst + 2 * idx) false).toNat).sum
       b.snd + tPrev * (orig.getD u false).toNat ≤ rawSum ∧
       rawSum ≤ b.snd + tPrev * (orig.getD u false).toNat + E))
    (hW_cases : (ℓ = 1 ∧ tPrev = 1 ∧ errMargin = 0) ∨
      (2 ≤ ℓ ∧ errMargin = W * E ∧ 2 * W * E + 1 ≤ tPrev ∧ (weights.map Int.natAbs).sum ≤ W)) :
    let g := hofEmitSignedGate ℓ tPrev errMargin depthTab exactTab bundleTab ws weights θ
    Threshold.interpretation g.1 (fun a => g.2[a.val]?.elim false (ev.getD · false)) =
      decide (θ ≤ ∑ i : Fin ws.length,
        weights.getD i.val 0 * ((orig.getD (ws.getD i.val 0) false).toNat : ℤ)) := by
  dsimp only [hofEmitSignedGate]
  set pairs := ws.zip weights
  set allWires := pairs.flatMap (hofSignedWireChunk ℓ tPrev depthTab exactTab bundleTab)
  rw [eval_threshold_rawGate,
    decide_cutoff_eq allWires.length _ (sum_map_toNat_le_length ev allWires)]
  let sigVal (u : ℕ) : ℤ :=
    if 2 ≤ ℓ ∧ depthTab.getD u 0 = ℓ - 1 then
      let b := bundleTab.getD u (0, 0)
      (((List.range (2 * b.snd)).map fun idx =>
          (ev.getD (b.fst + 2 * idx) false).toNat).sum : ℤ) - (b.snd : ℤ)
    else (tPrev : ℤ) * ((orig.getD u false).toNat : ℤ)
  have hterm_eq (p : ℕ × ℤ) (hp : p ∈ pairs) :
      (((hofSignedWireChunk ℓ tPrev depthTab exactTab bundleTab p).map fun w =>
          (ev.getD w false).toNat).sum : ℤ) -
        hofSignedAdj ℓ tPrev depthTab bundleTab p = p.snd * sigVal p.fst := by
    by_cases hbun : 2 ≤ ℓ ∧ depthTab.getD p.fst 0 = ℓ - 1
    · have hbu := hbundle p.fst (hws_lt p.fst (List.of_mem_zip hp).1) hbun.1 hbun.2
      simp only [hofSignedWireChunk, hofSignedAdj, sigVal, hbun, and_self, ↓reduceIte]
      by_cases hα : 0 ≤ p.snd
      · simp only [hα, ↓reduceIte, List.map_flatten, List.sum_flatten, List.map_replicate,
          List.sum_replicate, smul_eq_mul, Nat.cast_mul, List.map_map, Function.comp_def,
          Int.natAbs_of_nonneg hα]; ring
      · have hnegSum := sum_map_toNat_neg_pair ev _ _ hbu.1
        simp only [hα, ↓reduceIte, List.map_flatten, List.sum_flatten, List.map_replicate,
          List.sum_replicate, smul_eq_mul, Nat.cast_mul,
          Int.ofNat_natAbs_of_nonpos (le_of_not_ge hα), List.map_map,
          Function.comp_def] at hnegSum ⊢
        have hnegZ : ((((List.range (2 * (bundleTab.getD p.fst (0, 0)).snd)).map fun idx =>
              (ev.getD ((bundleTab.getD p.fst (0, 0)).fst + 2 * idx + 1) false).toNat).sum : ℤ)) =
            2 * ((bundleTab.getD p.fst (0, 0)).snd : ℤ) -
              ((((List.range (2 * (bundleTab.getD p.fst (0, 0)).snd)).map fun idx =>
                (ev.getD ((bundleTab.getD p.fst (0, 0)).fst + 2 * idx) false).toNat).sum : ℤ)) := by
          omega
        rw [hnegZ]; ring
    · have hex := hexact p.fst (hws_lt p.fst (List.of_mem_zip hp).1)
        (by have := hws_depth p.fst (List.of_mem_zip hp).1; omega)
      simp only [hofSignedWireChunk, hofSignedAdj, sigVal, hbun, ↓reduceIte]
      by_cases hw : 0 ≤ (tPrev : ℤ) * p.snd
      · simp only [hw, ↓reduceIte, List.map_replicate, List.sum_replicate, smul_eq_mul, sub_zero,
          Nat.cast_mul, hex.1, Int.natAbs_of_nonneg hw]; ring
      · simp only [hw, ↓reduceIte, List.map_replicate, List.sum_replicate, smul_eq_mul,
          Nat.cast_mul, hex.2, Int.ofNat_natAbs_of_nonpos (le_of_not_ge hw)]
        cases orig.getD p.fst false <;> simp; ring
  have htotal :
      ((allWires.map fun w => (ev.getD w false).toNat).sum : ℤ) -
        (pairs.map (hofSignedAdj ℓ tPrev depthTab bundleTab)).sum =
      ∑ i : Fin ws.length, weights.getD i.val 0 * sigVal (ws.getD i.val 0) := by
    have hmap_sum (f : ℕ × ℤ → ℤ) :
        (pairs.map f).sum = ∑ i : Fin ws.length, f (ws.getD i.val 0, weights.getD i.val 0) := by
      rw [← List.sum_ofFn]
      exact congrArg List.sum (List.ext_getElem (by simp [pairs, hws_len]) fun i _ h₂ => by
        have hi : i < ws.length := by simpa using h₂
        simp [pairs, List.getD_eq_getElem?_getD, hws_len ▸ hi])
    dsimp only [allWires]
    rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, Nat.cast_list_sum,
      List.map_map, hmap_sum, hmap_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hterm_eq _ (by
      have hi : i.val < pairs.length := by simp [pairs, ← hws_len]
      have hiw : i.val < weights.length := by omega
      simpa [pairs, List.getD_eq_getElem?_getD, hiw] using List.getElem_mem hi)
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff,
    show ((tPrev : ℤ) * θ - (errMargin : ℤ) +
        (pairs.map (hofSignedAdj ℓ tPrev depthTab bundleTab)).sum ≤
        ((allWires.map fun w => (ev.getD w false).toNat).sum : ℤ)) ↔
      ((tPrev : ℤ) * θ - (errMargin : ℤ) ≤
        ∑ i : Fin ws.length, weights.getD i.val 0 * sigVal (ws.getD i.val 0)) by
      rw [← htotal]; omega]
  rcases hW_cases with ⟨rfl, rfl, rfl⟩ | ⟨hℓ2, rfl, htPrev, hWsum⟩
  · simp [sigVal]
  · refine signed_perturbation_threshold_iff (k := ws.length) (t := tPrev) (W := W) (E := E)
      (α := fun i => weights.getD i.val 0) (θ := θ)
      (y := fun i => orig.getD (ws.getD i.val 0) false) (z := fun i => sigVal (ws.getD i.val 0))
      (perturbed := fun i => decide (2 ≤ ℓ ∧ depthTab.getD (ws.getD i.val 0) 0 = ℓ - 1))
      htPrev ?_ fun i => ?_
    · refine (Finset.sum_le_sum (g := fun i : Fin ws.length => (weights.getD i.val 0).natAbs)
        fun _ _ => by split_ifs <;> omega).trans ?_
      rw [← List.sum_ofFn,
        show (List.ofFn fun i : Fin ws.length => (weights.getD i.val 0).natAbs) =
        weights.map Int.natAbs from List.ext_getElem (by simp [hws_len]) fun i _ h₂ => by
          simp [List.getD_eq_getElem?_getD, show i < weights.length by simpa using h₂]]
      exact hWsum
    · have hu_mem : ws.getD i.val 0 ∈ ws := by simp [List.getD_eq_getElem?_getD, i.isLt]
      by_cases hp : 2 ≤ ℓ ∧ depthTab.getD (ws.getD i.val 0) 0 = ℓ - 1
      · have hbu := (hbundle (ws.getD i.val 0) (hws_lt _ hu_mem) hp.1 hp.2).2
        simp only [↓reduceIte, sigVal, hp, and_self]; exact ⟨by omega, by omega⟩
      · dsimp only [sigVal]; rw [decide_eq_false hp]; simp only [Bool.false_eq_true, ↓reduceIte, hp]

private theorem flatMap_four_eq_flatten_map {α β γ δ ε : Type*}
    (l1 : List α) (l2 : List β) (l3 : List γ) (l4 : List δ)
    (f : α → β → γ → δ → List ε) :
    (l1.flatMap fun a => l2.flatMap fun b => l3.flatMap fun c => l4.flatMap fun d => f a b c d) =
      ((l1.flatMap fun a => l2.flatMap fun b => l3.flatMap fun c => l4.map fun d =>
        (a, b, c, d)).map fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2).flatten := by
  rw [← List.flatMap_def]; simp only [List.flatMap_assoc, List.flatMap_map]

private theorem chunk4_neg_pair {α : Type*} (d : α) (evalG : α → Bool) (L : List (List α))
    (hL : ∀ ch ∈ L, ∃ g0 g1 g2 g3, ch = [g0, g1, g2, g3] ∧
      evalG g1 = !evalG g0 ∧ evalG g3 = !evalG g2) :
    ∀ idx < L.flatten.length / 2,
      evalG (L.flatten.getD (2 * idx + 1) d) = !evalG (L.flatten.getD (2 * idx) d) := by
  induction L with
  | nil => intro _ h; simp at h
  | cons ch rest ih =>
    obtain ⟨g0, g1, g2, g3, rfl, h10, h32⟩ := hL ch (List.mem_cons_self ..)
    intro idx hidx
    match idx with
    | 0 => exact h10
    | 1 => exact h32
    | idx + 2 =>
      simp only [List.flatten_cons, List.cons_append, List.nil_append, List.length_cons] at hidx ⊢
      rw [show 2 * (idx + 2) + 1 = (2 * idx + 1) + 4 by omega,
        show 2 * (idx + 2) = 2 * idx + 4 by omega]
      exact ih (fun c hc => hL c (List.mem_cons_of_mem _ hc)) idx (by omega)

private theorem chunk4_even_sum {α β : Type*} (d : α) (evalA : α → Bool) (evalB : β → Bool)
    (L : List (List α)) (M : List (List β)) (hLM : L.length = M.length)
    (hpair : ∀ i (hi : i < L.length), ∃ g0 g1 g2 g3 a0 a1,
      L[i] = [g0, g1, g2, g3] ∧ M[i]'(by omega) = [a0, a1] ∧
      evalA g0 = evalB a0 ∧ evalA g2 = evalB a1) :
    ((List.range (L.flatten.length / 2)).map fun idx =>
        (evalA (L.flatten.getD (2 * idx) d)).toNat).sum =
      (M.flatten.map fun g => (evalB g).toNat).sum := by
  have hrange_shift (m : ℕ) (f : ℕ → ℕ) :
      ((List.range (2 + m)).map f).sum =
        f 0 + f 1 + ((List.range m).map fun i => f (i + 2)).sum := by
    induction m with
    | zero => simp [List.range_succ]
    | succ m' ihm =>
      rw [show 2 + (m' + 1) = (2 + m') + 1 by omega, List.range_succ, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton, ihm, List.range_succ,
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        show 2 + m' = m' + 2 by omega]
      omega
  induction L generalizing M with
  | nil => cases M with | nil => simp | cons _ _ => simp at hLM
  | cons ch rest ih =>
    cases M with
    | nil => simp at hLM
    | cons mch mrest =>
      obtain ⟨g0, g1, g2, g3, a0, a1, hch, hmch, h0, h2⟩ := hpair 0 (by simp)
      simp only [List.getElem_cons_zero] at hch hmch; subst hch; subst hmch
      have hih := ih mrest (by simpa using hLM) fun i hi => by
        obtain ⟨g0', g1', g2', g3', a0', a1', h1, h2', h3, h4⟩ := hpair (i + 1) (by simpa using hi)
        exact ⟨g0', g1', g2', g3', a0', a1', h1, h2', h3, h4⟩
      have hdiv : ([g0, g1, g2, g3] :: rest).flatten.length / 2 = 2 + rest.flatten.length / 2 := by
        simp only [List.flatten_cons, List.length_append, List.length_cons, List.length_nil]; omega
      rw [hdiv, hrange_shift, show ((List.range (rest.flatten.length / 2)).map fun i =>
          (evalA (([g0, g1, g2, g3] :: rest).flatten.getD (2 * (i + 2)) d)).toNat).sum =
        ((List.range (rest.flatten.length / 2)).map fun idx =>
          (evalA (rest.flatten.getD (2 * idx) d)).toNat).sum by congr 1, hih]
      simp only [List.flatten_cons, List.cons_append, List.nil_append, List.map_cons,
        List.sum_cons, mul_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ, h0, h2]
      omega

private theorem hofPosW_natAbs_le {op : IntThreshold.Op} {K tCur p j : ℕ}
    (hop_K : op.arity ≤ K) (hp : p ∈ hofPrimePool op.arity tCur) :
    let posW : List ℤ := (List.ofFn fun i => hofCoeffW op.arity (op.weight i)).map fun c =>
      ((hofMixedCoeff op.arity c j % (p : ℤ)).toNat : ℤ)
    (∀ α ∈ posW, α.natAbs ≤ Nat.chebyshevPrimeBound (hofPrimeFloor K + tCur)) ∧
    (posW.map Int.natAbs).sum ≤ K * Nat.chebyshevPrimeBound (hofPrimeFloor K + tCur) := by
  obtain ⟨hpr, _, hpU⟩ := mem_hofPrimePool_spec hp
  have hp_le : p ≤ Nat.chebyshevPrimeBound (hofPrimeFloor K + tCur) :=
    hpU.trans (Nat.chebyshevPrimeBound_mono (Nat.add_le_add_right (hofPrimeFloor_mono hop_K) tCur))
  have hpZ_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hpr.pos
  have hmem : ∀ α ∈ ((List.ofFn fun i => hofCoeffW op.arity (op.weight i)).map fun c =>
      ((hofMixedCoeff op.arity c j % (p : ℤ)).toNat : ℤ)),
      α.natAbs ≤ Nat.chebyshevPrimeBound (hofPrimeFloor K + tCur) := fun α hα => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hα
    have := Int.emod_lt_of_pos (hofMixedCoeff op.arity c j) hpZ_pos
    have := Int.emod_nonneg (hofMixedCoeff op.arity c j) hpZ_pos.ne'
    simp only [Int.natAbs_natCast]; omega
  refine ⟨hmem, (List.sum_le_sum hmem).trans ?_⟩
  rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_map, List.length_ofFn]
  exact Nat.mul_le_mul_right _ hop_K

private theorem hofEmitGateBundle_wf_and_fanIn {n s K B ℓ tCur tPrev errMargin accLen : ℕ}
    {depthTab : List ℕ} {exactTab bundleTab : List (ℕ × ℕ)}
    {op : IntThreshold.Op} {ws : List ℕ}
    (hws_len : ws.length = op.arity) (hop_K : op.arity ≤ K)
    (hws_lt : ∀ u ∈ ws, u < n + s) (hws_depth : ∀ u ∈ ws, depthTab.getD u 0 < ℓ)
    (hexact : ∀ u < n + s, depthTab.getD u 0 = 0 ∨
        (1 ≤ depthTab.getD u 0 ∧ depthTab.getD u 0 + 1 ≤ ℓ - 1) →
      (exactTab.getD u (0, 0)).fst < n + accLen ∧ (exactTab.getD u (0, 0)).snd < n + accLen)
    (hbundle : ∀ u < n + s, 2 ≤ ℓ → depthTab.getD u 0 = ℓ - 1 →
      (bundleTab.getD u (0, 0)).fst + 4 * (bundleTab.getD u (0, 0)).snd ≤ n + accLen ∧
      (bundleTab.getD u (0, 0)).snd ≤ tPrev * hofShiftCount K B * (K + 1) ^ 2) :
    ∀ g ∈ hofEmitGateBundle ℓ B tCur tPrev errMargin depthTab exactTab bundleTab op ws,
      g.2.length = Threshold.signature.Arity g.1 ∧ (∀ w ∈ g.2, w < n + accLen) ∧
      Threshold.thresholdCost g.1 = 1 ∧
      g.2.length ≤ K * Nat.chebyshevPrimeBound (hofPrimeFloor K + tCur) *
        max tPrev (2 * tPrev * hofShiftCount K B * (K + 1) ^ 2) := by
  intro g hg
  unfold hofEmitGateBundle at hg
  simp only [List.mem_flatMap, List.mem_range] at hg
  obtain ⟨p, hp, j, _, idx, _, q, _, hmem⟩ := hg
  have hpmem := (hofPosW_natAbs_le (j := j) hop_K hp).1
  have hgate {uL : List ℤ} {θ : ℤ} (hlu : uL.length = op.arity)
      (hmu : ∀ α ∈ uL, α.natAbs ≤ Nat.chebyshevPrimeBound (hofPrimeFloor K + tCur)) :=
    hofEmitSignedGate_wf_and_fanIn (K := K) (B := B) (errMargin := errMargin) (θ := θ)
      (hws_len.trans hlu.symm) hws_lt hws_depth hexact hbundle hmu
  have hnegMem : ∀ α ∈ ((List.ofFn fun i => hofCoeffW op.arity (op.weight i)).map fun c =>
      ((hofMixedCoeff op.arity c j % (p : ℤ)).toNat : ℤ)).map (-·),
      α.natAbs ≤ Nat.chebyshevPrimeBound (hofPrimeFloor K + tCur) := fun α hα => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hα; simpa using hpmem r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · obtain ⟨h1, h2, h3, h4⟩ := hgate (by simp) hpmem
    exact ⟨h1, h2, h3, h4.trans (by gcongr; exact hws_len ▸ hop_K)⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hgate (by simp) hnegMem
    exact ⟨h1, h2, h3, h4.trans (by gcongr; exact hws_len ▸ hop_K)⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hgate (by simp) hnegMem
    exact ⟨h1, h2, h3, h4.trans (by gcongr; exact hws_len ▸ hop_K)⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hgate (by simp) hpmem
    exact ⟨h1, h2, h3, h4.trans (by gcongr; exact hws_len ▸ hop_K)⟩

private theorem eval_hofEmitGateBundle {n s K B E ℓ tCur tPrev errMargin : ℕ}
    {depthTab : List ℕ} {exactTab bundleTab : List (ℕ × ℕ)}
    {op : IntThreshold.Op} {ws : List ℕ} {ev orig : List Bool}
    (hws_len : ws.length = op.arity) (hop_K : op.arity ≤ K)
    (hop_B : intThresholdBitWidth op ≤ B) (hop_E : hofCollisionBound op.arity B ≤ E)
    (hws_lt : ∀ u ∈ ws, u < n + s) (hws_depth : ∀ u ∈ ws, depthTab.getD u 0 < ℓ)
    (hexact : ∀ u < n + s, depthTab.getD u 0 = 0 ∨
        (1 ≤ depthTab.getD u 0 ∧ depthTab.getD u 0 + 1 ≤ ℓ - 1) →
      ev.getD (exactTab.getD u (0, 0)).fst false = orig.getD u false ∧
      ev.getD (exactTab.getD u (0, 0)).snd false = !orig.getD u false)
    (hbundle : ∀ u < n + s, 2 ≤ ℓ → depthTab.getD u 0 = ℓ - 1 →
      let b := bundleTab.getD u (0, 0)
      (∀ idx < 2 * b.snd, ev.getD (b.fst + 2 * idx + 1) false = !ev.getD (b.fst + 2 * idx) false) ∧
      (let rawSum := ((List.range (2 * b.snd)).map fun idx =>
          (ev.getD (b.fst + 2 * idx) false).toNat).sum
       b.snd + tPrev * (orig.getD u false).toNat ≤ rawSum ∧
       rawSum ≤ b.snd + tPrev * (orig.getD u false).toNat + E))
    (hW_cond : (ℓ = 1 ∧ tPrev = 1 ∧ errMargin = 0) ∨
      (2 ≤ ℓ ∧ errMargin = K * Nat.chebyshevPrimeBound (hofPrimeFloor K + tCur) * E ∧
        2 * (K * Nat.chebyshevPrimeBound (hofPrimeFloor K + tCur)) * E + 1 ≤ tPrev)) :
    let blk := hofEmitGateBundle ℓ B tCur tPrev errMargin depthTab exactTab bundleTab op ws
    let off := tCur * hofShiftCount op.arity B * (op.arity + 1) ^ 2
    let x : BitString op.arity := fun a => orig.getD (ws.getD a.val 0) false
    let evalG (g : Threshold.Op × List ℕ) : Bool :=
      Threshold.interpretation g.1 (fun a => g.2[a.val]?.elim false (ev.getD · false))
    (∀ idx < 2 * off,
      evalG (blk.getD (2 * idx + 1) (.not, [])) = !evalG (blk.getD (2 * idx) (.not, []))) ∧
    (let rawSum := ((List.range (2 * off)).map fun idx =>
        (evalG (blk.getD (2 * idx) (.not, []))).toNat).sum
     off + tCur * (IntThreshold.interpretation op x).toNat ≤ rawSum ∧
     rawSum ≤ off + tCur * (IntThreshold.interpretation op x).toNat + E) := by
  let P := hofPrimePool op.arity tCur
  let off := tCur * hofShiftCount op.arity B * (op.arity + 1) ^ 2
  let pMax := Nat.chebyshevPrimeBound (hofPrimeFloor K + tCur)
  let x : BitString op.arity := fun a => orig.getD (ws.getD a.val 0) false
  let evalG (g : Threshold.Op × List ℕ) : Bool :=
    Threshold.interpretation g.1 (fun a => g.2[a.val]?.elim false (ev.getD · false))
  let mkG (wL : List ℤ) (θ : ℤ) :=
    hofEmitSignedGate ℓ tPrev errMargin depthTab exactTab bundleTab ws wL θ
  have hlen := length_hofEmitGateBundle ℓ B tCur tPrev errMargin depthTab exactTab bundleTab op ws
  have hdual (wL : List ℤ) (θ : ℤ) (hlenW : wL.length = op.arity)
      (hsumW : (wL.map Int.natAbs).sum ≤ K * pMax) :
      evalG (mkG wL θ) = decide (θ ≤ ∑ i : Fin op.arity, wL.getD i.val 0 * ((x i).toNat : ℤ)) ∧
      evalG (mkG (wL.map (-·)) (1 - θ)) = !evalG (mkG wL θ) := by
    have hgate (uL : List ℤ) (t : ℤ) (hlu : uL.length = op.arity)
        (hsu : (uL.map Int.natAbs).sum ≤ K * pMax) :
        evalG (mkG uL t) =
          decide (t ≤ ∑ i : Fin op.arity, uL.getD i.val 0 * ((x i).toNat : ℤ)) := by
      dsimp only [evalG, mkG]
      rw [eval_hofEmitSignedGate (E := E) (W := K * pMax) (hws_len.trans hlu.symm)
        hws_lt hws_depth hexact hbundle (hW_cond.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, hsu⟩)]
      congr 2
      exact Finset.sum_equiv (Fin.castOrderIso hws_len).toEquiv (fun _ => by simp) fun _ _ => rfl
    have hg0 := hgate wL θ hlenW hsumW
    have hg1 := hgate (wL.map (-·)) (1 - θ) (by simp [hlenW])
      (by simpa [List.map_map, Function.comp_def] using hsumW)
    have hnegSum : (∑ i : Fin op.arity, (wL.map (-·)).getD i.val 0 * ((x i).toNat : ℤ)) =
        -(∑ i : Fin op.arity, wL.getD i.val 0 * ((x i).toNat : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        simp [List.getD_eq_getElem?_getD, show i.val < wL.length by omega]
    refine ⟨hg0, ?_⟩
    rw [hg1, hg0, hnegSum, Bool.eq_iff_iff, decide_eq_true_iff, Bool.not_eq_true',
      decide_eq_false_iff_not]
    omega
  have hquad (p : ℕ) (hp : p ∈ P) (j idx q : ℕ) :
      ∃ g0 g1 g2 g3 a0 a1,
        hofQuadGates ℓ tPrev errMargin depthTab exactTab bundleTab op ws p j idx q =
          [g0, g1, g2, g3] ∧
        hofAtomicPair op p j idx q = [a0, a1] ∧
        evalG g0 = a0.eval x ∧ evalG g1 = !evalG g0 ∧
        evalG g2 = a1.eval x ∧ evalG g3 = !evalG g2 := by
    have hpsum := (hofPosW_natAbs_le (j := j) hop_K hp).2
    let r0 : ℕ := (hofMixedCoeff op.arity (hofCoeff0 op.arity op.bias) j % (p : ℤ)).toNat
    let posW : List ℤ := (List.ofFn fun i => hofCoeffW op.arity (op.weight i)).map fun c =>
      ((hofMixedCoeff op.arity c j % (p : ℤ)).toNat : ℤ)
    have hdP := hdual posW (((q * p + hofIntervalLo op.arity (idx + 1) : ℕ) : ℤ) - (r0 : ℤ))
      (by simp [posW]) hpsum
    have hdN := hdual (posW.map (-·))
      ((r0 : ℤ) - ((q * p + hofIntervalHi op.arity (idx + 1) : ℕ) : ℤ)) (by simp [posW])
      (by simpa [posW, List.map_map, Function.comp_def] using hpsum)
    rw [show (posW.map (-·)).map (-·) = posW by simp [List.map_map]] at hdN
    refine ⟨_, _, _, _, _, _, rfl, rfl, ?_, hdP.2, ?_, hdN.2⟩
    · rw [hdP.1]
      simp [HofAtomicGate.eval, posW, r0, List.getD_eq_getElem?_getD]
    · rw [hdN.1]
      simp [HofAtomicGate.eval, posW, r0, List.getD_eq_getElem?_getD]
  let allParams : List (ℕ × ℕ × ℕ × ℕ) :=
    P.flatMap fun p => (List.range (hofShiftCount op.arity B)).flatMap fun j =>
      (List.range (op.arity + 1)).flatMap fun idx =>
        (List.range (op.arity + 1)).map fun q => (p, j, idx, q)
  let mkQ (r : ℕ × ℕ × ℕ × ℕ) :=
    hofQuadGates ℓ tPrev errMargin depthTab exactTab bundleTab op ws r.1 r.2.1 r.2.2.1 r.2.2.2
  let mkA (r : ℕ × ℕ × ℕ × ℕ) := hofAtomicPair op r.1 r.2.1 r.2.2.1 r.2.2.2
  have hflatQ : hofEmitGateBundle ℓ B tCur tPrev errMargin depthTab exactTab bundleTab op ws =
      (allParams.map mkQ).flatten :=
    flatMap_four_eq_flatten_map P _ _ _ fun pr j idx q => mkQ (pr, j, idx, q)
  have hflatA : (hofAtomicBundle op B tCur).gates = (allParams.map mkA).flatten :=
    flatMap_four_eq_flatten_map P _ _ _ fun pr j idx q => mkA (pr, j, idx, q)
  have hmem_all (r : ℕ × ℕ × ℕ × ℕ) (hr : r ∈ allParams) : r.1 ∈ P := by
    simp only [allParams, List.mem_flatMap, List.mem_map, List.mem_range] at hr
    rcases hr with ⟨pr, hpr, _, _, _, _, _, _, rfl⟩
    exact hpr
  refine ⟨fun idx hidx => ?_, ?_⟩
  · rw [hflatQ]
    refine chunk4_neg_pair (.not, []) evalG (allParams.map mkQ) (fun ch hch => ?_) idx
      (by
        rw [← hflatQ, hlen]
        omega)
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hch
    obtain ⟨g0, g1, g2, g3, _, _, hq, _, _, h10, _, h32⟩ :=
      hquad r.1 (hmem_all r hr) r.2.1 r.2.2.1 r.2.2.2
    exact ⟨g0, g1, g2, g3, hq, h10, h32⟩
  · have hsum_eq : ((List.range (2 * off)).map fun idx =>
        (evalG ((hofEmitGateBundle ℓ B tCur tPrev errMargin depthTab exactTab bundleTab op ws).getD
          (2 * idx) (.not, []))).toNat).sum =
        ((hofAtomicBundle op B tCur).gates.map fun g => (g.eval x).toNat).sum := by
      rw [show 2 * off = (allParams.map mkQ).flatten.length / 2 by
          rw [← hflatQ, hlen]
          omega,
        hflatQ, hflatA]
      refine chunk4_even_sum (.not, []) evalG (fun g => g.eval x) (allParams.map mkQ)
        (allParams.map mkA) (by simp) fun i hi => ?_
      let r := allParams[i]'(by simpa using hi)
      obtain ⟨g0, g1, g2, g3, a0, a1, hq, ha, h0, _, h2, _⟩ :=
        hquad r.1 (hmem_all r (List.getElem_mem _)) r.2.1 r.2.2.1 r.2.2.2
      exact ⟨g0, g1, g2, g3, a0, a1, by simpa [r] using hq, by simpa [r] using ha, h0, h2⟩
    rw [hsum_eq]
    obtain ⟨hlo, hhi⟩ := hitCount_hofAtomicBundle_bounds op hop_B tCur x
    exact ⟨hlo, hhi.trans (Nat.add_le_add_left hop_E _)⟩

/-! ### 3. Layer-by-layer compilation invariant and circuit theorems -/

private abbrev hofDT {n : ℕ} (C : Circuit IntThreshold.signature n 1) : List ℕ :=
  Circuit.rawDepthTable (σ := IntThreshold.signature) n C.code.1

private abbrev hofB {n : ℕ} (C : Circuit IntThreshold.signature n 1) : ℕ :=
  hofRawMaxBitWidth C.code.1

private abbrev hofK {n : ℕ} (C : Circuit IntThreshold.signature n 1) : ℕ :=
  hofRawMaxFanIn C.code.1

private abbrev hofE {n : ℕ} (C : Circuit IntThreshold.signature n 1) : ℕ :=
  hofRawMaxCollision (hofB C) C.code.1

private abbrev hofSt (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1) (m : ℕ) :
    HofLayerState :=
  hofEmitLayers d n (hofK C) (hofB C) (hofE C) C.code.1 (hofDT C) m

private abbrev hofSLe {n : ℕ} (C : Circuit IntThreshold.signature n 1) (m : ℕ) : ℕ :=
  (List.range C.code.1.length).countP fun g =>
    decide (1 ≤ (hofDT C).getD (n + g) 0 ∧ (hofDT C).getD (n + g) 0 ≤ m)

private abbrev hofSCol {n : ℕ} (C : Circuit IntThreshold.signature n 1) (m : ℕ) : ℕ :=
  (List.range C.code.1.length).countP fun g =>
    decide (1 ≤ (hofDT C).getD (n + g) 0 ∧ (hofDT C).getD (n + g) 0 + 1 ≤ m)

private structure HofLayerInv (d : ℕ) {n : ℕ}
    (C : Circuit IntThreshold.signature n 1) (m : ℕ) : Prop where
  wf : Program.IsCodeFrom Threshold.signature n 0 (hofSt d C m).accGates
  tdepth : ∀ v ∈ evalCode (depthInterpretation (σ := Threshold.signature) Threshold.thresholdCost) 0
      (List.replicate n 0) (hofSt d C m).accGates, v ≤ m
  rdepth : ∀ v ∈ evalCode (depthInterpretation (σ := Threshold.signature) 1) 0
      (List.replicate n 0) (hofSt d C m).accGates, v ≤ m + 1
  exactLen : (hofSt d C m).exactTab.length = n + C.code.1.length
  bundleLen : (hofSt d C m).bundleTab.length = n + C.code.1.length
  exactOk : ∀ u < n + C.code.1.length,
      ((hofDT C).getD u 0 = 0 ∨ (1 ≤ (hofDT C).getD u 0 ∧ (hofDT C).getD u 0 + 1 ≤ m)) →
      ((hofSt d C m).exactTab.getD u (0, 0)).fst < n + (hofSt d C m).accGates.length ∧
      ((hofSt d C m).exactTab.getD u (0, 0)).snd < n + (hofSt d C m).accGates.length ∧
      ∀ x : BitString n,
        (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C m).accGates).getD
          ((hofSt d C m).exactTab.getD u (0, 0)).fst false =
          (evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD u false ∧
        (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C m).accGates).getD
          ((hofSt d C m).exactTab.getD u (0, 0)).snd false =
          !(evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD u false
  bundleOk : ∀ g (hg : g < C.code.1.length), 1 ≤ m → (hofDT C).getD (n + g) 0 = m →
      ((hofSt d C m).bundleTab.getD (n + g) (0, 0)).snd =
        hofLayerPrecision (hofK C) (hofE C) (d - m) *
          hofShiftCount C.code.1[g].1.arity (hofB C) * (C.code.1[g].1.arity + 1) ^ 2 ∧
      ((hofSt d C m).bundleTab.getD (n + g) (0, 0)).fst +
          4 * ((hofSt d C m).bundleTab.getD (n + g) (0, 0)).snd ≤
        n + (hofSt d C m).accGates.length ∧
      ∀ x : BitString n,
        (∀ idx < 2 * ((hofSt d C m).bundleTab.getD (n + g) (0, 0)).snd,
          (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C m).accGates).getD
            (((hofSt d C m).bundleTab.getD (n + g) (0, 0)).fst + 2 * idx + 1) false =
            !(evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C m).accGates).getD
              (((hofSt d C m).bundleTab.getD (n + g) (0, 0)).fst + 2 * idx) false) ∧
        (((hofSt d C m).bundleTab.getD (n + g) (0, 0)).snd +
            hofLayerPrecision (hofK C) (hofE C) (d - m) *
              ((evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD
                (n + g) false).toNat ≤
          ((List.range (2 * ((hofSt d C m).bundleTab.getD (n + g) (0, 0)).snd)).map fun idx =>
            ((evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C m).accGates).getD
              (((hofSt d C m).bundleTab.getD (n + g) (0, 0)).fst + 2 * idx) false).toNat).sum ∧
         ((List.range (2 * ((hofSt d C m).bundleTab.getD (n + g) (0, 0)).snd)).map fun idx =>
            ((evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C m).accGates).getD
              (((hofSt d C m).bundleTab.getD (n + g) (0, 0)).fst + 2 * idx) false).toNat).sum ≤
          ((hofSt d C m).bundleTab.getD (n + g) (0, 0)).snd +
            hofLayerPrecision (hofK C) (hofE C) (d - m) *
              ((evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD
                (n + g) false).toNat + hofE C)
  sizeOk : (hofSt d C m).accGates.length ≤
      n + hofSCol C m * 2 +
        hofSLe C m * (4 * hofLayerPrecision (hofK C) (hofE C) d *
          hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2)
  wireOk : ((hofSt d C m).accGates.map fun g => Threshold.signature.Arity g.1).sum ≤
      n + hofSCol C m * (4 * hofLayerPrecision (hofK C) (hofE C) d *
          hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2) +
        hofSLe C m * (4 * hofLayerPrecision (hofK C) (hofE C) d *
          hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2 *
          max 1 (2 * hofK C *
            Nat.chebyshevPrimeBound
              (hofPrimeFloor (hofK C) + hofLayerPrecision (hofK C) (hofE C) d) *
            hofLayerPrecision (hofK C) (hofE C) d *
            hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2))

private theorem countP_add_eq {α : Type*} (l : List α) (p q r : α → Bool)
    (h : ∀ a ∈ l, (r a).toNat = (p a).toNat + (q a).toNat) :
    l.countP r = l.countP p + l.countP q := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.countP_cons]
    have ha := h a (List.mem_cons_self ..)
    have hrest := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    cases hp : p a <;> cases hq : q a <;> cases hr : r a <;> simp [hp, hq, hr] at ha ⊢ <;> omega

private theorem hofEmitLayers_inv_zero (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1) :
    HofLayerInv d C 0 := by
  let initNot : List (Threshold.Op × List ℕ) := (List.range n).map fun i => (.not, [i])
  have hnot_wf : Program.IsCodeFrom Threshold.signature n 0 initNot :=
    Program.isCodeFrom_of_forall fun g hg => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hi
      exact ⟨rfl, fun w hw => by rw [List.mem_singleton.mp hw]; omega⟩
  have hnot_layer {α : Type} (l : List α) (hl : l.length = n) :
      ∀ g ∈ initNot, ∀ w ∈ g.2, w < l.length := fun g hg w hw => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    rw [hl, List.mem_singleton.mp hw]
    exact List.mem_range.mp hi
  refine ⟨hnot_wf, ?_, ?_, by simp [hofSt, hofEmitLayers], by simp [hofSt, hofEmitLayers],
    ?_, fun _ _ h => by omega, by simp [hofSt, hofEmitLayers]; omega, ?_⟩
  · exact le_of_mem_evalCode_depth_layer (σ := Threshold.signature) (D := 0) (c := 0)
      Threshold.thresholdCost (List.replicate n 0) initNot (hnot_layer _ (List.length_replicate))
      (fun v hv => by rw [List.eq_of_mem_replicate hv])
      (fun g hg => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; exact le_rfl)
  · exact le_of_mem_evalCode_depth_layer (σ := Threshold.signature) (D := 0) (c := 1)
      (1 : Threshold.Op → ℕ) (List.replicate n 0) initNot (hnot_layer _ (List.length_replicate))
      (fun v hv => by rw [List.eq_of_mem_replicate hv]) (fun _ _ => le_rfl)
  · intro u hu hdep
    have hu_in : u < n := by
      by_contra hge
      have hpos := Circuit.one_le_getD_rawDepthTable_gate n C.code.1
        (by omega : u - n < C.code.1.length)
      rw [show n + (u - n) = u by omega] at hpos
      dsimp only [hofDT] at hdep
      omega
    have hex_eq : (hofSt d C 0).exactTab.getD u (0, 0) = (u, n + u) := by
      dsimp only [hofSt, hofEmitLayers]
      rw [List.getD_append _ _ _ _ (by simp [hu_in]), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hu_in])]
      simp
    rw [hex_eq]
    refine ⟨by simp [hofSt, hofEmitLayers]; omega,
      by simp [hofSt, hofEmitLayers]; omega, fun x => ?_⟩
    have horig_u :
        (evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD u false =
        x ⟨u, hu_in⟩ := by
      rw [getD_evalCode_of_lt _ _ _ _ (by simp [hu_in]), List.getD_eq_getElem?_getD,
        List.getElem?_ofFn]
      simp [hu_in]
    rw [horig_u]
    constructor
    · rw [getD_evalCode_of_lt _ _ _ _ (by simp [hu_in]), List.getD_eq_getElem?_getD,
        List.getElem?_ofFn]
      simp [hu_in]
    · change (evalCode Threshold.interpretation false (List.ofFn x) initNot).getD (n + u) false = _
      rw [evalCode_layer Threshold.interpretation false (List.ofFn x) initNot
          (hnot_layer _ (List.length_ofFn)),
        List.getD_append_right _ _ _ _ (by simp), List.length_ofFn, Nat.add_sub_cancel_left,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [initNot, hu_in])]
      simp [initNot, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hu_in]
  · simp [hofSt, hofEmitLayers, Function.comp_def, Threshold.Op.arity]
    omega

private theorem hofEmitLayer_bundleBounds_at {d n m : ℕ}
    {C : Circuit IntThreshold.signature n 1} (hprev : HofLayerInv d C m) :
    ∀ u < n + C.code.1.length, 2 ≤ m + 1 → (hofDT C).getD u 0 = m + 1 - 1 →
      let b := (hofSt d C m).bundleTab.getD u (0, 0)
      let tPrev := if m + 1 = 1 then 1 else hofLayerPrecision (hofK C) (hofE C) (d - m)
      b.fst + 4 * b.snd ≤ n + (hofSt d C m).accGates.length ∧
      b.snd ≤ tPrev * hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2 := by
  intro u hu hℓ2 hdu
  have hu_ge : n ≤ u := by
    by_contra hlt
    have := Circuit.getD_rawDepthTable_input n C.code.1 (Nat.lt_of_not_ge hlt)
    dsimp only [hofDT] at hdu; omega
  have hgu : u - n < C.code.1.length := by omega
  have heq : n + (u - n) = u := by omega
  have hb := hprev.bundleOk (u - n) hgu (by omega) (by rw [heq, hdu]; omega)
  have htP : (if m + 1 = 1 then 1 else hofLayerPrecision (hofK C) (hofE C) (d - m)) =
      hofLayerPrecision (hofK C) (hofE C) (d - m) := ite_eq_right (by omega)
  rw [heq] at hb; dsimp only
  refine ⟨hb.2.1, ?_⟩
  rw [hb.1, htP]
  have hk_le : C.code.1[u - n].1.arity ≤ hofK C := arity_le_hofRawMaxFanIn (List.getElem_mem hgu)
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (hofShiftCount_mono hk_le))
    (Nat.pow_le_pow_left (by omega) 2)

private theorem hofEmitLayer_bundleEval_at {d n m : ℕ}
    {C : Circuit IntThreshold.signature n 1} (hprev : HofLayerInv d C m) (x : BitString n) :
    ∀ u < n + C.code.1.length, 2 ≤ m + 1 → (hofDT C).getD u 0 = m + 1 - 1 →
      let b := (hofSt d C m).bundleTab.getD u (0, 0)
      let tPrev := if m + 1 = 1 then 1 else hofLayerPrecision (hofK C) (hofE C) (d - m)
      (∀ idx < 2 * b.snd,
        (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C m).accGates).getD
          (b.fst + 2 * idx + 1) false =
          !(evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C m).accGates).getD
            (b.fst + 2 * idx) false) ∧
      (let rawSum := ((List.range (2 * b.snd)).map fun idx =>
          ((evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C m).accGates).getD
            (b.fst + 2 * idx) false).toNat).sum
       b.snd + tPrev * ((evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD
          u false).toNat ≤ rawSum ∧
       rawSum ≤ b.snd + tPrev * ((evalCode IntThreshold.interpretation false (List.ofFn x)
          C.code.1).getD u false).toNat + hofE C) := by
  intro u hu hℓ2 hdu
  have hu_ge : n ≤ u := by
    by_contra hlt
    have := Circuit.getD_rawDepthTable_input n C.code.1 (Nat.lt_of_not_ge hlt)
    dsimp only [hofDT] at hdu; omega
  have hgu : u - n < C.code.1.length := by omega
  have heq : n + (u - n) = u := by omega
  have hb := hprev.bundleOk (u - n) hgu (by omega) (by rw [heq, hdu]; omega)
  have htP : (if m + 1 = 1 then 1 else hofLayerPrecision (hofK C) (hofE C) (d - m)) =
      hofLayerPrecision (hofK C) (hofE C) (d - m) := ite_eq_right (by omega)
  rw [heq] at hb; dsimp only
  exact ⟨(hb.2.2 x).1, by rw [htP]; exact (hb.2.2 x).2⟩

private theorem hofEmitLayer_step_W_cond {d n m : ℕ}
    {C : Circuit IntThreshold.signature n 1} (hm1 : m + 1 ≤ d) :
    let ℓ := m + 1
    let tCur := hofLayerPrecision (hofK C) (hofE C) (d - ℓ)
    let tPrev := if ℓ = 1 then 1 else hofLayerPrecision (hofK C) (hofE C) (d - m)
    let errMargin := if ℓ = 1 then 0 else hofLayerWeightCap (hofK C) (hofE C) (d - ℓ) * hofE C
    (ℓ = 1 ∧ tPrev = 1 ∧ errMargin = 0) ∨
      (2 ≤ ℓ ∧
        errMargin = hofK C * Nat.chebyshevPrimeBound (hofPrimeFloor (hofK C) + tCur) * hofE C ∧
        2 * (hofK C * Nat.chebyshevPrimeBound (hofPrimeFloor (hofK C) + tCur)) *
          hofE C + 1 ≤ tPrev) := by
  by_cases h1 : m + 1 = 1
  · exact Or.inl ⟨h1, by simp [h1], by simp [h1]⟩
  · refine Or.inr ⟨by omega, by simp only [h1, ↓reduceIte, hofLayerWeightCap], ?_⟩
    simp only [h1, ↓reduceIte, show d - m = d - (m + 1) + 1 by omega]
    exact hofLayerPrecision_step_ge (hofK C) (hofE C) (d - (m + 1))

private abbrev hofStepCollapseBlocks (d : ℕ) {n : ℕ}
    (C : Circuit IntThreshold.signature n 1) (m : ℕ) : List (List (Threshold.Op × List ℕ)) :=
  (List.range C.code.1.length).map fun g =>
    if 2 ≤ m + 1 ∧ (hofDT C).getD (n + g) 0 = m + 1 - 1 then
      let b := (hofSt d C m).bundleTab.getD (n + g) (0, 0)
      [(.threshold (2 * b.snd) (b.snd + hofE C + 1),
        (List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx),
       (.threshold (2 * b.snd) (b.snd - hofE C),
        (List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx + 1)]
    else []

private abbrev hofStepBundleBlocks (d : ℕ) {n : ℕ}
    (C : Circuit IntThreshold.signature n 1) (m : ℕ) : List (List (Threshold.Op × List ℕ)) :=
  C.code.1.zipIdx.map fun ((op, ws), g) =>
    if (hofDT C).getD (n + g) 0 = m + 1 then
      hofEmitGateBundle (m + 1) (hofB C) (hofLayerPrecision (hofK C) (hofE C) (d - (m + 1)))
        (if m + 1 = 1 then 1 else hofLayerPrecision (hofK C) (hofE C) (d - m))
        (if m + 1 = 1 then 0 else hofLayerWeightCap (hofK C) (hofE C) (d - (m + 1)) * hofE C)
        (hofDT C) (hofSt d C m).exactTab (hofSt d C m).bundleTab op ws
    else []

private abbrev hofMaxGateFanIn (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1) : ℕ :=
  let tMax := hofLayerPrecision (hofK C) (hofE C) d
  let pMax := Nat.chebyshevPrimeBound (hofPrimeFloor (hofK C) + tMax)
  max 1 (2 * hofK C * pMax * tMax * hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2)

private theorem hofSt_accGates_succ (d : ℕ) {n : ℕ}
    (C : Circuit IntThreshold.signature n 1) (m : ℕ) :
    (hofSt d C (m + 1)).accGates =
      (hofSt d C m).accGates ++
        ((hofStepCollapseBlocks d C m).flatten ++ (hofStepBundleBlocks d C m).flatten) := by
  simp only [hofSt, hofEmitLayers, hofEmitLayer, hofStepCollapseBlocks, hofStepBundleBlocks,
    List.append_assoc]

private theorem hof_eval_collapsed_pos {bSnd E t : ℕ} {raw : ℕ} {v : Bool}
    (h1 : bSnd + t * v.toNat ≤ raw) (h2 : raw ≤ bSnd + t * v.toNat + E) (ht : E + 1 ≤ t) :
    decide (bSnd + E + 1 ≤ raw) = v := by
  cases v <;> simp at h1 h2 ⊢ <;> omega

private theorem hof_eval_collapsed_neg {bSnd E t raw posRaw : ℕ} {v : Bool}
    (hpair : raw + posRaw = 2 * bSnd)
    (h1 : bSnd + t * v.toNat ≤ posRaw) (h2 : posRaw ≤ bSnd + t * v.toNat + E)
    (ht : E + 1 ≤ t) :
    decide (bSnd - E ≤ raw) = !v := by
  cases v <;> simp at h1 h2 ⊢ <;> omega

private theorem hofEmitLayer_step_col_props {d n m : ℕ}
    {C : Circuit IntThreshold.signature n 1} (hprev : HofLayerInv d C m) :
    ∀ g ∈ (hofStepCollapseBlocks d C m).flatten,
      g.2.length = Threshold.signature.Arity g.1 ∧
      (∀ w ∈ g.2, w < n + (hofSt d C m).accGates.length) ∧ Threshold.thresholdCost g.1 = 1 := by
  intro gate hgate
  simp only [List.mem_flatten, List.mem_map, List.mem_range] at hgate
  obtain ⟨blk, ⟨idx, hidx, rfl⟩, hmem⟩ := hgate
  by_cases hcond : 2 ≤ m + 1 ∧ (hofDT C).getD (n + idx) 0 = m + 1 - 1
  · simp only [hcond, and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hb := (hprev.bundleOk idx hidx (by omega) (by omega)).2.1
    rcases hmem with rfl | rfl
    · exact ⟨by simp, fun _ hw => mem_hofPosLane_lt hb hw, rfl⟩
    · refine ⟨by simp, fun w hw => ?_, rfl⟩
      simp only [List.mem_map, List.mem_range] at hw; obtain ⟨j, hj, rfl⟩ := hw; omega
  · simp only [hcond, ↓reduceIte] at hmem; cases hmem

private theorem hofEmitLayer_step_bun_props {d n m : ℕ}
    {C : Circuit IntThreshold.signature n 1} (hprev : HofLayerInv d C m) :
    ∀ g ∈ (hofStepBundleBlocks d C m).flatten,
      g.2.length = Threshold.signature.Arity g.1 ∧
      (∀ w ∈ g.2, w < n + (hofSt d C m).accGates.length) ∧
      Threshold.thresholdCost g.1 = 1 ∧ g.2.length ≤ hofMaxGateFanIn d C := by
  intro gate hgate
  simp only [List.mem_flatten, List.mem_map] at hgate
  obtain ⟨blk, ⟨⟨⟨op, ws⟩, gidx⟩, hentry, rfl⟩, hmem⟩ := hgate
  obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hentry
  have hj' : j < C.code.1.length := by simpa using hj
  simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hjeq
  rcases hjeq with ⟨hge, rfl⟩
  by_cases hdep : (hofDT C).getD (n + j) 0 = m + 1
  · simp only [hdep, ↓reduceIte] at hmem
    have hgm : (op, ws) ∈ C.code.1 := hge ▸ List.getElem_mem hj'
    obtain ⟨har, hwlt, htc, hfan⟩ := hofEmitGateBundle_wf_and_fanIn
      (by
        have := (C.isCodeFrom_code.getElem j hj').1
        rwa [hge] at this)
      (arity_le_hofRawMaxFanIn hgm)
      (fun u hu => by
        have := (C.isCodeFrom_code.getElem j hj').2 u (by
          rw [hge]
          exact hu)
        omega)
      (fun u hu => by
        have := Circuit.getD_rawDepthTable_wire_lt n C.code.1 hj'
          (by
            rw [hge]
            exact hu)
          ((C.isCodeFrom_code.getElem j hj').2 u (by
            rw [hge]
            exact hu))
        dsimp only [hofDT] at hdep ⊢
        omega)
      (fun u hu hd =>
        let h := hprev.exactOk u hu (by simpa using hd)
        ⟨h.1, h.2.1⟩)
      (hofEmitLayer_bundleBounds_at hprev) gate hmem
    refine ⟨har, hwlt, htc, hfan.trans ?_⟩
    set K := hofK C
    set Jmax := hofShiftCount K (hofB C)
    set tCur := hofLayerPrecision K (hofE C) (d - (m + 1))
    set tPrev := if m + 1 = 1 then 1 else hofLayerPrecision K (hofE C) (d - m)
    set tMax := hofLayerPrecision K (hofE C) d
    have htCur_le : tCur ≤ tMax := hofLayerPrecision_mono (Nat.sub_le d (m + 1))
    have htPrev_le : tPrev ≤ tMax := by
      dsimp only [tPrev]
      split_ifs
      · exact (by omega : 1 ≤ hofE C + 1).trans (hofLayerPrecision_ge K (hofE C) d)
      · exact hofLayerPrecision_mono (Nat.sub_le d m)
    have hp_le := Nat.chebyshevPrimeBound_mono (Nat.add_le_add_left htCur_le (hofPrimeFloor K))
    have hmax_le : max tPrev (2 * tPrev * Jmax * (K + 1) ^ 2) ≤ 2 * tMax * Jmax * (K + 1) ^ 2 := by
      have hJpos : 1 ≤ Jmax := by
        unfold Jmax hofShiftCount
        omega
      have h2 : 2 * tPrev * Jmax * (K + 1) ^ 2 ≤ 2 * tMax * Jmax * (K + 1) ^ 2 := by gcongr
      have h1 : 1 ≤ 2 * Jmax * (K + 1) ^ 2 :=
        Nat.mul_pos (Nat.mul_pos (by omega) hJpos) (Nat.pow_pos (Nat.succ_pos K))
      exact max_le (((Nat.le_mul_of_pos_right tPrev h1).trans_eq (by ring)).trans h2) h2
    calc K * Nat.chebyshevPrimeBound (hofPrimeFloor K + tCur) *
          max tPrev (2 * tPrev * Jmax * (K + 1) ^ 2)
        ≤ K * Nat.chebyshevPrimeBound (hofPrimeFloor K + tMax) *
            (2 * tMax * Jmax * (K + 1) ^ 2) := by
          gcongr
      _ = 2 * K * Nat.chebyshevPrimeBound (hofPrimeFloor K + tMax) *
            tMax * Jmax * (K + 1) ^ 2 := by ring
      _ ≤ hofMaxGateFanIn d C := le_max_right _ _
  · simp only [hdep, ↓reduceIte] at hmem
    cases hmem

private theorem hofEmitLayer_step_gate_props {d n m : ℕ}
    {C : Circuit IntThreshold.signature n 1} (hprev : HofLayerInv d C m) :
    (∀ g ∈ (hofStepCollapseBlocks d C m).flatten ++ (hofStepBundleBlocks d C m).flatten,
      g.2.length = Threshold.signature.Arity g.1 ∧
      (∀ w ∈ g.2, w < n + (hofSt d C m).accGates.length) ∧
      Threshold.thresholdCost g.1 = 1) ∧
    (∀ g ∈ (hofStepBundleBlocks d C m).flatten, g.2.length ≤ hofMaxGateFanIn d C) := by
  have hcol := hofEmitLayer_step_col_props hprev
  have hbun := hofEmitLayer_step_bun_props hprev
  refine ⟨fun g hg => ?_, fun g hg => (hbun g hg).2.2.2⟩
  rcases List.mem_append.mp hg with h | h
  · exact hcol g h
  · have h' := hbun g h; exact ⟨h'.1, h'.2.1, h'.2.2.1⟩

private theorem evalCode_step_at_offset {d n m : ℕ} {C : Circuit IntThreshold.signature n 1}
    (hprev : HofLayerInv d C m) (x : BitString n)
    {off : ℕ} {gate : Threshold.Op × List ℕ}
    (hget : ((hofStepCollapseBlocks d C m).flatten ++ (hofStepBundleBlocks d C m).flatten)[off]? =
      some gate) :
    let evPrev := evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C m).accGates
    (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C (m + 1)).accGates).getD
        (n + (hofSt d C m).accGates.length + off) false =
      Threshold.interpretation gate.1
        (fun a => gate.2[a.val]?.elim false (evPrev.getD · false)) := by
  intro evPrev
  have hev_len : evPrev.length = n + (hofSt d C m).accGates.length := by
    rw [length_evalCode, List.length_ofFn]
  rw [hofSt_accGates_succ, evalCode_append,
    evalCode_layer Threshold.interpretation false evPrev _ fun g hg w hw =>
      hev_len.symm ▸ ((hofEmitLayer_step_gate_props hprev).1 g hg).2.1 w hw,
    List.getD_append_right _ _ _ _ (by rw [hev_len]; omega), hev_len, Nat.add_sub_cancel_left,
    List.getD_eq_getElem?_getD, List.getElem?_map, hget]
  rfl

private theorem hofEmitLayers_inv_step_exactOk {d n m : ℕ}
    {C : Circuit IntThreshold.signature n 1} (hprev : HofLayerInv d C m) :
    ∀ u < n + C.code.1.length,
      ((hofDT C).getD u 0 = 0 ∨ (1 ≤ (hofDT C).getD u 0 ∧ (hofDT C).getD u 0 + 1 ≤ m + 1)) →
      ((hofSt d C (m + 1)).exactTab.getD u (0, 0)).fst < n + (hofSt d C (m + 1)).accGates.length ∧
      ((hofSt d C (m + 1)).exactTab.getD u (0, 0)).snd < n + (hofSt d C (m + 1)).accGates.length ∧
      ∀ x : BitString n,
        (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C (m + 1)).accGates).getD
          ((hofSt d C (m + 1)).exactTab.getD u (0, 0)).fst false =
          (evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD u false ∧
        (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C (m + 1)).accGates).getD
          ((hofSt d C (m + 1)).exactTab.getD u (0, 0)).snd false =
          !(evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD u false := by
  set st := hofSt d C m
  set ℓ := m + 1
  set startCollapse := n + st.accGates.length
  set collapseBlocks := hofStepCollapseBlocks d C m
  set collapseBases := hofPrefixSums startCollapse (collapseBlocks.map List.length)
  have hacc_eq := hofSt_accGates_succ d C m
  have hlen_pre : (st.exactTab.take n).length = n := by
    rw [List.length_take, hprev.exactLen, Nat.min_eq_left (Nat.le_add_right _ _)]
  have hle_acc : st.accGates.length ≤ (hofSt d C (m + 1)).accGates.length := by
    rw [hacc_eq, List.length_append]
    exact Nat.le_add_right _ _
  intro u hu hdep
  have hkeepPrev
      (hdep' : (hofDT C).getD u 0 = 0 ∨ (1 ≤ (hofDT C).getD u 0 ∧ (hofDT C).getD u 0 + 1 ≤ m)) :
      (st.exactTab.getD u (0, 0)).fst < n + (hofSt d C (m + 1)).accGates.length ∧
      (st.exactTab.getD u (0, 0)).snd < n + (hofSt d C (m + 1)).accGates.length ∧
      ∀ x : BitString n,
        (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C (m + 1)).accGates).getD
          (st.exactTab.getD u (0, 0)).fst false =
          (evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD u false ∧
        (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C (m + 1)).accGates).getD
          (st.exactTab.getD u (0, 0)).snd false =
          !(evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD u false := by
    have hprevU := hprev.exactOk u hu hdep'
    refine ⟨lt_of_lt_of_le hprevU.1 (Nat.add_le_add_left hle_acc n),
      lt_of_lt_of_le hprevU.2.1 (Nat.add_le_add_left hle_acc n), fun x => ?_⟩
    set evPrev := evalCode Threshold.interpretation false (List.ofFn x) st.accGates
    have hlen_ev : evPrev.length = n + st.accGates.length := by
      rw [length_evalCode, List.length_ofFn]
    rw [hacc_eq, evalCode_append,
      getD_evalCode_of_lt (x := evPrev) _ _ _ (hlen_ev.symm ▸ hprevU.1),
      getD_evalCode_of_lt (x := evPrev) _ _ _ (hlen_ev.symm ▸ hprevU.2.1)]
    exact hprevU.2.2 x
  by_cases hu_lt_n : u < n
  · rw [show (hofSt d C (m + 1)).exactTab.getD u (0, 0) = st.exactTab.getD u (0, 0) by
      change (st.exactTab.take n ++ _).getD u (0, 0) = _
      rw [List.getD_append _ _ _ _ (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt hu_lt_n, ← List.getD_eq_getElem?_getD]]
    exact hkeepPrev (Or.inl (Circuit.getD_rawDepthTable_input n C.code.1 hu_lt_n))
  · set g := u - n
    have hg_lt : g < C.code.1.length := by omega
    have hu_eq : n + g = u := by omega
    rw [show (hofSt d C (m + 1)).exactTab.getD u (0, 0) =
        if 2 ≤ ℓ ∧ (hofDT C).getD u 0 = ℓ - 1 then
          (collapseBases.getD g 0, collapseBases.getD g 0 + 1)
        else st.exactTab.getD u (0, 0) by
      change (st.exactTab.take n ++ _).getD u (0, 0) = _
      rw [List.getD_append_right _ _ _ _ (by omega), hlen_pre, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simpa using hg_lt), Option.getD_some]
      simp [g, hu_eq, ℓ, collapseBases, startCollapse, collapseBlocks, st]]
    by_cases hcol : 2 ≤ ℓ ∧ (hofDT C).getD u 0 = ℓ - 1
    · rw [ite_eq_left hcol]
      have hb := hprev.bundleOk g hg_lt (by omega) (hu_eq.symm ▸ hcol.2)
      set b := st.bundleTab.getD u (0, 0)
      set offG := ((collapseBlocks.map List.length).take g).sum
      have hblk_g : collapseBlocks[g]'(by simp [collapseBlocks, hg_lt]) =
          [(.threshold (2 * b.snd) (b.snd + hofE C + 1),
              (List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx),
           (.threshold (2 * b.snd) (b.snd - hofE C),
              (List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx + 1)] := by
        simp only [collapseBlocks, hofStepCollapseBlocks, List.getElem_map, List.getElem_range,
          hu_eq, hcol, and_self, ↓reduceIte, ℓ, st, b]
      have hbase_eq : collapseBases.getD g 0 = startCollapse + offG :=
        getD_hofPrefixSums startCollapse _ (by simp [collapseBlocks, hg_lt])
      have hbound : offG + 2 ≤ (hofStepCollapseBlocks d C m).flatten.length := by
        have h := prefixSum_add_length_le_flatten collapseBlocks (g := g)
          (by simp [collapseBlocks, hg_lt])
        rw [hblk_g, List.length_cons, List.length_singleton] at h
        exact h
      have hbase_lt : collapseBases.getD g 0 + 1 < n + (hofSt d C (m + 1)).accGates.length := by
        rw [hacc_eq, List.length_append, List.length_append, hbase_eq]
        dsimp only [startCollapse, st] at hbound ⊢
        omega
      refine ⟨Nat.lt_of_succ_lt hbase_lt, hbase_lt, fun x => ?_⟩
      set evPrev := evalCode Threshold.interpretation false (List.ofFn x) st.accGates
      have htM_ge := hofLayerPrecision_ge (hofK C) (hofE C) (d - m)
      have hbm := hb.2.2 x
      rw [hu_eq] at hb hbm
      have hev0 := evalCode_step_at_offset (off := offG) hprev x (by
        rw [List.getElem?_append_left (by omega)]
        simpa [hblk_g] using getElem?_flatten_block collapseBlocks (i := g) (r := 0)
          (by simp [collapseBlocks, hg_lt]) (by simp [hblk_g]))
      have hev1 := evalCode_step_at_offset (off := offG + 1) hprev x (by
        rw [List.getElem?_append_left (by omega)]
        simpa [hblk_g] using getElem?_flatten_block collapseBlocks (i := g) (r := 1)
          (by simp [collapseBlocks, hg_lt]) (by simp [hblk_g]))
      rw [hbase_eq, show startCollapse + offG = n + st.accGates.length + offG from rfl,
        show n + st.accGates.length + offG + 1 = n + st.accGates.length + (offG + 1) by omega,
        hev0, hev1, eval_threshold_rangeMap, eval_threshold_rangeMap]
      have hpair := sum_map_toNat_neg_pair evPrev b.fst b.snd hbm.1
      simp only [List.map_map, Function.comp_def] at hpair
      exact ⟨hof_eval_collapsed_pos hbm.2.1 hbm.2.2 htM_ge,
        hof_eval_collapsed_neg hpair hbm.2.1 hbm.2.2 htM_ge⟩
    · rw [ite_eq_right hcol]
      exact hkeepPrev (by omega)

private theorem hofEmitLayers_inv_step_bundleOk {d n m : ℕ}
    {C : Circuit IntThreshold.signature n 1} (hprev : HofLayerInv d C m) (hm1 : m + 1 ≤ d) :
    ∀ g (hg : g < C.code.1.length), 1 ≤ m + 1 → (hofDT C).getD (n + g) 0 = m + 1 →
      ((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).snd =
        hofLayerPrecision (hofK C) (hofE C) (d - (m + 1)) *
          hofShiftCount C.code.1[g].1.arity (hofB C) * (C.code.1[g].1.arity + 1) ^ 2 ∧
      ((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).fst +
          4 * ((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).snd ≤
        n + (hofSt d C (m + 1)).accGates.length ∧
      ∀ x : BitString n,
        (∀ idx < 2 * ((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).snd,
          (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C (m + 1)).accGates).getD
            (((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).fst + 2 * idx + 1) false =
            !(evalCode Threshold.interpretation false (List.ofFn x)
                (hofSt d C (m + 1)).accGates).getD
              (((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).fst + 2 * idx) false) ∧
        (((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).snd +
            hofLayerPrecision (hofK C) (hofE C) (d - (m + 1)) *
              ((evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD
                (n + g) false).toNat ≤
          ((List.range (2 * ((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).snd)).map fun idx =>
            ((evalCode Threshold.interpretation false (List.ofFn x)
              (hofSt d C (m + 1)).accGates).getD
              (((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).fst + 2 * idx)
              false).toNat).sum ∧
         ((List.range (2 * ((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).snd)).map fun idx =>
            ((evalCode Threshold.interpretation false (List.ofFn x)
              (hofSt d C (m + 1)).accGates).getD
              (((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).fst + 2 * idx)
              false).toNat).sum ≤
          ((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).snd +
            hofLayerPrecision (hofK C) (hofE C) (d - (m + 1)) *
              ((evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD
                (n + g) false).toNat + hofE C) := by
  set st := hofSt d C m; set ℓ := m + 1
  set tCur := hofLayerPrecision (hofK C) (hofE C) (d - ℓ)
  set tPrev := if ℓ = 1 then 1 else hofLayerPrecision (hofK C) (hofE C) (d - m)
  set errMargin := if ℓ = 1 then 0 else hofLayerWeightCap (hofK C) (hofE C) (d - ℓ) * hofE C
  set collapseFlat := (hofStepCollapseBlocks d C m).flatten
  set startBundle := n + st.accGates.length + collapseFlat.length
  set bundleBlocks := hofStepBundleBlocks d C m
  set bundleBases := hofPrefixSums startBundle (bundleBlocks.map List.length)
  intro g hg _ hdep
  set op := C.code.1[g].1; set ws := C.code.1[g].2
  set off := tCur * hofShiftCount op.arity (hofB C) * (op.arity + 1) ^ 2
  have hbun_entry :
      (hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0) = (bundleBases.getD g 0, off) := by
    change (List.replicate n (0, 0) ++ _).getD (n + g) (0, 0) = _
    rw [List.getD_append_right _ _ _ _ (by simp), List.length_replicate, Nat.add_sub_cancel_left,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hg]), Option.getD_some]
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, hdep, ℓ, ↓reduceIte, off, op]
    rfl
  have hblk_g : bundleBlocks[g]'(by simp [bundleBlocks, hg]) =
      hofEmitGateBundle ℓ (hofB C) tCur tPrev errMargin
        (hofDT C) st.exactTab st.bundleTab op ws := by
    simp only [bundleBlocks, hofStepBundleBlocks, List.getElem_map, List.getElem_zipIdx,
      Nat.zero_add, hdep, ↓reduceIte, ℓ, tCur, tPrev, errMargin, st, op, ws]
  have hblk_len : (bundleBlocks[g]'(by simp [bundleBlocks, hg])).length = 4 * off :=
    hblk_g ▸ length_hofEmitGateBundle ℓ (hofB C) tCur tPrev errMargin
      (hofDT C) st.exactTab st.bundleTab op ws
  have hbase_eq :
      bundleBases.getD g 0 = startBundle + ((bundleBlocks.map List.length).take g).sum :=
    getD_hofPrefixSums startBundle _ (by simp [bundleBlocks, hg])
  have hbase_bound :=
    hblk_len ▸ prefixSum_add_length_le_flatten bundleBlocks (by simp [bundleBlocks, hg])
  rw [hbun_entry]
  refine ⟨rfl, by
      rw [hofSt_accGates_succ, List.length_append, List.length_append, hbase_eq]
      dsimp only [startBundle, collapseFlat, bundleBlocks, st] at *; omega, fun x => ?_⟩
  have hws_len : ws.length = op.arity := (C.isCodeFrom_code.getElem g hg).1
  have hgm : (op, ws) ∈ C.code.1 := List.getElem_mem hg
  have hprops := eval_hofEmitGateBundle hws_len (arity_le_hofRawMaxFanIn hgm)
    (intThresholdBitWidth_le_hofRawMaxBitWidth hgm)
    (hofCollisionBound_le_hofRawMaxCollision (hofB C) hgm)
    (fun u hu => by have := (C.isCodeFrom_code.getElem g hg).2 u hu; omega)
    (fun u hu => by
      have := Circuit.getD_rawDepthTable_wire_lt n C.code.1 hg hu
        ((C.isCodeFrom_code.getElem g hg).2 u hu)
      dsimp only [hofDT] at hdep ⊢; omega)
    (fun u hu hd => (hprev.exactOk u hu (by simpa [ℓ] using hd)).2.2 x)
    (hofEmitLayer_bundleEval_at hprev x) (hofEmitLayer_step_W_cond hm1)
  have hlookup (r : ℕ) (hr : r < 4 * off) :
      (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C (m + 1)).accGates).getD
        (bundleBases.getD g 0 + r) false =
      let gate := (hofEmitGateBundle ℓ (hofB C) tCur tPrev errMargin
        (hofDT C) st.exactTab st.bundleTab op ws).getD r (.not, [])
      Threshold.interpretation gate.1 (fun a => gate.2[a.val]?.elim false
        ((evalCode Threshold.interpretation false (List.ofFn x) st.accGates).getD · false)) := by
    have hstep := evalCode_step_at_offset hprev x
      (by rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
          exact getElem?_flatten_block bundleBlocks (by simp [bundleBlocks, hg])
            (hblk_len.symm ▸ hr))
    rw [hbase_eq, show startBundle + ((bundleBlocks.map List.length).take g).sum + r =
      n + st.accGates.length +
        (collapseFlat.length + (((bundleBlocks.map List.length).take g).sum + r)) by
      dsimp only [startBundle]; omega, hstep]
    rw [show (hofEmitGateBundle ℓ (hofB C) tCur tPrev errMargin
        (hofDT C) st.exactTab st.bundleTab op ws).getD r (.not, []) =
        (bundleBlocks[g]'(by simp [bundleBlocks, hg]))[r]'(hblk_len.symm ▸ hr) by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [← hblk_g, hblk_len]; exact hr), Option.getD_some]
      simp [hblk_g]]
  have horig_g :
      (evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD (n + g) false =
      IntThreshold.interpretation op (fun a =>
        (evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD
          (ws.getD a.val 0) false) := by
    have hg_ev := getD_evalCode IntThreshold.interpretation false (List.ofFn x)
      ((List.length_ofFn (f := x)).symm ▸ C.isCodeFrom_code) (List.getElem?_eq_getElem hg)
    rw [List.length_ofFn] at hg_ev; rw [hg_ev]
    congr 1; funext a
    have ha : a.val < C.code.1[g].2.length := hws_len.symm ▸ a.isLt
    simp [op, ws, List.getElem?_eq_getElem ha, List.getD_eq_getElem?_getD]
  refine ⟨fun idx hidx => ?_, ?_⟩
  · rw [show bundleBases.getD g 0 + 2 * idx + 1 = bundleBases.getD g 0 + (2 * idx + 1) by omega,
      hlookup (2 * idx + 1) (by omega), hlookup (2 * idx) (by omega)]
    exact hprops.1 idx hidx
  · rw [List.map_congr_left fun idx hidx => by
        have := List.mem_range.mp hidx; rw [hlookup (2 * idx) (by omega)], horig_g]
    exact hprops.2

private theorem hofSCol_succ {n : ℕ} (C : Circuit IntThreshold.signature n 1) (m : ℕ) :
    hofSCol C (m + 1) = hofSCol C m + ((List.range C.code.1.length).countP fun g =>
      decide (1 ≤ (hofDT C).getD (n + g) 0 ∧ (hofDT C).getD (n + g) 0 + 1 = m + 1)) :=
  countP_add_eq _ _ _ _ fun g _ => by
    generalize (hofDT C).getD (n + g) 0 = v
    by_cases h1 : 1 ≤ v ∧ v + 1 ≤ m
    · simp only [decide_eq_true h1, decide_eq_false (show ¬(1 ≤ v ∧ v + 1 = m + 1) by omega),
        decide_eq_true (show 1 ≤ v ∧ v + 1 ≤ m + 1 by omega)]
      rfl
    · by_cases h2 : 1 ≤ v ∧ v + 1 = m + 1
      · simp only [decide_eq_false h1, decide_eq_true h2,
          decide_eq_true (show 1 ≤ v ∧ v + 1 ≤ m + 1 by omega)]
        rfl
      · simp only [decide_eq_false h1, decide_eq_false h2,
          decide_eq_false (show ¬(1 ≤ v ∧ v + 1 ≤ m + 1) by omega)]
        rfl

private theorem hofSLe_succ {n : ℕ} (C : Circuit IntThreshold.signature n 1) (m : ℕ) :
    hofSLe C (m + 1) = hofSLe C m + ((List.range C.code.1.length).countP fun g =>
      decide ((hofDT C).getD (n + g) 0 = m + 1)) :=
  countP_add_eq _ _ _ _ fun g _ => by
    generalize (hofDT C).getD (n + g) 0 = v
    by_cases h1 : 1 ≤ v ∧ v ≤ m
    · simp only [decide_eq_true h1, decide_eq_false (show ¬(v = m + 1) by omega),
        decide_eq_true (show 1 ≤ v ∧ v ≤ m + 1 by omega)]
      rfl
    · by_cases h2 : v = m + 1
      · simp only [decide_eq_false h1, decide_eq_true h2,
          decide_eq_true (show 1 ≤ v ∧ v ≤ m + 1 by omega)]
        rfl
      · simp only [decide_eq_false h1, decide_eq_false h2,
          decide_eq_false (show ¬(1 ≤ v ∧ v ≤ m + 1) by omega)]
        rfl

private theorem sum_map_ite_eq_countP_mul (l : List ℕ) (p : ℕ → Bool) (c : ℕ) :
    (l.map fun g => if p g then c else 0).sum = l.countP p * c := by
  induction l with
  | nil => simp
  | cons a rest ih => cases hpa : p a <;> simp [hpa, ih, Nat.add_mul, Nat.add_comm]

private theorem hofStepCollapseBlocks_sum_le {d n m c : ℕ}
    (C : Circuit IntThreshold.signature n 1) (f : List (Threshold.Op × List ℕ) → ℕ)
    (hf0 : f [] = 0)
    (hf : ∀ g < C.code.1.length, 2 ≤ m + 1 → (hofDT C).getD (n + g) 0 = m + 1 - 1 →
      let b := (hofSt d C m).bundleTab.getD (n + g) (0, 0)
      f [(.threshold (2 * b.snd) (b.snd + hofE C + 1),
          (List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx),
         (.threshold (2 * b.snd) (b.snd - hofE C),
          (List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx + 1)] ≤ c) :
    ((hofStepCollapseBlocks d C m).map f).sum ≤
      ((List.range C.code.1.length).countP fun g =>
        decide (1 ≤ (hofDT C).getD (n + g) 0 ∧ (hofDT C).getD (n + g) 0 + 1 = m + 1)) * c := by
  rw [← sum_map_ite_eq_countP_mul]
  simp only [hofStepCollapseBlocks, List.map_map]
  refine List.sum_le_sum fun g hg => ?_
  dsimp only [Function.comp_apply]
  by_cases h : 2 ≤ m + 1 ∧ (hofDT C).getD (n + g) 0 = m + 1 - 1
  · rw [ite_eq_left h, decide_eq_true (by omega), ite_eq_left rfl]
    exact hf g (List.mem_range.mp hg) h.1 h.2
  · rw [ite_eq_right h, hf0]; exact Nat.zero_le _

private theorem length_hofStepBundleBlocks_flatten_le {d n m : ℕ}
    (C : Circuit IntThreshold.signature n 1) :
    (hofStepBundleBlocks d C m).flatten.length ≤
      ((List.range C.code.1.length).countP fun g => decide ((hofDT C).getD (n + g) 0 = m + 1)) *
        (4 * hofLayerPrecision (hofK C) (hofE C) d *
          hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2) := by
  rw [List.length_flatten, ← sum_map_ite_eq_countP_mul,
    show (hofStepBundleBlocks d C m).map List.length =
      (List.range C.code.1.length).map fun g =>
        if h : g < C.code.1.length then if (hofDT C).getD (n + g) 0 = m + 1 then
          4 * (hofLayerPrecision (hofK C) (hofE C) (d - (m + 1)) *
            hofShiftCount C.code.1[g].1.arity (hofB C) * (C.code.1[g].1.arity + 1) ^ 2)
        else 0 else 0
      from List.ext_getElem (by simp [hofStepBundleBlocks]) fun i _ hi₂ => by
        have hi : i < C.code.1.length := by simpa using hi₂
        simp only [hofStepBundleBlocks, List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
          List.getElem_range, hi, ↓reduceDIte]
        by_cases hd : (hofDT C).getD (n + i) 0 = m + 1
        · rw [ite_eq_left hd, ite_eq_left hd]; exact length_hofEmitGateBundle ..
        · rw [ite_eq_right hd, ite_eq_right hd]; rfl]
  refine List.sum_le_sum fun g hg => ?_
  have hg' := List.mem_range.mp hg
  simp only [hg', ↓reduceDIte]
  by_cases hdep : (hofDT C).getD (n + g) 0 = m + 1
  · rw [ite_eq_left hdep, decide_eq_true hdep, ite_eq_left rfl]
    have hk_le := arity_le_hofRawMaxFanIn (List.getElem_mem hg')
    have ht_le := hofLayerPrecision_mono (K := hofK C) (E := hofE C) (Nat.sub_le d (m + 1))
    have hsh_le := hofShiftCount_mono (B := hofB C) hk_le
    rw [← mul_assoc, ← mul_assoc]; gcongr
  · rw [ite_eq_right hdep]; exact Nat.zero_le _

private theorem hofEmitLayers_inv_step_sizeOk {d n m : ℕ}
    {C : Circuit IntThreshold.signature n 1} (hprev : HofLayerInv d C m) :
    (hofSt d C (m + 1)).accGates.length ≤
      n + hofSCol C (m + 1) * 2 +
        hofSLe C (m + 1) * (4 * hofLayerPrecision (hofK C) (hofE C) d *
          hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2) := by
  have hcol_len : (hofStepCollapseBlocks d C m).flatten.length ≤
      ((List.range C.code.1.length).countP fun g =>
        decide (1 ≤ (hofDT C).getD (n + g) 0 ∧ (hofDT C).getD (n + g) 0 + 1 = m + 1)) * 2 := by
    rw [List.length_flatten]
    exact hofStepCollapseBlocks_sum_le C List.length rfl fun _ _ _ _ => le_rfl
  have hbun_len := length_hofStepBundleBlocks_flatten_le (d := d) (m := m) C
  have hsCol_add := hofSCol_succ C m
  have hsLe_add := hofSLe_succ C m
  have hprevSz := hprev.sizeOk
  rw [hofSt_accGates_succ, List.length_append, List.length_append, hsCol_add, hsLe_add,
    Nat.add_mul, Nat.add_mul]
  omega

private theorem hofEmitLayers_inv_step_wireOk {d n m : ℕ}
    {C : Circuit IntThreshold.signature n 1} (hprev : HofLayerInv d C m) :
    ((hofSt d C (m + 1)).accGates.map fun g => Threshold.signature.Arity g.1).sum ≤
      n + hofSCol C (m + 1) * (4 * hofLayerPrecision (hofK C) (hofE C) d *
          hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2) +
        hofSLe C (m + 1) * (4 * hofLayerPrecision (hofK C) (hofE C) d *
          hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2 * hofMaxGateFanIn d C) := by
  have hgp := hofEmitLayer_step_gate_props hprev
  have hcol_wire : ((hofStepCollapseBlocks d C m).flatten.map fun g =>
        Threshold.signature.Arity g.1).sum ≤
      ((List.range C.code.1.length).countP fun g =>
        decide (1 ≤ (hofDT C).getD (n + g) 0 ∧ (hofDT C).getD (n + g) 0 + 1 = m + 1)) *
          (4 * hofLayerPrecision (hofK C) (hofE C) d *
            hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2) := by
    rw [List.map_flatten, List.sum_flatten, List.map_map]
    refine hofStepCollapseBlocks_sum_le C (fun blk => (blk.map fun g =>
        Threshold.signature.Arity g.1).sum) rfl fun g hg' hℓ hdep => ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Threshold.Op.arity]
    have hb := hprev.bundleOk g hg' (by omega) (by omega)
    have hk_le := arity_le_hofRawMaxFanIn (List.getElem_mem hg')
    have ht_le := hofLayerPrecision_mono (K := hofK C) (E := hofE C) (Nat.sub_le d m)
    have hsh_le := hofShiftCount_mono (B := hofB C) hk_le
    have hoff_le : ((hofSt d C m).bundleTab.getD (n + g) (0, 0)).snd ≤
        hofLayerPrecision (hofK C) (hofE C) d *
          hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2 := by
      rw [hb.1]; gcongr
    nlinarith only [hoff_le]
  have hbun_wire : ((hofStepBundleBlocks d C m).flatten.map fun g =>
        Threshold.signature.Arity g.1).sum ≤
      ((List.range C.code.1.length).countP fun g => decide ((hofDT C).getD (n + g) 0 = m + 1)) *
        (4 * hofLayerPrecision (hofK C) (hofE C) d *
          hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2 * hofMaxGateFanIn d C) :=
    (List.sum_le_sum (f := fun g => Threshold.signature.Arity g.1)
        (g := fun _ => hofMaxGateFanIn d C)
        fun g hg => (hgp.1 g (List.mem_append_right _ hg)).1 ▸ hgp.2 g hg).trans <|
      (by simp only [List.map_const', List.sum_replicate, smul_eq_mul] :
          ((hofStepBundleBlocks d C m).flatten.map fun _ => hofMaxGateFanIn d C).sum =
            (hofStepBundleBlocks d C m).flatten.length * hofMaxGateFanIn d C).trans_le
        (by rw [← Nat.mul_assoc]
            exact Nat.mul_le_mul_right _ (length_hofStepBundleBlocks_flatten_le C))
  have hsCol_add := hofSCol_succ C m
  have hsLe_add := hofSLe_succ C m
  have hprevWr := hprev.wireOk
  rw [hofSt_accGates_succ, List.map_append, List.sum_append, List.map_append, List.sum_append,
    hsCol_add, hsLe_add, Nat.add_mul, Nat.add_mul]
  dsimp only [hofMaxGateFanIn] at hprevWr hcol_wire hbun_wire ⊢
  omega

private theorem hofEmitLayers_inv (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1) :
    ∀ m ≤ d, HofLayerInv d C m := by
  intro m; induction m with
  | zero => intro _; exact hofEmitLayers_inv_zero d C
  | succ m ih =>
    intro hm1
    have hprev := ih (by omega)
    have hgp := (hofEmitLayer_step_gate_props hprev).1
    refine ⟨?_, ?_, ?_, ?_, ?_, hofEmitLayers_inv_step_exactOk hprev,
      hofEmitLayers_inv_step_bundleOk hprev hm1, hofEmitLayers_inv_step_sizeOk hprev,
      hofEmitLayers_inv_step_wireOk hprev⟩
    · rw [hofSt_accGates_succ, Program.isCodeFrom_append]
      exact ⟨hprev.wf, Program.isCodeFrom_of_forall fun g hg =>
        ⟨(hgp g hg).1, fun w hw => by simpa only [zero_add] using (hgp g hg).2.1 w hw⟩⟩
    · rw [hofSt_accGates_succ, evalCode_append]
      exact le_of_mem_evalCode_depth_layer (σ := Threshold.signature) (D := m) (c := 1)
        Threshold.thresholdCost _ _
        (fun g hg w hw => by rw [length_evalCode, List.length_replicate]; exact (hgp g hg).2.1 w hw)
        hprev.tdepth fun g hg => (hgp g hg).2.2.le
    · rw [hofSt_accGates_succ, evalCode_append]
      exact le_of_mem_evalCode_depth_layer (σ := Threshold.signature) (D := m + 1) (c := 1)
        (1 : Threshold.Op → ℕ) _ _
        (fun g hg w hw => by rw [length_evalCode, List.length_replicate]; exact (hgp g hg).2.1 w hw)
        hprev.rdepth fun _ _ => le_rfl
    · change ((hofSt d C m).exactTab.take n ++ _).length = n + C.code.1.length
      rw [List.length_append, List.length_take, hprev.exactLen,
        Nat.min_eq_left (Nat.le_add_right _ _), List.length_map, List.length_range]
    · change (List.replicate n (0, 0) ++ _).length = n + C.code.1.length
      rw [List.length_append, List.length_replicate, List.length_map, List.length_zipIdx]

private theorem hofOutWire_eq_and_lt {n : ℕ} (C : Circuit IntThreshold.signature n 1) :
    C.code.2.getD 0 0 = (C.outputs 0).toNat ∧ C.code.2.getD 0 0 < n + C.code.1.length := by
  have heq : C.code.2.getD 0 0 = (C.outputs 0).toNat := by
    change (List.ofFn fun j : Fin 1 => (C.outputs j).toNat).getD 0 0 = _
    rw [List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero]
  exact ⟨heq, heq ▸ C.toNat_outputs_lt 0⟩

private theorem hofOutWire_bundleOk {d n : ℕ} (C : Circuit IntThreshold.signature n 1)
    (hinv : HofLayerInv d C d) (h0 : (hofDT C).getD (C.code.2.getD 0 0) 0 ≠ 0)
    (hdd : (hofDT C).getD (C.code.2.getD 0 0) 0 = d) :
    let outWire := C.code.2.getD 0 0
    ∃ hg : outWire - n < C.code.1.length,
      ((hofSt d C d).bundleTab.getD outWire (0, 0)).snd =
        hofLayerPrecision (hofK C) (hofE C) (d - d) *
          hofShiftCount C.code.1[outWire - n].1.arity (hofB C) *
          (C.code.1[outWire - n].1.arity + 1) ^ 2 ∧
      ((hofSt d C d).bundleTab.getD outWire (0, 0)).fst +
          4 * ((hofSt d C d).bundleTab.getD outWire (0, 0)).snd ≤
        n + (hofSt d C d).accGates.length ∧
      ∀ x : BitString n,
        (∀ idx < 2 * ((hofSt d C d).bundleTab.getD outWire (0, 0)).snd,
          (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C d).accGates).getD
            (((hofSt d C d).bundleTab.getD outWire (0, 0)).fst + 2 * idx + 1) false =
            !(evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C d).accGates).getD
              (((hofSt d C d).bundleTab.getD outWire (0, 0)).fst + 2 * idx) false) ∧
        (((hofSt d C d).bundleTab.getD outWire (0, 0)).snd +
            hofLayerPrecision (hofK C) (hofE C) (d - d) *
              ((evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD
                outWire false).toNat ≤
          ((List.range (2 * ((hofSt d C d).bundleTab.getD outWire (0, 0)).snd)).map fun idx =>
              ((evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C d).accGates).getD
                (((hofSt d C d).bundleTab.getD outWire (0, 0)).fst + 2 * idx) false).toNat).sum ∧
         ((List.range (2 * ((hofSt d C d).bundleTab.getD outWire (0, 0)).snd)).map fun idx =>
              ((evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C d).accGates).getD
                (((hofSt d C d).bundleTab.getD outWire (0, 0)).fst + 2 * idx) false).toNat).sum ≤
          ((hofSt d C d).bundleTab.getD outWire (0, 0)).snd +
            hofLayerPrecision (hofK C) (hofE C) (d - d) *
              ((evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD
                outWire false).toNat + hofE C) := by
  have hout_lt := (hofOutWire_eq_and_lt C).2
  have hout_ge : n ≤ C.code.2.getD 0 0 := by
    by_contra hlt
    exact h0 (Circuit.getD_rawDepthTable_input n C.code.1 (by omega))
  have hg : C.code.2.getD 0 0 - n < C.code.1.length := by omega
  have heq : n + (C.code.2.getD 0 0 - n) = C.code.2.getD 0 0 := by omega
  have hb := hinv.bundleOk (C.code.2.getD 0 0 - n) hg (by omega) (by rw [heq]; exact hdd)
  rw [heq] at hb; exact ⟨hg, hb⟩

private theorem isSome_ofCode_compileIntThrCode (d : ℕ)
    (c : Σ n, Circuit IntThreshold.signature n 1) :
    (Circuit.ofCode (σ := Threshold.signature) c.fst 1
      (compileIntThrCode d c.fst c.snd.code.fst c.snd.code.snd)).isSome := by
  rcases c with ⟨n, C⟩
  rw [Circuit.isSome_ofCode_iff]
  dsimp only [compileIntThrCode]
  set outWire := C.code.2.getD 0 0
  set outDepth := (hofDT C).getD outWire 0
  have hout_lt := (hofOutWire_eq_and_lt C).2
  have hconstF : Program.IsCodeFrom Threshold.signature n 0 [((Threshold.Op.threshold 0 1), [])] ∧
      ([n] : List ℕ).length = 1 ∧ ∀ i ∈ ([n] : List ℕ), i < n + 1 :=
    ⟨⟨⟨rfl, fun _ h => by simp at h⟩, trivial⟩, rfl,
      fun i hi => by rw [List.mem_singleton.mp hi]; omega⟩
  by_cases hgt : d < outDepth
  · rw [ite_eq_left hgt]
    exact hconstF
  · rw [ite_eq_right hgt]
    by_cases h0 : outDepth = 0
    · rw [ite_eq_left h0]
      by_cases hlt : outWire < n
      · rw [ite_eq_left hlt]
        exact ⟨trivial, rfl, fun i hi => by rw [List.mem_singleton.mp hi]; omega⟩
      · rw [ite_eq_right hlt]
        exact hconstF
    · rw [ite_eq_right h0]
      have hinv := hofEmitLayers_inv d C d le_rfl
      by_cases hd : outDepth = d
      · rw [ite_eq_left hd]
        obtain ⟨_, hb⟩ := hofOutWire_bundleOk C hinv h0 hd
        refine ⟨(Program.isCodeFrom_append 0 _ _).mpr
            ⟨hinv.wf, ⟨⟨by simp, fun _ hw => by
              rw [zero_add]; exact mem_hofPosLane_lt hb.2.1 hw⟩, trivial⟩⟩,
          rfl, fun i hi => by rw [List.mem_singleton.mp hi, List.length_append]; simp⟩
      · rw [ite_eq_right hd]
        have hex := hinv.exactOk outWire hout_lt (Or.inr ⟨by omega, by omega⟩)
        exact ⟨hinv.wf, rfl, fun i hi => by rw [List.mem_singleton.mp hi]; exact hex.1⟩

/-- Compiled depth-`d` unweighted threshold circuit for a fixed input arity `n`. -/
def compileIntThrDepthCircuit (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1) :
    Circuit Threshold.signature n 1 :=
  (Circuit.ofCode (σ := Threshold.signature) n 1
    (compileIntThrCode d n C.code.fst C.code.snd)).get
    (isSome_ofCode_compileIntThrCode d ⟨n, C⟩)

/-- Executable DAG-shared depth-`d` Hofmeister compiler from `IntThreshold.signature` to unweighted
`Threshold.signature` (falling back to constant `false` on `depth > d`). -/
@[expose] def compileIntThrDepth (d : ℕ) (c : Σ n, Circuit IntThreshold.signature n 1) :
    Σ n, Circuit Threshold.signature n 1 :=
  ⟨c.fst, compileIntThrDepthCircuit d c.snd⟩

private theorem code_compileIntThrDepth (d : ℕ) (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepth d c).snd.code =
      compileIntThrCode d c.fst c.snd.code.fst c.snd.code.snd := by
  dsimp only [compileIntThrDepth, compileIntThrDepthCircuit]
  exact Circuit.code_of_ofCode_eq_some (Option.some_get (isSome_ofCode_compileIntThrCode d c)).symm

/-- Exact semantic correctness of `compileIntThrDepth d` on all circuits of depth `≤ d`. -/
theorem eval_compileIntThrDepth {d : ℕ} (c : Σ n, Circuit IntThreshold.signature n 1)
    (hd : c.snd.depth ≤ d) :
    (compileIntThrDepth d c).snd.eval Threshold.interpretation =
      c.snd.eval IntThreshold.interpretation := by
  rcases c with ⟨n, C⟩
  dsimp only [compileIntThrDepth] at hd ⊢
  funext x o
  rw [Subsingleton.elim o 0]
  have hcode := code_compileIntThrDepth d ⟨n, C⟩
  change (compileIntThrDepthCircuit d C).code = _ at hcode
  rw [Circuit.eval_eq_getD _ Threshold.interpretation false x 0,
    Circuit.eval_eq_getD C IntThreshold.interpretation false x 0]
  have houtD : ((compileIntThrDepthCircuit d C).outputs 0).toNat =
      (compileIntThrCode d n C.code.1 C.code.2).2.getD 0 0 := by
    rw [← congrArg Prod.snd hcode]
    change _ =
      (List.ofFn fun j : Fin 1 => ((compileIntThrDepthCircuit d C).outputs j).toNat).getD 0 0
    rw [List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero]
  rw [houtD, congrArg Prod.fst hcode]
  dsimp only [compileIntThrCode]
  set outWire := C.code.2.getD 0 0; set outDepth := (hofDT C).getD outWire 0
  obtain ⟨hout_eq, hout_lt⟩ := hofOutWire_eq_and_lt C
  have hdep_eq : outDepth = C.depth := by
    have hraw := Circuit.rawDepthCode_code_eq_depth C
    have hc2 : C.code.2 = [(C.outputs 0).toNat] := by simp [Circuit.code, List.ofFn_succ]
    simp only [Circuit.rawDepthCode, Circuit.rawDepthWithCode, hc2, List.foldl_cons,
      List.foldl_nil, Nat.zero_max] at hraw
    simpa only [outDepth, outWire, hofDT, Circuit.rawDepthTable, hc2, List.getD_cons_zero] using
      hraw
  rw [ite_eq_right (by omega : ¬ d < outDepth)]
  by_cases h0 : outDepth = 0
  · rw [ite_eq_left h0]
    have hlt : outWire < n := by
      by_contra hge
      have hpos := Circuit.one_le_getD_rawDepthTable_gate n C.code.1
        (by omega : outWire - n < C.code.1.length)
      rw [show n + (outWire - n) = outWire by omega] at hpos
      dsimp only [outDepth, hofDT] at h0
      omega
    rw [ite_eq_left hlt]
    simp only [List.getD_cons_zero, ← hout_eq]
    rw [evalCode_nil]
    exact (getD_evalCode_of_lt _ _ _ _ (by rw [List.length_ofFn]; exact hlt)).symm
  · rw [ite_eq_right h0]
    have hinv := hofEmitLayers_inv d C d le_rfl
    by_cases hdd : outDepth = d
    · rw [ite_eq_left hdd]
      simp only [List.getD_cons_zero]
      obtain ⟨_, hb⟩ := hofOutWire_bundleOk C hinv h0 hdd
      set b := (hofSt d C d).bundleTab.getD outWire (0, 0)
      set evPrev := evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C d).accGates
      have hev_len : evPrev.length = n + (hofSt d C d).accGates.length := by
        rw [length_evalCode, List.length_ofFn]
      rw [evalCode_append_singleton, List.getD_append_right _ _ _ _ hev_len.le,
        hev_len, Nat.sub_self, List.getD_cons_zero, eval_threshold_rangeMap, ← hout_eq]
      have hbm := hb.2.2 x
      rw [show hofLayerPrecision (hofK C) (hofE C) (d - d) = hofE C + 1 by
        simp [hofLayerPrecision]] at hbm
      exact hof_eval_collapsed_pos hbm.2.1 hbm.2.2 le_rfl
    · rw [ite_eq_right hdd]
      simp only [List.getD_cons_zero, ← hout_eq]
      exact ((hinv.exactOk outWire hout_lt (Or.inr ⟨by omega, by omega⟩)).2.2 x).1

private theorem depthWith_compileIntThrDepth_le (d D : ℕ) (cost : Threshold.Op → ℕ)
    (c : Σ n, Circuit IntThreshold.signature n 1)
    (hcost : ∀ m k, cost (.threshold m k) ≤ 1)
    (haccD : HofLayerInv d c.snd d →
      ∀ v ∈ evalCode (depthInterpretation (σ := Threshold.signature) cost) 0
        (List.replicate c.fst 0) (hofSt d c.snd d).accGates, v ≤ D) :
    (compileIntThrDepth d c).snd.depthWith cost ≤ D + 1 := by
  rcases c with ⟨n, C⟩
  refine Circuit.depthWith_le_of_evalCode (σ := Threshold.signature) cost _ ?_
  rw [congrArg Prod.fst (code_compileIntThrDepth d ⟨n, C⟩)]
  dsimp only [compileIntThrCode]
  set outWire := C.code.2.getD 0 0
  set outDepth := (hofDT C).getD outWire 0
  have hconstF : ∀ v ∈ evalCode (depthInterpretation (σ := Threshold.signature) cost) 0
      (List.replicate n 0) [(.threshold 0 1, [])], v ≤ D + 1 :=
    le_of_mem_evalCode_depth_layer (σ := Threshold.signature) (D := D) (c := 1) cost _ _
      (fun g hg _ hw => by rcases List.mem_singleton.mp hg with rfl; cases hw)
      (fun v hv => by rw [List.eq_of_mem_replicate hv]; omega)
      (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact hcost 0 1)
  by_cases hgt : d < outDepth
  · rw [ite_eq_left hgt]
    exact hconstF
  · rw [ite_eq_right hgt]
    by_cases h0 : outDepth = 0
    · rw [ite_eq_left h0]
      by_cases hlt : outWire < n
      · rw [ite_eq_left hlt]
        intro v hv
        rw [List.eq_of_mem_replicate hv]
        omega
      · rw [ite_eq_right hlt]
        exact hconstF
    · rw [ite_eq_right h0]
      have hinv := hofEmitLayers_inv d C d le_rfl
      by_cases hdd : outDepth = d
      · rw [ite_eq_left hdd]
        dsimp only
        obtain ⟨_, hb⟩ := hofOutWire_bundleOk C hinv h0 hdd
        rw [evalCode_append]
        refine le_of_mem_evalCode_depth_layer (σ := Threshold.signature) (D := D) (c := 1)
          cost _ _ (fun gate hgate w hw => ?_) (haccD hinv)
          (fun gate hgate => by rcases List.mem_singleton.mp hgate with rfl; exact hcost _ _)
        rcases List.mem_singleton.mp hgate with rfl
        rw [length_evalCode, List.length_replicate]
        exact mem_hofPosLane_lt hb.2.1 hw
      · rw [ite_eq_right hdd]
        exact fun v hv => (haccD hinv v hv).trans (Nat.le_succ D)

/-- Exact `+1` threshold depth bound (`thresholdCost`-depth `≤ d + 1`) for all circuits. -/
theorem thresholdDepth_compileIntThrDepth_le (d : ℕ)
    (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepth d c).snd.depthWith Threshold.thresholdCost ≤ d + 1 :=
  depthWith_compileIntThrDepth_le d d Threshold.thresholdCost c (fun _ _ => le_rfl)
    fun hinv => hinv.tdepth

/-- Raw circuit depth bound (`depth ≤ d + 2`, at most one negation layer on original inputs). -/
theorem depth_compileIntThrDepth_le (d : ℕ) (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepth d c).snd.depth ≤ d + 2 := by
  rw [← Circuit.depthWith_one]
  exact depthWith_compileIntThrDepth_le d (d + 1) (1 : Threshold.Op → ℕ) c (fun _ _ => le_rfl)
    fun hinv => hinv.rdepth

private theorem hofSLe_SCol_le_size {n : ℕ} (C : Circuit IntThreshold.signature n 1) (d : ℕ) :
    hofSLe C d ≤ C.size ∧ hofSCol C d ≤ C.size := by
  have hs : C.code.1.length = C.size := Circuit.length_code_fst C
  exact ⟨List.countP_le_length.trans_eq (by rw [List.length_range, hs]),
    List.countP_le_length.trans_eq (by rw [List.length_range, hs])⟩

/-- Explicit `O(d)`-degree DAG gate-count bound for `compileIntThrDepth d`. -/
theorem size_compileIntThrDepth_le (d : ℕ) (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepth d c).snd.size ≤
      hofDagSizeBound d c.fst c.snd.size
        (intThresholdMaxFanIn c.snd) (intThresholdMaxBitWidth c.snd) := by
  rcases c with ⟨n, C⟩
  rw [← Circuit.length_code_fst, congrArg Prod.fst (code_compileIntThrDepth d ⟨n, C⟩),
    ← hofRawMaxBitWidth_eq C, ← hofRawMaxFanIn_eq C]
  dsimp only [compileIntThrCode, hofDagSizeBound]
  set outWire := C.code.2.getD 0 0; set outDepth := (hofDT C).getD outWire 0
  by_cases hgt : d < outDepth
  · rw [ite_eq_left hgt]; simp only [List.length_singleton]; omega
  · rw [ite_eq_right hgt]
    by_cases h0 : outDepth = 0
    · rw [ite_eq_left h0]
      by_cases hlt : outWire < n
      · rw [ite_eq_left hlt]; exact Nat.zero_le _
      · rw [ite_eq_right hlt]; simp only [List.length_singleton]; omega
    · rw [ite_eq_right h0]
      have hinv := hofEmitLayers_inv d C d le_rfl
      obtain ⟨hsLe, hsCol⟩ := hofSLe_SCol_le_size C d
      have htCap := hofLayerPrecision_mono_E (K := hofK C)
        (hofRawMaxCollision_le_cap (hofB C) C.code.1) d
      have hsz := hinv.sizeOk
      have hle_base : (hofSt d C d).accGates.length ≤
          n + C.size * (2 + 4 * hofLayerPrecision (hofK C) (hofCollisionCap (hofK C) (hofB C)) d *
            hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2) := by
        have h1 : hofSCol C d * 2 ≤ C.size * 2 := Nat.mul_le_mul_right 2 hsCol
        have h2 : hofSLe C d * (4 * hofLayerPrecision (hofK C) (hofE C) d *
              hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2) ≤
            C.size * (4 * hofLayerPrecision (hofK C) (hofCollisionCap (hofK C) (hofB C)) d *
              hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2) := by gcongr
        linarith
      by_cases hdd : outDepth = d
      · rw [ite_eq_left hdd]; dsimp only [hofSt, hofK, hofB, hofE, hofDT] at hle_base ⊢
        rw [List.length_append, List.length_singleton]; omega
      · rw [ite_eq_right hdd]; dsimp only [hofSt, hofK, hofB, hofE, hofDT] at hle_base ⊢; omega

/-- Explicit `O(d)`-degree DAG total wire-count (`Circuit.totalFanIn`) bound for
`compileIntThrDepth d`. -/
theorem totalFanIn_compileIntThrDepth_le (d : ℕ) (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepth d c).snd.totalFanIn ≤
      hofDagWireBound d c.fst c.snd.size
        (intThresholdMaxFanIn c.snd) (intThresholdMaxBitWidth c.snd) := by
  rcases c with ⟨n, C⟩
  rw [totalFanIn_eq_sum_code, congrArg Prod.fst (code_compileIntThrDepth d ⟨n, C⟩),
    ← hofRawMaxBitWidth_eq C, ← hofRawMaxFanIn_eq C]
  dsimp only [compileIntThrCode, hofDagWireBound]
  set outWire := C.code.2.getD 0 0
  set outDepth := (hofDT C).getD outWire 0
  by_cases hgt : d < outDepth
  · rw [ite_eq_left hgt]
    simp [Threshold.Op.arity]
  · rw [ite_eq_right hgt]
    by_cases h0 : outDepth = 0
    · rw [ite_eq_left h0]
      by_cases hlt : outWire < n
      · rw [ite_eq_left hlt]
        exact Nat.zero_le _
      · rw [ite_eq_right hlt]
        simp [Threshold.Op.arity]
    · rw [ite_eq_right h0]
      have hinv := hofEmitLayers_inv d C d le_rfl
      obtain ⟨hsLe, hsCol⟩ := hofSLe_SCol_le_size C d
      set Jmax := hofShiftCount (hofK C) (hofB C)
      set tMax := hofLayerPrecision (hofK C) (hofE C) d
      set tCap := hofLayerPrecision (hofK C) (hofCollisionCap (hofK C) (hofB C)) d
      set pCap := Nat.chebyshevPrimeBound (hofPrimeFloor (hofK C) + tCap)
      set gateCap := max 1 (2 * hofK C * pCap * tCap * Jmax * (hofK C + 1) ^ 2)
      have htCap : tMax ≤ tCap :=
        hofLayerPrecision_mono_E (K := hofK C) (hofRawMaxCollision_le_cap (hofB C) C.code.1) d
      have hpCap : Nat.chebyshevPrimeBound (hofPrimeFloor (hofK C) + tMax) ≤ pCap :=
        Nat.chebyshevPrimeBound_mono (Nat.add_le_add_left htCap _)
      have hgateCap : hofMaxGateFanIn d C ≤ gateCap := by
        dsimp only [hofMaxGateFanIn, gateCap]
        exact max_le_max le_rfl (by gcongr)
      have hw := hinv.wireOk
      have hbase_le : ((hofSt d C d).accGates.map fun g => Threshold.signature.Arity g.1).sum ≤
          n + C.size * (4 * tCap * Jmax * (hofK C + 1) ^ 2 * (1 + gateCap)) := by
        have h1 : hofSCol C d * (4 * tMax * Jmax * (hofK C + 1) ^ 2) ≤
            C.size * (4 * tCap * Jmax * (hofK C + 1) ^ 2) := by gcongr
        have h2 : hofSLe C d * (4 * tMax * Jmax * (hofK C + 1) ^ 2 * hofMaxGateFanIn d C) ≤
            C.size * (4 * tCap * Jmax * (hofK C + 1) ^ 2 * gateCap) := by gcongr
        dsimp only [hofMaxGateFanIn] at h2
        linarith
      by_cases hdd : outDepth = d
      · rw [ite_eq_left hdd]
        dsimp only
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        change ((hofSt d C d).accGates.map fun g => Threshold.signature.Arity g.1).sum +
            2 * ((hofSt d C d).bundleTab.getD outWire (0, 0)).snd ≤ _
        obtain ⟨hg, hb⟩ := hofOutWire_bundleOk C hinv h0 hdd
        have hk_le : C.code.1[outWire - n].1.arity ≤ hofK C :=
          arity_le_hofRawMaxFanIn (List.getElem_mem hg)
        have htD_le : hofLayerPrecision (hofK C) (hofE C) (d - d) ≤ tCap :=
          (hofLayerPrecision_mono (Nat.sub_le d d)).trans htCap
        have hsh_le := hofShiftCount_mono (B := hofB C) hk_le
        have hoff_le : ((hofSt d C d).bundleTab.getD outWire (0, 0)).snd ≤
            tCap * Jmax * (hofK C + 1) ^ 2 := by
          dsimp only [outWire] at hk_le ⊢
          rw [hb.1]
          gcongr
        have hmul2 : 2 * ((hofSt d C d).bundleTab.getD outWire (0, 0)).snd ≤
            2 * tCap * Jmax * (hofK C + 1) ^ 2 := by nlinarith
        dsimp only [hofSt, hofK, hofB, hofE, hofDT, Jmax, tCap, pCap, gateCap] at hbase_le hmul2 ⊢
        omega
      · rw [ite_eq_right hdd]
        dsimp only [hofSt, hofK, hofB, hofE, hofDT, Jmax, tCap, pCap, gateCap] at hbase_le ⊢
        omega

/-! ### 4. Native `MultiTapeTM` polynomial-time compilation certificates -/

private enc_structure encHofLayerState : HofLayerState where
  accGates : (encList (Circuit.encGate encThresholdOp)),
  exactTab : (encList (encProd encNat encNat)),
  bundleTab : (encList (encProd encNat encUnary))

/-- Structured input context for `hofEmitSignedGate`. -/
private structure HofEmitGateCtx where
  /-- Current compilation layer `ℓ ≥ 1`. -/
  ℓ : ℕ
  /-- Precision parameter `tPrev` of the previous layer. -/
  tPrev : ℕ
  /-- Signed perturbation error margin `W * E`. -/
  errMargin : ℕ
  /-- Precomputed raw gate depth table. -/
  depthTab : List ℕ
  /-- Exact literal wire-pair table for layers `≤ ℓ - 2`. -/
  exactTab : List (ℕ × ℕ)
  /-- Bundle descriptor table for layer `ℓ - 1`. -/
  bundleTab : List (ℕ × ℕ)
  /-- Input wire indices of the gate being emitted. -/
  ws : List ℕ
  /-- Small signed integer weights of the gate being emitted. -/
  weights : List ℤ
  /-- Integer threshold `θ`. -/
  θ : ℤ

private enc_structure encHofEmitGateCtx : HofEmitGateCtx where
  ℓ : encUnary,
  tPrev : encUnary,
  errMargin : encUnary,
  depthTab : (encList encUnary),
  exactTab : (encList (encProd encNat encNat)),
  bundleTab : (encList (encProd encNat encUnary)),
  ws : (encList encNat),
  weights : (encList encIntUnary),
  θ : encIntBin

/-- Structured input context for `hofEmitGateBundle`. -/
private structure HofBundleCtx where
  /-- Current compilation layer `ℓ`. -/
  ℓ : ℕ
  /-- Circuit bit-width bound `B`. -/
  B : ℕ
  /-- Precision parameter `tCur` at layer `ℓ`. -/
  tCur : ℕ
  /-- Precision parameter `tPrev` at layer `ℓ - 1`. -/
  tPrev : ℕ
  /-- Signed perturbation error margin `W * E`. -/
  errMargin : ℕ
  /-- Precomputed raw gate depth table. -/
  depthTab : List ℕ
  /-- Exact literal wire-pair table. -/
  exactTab : List (ℕ × ℕ)
  /-- Bundle descriptor table. -/
  bundleTab : List (ℕ × ℕ)
  /-- Source `IntThreshold` gate `(op, wires)`. -/
  gate : IntThreshold.Op × List ℕ

private enc_structure encHofBundleCtx : HofBundleCtx where
  ℓ : encUnary,
  B : encUnary,
  tCur : encUnary,
  tPrev : encUnary,
  errMargin : encUnary,
  depthTab : (encList encUnary),
  exactTab : (encList (encProd encNat encNat)),
  bundleTab : (encList (encProd encNat encUnary)),
  gate : (Circuit.encGate encIntThresholdOp)

/-- Structured input context for `hofEmitLayer`. -/
private structure HofLayerCtx where
  /-- Input arity `n`. -/
  n : ℕ
  /-- Circuit bit-width bound `B`. -/
  B : ℕ
  /-- Maximum collision bound `E`. -/
  E : ℕ
  /-- Current compilation layer `ℓ`. -/
  ℓ : ℕ
  /-- Precision parameter `tCur` at layer `ℓ`. -/
  tCur : ℕ
  /-- Precision parameter `tPrev` at layer `ℓ - 1`. -/
  tPrev : ℕ
  /-- Signed perturbation error margin. -/
  errMargin : ℕ
  /-- Source gate list. -/
  gates : List (IntThreshold.Op × List ℕ)
  /-- Precomputed raw gate depth table. -/
  depthTab : List ℕ
  /-- Previous layer compilation state. -/
  state : HofLayerState

private enc_structure encHofLayerCtx : HofLayerCtx where
  n : encUnary,
  B : encUnary,
  E : encUnary,
  ℓ : encUnary,
  tCur : encUnary,
  tPrev : encUnary,
  errMargin : encUnary,
  gates : (encList (Circuit.encGate encIntThresholdOp)),
  depthTab : (encList encUnary),
  state : encHofLayerState

/-- Structured input context for `hofEmitLayers`. -/
private structure HofLayersIn where
  /-- Input arity `n`. -/
  n : ℕ
  /-- Maximum gate fan-in `K`. -/
  K : ℕ
  /-- Maximum weight bit-width `B`. -/
  B : ℕ
  /-- Maximum collision bound `E`. -/
  E : ℕ
  /-- Source gate list. -/
  gates : List (IntThreshold.Op × List ℕ)
  /-- Precomputed raw gate depth table. -/
  depthTab : List ℕ

private enc_structure encHofLayersIn : HofLayersIn where
  n : encUnary,
  K : encUnary,
  B : encUnary,
  E : encUnary,
  gates : (encList (Circuit.encGate encIntThresholdOp)),
  depthTab : (encList encUnary)

section PolyTimeCompiler

open ComputableInPolyTime

private theorem cpt_intThresholdOp_weightsBias :
    ComputableInPolyTime (fun op : IntThreshold.Op => (List.ofFn op.weight, op.bias))
      encIntThresholdOp (encProd (encList encIntBin) encIntBin) :=
  (id' (encIn := encIntThresholdOp)).of_enc_eq fun op => (encIntThresholdOp_apply op).symm

@[local fun_prop]
private theorem cpt_intThresholdOp_arity :
    ComputableInPolyTime IntThreshold.Op.arity encIntThresholdOp encUnary :=
  ((length (enc := encIntBin)).comp cpt_intThresholdOp_weightsBias.fst').of_enc_eq fun op => by
    simp only [Function.comp_apply, List.length_ofFn]

@[local fun_prop]
private theorem cpt_mkThresholdOp {α : Type} {enc : α ↪ List Bool} {m j : α → ℕ}
    (hm : ComputableInPolyTime m enc encUnary) (hj : ComputableInPolyTime j enc encNat) :
    ComputableInPolyTime (fun a => Threshold.Op.threshold (m a) (j a)) enc encThresholdOp :=
  ((optionSome (encProd encUnary encNat)).comp (hm.prod hj)).of_enc_eq fun a =>
    encThresholdOp_threshold (m a) (j a)

private theorem cpt_mkThresholdOp_unary {α : Type} {enc : α ↪ List Bool} {m j : α → ℕ}
    (hm : ComputableInPolyTime m enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => Threshold.Op.threshold (m a) (j a)) enc encThresholdOp :=
  cpt_mkThresholdOp hm (unary_to_binary.comp hj)

@[local fun_prop]
private theorem cpt_unary_sq {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun a => (f a) ^ 2) enc encUnary :=
  (unary_mul' hf hf).of_enc_eq fun a => congrArg encUnary (sq (f a))

@[local fun_prop]
private theorem cpt_unary_foldl_max_zero :
    ComputableInPolyTime (fun l : List ℕ => l.foldl max 0) (encList encUnary) encUnary :=
  unary_foldl_max 0

@[local fun_prop]
private theorem cpt_intThresholdBitWidth :
    ComputableInPolyTime intThresholdBitWidth encIntThresholdOp encUnary := by
  have h : ComputableInPolyTime (fun p : List ℤ × ℤ =>
      max p.2.natAbs.size ((p.1.map fun w => w.natAbs.size).foldl max 0))
      (encProd (encList encIntBin) encIntBin) encUnary := by polytime
  exact (h.comp cpt_intThresholdOp_weightsBias).of_enc_eq fun op => congrArg encUnary (by
    unfold intThresholdBitWidth; simp only [Function.comp_apply, List.map_ofFn]; rfl)

@[local fun_prop]
private theorem cpt_hofRawMaxBitWidth :
    ComputableInPolyTime hofRawMaxBitWidth (encList (Circuit.encGate encIntThresholdOp))
      encUnary :=
  (show ComputableInPolyTime (fun gates : List (IntThreshold.Op × List ℕ) =>
      (gates.map fun g => intThresholdBitWidth g.1).foldl max 0) _ _ by polytime).of_enc_eq
    fun gates => congrArg encUnary (by unfold hofRawMaxBitWidth; rw [← List.foldl_map])

@[local fun_prop]
private theorem cpt_hofRawMaxFanIn :
    ComputableInPolyTime hofRawMaxFanIn (encList (Circuit.encGate encIntThresholdOp))
      encUnary :=
  (show ComputableInPolyTime (fun gates : List (IntThreshold.Op × List ℕ) =>
      (gates.map fun g => g.1.arity).foldl max 0) _ _ by polytime).of_enc_eq
    fun gates => congrArg encUnary (by unfold hofRawMaxFanIn; rw [← List.foldl_map])

@[local fun_prop]
private theorem cpt_hofShiftCount {α : Type} {enc : α ↪ List Bool} {k B : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hB : ComputableInPolyTime B enc encUnary) :
    ComputableInPolyTime (fun a => hofShiftCount (k a) (B a)) enc encUnary := by
  polytime [hofShiftCount]

@[local fun_prop]
private theorem cpt_hofPrimeFloor : ComputableInPolyTime hofPrimeFloor encUnary encUnary := by
  unfold hofPrimeFloor; polytime

@[local fun_prop]
private theorem cpt_hofChebyshevBound :
    ComputableInPolyTime Nat.chebyshevPrimeBound encUnary encUnary := by
  unfold Nat.chebyshevPrimeBound; polytime

@[local fun_prop]
private theorem cpt_hofCollisionBound {α : Type} {enc : α ↪ List Bool} {k B : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hB : ComputableInPolyTime B enc encUnary) :
    ComputableInPolyTime (fun a => hofCollisionBound (k a) (B a)) enc encUnary := by
  polytime [hofCollisionBound, hofLogBound]

@[local fun_prop]
private theorem cpt_hofRawMaxCollision {α : Type} {enc : α ↪ List Bool} {B : α → ℕ}
    {gs : α → List (IntThreshold.Op × List ℕ)}
    (hB : ComputableInPolyTime B enc encUnary)
    (hgs : ComputableInPolyTime gs enc (encList (Circuit.encGate encIntThresholdOp))) :
    ComputableInPolyTime (fun a => hofRawMaxCollision (B a) (gs a)) enc encUnary :=
  (show ComputableInPolyTime (fun a =>
      ((gs a).map fun g => hofCollisionBound g.1.arity (B a)).foldl max 0) _ _ by
      polytime).of_enc_eq fun a =>
    congrArg encUnary (by unfold hofRawMaxCollision; rw [← List.foldl_map])

@[local fun_prop]
private theorem cpt_hofPrimePool {α : Type} {enc : α ↪ List Bool} {k t : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun a => hofPrimePool (k a) (t a)) enc (encList encUnary) :=
  listTakeWithInput
    (filterWithInput (test := fun a p => decide (hofPrimeFloor (k a) < p) && decide p.Prime)
      (by polytime)
      (bool_and' (unary_lt' (by polytime) (by polytime)) (unary_decide_prime.comp (.snd _ _)))) ht

@[local fun_prop]
private theorem cpt_hofLayerPrecision (r : ℕ) {α : Type} {enc : α ↪ List Bool} {K E : α → ℕ}
    (hK : ComputableInPolyTime K enc encUnary) (hE : ComputableInPolyTime E enc encUnary) :
    ComputableInPolyTime (fun a => hofLayerPrecision (K a) (E a) r) enc encUnary := by
  induction r with
  | zero => polytime [hofLayerPrecision]
  | succ r ih => polytime [hofLayerPrecision]

@[local fun_prop]
private theorem cpt_hofLayerWeightCap (r : ℕ) {α : Type} {enc : α ↪ List Bool} {K E : α → ℕ}
    (hK : ComputableInPolyTime K enc encUnary) (hE : ComputableInPolyTime E enc encUnary) :
    ComputableInPolyTime (fun a => hofLayerWeightCap (K a) (E a) r) enc encUnary := by
  polytime [hofLayerWeightCap]

private theorem foldl_prefixSums_eq (start : ℕ) (ls : List ℕ) :
    ls.foldl (fun (p : List ℕ × ℕ) sz => (p.1 ++ [p.2], p.2 + sz)) ([], start) =
      (hofPrefixSums start ls, start + ls.sum) := by
  induction ls using List.reverseRecOn with
  | nil => simp [hofPrefixSums]
  | append_singleton rest sz ih =>
    have happ (s : ℕ) (l : List ℕ) :
        hofPrefixSums s (l ++ [sz]) = hofPrefixSums s l ++ [s + l.sum] := by
      induction l generalizing s with
      | nil => simp [hofPrefixSums]
      | cons a tl iht =>
        simp only [List.cons_append, hofPrefixSums, iht, List.sum_cons, Nat.add_assoc]
    rw [List.foldl_append, ih, List.foldl_cons, List.foldl_nil, happ, List.sum_append,
      List.sum_singleton, Nat.add_assoc]

private theorem cpt_hofPrefixSums_base :
    ComputableInPolyTime (fun p : ℕ × List ℕ => hofPrefixSums p.1 p.2)
      (encProd encUnary (encList encUnary)) (encList encUnary) := by
  have hstep : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => (p.1.1 ++ [p.1.2], p.1.2 + p.2))
      (encProd (encProd (encList encUnary) encUnary) encUnary)
      (encProd (encList encUnary) encUnary) := by polytime
  have hfold : ComputableInPolyTime
      (fun p : ℕ × List ℕ =>
        p.2.foldl (fun (q : List ℕ × ℕ) sz => (q.1 ++ [q.2], q.2 + sz)) ([], p.1))
      (encProd encUnary (encList encUnary)) (encProd (encList encUnary) encUnary) := by
    refine foldl' (snd encUnary (encList encUnary)) ((const []).prod (fst _ _)) hstep
      (B := fun p => let L := (encProd encUnary (encList encUnary) p).length
        2 * (L * (2 * (2 * L) + 1)) + 1 + 2 * L) (by growth_poly) fun p i _ => ?_
    set L := p.2.take i; set N := (encProd encUnary (encList encUnary) p).length
    have hp1 : p.1 ≤ N := by
      simpa only [encUnary_apply, List.length_replicate] using
        length_le_encProd_left encUnary (encList encUnary) p
    have hLlen : L.length ≤ N :=
      (by simp only [L, List.length_take]; exact Nat.min_le_right _ _ : L.length ≤ p.2.length).trans
        ((SizedListEncoding.length_le (encA := encUnary) (encL := encList encUnary) p.2).trans
          (length_le_encProd_right encUnary (encList encUnary) p))
    have hsum_le : p.2.sum ≤ (encList encUnary p.2).length := by
      rw [length_encList]
      have : p.2.sum ≤ (p.2.map fun x => 2 * (encUnary x).length + 1).sum := by
        simpa only [List.map_id] using List.sum_le_sum (l := p.2) (f := id)
          (g := fun x => 2 * (encUnary x).length + 1) fun x _ => by enc_len [id_eq]
      omega
    have hLsum : L.sum ≤ N :=
      (List.Sublist.sum_le_sum (List.take_sublist i p.2) (fun _ _ => Nat.zero_le _)).trans
        (hsum_le.trans (length_le_encProd_right encUnary (encList encUnary) p))
    rw [foldl_prefixSums_eq, length_encProd]
    have hlistLe : (encList encUnary (hofPrefixSums p.1 L)).length ≤ N * (2 * (2 * N) + 1) := by
      refine (length_encList_le encUnary _ (b := 2 * N) fun v hv => ?_).trans
        (by rw [length_hofPrefixSums]; exact Nat.mul_le_mul_right _ hLlen)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      have hj' : j < L.length := by rwa [length_hofPrefixSums] at hj
      have hget := getD_hofPrefixSums p.1 L hj'
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hget
      have htake := List.Sublist.sum_le_sum (List.take_sublist j L) (fun _ _ => Nat.zero_le _)
      rw [hget, encUnary_apply, List.length_replicate]; omega
    enc_len
  exact hfold.fst'.of_enc_eq fun p => congrArg (encList encUnary) (by rw [foldl_prefixSums_eq])

@[local fun_prop]
private theorem cpt_hofPrefixSums {α : Type} {enc : α ↪ List Bool}
    {start : α → ℕ} {ls : α → List ℕ}
    (hs : ComputableInPolyTime start enc encUnary)
    (hls : ComputableInPolyTime ls enc (encList encUnary)) :
    ComputableInPolyTime (fun a => hofPrefixSums (start a) (ls a)) enc (encList encUnary) :=
  cpt_hofPrefixSums_base.comp (hs.prod hls)

@[local fun_prop]
private theorem cpt_hofTrunc2 {α : Type} {enc : α ↪ List Bool} {z : α → ℤ} {j : α → ℕ}
    (hz : ComputableInPolyTime z enc encIntBin) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => hofTrunc2 (z a) (j a)) enc encIntBin :=
  (intBin_signMagnitude'
    (by polytime : ComputableInPolyTime (fun a => decide (z a < 0)) enc encBool)
    (binary_shiftRight' (intBin_natAbs.comp hz) (unary_to_binary.comp hj))).of_enc_eq fun a =>
    congrArg encIntBin (by
      unfold hofTrunc2; simp only [Nat.shiftRight_eq_div_pow]
      by_cases h : 0 ≤ z a <;> simp [h, show z a < 0 ↔ ¬ 0 ≤ z a by omega])

@[local fun_prop]
private theorem cpt_hofMixedCoeff {α : Type} {enc : α ↪ List Bool}
    {k : α → ℕ} {c : α → ℤ} {j : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hc : ComputableInPolyTime c enc encIntBin)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => hofMixedCoeff (k a) (c a) (j a)) enc encIntBin := by
  polytime [hofMixedCoeff]

@[local fun_prop]
private theorem cpt_hofCoeff0 {α : Type} {enc : α ↪ List Bool} {k : α → ℕ} {b : α → ℤ}
    (hk : ComputableInPolyTime k enc encUnary) (hb : ComputableInPolyTime b enc encIntBin) :
    ComputableInPolyTime (fun a => hofCoeff0 (k a) (b a)) enc encIntBin := by
  polytime [hofCoeff0]

@[local fun_prop]
private theorem cpt_hofCoeffW {α : Type} {enc : α ↪ List Bool} {k : α → ℕ} {w : α → ℤ}
    (hk : ComputableInPolyTime k enc encUnary) (hw : ComputableInPolyTime w enc encIntBin) :
    ComputableInPolyTime (fun a => hofCoeffW (k a) (w a)) enc encIntBin := by
  polytime [hofCoeffW]

@[local fun_prop]
private theorem cpt_hofIntervalLo {α : Type} {enc : α ↪ List Bool} {k v : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun a => hofIntervalLo (k a) (v a)) enc encUnary := by
  polytime [hofIntervalLo]

@[local fun_prop]
private theorem cpt_hofIntervalHi {α : Type} {enc : α ↪ List Bool} {k v : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun a => hofIntervalHi (k a) (v a)) enc encUnary := by
  polytime [hofIntervalHi]

@[local fun_prop]
private theorem cpt_list_replicate {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {k : α → ℕ} {v : α → β}
    (hk : ComputableInPolyTime k enc encUnary) (hv : ComputableInPolyTime v enc encB) :
    ComputableInPolyTime (fun a => List.replicate (k a) (v a)) enc (encList encB) :=
  (mapWithInput (f := fun (a : α) (_ : ℕ) => v a)
    (show ComputableInPolyTime (fun a => List.range (k a)) enc (encList encUnary) by polytime)
    (hv.comp (fst enc encUnary))).of_enc_eq fun a => congrArg (encList encB) (by simp)

@[local fun_prop]
private theorem cpt_hofPosLane {α : Type} {enc : α ↪ List Bool} {b : α → ℕ × ℕ}
    (hb : ComputableInPolyTime b enc (encProd encNat encUnary)) :
    ComputableInPolyTime (fun a => (List.range (2 * (b a).2)).map fun idx => (b a).1 + 2 * idx)
      enc (encList encNat) :=
  (mapWithInput (f := fun (p : ℕ × ℕ) (idx : ℕ) => p.1 + 2 * idx)
    (show ComputableInPolyTime (fun p : ℕ × ℕ => List.range (2 * p.2))
      (encProd encNat encUnary) (encList encUnary) by polytime)
    (binary_add' (fst _ _ |>.fst')
      (unary_to_binary.comp (show ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 2 * p.2)
        (encProd (encProd encNat encUnary) encUnary) encUnary by polytime)))).comp hb

@[local fun_prop]
private theorem cpt_hofNegLane {α : Type} {enc : α ↪ List Bool} {b : α → ℕ × ℕ}
    (hb : ComputableInPolyTime b enc (encProd encNat encUnary)) :
    ComputableInPolyTime
      (fun a => (List.range (2 * (b a).2)).map fun idx => (b a).1 + 2 * idx + 1)
      enc (encList encNat) :=
  (mapWithInput (f := fun (p : ℕ × ℕ) (idx : ℕ) => p.1 + 2 * idx + 1)
    (show ComputableInPolyTime (fun p : ℕ × ℕ => List.range (2 * p.2))
      (encProd encNat encUnary) (encList encUnary) by polytime)
    (binary_add'
      (binary_add' (fst _ _ |>.fst')
        (unary_to_binary.comp (show ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 2 * p.2)
          (encProd (encProd encNat encUnary) encUnary) encUnary by polytime)))
      (const 1))).comp hb

private theorem cpt_hofEmitSignedGate :
    ComputableInPolyTime
      (fun ctx : HofEmitGateCtx =>
        hofEmitSignedGate ctx.ℓ ctx.tPrev ctx.errMargin
          ctx.depthTab ctx.exactTab ctx.bundleTab ctx.ws ctx.weights ctx.θ)
      encHofEmitGateCtx (Circuit.encGate encThresholdOp) := by
  let encQ := encProd encHofEmitGateCtx (encProd encNat encIntUnary)
  have hu : ComputableInPolyTime (fun q : HofEmitGateCtx × (ℕ × ℤ) => q.2.1) encQ encNat := by
    polytime
  have hdu := listGetD_binary (encA := encUnary) 0
    (by polytime : ComputableInPolyTime (fun q : HofEmitGateCtx × (ℕ × ℤ) => q.1.depthTab)
      encQ (encList encUnary)) hu
  have hbu := listGetD_binary (encA := encProd encNat encUnary) (0, 0)
    (by polytime : ComputableInPolyTime (fun q : HofEmitGateCtx × (ℕ × ℤ) => q.1.bundleTab)
      encQ (encList (encProd encNat encUnary))) hu
  have hexu := listGetD_binary (encA := encProd encNat encNat) (0, 0)
    (by polytime : ComputableInPolyTime (fun q : HofEmitGateCtx × (ℕ × ℤ) => q.1.exactTab)
      encQ (encList (encProd encNat encNat))) hu
  have hcond : ComputableInPolyTime
      (fun q : HofEmitGateCtx × (ℕ × ℤ) =>
        decide (2 ≤ q.1.ℓ ∧ q.1.depthTab.getD q.2.1 0 = q.1.ℓ - 1)) encQ encBool := by polytime
  have hα_nn : ComputableInPolyTime (fun q : HofEmitGateCtx × (ℕ × ℤ) => decide (0 ≤ q.2.2))
      encQ encBool :=
    (bool_not.comp (int_neg.comp (by polytime :
      ComputableInPolyTime (fun q : HofEmitGateCtx × (ℕ × ℤ) => q.2.2) encQ encIntUnary))).of_enc_eq
      fun q => congrArg encBool (by by_cases h : q.2.2 < 0 <;> simp [h]; omega)
  have hw_nn : ComputableInPolyTime
      (fun q : HofEmitGateCtx × (ℕ × ℤ) => decide (0 ≤ (q.1.tPrev : ℤ) * q.2.2)) encQ encBool :=
    (bool_or' (by polytime : ComputableInPolyTime
        (fun q : HofEmitGateCtx × (ℕ × ℤ) => decide (q.1.tPrev = 0)) encQ encBool) hα_nn).of_enc_eq
      fun q => congrArg encBool (by
        by_cases ht : q.1.tPrev = 0 <;> by_cases hα : 0 ≤ q.2.2
        · simp [ht]
        · simp [ht]
        · simp [ht, hα, mul_nonneg (Nat.cast_nonneg _) hα]
        · have hneg : (q.1.tPrev : ℤ) * q.2.2 < 0 :=
            mul_neg_of_pos_of_neg (by omega) (by omega)
          simp [ht, hα, not_le.mpr hneg])
  have hw_abs : ComputableInPolyTime
      (fun q : HofEmitGateCtx × (ℕ × ℤ) => ((q.1.tPrev : ℤ) * q.2.2).natAbs) encQ encUnary :=
    (show ComputableInPolyTime (fun q : HofEmitGateCtx × (ℕ × ℤ) => q.1.tPrev * q.2.2.natAbs)
        encQ encUnary by polytime).of_enc_eq fun _ => congrArg encUnary (by simp [Int.natAbs_mul])
  let lane (q : HofEmitGateCtx × (ℕ × ℤ)) : List ℕ :=
    if decide (0 ≤ q.2.2) then
      (List.range (2 * (q.1.bundleTab.getD q.2.1 (0, 0)).2)).map fun idx =>
        (q.1.bundleTab.getD q.2.1 (0, 0)).1 + 2 * idx
    else
      (List.range (2 * (q.1.bundleTab.getD q.2.1 (0, 0)).2)).map fun idx =>
        (q.1.bundleTab.getD q.2.1 (0, 0)).1 + 2 * idx + 1
  have hlane : ComputableInPolyTime lane encQ (encList encNat) :=
    hα_nn.ite' (cpt_hofPosLane hbu) (cpt_hofNegLane hbu)
  have hchunk : ComputableInPolyTime
      (fun q : HofEmitGateCtx × (ℕ × ℤ) =>
        hofSignedWireChunk q.1.ℓ q.1.tPrev q.1.depthTab q.1.exactTab q.1.bundleTab q.2)
      encQ (encList encNat) :=
    (hcond.ite'
      ((show ComputableInPolyTime (fun p : ℕ × List ℕ => (List.replicate p.1 p.2).flatten)
          (encProd encUnary (encList encNat)) (encList encNat) by polytime).comp
        ((show ComputableInPolyTime (fun q : HofEmitGateCtx × (ℕ × ℤ) => q.2.2.natAbs)
          encQ encUnary by polytime).prod hlane))
      (hw_nn.ite'
        (cpt_list_replicate hw_abs hexu.fst')
        (cpt_list_replicate hw_abs hexu.snd'))).of_enc_eq fun q =>
      congrArg (encList encNat) (by unfold hofSignedWireChunk; simp [lane, decide_eq_true_eq])
  have hadj : ComputableInPolyTime
      (fun q : HofEmitGateCtx × (ℕ × ℤ) =>
        hofSignedAdj q.1.ℓ q.1.tPrev q.1.depthTab q.1.bundleTab q.2)
      encQ encIntBin :=
    (hcond.ite'
      (intBin_natCast_unary.comp (by polytime : ComputableInPolyTime
        (fun q : HofEmitGateCtx × (ℕ × ℤ) => q.2.2.natAbs * (q.1.bundleTab.getD q.2.1 (0, 0)).2)
        encQ encUnary))
      (hw_nn.ite' (const (0 : ℤ)) (intBin_natCast_unary.comp hw_abs))).of_enc_eq fun q =>
      congrArg encIntBin (by unfold hofSignedAdj; simp [decide_eq_true_eq])
  polytime [hofEmitSignedGate]

@[local fun_prop]
private theorem cpt_hofEmitSignedGate_app {α : Type} {enc : α ↪ List Bool}
    {fℓ fT fE : α → ℕ} {fDT : α → List ℕ} {fEx fBun : α → List (ℕ × ℕ)}
    {fWs : α → List ℕ} {fW : α → List ℤ} {fθ : α → ℤ}
    (hℓ : ComputableInPolyTime fℓ enc encUnary) (hT : ComputableInPolyTime fT enc encUnary)
    (hE : ComputableInPolyTime fE enc encUnary)
    (hDT : ComputableInPolyTime fDT enc (encList encUnary))
    (hEx : ComputableInPolyTime fEx enc (encList (encProd encNat encNat)))
    (hBun : ComputableInPolyTime fBun enc (encList (encProd encNat encUnary)))
    (hWs : ComputableInPolyTime fWs enc (encList encNat))
    (hW : ComputableInPolyTime fW enc (encList encIntUnary))
    (hθ : ComputableInPolyTime fθ enc encIntBin) :
    ComputableInPolyTime
      (fun a => hofEmitSignedGate (fℓ a) (fT a) (fE a) (fDT a) (fEx a) (fBun a)
        (fWs a) (fW a) (fθ a))
      enc (Circuit.encGate encThresholdOp) :=
  cpt_hofEmitSignedGate.comp (show ComputableInPolyTime
    (fun a => HofEmitGateCtx.mk (fℓ a) (fT a) (fE a) (fDT a) (fEx a) (fBun a)
      (fWs a) (fW a) (fθ a))
    enc encHofEmitGateCtx by polytime)

private def hofPosWCap (k p j : ℕ) (c : ℤ) : ℤ :=
  ((min p (hofMixedCoeff k c j % (p : ℤ)).toNat : ℕ) : ℤ)

private def hofR0 (k p j : ℕ) (c0 : ℤ) : ℤ :=
  ((hofMixedCoeff k c0 j % (p : ℤ)).toNat : ℤ)

@[local fun_prop]
private theorem cpt_hofPosWCap {α : Type} {enc : α ↪ List Bool}
    {k p j : α → ℕ} {c : α → ℤ}
    (hk : ComputableInPolyTime k enc encUnary) (hp : ComputableInPolyTime p enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) (hc : ComputableInPolyTime c enc encIntBin) :
    ComputableInPolyTime (fun a => hofPosWCap (k a) (p a) (j a) (c a)) enc encIntUnary :=
  int_natCast.comp (binary_min_unary.comp
    (hp.prod (intBin_emodNat' (by polytime) (unary_to_binary.comp hp))))

@[local fun_prop]
private theorem cpt_hofR0 {α : Type} {enc : α ↪ List Bool}
    {k p j : α → ℕ} {c0 : α → ℤ}
    (hk : ComputableInPolyTime k enc encUnary) (hp : ComputableInPolyTime p enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) (hc : ComputableInPolyTime c0 enc encIntBin) :
    ComputableInPolyTime (fun a => hofR0 (k a) (p a) (j a) (c0 a)) enc encIntBin :=
  intBin_natCast.comp (intBin_emodNat' (by polytime) (unary_to_binary.comp hp))

private theorem cpt_hofEmitGateBundle :
    ComputableInPolyTime
      (fun ctx : HofBundleCtx =>
        hofEmitGateBundle ctx.ℓ ctx.B ctx.tCur ctx.tPrev ctx.errMargin
          ctx.depthTab ctx.exactTab ctx.bundleTab ctx.gate.1 ctx.gate.2)
      encHofBundleCtx (encList (Circuit.encGate encThresholdOp)) := by
  have hneg : ComputableInPolyTime (fun z : ℤ => -z) encIntUnary encIntUnary :=
    (int_sub.comp ((const (0 : ℤ)).prod id')).of_enc_eq fun z =>
      congrArg encIntUnary (Int.zero_sub z).symm
  let encQ := encProd encHofBundleCtx
    (encProd encUnary (encProd (encList encIntUnary) (encProd (encList encIntUnary) encIntBin)))
  let quadFn (s : HofBundleCtx × (ℕ × (List ℤ × (List ℤ × ℤ)))) :
      List (Threshold.Op × List ℕ) :=
    let ctx := s.1; let p := s.2.1; let posW := s.2.2.1; let negW := s.2.2.2.1; let r0 := s.2.2.2.2
    let k := ctx.gate.1.arity
    (List.range (k + 1)).flatMap fun idx =>
      (List.range (k + 1)).flatMap fun q =>
        let θPos : ℤ := ((q * p + hofIntervalLo k (idx + 1) : ℕ) : ℤ) - r0
        let θNeg : ℤ := r0 - ((q * p + hofIntervalHi k (idx + 1) : ℕ) : ℤ)
        [hofEmitSignedGate ctx.ℓ ctx.tPrev ctx.errMargin ctx.depthTab ctx.exactTab
            ctx.bundleTab ctx.gate.2 posW θPos,
         hofEmitSignedGate ctx.ℓ ctx.tPrev ctx.errMargin ctx.depthTab ctx.exactTab
            ctx.bundleTab ctx.gate.2 negW (1 - θPos),
         hofEmitSignedGate ctx.ℓ ctx.tPrev ctx.errMargin ctx.depthTab ctx.exactTab
            ctx.bundleTab ctx.gate.2 negW θNeg,
         hofEmitSignedGate ctx.ℓ ctx.tPrev ctx.errMargin ctx.depthTab ctx.exactTab
            ctx.bundleTab ctx.gate.2 posW (1 - θNeg)]
  have hquad : ComputableInPolyTime quadFn encQ (encList (Circuit.encGate encThresholdOp)) := by
    polytime
  have hws : ComputableInPolyTime (fun ctx : HofBundleCtx => List.ofFn ctx.gate.1.weight)
      encHofBundleCtx (encList encIntBin) :=
    cpt_intThresholdOp_weightsBias.fst'.comp
      (show ComputableInPolyTime (fun ctx : HofBundleCtx => ctx.gate.1)
        encHofBundleCtx encIntThresholdOp by polytime)
  have hbias : ComputableInPolyTime (fun ctx : HofBundleCtx => ctx.gate.1.bias)
      encHofBundleCtx encIntBin :=
    cpt_intThresholdOp_weightsBias.snd'.comp
      (show ComputableInPolyTime (fun ctx : HofBundleCtx => ctx.gate.1)
        encHofBundleCtx encIntThresholdOp by polytime)
  have hprep : ComputableInPolyTime
      (fun ctx : HofBundleCtx =>
        (ctx, (hofCoeff0 ctx.gate.1.arity ctx.gate.1.bias,
          (List.ofFn ctx.gate.1.weight).map (hofCoeffW ctx.gate.1.arity))))
      encHofBundleCtx (encProd encHofBundleCtx (encProd encIntBin (encList encIntBin))) :=
    id'.prod ((cpt_hofCoeff0 (by polytime) hbias).prod
      (mapWithInput hws (by polytime)))
  have houter : ComputableInPolyTime
      (fun x : HofBundleCtx × (ℤ × List ℤ) =>
        (hofPrimePool x.1.gate.1.arity x.1.tCur).flatMap fun p =>
          (List.range (hofShiftCount x.1.gate.1.arity x.1.B)).flatMap fun j =>
            let posW := x.2.2.map (hofPosWCap x.1.gate.1.arity p j)
            quadFn (x.1, (p, (posW, (posW.map (-·), hofR0 x.1.gate.1.arity p j x.2.1)))))
      (encProd encHofBundleCtx (encProd encIntBin (encList encIntBin)))
      (encList (Circuit.encGate encThresholdOp)) := by
    have _ := hneg
    have _ := hquad
    polytime
  refine (houter.comp hprep).of_enc_eq fun ctx => congrArg _ ?_
  unfold hofEmitGateBundle
  refine List.flatMap_congr fun p hp => List.flatMap_congr fun j _ => ?_
  have hpZ_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast (mem_hofPrimePool_spec hp).1.pos
  have hposEq : (((List.ofFn ctx.gate.1.weight).map (hofCoeffW ctx.gate.1.arity)).map
      (hofPosWCap ctx.gate.1.arity p j)) =
      ((List.ofFn fun i => hofCoeffW ctx.gate.1.arity (ctx.gate.1.weight i)).map fun c =>
        ((hofMixedCoeff ctx.gate.1.arity c j % (p : ℤ)).toNat : ℤ)) := by
    rw [List.map_ofFn]
    exact List.map_congr_left fun c _ => by
      have := Int.emod_lt_of_pos (hofMixedCoeff ctx.gate.1.arity c j) hpZ_pos
      have := Int.emod_nonneg (hofMixedCoeff ctx.gate.1.arity c j) hpZ_pos.ne'
      have hle : (hofMixedCoeff ctx.gate.1.arity c j % (p : ℤ)).toNat ≤ p := by omega
      simp only [hofPosWCap, Nat.min_eq_right hle]
  exact List.flatMap_congr fun _ _ => List.flatMap_congr fun _ _ => by
    simp only [hposEq, hofR0]

@[local fun_prop]
private theorem cpt_hofEmitGateBundle_app {α : Type} {enc : α ↪ List Bool}
    {fℓ fB fTC fTP fE : α → ℕ} {fDT : α → List ℕ} {fEx fBun : α → List (ℕ × ℕ)}
    {fG : α → IntThreshold.Op × List ℕ}
    (hℓ : ComputableInPolyTime fℓ enc encUnary) (hB : ComputableInPolyTime fB enc encUnary)
    (hTC : ComputableInPolyTime fTC enc encUnary) (hTP : ComputableInPolyTime fTP enc encUnary)
    (hE : ComputableInPolyTime fE enc encUnary)
    (hDT : ComputableInPolyTime fDT enc (encList encUnary))
    (hEx : ComputableInPolyTime fEx enc (encList (encProd encNat encNat)))
    (hBun : ComputableInPolyTime fBun enc (encList (encProd encNat encUnary)))
    (hG : ComputableInPolyTime fG enc (Circuit.encGate encIntThresholdOp)) :
    ComputableInPolyTime
      (fun a => hofEmitGateBundle (fℓ a) (fB a) (fTC a) (fTP a) (fE a) (fDT a) (fEx a) (fBun a)
        (fG a).1 (fG a).2)
      enc (encList (Circuit.encGate encThresholdOp)) :=
  cpt_hofEmitGateBundle.comp (show ComputableInPolyTime
    (fun a => HofBundleCtx.mk (fℓ a) (fB a) (fTC a) (fTP a) (fE a) (fDT a) (fEx a) (fBun a) (fG a))
    enc encHofBundleCtx by polytime)

private abbrev HofLayerBlks := List (List (Threshold.Op × List ℕ))
private abbrev HofLayerPair := HofLayerCtx × List ℕ

private theorem cpt_hofEmitLayer :
    ComputableInPolyTime
      (fun ctx : HofLayerCtx =>
        hofEmitLayer ctx.n ctx.B ctx.E ctx.ℓ ctx.tCur ctx.tPrev ctx.errMargin
          ctx.gates ctx.depthTab ctx.state)
      encHofLayerCtx encHofLayerState := by
  let encBlks : HofLayerBlks ↪ List Bool := encList (encList (Circuit.encGate encThresholdOp))
  let encCtxN := encProd encHofLayerCtx encUnary
  let encCtxL : HofLayerPair ↪ List Bool := encProd encHofLayerCtx (encList encUnary)
  let encPairN := encList (encProd encNat encNat)
  let encPairU := encList (encProd encNat encUnary)
  let encBunEl := encProd (Circuit.encGate encIntThresholdOp) encUnary
  let colBody (ctx : HofLayerCtx) (g : ℕ) : List (Threshold.Op × List ℕ) :=
    if 2 ≤ ctx.ℓ ∧ ctx.depthTab.getD (ctx.n + g) 0 = ctx.ℓ - 1 then
      let b := ctx.state.bundleTab.getD (ctx.n + g) (0, 0)
      [(.threshold (2 * b.2) (b.2 + ctx.E + 1), (List.range (2 * b.2)).map fun i => b.1 + 2 * i),
       (.threshold (2 * b.2) (b.2 - ctx.E), (List.range (2 * b.2)).map fun i => b.1 + 2 * i + 1)]
    else []
  have hcolBlocks := mapWithInput (f := colBody)
    (by polytime : ComputableInPolyTime (fun ctx : HofLayerCtx => List.range ctx.gates.length)
      encHofLayerCtx (encList encUnary))
    (show ComputableInPolyTime (fun p : HofLayerCtx × ℕ => colBody p.1 p.2)
      encCtxN (encList (Circuit.encGate encThresholdOp)) by
      have hb : ComputableInPolyTime
          (fun p : HofLayerCtx × ℕ => p.1.state.bundleTab.getD (p.1.n + p.2) (0, 0))
          encCtxN (encProd encNat encUnary) := by polytime
      have h2b2 : ComputableInPolyTime
          (fun p : HofLayerCtx × ℕ => 2 * (p.1.state.bundleTab.getD (p.1.n + p.2) (0, 0)).2)
          encCtxN encUnary := by polytime
      have _ := cpt_mkThresholdOp_unary h2b2
        (by polytime : ComputableInPolyTime (fun p : HofLayerCtx × ℕ =>
          (p.1.state.bundleTab.getD (p.1.n + p.2) (0, 0)).2 + p.1.E + 1) encCtxN encUnary)
      have _ := cpt_mkThresholdOp_unary h2b2
        (by polytime : ComputableInPolyTime (fun p : HofLayerCtx × ℕ =>
          (p.1.state.bundleTab.getD (p.1.n + p.2) (0, 0)).2 - p.1.E) encCtxN encUnary)
      have _ := cpt_hofPosLane hb
      have _ := cpt_hofNegLane hb
      polytime [colBody, Circuit.encGate])
  have hbunBlocks : ComputableInPolyTime
      (fun ctx : HofLayerCtx =>
        ctx.gates.zipIdx.map fun ((op, ws), g) =>
          if ctx.depthTab.getD (ctx.n + g) 0 = ctx.ℓ then
            hofEmitGateBundle ctx.ℓ ctx.B ctx.tCur ctx.tPrev ctx.errMargin ctx.depthTab
              ctx.state.exactTab ctx.state.bundleTab op ws
          else [])
      encHofLayerCtx encBlks := by polytime
  have hboth := id'.prod (hcolBlocks.prod hbunBlocks)
  have hcolBases :=
    (show ComputableInPolyTime (fun p : HofLayerCtx × HofLayerBlks =>
        hofPrefixSums (p.1.n + p.1.state.accGates.length) (p.2.map List.length))
      (encProd encHofLayerCtx encBlks) (encList encUnary) by polytime).comp (id'.prod hcolBlocks)
  have hbunBases :=
    (show ComputableInPolyTime (fun p : HofLayerCtx × (HofLayerBlks × HofLayerBlks) =>
        hofPrefixSums (p.1.n + p.1.state.accGates.length + p.2.1.flatten.length)
          (p.2.2.map List.length))
      (encProd encHofLayerCtx (encProd encBlks encBlks)) (encList encUnary) by polytime).comp hboth
  let exBody (p : HofLayerPair) (g : ℕ) : ℕ × ℕ :=
    if 2 ≤ p.1.ℓ ∧ p.1.depthTab.getD (p.1.n + g) 0 = p.1.ℓ - 1 then
      let b := p.2.getD g 0
      (b, b + 1)
    else p.1.state.exactTab.getD (p.1.n + g) (0, 0)
  have hexBody : ComputableInPolyTime (fun q : HofLayerPair × ℕ => exBody q.1 q.2)
      (encProd encCtxL encUnary) (encProd encNat encNat) := by
    have hb : ComputableInPolyTime (fun q : HofLayerPair × ℕ => q.1.2.getD q.2 0)
        (encProd encCtxL encUnary) encUnary := by polytime
    have _ := unary_to_binary.comp hb
    have _ := unary_to_binary.comp (unary_add' hb (const 1))
    polytime [exBody]
  have happ (e : ℕ × ℕ ↪ List Bool) : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × List (ℕ × ℕ) => p.1 ++ p.2)
      (encProd (encList e) (encList e)) (encList e) := by polytime
  have hex' :=
    ((happ (encProd encNat encNat)).comp
      ((listTakeWithInput
          (by polytime : ComputableInPolyTime (fun p : HofLayerPair => p.1.state.exactTab)
            encCtxL encPairN)
          (by polytime : ComputableInPolyTime (fun p : HofLayerPair => p.1.n)
            encCtxL encUnary)).prod
        (mapWithInput (f := exBody) (by polytime : ComputableInPolyTime
          (fun p : HofLayerPair => List.range p.1.gates.length) encCtxL (encList encUnary))
          hexBody))).comp (id'.prod hcolBases)
  let bunBody (p : HofLayerPair) (e : (IntThreshold.Op × List ℕ) × ℕ) : ℕ × ℕ :=
    if p.1.depthTab.getD (p.1.n + e.2) 0 = p.1.ℓ then
      (p.2.getD e.2 0, p.1.tCur * hofShiftCount e.1.1.arity p.1.B * (e.1.1.arity + 1) ^ 2)
    else (0, 0)
  have hbunBody : ComputableInPolyTime
      (fun q : HofLayerPair × ((IntThreshold.Op × List ℕ) × ℕ) => bunBody q.1 q.2)
      (encProd encCtxL encBunEl) (encProd encNat encUnary) := by
    have _ := unary_to_binary.comp (by polytime : ComputableInPolyTime
      (fun q : HofLayerPair × ((IntThreshold.Op × List ℕ) × ℕ) => q.1.2.getD q.2.2 0)
      (encProd encCtxL encBunEl) encUnary)
    polytime [bunBody]
  have hbun' :=
    ((happ (encProd encNat encUnary)).comp
      ((by polytime : ComputableInPolyTime (fun p : HofLayerPair =>
          List.replicate p.1.n (0, 0)) encCtxL encPairU).prod
        (mapWithInput (f := bunBody) (by polytime : ComputableInPolyTime
          (fun p : HofLayerPair => p.1.gates.zipIdx) encCtxL (encList encBunEl))
          hbunBody))).comp (id'.prod hbunBases)
  have hacc' :=
    (show ComputableInPolyTime (fun p : HofLayerCtx × (HofLayerBlks × HofLayerBlks) =>
        p.1.state.accGates ++ p.2.1.flatten ++ p.2.2.flatten)
      (encProd encHofLayerCtx (encProd encBlks encBlks))
      (encList (Circuit.encGate encThresholdOp)) by polytime).comp hboth
  exact (hacc'.prod (hex'.prod hbun')).of_enc_eq fun _ => rfl

private theorem cpt_hofEmitLayers (d : ℕ) : ∀ m : ℕ,
    ComputableInPolyTime
      (fun inp : HofLayersIn => hofEmitLayers d inp.n inp.K inp.B inp.E inp.gates inp.depthTab m)
      encHofLayersIn encHofLayerState := by
  intro m
  induction m with
  | zero => polytime [hofEmitLayers]
  | succ m ih =>
    have hlayer : ComputableInPolyTime
        (fun inp : HofLayersIn =>
          HofLayerCtx.mk inp.n inp.B inp.E (m + 1)
            (hofLayerPrecision inp.K inp.E (d - (m + 1)))
            (if m + 1 = 1 then 1 else hofLayerPrecision inp.K inp.E (d - m))
            (if m + 1 = 1 then 0 else hofLayerWeightCap inp.K inp.E (d - (m + 1)) * inp.E)
            inp.gates inp.depthTab
            (hofEmitLayers d inp.n inp.K inp.B inp.E inp.gates inp.depthTab m))
        encHofLayersIn encHofLayerCtx := by
      by_cases h1 : m + 1 = 1 <;> simp only [h1, ↓reduceIte] <;> polytime
    exact cpt_hofEmitLayer.comp hlayer

private abbrev HofRawC := ℕ × (List (IntThreshold.Op × List ℕ) × List ℕ)
private abbrev HofRawQ := HofRawC × (List ℕ × HofLayerState)

/-- Native `MultiTapeTM` polynomial-time white-box Hofmeister weight-reduction compiler at every
fixed constant depth `d : ℕ`. -/
theorem computableInPolyTime_compileIntThrDepth (d : ℕ) :
    ComputableInPolyTime (compileIntThrDepth d)
      (encIntThresholdCircuit 1) (encThresholdCircuit 1) := by
  let encC : HofRawC ↪ List Bool := encProd encUnary (Circuit.encCode encIntThresholdOp)
  let encQ : HofRawQ ↪ List Bool := encProd encC (encProd (encList encUnary) encHofLayerState)
  have hdt : ComputableInPolyTime
      (fun c : HofRawC => Circuit.rawDepthTable (σ := IntThreshold.signature) c.1 c.2.1)
      encC (encList encUnary) :=
    (Circuit.computableInPolyTime_rawDepthTable (σ := IntThreshold.signature)
      encIntThresholdOp).comp (by polytime : ComputableInPolyTime (fun c : HofRawC => (c.1, c.2.1))
        encC (encProd encUnary (encList (Circuit.encGate encIntThresholdOp))))
  have hst : ComputableInPolyTime
      (fun p : HofRawC × List ℕ =>
        hofEmitLayers d p.1.1 (hofRawMaxFanIn p.1.2.1) (hofRawMaxBitWidth p.1.2.1)
          (hofRawMaxCollision (hofRawMaxBitWidth p.1.2.1) p.1.2.1) p.1.2.1 p.2 d)
      (encProd encC (encList encUnary)) encHofLayerState :=
    (cpt_hofEmitLayers d d).comp (by polytime : ComputableInPolyTime (fun p : HofRawC × List ℕ =>
        HofLayersIn.mk p.1.1 (hofRawMaxFanIn p.1.2.1) (hofRawMaxBitWidth p.1.2.1)
          (hofRawMaxCollision (hofRawMaxBitWidth p.1.2.1) p.1.2.1) p.1.2.1 p.2)
      (encProd encC (encList encUnary)) encHofLayersIn)
  have houtW : ComputableInPolyTime (fun q : HofRawQ => q.1.2.2.getD 0 0) encQ encNat :=
    listGetD_binary (encA := encNat) 0 (by polytime) (const 0)
  have hdepW := listGetD_binary (encA := encUnary) 0
    (by polytime : ComputableInPolyTime (fun q : HofRawQ => q.2.1) encQ (encList encUnary)) houtW
  have hbunW := listGetD_binary (encA := encProd encNat encUnary) (0, 0)
    (by polytime : ComputableInPolyTime (fun q : HofRawQ => q.2.2.bundleTab)
      encQ (encList (encProd encNat encUnary))) houtW
  have hexW := listGetD_binary (encA := encProd encNat encNat) (0, 0)
    (by polytime : ComputableInPolyTime (fun q : HofRawQ => q.2.2.exactTab)
      encQ (encList (encProd encNat encNat))) houtW
  have hnU : ComputableInPolyTime (fun q : HofRawQ => q.1.1) encQ encUnary := by polytime
  have hnBin : ComputableInPolyTime (fun q : HofRawQ => q.1.1) encQ encNat :=
    unary_to_binary.comp hnU
  have hfb : ComputableInPolyTime (fun q : HofRawQ => ([(.threshold 0 1, [])], [q.1.1]))
      encQ (Circuit.encCode encThresholdOp) := by
    have _ := hnBin
    polytime [Circuit.encCode, Circuit.encGate]
  have hleaf : ComputableInPolyTime (fun q : HofRawQ => ([], [q.1.2.2.getD 0 0]))
      encQ (Circuit.encCode encThresholdOp) := by
    polytime [Circuit.encCode, Circuit.encGate]
  have hdBranch : ComputableInPolyTime
      (fun q : HofRawQ =>
        let b := q.2.2.bundleTab.getD (q.1.2.2.getD 0 0) (0, 0)
        let E := hofRawMaxCollision (hofRawMaxBitWidth q.1.2.1) q.1.2.1
        (q.2.2.accGates ++
          [(.threshold (2 * b.2) (b.2 + E + 1),
            (List.range (2 * b.2)).map fun idx => b.1 + 2 * idx)],
          [q.1.1 + q.2.2.accGates.length])) encQ (Circuit.encCode encThresholdOp) := by
    have _ := cpt_mkThresholdOp_unary
      (show ComputableInPolyTime (fun q : HofRawQ =>
        2 * (q.2.2.bundleTab.getD (q.1.2.2.getD 0 0) (0, 0)).2) encQ encUnary by polytime)
      (show ComputableInPolyTime (fun q : HofRawQ =>
        (q.2.2.bundleTab.getD (q.1.2.2.getD 0 0) (0, 0)).2 +
          hofRawMaxCollision (hofRawMaxBitWidth q.1.2.1) q.1.2.1 + 1) encQ encUnary by polytime)
    have _ := cpt_hofPosLane hbunW
    have _ : ComputableInPolyTime (fun q : HofRawQ => q.1.1 + q.2.2.accGates.length) encQ encNat :=
      unary_to_binary.comp
        (by polytime : ComputableInPolyTime (fun q : HofRawQ => q.1.1 + q.2.2.accGates.length)
          encQ encUnary)
    polytime [Circuit.encCode, Circuit.encGate]
  have hlowBranch : ComputableInPolyTime
      (fun q : HofRawQ => (q.2.2.accGates, [(q.2.2.exactTab.getD (q.1.2.2.getD 0 0) (0, 0)).1]))
      encQ (Circuit.encCode encThresholdOp) := by
    have _ := hexW
    polytime [Circuit.encCode, Circuit.encGate]
  have hbranch :=
    (unary_lt' (const d) hdepW).ite' hfb
      ((by polytime : ComputableInPolyTime
          (fun q : HofRawQ => decide (q.2.1.getD (q.1.2.2.getD 0 0) 0 = 0)) encQ encBool).ite'
        ((binary_lt' houtW hnBin).ite' hleaf hfb)
        ((by polytime : ComputableInPolyTime
          (fun q : HofRawQ => decide (q.2.1.getD (q.1.2.2.getD 0 0) 0 = d)) encQ encBool).ite'
            hdBranch hlowBranch))
  have hcode : ComputableInPolyTime (fun c : HofRawC => (c.1, compileIntThrCode d c.1 c.2.1 c.2.2))
      encC (encProd encUnary (Circuit.encCode encThresholdOp)) :=
    ((hnU.prod hbranch).comp (id'.prod (hdt.prod (hst.comp (id'.prod hdt))))).of_enc_eq fun c =>
      congrArg (encProd encUnary (Circuit.encCode encThresholdOp))
        (by simp [compileIntThrCode, decide_eq_true_eq])
  exact (hcode.comp (Circuit.computableInPolyTime_arity_code (σ := IntThreshold.signature)
    encIntThresholdOp 1)).of_enc_eq fun c => by
    rw [encThresholdCircuit, Circuit.encCircuit_apply]
    exact congrArg (encProd encUnary (Circuit.encCode encThresholdOp))
      (Prod.ext rfl (code_compileIntThrDepth d c))

end PolyTimeCompiler

/-! ### 5. Composed `Unbounded.extSignature` (`majority`) compiler -/

/-- Lowered `Unbounded.extSignature` (`majority`) Hofmeister compiler of `majorityCost`-depth
`≤ d + 1`. -/
@[expose] def compileIntThrDepthMajority (d : ℕ) (c : Σ n, Circuit IntThreshold.signature n 1) :
    Σ n, Circuit Unbounded.extSignature n 1 :=
  thresholdToMajoritySigma (compileIntThrDepth d c)

/-- Exact semantic correctness of `compileIntThrDepthMajority d` on all circuits of depth `≤ d`. -/
theorem eval_compileIntThrDepthMajority {d : ℕ} (c : Σ n, Circuit IntThreshold.signature n 1)
    (hd : c.snd.depth ≤ d) :
    (compileIntThrDepthMajority d c).snd.eval (Unbounded.extInterpretation majority) =
      c.snd.eval IntThreshold.interpretation :=
  (eval_thresholdToMajoritySigma (compileIntThrDepth d c)).trans (eval_compileIntThrDepth c hd)

/-- `compileIntThrDepthMajority d` achieves `majorityCost`-depth at most `d + 1`. -/
theorem majorityDepth_compileIntThrDepthMajority_le (d : ℕ)
    (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepthMajority d c).snd.depthWith majorityCost ≤ d + 1 :=
  (majorityDepth_thresholdToMajoritySigma_le (compileIntThrDepth d c)).trans
    (thresholdDepth_compileIntThrDepth_le d c)

/-- `compileIntThrDepthMajority d` achieves raw depth at most `2 * (d + 2)`. -/
theorem depth_compileIntThrDepthMajority_le (d : ℕ)
    (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepthMajority d c).snd.depth ≤ 2 * (d + 2) :=
  (depth_thresholdToMajoritySigma_le (compileIntThrDepth d c)).trans
    (Nat.mul_le_mul_left 2 (depth_compileIntThrDepth_le d c))

/-- Native `MultiTapeTM` polynomial-time Hofmeister compiler directly into
`Unbounded.encExtCircuit 1`. -/
theorem computableInPolyTime_compileIntThrDepthMajority (d : ℕ) :
    ComputableInPolyTime (compileIntThrDepthMajority d)
      (encIntThresholdCircuit 1) (Unbounded.encExtCircuit 1) :=
  computableInPolyTime_thresholdToMajoritySigma.comp (computableInPolyTime_compileIntThrDepth d)

end Cslib.Circuits.Boolean.WeightedThreshold
