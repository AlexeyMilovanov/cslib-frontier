/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogCFL.UniformScan.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Reachable-State Bounds for `UniformScan`

Establishes the uniform polynomial-magnitude invariant `StateBound` on every reachable
configuration `(st, stk)` of `scanMachine` starting from `initScanState` (including all
non-surviving branches), pairing field bounds with the pushdown stack-potential invariant
`dfsStackInv`.

## Main definitions

* `Cslib.Complexity.LogCFL.UniformScan.encodeGateStack`: bit-stack encoding of pending right-child
  gates during DFS.
* `Cslib.Complexity.LogCFL.UniformScan.dfsStackInv`: phase-indexed stack-potential invariant
  bounding `dfsW + dfsPotential * maxGateW ≤ maxDfsW`.
* `Cslib.Complexity.LogCFL.UniformScan.ScanPhase.isOrCheck`,
  `Cslib.Complexity.LogCFL.UniformScan.ScanPhase.inCand`,
  `Cslib.Complexity.LogCFL.UniformScan.ScanPhase.inScan`,
  `Cslib.Complexity.LogCFL.UniformScan.ScanPhase.isDfsOrQ`: phase classifiers used to state
  phase-conditional index bounds in `StateBound`.
* `Cslib.Complexity.LogCFL.UniformScan.StateBound`: uniform polynomial-magnitude invariant on all
  registers and the pushdown stack.

## Main results

* `Cslib.Complexity.LogCFL.UniformScan.reachable_stateBound`: every configuration reachable from
  `(initScanState, [])` satisfies `StateBound`.

## Implementation notes

Step preservation (`stateBound_step`) dispatches through reusable frame-preservation constructors
(`StateBound.toHalt`, `toOuter`, `stepOuterGate`, `enterScan`, `nextScanCand`, `stepDfs`,
`stepOrQ`) and splits the DFS cases into three focused phase-group lemmas (`dfsCore`, `dfsPushPop`,
`dfsOr`).

## References

* [K. Reinhardt, E. Allender, *Making Nondeterminism Unambiguous*, SIAM J. Comput. 29(4),
  Theorem 4.1][ReinhardtAllender2000]
-/

public section

namespace Cslib.Complexity.LogCFL.UniformScan

open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
open Cslib.Complexity.LogCFL.BalancedEncoding
open _root_.Turing _root_.Turing.AuxPDA

section StateBoundDefs

attribute [local instance low] Classical.propDecidable

/-- Encode a list of pending right-child gates on the pushdown stack. -/
@[expose] def encodeGateStack {N : ℕ} : List (Fin N) → List BitStackSym
  | [] => []
  | r :: gs => pushEncodedNat r.val (encodeGateStack gs)

/-- Phase classifier for `orCheck1`/`orCheck2` (where `seenCount` may be `candU + 1`). -/
@[expose] def ScanPhase.isOrCheck : ScanPhase → Bool
  | .orCheck1 | .orCheck2 => true
  | _ => false

/-- Phase classifier for phases with an active scan candidate `candU < gatesW`. -/
@[expose] def ScanPhase.inCand : ScanPhase → Bool
  | .scanBranch | .orCheck1 | .orCheck2 | .dfsStep | .dfsPushDelim | .dfsPushBit
  | .dfsPopBit | .dfsPopDone | .dfsGuessOr | .dfsOrQ1 | .dfsOrQ2 => true
  | _ => false

/-- Phase classifier for all scan and DFS phases (where `outerGate < gatesW`). -/
@[expose] def ScanPhase.inScan : ScanPhase → Bool
  | .initSeed | .outerLoop | .haltReject | .haltDone => false
  | _ => true

/-- Phase classifier for DFS OR-child query phases (`dfsOrQ1`/`dfsOrQ2`). -/
@[expose] def ScanPhase.isDfsOrQ : ScanPhase → Bool
  | .dfsOrQ1 | .dfsOrQ2 => true
  | _ => false

variable {k : ℕ} {StackSym State : Type} [Fintype StackSym] [Fintype State]
variable (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ) (targetAccept : Bool) (w : List Bool)

/-- Stack-potential invariant for DFS phases (and `stk = []` outside DFS). -/
@[expose] def dfsStackInv (st : ScanState) (stk : List BitStackSym) : Prop :=
  let C := circuitW M cSpace At Dt w
  let W := maxGateW M cSpace At Dt w
  let D := maxDfsW M cSpace At Dt w
  match st.phase with
  | .dfsStep | .dfsGuessOr | .dfsOrQ1 | .dfsOrQ2 =>
      ∃ (cur : Fin (gatesW M cSpace At Dt w)) (gs : List (Fin (gatesW M cSpace At Dt w))),
        st.dfs.dfsCur = cur.val ∧ stk = encodeGateStack gs ∧
        st.dfs.dfsW + C.dfsPotential cur gs * W ≤ D
  | .dfsPushDelim | .dfsPushBit =>
      ∃ (cur r : Fin (gatesW M cSpace At Dt w)) (gs : List (Fin (gatesW M cSpace At Dt w))),
        st.dfs.dfsCur = cur.val ∧ st.dfs.pushVal ≤ r.val ∧
        (bitsOfNat st.dfs.pushVal).map some ++ stk =
          pushEncodedNat r.val (encodeGateStack gs) ∧
        st.dfs.dfsW + C.dfsPotential cur (r :: gs) * W ≤ D
  | .dfsPopBit =>
      ∃ (r : Fin (gatesW M cSpace At Dt w)) (gs : List (Fin (gatesW M cSpace At Dt w)))
        (bs : List Bool),
        stk = bs.map some ++ (none :: encodeGateStack gs) ∧
        bs.foldl (fun a b => 2 * a + b.toNat) st.dfs.popAcc = r.val ∧
        st.dfs.dfsW + C.dfsPotential r gs * W ≤ D
  | .dfsPopDone =>
      ∃ (r : Fin (gatesW M cSpace At Dt w)) (gs : List (Fin (gatesW M cSpace At Dt w))),
        st.dfs.dfsCur = r.val ∧ stk = encodeGateStack gs ∧
        st.dfs.dfsW + C.dfsPotential r gs * W ≤ D
  | .haltReject | .haltDone => True
  | _ => stk = []

/-- Uniform polynomial field bounds preserved by every reachable step (including non-surviving
branches). -/
structure StateBound (st : ScanState) (stk : List BitStackSym) : Prop where
  /-- Fixed machine configuration equals `cfgW`. -/
  cfg_eq : st.cfg = cfgW M cSpace At Dt w
  /-- Current Justesen seed fits in `seedLenW` bits. -/
  seed_lt : st.outer.seed < 2 ^ seedLenW M cSpace At Dt w
  /-- Current AND-layer index is at most `roundsW + 1`. -/
  layerM_le : st.outer.layerM ≤ roundsW At Dt w + 1
  /-- Outer sweep mode is `0` (tie check) or `1` (next-layer summary). -/
  outerMode_le : st.outer.outerMode ≤ 1
  /-- Outer sweep gate cursor is at most `gatesW`. -/
  outerGate_le : st.outer.outerGate ≤ gatesW M cSpace At Dt w
  /-- Current-layer satisfied AND-gate count is at most `gatesW`. -/
  curCount_le : st.outer.curCount ≤ gatesW M cSpace At Dt w
  /-- Next-layer satisfied AND-gate count is bounded by `outerGate`. -/
  nextCount_le : st.outer.nextCount ≤ st.outer.outerGate
  /-- Current-layer weight sum is bounded by `3 * gatesW * maxDfsW`. -/
  curSum_le : st.outer.curSum ≤ 3 * gatesW M cSpace At Dt w * maxDfsW M cSpace At Dt w
  /-- Next-layer weight sum is bounded by `outerGate * (3 * maxDfsW)`. -/
  nextSum_le : st.outer.nextSum ≤ st.outer.outerGate * (3 * maxDfsW M cSpace At Dt w)
  /-- Saved left-child minimum weight is at most `maxDfsW`. -/
  andLeftW_le : st.outer.andLeftW ≤ maxDfsW M cSpace At Dt w
  /-- Target OR-gate index is at most `gatesW`. -/
  targetOr_le : st.scan.targetOr ≤ gatesW M cSpace At Dt w
  /-- Scan return dispatch slot is in `{0, 1, 2, 3}`. -/
  scanSlot_le : st.scan.scanSlot ≤ 3
  /-- Candidate scan gate cursor is at most `gatesW`. -/
  candU_le : st.scan.candU ≤ gatesW M cSpace At Dt w
  /-- Seen candidate count during OR scan is at most `gatesW`. -/
  seenCount_le : st.scan.seenCount ≤ gatesW M cSpace At Dt w
  /-- Seen candidate weight sum during OR scan is at most `gatesW * maxDfsW`. -/
  seenSum_le : st.scan.seenSum ≤ gatesW M cSpace At Dt w * maxDfsW M cSpace At Dt w
  /-- Best OR-child minimum weight found so far is at most `maxDfsW`. -/
  gMinW_le : st.scan.gMinW ≤ maxDfsW M cSpace At Dt w
  /-- Current DFS gate index is at most `gatesW`. -/
  dfsCur_le : st.dfs.dfsCur ≤ gatesW M cSpace At Dt w
  /-- Accumulated DFS proof-tree weight is at most `maxDfsW`. -/
  dfsW_le : st.dfs.dfsW ≤ maxDfsW M cSpace At Dt w
  /-- Remaining right-child value being pushed onto the bit stack is at most `gatesW`. -/
  pushVal_le : st.dfs.pushVal ≤ gatesW M cSpace At Dt w
  /-- Bit-accumulator for popping a gate index from the bit stack is at most `gatesW`. -/
  popAcc_le : st.dfs.popAcc ≤ gatesW M cSpace At Dt w
  /-- Remaining bits to guess for an OR child are at most `gateBits`. -/
  guessRem_le : st.dfs.guessRem ≤ (cfgW M cSpace At Dt w).gateBits
  /-- Partially guessed OR-child index fits in `gateBits - guessRem` bits. -/
  guessVal_lt : st.dfs.guessVal < 2 ^ ((cfgW M cSpace At Dt w).gateBits - st.dfs.guessRem)
  /-- Phase-indexed pushdown stack-potential invariant. -/
  stack_inv : dfsStackInv M cSpace At Dt w st stk
  /-- When `outerMode = 1`, `layerM < roundsW + 1` so advancing to `layerM + 1` stays in range. -/
  mode1_layer : st.outer.outerMode = 1 → st.outer.layerM < roundsW At Dt w + 1
  /-- `seenCount` is bounded by `candU` (or `candU + 1` during `orCheck1`/`orCheck2`). -/
  seenCount_cand : st.scan.seenCount ≤ st.scan.candU + st.phase.isOrCheck.toNat
  /-- `seenSum` is bounded by `(candU + isOrCheck) * maxDfsW`. -/
  seenSum_cand :
    st.scan.seenSum ≤ (st.scan.candU + st.phase.isOrCheck.toNat) * maxDfsW M cSpace At Dt w
  /-- In candidate-active scan/DFS phases, `candU < gatesW`. -/
  orCheck_candLt : st.phase.inCand = true → st.scan.candU < gatesW M cSpace At Dt w
  /-- In all scan, `scanReturn`, and DFS phases, `outerGate < gatesW`. -/
  inScan_gateLt : st.phase.inScan = true → st.outer.outerGate < gatesW M cSpace At Dt w
  /-- In `dfsOrQ1`/`dfsOrQ2`, `guessVal < gatesW`. -/
  orQ_guessLt : st.phase.isDfsOrQ = true → st.dfs.guessVal < gatesW M cSpace At Dt w
  /-- In `dfsOrQ2`, `qBit1` caches the first input-query bit for `dfsCur`. -/
  dfsOrQ2_qBit1 : st.phase = .dfsOrQ2 →
    st.dfs.qBit1 = w.getD (orChildQuery1 (k := k) (StackSym := StackSym) (State' := Option State)
      (surfW M cSpace w) (roundsW At Dt w) w.length (sN cSpace w) st.dfs.dfsCur) false

private theorem stateBound_init :
    StateBound M cSpace At Dt w (initScanState M cSpace At Dt w) [] where
  cfg_eq := rfl
  seed_lt := Nat.two_pow_pos _
  layerM_le := Nat.zero_le _
  outerMode_le := Nat.zero_le _
  outerGate_le := Nat.zero_le _
  curCount_le := Nat.zero_le _
  nextCount_le := Nat.zero_le _
  curSum_le := Nat.zero_le _
  nextSum_le := Nat.zero_le _
  andLeftW_le := Nat.zero_le _
  targetOr_le := Nat.zero_le _
  scanSlot_le := Nat.zero_le _
  candU_le := Nat.zero_le _
  seenCount_le := Nat.zero_le _
  seenSum_le := Nat.zero_le _
  gMinW_le := Nat.zero_le _
  dfsCur_le := Nat.zero_le _
  dfsW_le := Nat.zero_le _
  pushVal_le := Nat.zero_le _
  popAcc_le := Nat.zero_le _
  guessRem_le := Nat.zero_le _
  guessVal_lt := Nat.two_pow_pos _
  stack_inv := rfl
  mode1_layer := by simp
  seenCount_cand := Nat.zero_le _
  seenSum_cand := Nat.zero_le _
  orCheck_candLt := nofun
  inScan_gateLt := nofun
  orQ_guessLt := nofun
  dfsOrQ2_qBit1 := nofun

/-! ### `StateBound` frame-preservation constructors -/

section StateBoundFrames

variable {M : AuxPDA k Bool StackSym State} {cSpace At Dt : ℕ} {w : List Bool}

private lemma StateBound.seen_notOC {st : ScanState} {stk : List BitStackSym}
    (hb : StateBound M cSpace At Dt w st stk) (hph : st.phase.isOrCheck = false) :
    st.scan.seenCount ≤ st.scan.candU ∧
    st.scan.seenSum ≤ st.scan.candU * maxDfsW M cSpace At Dt w :=
  ⟨by simpa [hph] using hb.seenCount_cand, by simpa [hph] using hb.seenSum_cand⟩

private lemma StateBound.dfsStack_of_eq {st : ScanState} {stk : List BitStackSym}
    (hb : StateBound M cSpace At Dt w st stk)
    (hph : st.phase = .dfsStep ∨ st.phase = .dfsPopDone ∨
      st.phase = .dfsGuessOr ∨ st.phase = .dfsOrQ1 ∨ st.phase = .dfsOrQ2) :
    ∃ (cur : Fin (gatesW M cSpace At Dt w)) (gs : List (Fin (gatesW M cSpace At Dt w))),
      st.dfs.dfsCur = cur.val ∧ stk = encodeGateStack gs ∧
      st.dfs.dfsW + (circuitW M cSpace At Dt w).dfsPotential cur gs * maxGateW M cSpace At Dt w ≤
        maxDfsW M cSpace At Dt w := by
  have h := hb.stack_inv
  unfold dfsStackInv at h
  rcases hph with hph | hph | hph | hph | hph <;> rw [hph] at h <;> exact h

private lemma StateBound.toHalt {st : ScanState} {stk : List BitStackSym}
    (hb : StateBound M cSpace At Dt w st stk) (hph : st.phase.isOrCheck = false)
    {ph : ScanPhase} (hph' : ph = .haltReject ∨ ph = .haltDone) (res : Bool := st.resultAccept) :
    StateBound M cSpace At Dt w { st with phase := ph, resultAccept := res } stk := by
  obtain ⟨hsc, hss⟩ := hb.seen_notOC hph
  rcases hph' with rfl | rfl <;>
    exact { hb with
      stack_inv := trivial, seenCount_cand := hsc, seenSum_cand := hss
      orCheck_candLt := nofun, inScan_gateLt := nofun, orQ_guessLt := nofun
      dfsOrQ2_qBit1 := nofun }

private lemma StateBound.toOuter {st : ScanState}
    (hb : StateBound M cSpace At Dt w st []) (hph : st.phase.isOrCheck = false)
    {ph : ScanPhase} (hph' : ph = .outerLoop ∨ ph = .initSeed) {o' : OuterState}
    (hsd : o'.seed < 2 ^ seedLenW M cSpace At Dt w := by exact hb.seed_lt)
    (hlm : o'.layerM ≤ roundsW At Dt w + 1 := by exact hb.layerM_le)
    (hmd : o'.outerMode ≤ 1 := by exact hb.outerMode_le)
    (hog : o'.outerGate ≤ gatesW M cSpace At Dt w := by exact hb.outerGate_le)
    (hcc : o'.curCount ≤ gatesW M cSpace At Dt w := by exact hb.curCount_le)
    (hnc : o'.nextCount ≤ o'.outerGate := by exact hb.nextCount_le)
    (hcs : o'.curSum ≤ 3 * gatesW M cSpace At Dt w * maxDfsW M cSpace At Dt w := by
      exact hb.curSum_le)
    (hns : o'.nextSum ≤ o'.outerGate * (3 * maxDfsW M cSpace At Dt w) := by exact hb.nextSum_le)
    (halw : o'.andLeftW ≤ maxDfsW M cSpace At Dt w := by exact hb.andLeftW_le)
    (hm1 : o'.outerMode = 1 → o'.layerM < roundsW At Dt w + 1 := by exact hb.mode1_layer) :
    StateBound M cSpace At Dt w { st with phase := ph, outer := o' } [] := by
  obtain ⟨hsc, hss⟩ := hb.seen_notOC hph
  rcases hph' with rfl | rfl <;>
    exact { hb with
      seed_lt := hsd, layerM_le := hlm, outerMode_le := hmd, outerGate_le := hog,
      curCount_le := hcc, nextCount_le := hnc, curSum_le := hcs, nextSum_le := hns,
      andLeftW_le := halw, stack_inv := rfl, mode1_layer := hm1,
      seenCount_cand := hsc, seenSum_cand := hss,
      orCheck_candLt := nofun, inScan_gateLt := nofun, orQ_guessLt := nofun,
      dfsOrQ2_qBit1 := nofun }

private lemma StateBound.stepOuterGate {st : ScanState}
    (hb : StateBound M cSpace At Dt w st []) (hph : st.phase.isOrCheck = false)
    (hOG : st.outer.outerGate < gatesW M cSpace At Dt w)
    {nc ns : ℕ} (hnc : nc ≤ st.outer.outerGate + 1)
    (hns : ns ≤ (st.outer.outerGate + 1) * (3 * maxDfsW M cSpace At Dt w)) :
    StateBound M cSpace At Dt w
      { st with
        phase := .outerLoop
        outer := { st.outer with
          outerGate := st.outer.outerGate + 1, nextCount := nc, nextSum := ns } } [] :=
  hb.toOuter hph (Or.inl rfl) (hog := hOG) (hnc := hnc) (hns := hns)

private lemma StateBound.enterScan {st : ScanState}
    (hb : StateBound M cSpace At Dt w st [])
    (hOG : st.outer.outerGate < gatesW M cSpace At Dt w)
    {alw tgt slot : ℕ} (halw : alw ≤ maxDfsW M cSpace At Dt w)
    (htgt : tgt ≤ gatesW M cSpace At Dt w) (hslot : slot ≤ 3) :
    StateBound M cSpace At Dt w
      { st with
        phase := .scanGate
        outer := { st.outer with andLeftW := alw }
        scan := ⟨tgt, slot, 0, 0, 0, false, 0, false⟩ } [] :=
  { hb with
    andLeftW_le := halw, targetOr_le := htgt, scanSlot_le := hslot
    candU_le := Nat.zero_le _, seenCount_le := Nat.zero_le _
    seenSum_le := Nat.zero_le _, gMinW_le := Nat.zero_le _
    stack_inv := rfl, seenCount_cand := Nat.zero_le _, seenSum_cand := Nat.zero_le _
    orCheck_candLt := nofun, inScan_gateLt := fun _ => hOG
    orQ_guessLt := nofun, dfsOrQ2_qBit1 := nofun }

private lemma StateBound.nextScanCand {st : ScanState}
    (hb : StateBound M cSpace At Dt w st [])
    (hOG : st.outer.outerGate < gatesW M cSpace At Dt w)
    (hU : st.scan.candU < gatesW M cSpace At Dt w)
    {gf gt : Bool} {gmw : ℕ} (hgmw : gmw ≤ maxDfsW M cSpace At Dt w)
    (hsc : st.scan.seenCount ≤ st.scan.candU + 1)
    (hss : st.scan.seenSum ≤ (st.scan.candU + 1) * maxDfsW M cSpace At Dt w) :
    StateBound M cSpace At Dt w
      { st with
        phase := .scanGate
        scan := { st.scan with
          candU := st.scan.candU + 1, gFound := gf, gMinW := gmw, gTie := gt } } [] :=
  { hb with
    candU_le := hU, gMinW_le := hgmw, stack_inv := rfl
    seenCount_cand := hsc, seenSum_cand := hss
    orCheck_candLt := nofun, inScan_gateLt := fun _ => hOG
    orQ_guessLt := nofun, dfsOrQ2_qBit1 := nofun }

private lemma StateBound.stepDfs {st : ScanState} {stk stk' : List BitStackSym}
    (hb : StateBound M cSpace At Dt w st stk) (hph : st.phase.isOrCheck = false)
    (hOG : st.outer.outerGate < gatesW M cSpace At Dt w)
    (hU : st.scan.candU < gatesW M cSpace At Dt w)
    {ph' : ScanPhase} (hOC' : ph'.isOrCheck = false := by rfl)
    (hOrQ' : ph'.isDfsOrQ = false := by rfl) (hNotQ2 : ph' ≠ .dfsOrQ2 := by decide)
    {d' : DfsState}
    (hcur : d'.dfsCur ≤ gatesW M cSpace At Dt w := by exact hb.dfsCur_le)
    (hw : d'.dfsW ≤ maxDfsW M cSpace At Dt w := by exact hb.dfsW_le)
    (hpv : d'.pushVal ≤ gatesW M cSpace At Dt w := by exact hb.pushVal_le)
    (hpa : d'.popAcc ≤ gatesW M cSpace At Dt w := by exact hb.popAcc_le)
    (hgr : d'.guessRem ≤ (cfgW M cSpace At Dt w).gateBits := by exact hb.guessRem_le)
    (hgv : d'.guessVal < 2 ^ ((cfgW M cSpace At Dt w).gateBits - d'.guessRem) := by
      exact hb.guessVal_lt)
    (hstk : dfsStackInv M cSpace At Dt w { st with phase := ph', dfs := d' } stk') :
    StateBound M cSpace At Dt w { st with phase := ph', dfs := d' } stk' := by
  obtain ⟨hsc, hss⟩ := hb.seen_notOC hph
  exact { hb with
    dfsCur_le := hcur, dfsW_le := hw, pushVal_le := hpv, popAcc_le := hpa
    guessRem_le := hgr, guessVal_lt := hgv, stack_inv := hstk
    seenCount_cand := by simpa [hOC'] using hsc
    seenSum_cand := by simpa [hOC'] using hss
    orCheck_candLt := fun _ => hU, inScan_gateLt := fun _ => hOG
    orQ_guessLt := fun h => by
      rw [hOrQ'] at h
      exact nomatch h
    dfsOrQ2_qBit1 := fun h => (hNotQ2 h).elim }

private lemma StateBound.stepOrQ {st : ScanState} {stk : List BitStackSym}
    (hb : StateBound M cSpace At Dt w st stk) (hph : st.phase.isOrCheck = false)
    (hOG : st.outer.outerGate < gatesW M cSpace At Dt w)
    (hU : st.scan.candU < gatesW M cSpace At Dt w)
    {ph' : ScanPhase} (hph' : ph' = .dfsOrQ1 ∨ ph' = .dfsOrQ2)
    (qb : Bool) (hgv : st.dfs.guessVal < gatesW M cSpace At Dt w)
    (hq1 : ph' = .dfsOrQ2 → qb = w.getD (orChildQuery1 (k := k) (StackSym := StackSym)
      (State' := Option State) (surfW M cSpace w) (roundsW At Dt w) w.length (sN cSpace w)
      st.dfs.dfsCur) false)
    (hstk : dfsStackInv M cSpace At Dt w
      { st with phase := ph', dfs := { st.dfs with qBit1 := qb } } stk) :
    StateBound M cSpace At Dt w
      { st with phase := ph', dfs := { st.dfs with qBit1 := qb } } stk := by
  obtain ⟨hsc, hss⟩ := hb.seen_notOC hph
  rcases hph' with rfl | rfl <;>
    exact { hb with
      stack_inv := hstk, seenCount_cand := hsc, seenSum_cand := hss
      orCheck_candLt := fun _ => hU, inScan_gateLt := fun _ => hOG
      orQ_guessLt := fun _ => hgv, dfsOrQ2_qBit1 := hq1 }

end StateBoundFrames

/-! ### Step-by-step preservation of `StateBound` -/

private theorem stateBound_step_dfsCore {st : ScanState} {stk : List BitStackSym} {b : Bool}
    (hb : StateBound M cSpace At Dt w st stk) (hph : st.phase = .dfsStep) :
    StateBound M cSpace At Dt w
      ((scanMachine M cSpace targetAccept).stepState w st stk b)
      (stepNextStack (scanMachine M cSpace targetAccept) w st stk b) := by
  rcases st with ⟨cfg, phase, res, outer, scan, dfs⟩
  have hcfg : cfg = cfgW M cSpace At Dt w := hb.cfg_eq
  subst hcfg
  dsimp only at hph
  subst hph
  let C := circuitW M cSpace At Dt w
  let W := maxGateW M cSpace At Dt w
  let D := maxDfsW M cSpace At Dt w
  obtain ⟨cur, gs, hcurEq, hstkEq, hpot⟩ := hb.dfsStack_of_eq (Or.inl rfl)
  have hpot' : dfs.dfsW + C.dfsPotential cur gs * W ≤ D := hpot
  dsimp only at hcurEq
  have hOGlt := hb.inScan_gateLt rfl
  have hUlt := hb.orCheck_candLt rfl
  have hgk := gateKind_circuitW M cSpace At Dt w cur
  change match C.kind cur with | _ => _ at hgk
  simp only [stepNextStack, CountingStackMachine.stepState, scanMachine, scanNextPhase,
    cfgW_fields, hcurEq]
  match hk : C.kind cur with
  -- Leaf gate: either finish DFS (empty stack -> `.orCheck1`) or pop pending right child.
  | .leaf false =>
    rw [hk] at hgk
    exact hgk.elim
  | .leaf true =>
    rw [hk] at hgk
    simp only [hgk, ↓reduceIte]
    cases gs with
    | nil =>
      obtain ⟨hSC, hSS⟩ := hb.seen_notOC rfl
      dsimp only at hSC hSS hUlt
      simp only [hstkEq, encodeGateStack, List.head?_nil]
      refine { hb with
        seenCount_le := Nat.succ_le_of_lt (hSC.trans_lt hUlt),
        seenSum_le := by
          calc scan.seenSum + dfs.dfsW
              ≤ scan.candU * D + D := Nat.add_le_add hSS hb.dfsW_le
            _ = (scan.candU + 1) * D := by ring
            _ ≤ gatesW M cSpace At Dt w * D := Nat.mul_le_mul_right D hUlt,
        stack_inv := rfl,
        seenCount_cand := Nat.succ_le_succ hSC,
        seenSum_cand := by
          dsimp only [ScanPhase.isOrCheck, Bool.toNat, cond]
          calc scan.seenSum + dfs.dfsW
              ≤ scan.candU * D + D := Nat.add_le_add hSS hb.dfsW_le
            _ = (scan.candU + 1) * D := by ring,
        orCheck_candLt := fun _ => hUlt, inScan_gateLt := fun _ => hOGlt
        orQ_guessLt := nofun, dfsOrQ2_qBit1 := nofun }
    | cons r tail =>
      have hpotTail : C.dfsPotential r tail ≤ C.dfsPotential cur (r :: tail) := by
        unfold LayeredSemiUnboundedCircuit.dfsPotential
        simp only [List.map_cons, List.sum_cons]
        omega
      have hpotR : dfs.dfsW + C.dfsPotential r tail * W ≤ D :=
        (Nat.add_le_add_left (Nat.mul_le_mul_right W hpotTail) _).trans hpot
      cases hbits : bitsOfNat r.val with
      | nil =>
        have hr0 : r.val = 0 := by
          have := foldl_bitsOfNat r.val
          rw [hbits] at this
          exact this.symm
        have hstkNone : stk = none :: encodeGateStack tail := by
          simpa only [encodeGateStack, pushEncodedNat, hbits, List.map_nil, List.nil_append]
            using hstkEq
        simp only [hstkNone, List.head?_cons]
        exact hb.stepDfs rfl hOGlt hUlt (hcur := Nat.zero_le _)
          (hstk := ⟨r, tail, hr0.symm, rfl, hpotR⟩)
      | cons bit bs =>
        have hstkBit : stk = some bit :: (bs.map some ++ (none :: encodeGateStack tail)) := by
          simpa only [encodeGateStack, pushEncodedNat, hbits, List.map_cons, List.cons_append]
            using hstkEq
        have hfold : bs.foldl (fun a x => 2 * a + x.toNat) bit.toNat = r.val := by
          have := foldl_bitsOfNat r.val
          rw [hbits] at this
          simpa [List.foldl_cons] using this
        simp only [hstkBit, List.head?_cons]
        exact hb.stepDfs rfl hOGlt hUlt (hcur := cur.isLt.le)
          (hpa := ((le_foldl_bitsOfNat bs bit.toNat).trans_eq hfold).trans r.isLt.le)
          (hstk := ⟨r, tail, bs, rfl, hfold, hpotR⟩)
  -- Unary AND gate: descend to child `c`, paying `wt cur < W` from the potential drop.
  | .and (.unary c) =>
    rw [hk] at hgk
    obtain ⟨htag1, hc1⟩ := hgk
    have hpotDec : C.dfsPotential c gs + 1 ≤ C.dfsPotential cur gs := by
      have h1 := C.layer_andUnary hk
      unfold LayeredSemiUnboundedCircuit.dfsPotential
      have hpow : 2 ^ (C.layer c + 1) < 2 ^ (C.layer cur + 1) :=
        Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
      have := Nat.one_le_two_pow (n := C.layer c + 1)
      omega
    have hwLt : evalGateWeight (cfgW M cSpace At Dt w) outer.seed cur.val < W :=
      evalGateWeight_lt_maxGateW M cSpace At Dt w rfl hb.seed_lt cur
    have hpotNew : (dfs.dfsW + evalGateWeight (cfgW M cSpace At Dt w) outer.seed cur.val) +
        C.dfsPotential c gs * W ≤ D := by
      nlinarith [Nat.mul_le_mul_right W hpotDec]
    simp only [htag1, hc1, Nat.one_ne_zero, ↓reduceIte]
    exact hb.stepDfs rfl hOGlt hUlt (hcur := c.isLt.le)
      (hw := le_trans (Nat.le_add_right _ _) hpotNew) (hstk := ⟨c, gs, rfl, hstkEq, hpotNew⟩)
  -- Binary AND gate: push right child `r`, descend to `l`, paying `wt cur < W` from potential drop.
  | .and (.binary l r) =>
    rw [hk] at hgk
    obtain ⟨htag2, hc1, hc2⟩ := hgk
    have hpotDec : C.dfsPotential l (r :: gs) + 1 ≤ C.dfsPotential cur gs := by
      have hlr := C.layer_andBinary hk
      simp only [LayeredSemiUnboundedCircuit.dfsPotential, List.map_cons, List.sum_cons]
      rw [hlr.1, hlr.2, pow_succ, mul_two]
      have : 1 ≤ 2 ^ C.layer cur := Nat.one_le_two_pow
      omega
    have hwLt : evalGateWeight (cfgW M cSpace At Dt w) outer.seed cur.val < W :=
      evalGateWeight_lt_maxGateW M cSpace At Dt w rfl hb.seed_lt cur
    have hpotNew : (dfs.dfsW + evalGateWeight (cfgW M cSpace At Dt w) outer.seed cur.val) +
        C.dfsPotential l (r :: gs) * W ≤ D := by
      nlinarith [Nat.mul_le_mul_right W hpotDec]
    simp only [htag2, hc1, hc2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    exact hb.stepDfs rfl hOGlt hUlt (hcur := l.isLt.le)
      (hw := le_trans (Nat.le_add_right _ _) hpotNew) (hpv := r.isLt.le)
      (hstk := ⟨l, r, gs, rfl, le_rfl, hstkEq ▸ rfl, hpotNew⟩)
  -- OR gate: enter `.dfsGuessOr` with `guessRem = gateBits`, `guessVal = 0`.
  | .or =>
    rw [hk] at hgk
    simp only [hgk, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    exact hb.stepDfs rfl hOGlt hUlt (hcur := cur.isLt.le) (hgr := le_rfl)
      (hgv := Nat.two_pow_pos _) (hstk := ⟨cur, gs, rfl, hstkEq, hpot⟩)

private theorem stateBound_step_dfsPushPop {st : ScanState} {stk : List BitStackSym} {b : Bool}
    (hb : StateBound M cSpace At Dt w st stk)
    (hph : st.phase = .dfsPushDelim ∨ st.phase = .dfsPushBit ∨
      st.phase = .dfsPopBit ∨ st.phase = .dfsPopDone) :
    StateBound M cSpace At Dt w
      ((scanMachine M cSpace targetAccept).stepState w st stk b)
      (stepNextStack (scanMachine M cSpace targetAccept) w st stk b) := by
  let C := circuitW M cSpace At Dt w
  let W := maxGateW M cSpace At Dt w
  let D := maxDfsW M cSpace At Dt w
  have hnotOC : st.phase.isOrCheck = false := by
    rcases hph with h | h | h | h <;> rw [h] <;> rfl
  have hOGlt := hb.inScan_gateLt (by rcases hph with h | h | h | h <;> rw [h] <;> rfl)
  have hUlt := hb.orCheck_candLt (by rcases hph with h | h | h | h <;> rw [h] <;> rfl)
  -- Shared push transition for `.dfsPushDelim` and `.dfsPushBit`.
  have hpush (hp : st.phase = .dfsPushDelim ∨ st.phase = .dfsPushBit) :
      StateBound M cSpace At Dt w
        ((scanMachine M cSpace targetAccept).stepState w st stk b)
        (stepNextStack (scanMachine M cSpace targetAccept) w st stk b) := by
    obtain ⟨cur, r, gs, hcurEq, hpvLe, hstkEq, hpot⟩ :
        ∃ (cur r : Fin (gatesW M cSpace At Dt w)) (gs : List (Fin (gatesW M cSpace At Dt w))),
          st.dfs.dfsCur = cur.val ∧ st.dfs.pushVal ≤ r.val ∧
          (bitsOfNat st.dfs.pushVal).map some ++ stk =
            pushEncodedNat r.val (encodeGateStack gs) ∧
          st.dfs.dfsW + C.dfsPotential cur (r :: gs) * W ≤ D := by
      have h := hb.stack_inv
      unfold dfsStackInv at h
      rcases hp with hp | hp <;> rw [hp] at h <;> exact h
    have hstepEq : (scanMachine M cSpace targetAccept).stepState w st stk b =
        if st.dfs.pushVal = 0 then { st with phase := .dfsStep }
        else { st with
          phase := .dfsPushBit
          dfs := { st.dfs with
            pushVal := st.dfs.pushVal / 2, pushBit := decide (st.dfs.pushVal % 2 = 1) } } := by
      rcases hp with hp | hp <;>
        simp only [CountingStackMachine.stepState, scanMachine, scanNextPhase, hp]
    dsimp only [stepNextStack]
    rw [hstepEq]
    by_cases hp0 : st.dfs.pushVal = 0
    · simp only [hp0, ↓reduceIte]
      have hstkFin : stk = encodeGateStack (r :: gs) := by
        simpa only [hp0, bitsOfNat, Nat.zero_bits, List.reverse_nil, List.map_nil,
          List.nil_append, encodeGateStack] using hstkEq
      exact hb.stepDfs hnotOC hOGlt hUlt (hstk := ⟨cur, r :: gs, hcurEq, hstkFin, hpot⟩)
    · simp only [hp0, ↓reduceIte]
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp0
      have hbitsEq : (bitsOfNat (st.dfs.pushVal / 2)).map some ++
          (some (decide (st.dfs.pushVal % 2 = 1)) :: stk) =
          pushEncodedNat r.val (encodeGateStack gs) := by
        rw [← hstkEq, hm, bitsOfNat_succ, List.map_append, List.map_singleton, List.append_assoc,
          List.singleton_append]
      exact hb.stepDfs hnotOC hOGlt hUlt (hpv := (Nat.div_le_self _ 2).trans hb.pushVal_le)
        (hstk := ⟨cur, r, gs, hcurEq, (Nat.div_le_self _ 2).trans hpvLe, hbitsEq, hpot⟩)
  -- Dispatch across the four push/pop phases.
  rcases hph with hph | hph | hph | hph
  · exact hpush (Or.inl hph)
  · exact hpush (Or.inr hph)
  · obtain ⟨r, gs, bs, hstkEq, hfold, hpot⟩ :
        ∃ (r : Fin (gatesW M cSpace At Dt w)) (gs : List (Fin (gatesW M cSpace At Dt w)))
          (bs : List Bool),
          stk = bs.map some ++ (none :: encodeGateStack gs) ∧
          bs.foldl (fun a b => 2 * a + b.toNat) st.dfs.popAcc = r.val ∧
          st.dfs.dfsW + C.dfsPotential r gs * W ≤ D := by
      have h := hb.stack_inv
      unfold dfsStackInv at h
      rw [hph] at h
      exact h
    simp only [stepNextStack, CountingStackMachine.stepState, scanMachine, scanNextPhase, hph]
    cases bs with
    | nil =>
      have hstkNone : stk = none :: encodeGateStack gs := by simpa using hstkEq
      have hpaEq : st.dfs.popAcc = r.val := by simpa using hfold
      simp only [hstkNone, List.head?_cons]
      exact hb.stepDfs hnotOC hOGlt hUlt (hcur := hpaEq ▸ r.isLt.le)
        (hstk := ⟨r, gs, hpaEq, rfl, hpot⟩)
    | cons bit bs' =>
      have hstkBit : stk = some bit :: (bs'.map some ++ (none :: encodeGateStack gs)) := by
        simpa using hstkEq
      have hfold' : bs'.foldl (fun a x => 2 * a + x.toNat) (2 * st.dfs.popAcc + bit.toNat) =
        r.val := by simpa [List.foldl_cons] using hfold
      simp only [hstkBit, List.head?_cons]
      exact hb.stepDfs hnotOC hOGlt hUlt
        (hpa := ((le_foldl_bitsOfNat bs' _).trans_eq hfold').trans r.isLt.le)
        (hstk := ⟨r, gs, bs', rfl, hfold', hpot⟩)
  · obtain ⟨r, gs, hcurEq, hstkEq, hpot⟩ := hb.dfsStack_of_eq (Or.inr (Or.inl hph))
    simp only [stepNextStack, CountingStackMachine.stepState, scanMachine, scanNextPhase, hph]
    exact hb.stepDfs hnotOC hOGlt hUlt (hstk := ⟨r, gs, hcurEq, hstkEq, hpot⟩)

private theorem stateBound_step_dfsOr {st : ScanState} {stk : List BitStackSym} {b : Bool}
    (hb : StateBound M cSpace At Dt w st stk)
    (hph : st.phase = .dfsGuessOr ∨ st.phase = .dfsOrQ1 ∨ st.phase = .dfsOrQ2) :
    StateBound M cSpace At Dt w
      ((scanMachine M cSpace targetAccept).stepState w st stk b)
      (stepNextStack (scanMachine M cSpace targetAccept) w st stk b) := by
  rcases st with ⟨cfg, phase, res, outer, scan, dfs⟩
  have hcfg : cfg = cfgW M cSpace At Dt w := hb.cfg_eq
  subst hcfg
  dsimp only at hph
  let C := circuitW M cSpace At Dt w
  let W := maxGateW M cSpace At Dt w
  have hOGlt := hb.inScan_gateLt (by rcases hph with h | h | h <;> rw [h] <;> rfl)
  have hUlt := hb.orCheck_candLt (by rcases hph with h | h | h <;> rw [h] <;> rfl)
  obtain ⟨cur, gs, hcurEq, hstkEq, hpot⟩ := hb.dfsStack_of_eq (Or.inr (Or.inr hph))
  dsimp only at hcurEq hpot
  rcases hph with rfl | rfl | rfl
  -- Phase `.dfsGuessOr`: shift guessed bit or check `< gatesW` into `.dfsOrQ1`.
  · simp only [stepNextStack, CountingStackMachine.stepState, scanMachine, scanNextPhase,
      cfgW_fields]
    split_ifs with hrem hval
    · have hsub : (cfgW M cSpace At Dt w).gateBits - (dfs.guessRem - 1) =
          ((cfgW M cSpace At Dt w).gateBits - dfs.guessRem) + 1 := by
        have := hb.guessRem_le
        dsimp only at this
        omega
      have hgvLt : 2 * dfs.guessVal + b.toNat <
          2 ^ ((cfgW M cSpace At Dt w).gateBits - (dfs.guessRem - 1)) := by
        rw [hsub, pow_succ, mul_two]
        have := hb.guessVal_lt
        dsimp only at this
        have : b.toNat ≤ 1 := by cases b <;> decide
        omega
      exact hb.stepDfs rfl hOGlt hUlt (hgr := (Nat.sub_le _ 1).trans hb.guessRem_le)
        (hgv := hgvLt) (hstk := ⟨cur, gs, hcurEq, hstkEq, hpot⟩)
    · exact hb.stepOrQ rfl hOGlt hUlt (Or.inl rfl) dfs.qBit1 hval nofun
        ⟨cur, gs, hcurEq, hstkEq, hpot⟩
    · exact hb.toHalt rfl (Or.inl rfl)
  -- Phase `.dfsOrQ1`: record first input-query bit in `qBit1` and move to `.dfsOrQ2`.
  · have hgvLt := hb.orQ_guessLt rfl
    simp only [stepNextStack, CountingStackMachine.stepState, scanMachine, scanNextPhase,
      scanQuery, cfgW_fields, ↓reduceIte]
    exact hb.stepOrQ rfl hOGlt hUlt (Or.inr rfl) _ hgvLt
      (fun _ => by simp only [List.getD_eq_getElem?_getD]) ⟨cur, gs, hcurEq, hstkEq, hpot⟩
  -- Phase `.dfsOrQ2`: verify `orChildBool` and descend into the guessed OR child.
  · have hgvLt := hb.orQ_guessLt rfl
    have hq1 := hb.dfsOrQ2_qBit1 rfl
    dsimp only at hq1
    simp only [stepNextStack, CountingStackMachine.stepState, scanMachine, scanNextPhase,
      scanQuery, cfgW_fields, reduceCtorEq, ↓reduceIte]
    split_ifs with hok
    · have hch : C.orChild cur ⟨dfs.guessVal, hgvLt⟩ := by
        refine (orChildBool_eq M.withEmptyStackHalt w (sN cSpace w) (roundsW At Dt w) cur
          ⟨dfs.guessVal, hgvLt⟩).mp ?_
        simpa only [hcurEq, hq1, List.getD_eq_getElem?_getD] using hok
      have hkindOr : C.kind cur = .or := by
        rw [← (balancedGateEquivFin (surfW M cSpace w) (roundsW At Dt w)).apply_symm_apply cur]
          at hch ⊢
        generalize (balancedGateEquivFin _ _).symm cur = bg at hch ⊢
        rw [← (balancedGateEquivFin (surfW M cSpace w) (roundsW At Dt w)).apply_symm_apply
          ⟨dfs.guessVal, hgvLt⟩] at hch
        generalize (balancedGateEquivFin _ _).symm ⟨dfs.guessVal, hgvLt⟩ = bc at hch
        simp only [C, balancedCircuitFin, LayeredSemiUnboundedCircuit.reindex,
          balancedCircuit, Equiv.symm_apply_apply] at hch ⊢
        cases bg <;> simp [BalancedGate.orChild, BalancedGate.kind, GateKind.map] at hch ⊢
      have hpotDec : C.dfsPotential ⟨dfs.guessVal, hgvLt⟩ gs ≤ C.dfsPotential cur gs := by
        have h1 := C.layer_orChild hkindOr hch
        unfold LayeredSemiUnboundedCircuit.dfsPotential
        have hpow : 2 ^ (C.layer ⟨dfs.guessVal, hgvLt⟩ + 1) ≤ 2 ^ (C.layer cur + 1) :=
          Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
        omega
      exact hb.stepDfs rfl hOGlt hUlt (hcur := hgvLt.le)
        (hstk := ⟨⟨dfs.guessVal, hgvLt⟩, gs, rfl, hstkEq,
          (Nat.add_le_add_left (Nat.mul_le_mul_right W hpotDec) _).trans hpot⟩)
    · exact hb.toHalt rfl (Or.inl rfl)

private theorem stateBound_step {st : ScanState} {stk : List BitStackSym} {b : Bool}
    (hb : StateBound M cSpace At Dt w st stk)
    (hlive : (scanMachine M cSpace targetAccept).halted st = false) :
    StateBound M cSpace At Dt w
      ((scanMachine M cSpace targetAccept).stepState w st stk b)
      (stepNextStack (scanMachine M cSpace targetAccept) w st stk b) := by
  rcases st with ⟨cfg, phase, res, outer, scan, dfs⟩
  have hcfg : cfg = cfgW M cSpace At Dt w := hb.cfg_eq
  subst hcfg
  let C := circuitW M cSpace At Dt w
  let W := maxGateW M cSpace At Dt w
  let D := maxDfsW M cSpace At Dt w
  have hWpos : 0 < W := maxGateW_pos M cSpace At Dt w
  have hNpos : 3 ≤ gatesW M cSpace At Dt w := (Nat.le_add_left 3 _).trans (le_balancedGateCount _ _)
  have hDgeW : W ≤ D := Nat.le_mul_of_pos_left W (Nat.two_pow_pos _)
  cases phase with
  -- Halted phases contradict `hlive`.
  | haltReject | haltDone => simp [scanMachine, scanHalted] at hlive
  -- Outer control phases: `.initSeed` and `.outerLoop`.
  | initSeed =>
    have hstk : stk = [] := by simpa [dfsStackInv] using hb.stack_inv
    subst hstk
    have hwt1 : evalGateWeight (cfgW M cSpace At Dt w) outer.seed 1 < W :=
      evalGateWeight_lt_maxGateW M cSpace At Dt w rfl hb.seed_lt ⟨1, by omega⟩
    simp only [stepNextStack, CountingStackMachine.stepState, scanMachine, scanNextPhase]
    exact hb.toOuter rfl (Or.inl rfl) (hlm := Nat.zero_le _) (hmd := Nat.zero_le _)
      (hog := Nat.zero_le _) (hcc := by linarith) (hnc := Nat.zero_le _)
      (hcs := (hwt1.le.trans hDgeW).trans (Nat.le_mul_of_pos_left D (by omega)))
      (hns := Nat.zero_le _) (halw := Nat.zero_le _)
      (hm1 := by simp only [zero_ne_one, IsEmpty.forall_iff])
  | outerLoop =>
    have hstk : stk = [] := by simpa [dfsStackInv] using hb.stack_inv
    subst hstk
    simp only [stepNextStack, CountingStackMachine.stepState, scanMachine, scanNextPhase,
      cfgW_fields]
    split_ifs with hM0 hOG1 hL1 hMLt hOG2 hL2 hT1 hT2
    · exact hb.enterScan hOG1 hb.andLeftW_le hOG1.le (by decide)
    · exact hb.stepOuterGate rfl hOG1 (hb.nextCount_le.trans (Nat.le_succ _))
        (hb.nextSum_le.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    · exact hb.toOuter rfl (Or.inl rfl) (hmd := le_rfl) (hog := Nat.zero_le _)
        (hnc := Nat.zero_le _) (hns := Nat.zero_le _) (halw := Nat.zero_le _) (hm1 := fun _ => hMLt)
    · exact hb.toHalt rfl (Or.inl rfl)
    · exact hb.enterScan hOG2 hb.andLeftW_le
        (gateChild1_circuitW_le M cSpace At Dt w ⟨outer.outerGate, hOG2⟩ (Or.inl hT1)) (by decide)
    · exact hb.enterScan hOG2 hb.andLeftW_le
        (gateChild1_circuitW_le M cSpace At Dt w ⟨outer.outerGate, hOG2⟩ (Or.inr hT2)) (by decide)
    · exact hb.toHalt rfl (Or.inl rfl)
    · exact hb.stepOuterGate rfl hOG2 (hb.nextCount_le.trans (Nat.le_succ _))
        (hb.nextSum_le.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    · have hm1 : outer.outerMode = 1 := Nat.le_antisymm hb.outerMode_le (Nat.pos_of_ne_zero hM0)
      exact hb.toOuter rfl (Or.inl rfl) (hlm := hb.mode1_layer hm1) (hmd := Nat.zero_le _)
        (hog := Nat.zero_le _) (hcc := hb.nextCount_le.trans hb.outerGate_le) (hnc := Nat.zero_le _)
        (hcs := hb.nextSum_le.trans
          ((Nat.mul_le_mul_right (3 * D) hb.outerGate_le).trans_eq (by ring)))
        (hns := Nat.zero_le _) (halw := Nat.zero_le _)
        (hm1 := by simp only [zero_ne_one, IsEmpty.forall_iff])
  -- Candidate-scan phases: `.scanGate` and `.scanBranch`.
  | scanGate =>
    have hstk : stk = [] := by simpa [dfsStackInv] using hb.stack_inv
    subst hstk
    have hOGlt := hb.inScan_gateLt rfl
    obtain ⟨hSC, hSS⟩ := hb.seen_notOC rfl
    simp only [stepNextStack, CountingStackMachine.stepState, scanMachine, scanNextPhase,
      cfgW_fields]
    split_ifs with hU hL hMatch
    · exact hb.stepDfs rfl hOGlt hU (hstk := rfl)
    · exact hb.nextScanCand hOGlt hU hb.gMinW_le (hSC.trans (Nat.le_succ _))
        (hSS.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    · exact { hb with
        stack_inv := rfl, seenCount_cand := hSC, seenSum_cand := hSS
        orCheck_candLt := nofun, inScan_gateLt := fun _ => hOGlt
        orQ_guessLt := nofun, dfsOrQ2_qBit1 := nofun }
    · exact hb.toHalt rfl (Or.inl rfl)
  | scanBranch =>
    have hstk : stk = [] := by simpa [dfsStackInv] using hb.stack_inv
    subst hstk
    have hOGlt := hb.inScan_gateLt rfl
    have hUlt := hb.orCheck_candLt rfl
    obtain ⟨hSC, hSS⟩ := hb.seen_notOC rfl
    simp only [stepNextStack, CountingStackMachine.stepState, scanMachine, scanNextPhase]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hb.nextScanCand hOGlt hUlt hb.gMinW_le (hSC.trans (Nat.le_succ _))
        (hSS.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    | true =>
      simp only [↓reduceIte]
      have hlayLe : C.layer ⟨scan.candU, hUlt⟩ ≤ 2 * roundsW At Dt w + 4 :=
        balancedCircuitFin_layer_le ⟨scan.candU, hUlt⟩
      have hpotLe : C.dfsPotential ⟨scan.candU, hUlt⟩ [] ≤ 2 ^ (2 * roundsW At Dt w + 5) := by
        unfold LayeredSemiUnboundedCircuit.dfsPotential
        have hpow : 2 ^ (C.layer ⟨scan.candU, hUlt⟩ + 1) ≤ 2 ^ (2 * roundsW At Dt w + 5) :=
          Nat.pow_le_pow_right Nat.zero_lt_two (Nat.succ_le_succ hlayLe)
        simp only [List.map_nil, List.sum_nil, add_zero]
        exact (Nat.sub_le _ 1).trans hpow
      exact hb.stepDfs rfl hOGlt hUlt (hcur := hUlt.le) (hw := Nat.zero_le _)
        (hstk := ⟨⟨scan.candU, hUlt⟩, [], rfl, rfl, by
          dsimp only [D, W, maxDfsW]
          simp only [zero_add]
          exact Nat.mul_le_mul_right _ hpotLe⟩)
  -- DFS phases: delegated to `dfsCore`, `dfsPushPop`, and `dfsOr`.
  | dfsStep => exact stateBound_step_dfsCore M cSpace At Dt targetAccept w hb rfl
  | dfsPushDelim => exact stateBound_step_dfsPushPop M cSpace At Dt targetAccept w hb (Or.inl rfl)
  | dfsPushBit =>
    exact stateBound_step_dfsPushPop M cSpace At Dt targetAccept w hb (Or.inr (Or.inl rfl))
  | dfsPopBit =>
    exact stateBound_step_dfsPushPop M cSpace At Dt targetAccept w hb (Or.inr (Or.inr (Or.inl rfl)))
  | dfsPopDone =>
    exact stateBound_step_dfsPushPop M cSpace At Dt targetAccept w hb (Or.inr (Or.inr (Or.inr rfl)))
  | dfsGuessOr => exact stateBound_step_dfsOr M cSpace At Dt targetAccept w hb (Or.inl rfl)
  | dfsOrQ1 => exact stateBound_step_dfsOr M cSpace At Dt targetAccept w hb (Or.inr (Or.inl rfl))
  | dfsOrQ2 => exact stateBound_step_dfsOr M cSpace At Dt targetAccept w hb (Or.inr (Or.inr rfl))
  -- Post-DFS OR-child check and `.scanReturn` dispatch phases.
  | orCheck1 =>
    have hstk : stk = [] := by simpa [dfsStackInv] using hb.stack_inv
    subst hstk
    have hOGlt := hb.inScan_gateLt rfl
    have hUlt := hb.orCheck_candLt rfl
    simp only [stepNextStack, CountingStackMachine.stepState, scanMachine, scanNextPhase]
    exact { hb with
      stack_inv := rfl, seenCount_cand := hb.seenCount_cand, seenSum_cand := hb.seenSum_cand
      orCheck_candLt := fun _ => hUlt, inScan_gateLt := fun _ => hOGlt
      orQ_guessLt := nofun, dfsOrQ2_qBit1 := nofun }
  | orCheck2 =>
    have hstk : stk = [] := by simpa [dfsStackInv] using hb.stack_inv
    subst hstk
    have hOGlt := hb.inScan_gateLt rfl
    have hUlt := hb.orCheck_candLt rfl
    have hSC : scan.seenCount ≤ scan.candU + 1 := hb.seenCount_cand
    have hSS : scan.seenSum ≤ (scan.candU + 1) * D := hb.seenSum_cand
    simp only [stepNextStack, CountingStackMachine.stepState, scanMachine, scanNextPhase]
    have hminLe :
      (if orChildBool M.withEmptyStackHalt (cfgW M cSpace At Dt w).surfCount
        (cfgW M cSpace At Dt w).rounds (cfgW M cSpace At Dt w).inputLen
        (cSpace * (Nat.log2 (cfgW M cSpace At Dt w).inputLen + 1)) scan.targetOr scan.candU
          dfs.qBit1
          ((w[scanQuery (k := k) (StackSym := StackSym) (State := State) cSpace
            ⟨cfgW M cSpace At Dt w, .orCheck2, res, outer, scan, dfs⟩]?).getD false) = true then
        (⟨scan.gFound, scan.gMinW, scan.gTie⟩ : ScanOrResult).update dfs.dfsW
      else ⟨scan.gFound, scan.gMinW, scan.gTie⟩).minW ≤ D := by
      split_ifs
      · unfold ScanOrResult.update
        split_ifs <;> first | exact hb.dfsW_le | exact hb.gMinW_le
      · exact hb.gMinW_le
    exact hb.nextScanCand hOGlt hUlt hminLe hSC hSS
  | scanReturn =>
    have hstk : stk = [] := by simpa [dfsStackInv] using hb.stack_inv
    subst hstk
    have hOGlt := hb.inScan_gateLt rfl
    have hwtOG : evalGateWeight (cfgW M cSpace At Dt w) outer.seed outer.outerGate < W :=
      evalGateWeight_lt_maxGateW M cSpace At Dt w rfl hb.seed_lt ⟨outer.outerGate, hOGlt⟩
    have hgm : scan.gMinW ≤ D := hb.gMinW_le
    have hal : outer.andLeftW ≤ D := hb.andLeftW_le
    have hSkipOG := hb.stepOuterGate rfl hOGlt (hb.nextCount_le.trans (Nat.le_succ _))
      (hb.nextSum_le.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    have hAddOG (delta : ℕ) (hd : delta ≤ 3 * D) := hb.stepOuterGate rfl hOGlt
      (Nat.succ_le_succ hb.nextCount_le) (by
        calc outer.nextSum + delta ≤ outer.outerGate * (3 * D) + 3 * D :=
              Nat.add_le_add hb.nextSum_le hd
          _ = (outer.outerGate + 1) * (3 * D) := by ring)
    simp only [stepNextStack, CountingStackMachine.stepState, scanMachine, scanNextPhase,
      cfgW_fields]
    split_ifs with hS0 hTie hSeedOk hTop hS1 hF1 hS2 hF2 hS3 hF3
    · exact hb.toOuter rfl (Or.inr rfl) (hsd := Nat.size_le.mp hSeedOk)
    · exact hb.toHalt rfl (Or.inl rfl)
    · exact hb.toHalt rfl (Or.inr rfl) (scan.gFound == targetAccept)
    · exact hSkipOG
    · exact hAddOG _ (by linarith)
    · exact hSkipOG
    · exact hb.enterScan hOGlt hb.gMinW_le (gateChild2_lt_balancedGateCount _ _ _).le le_rfl
    · exact hSkipOG
    · exact hAddOG _ (by linarith)
    · exact hSkipOG
    · exact hb.toHalt rfl (Or.inl rfl)

/-- Every reachable configuration of `scanMachine` from `(initScanState, [])` satisfies
`StateBound`. -/
theorem reachable_stateBound {st : ScanState} {stk : List BitStackSym}
    (hreach : (scanMachine M cSpace targetAccept).Reachable w
      (initScanState M cSpace At Dt w) st stk) :
    StateBound M cSpace At Dt w st stk := by
  induction hreach with
  | init => exact stateBound_init M cSpace At Dt w
  | det _ hlive _ ih => exact stateBound_step M cSpace At Dt targetAccept w ih hlive
  | branch _ hlive _ _ ih => exact stateBound_step M cSpace At Dt targetAccept w ih hlive

end StateBoundDefs

end Cslib.Complexity.LogCFL.UniformScan
