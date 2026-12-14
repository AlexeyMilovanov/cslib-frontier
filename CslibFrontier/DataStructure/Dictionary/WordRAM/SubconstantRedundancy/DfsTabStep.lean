/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsProbe
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg

/-!
# Subtree Probing and Single-Edge Advance for DFS Table Initialization

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Section 5.6,
`arXiv:2310.20536v1`). Implements the `O(1)` per-level probing and single-edge coordinate
advance subroutines over `DfsProbe` and `DfsLevelDesc`:

* **SWAR inner probe (`dfsInnerProbeProg`)**: reads `metaWord` at `(vRel, idJ)` in `dfsScratchOff`,
  clears high metadata bits per lane so arbitrary scratch patterns satisfy `SwarFindEqPre`, and
  delegates to `swarFindEqGenProg` (`cost ≤ 2`, read-only `∅`).
* **Leaf probe (`dfsLeafProbeProg`)**: reads the ranked leaf subset index in `dfsScratchOff` and
  checks membership in `leafSubTabOff` (`cost ≤ 4`, read-only `∅`).
* **Single-edge advance (`dfsAdvanceCoordProg`)**: reads the successor `LevelDesc`, builds
  `StepCoordParams` via `buildStepCoordGenProg`, and executes `stepCoordFwdGenProg`.
* **Validity & semantic invariants (`InitDfsTabValid3`, `DfsLevelActiveSem`, `DfsLevelHitSem`)**:
  level-3 disjointness bundle, semantic active/hit predicates, and `dfsAdvanceCoord_step_spec`.

## Main definitions

* `DfsNodeProbeArgs`, `DfsInnerProbePre`, `dfsInnerProbeProg`: `49`-word probe arguments,
  precondition, and `O(1)` SWAR inner-node lookup program.
* `DfsLeafProbePre`, `dfsLeafProbeProg`: safety domain and `O(1)` leaf membership probe program.
* `DfsAdvanceArgs`, `DfsAdvanceCoordPre`, `dfsAdvanceCoordProg`: `51`-word advance arguments,
  precondition, and single-edge forward coordinate step.
* `InitDfsTabValid3`, `DfsLevelActiveSem`, `DfsLevelHitSem`: level-3 validity bundle and
  semantic invariants for `3 ≤ P.depth`.

## Main results

* `dfsInnerProbe_framedTriple`, `realizes_dfsInnerProbe`, `dfsInnerProbe_mem_iff`: framed spec
  (`cost ≤ 2`, frame `∅`), `Realizes .exact`, and `nodeDom` iff over `Sub3SubtreeMatches`.
* `dfsLeafProbe_framedTriple`, `realizes_dfsLeafProbe`, `dfsLeafProbe_mem_iff`: framed spec
  (`cost ≤ 4`, frame `∅`), `Realizes .exact`, and `nodeDom` iff over `Sub3SubtreeMatches`.
* `realizes_dfsAdvanceCoord`, `dfsAdvanceCoord_step_spec`: `Realizes .exact` certificate and
  framed semantic step spec for `dfsAdvanceCoordProg`.
* `InitDfsTabValid3.congr_ready`, `dfsLevelHitSem_of_active`: state-congruence transport and
  active-to-hit invariant bridge.

## Implementation notes

* `InitDfsTabValid3.exists_witness`: depth-4 non-vacuity witness for `InitDfsTabValid3`.
* `InitDfsTabValid3.w_eq`, `InitDfsTabValid3.three_le_w`, `InitDfsTabValid3.w_pos`,
  `mkCanonicalLevelDesc_sub3RelOff`, `mkCanonicalLevelDesc_stride_inner`, `sub3_node_bd`: width,
  canonical descriptor, and global `totalBits` slice bounds from `InitDfsTabValid3`.
* Unconditional `clientState_*`, `memoryCost_*_le`, and `clientResult_*` equations are exported
  for the read-only probe programs `dfsInnerProbeProg` and `dfsLeafProbeProg` (`cost ≤ 2` and
  `≤ 4`).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsTabStep

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageWait
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageTable
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg
open Cslib.Probability
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.StepCoordProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsProbe
open Cslib.BitString (swarOnes swarOnes_eq_sum swarOnes_lt)
open Finset

/-! ## Section 1: `O(1)` inner/leaf subtree probes and single-edge advance -/

/-- `49`-word argument record `(env, desc, vRel, idJ)` passed to `dfsInnerProbeProg` and
`dfsLeafProbeProg`. -/
structure DfsNodeProbeArgs where
  /-- Level-3 DFS runtime environment. -/ env : DfsEnv
  /-- Runtime descriptor for the queried tree level `j`. -/ desc : LevelDesc
  /-- Subtree-relative node index `vRel`. -/ vRel : ℕ
  /-- Compressed ID `idJ` at level `j`. -/ idJ : ℕ
  deriving DecidableEq

/-- Faithful `49`-word register encoding of `DfsNodeProbeArgs`. -/
word_enc_structure encDfsNodeProbeArgs : DfsNodeProbeArgs where
  env : encDfsEnv, desc : encLevelDesc, vRel : wordWords, idJ : wordWords

instance : WordEncoding DfsNodeProbeArgs := ⟨49, encDfsNodeProbeArgs⟩

/-- `O(1)` (`cost ≤ 2`) parameter-free inner-node membership probe reading `metaWord` at
`(vRel, idJ)` in `dfsScratchOff`, masking high lane bits, and delegating to
`swarFindEqGenProg`. -/
def dfsInnerProbeProg (a : DfsNodeProbeArgs) : Memory.Prog ℕ :=
  if a.desc.tableCap = 0 then pure 0
  else do
    let laneW := a.desc.idBits + 4
    let metaBits := a.desc.tableCap * laneW
    let pStride := a.desc.nodeHashSeedBits + metaBits
    let nodeOff := a.env.dfsScratchOff + a.desc.sub3RelOff + a.vRel * pStride
    let metaWord ← readBitsAtGenProg
      ⟨a.env.sc.streamBase, nodeOff + a.desc.nodeHashSeedBits, metaBits, a.env.sc.w⟩
    let maskW := (1 <<< laneW) - 1
    let onesM := ((1 <<< (a.desc.tableCap * laneW)) - 1) / maskW
    let cleanMask := onesM * ((1 <<< (a.desc.idBits + 2)) - 1)
    let cleanMeta := metaWord &&& cleanMask
    let res ← swarFindEqGenProg ⟨a.desc.idBits + 2, a.desc.tableCap, a.idJ + 1, cleanMeta⟩
    pure res.1

/-- Safety domain for `dfsInnerProbeProg` without any `Fits w totalBits` assumption. -/
@[expose] def DfsInnerProbePre (w : ℕ) (a : DfsNodeProbeArgs) (s : Memory.State) : Prop :=
  a.env.sc.w = w ∧
  (0 < a.desc.tableCap → ∃ totalBits,
      a.idJ < 2 ^ a.desc.idBits ∧ 2 * a.desc.tableCap * (a.desc.idBits + 4) ≤ w ∧
      a.env.dfsScratchOff + a.desc.sub3RelOff +
        (a.vRel + 1) * (a.desc.nodeHashSeedBits + a.desc.tableCap * (a.desc.idBits + 4)) ≤
        totalBits ∧
      Fits w (a.env.dfsScratchOff + a.desc.sub3RelOff +
        (a.vRel + 1) * (a.desc.nodeHashSeedBits + a.desc.tableCap * (a.desc.idBits + 4))) ∧
      a.env.sc.streamBase + packedWords totalBits 1 w ≤ s.frontier)

private theorem cleanMask_eq_sum (idBits cap : ℕ) :
    swarOnes (idBits + 4) cap * (2 ^ (idBits + 2) - 1) =
      ∑ j ∈ range cap, (2 ^ (idBits + 2) - 1) * 2 ^ (j * (idBits + 4)) := by
  rw [swarOnes_eq_sum (by omega : 1 ≤ idBits + 4) cap, sum_mul]
  refine sum_congr rfl fun j _ => Nat.mul_comm _ _

private theorem cleanMask_lt (idBits cap : ℕ) :
    swarOnes (idBits + 4) cap * (2 ^ (idBits + 2) - 1) < 2 ^ (cap * (idBits + 4)) :=
  (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.pow_le_pow_right Nat.two_pos
    (by omega)) 1)).trans_lt ((Nat.div_mul_le_self _ _).trans_lt (Nat.sub_lt
    (Nat.two_pow_pos _) Nat.one_pos))

private theorem laneGet_cleanMeta_lt (idBits cap word j : ℕ) :
    laneGet (idBits + 4) (word &&& (swarOnes (idBits + 4) cap * (2 ^ (idBits + 2) - 1))) j <
      2 ^ (idBits + 2) := by
  rw [laneGet_and, cleanMask_eq_sum, laneGet_sum_mul_pow (f := fun _ => 2 ^ (idBits + 2) - 1)
    fun _ _ => (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos).trans
      (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))]
  split_ifs
  · exact (Nat.and_two_pow_sub_one_eq_mod _ _).symm ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
  · exact (Nat.and_zero _).symm ▸ Nat.two_pow_pos _

private theorem cleanMeta_eq_of_metaRep {e : InnerTableEnv}
    {tm : StorageTableMeta e.idBits e.cap} {mem : ℕ → ℕ} (hm : InnerTableMetaRep e tm mem) :
    let word := readBitsAt e.streamBase e.metaBitOff (innerMetaBits e) e.w mem
    word &&& (swarOnes (e.idBits + 4) e.cap * (2 ^ (e.idBits + 2) - 1)) = word := by
  intro word
  have hword : word < 2 ^ (e.cap * (e.idBits + 4)) := readBitsAt_lt _ _ _ _ _
  refine eq_of_forall_laneGet_eq_of_lt (Nat.and_le_left.trans_lt hword) hword fun j hj => ?_
  have hlane_lt : laneGet (e.idBits + 4) word j < 2 ^ (e.idBits + 2) := by
    rw [hm.lane_eq ⟨j, hj⟩]
    cases tm.slots ⟨j, hj⟩ with
    | none => exact Nat.two_pow_pos _
    | some idK =>
      have hid := idK.isLt
      dsimp only [Option.elim]
      rw [Nat.pow_add]
      omega
  have hk_bd : 2 ^ (e.idBits + 2) - 1 < 2 ^ (e.idBits + 4) := (Nat.sub_lt (Nat.two_pow_pos _)
    Nat.one_pos).trans (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
  rw [laneGet_and, cleanMask_eq_sum, laneGet_sum_mul_pow (fun _ _ => hk_bd), ite_eq_left hj,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlane_lt]

private theorem dfsInnerProbe_bounds {w idBits cap idJ : ℕ}
    (hcap : 0 < cap) (h2 : 2 * cap * (idBits + 4) ≤ w) (hidJ : idJ < 2 ^ idBits) :
    let W := idBits + 4
    let cm := swarOnes W cap * (2 ^ (idBits + 2) - 1)
    W < w ∧ cap * W < w ∧ idBits + 2 < w ∧
    Fits w (idJ + 1) ∧ Fits w (cap * W) ∧
    2 ^ W < 2 ^ w ∧ 2 ^ (cap * W) < 2 ^ w ∧ Fits w cm ∧
    (∀ word s,
      Fits w (word &&& cm) ∧ SwarFindEqPre w ⟨idBits + 2, cap, idJ + 1, word &&& cm⟩ s) := by
  intro W cm
  have hcapW_lt : cap * W < w := by stride_omega
  have hW_lt : W < w := (Nat.le_mul_of_pos_left W hcap).trans_lt hcapW_lt
  have hpowW : 2 ^ W < 2 ^ w := Nat.pow_lt_pow_right Nat.one_lt_two hW_lt
  have hpowCW : 2 ^ (cap * W) < 2 ^ w := Nat.pow_lt_pow_right Nat.one_lt_two hcapW_lt
  have hid1_lt : idJ + 1 < 2 ^ (idBits + 2) := (Nat.pow_add 2 idBits 2).symm ▸ by omega
  refine ⟨hW_lt, hcapW_lt, by omega,
    hid1_lt.trans (Nat.pow_lt_pow_right Nat.one_lt_two (by omega)),
    hcapW_lt.trans Nat.lt_two_pow_self, hpowW, hpowCW, (cleanMask_lt idBits cap).trans hpowCW,
    fun word _ => ?_⟩
  have hcm_word : word &&& cm < 2 ^ (cap * W) := Nat.and_le_right.trans_lt (cleanMask_lt _ _)
  exact ⟨hcm_word.trans hpowCW, h2, hid1_lt, hcm_word, fun _ _ => laneGet_cleanMeta_lt _ _ _ _⟩

/-- Unconditional state-preservation for `dfsInnerProbeProg`. -/
theorem clientState_dfsInnerProbeProg (a : DfsNodeProbeArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (dfsInnerProbeProg a) = s := by
  dsimp only [dfsInnerProbeProg]
  split_ifs
  · exact StateTransitionSpec.clientState_pure _ _
  · rw [StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg,
      StateTransitionSpec.clientState_bind, clientState_swarFindEqGenProg]
    exact StateTransitionSpec.clientState_pure _ _

/-- Unconditional memory-cost upper bound (`≤ 2`) for `dfsInnerProbeProg`. -/
theorem memoryCost_dfsInnerProbeProg_le (a : DfsNodeProbeArgs) (s : Memory.State) :
    memoryCost (dfsInnerProbeProg a) s ≤ 2 := by
  prog_cost [dfsInnerProbeProg, memoryCost_readBitsAtGenProg, clientState_readBitsAtGenProg,
    memoryCost_swarFindEqGenProg, clientState_swarFindEqGenProg]

/-- Unconditional pure `clientResult` formula for `dfsInnerProbeProg`. -/
theorem clientResult_dfsInnerProbeProg (a : DfsNodeProbeArgs) (s : Memory.State) :
    (Memory.spec 0).clientResult s (dfsInnerProbeProg a) =
      if a.desc.tableCap = 0 then 0 else
        let nodeOff := a.env.dfsScratchOff + a.desc.sub3RelOff +
          a.vRel * (a.desc.nodeHashSeedBits + a.desc.tableCap * (a.desc.idBits + 4))
        let word := readBitsAt a.env.sc.streamBase (nodeOff + a.desc.nodeHashSeedBits)
          (a.desc.tableCap * (a.desc.idBits + 4)) a.env.sc.w s.mem
        let cleanMeta := word &&& (swarOnes (a.desc.idBits + 4) a.desc.tableCap *
          (2 ^ (a.desc.idBits + 2) - 1))
        (swarFindEq (a.desc.idBits + 2) a.desc.tableCap (a.idJ + 1) cleanMeta).1 := by
  dsimp only [dfsInnerProbeProg]
  split_ifs
  · exact StateTransitionSpec.clientResult_pure _ _
  · rw [StateTransitionSpec.clientResult_bind, clientResult_readBitsAtGenProg,
      clientState_readBitsAtGenProg, StateTransitionSpec.clientResult_bind,
      clientResult_swarFindEqGenProg, clientState_swarFindEqGenProg,
      StateTransitionSpec.clientResult_pure]
    simp only [Nat.shiftLeft_eq, one_mul]
    rfl

/-- `Memory.FramedTriple` specification for `dfsInnerProbeProg` (`cost ≤ 2`, read-only `∅`). -/
theorem dfsInnerProbe_framedTriple {w totalBits : ℕ} {a : DfsNodeProbeArgs} {s : Memory.State}
    (hw_eq : a.env.sc.w = w) (hw_pos : 0 < a.desc.tableCap → 0 < w)
    (hbd : 0 < a.desc.tableCap → a.env.dfsScratchOff + a.desc.sub3RelOff +
        (a.vRel + 1) * (a.desc.nodeHashSeedBits + a.desc.tableCap * (a.desc.idBits + 4)) ≤
        totalBits)
    (hfr : 0 < a.desc.tableCap → a.env.sc.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (dfsInnerProbeProg a) 2 ∅ fun out t =>
      t = s ∧
      out = (if a.desc.tableCap = 0 then 0 else
        let nodeOff := a.env.dfsScratchOff + a.desc.sub3RelOff +
          a.vRel * (a.desc.nodeHashSeedBits + a.desc.tableCap * (a.desc.idBits + 4))
        let word := readBitsAt a.env.sc.streamBase (nodeOff + a.desc.nodeHashSeedBits)
          (a.desc.tableCap * (a.desc.idBits + 4)) w s.mem
        let cleanMeta := word &&& (swarOnes (a.desc.idBits + 4) a.desc.tableCap *
          (2 ^ (a.desc.idBits + 2) - 1))
        (swarFindEq (a.desc.idBits + 2) a.desc.tableCap (a.idJ + 1) cleanMeta).1) := by
  dsimp only [dfsInnerProbeProg]
  split_ifs with h0
  · exact (Memory.FramedTriple.pure ⟨rfl, rfl⟩).mono (Nat.zero_le _) fun _ _ => id
  · have hpos : 0 < a.desc.tableCap := Nat.pos_of_ne_zero h0
    have hbd' := hbd hpos
    rw [Nat.add_one_mul] at hbd'
    have hmul_pos : 0 < a.desc.tableCap * (a.desc.idBits + 4) := Nat.mul_pos hpos (Nat.succ_pos _)
    have hpos_bd : a.env.dfsScratchOff + a.desc.sub3RelOff +
        a.vRel * (a.desc.nodeHashSeedBits + a.desc.tableCap * (a.desc.idBits + 4)) +
        a.desc.nodeHashSeedBits < totalBits := by omega
    have hso : (2 ^ (a.desc.tableCap * (a.desc.idBits + 4)) - 1) /
        (2 ^ (a.desc.idBits + 4) - 1) = swarOnes (a.desc.idBits + 4) a.desc.tableCap := rfl
    rw [hw_eq]
    change Memory.FramedTriple w s _ (2 + 0) ∅ _
    refine readBitsAtGenProg_framedTriple_bind (hw_pos hpos) a.env.sc.streamBase _
      (a.desc.tableCap * (a.desc.idBits + 4)) hpos_bd (hfr hpos) ?_
    simp only [Nat.shiftLeft_eq, one_mul, pure_bind, swarFindEqGenProg_eq_pure]
    rw [hso]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `dfsInnerProbeProg`. -/
theorem realizes_dfsInnerProbe :
    Realizes .exact dfsInnerProbeProg WordEncoding.encode WordEncoding.encode
      DfsInnerProbePre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizesBounded_swarFindEqGen.toRealizes]
  all_goals
    obtain ⟨hw_eq, hcap_imp⟩ := h
    subst hw_eq
    have hpos : 0 < d.desc.tableCap := Nat.pos_of_ne_zero (by assumption)
    obtain ⟨totalBits, hidJ, h2, hbd, hbd_fit, hfr⟩ := hcap_imp hpos
    have hw_pos : 0 < d.env.sc.w := by stride_omega
    rw [Nat.add_one_mul] at hbd hbd_fit
    obtain ⟨hW_lt, hcapW_lt, hid2_lt, hid1_fit, hcapW_fit, hpowW, hpowCW, hcm_lt,
      hword_fn⟩ := dfsInnerProbe_bounds hpos h2 hidJ
    repeat rw [clientState_readBitsAtGenProg] at *
    repeat rw [clientResult_readBitsAtGenProg] at *
    have hso : (2 ^ (d.desc.tableCap * (d.desc.idBits + 4)) - 1) /
        (2 ^ (d.desc.idBits + 4) - 1) = swarOnes (d.desc.idBits + 4) d.desc.tableCap := rfl
    try simp only [Nat.shiftLeft_eq, one_mul] at *
    try rw [hso]
    have hW_fit : Fits d.env.sc.w (d.desc.idBits + 4) := hW_lt.trans Nat.lt_two_pow_self
    have hpow2 : 2 ^ (d.desc.idBits + 2) < 2 ^ d.env.sc.w :=
      Nat.pow_lt_pow_right Nat.one_lt_two hid2_lt
    have hba : BitAccessPre d.env.sc.w
        ⟨d.env.sc.streamBase, d.env.dfsScratchOff + d.desc.sub3RelOff +
          d.vRel * (d.desc.nodeHashSeedBits + d.desc.tableCap * (d.desc.idBits + 4)) +
          d.desc.nodeHashSeedBits, d.desc.tableCap * (d.desc.idBits + 4), d.env.sc.w⟩ s := by
      dsimp only [BitAccessPre]
      have hmul_pos : 0 < d.desc.tableCap * (d.desc.idBits + 4) := Nat.mul_pos hpos (Nat.succ_pos _)
      refine ⟨totalBits, rfl, hw_pos, hcapW_lt.le, by omega, hfr⟩
    set rd := readBitsAt d.env.sc.streamBase
        (d.env.dfsScratchOff + d.desc.sub3RelOff +
          d.vRel * (d.desc.nodeHashSeedBits + d.desc.tableCap * (d.desc.idBits + 4)) +
          d.desc.nodeHashSeedBits)
        (d.desc.tableCap * (d.desc.idBits + 4)) d.env.sc.w s.mem
    have hread_lt : rd < 2 ^ (d.desc.tableCap * (d.desc.idBits + 4)) := readBitsAt_lt _ _ _ _ _
    obtain ⟨hclean_fit, hswar_pre⟩ := hword_fn rd s
    have hmsk_ne : 2 ^ (d.desc.idBits + 4) - 1 ≠ 0 :=
      Nat.ne_of_gt (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega)))
    have hones_w : swarOnes (d.desc.idBits + 4) d.desc.tableCap < 2 ^ d.env.sc.w :=
      (swarOnes_lt _ _).trans hpowCW
    have hread_w := hread_lt.trans hpowCW
    first
    | exact hba | exact Nat.two_pow_pos _ | exact hmsk_ne
    | exact hW_fit | exact hid2_lt.trans Nat.lt_two_pow_self
    | exact hid1_fit | exact hcapW_fit | exact hpowW | exact hpowCW | exact hpow2
    | exact hcm_lt | exact hswar_pre
    | fits [hones_w, hread_w, hpowW, hpowCW, hpow2, hcm_lt, hclean_fit, hmsk_ne]

/-- `O(1)` (`cost ≤ 4`) parameter-free leaf membership probe reading the ranked subset index in
`dfsScratchOff` and querying `leafSubTabOff`. -/
def dfsLeafProbeProg (a : DfsNodeProbeArgs) : Memory.Prog ℕ := do
  let pStride := a.desc.nodeHashSeedBits + a.env.leafSubBits
  let nodeOff := a.env.dfsScratchOff + a.desc.sub3RelOff + a.vRel * pStride
  let subIdx ← readBitsAtGenProg
    ⟨a.env.sc.streamBase, nodeOff + a.desc.nodeHashSeedBits, a.env.leafSubBits, a.env.sc.w⟩
  if subIdx < a.env.leafChooseUn then do
    let subRow := subIdx * a.env.leafU + a.idJ
    let subEntry ← readBitsAtGenProg
      ⟨a.env.sc.streamBase, a.env.leafSubTabOff + subRow * a.env.leafSubEntryBits,
        a.env.leafSubEntryBits, a.env.sc.w⟩
    pure (if 0 < subEntry then 1 else 0)
  else pure 0

/-- Safety precondition for `dfsLeafProbeProg` (omits any `Fits w totalBits` assumption). -/
@[expose] def DfsLeafProbePre (w : ℕ) (a : DfsNodeProbeArgs) (s : Memory.State) : Prop :=
  ∃ totalBits, a.env.sc.w = w ∧ 0 < a.env.leafSubBits ∧ a.env.leafSubBits ≤ w ∧
    0 < a.env.leafSubEntryBits ∧ a.env.leafSubEntryBits ≤ w ∧ a.idJ < a.env.leafU ∧
    a.env.dfsScratchOff + a.desc.sub3RelOff +
      (a.vRel + 1) * (a.desc.nodeHashSeedBits + a.env.leafSubBits) ≤ totalBits ∧
    Fits w (a.env.dfsScratchOff + a.desc.sub3RelOff +
      (a.vRel + 1) * (a.desc.nodeHashSeedBits + a.env.leafSubBits)) ∧
    a.env.leafSubTabOff + a.env.leafChooseUn * a.env.leafU * a.env.leafSubEntryBits ≤ totalBits ∧
    Fits w (a.env.leafSubTabOff + a.env.leafChooseUn * a.env.leafU * a.env.leafSubEntryBits) ∧
    a.env.sc.streamBase + packedWords totalBits 1 w ≤ s.frontier

/-- Unconditional state-preservation for `dfsLeafProbeProg`. -/
theorem clientState_dfsLeafProbeProg (a : DfsNodeProbeArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (dfsLeafProbeProg a) = s := by
  dsimp only [dfsLeafProbeProg]
  rw [StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg]
  split_ifs
  · rw [StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg]
    exact StateTransitionSpec.clientState_pure _ _
  · exact StateTransitionSpec.clientState_pure _ _

/-- Unconditional memory-cost upper bound (`≤ 4`) for `dfsLeafProbeProg`. -/
theorem memoryCost_dfsLeafProbeProg_le (a : DfsNodeProbeArgs) (s : Memory.State) :
    memoryCost (dfsLeafProbeProg a) s ≤ 4 := by
  prog_cost [dfsLeafProbeProg, memoryCost_readBitsAtGenProg, clientState_readBitsAtGenProg]

/-- Unconditional pure `clientResult` formula for `dfsLeafProbeProg`. -/
theorem clientResult_dfsLeafProbeProg (a : DfsNodeProbeArgs) (s : Memory.State) :
    (Memory.spec 0).clientResult s (dfsLeafProbeProg a) =
      let nodeOff := a.env.dfsScratchOff + a.desc.sub3RelOff +
        a.vRel * (a.desc.nodeHashSeedBits + a.env.leafSubBits)
      let subIdx := readBitsAt a.env.sc.streamBase (nodeOff + a.desc.nodeHashSeedBits)
        a.env.leafSubBits a.env.sc.w s.mem
      if subIdx < a.env.leafChooseUn then
        let subRow := subIdx * a.env.leafU + a.idJ
        if 0 < readBitsAt a.env.sc.streamBase
            (a.env.leafSubTabOff + subRow * a.env.leafSubEntryBits)
            a.env.leafSubEntryBits a.env.sc.w s.mem then 1 else 0
      else 0 := by
  dsimp only [dfsLeafProbeProg]
  rw [StateTransitionSpec.clientResult_bind, clientResult_readBitsAtGenProg,
    clientState_readBitsAtGenProg]
  dsimp only
  by_cases hsub : readBitsAt a.env.sc.streamBase
      (a.env.dfsScratchOff + a.desc.sub3RelOff +
        a.vRel * (a.desc.nodeHashSeedBits + a.env.leafSubBits) + a.desc.nodeHashSeedBits)
      a.env.leafSubBits a.env.sc.w s.mem < a.env.leafChooseUn
  · simp only [ite_eq_left hsub, StateTransitionSpec.clientResult_bind,
      clientResult_readBitsAtGenProg, StateTransitionSpec.clientResult_pure]
  · simp only [ite_eq_right hsub, StateTransitionSpec.clientResult_pure]

/-- `Memory.FramedTriple` specification for `dfsLeafProbeProg` (`cost ≤ 4`, read-only `∅`). -/
theorem dfsLeafProbe_framedTriple {w totalBits : ℕ} {a : DfsNodeProbeArgs} {s : Memory.State}
    (hw_eq : a.env.sc.w = w) (hw_pos : 0 < w)
    (hid_lt : a.idJ < a.env.leafU) (hlsb_pos : 0 < a.env.leafSubBits)
    (hlse_pos : 0 < a.env.leafSubEntryBits)
    (hbd : a.env.dfsScratchOff + a.desc.sub3RelOff +
      (a.vRel + 1) * (a.desc.nodeHashSeedBits + a.env.leafSubBits) ≤ totalBits)
    (hlst_bd : a.env.leafSubTabOff +
      a.env.leafChooseUn * a.env.leafU * a.env.leafSubEntryBits ≤ totalBits)
    (hfr : a.env.sc.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (dfsLeafProbeProg a) 4 ∅ fun out t => t = s ∧
      let nodeOff := a.env.dfsScratchOff + a.desc.sub3RelOff +
        a.vRel * (a.desc.nodeHashSeedBits + a.env.leafSubBits)
      let subIdx := readBitsAt a.env.sc.streamBase (nodeOff + a.desc.nodeHashSeedBits)
        a.env.leafSubBits w s.mem
      out = if subIdx < a.env.leafChooseUn then
        let subRow := subIdx * a.env.leafU + a.idJ
        if 0 < readBitsAt a.env.sc.streamBase
            (a.env.leafSubTabOff + subRow * a.env.leafSubEntryBits)
            a.env.leafSubEntryBits w s.mem then 1 else 0
      else 0 := by
  dsimp only [dfsLeafProbeProg]
  rw [hw_eq]
  rw [Nat.add_one_mul] at hbd
  have hbd_pos : a.env.dfsScratchOff + a.desc.sub3RelOff + a.vRel *
      (a.desc.nodeHashSeedBits + a.env.leafSubBits) + a.desc.nodeHashSeedBits < totalBits := by
    omega
  change Memory.FramedTriple w s _ (2 + 2) ∅ _
  refine readBitsAtGenProg_framedTriple_bind hw_pos a.env.sc.streamBase _ a.env.leafSubBits
    hbd_pos hfr ?_
  by_cases hsub : readBitsAt a.env.sc.streamBase
      (a.env.dfsScratchOff + a.desc.sub3RelOff +
        a.vRel * (a.desc.nodeHashSeedBits + a.env.leafSubBits) + a.desc.nodeHashSeedBits)
      a.env.leafSubBits w s.mem < a.env.leafChooseUn
  · simp only [ite_eq_left hsub]
    set subIdx := readBitsAt a.env.sc.streamBase
      (a.env.dfsScratchOff + a.desc.sub3RelOff +
        a.vRel * (a.desc.nodeHashSeedBits + a.env.leafSubBits) + a.desc.nodeHashSeedBits)
      a.env.leafSubBits w s.mem
    have hrow_lt : subIdx * a.env.leafU + a.idJ < a.env.leafChooseUn * a.env.leafU := by
      stride_omega
    have hrow_pos : a.env.leafSubTabOff +
        (subIdx * a.env.leafU + a.idJ) * a.env.leafSubEntryBits < totalBits := by stride_omega
    change Memory.FramedTriple w s _ (2 + 0) ∅ _
    refine readBitsAtGenProg_framedTriple_bind hw_pos a.env.sc.streamBase _ a.env.leafSubEntryBits
      hrow_pos hfr ?_
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  · simp only [ite_eq_right hsub]
    exact (Memory.FramedTriple.pure (Q := fun out t => t = s ∧ out = 0) ⟨rfl, rfl⟩).mono
      (Nat.zero_le 2) fun _ _ => id

/-- Uniform parameter-free `Realizes .exact` certificate for `dfsLeafProbeProg`. -/
theorem realizes_dfsLeafProbe :
    Realizes .exact dfsLeafProbeProg WordEncoding.encode WordEncoding.encode
      DfsLeafProbePre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals
    obtain ⟨totalBits, hw_eq, hlsb_pos, hlsb_w, hlse_pos, hlse_w, hid_lt,
      hbd, hbd_fit, hlst_bd, htab_fit, hfr⟩ := h
    have hw_pos : 0 < w := by omega
    rw [Nat.add_one_mul] at hbd hbd_fit
    subst hw_eq
    repeat rw [clientState_readBitsAtGenProg] at *
    repeat rw [clientResult_readBitsAtGenProg] at *
    have h1_lt : 1 < 2 ^ d.env.sc.w := Nat.one_lt_two_pow hw_pos.ne'
    have hcu_le : d.env.leafChooseUn * d.env.leafU ≤
        d.env.leafChooseUn * d.env.leafU * d.env.leafSubEntryBits :=
      Nat.le_mul_of_pos_right _ hlse_pos
    have hcu_fit : Fits d.env.sc.w (d.env.leafChooseUn * d.env.leafU) := by fits
    have hcu1_le : d.env.leafChooseUn ≤ d.env.leafChooseUn * d.env.leafU :=
      Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt hid_lt)
    have hcu1_fit : Fits d.env.sc.w d.env.leafChooseUn := by fits
    have hba1 : BitAccessPre d.env.sc.w
        ⟨d.env.sc.streamBase, d.env.dfsScratchOff + d.desc.sub3RelOff +
          d.vRel * (d.desc.nodeHashSeedBits + d.env.leafSubBits) + d.desc.nodeHashSeedBits,
          d.env.leafSubBits, d.env.sc.w⟩ s := by
      dsimp only [BitAccessPre]
      refine ⟨totalBits, rfl, hw_pos, hlsb_w, by omega, hfr⟩
    first
    | exact hba1 | exact h1_lt | fits
    | ( set subIdx := readBitsAt d.env.sc.streamBase
          (d.env.dfsScratchOff + d.desc.sub3RelOff +
            d.vRel * (d.desc.nodeHashSeedBits + d.env.leafSubBits) + d.desc.nodeHashSeedBits)
          d.env.leafSubBits d.env.sc.w s.mem
        have hsub_lt : subIdx < d.env.leafChooseUn := by assumption
        have hrow_lt : subIdx * d.env.leafU + d.idJ < d.env.leafChooseUn * d.env.leafU := by
          stride_omega
        have hrow_off_lt : d.env.leafSubTabOff +
            (subIdx * d.env.leafU + d.idJ) * d.env.leafSubEntryBits <
            d.env.leafSubTabOff + d.env.leafChooseUn * d.env.leafU * d.env.leafSubEntryBits :=
          Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hrow_lt hlse_pos) _
        first
        | exact hrow_lt.trans hcu_fit
        | ( dsimp only [BitAccessPre]
            exact ⟨totalBits, rfl, hw_pos, hlse_w, hrow_off_lt.trans_le hlst_bd, hfr⟩ )
        | fits )

/-- `51`-word argument bundle `(env, desc, j, coord)` for single-edge coordinate advance
`dfsAdvanceCoordProg`. -/
structure DfsAdvanceArgs where
  /-- Level-3 DFS runtime environment. -/ env : DfsEnv
  /-- Current-level `LevelDesc` record. -/ desc : LevelDesc
  /-- Current tree level `j`. -/ j : ℕ
  /-- Subtree-relative level-`j` coordinate `(vRel, idJ, rqJ)`. -/ coord : LevelCoordWord
  deriving DecidableEq

/-- Faithful `51`-word register encoding of `DfsAdvanceArgs`. -/
word_enc_structure encDfsAdvanceArgs : DfsAdvanceArgs where
  env : encDfsEnv, desc : encLevelDesc, j : wordWords, coord : encLevelCoordWord

instance : WordEncoding DfsAdvanceArgs := ⟨51, encDfsAdvanceArgs⟩

/-- Advance relative coordinate `a.coord` along edge `a.j → a.j + 1` inside `dfsScratchOff`. -/
def dfsAdvanceCoordProg (a : DfsAdvanceArgs) : Memory.Prog LevelCoordWord := do
  let dsucc ← readLevelDescGenProg
    ⟨a.env.sc.streamBase, a.env.descBaseOff, a.env.descFieldBits, a.env.sc.w, a.j + 1⟩
  let cMetaBits :=
    if a.j + 1 < a.env.depth then dsucc.tableCap * (dsucc.idBits + 4) else a.env.leafSubBits
  let pStride := a.desc.nodeHashSeedBits + a.desc.tableCap * (a.desc.idBits + 4)
  let cStride := dsucc.nodeHashSeedBits + cMetaBits
  let pBase := a.env.dfsScratchOff + a.desc.sub3RelOff
  let cBase := a.env.dfsScratchOff + dsucc.sub3RelOff
  let sp ← buildStepCoordGenProg
    ⟨a.env.sc, a.desc.toStepParent, dsucc.toStepChild, pBase, pStride, cBase, cStride⟩
  stepCoordFwdGenProg (sp, a.coord)

/-- Safety precondition for `dfsAdvanceCoordProg` (omits any `Fits w totalBits` assumption). -/
@[expose] def DfsAdvanceCoordPre (w : ℕ) (a : DfsAdvanceArgs) (s : Memory.State) : Prop :=
  let ldLoc : LevelDescLoc :=
    ⟨a.env.sc.streamBase, a.env.descBaseOff, a.env.descFieldBits, a.env.sc.w, a.j + 1⟩
  let dsucc := (Memory.spec 0).clientResult s (readLevelDescGenProg ldLoc)
  let cMetaBits :=
    if a.j + 1 < a.env.depth then dsucc.tableCap * (dsucc.idBits + 4) else a.env.leafSubBits
  let pStride := a.desc.nodeHashSeedBits + a.desc.tableCap * (a.desc.idBits + 4)
  let cStride := dsucc.nodeHashSeedBits + cMetaBits
  let bsArg : BuildStepCoordArgs :=
    ⟨a.env.sc, a.desc.toStepParent, dsucc.toStepChild, a.env.dfsScratchOff + a.desc.sub3RelOff,
      pStride, a.env.dfsScratchOff + dsucc.sub3RelOff, cStride⟩
  Fits w (a.j + 1) ∧ LevelDescAccessPre w ldLoc s ∧
  Fits w (a.desc.idBits + 4) ∧ Fits w pStride ∧ Fits w (a.env.dfsScratchOff + a.desc.sub3RelOff) ∧
  (a.j + 1 < a.env.depth → Fits w (dsucc.idBits + 4)) ∧
  Fits w cStride ∧ Fits w (a.env.dfsScratchOff + dsucc.sub3RelOff) ∧
  BuildStepCoordPre w bsArg s ∧
  StepCoordFwdPre w ((Memory.spec 0).clientResult s (buildStepCoordGenProg bsArg), a.coord) s

/-- Uniform parameter-free `Realizes .exact` certificate for `dfsAdvanceCoordProg`. -/
theorem realizes_dfsAdvanceCoord :
    Realizes .exact dfsAdvanceCoordProg WordEncoding.encode WordEncoding.encode
      DfsAdvanceCoordPre (fun _ _ => 0) := by
  realize [realizes_readLevelDescGen, realizes_buildStepCoordGen, realizes_stepCoordFwdGen]
  all_goals
    obtain ⟨hj1_fit, hld_pre, hid4_fit, hpst_fit, hpbs_fit,
      hc_imp, hcst_fit, hcbs_fit, hbs_pre, hsp_pre⟩ := h
    have hld_st := (readLevelDesc_state_and_cost
      ⟨d.env.sc.streamBase, d.env.descBaseOff, d.env.descFieldBits, d.env.sc.w, d.j + 1⟩ s).1
    rw [hld_st] at *
    try rw [clientState_buildStepCoordGenProg] at *
    first
    | exact hj1_fit | exact hld_pre | exact hid4_fit | exact hpst_fit | exact hpbs_fit
    | exact hbs_pre | exact hsp_pre | fits

/-! ## Section 2: Level-3 validity bundle, invariants, and single-edge semantic step -/

/-- Level-3 validity and slice-representation bundle for DFS probe and edge-advance steps at
`3 ≤ P.depth`. Drops derived `0 < w`, `0 < descFieldBits`, `0 < leafSubEntryBits`, and
`2 ^ P.idBits 3 < 2 ^ w`. -/
structure InitDfsTabValid3 (P : TreeSchedule) (lo : LayoutOffsets)
    (w totalBits n_clmul : ℕ) (e : DfsEnv) (s : Memory.State) : Prop where
  /-- Seed evaluation and `clmul` readiness at `(streamBase, clmulBase, scratchBase)`. -/
  hready : SeedEvalReady P w totalBits e.sc.streamBase e.sc.clmulBase e.sc.scratchBase n_clmul s
  /-- Runtime evaluation scalars agree with `mkCanonicalScalars`. -/
  he_sc : e.sc = mkCanonicalScalars P w e.sc.streamBase e.sc.clmulBase e.sc.scratchBase n_clmul
  /-- Environment depth matches `P.depth`. -/ he_depth : e.depth = P.depth
  /-- Level-3 subtree slice bit width. -/ he_sub3 : e.sub3TotalBits = sub3TotalBits P lo.leafSubBits
  /-- Leaf ranked-subset bit width. -/ he_lsb : e.leafSubBits = lo.leafSubBits
  /-- Leaf subset binomial count `(2 ^ idBits depth).choose (nLow depth)`. -/
  he_cu : e.leafChooseUn = (2 ^ P.idBits P.depth).choose (P.nLow P.depth)
  /-- Leaf ID universe `2 ^ idBits depth`. -/ he_lu : e.leafU = 2 ^ P.idBits P.depth
  /-- Descriptor field width fits in one machine word. -/ hfb_w : e.descFieldBits ≤ w
  /-- Descriptor table lies within `[0, totalBits)`. -/
  hdesc_bd : e.descBaseOff + (P.depth + 1) * (24 * e.descFieldBits) ≤ totalBits
  /-- Level-3 scratch slice lies within `[0, totalBits)`. -/
  hscratch_bd : e.dfsScratchOff + e.sub3TotalBits ≤ totalBits
  /-- Leaf subset lookup table lies within `[0, totalBits)`. -/
  hlst_bd : e.leafSubTabOff + e.leafChooseUn * e.leafU * e.leafSubEntryBits ≤ totalBits
  /-- Descriptor table holds canonical `mkCanonicalLevelDesc` records. -/
  hdesc_rep : LevelDescTableRep P lo e.sc.streamBase e.descBaseOff e.descFieldBits w n_clmul s.mem
  /-- Leaf subset table characterizes membership in `subsetEquiv`-ranked `nLow`-subsets. -/
  hsub_tab :
    ∀ (subIdx : Fin ((2 ^ P.idBits P.depth).choose (P.nLow P.depth)))
      (u : Fin (2 ^ P.idBits P.depth)),
      let S := (Cslib.BitString.subsetEquiv (2 ^ P.idBits P.depth) (P.nLow P.depth)).symm subIdx
      (0 < readBitsAt e.sc.streamBase
        (e.leafSubTabOff + (subIdx.val * (2 ^ P.idBits P.depth) + u.val) * e.leafSubEntryBits)
        e.leafSubEntryBits w s.mem ↔ u ∈ S.val)

/-- Extract `e.sc.w = w` from `InitDfsTabValid3`. -/
theorem InitDfsTabValid3.w_eq {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul : ℕ} {e : DfsEnv} {s : Memory.State}
    (hv : InitDfsTabValid3 P lo w totalBits n_clmul e s) : e.sc.w = w := congrArg (·.w) hv.he_sc

/-- Derive `3 ≤ w` from `InitDfsTabValid3`. -/
theorem InitDfsTabValid3.three_le_w {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul : ℕ} {e : DfsEnv} {s : Memory.State}
    (hv : InitDfsTabValid3 P lo w totalBits n_clmul e s) : 3 ≤ w := by
  have := hv.hready.h2bTri_lt
  have := clmulChunkBits_pos n_clmul
  omega

/-- Derive `0 < w` from `InitDfsTabValid3`. -/
theorem InitDfsTabValid3.w_pos {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul : ℕ} {e : DfsEnv} {s : Memory.State}
    (hv : InitDfsTabValid3 P lo w totalBits n_clmul e s) : 0 < w :=
  Nat.lt_of_lt_of_le (by decide) hv.three_le_w

/-- Transport `InitDfsTabValid3` to a state `s'` with updated `SeedEvalReady` whose descriptor
and leaf subtable slices match `s`. -/
theorem InitDfsTabValid3.congr_ready
    {P : TreeSchedule} {lo : LayoutOffsets} {w totalBits n_clmul : ℕ}
    {e : DfsEnv} {s s' : Memory.State}
    (hv : InitDfsTabValid3 P lo w totalBits n_clmul e s)
    (hready' : SeedEvalReady P w totalBits e.sc.streamBase e.sc.clmulBase
      e.sc.scratchBase n_clmul s')
    (hdesc_eq : ∀ off, e.descBaseOff ≤ off →
      off + e.descFieldBits ≤ e.descBaseOff + (P.depth + 1) * (24 * e.descFieldBits) →
      readBitsAt e.sc.streamBase off e.descFieldBits w s'.mem =
        readBitsAt e.sc.streamBase off e.descFieldBits w s.mem)
    (hlst_eq : ∀ off, e.leafSubTabOff ≤ off →
      off + e.leafSubEntryBits ≤
        e.leafSubTabOff + e.leafChooseUn * e.leafU * e.leafSubEntryBits →
      readBitsAt e.sc.streamBase off e.leafSubEntryBits w s'.mem =
        readBitsAt e.sc.streamBase off e.leafSubEntryBits w s.mem) :
    InitDfsTabValid3 P lo w totalBits n_clmul e s' :=
  { hv with
    hready := hready'
    hdesc_rep := hv.hdesc_rep.congr hdesc_eq
    hsub_tab := fun subIdx u => by
      have hsub_lt : subIdx.val < e.leafChooseUn := subIdx.isLt.trans_eq hv.he_cu.symm
      have hu_lt : u.val < e.leafU := u.isLt.trans_eq hv.he_lu.symm
      have hrow_lt : subIdx.val * e.leafU + u.val < e.leafChooseUn * e.leafU := by stride_omega
      have hrd := hlst_eq (e.leafSubTabOff + (subIdx.val * e.leafU + u.val) * e.leafSubEntryBits)
        (Nat.le_add_right _ _) (by stride_omega)
      rw [hv.he_lu] at hrd
      dsimp only
      rw [hrd]
      exact hv.hsub_tab subIdx u }

private theorem mkCanonicalLevelDesc_idBits (P : TreeSchedule) (lo : LayoutOffsets)
    (n_clmul j : ℕ) (hj : 1 ≤ j) : (mkCanonicalLevelDesc P lo n_clmul j).idBits = P.idBits j :=
  ite_eq_left hj

private theorem mkCanonicalLevelDesc_tableCap (P : TreeSchedule) (lo : LayoutOffsets)
    (n_clmul j : ℕ) (hj : 1 ≤ j) :
    (mkCanonicalLevelDesc P lo n_clmul j).tableCap = P.tableCap j := ite_eq_left hj

/-- Canonical `sub3RelOff` field for `3 ≤ j`. -/
theorem mkCanonicalLevelDesc_sub3RelOff (P : TreeSchedule) (lo : LayoutOffsets)
    (n_clmul j : ℕ) (hj : 3 ≤ j) :
    (mkCanonicalLevelDesc P lo n_clmul j).sub3RelOff = sub3RelOff P lo.leafSubBits j :=
  ite_eq_left hj

/-- Canonical inner-level node stride equation for `1 ≤ j < P.depth`. -/
theorem mkCanonicalLevelDesc_stride_inner (P : TreeSchedule) (lo : LayoutOffsets)
    (n_clmul j : ℕ) (hj : 1 ≤ j) (hj_lt : j < P.depth) :
    let d := mkCanonicalLevelDesc P lo n_clmul j
    d.nodeHashSeedBits + d.tableCap * (d.idBits + 4) = sub3NodeBits P lo.leafSubBits j := by
  dsimp only [sub3NodeBits]
  rw [ite_eq_left hj_lt, mkCanonicalLevelDesc_tableCap _ _ _ _ hj,
    mkCanonicalLevelDesc_idBits _ _ _ _ hj]
  rfl

private theorem mkCanonicalLevelDesc_stride_leaf (P : TreeSchedule) (lo : LayoutOffsets)
    (n_clmul j : ℕ) (hj_lt : ¬ j < P.depth) :
    (mkCanonicalLevelDesc P lo n_clmul j).nodeHashSeedBits + lo.leafSubBits =
      sub3NodeBits P lo.leafSubBits j := by
  dsimp only [mkCanonicalLevelDesc, sub3NodeBits]
  rw [ite_eq_right hj_lt]

private noncomputable def scratchDummySeeds (P : TreeSchedule)
    (streamBase scratchBitOff leafSubBits n_clmul w : ℕ) (mem : ℕ → ℕ) : P.SeedAssignment where
  seed ℓ _ u :=
    if 3 ≤ ℓ then
      let off := scratchBitOff + sub3RelOff P leafSubBits ℓ +
        (u.val % 2 ^ cumBranchFrom P 3 ℓ) * sub3NodeBits P leafSubBits ℓ
      extractNodeSeed P ℓ streamBase off n_clmul w mem
    else extractNodeSeed P ℓ streamBase 0 n_clmul w mem

/-- Active semantic invariant before encountering a hit at level `3 + k`. -/
@[expose] def DfsLevelActiveSem (P : TreeSchedule) (lo : LayoutOffsets)
    (w n_clmul : ℕ) (e : DfsEnv) (h3 : 3 ≤ P.depth)
    (M : ℕ) (id3 : Fin (2 ^ P.idBits 3)) (k vRel idJ rqJ : ℕ) : Prop :=
  ∀ (st : P.TreeState) (u₃ : Fin (P.numNodes 3)) (q₃ : Fin (P.quotUniv 3)),
    Sub3SubtreeMatches P n_clmul w e.sc.streamBase lo.leafSubBits st u₃ M →
    let x := (st.seeds.levelCoordEquiv 3 (Nat.le_add_left 1 2) h3).symm ⟨u₃, id3, q₃⟩
    (∀ (m : ℕ) (h3m : 3 ≤ m), m < 3 + k → ∀ (hmd : m ≤ P.depth),
      st.seeds.idAt m (Nat.le_trans (Nat.le_add_left 1 2) h3m) hmd x ∉
        st.nodeDom m (Nat.le_trans (Nat.le_add_left 1 2) h3m) hmd (st.seeds.nodeAt m hmd x)) ∧
    (∀ (hkd : 3 + k ≤ P.depth),
      (st.seeds.nodeAt (3 + k) hkd x).val = (u₃.val <<< cumBranchFrom P 3 (3 + k)) + vRel ∧
      (st.seeds.idAt (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) (Nat.le_add_right 3 k))
        hkd x).val = idJ ∧ (st.seeds.quotAt (3 + k) (Nat.le_trans (Nat.le_add_left 1 2)
        (Nat.le_add_right 3 k)) hkd x).val = (q₃.val <<< cumRemFrom P 3 (3 + k)) + rqJ)

/-- Hit semantic invariant once a lookup table entry has found a match at level `hitTag + 2`. -/
@[expose] def DfsLevelHitSem (P : TreeSchedule) (lo : LayoutOffsets)
    (w n_clmul : ℕ) (e : DfsEnv) (h3 : 3 ≤ P.depth)
    (M : ℕ) (id3 : Fin (2 ^ P.idBits 3)) (hitTag hitPacked : ℕ) : Prop :=
  ∀ (st : P.TreeState) (u₃ : Fin (P.numNodes 3)) (q₃ : Fin (P.quotUniv 3)),
    Sub3SubtreeMatches P n_clmul w e.sc.streamBase lo.leafSubBits st u₃ M →
    let x := (st.seeds.levelCoordEquiv 3 (Nat.le_add_left 1 2) h3).symm ⟨u₃, id3, q₃⟩
    let j₀ := hitTag + 2
    ∃ (hj3 : 3 ≤ j₀) (hjd : j₀ ≤ P.depth),
      let c := unpackRelCoord (cumBranchFrom P 3 j₀) (P.idBits j₀) hitPacked
      (st.seeds.nodeAt j₀ hjd x).val = (u₃.val <<< cumBranchFrom P 3 j₀) + c.node ∧
      (st.seeds.idAt j₀ (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x).val = c.id ∧
      (st.seeds.quotAt j₀ (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x).val =
        (q₃.val <<< cumRemFrom P 3 j₀) + c.quot ∧ st.seeds.idAt j₀
        (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x ∈ st.nodeDom j₀
        (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd (st.seeds.nodeAt j₀ hjd x)

/-- Convert active level state with membership at `3 + k` into `DfsLevelHitSem`. -/
theorem dfsLevelHitSem_of_active {P : TreeSchedule} {lo : LayoutOffsets}
    {w n_clmul : ℕ} {e : DfsEnv} (h3 : 3 ≤ P.depth) (M : ℕ) (id3 : Fin (2 ^ P.idBits 3))
    {k vRel idJ rqJ : ℕ} (hj_le : 3 + k ≤ P.depth)
    (hvRel_lt : vRel < 2 ^ cumBranchFrom P 3 (3 + k))
    (hsem : DfsLevelActiveSem P lo w n_clmul e h3 M id3 k vRel idJ rqJ)
    (hmem : ∀ (st : P.TreeState) (u₃ : Fin (P.numNodes 3)) (x : Fin P.paddedUniv),
      Sub3SubtreeMatches P n_clmul w e.sc.streamBase lo.leafSubBits st u₃ M →
      (st.seeds.nodeAt (3 + k) hj_le x).val = (u₃.val <<< cumBranchFrom P 3 (3 + k)) + vRel →
      (st.seeds.idAt (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) (Nat.le_add_right 3 k))
          hj_le x).val = idJ →
      st.seeds.idAt (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) (Nat.le_add_right 3 k)) hj_le x ∈
        st.nodeDom (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) (Nat.le_add_right 3 k)) hj_le
          (st.seeds.nodeAt (3 + k) hj_le x)) :
    DfsLevelHitSem P lo w n_clmul e h3 M id3 (3 + k - 2)
      (packRelCoord (cumBranchFrom P 3 (3 + k)) (P.idBits (3 + k)) vRel idJ rqJ) := by
  intro st u₃ q₃ hmatch
  obtain ⟨_, hcur_x⟩ := hsem st u₃ q₃ hmatch
  obtain ⟨hn_x, hid_x, hq_x⟩ := hcur_x hj_le
  dsimp only
  generalize (st.seeds.levelCoordEquiv 3 (Nat.le_add_left 1 2) h3).symm ⟨u₃, id3, q₃⟩ = x at *
  have hidJ_lt : idJ < 2 ^ P.idBits (3 + k) :=
    hid_x ▸ (st.seeds.idAt (3 + k) (Nat.le_trans (Nat.le_add_left 1 2)
      (Nat.le_add_right 3 k)) hj_le x).isLt
  have hj0_eq : 3 + k - 2 + 2 = 3 + k := by omega
  let pck := packRelCoord (cumBranchFrom P 3 (3 + k)) (P.idBits (3 + k)) vRel idJ rqJ
  let G (j₀ : ℕ) : Prop := ∃ (hj3 : 3 ≤ j₀) (hjd : j₀ ≤ P.depth),
    let c := unpackRelCoord (cumBranchFrom P 3 j₀) (P.idBits j₀) pck
    (st.seeds.nodeAt j₀ hjd x).val = (u₃.val <<< cumBranchFrom P 3 j₀) + c.node ∧
    (st.seeds.idAt j₀ (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x).val = c.id ∧
    (st.seeds.quotAt j₀ (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x).val =
      (q₃.val <<< cumRemFrom P 3 j₀) + c.quot ∧ st.seeds.idAt j₀
      (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x ∈ st.nodeDom j₀
      (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd (st.seeds.nodeAt j₀ hjd x)
  suffices hG : G (3 + k) from Eq.mp (congrArg G hj0_eq.symm) hG
  refine ⟨Nat.le_add_right 3 k, hj_le, ?_⟩
  rw [show unpackRelCoord (cumBranchFrom P 3 (3 + k)) (P.idBits (3 + k)) pck = ⟨vRel, idJ, rqJ⟩ from
    unpackRelCoord_packRelCoord hvRel_lt hidJ_lt]
  exact ⟨hn_x, hid_x, hq_x, hmem st u₃ x hmatch hn_x hid_x⟩

/-- SWAR inner-node membership iff over `Sub3SubtreeMatches` via `swarFindEq_inner_iff_mem_dom`. -/
theorem dfsInnerProbe_mem_iff {P : TreeSchedule} {lo : LayoutOffsets}
    {w n_clmul k vRel idJ : ℕ} {e : DfsEnv} {s : Memory.State}
    (M : ℕ) (hj_lt : 3 + k < P.depth) (hw_eq : e.sc.w = w)
    (hM_s : readBitsAt e.sc.streamBase e.dfsScratchOff (sub3TotalBits P lo.leafSubBits) w s.mem = M)
    (hvRel_lt : vRel < 2 ^ cumBranchFrom P 3 (3 + k))
    (st : P.TreeState) (u₃ : Fin (P.numNodes 3)) (x : Fin P.paddedUniv)
    (hmatch : Sub3SubtreeMatches P n_clmul w e.sc.streamBase lo.leafSubBits st u₃ M)
    (hn_x : (st.seeds.nodeAt (3 + k) hj_lt.le x).val =
      (u₃.val <<< cumBranchFrom P 3 (3 + k)) + vRel)
    (hid_x : (st.seeds.idAt (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) (Nat.le_add_right 3 k))
      hj_lt.le x).val = idJ) :
    (Memory.spec 0).clientResult s
        (dfsInnerProbeProg ⟨e, mkCanonicalLevelDesc P lo n_clmul (3 + k), vRel, idJ⟩) = 1 ↔
      st.seeds.idAt (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) (Nat.le_add_right 3 k)) hj_lt.le x ∈
        st.nodeDom (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) (Nat.le_add_right 3 k))
          hj_lt.le (st.seeds.nodeAt (3 + k) hj_lt.le x) := by
  have hj_ge : 3 ≤ 3 + k := Nat.le_add_right 3 k
  have hidJ_lt : idJ < 2 ^ P.idBits (3 + k) :=
    hid_x ▸ (st.seeds.idAt (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) hj_ge) hj_lt.le x).isLt
  set dj := mkCanonicalLevelDesc P lo n_clmul (3 + k)
  have hu_lt : (u₃.val <<< cumBranchFrom P 3 (3 + k)) + vRel < P.numNodes (3 + k) :=
    hn_x ▸ (st.seeds.nodeAt (3 + k) hj_lt.le x).isLt
  have hm_node := (hmatch.2 e.dfsScratchOff s.mem hM_s (3 + k) hj_ge hj_lt.le vRel hvRel_lt).2
  rw [dite_eq_left hj_lt] at hm_node
  rw [st.nodeDom_inner (Nat.le_trans (Nat.le_add_left 1 2) hj_ge) (by omega) hj_lt hj_lt.le,
    show st.seeds.nodeAt (3 + k) hj_lt.le x = ⟨(u₃.val <<< cumBranchFrom P 3 (3 + k)) + vRel,
      hu_lt⟩ from Fin.ext hn_x,
    show st.seeds.idAt (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) hj_ge) hj_lt.le x =
      ⟨idJ, hidJ_lt⟩ from Fin.ext hid_x]
  have hcap := mkCanonicalLevelDesc_tableCap P lo n_clmul (3 + k) (by omega)
  rw [clientResult_dfsInnerProbeProg, hw_eq]
  dsimp only
  by_cases h0 : dj.tableCap = 0
  · rw [ite_eq_left h0]
    refine ⟨fun h => False.elim (by omega), fun hmem => ?_⟩
    obtain ⟨i, _⟩ := (StorageTableMeta.mem_dom_iff _ _).mp hmem
    exact Fin.elim0 ((hcap ▸ h0) ▸ i)
  · have hnh : (mkCanonicalLevelDesc P lo n_clmul (3 + k)).nodeHashSeedBits =
        P.nodeHashSeedBits (3 + k) := rfl
    rw [ite_eq_right h0, mkCanonicalLevelDesc_sub3RelOff P lo n_clmul (3 + k) hj_ge,
      mkCanonicalLevelDesc_stride_inner P lo n_clmul (3 + k) (by omega) hj_lt, hcap,
      mkCanonicalLevelDesc_idBits P lo n_clmul (3 + k) (by omega), hnh]
    let eMeta : InnerTableEnv := ⟨w, e.sc.streamBase,
      e.dfsScratchOff + sub3RelOff P lo.leafSubBits (3 + k) +
        vRel * sub3NodeBits P lo.leafSubBits (3 + k) + P.nodeHashSeedBits (3 + k),
      0, P.tableCap (3 + k), P.idBits (3 + k), 0, 0⟩
    have hclean := cleanMeta_eq_of_metaRep (e := eMeta) hm_node
    dsimp only [innerMetaBits, eMeta] at hclean
    rw [hclean]
    exact swarFindEq_inner_iff_mem_dom (e := eMeta) hm_node ⟨idJ, hidJ_lt⟩

private theorem dfsLevelLoop_inner_miss_sem {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul k vRel idJ rqJ : ℕ} {e : DfsEnv} {s : Memory.State}
    (h3 : 3 ≤ P.depth) (M : ℕ) (id3 : Fin (2 ^ P.idBits 3))
    (hj_lt : 3 + k < P.depth) (hwf_s : Memory.WellFormed w s)
    (hv_s : InitDfsTabValid3 P lo w totalBits n_clmul e s)
    (hM_s : readBitsAt e.sc.streamBase e.dfsScratchOff
      (sub3TotalBits P lo.leafSubBits) w s.mem = M)
    (hvRel_lt : vRel < 2 ^ cumBranchFrom P 3 (3 + k)) (hidJ_lt : idJ < 2 ^ P.idBits (3 + k))
    (hp_bd : ∀ v < 2 ^ cumBranchFrom P 3 (3 + k),
      e.dfsScratchOff + sub3RelOff P lo.leafSubBits (3 + k) +
        v * sub3NodeBits P lo.leafSubBits (3 + k) + P.nodeHashSeedBits (3 + k) ≤ totalBits)
    (hc_bd : ∀ v' < 2 ^ cumBranchFrom P 3 (3 + k) * 2 ^ P.branchBits (3 + k),
      e.dfsScratchOff + sub3RelOff P lo.leafSubBits (3 + k + 1) +
        v' * sub3NodeBits P lo.leafSubBits (3 + k + 1) +
        P.nodeHashSeedBits (3 + k + 1) ≤ totalBits)
    (hq_step_fit : Fits w ((rqJ <<< P.remBits (3 + k)) +
      (idJ >>> P.branchBits (3 + k) >>> P.idBits (3 + k + 1))))
    (hnot_dom : ∀ (st : P.TreeState) (u₃ : Fin (P.numNodes 3)) (x : Fin P.paddedUniv),
      Sub3SubtreeMatches P n_clmul w e.sc.streamBase lo.leafSubBits st u₃ M →
      (st.seeds.nodeAt (3 + k) hj_lt.le x).val = (u₃.val <<< cumBranchFrom P 3 (3 + k)) + vRel →
      (st.seeds.idAt (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) (Nat.le_add_right 3 k))
        hj_lt.le x).val = idJ →
      st.seeds.idAt (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) (Nat.le_add_right 3 k)) hj_lt.le x ∉
        st.nodeDom (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) (Nat.le_add_right 3 k)) hj_lt.le
          (st.seeds.nodeAt (3 + k) hj_lt.le x))
    {vNext idNext : ℕ} {rem_j : Fin (2 ^ P.remBits (3 + k))}
    (hd_res : (Memory.spec 0).clientResult s
      (stepCoordFwdGenProg
        (mkStepCoordParams P (3 + k) w e.sc.streamBase
          (e.dfsScratchOff + sub3RelOff P lo.leafSubBits (3 + k))
          (sub3NodeBits P lo.leafSubBits (3 + k))
          (e.dfsScratchOff + sub3RelOff P lo.leafSubBits (3 + k + 1))
          (sub3NodeBits P lo.leafSubBits (3 + k + 1))
          e.sc.clmulBase e.sc.scratchBase n_clmul, ⟨vRel, idJ, rqJ⟩)) =
      ⟨vNext, idNext, (rqJ <<< P.remBits (3 + k)) + rem_j.val⟩)
    (hsem : DfsLevelActiveSem P lo w n_clmul e h3 M id3 k vRel idJ rqJ) :
    DfsLevelActiveSem P lo w n_clmul e h3 M id3 (k + 1) vNext idNext
      ((rqJ <<< P.remBits (3 + k)) + rem_j.val) := by
  have hj_ge : 3 ≤ 3 + k := Nat.le_add_right 3 k
  intro st u₃ q₃ hmatch
  obtain ⟨hprev_miss, hcur_x⟩ := hsem st u₃ q₃ hmatch
  obtain ⟨hn_x, hid_x, hq_x⟩ := hcur_x hj_lt.le
  dsimp only at hprev_miss hn_x hid_x hq_x ⊢
  generalize (st.seeds.levelCoordEquiv 3 _ h3).symm ⟨u₃, id3, q₃⟩ = x
    at hprev_miss hn_x hid_x hq_x ⊢
  refine ⟨fun m h3m hm_lt hmd => ?_, fun hkd => ?_⟩
  · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm_lt) with rfl | hlt_prev
    · exact hnot_dom st u₃ x hmatch hn_x hid_x
    · exact hprev_miss m h3m hlt_prev hmd
  · have hu_mul : u₃.val * 2 ^ cumBranchFrom P 3 (3 + k) + vRel < P.numNodes (3 + k) :=
      Nat.shiftLeft_eq u₃.val _ ▸ hn_x ▸ (st.seeds.nodeAt (3 + k) hj_lt.le x).isLt
    have hreal_spec := stepCoordFwdProg_spec (seeds := st.seeds) hv_s.hready hwf_s (by omega)
      hj_lt u₃.val hp_bd hc_bd (fun v hv _ => by simpa only [Nat.shiftLeft_eq] using
        (hmatch.2 e.dfsScratchOff s.mem hM_s (3 + k) hj_ge hj_lt.le v hv).1)
      (fun v' hv' _ => by
        have hv'_cb : v' < 2 ^ cumBranchFrom P 3 (3 + k + 1) := by
          rwa [cumBranchFrom_succ P hj_ge, Nat.pow_add]
        simpa only [cumBranchFrom_succ P hj_ge, Nat.pow_add, Nat.shiftLeft_eq] using
          (hmatch.2 e.dfsScratchOff s.mem hM_s (3 + k + 1) (by omega) hj_lt v' hv'_cb).1)
      vRel hvRel_lt hu_mul ⟨idJ, hidJ_lt⟩ rqJ (st.seeds.quotAt (3 + k) (by omega) hj_lt.le x)
      hq_step_fit
    obtain ⟨_, _, rem_st, h_eq, hq_eq, hft_step⟩ := hreal_spec.2
    have hres_eq := LevelCoordWord.mk.inj
      ((hd_res.symm.trans (clientResult_width w _ s).symm).trans hft_step.post.1)
    have hcj : (⟨⟨u₃.val * 2 ^ cumBranchFrom P 3 (3 + k) + vRel, hu_mul⟩, ⟨idJ, hidJ_lt⟩,
        st.seeds.quotAt (3 + k) (by omega) hj_lt.le x⟩ : P.LevelCoord (3 + k)) =
        st.seeds.levelCoordEquiv (3 + k) (by omega) hj_lt.le x :=
      TreeSchedule.LevelCoord.ext (Fin.ext (by simp only [st.seeds.levelCoordEquiv_node, hn_x,
        Nat.shiftLeft_eq])) (Fin.ext hid_x.symm) rfl
    have hc_succ_eq := (Equiv.congr_fun (st.seeds.levelCoordEquiv_succ (by omega) hj_lt) x).symm
    rw [hcj] at h_eq hq_eq hres_eq
    refine ⟨?_, ?_, ?_⟩
    · change (st.seeds.nodeAt (3 + k + 1) hkd x).val =
        u₃.val <<< cumBranchFrom P 3 (3 + k + 1) + vNext
      rw [← st.seeds.levelCoordEquiv_node (ℓ := 3 + k + 1) (by omega) hkd x, ← hc_succ_eq]
      dsimp only [Equiv.trans_apply]
      rw [h_eq, hres_eq.1, cumBranchFrom_succ P hj_ge, Nat.shiftLeft_eq, Nat.pow_add]
    · change (st.seeds.levelCoordEquiv (3 + k + 1) (by omega) hkd x).id.val = idNext
      rw [← hc_succ_eq]
      dsimp only [Equiv.trans_apply]
      exact hres_eq.2.1.symm
    · change (st.seeds.levelCoordEquiv (3 + k + 1) (by omega) hkd x).quot.val =
        q₃.val <<< cumRemFrom P 3 (3 + k + 1) + (rqJ <<< P.remBits (3 + k) + rem_j.val)
      rw [← hc_succ_eq]
      dsimp only [Equiv.trans_apply]
      rw [hq_eq, TreeSchedule.SeedAssignment.val_quotMergeEquiv, hq_x,
        Nat.add_left_cancel hres_eq.2.2.symm, cumRemFrom_succ P hj_ge, Nat.shiftLeft_eq,
        Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_add]
      ring

private theorem leaf_node_dom_congr_eq {P : TreeSchedule}
    {st : P.TreeState} {u₃ : Fin (P.numNodes 3)} {x : Fin P.paddedUniv} {j vRel idJ : ℕ}
    (hj_ge : 3 ≤ j) (hj_le : j ≤ P.depth) (hj_eq : j = P.depth)
    (hn : (st.seeds.nodeAt j hj_le x).val = (u₃.val <<< cumBranchFrom P 3 j) + vRel)
    (hid : (st.seeds.idAt j (Nat.le_trans (Nat.le_add_left 1 2) hj_ge) hj_le x).val = idJ) :
    (st.seeds.nodeAt P.depth le_rfl x).val = (u₃.val <<< cumBranchFrom P 3 P.depth) + vRel ∧
    (st.seeds.idAt P.depth (by omega) le_rfl x).val = idJ ∧
    ((st.seeds.idAt P.depth (by omega) le_rfl x ∈
        st.nodeDom P.depth (by omega) le_rfl (st.seeds.nodeAt P.depth le_rfl x)) ↔
      (st.seeds.idAt j (Nat.le_trans (Nat.le_add_left 1 2) hj_ge) hj_le x ∈
        st.nodeDom j (Nat.le_trans (Nat.le_add_left 1 2) hj_ge) hj_le
          (st.seeds.nodeAt j hj_le x))) := by
  subst hj_eq
  exact ⟨hn, hid, Iff.rfl⟩

/-- Leaf probe membership iff over `Sub3SubtreeMatches` via `InitDfsTabValid3.hsub_tab`. -/
theorem dfsLeafProbe_mem_iff {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul k vRel idJ : ℕ} {e : DfsEnv} {s : Memory.State}
    (M : ℕ) (hj_eq_d : 3 + k = P.depth) (hv_s : InitDfsTabValid3 P lo w totalBits n_clmul e s)
    (hM_s : readBitsAt e.sc.streamBase e.dfsScratchOff (sub3TotalBits P lo.leafSubBits) w s.mem = M)
    (hvRel_lt : vRel < 2 ^ cumBranchFrom P 3 (3 + k))
    (st : P.TreeState) (u₃ : Fin (P.numNodes 3)) (x : Fin P.paddedUniv)
    (hmatch : Sub3SubtreeMatches P n_clmul w e.sc.streamBase lo.leafSubBits st u₃ M)
    (hn_x : (st.seeds.nodeAt (3 + k) hj_eq_d.le x).val =
      (u₃.val <<< cumBranchFrom P 3 (3 + k)) + vRel)
    (hid_x : (st.seeds.idAt (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) (Nat.le_add_right 3 k))
      hj_eq_d.le x).val = idJ) :
    (Memory.spec 0).clientResult s
        (dfsLeafProbeProg ⟨e, mkCanonicalLevelDesc P lo n_clmul (3 + k), vRel, idJ⟩) = 1 ↔
      st.seeds.idAt (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) (Nat.le_add_right 3 k))
          hj_eq_d.le x ∈ st.nodeDom (3 + k) (Nat.le_trans (Nat.le_add_left 1 2)
          (Nat.le_add_right 3 k)) hj_eq_d.le (st.seeds.nodeAt (3 + k) hj_eq_d.le x) := by
  have hj_ge : 3 ≤ 3 + k := Nat.le_add_right 3 k
  have hidJ_lt : idJ < 2 ^ P.idBits (3 + k) :=
    hid_x ▸ (st.seeds.idAt (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) hj_ge) hj_eq_d.le x).isLt
  obtain ⟨hn_d, hid_d, hiff_dom⟩ := leaf_node_dom_congr_eq hj_ge hj_eq_d.le hj_eq_d hn_x hid_x
  have hu_lt_d : (u₃.val <<< cumBranchFrom P 3 P.depth) + vRel < P.numNodes P.depth :=
    hn_d ▸ (st.seeds.nodeAt P.depth le_rfl x).isLt
  let u_d : Fin (P.numNodes P.depth) := ⟨(u₃.val <<< cumBranchFrom P 3 P.depth) + vRel, hu_lt_d⟩
  have hm_node := (hmatch.2 e.dfsScratchOff s.mem hM_s P.depth (hj_eq_d ▸ hj_ge) le_rfl vRel
    (hj_eq_d ▸ hvRel_lt)).2
  rw [dite_eq_right (lt_irrefl _)] at hm_node
  let subFin := Cslib.BitString.subsetEquiv (2 ^ P.idBits P.depth) (P.nLow P.depth)
    ⟨(st.leaves u_d).dom, (st.leaves u_d).card_dom⟩
  have hpStride_lf := mkCanonicalLevelDesc_stride_leaf P lo n_clmul (3 + k) (by omega)
  rw [← hv_s.he_lsb] at hpStride_lf
  have hfound : (Memory.spec 0).clientResult s
      (dfsLeafProbeProg ⟨e, mkCanonicalLevelDesc P lo n_clmul (3 + k), vRel, idJ⟩) =
      if 0 < readBitsAt e.sc.streamBase
        (e.leafSubTabOff + (subFin.val * (2 ^ P.idBits P.depth) + idJ) * e.leafSubEntryBits)
        e.leafSubEntryBits w s.mem then 1 else 0 := by
    rw [clientResult_dfsLeafProbeProg, hv_s.w_eq]
    dsimp only
    have hnh : (mkCanonicalLevelDesc P lo n_clmul (3 + k)).nodeHashSeedBits =
        P.nodeHashSeedBits (3 + k) := rfl
    rw [mkCanonicalLevelDesc_sub3RelOff P lo n_clmul (3 + k) hj_ge, hpStride_lf, hnh,
      hj_eq_d, hv_s.he_lsb, hm_node, ite_eq_left (subFin.isLt.trans_eq hv_s.he_cu.symm), hv_s.he_lu]
  rw [hfound, ← hiff_dom, st.nodeDom_depth (by omega) le_rfl,
    show st.seeds.nodeAt P.depth le_rfl x = u_d from Fin.ext hn_d,
    show st.seeds.idAt P.depth (by omega) le_rfl x = ⟨idJ, hj_eq_d ▸ hidJ_lt⟩ from Fin.ext hid_d]
  constructor
  · intro hf1
    have hpos : 0 < readBitsAt e.sc.streamBase
        (e.leafSubTabOff + (subFin.val * (2 ^ P.idBits P.depth) + idJ) * e.leafSubEntryBits)
        e.leafSubEntryBits w s.mem := by
      split_ifs at hf1 with hp
      exact hp
    simpa only [subFin, Equiv.symm_apply_apply] using
      (hv_s.hsub_tab subFin ⟨idJ, hj_eq_d ▸ hidJ_lt⟩).mp hpos
  · intro hmem
    have hmem' : ⟨idJ, hj_eq_d ▸ hidJ_lt⟩ ∈ ((Cslib.BitString.subsetEquiv (2 ^ P.idBits P.depth)
        (P.nLow P.depth)).symm subFin).val := by
      simpa only [subFin, Equiv.symm_apply_apply] using hmem
    exact ite_eq_left ((hv_s.hsub_tab subFin ⟨idJ, hj_eq_d ▸ hidJ_lt⟩).mpr hmem')

private theorem id_shift_rem_lt {P : TreeSchedule} {k idJ : ℕ}
    (hj_lt : 3 + k < P.depth) (hidJ_lt : idJ < 2 ^ P.idBits (3 + k)) :
    idJ >>> P.branchBits (3 + k) >>> P.idBits (3 + k + 1) < 2 ^ P.remBits (3 + k) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  refine Nat.div_lt_of_lt_mul ?_
  have hstep := P.idBits_step_le (3 + k) (by omega) hj_lt
  have hr_eq : P.branchBits (3 + k) + P.idBits (3 + k + 1) + P.remBits (3 + k) =
      P.idBits (3 + k) := by
    dsimp only [TreeSchedule.remBits]
    omega
  rwa [← Nat.pow_add, hr_eq]

private theorem cumRemFrom_step_lt {P : TreeSchedule} {k rqJ rem : ℕ} (hj_ge : 3 ≤ 3 + k)
    (hrqJ_lt : rqJ < 2 ^ cumRemFrom P 3 (3 + k)) (hrem_lt : rem < 2 ^ P.remBits (3 + k)) :
    (rqJ <<< P.remBits (3 + k)) + rem < 2 ^ cumRemFrom P 3 (3 + k + 1) := by
  rw [cumRemFrom_succ P hj_ge, Nat.pow_add, Nat.shiftLeft_eq]
  stride_omega

private theorem idBits_add_four_lt_pow {w k : ℕ} (hw : 3 ≤ w) (hk : k < w) : k + 4 < 2 ^ w := by
  have hw_lt : ∀ m, 3 ≤ m → m + 3 < 2 ^ m := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ n _ ih =>
      rw [Nat.pow_succ]
      omega
  have := hw_lt w hw
  omega

/-- Global `totalBits` node and seed bounds inside `dfsScratchOff` from `InitDfsTabValid3`. -/
theorem sub3_node_bd {P : TreeSchedule} {lo : LayoutOffsets} {w totalBits n_clmul j v : ℕ}
    {e : DfsEnv} {s : Memory.State} (hv_s : InitDfsTabValid3 P lo w totalBits n_clmul e s)
    (hj_ge : 3 ≤ j) (hj_le : j ≤ P.depth) (hv : v < 2 ^ cumBranchFrom P 3 j) :
    e.dfsScratchOff + sub3RelOff P lo.leafSubBits j +
      (v + 1) * sub3NodeBits P lo.leafSubBits j ≤ totalBits ∧
    e.dfsScratchOff + sub3RelOff P lo.leafSubBits j +
      v * sub3NodeBits P lo.leafSubBits j + P.nodeHashSeedBits j ≤ totalBits := by
  have hsc_tb := hv_s.hscratch_bd
  rw [hv_s.he_sub3] at hsc_tb
  have hsb : sub3RelOff P lo.leafSubBits j + (v + 1) * sub3NodeBits P lo.leafSubBits j ≤
      sub3TotalBits P lo.leafSubBits :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _
      ((numNodes_div_eq_two_pow_cumBranchFrom P hj_ge).symm ▸ hv)) _).trans
      (sub3RelOff_add_level_le_total P lo.leafSubBits hj_ge hj_le)
  have hnh : P.nodeHashSeedBits j ≤ sub3NodeBits P lo.leafSubBits j := Nat.le_add_right _ _
  have hmul_le : v * sub3NodeBits P lo.leafSubBits j + sub3NodeBits P lo.leafSubBits j ≤
      (v + 1) * sub3NodeBits P lo.leafSubBits j := by stride_omega
  exact ⟨by omega, by omega⟩

private theorem mkCanonicalLevelDesc_childStride {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul : ℕ} (j : ℕ) {e : DfsEnv} {s : Memory.State}
    (hv : InitDfsTabValid3 P lo w totalBits n_clmul e s) (hj : 1 ≤ j) :
    let d := mkCanonicalLevelDesc P lo n_clmul j
    d.nodeHashSeedBits + (if j < e.depth then d.tableCap * (d.idBits + 4) else e.leafSubBits) =
      sub3NodeBits P lo.leafSubBits j := by
  dsimp only
  rw [hv.he_depth, hv.he_lsb]
  by_cases hj_lt : j < P.depth
  · rw [ite_eq_left hj_lt]
    exact mkCanonicalLevelDesc_stride_inner P lo n_clmul j hj hj_lt
  · rw [ite_eq_right hj_lt]
    exact mkCanonicalLevelDesc_stride_leaf P lo n_clmul j hj_lt

private theorem dfsAdvanceCoord_step_realize {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul k vRel idJ rqJ : ℕ} {e : DfsEnv} {s : Memory.State}
    (hj_lt : 3 + k < P.depth) (hwf_s : Memory.WellFormed w s)
    (hv_s : InitDfsTabValid3 P lo w totalBits n_clmul e s)
    (hvRel_lt : vRel < 2 ^ cumBranchFrom P 3 (3 + k)) (hidJ_lt : idJ < 2 ^ P.idBits (3 + k))
    (hrqJ_lt : rqJ < 2 ^ cumRemFrom P 3 (3 + k)) :
    let dj := mkCanonicalLevelDesc P lo n_clmul (3 + k)
    let dsucc := mkCanonicalLevelDesc P lo n_clmul (3 + k + 1)
    let pBase := e.dfsScratchOff + sub3RelOff P lo.leafSubBits (3 + k)
    let pStride := sub3NodeBits P lo.leafSubBits (3 + k)
    let cBase := e.dfsScratchOff + sub3RelOff P lo.leafSubBits (3 + k + 1)
    let cStride := sub3NodeBits P lo.leafSubBits (3 + k + 1)
    let bsArg : BuildStepCoordArgs :=
      ⟨e.sc, dj.toStepParent, dsucc.toStepChild, pBase, pStride, cBase, cStride⟩
    let sp := mkStepCoordParams P (3 + k) w e.sc.streamBase pBase pStride cBase cStride
      e.sc.clmulBase e.sc.scratchBase n_clmul
    StepCoordFwdPre w (sp, ⟨vRel, idJ, rqJ⟩) s ∧ (BuildStepCoordPre w bsArg s ∧
      (Memory.spec 0).clientResult s (buildStepCoordGenProg bsArg) = sp) ∧
    (∃ (vNext : ℕ) (_ : vNext < 2 ^ cumBranchFrom P 3 (3 + k) * 2 ^ P.branchBits (3 + k))
      (rem_j : Fin (2 ^ P.remBits (3 + k))) (idNext : Fin (2 ^ P.idBits (3 + k + 1))),
      (∀ v < 2 ^ cumBranchFrom P 3 (3 + k),
        pBase + v * pStride + P.nodeHashSeedBits (3 + k) ≤ totalBits) ∧
      (∀ v' < 2 ^ cumBranchFrom P 3 (3 + k) * 2 ^ P.branchBits (3 + k),
        cBase + v' * cStride + P.nodeHashSeedBits (3 + k + 1) ≤ totalBits) ∧
      Fits w ((rqJ <<< P.remBits (3 + k)) + (idJ >>> P.branchBits (3 + k) >>>
        P.idBits (3 + k + 1))) ∧ (Memory.spec 0).clientResult s (stepCoordFwdGenProg
        (sp, ⟨vRel, idJ, rqJ⟩)) = ⟨vNext, idNext.val, (rqJ <<< P.remBits (3 + k)) + rem_j.val⟩ ∧
      Memory.FramedTriple w s (stepCoordFwdGenProg (sp, ⟨vRel, idJ, rqJ⟩))
        (routerRoundCostBound P (3 + k) n_clmul + idCompressorCostBound P (3 + k + 1) n_clmul)
        {a | ¬(e.sc.streamBase ≤ a ∧ a < e.sc.streamBase + packedWords totalBits 1 w) ∧
          e.sc.scratchBase ≤ a}
        fun r t => r = ⟨vNext, idNext.val, (rqJ <<< P.remBits (3 + k)) + rem_j.val⟩ ∧
          t.frontier = s.frontier ∧ Memory.WellFormed w t ∧ SeedEvalReady P w totalBits
            e.sc.streamBase e.sc.clmulBase e.sc.scratchBase n_clmul t ∧ (∀ a, e.sc.streamBase ≤ a →
            a < e.sc.streamBase + packedWords totalBits 1 w → t.mem a = s.mem a) ∧
          (∀ a, a < e.sc.scratchBase → t.mem a = s.mem a)) := by
  intro dj dsucc pBase pStride cBase cStride sp
  have hj_ge : 3 ≤ 3 + k := Nat.le_add_right 3 k
  have hr_bd_j : P.routerSeedBits (3 + k) ≤ totalBits := by
    have hv0 := (sub3_node_bd hv_s hj_ge hj_lt.le (Nat.two_pow_pos _)).2
    dsimp only [TreeSchedule.nodeHashSeedBits] at hv0
    rw [ite_eq_right (by omega), ite_eq_left hj_lt] at hv0
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_left _ _).trans hv0)
  have hp_bd : ∀ v < 2 ^ cumBranchFrom P 3 (3 + k),
      pBase + v * pStride + P.nodeHashSeedBits (3 + k) ≤ totalBits :=
    fun v hv => (sub3_node_bd hv_s hj_ge hj_lt.le hv).2
  have hc_bd : ∀ v' < 2 ^ cumBranchFrom P 3 (3 + k) * 2 ^ P.branchBits (3 + k),
      cBase + v' * cStride + P.nodeHashSeedBits (3 + k + 1) ≤ totalBits := fun v' hv' => by
    rw [← Nat.pow_add, ← cumBranchFrom_succ P hj_ge] at hv'
    exact (sub3_node_bd hv_s (by omega) hj_lt hv').2
  have hq_fit : Fits w ((rqJ <<< P.remBits (3 + k)) +
      (idJ >>> P.branchBits (3 + k) >>> P.idBits (3 + k + 1))) :=
    (cumRemFrom_step_lt hj_ge hrqJ_lt (id_shift_rem_lt hj_lt hidJ_lt)).trans_le
      ((Nat.pow_le_pow_right Nat.two_pos (by
        have := telescoping_coord_bits P (ℓ₀ := 3) (j := 3 + k + 1) (by decide) (by omega) hj_lt
        omega)).trans (Nat.pow_lt_pow_right Nat.one_lt_two
          (hv_s.hready.idBits_lt (ℓ := 3) (by decide) (by omega))).le)
  have hv0 : 0 * 2 ^ cumBranchFrom P 3 (3 + k) + vRel < P.numNodes (3 + k) := by
    rw [zero_mul, zero_add]
    exact hvRel_lt.trans_le (Nat.pow_le_pow_right Nat.two_pos (Nat.sub_le _ _))
  have hbs_eq := buildStepCoord_canonical_eq P lo (streamBase := e.sc.streamBase)
    (clmulBase := e.sc.clmulBase) (scratchBase := e.sc.scratchBase) (n_clmul := n_clmul) (s := s)
    (Nat.lt_of_lt_of_le (by decide) hv_s.three_le_w) (by omega : 1 ≤ 3 + k) hj_lt
    (fun hdt => by
      obtain ⟨hc1, _, hcd_le, _⟩ := routerSeedBits_dt_bounds P hdt
      have hle := (Nat.le_mul_of_pos_left _ hc1).trans
        (((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans hcd_le).trans hr_bd_j)
      have hfit_tb := hv_s.hready.hfit_tb
      fits)
    (pBase := pBase) (pStride := pStride) (cBase := cBase) (cStride := cStride)
  rw [← hv_s.he_sc] at hbs_eq
  set dummy := scratchDummySeeds P e.sc.streamBase e.dfsScratchOff lo.leafSubBits n_clmul w s.mem
  obtain ⟨hsp_pre, vNext, hvNext_lt, rem_j, _, _, hft_step⟩ :=
    stepCoordFwdProg_spec (seeds := dummy) hv_s.hready hwf_s (by omega) hj_lt 0 hp_bd hc_bd
      (fun v hv _ => by simp only [dummy, scratchDummySeeds, ite_eq_left hj_ge, zero_mul,
        zero_add, Nat.mod_eq_of_lt hv, pBase, pStride])
      (fun v' hv' _ => by
        have hv'_cb : v' < 2 ^ cumBranchFrom P 3 (3 + k + 1) := by
          rwa [cumBranchFrom_succ P hj_ge, Nat.pow_add]
        simp only [dummy, scratchDummySeeds, ite_eq_left (by omega : 3 ≤ 3 + k + 1), zero_mul,
          zero_add, Nat.mod_eq_of_lt hv'_cb, cBase, cStride])
      vRel hvRel_lt hv0 ⟨idJ, hidJ_lt⟩ rqJ ⟨0, P.quotUniv_pos (3 + k)⟩ hq_fit
  obtain ⟨hres_s, hfr_s, hwf_s', hready_s', hst_s', hlow_s'⟩ := hft_step.post
  refine ⟨hsp_pre, hbs_eq, vNext, hvNext_lt, rem_j, (dummy.stepCoordEquiv (by omega) hj_lt _).id,
    hp_bd, hc_bd, hq_fit, (clientResult_width w _ s).symm.trans hres_s,
    Memory.framedTriple_iff.mpr ⟨hft_step.validHistory, hft_step.cost_le,
      ⟨hfr_s.symm.le, fun a _ ha =>
        if hst : e.sc.streamBase ≤ a ∧ a < e.sc.streamBase + packedWords totalBits 1 w then
          hst_s' a hst.1 hst.2
        else hlow_s' a (lt_of_not_ge fun hge => ha ⟨hst, hge⟩)⟩,
      hres_s, hfr_s, hwf_s', hready_s', hst_s', hlow_s'⟩⟩

private theorem dfsAdvanceCoord_pre_helper {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul k vRel idJ rqJ : ℕ} {e : DfsEnv} {s : Memory.State}
    {bsArg : BuildStepCoordArgs} (hj_lt : 3 + k < P.depth)
    (hv_s : InitDfsTabValid3 P lo w totalBits n_clmul e s)
    (hld_pre : LevelDescAccessPre w
      ⟨e.sc.streamBase, e.descBaseOff, e.descFieldBits, e.sc.w, 3 + k + 1⟩ s)
    (hdsucc_res : (Memory.spec 0).clientResult s (readLevelDescGenProg
      ⟨e.sc.streamBase, e.descBaseOff, e.descFieldBits, e.sc.w, 3 + k + 1⟩) =
      mkCanonicalLevelDesc P lo n_clmul (3 + k + 1))
    (hbs_eq : bsArg = ⟨e.sc, (mkCanonicalLevelDesc P lo n_clmul (3 + k)).toStepParent,
      (mkCanonicalLevelDesc P lo n_clmul (3 + k + 1)).toStepChild,
      e.dfsScratchOff + sub3RelOff P lo.leafSubBits (3 + k), sub3NodeBits P lo.leafSubBits (3 + k),
      e.dfsScratchOff + sub3RelOff P lo.leafSubBits (3 + k + 1),
      sub3NodeBits P lo.leafSubBits (3 + k + 1)⟩)
    (hbs_pre : BuildStepCoordPre w bsArg s)
    (hsp_pre : StepCoordFwdPre w
      ((Memory.spec 0).clientResult s (buildStepCoordGenProg bsArg), ⟨vRel, idJ, rqJ⟩) s) :
    DfsAdvanceCoordPre w ⟨e, mkCanonicalLevelDesc P lo n_clmul (3 + k), 3 + k, ⟨vRel, idJ, rqJ⟩⟩
      s := by
  subst hbs_eq
  have hj_ge : 3 ≤ 3 + k := Nat.le_add_right 3 k
  have hw3 := hv_s.three_le_w
  have hfb_pos := hv_s.hdesc_rep.fieldBits_pos
  have hdesc_le : 3 + k + 1 ≤ (P.depth + 1) * (24 * e.descFieldBits) := by stride_omega
  have hfit_tb := hv_s.hready.hfit_tb
  have hdb := hv_s.hdesc_bd
  have hj1_fit : Fits w (3 + k + 1) := by fits
  have hp0 := (sub3_node_bd hv_s hj_ge hj_lt.le (Nat.two_pow_pos _)).1
  have hc0 := (sub3_node_bd hv_s (by omega) hj_lt (Nat.two_pow_pos _)).1
  rw [zero_add, one_mul] at hp0 hc0
  refine ⟨hj1_fit, hld_pre, ?_⟩
  dsimp only
  rw [hdsucc_res, mkCanonicalLevelDesc_sub3RelOff _ _ _ _ hj_ge,
    mkCanonicalLevelDesc_stride_inner _ _ _ _ (by omega) hj_lt,
    mkCanonicalLevelDesc_sub3RelOff _ _ _ _ (by omega),
    mkCanonicalLevelDesc_childStride (3 + k + 1) hv_s (by omega)]
  refine ⟨idBits_add_four_lt_pow hw3 (mkCanonicalLevelDesc_idBits P lo n_clmul (3 + k)
      (by omega) ▸ hv_s.hready.idBits_lt (by omega) hj_lt.le),
    ((Nat.le_add_left _ _).trans hp0).trans_lt hfit_tb,
    ((Nat.le_add_right _ _).trans hp0).trans_lt hfit_tb,
    fun hj1_lt => idBits_add_four_lt_pow hw3 (mkCanonicalLevelDesc_idBits P lo n_clmul
      (3 + k + 1) (by omega) ▸ hv_s.hready.idBits_lt (by omega) (hv_s.he_depth ▸ hj1_lt.le)),
    ((Nat.le_add_left _ _).trans hc0).trans_lt hfit_tb,
    ((Nat.le_add_right _ _).trans hc0).trans_lt hfit_tb, hbs_pre, hsp_pre⟩

/-- Framed semantic step specification for `dfsAdvanceCoordProg` along edge `3 + k → 3 + k + 1`,
preserving `InitDfsTabValid3`, `SeedEvalReady`, and `DfsLevelActiveSem`. -/
theorem dfsAdvanceCoord_step_spec {P : TreeSchedule} {lo : LayoutOffsets}
    {w totalBits n_clmul k vRel idJ rqJ : ℕ} {e : DfsEnv} {s : Memory.State}
    (M : ℕ) (id3 : Fin (2 ^ P.idBits 3)) (hj_lt : 3 + k < P.depth)
    (hwf_s : Memory.WellFormed w s) (hv_s : InitDfsTabValid3 P lo w totalBits n_clmul e s)
    (hM_s : readBitsAt e.sc.streamBase e.dfsScratchOff (sub3TotalBits P lo.leafSubBits) w s.mem = M)
    (hvRel_lt : vRel < 2 ^ cumBranchFrom P 3 (3 + k)) (hidJ_lt : idJ < 2 ^ P.idBits (3 + k))
    (hrqJ_lt : rqJ < 2 ^ cumRemFrom P 3 (3 + k)) :
    let h3 : 3 ≤ P.depth := Nat.le_trans (Nat.le_add_right 3 k) hj_lt.le
    let dj := mkCanonicalLevelDesc P lo n_clmul (3 + k)
    let arg : DfsAdvanceArgs := ⟨e, dj, 3 + k, ⟨vRel, idJ, rqJ⟩⟩
    DfsAdvanceCoordPre w arg s ∧ Memory.FramedTriple w s (dfsAdvanceCoordProg arg)
      (48 + routerRoundCostBound P (3 + k) n_clmul + idCompressorCostBound P (3 + k + 1) n_clmul)
      {a | ¬(e.sc.streamBase ≤ a ∧ a < e.sc.streamBase + packedWords totalBits 1 w) ∧
        e.sc.scratchBase ≤ a}
      fun resAdv sAdv => sAdv.frontier = s.frontier ∧ Memory.WellFormed w sAdv ∧
        InitDfsTabValid3 P lo w totalBits n_clmul e sAdv ∧ (∀ a, e.sc.streamBase ≤ a →
          a < e.sc.streamBase + packedWords totalBits 1 w → sAdv.mem a = s.mem a) ∧
        (∀ a, a < e.sc.scratchBase → sAdv.mem a = s.mem a) ∧
        resAdv.node < 2 ^ cumBranchFrom P 3 (3 + k + 1) ∧ resAdv.id < 2 ^ P.idBits (3 + k + 1) ∧
        resAdv.quot < 2 ^ cumRemFrom P 3 (3 + k + 1) ∧
        ((∀ (st : P.TreeState) (u₃ : Fin (P.numNodes 3)) (x : Fin P.paddedUniv),
            Sub3SubtreeMatches P n_clmul w e.sc.streamBase lo.leafSubBits st u₃ M →
            (st.seeds.nodeAt (3 + k) hj_lt.le x).val =
              (u₃.val <<< cumBranchFrom P 3 (3 + k)) + vRel →
            (st.seeds.idAt (3 + k) (Nat.le_trans (Nat.le_add_left 1 2) (Nat.le_add_right 3 k))
              hj_lt.le x).val = idJ → st.seeds.idAt (3 + k) (Nat.le_trans (Nat.le_add_left 1 2)
              (Nat.le_add_right 3 k)) hj_lt.le x ∉ st.nodeDom (3 + k) (Nat.le_trans
              (Nat.le_add_left 1 2) (Nat.le_add_right 3 k)) hj_lt.le
              (st.seeds.nodeAt (3 + k) hj_lt.le x)) →
          DfsLevelActiveSem P lo w n_clmul e h3 M id3 k vRel idJ rqJ →
          DfsLevelActiveSem P lo w n_clmul e h3 M id3 (k + 1)
            resAdv.node resAdv.id resAdv.quot) := by
  intro h3 dj arg
  have hj_ge : 3 ≤ 3 + k := Nat.le_add_right 3 k
  have hdj_sub := mkCanonicalLevelDesc_sub3RelOff P lo n_clmul (3 + k) hj_ge
  have hpStride_eq := mkCanonicalLevelDesc_stride_inner P lo n_clmul (3 + k) (by omega) hj_lt
  set dsucc := mkCanonicalLevelDesc P lo n_clmul (3 + k + 1)
  have hdsucc_sub := mkCanonicalLevelDesc_sub3RelOff P lo n_clmul (3 + k + 1) (by omega)
  have hcStride_eq := mkCanonicalLevelDesc_childStride (3 + k + 1) hv_s (by omega)
  obtain ⟨hsp_pre, hbs_eq, vNext, hvNext_lt, rem_j, idNext, hp_bd, hc_bd, hq_fit,
      hres_s, hstep_clean⟩ := dfsAdvanceCoord_step_realize hj_lt hwf_s hv_s hvRel_lt hidJ_lt hrqJ_lt
  have hdb := hv_s.hdesc_bd
  have hfit_tb := hv_s.hready.hfit_tb
  have hld_bd : e.descBaseOff + (3 + k + 1 + 1) * (24 * e.descFieldBits) ≤ totalBits := by
    stride_omega
  have hld_pre : LevelDescAccessPre w
      ⟨e.sc.streamBase, e.descBaseOff, e.descFieldBits, e.sc.w, 3 + k + 1⟩ s :=
    ⟨totalBits, hv_s.w_eq, hv_s.hdesc_rep.fieldBits_pos, hv_s.hfb_w, hld_bd, by fits,
      hv_s.hready.hfr_st⟩
  have hdsucc_pure := hv_s.hdesc_rep (3 + k + 1) hj_lt
  have hdsucc_res : (Memory.spec 0).clientResult s (readLevelDescGenProg
      ⟨e.sc.streamBase, e.descBaseOff, e.descFieldBits, e.sc.w, 3 + k + 1⟩) = dsucc := by
    rw [hv_s.w_eq, (readLevelDesc_state_and_cost _ s).2.2]
    exact hdsucc_pure
  have hld_ft := readLevelDesc_framedTriple
    (loc := ⟨e.sc.streamBase, e.descBaseOff, e.descFieldBits, e.sc.w, 3 + k + 1⟩)
    hv_s.w_eq hv_s.hdesc_rep.fieldBits_pos hld_bd hv_s.w_pos hv_s.hready.hfr_st
  have hbs_ft := buildStepCoord_framedTriple w
    ⟨e.sc, dj.toStepParent, dsucc.toStepChild, e.dfsScratchOff + dj.sub3RelOff,
      dj.nodeHashSeedBits + dj.tableCap * (dj.idBits + 4), e.dfsScratchOff + dsucc.sub3RelOff,
      dsucc.nodeHashSeedBits +
        if 3 + k + 1 < e.depth then dsucc.tableCap * (dsucc.idBits + 4) else e.leafSubBits⟩ s
  refine ⟨dfsAdvanceCoord_pre_helper hj_lt hv_s hld_pre hdsucc_res rfl hbs_eq.1
    (hbs_eq.2 ▸ hsp_pre), ?_⟩
  dsimp only [arg, dfsAdvanceCoordProg]
  rw [show 48 + routerRoundCostBound P (3 + k) n_clmul +
        idCompressorCostBound P (3 + k + 1) n_clmul =
      48 + (0 + (routerRoundCostBound P (3 + k) n_clmul +
        idCompressorCostBound P (3 + k + 1) n_clmul)) by omega]
  refine (Memory.FramedTriple.bind (hld_ft.mono le_rfl fun dsucc_v t1 h1 => ?_)).frame_mono
    (Set.empty_union _).subset
  rw [h1.1, h1.2, hv_s.w_eq, hdsucc_pure, hdj_sub, hpStride_eq, hdsucc_sub, hcStride_eq]
  rw [hdj_sub, hpStride_eq, hdsucc_sub, hcStride_eq] at hbs_ft
  refine (Memory.FramedTriple.bind (hbs_ft.mono le_rfl fun sp_v t2 h2 => ?_)).frame_mono
    (Set.empty_union _).subset
  rw [h2.1, h2.2, hbs_eq.2]
  have hsum_lt : (rqJ <<< P.remBits (3 + k)) + rem_j.val < 2 ^ cumRemFrom P 3 (3 + k + 1) :=
    cumRemFrom_step_lt hj_ge hrqJ_lt rem_j.isLt
  have hvNext_cb : vNext < 2 ^ cumBranchFrom P 3 (3 + k + 1) := by
    rwa [cumBranchFrom_succ P hj_ge, Nat.pow_add]
  exact hstep_clean.mono le_rfl fun _ _ ⟨hr_eq, hfr_s', hwf_s', hready_s', hst_s', hlow_s'⟩ =>
    ⟨hfr_s', hwf_s', hv_s.congr_ready hready_s'
        (fun _ _ hbd => readBitsAt_congr_of_add_le hv_s.w_pos (hbd.trans hv_s.hdesc_bd) hst_s')
        (fun _ _ hbd => readBitsAt_congr_of_add_le hv_s.w_pos (hbd.trans hv_s.hlst_bd) hst_s'),
      hst_s', hlow_s', hr_eq.symm ▸ hvNext_cb, hr_eq.symm ▸ idNext.isLt, hr_eq.symm ▸ hsum_lt,
      fun hnd hsem => by
        rw [hr_eq]
        exact dfsLevelLoop_inner_miss_sem h3 M id3 hj_lt hwf_s hv_s hM_s
          hvRel_lt hidJ_lt hp_bd hc_bd hq_fit hnd hres_s hsem⟩

/-! ## Section 3: Non-vacuity witnesses -/

private example : ∃ (w : ℕ) (aIn0 aIn1 : DfsNodeProbeArgs) (sIn : Memory.State)
      (aLf0 aLf1 : DfsNodeProbeArgs) (sLf : Memory.State),
      DfsInnerProbePre w aIn1 sIn ∧ (Memory.spec 0).clientResult sIn (dfsInnerProbeProg aIn1) = 1 ∧
      DfsInnerProbePre w aIn0 sIn ∧ (Memory.spec 0).clientResult sIn (dfsInnerProbeProg aIn0) = 0 ∧
      DfsLeafProbePre w aLf1 sLf ∧ (Memory.spec 0).clientResult sLf (dfsLeafProbeProg aLf1) = 1 ∧
      DfsLeafProbePre w aLf0 sLf ∧
      (Memory.spec 0).clientResult sLf (dfsLeafProbeProg aLf0) = 0 := by
  let eIn : DfsEnv := ⟨⟨64, 0, 0, 0, 1, 0, 0⟩, 3, 0, 0, 0, 0, 0, 4, 0, 0, 0, 4, 1, 3, 4, 64, 1⟩
  let dIn : LevelDesc := ⟨0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0⟩
  -- `metaWord = 2 + 3 * 2 ^ 6 = 194`: lane 0 = 2 (idJ = 1), lane 1 = 3 (idJ = 2).
  let sIn : Memory.State := ⟨fun a => if a = 0 then 194 else 0, 64⟩
  let sLf : Memory.State := ⟨fun a => if a = 0 then 1 else if a = 1 then 1 <<< 6 else 0, 64⟩
  have h194 : readBitsAt 0 0 12 64 sIn.mem = 194 := by decide
  have hin_eq : ∀ idJ, (Memory.spec 0).clientResult sIn (dfsInnerProbeProg ⟨eIn, dIn, 0, idJ⟩) =
      (swarFindEq 4 2 (idJ + 1) (194 &&& (swarOnes 6 2 * (2 ^ 4 - 1)))).1 := fun idJ => by
    rw [clientResult_dfsInnerProbeProg]
    dsimp only [eIn, dIn]
    rw [ite_eq_right (by decide), h194]
  have hlf_eq : ∀ idJ, (Memory.spec 0).clientResult sLf (dfsLeafProbeProg ⟨eIn, dIn, 0, idJ⟩) =
      if readBitsAt 0 0 1 64 sLf.mem < 3 then
        if 0 < readBitsAt 0 (64 + (readBitsAt 0 0 1 64 sLf.mem * 4 + idJ) * 1) 1 64 sLf.mem
        then 1 else 0 else 0 := fun idJ => by
    rw [clientResult_dfsLeafProbeProg]
    rfl
  refine ⟨64, ⟨eIn, dIn, 0, 3⟩, ⟨eIn, dIn, 0, 1⟩, sIn, ⟨eIn, dIn, 0, 1⟩, ⟨eIn, dIn, 0, 2⟩, sLf,
    ⟨rfl, fun _ => ⟨64, by decide, by decide, by decide, by decide, by decide⟩⟩,
    (hin_eq 1).trans (by decide),
    ⟨rfl, fun _ => ⟨64, by decide, by decide, by decide, by decide, by decide⟩⟩,
    (hin_eq 3).trans (by decide),
    ⟨128, rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩, (hlf_eq 2).trans (by decide),
    ⟨128, rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩, (hlf_eq 1).trans (by decide)⟩

private def stepSched : TreeSchedule :=
  { univ := 1, valBound := 2, cap := 32, depth := 4, branchBits := fun _ => 1,
    nFloor := fun | 0 => 32 | 1 => 16 | 2 => 8 | 3 => 4 | _ => 2, delta := fun _ => 0,
    idBits := fun | 1 => 4 | 2 => 3 | 3 => 2 | _ => 1, quotOne := 2, epsInv := 12, alphaInv := 2,
    val_pos := by decide, two_le_cap := by decide, two_le_depth := by decide,
    quotOne_pos := by decide, nFloor_zero := rfl,
    root_cap_le := by decide, univ_le_padded := by decide, branchBits_pos := fun _ _ => le_rfl,
    inner_cap_le := fun ℓ _ _ => by rcases ℓ with _ | _ | _ | _ | _ <;> first | omega | decide,
    nFloor_pos := fun ℓ _ => by rcases ℓ with _ | _ | _ | _ | _ | _ <;> first | omega | decide,
    delta_lt_nFloor := fun ℓ _ _ => by
      rcases ℓ with _ | _ | _ | _ | _ | _ <;> first | omega | decide,
    nFloor_step_le := fun ℓ _ => by rcases ℓ with _ | _ | _ | _ | _ <;> first | omega | decide,
    idBits_step_le := fun ℓ _ _ => by rcases ℓ with _ | _ | _ | _ | _ <;> first | omega | decide,
    nHigh_le_two_pow_idBits := fun ℓ _ _ => by
      rcases ℓ with _ | _ | _ | _ | _ | _ <;> first | omega | decide }

private def stepLo : LayoutOffsets :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 1⟩

private def stepDescField (ℓ k : ℕ) : ℕ :=
  let d := mkCanonicalLevelDesc stepSched stepLo 1 ℓ
  match k with
  | 0 => d.cumBranchBits | 1 => d.branchBits | 2 => d.nLow | 3 => d.nHigh
  | 4 => d.idBits | 5 => d.remBits | 6 => d.cumRemFrom3 | 7 => d.quotBits
  | 8 => d.nodeHashSeedBits | 9 => d.idSeedBits | 10 => d.usesDoubleTab | 11 => d.dtCharBits
  | 12 => d.triRouterCeff | 13 => d.triRouterHalfLimbs | 14 => d.triRouterKdeg | 15 => d.triIdCeff
  | 16 => d.triIdHalfLimbs | 17 => d.seedBaseOff | 18 => d.waitBaseOff | 19 => d.tableCap
  | 20 => d.metaBaseOff | 21 => d.cumPayloadQuotBits | 22 => d.cumPayloadSlots | _ => d.sub3RelOff

private def stepBaseMem (a : ℕ) : ℕ :=
  if a < 120 then stepDescField (a / 24) (a % 24) else if a = 121 ∨ a = 122 then 1 else 0

private def stepEnv (B W : ℕ) : DfsEnv := mkCanonicalDfsEnv stepSched W 0 (B + 4) (B + 8) 1 0
  W 0 (120 * W) (123 * W) 1 (121 * W) W

private theorem step_base_exists : ∃ (B W : ℕ), 123 + 2 ^ (sub3TotalBits stepSched 1 + 2) ≤ B ∧
    W = B + B + 2 ∧ sub3TotalBits stepSched 1 ≤ B ∧ ∀ a, stepBaseMem a ≤ B := by
  let B := 123 + 2 ^ (sub3TotalBits stepSched 1 + 2) + sub3TotalBits stepSched 1 +
    ∑ k ∈ Finset.range 120, stepDescField (k / 24) (k % 24)
  refine ⟨B, B + B + 2, (Nat.le_add_right _ _).trans (Nat.le_add_right _ _), rfl,
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _), fun a => ?_⟩
  dsimp only [stepBaseMem]
  split_ifs with ha
  · exact (Finset.single_le_sum (f := fun k => stepDescField (k / 24) (k % 24))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ha)).trans (Nat.le_add_left _ _)
  · exact (by decide : 1 ≤ 123).trans ((Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  · exact Nat.zero_le _

private theorem step_pk_le3 {W N k : ℕ} (h248 : 248 ≤ W) (h : N * k ≤ 42) :
    packedWords N k W ≤ 3 := by
  unfold packedWords
  exact Nat.add_le_add_right (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega))) 2

private theorem step_pk_cl {W : ℕ} (h248 : 248 ≤ W) :
    packedWords (2 ^ (2 * clmulChunkBits 1)) (2 * clmulChunkBits 1) W ≤ 3 :=
  step_pk_le3 h248 ((show clmulChunkBits 1 = 1 by decide) ▸ by decide)

private theorem step_pk_st {B W : ℕ} (h248 : 248 ≤ W) : packedWords (B * W) 1 W ≤ B + 2 := by
  unfold packedWords
  rw [Nat.mul_one, Nat.add_sub_assoc (by omega : 1 ≤ W)]
  stride_omega

private theorem step_safe {B W U M : ℕ} (h248 : 248 ≤ W) (hU : U ≤ 32) (hM : M ≤ 4)
    (s : Memory.State) (hfr : s.frontier = B + 16) :
    ScratchSafeAt W (B * W) 0 (B + 4) (B + 8) (clmulChunkBits 1)
      (effHalfLimbs 1 (trinomialStep U M)) (effChunkBits 1 (trinomialStep U M)) s := by
  have ht : trinomialTargetBits U M ≤ 5 :=
    max_le ((Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)) (by omega)
  have hhm := effHalfLimbs_mul_effChunkBits 1 (trinomialStep U M)
  have h3 : 2 * 3 ^ trinomialStep U M ≤ 15 :=
    (two_mul_three_pow_trinomialStepAux_le _).trans (by omega)
  have hhalf : effHalfLimbs 1 (trinomialStep U M) ≤ 7 :=
    (Nat.le_mul_of_pos_right _ (effChunkBits_pos 1 (trinomialStep U M))).trans (by omega)
  have hpk1 := step_pk_le3 h248 (((Nat.mul_assoc _ _ _).trans
    (congrArg (6 * ·) hhm)).trans_le (by omega))
  refine ⟨((Nat.mul_le_mul_left 6 hhalf).trans (by omega : 42 ≤ W)).trans_lt
      Nat.lt_two_pow_self, ?_, Or.inl ?_, Or.inl ?_⟩
  · rw [hfr, Nat.add_assoc]
    exact Nat.add_le_add_left (by omega) B
  · rw [Nat.add_assoc]
    exact Nat.add_le_add_left ((Nat.add_le_add_left (step_pk_cl h248) 4).trans (Nat.le_succ 7)) B
  · rw [Nat.zero_add]
    exact (step_pk_st h248).trans (Nat.add_le_add_left (by decide) B)

private theorem step_ready {B W : ℕ} (hW : W = B + B + 2) (h248 : 248 ≤ W) (s : Memory.State)
    (hfr : s.frontier = B + 16) (htab : ClmulTabRep (B + 4) (clmulChunkBits 1) W s.mem) :
    SeedEvalReady stepSched W (B * W) 0 (B + 4) (B + 8) 1 s :=
  have ⟨_, _, hfr_c, hfr_s⟩ := step_safe h248 (U := 1) (M := 1) (by decide) (by decide) s hfr
  have hW_lt : W < 2 ^ (B + 2) := by
    have hB : B < 2 ^ B := Nat.lt_two_pow_self
    rw [hW, Nat.pow_add]
    omega
  { h2bTri_lt := (congrArg (2 * ·) (show clmulChunkBits 1 = 1 by decide)).trans_lt (by omega),
    htab := htab, hid1_lt := lt_of_eq_of_lt rfl (by omega : 4 < W),
    hfit_tb := ((Nat.mul_le_mul_right W (Nat.lt_two_pow_self (n := B)).le).trans_lt
      (Nat.mul_lt_mul_of_pos_left hW_lt (Nat.two_pow_pos B))).trans_eq
      (by rw [← Nat.pow_add, ← Nat.add_assoc, ← hW]),
    hfr_st := hfr_s.elim (fun h => h.trans ((Nat.add_le_add_left (by decide) B).trans_eq hfr.symm))
      (fun h => absurd ((Nat.le_add_right (B + 8) _).trans h) (by omega)),
    hfr_cl := hfr_c.elim (fun h => h.trans ((Nat.add_le_add_left (by decide) B).trans_eq hfr.symm))
      (fun h => absurd ((Nat.le_add_right (B + 8) _).trans h) (by omega)),
    hnumNodes_fit := (by decide : stepSched.numNodes 4 < 248).trans
      (h248.trans_lt Nat.lt_two_pow_self),
    hid_tri_ready := fun ℓ _ hℓ => by
      dsimp only [stepSched] at hℓ
      match ℓ with
      | 0 | _ + 5 => omega
      | 1 | 2 | 3 | 4 => exact step_safe h248 (by decide) (by decide) s hfr,
    hrouter_tri_ready := fun ℓ hℓ _ => by
      dsimp only [stepSched] at hℓ
      match ℓ with
      | _ + 4 => omega
      | 0 | 1 | 2 | 3 => exact step_safe h248 (by decide) (by decide) s hfr }

private theorem step_readWord {B W : ℕ} (hBW : B < W) (hbd : ∀ a, stepBaseMem a ≤ B)
    {mem : ℕ → ℕ} (hs : ∀ a ≤ 122, mem a = stepBaseMem a) {a : ℕ} (ha : a ≤ 122) :
    readBitsAt 0 (a * W) W W mem = stepBaseMem a := by
  simp only [readBitsAt, readBitSlice, Nat.mul_div_cancel _ (by omega : 0 < W), Nat.mul_mod_left,
    Nat.sub_zero, min_self, Nat.sub_self, pow_zero, Nat.and_zero, Nat.zero_shiftLeft,
    Nat.xor_zero, Nat.shiftRight_zero, Nat.zero_add, Nat.and_two_pow_sub_one_eq_mod, hs a ha,
    Nat.mod_eq_of_lt ((hbd a).trans_lt (Nat.lt_of_le_of_lt hBW.le Nat.lt_two_pow_self))]

private theorem step_desc_rep {B W : ℕ} (hBW : B < W) (hbd : ∀ a, stepBaseMem a ≤ B)
    {mem : ℕ → ℕ} (hs : ∀ a ≤ 122, mem a = stepBaseMem a) :
    LevelDescTableRep stepSched stepLo 0 0 W W 1 mem := fun ℓ hℓ => by
  dsimp only [stepSched] at hℓ
  have hr (k : ℕ) (hk : k < 24) :
      readBitsAt 0 (0 + ℓ * (24 * W) + k * W) W W mem = stepDescField ℓ k := by
    rw [show 0 + ℓ * (24 * W) + k * W = (ℓ * 24 + k) * W by ring,
      step_readWord hBW hbd hs (by omega), stepBaseMem, ite_eq_left (by omega : ℓ * 24 + k < 120),
      show (ℓ * 24 + k) / 24 = ℓ by omega, show (ℓ * 24 + k) % 24 = k by omega]
  dsimp only [readLevelDescPure]
  repeat rw [hr _ (by decide)]
  rfl

private theorem step_sub_tab {B W : ℕ} (hBW : B < W) (hbd : ∀ a, stepBaseMem a ≤ B)
    {mem : ℕ → ℕ} (hs : ∀ a ≤ 122, mem a = stepBaseMem a)
    (subIdx : Fin ((2 ^ stepSched.idBits 4).choose (stepSched.nLow 4)))
    (u : Fin (2 ^ stepSched.idBits 4)) :
    0 < readBitsAt 0 (121 * W + (subIdx.val * 2 ^ stepSched.idBits 4 + u.val) * W)
      W W mem ↔ u ∈ ((Cslib.BitString.subsetEquiv (2 ^ stepSched.idBits 4)
        (stepSched.nLow 4)).symm subIdx).val := by
  have hu2 : u.val < 2 := u.isLt
  have hsu : subIdx.val = 0 := Nat.lt_one_iff.mp (subIdx.isLt.trans_eq (by decide))
  have hidx : 121 * W + (subIdx.val * 2 ^ stepSched.idBits 4 + u.val) * W = (121 + u.val) * W :=
    (congrArg (121 * W + · * W) (by rw [hsu, zero_mul, zero_add])).trans
      (Nat.add_mul 121 u.val W).symm
  rw [hidx, step_readWord hBW hbd hs (by omega), stepBaseMem, ite_eq_right (by omega),
    ite_eq_left (by omega)]
  exact ⟨fun _ => (Finset.eq_univ_of_card _ (((Cslib.BitString.subsetEquiv _ _).symm
    subIdx).property.trans (by decide))) ▸ Finset.mem_univ u, fun _ => Nat.one_pos⟩

/-- Non-vacuity witness for `InitDfsTabValid3` and `DfsAdvanceCoordPre` at `depth = 4`, placing
`dfsTabOff = 123 * W` with room `2 ^ (sub3TotalBits P 1 + 2) * W` before `B * W` and
`packedWords (B * W) 1 W ≤ B + 4` disjoint from `clmulBase = B + 4`. -/
theorem InitDfsTabValid3.exists_witness :
    ∃ (P : TreeSchedule) (lo : LayoutOffsets) (B W : ℕ) (s : Memory.State),
      P.depth = 4 ∧ P.cap = 32 ∧ P.idBits 3 = 2 ∧ P.idBits 4 = 1 ∧ P.nLow 4 = 2 ∧
      2 * P.tableCap 3 * (P.idBits 3 + 4) ≤ W ∧ 248 ≤ W ∧
      123 + 2 ^ (sub3TotalBits P 1 + 2) ≤ B ∧ sub3TotalBits P 1 ≤ B ∧ B < W ∧
      packedWords (B * W) 1 W ≤ B + 4 ∧ Memory.WellFormed W s ∧
      let e := mkCanonicalDfsEnv P W 0 (B + 4) (B + 8) 1 0 W 0 (120 * W) (123 * W) 1 (121 * W) W
      InitDfsTabValid3 P lo W (B * W) 1 e s ∧
      DfsAdvanceCoordPre W ⟨e, mkCanonicalLevelDesc P lo 1 3, 3, ⟨0, 0, 0⟩⟩ s := by
  obtain ⟨B, W, hB_bd, hW, hs3_le, hbd⟩ := step_base_exists
  have hB123 : 123 ≤ B := (Nat.le_add_right 123 _).trans hB_bd
  have ⟨h248, hBW⟩ : 248 ≤ W ∧ B < W := by omega
  have hcl := initClmulTabGenProg_framedTriple (w := W) (clmulBase := B + 4)
    (b_tri := clmulChunkBits 1) (s₀ := ⟨stepBaseMem, B + 16⟩)
    ⟨(by omega : B + 16 < W).trans Nat.lt_two_pow_self,
      fun a => (hbd a).trans_lt (hBW.le.trans_lt Nat.lt_two_pow_self)⟩
    ((Nat.add_le_add_left (step_pk_cl h248) (B + 4)).trans (show B + 4 + 3 ≤ B + 16 by omega))
  set s₀ := (Memory.spec W).clientState ⟨stepBaseMem, B + 16⟩
    (initClmulTabGenProg (clmulChunkBits 1, clmulLayout (B + 4) (clmulChunkBits 1) W))
  obtain ⟨hfr₀, hwf₀, htab₀⟩ := hcl.post
  have hs₀_eq (a : ℕ) (ha : a ≤ 122) : s₀.mem a = stepBaseMem a :=
    hcl.modifies.2 a (show a < B + 16 by omega) fun hm => absurd hm.1 (by omega)
  have hmul (k : ℕ) (hk : k ≤ B) : k * W ≤ B * W := Nat.mul_le_mul_right W hk
  have hv₀ : InitDfsTabValid3 stepSched stepLo W (B * W) 1 (stepEnv B W) s₀ := by
    refine ⟨step_ready hW h248 s₀ hfr₀ htab₀, rfl, rfl, rfl, rfl, rfl, rfl, le_rfl, ?_, ?_, ?_,
      step_desc_rep hBW hbd hs₀_eq, step_sub_tab hBW hbd hs₀_eq⟩
    · dsimp only [stepEnv, mkCanonicalDfsEnv, stepSched]
      exact le_of_eq_of_le (by ring) (hmul 120 (by omega : 120 ≤ B))
    · dsimp only [stepEnv, mkCanonicalDfsEnv]
      exact (Nat.add_le_add_left (hs3_le.trans (by omega : B ≤ W)) _).trans
        (le_of_eq_of_le (by ring : 120 * W + W = 121 * W) (hmul 121 (by omega)))
    · dsimp only [stepEnv, mkCanonicalDfsEnv]
      have hch : (2 ^ stepSched.idBits stepSched.depth).choose (stepSched.nLow stepSched.depth) *
          2 ^ stepSched.idBits stepSched.depth = 2 := by decide
      exact le_of_eq_of_le ((congrArg (121 * W + · * W) hch).trans
        (Nat.add_mul 121 2 W).symm) (hmul 123 hB123)
  exact ⟨stepSched, stepLo, B, W, s₀, rfl, rfl, rfl, rfl, rfl,
    (by decide : 2 * stepSched.tableCap 3 * (stepSched.idBits 3 + 4) = 0) ▸ Nat.zero_le W, h248,
    hB_bd, hs3_le, hBW, (step_pk_st h248).trans (Nat.add_le_add_left (by decide) B),
    hwf₀, hv₀, (dfsAdvanceCoord_step_spec (k := 0) (vRel := 0) (idJ := 0) (rqJ := 0) _
      ⟨0, by decide⟩ (by decide) hwf₀ hv₀ rfl (by decide) (by decide) (by decide)).1⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsTabStep
end
