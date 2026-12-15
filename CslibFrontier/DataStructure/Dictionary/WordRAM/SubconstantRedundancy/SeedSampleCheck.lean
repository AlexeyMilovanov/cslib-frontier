/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.RadixSortProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg.Cost
import Mathlib.Tactic.Ring

/-!
# Deterministic `IsGoodNodeSeed` Checker (`1 ≤ ℓ ≤ depth`) for Node-Seed Sampling

Implements and verifies the deterministic node-seed checker `checkNodeSeedGenProg` for levels
`1 ≤ ℓ ≤ depth` in the SODA 2024 subconstant-redundancy dictionary ([LiLiangYuZhou2024],
Section 5.5, Algorithm 4, `arXiv:2310.20536v1`):

1. Compresses all `len` staged `(xL, xR)` primitive IDs via `idCompressorGenProg` into word-aligned
   bit-packed `RadixSortEnv.keysBase`.
2. Runs 4-pass word-aligned bit-packed LSD radix sort (`radixSortEvenProg e.rs 2`) and adjacent
   duplicate detection (`hasAdjDupProg`) to certify injectivity of `idCompressorHead`.
3. When `1 ≤ ℓ < depth` (`isInner = 1`), zeros the bitstream bucket counters (`zeroBucketLoopProg`),
   evaluates `routerRoundGenProg` across the sorted compressed IDs to accumulate child bucket loads,
   and checks all `2 ^ branchBits` buckets lie within `[nLowNext, nHighNext]`
   (`checkBucketRangeLoopProg`).

## Main definitions

* `NodeSeedCheckEnv`, `encNodeSeedCheckEnv`: 57-word register parameter record and `WordEncoding`.
* `NodeSeedCheckValid`: layout, readiness, word-aligned radix-sort, and bucket-counter bundle.
* `checkNodeSeedCost`: worst-case deterministic `memoryCost` bound for `checkNodeSeedGenProg`.
* `checkNodeSeedGenProg`, `CheckNodeSeedPre`: deterministic `IsGoodNodeSeed` checker program and
  safety domain.

## Main results

* `realizes_checkNodeSeed`: parameter-free `Realizes .exact` (`work = 0`) certificate for
  `checkNodeSeedGenProg`.
* `checkNodeSeed_spec`: full functional, frame, safety, and `memoryCost` specification of
  `checkNodeSeedGenProg`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleCheck

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SubconstantRedundancy Cslib.DataStructure.Dictionary.WordRAM
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
open Cslib.Tactic Cslib.Probability Finset

/-! ## Section 1: Parameters, Validity, and Programs -/

/-- Runtime parameter record for `checkNodeSeedGenProg` (`1 ≤ ℓ ≤ depth`). The caller stages
`len` pairwise-distinct primitive IDs `(xL, xR) : P.PrimId ℓ` inside `[itemsBitOff, itemsBitOff
+ len * itemStride)`, with `xL` of width `xLBits = P.idBits ℓ` at offset `0` and `xR` of width
`xRBits ≤ w` at offset `xRRelOff` inside each `itemStride`-bit record. -/
structure NodeSeedCheckEnv where
  /-- Trinomial ID-compressor evaluator parameters (`seedBitOff = nodeBitOff`). -/
  tp : TrinomialEvalParams
  /-- 4-pass word-aligned LSD radix-sort environment (`keyBits = P.idBits ℓ`, `len = #S`). -/
  rs : RadixSortEnv
  /-- Child-router evaluator parameters (`seedBitOff = nodeBitOff + idB`, used if `isInner = 1`). -/
  rp : RouterEvalParams
  /-- Packed `2 ^ branchBits`-bucket load counter environment (used if `isInner = 1`). -/
  cnt : BucketCntEnv
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Base word address of the unified bitstream. -/
  streamBase : ℕ
  /-- `1` for inner levels `1 ≤ ℓ < depth`, `0` for leaf level `ℓ = depth`. -/
  isInner : ℕ
  /-- Starting bit offset of the staged `(xL, xR)` item array in `streamBase`. -/
  itemsBitOff : ℕ
  /-- Bit stride between adjacent staged items (`xRRelOff ≤ itemStride`). -/
  itemStride : ℕ
  /-- Relative bit offset of `xR` inside a staged item. -/
  xRRelOff : ℕ
  /-- Bit width of `xL` (`P.idBits ℓ`). -/
  xLBits : ℕ
  /-- Bit width of `xR` (`≤ w`). -/
  xRBits : ℕ
  /-- Child-router branch width `P.branchBits ℓ`. -/
  branchBits : ℕ
  /-- Low-bit mask `2 ^ P.branchBits ℓ - 1`. -/
  maskBranch : ℕ
  /-- Lower child-load bound `P.nLow (ℓ + 1)`. -/
  nLowNext : ℕ
  /-- Upper child-load bound `P.nHigh (ℓ + 1)`. -/
  nHighNext : ℕ
  deriving DecidableEq

/-- Faithful `57`-word register encoding of `NodeSeedCheckEnv`. -/
word_enc_structure encNodeSeedCheckEnv : NodeSeedCheckEnv where
  tp : encTrinomialEvalParams, rs : encRadixSortEnv, rp : encRouterEvalParams,
  cnt : encBucketCntEnv, w : wordWords, streamBase : wordWords, isInner : wordWords,
  itemsBitOff : wordWords, itemStride : wordWords, xRRelOff : wordWords, xLBits : wordWords,
  xRBits : wordWords, branchBits : wordWords, maskBranch : wordWords, nLowNext : wordWords,
  nHighNext : wordWords

instance : WordEncoding NodeSeedCheckEnv := ⟨57, encNodeSeedCheckEnv⟩

/-- Validity, layout, readiness, and footprint-disjointness bundle for `checkNodeSeedGenProg` at
level `1 ≤ ℓ ≤ P.depth`. -/
structure NodeSeedCheckValid (P : TreeSchedule)
    (ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul : ℕ)
    (e : NodeSeedCheckEnv) (s : Memory.State) : Prop where
  /-- Machine word width matches `w`. -/
  hw_eq : e.w = w
  /-- Non-root level bound `1 ≤ ℓ`. -/
  h1ℓ : 1 ≤ ℓ
  /-- Tree depth bound `ℓ ≤ P.depth`. -/
  hℓd : ℓ ≤ P.depth
  /-- Evaluator readiness across routers and ID compressors. -/
  hr : SeedEvalReady P w totalBits e.streamBase clmulBase scratchBase n_clmul s
  /-- Bit-width per key (`P.idBits ℓ`). -/
  hrs_keyBits : e.rs.keyBits = P.idBits ℓ
  /-- Radix-sort workspace is disjoint from the `clmul` lookup table. -/
  hdisj_cl_rs : Disjoint e.rs.workReg (Set.Ico clmulBase (clmulBase +
    packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w))
  /-- Radix-sort workspace is disjoint from the seed/item bitstream block. -/
  hdisj_st_rs : Disjoint e.rs.workReg
    (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w))
  /-- Primary radix-sort keys array is disjoint from ID-compressor scratch. -/
  hdisj_tri_rs : Disjoint e.rs.keysReg (triScratchSet w e.tp)
  /-- Primary radix-sort keys array is disjoint from router scratch at inner levels. -/
  hdisj_rt_rs : ℓ < P.depth → Disjoint e.rs.keysReg (routerScratchSet w e.rp)
  /-- At inner levels, the seed/bucket bitstream block is disjoint from `clmulBase`. -/
  hdisj_st_cl : ℓ < P.depth → Disjoint
    (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) (Set.Ico clmulBase
      (clmulBase + packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w))
  /-- Inner-level selector flag (`1` for `ℓ < P.depth`, `0` for `ℓ = P.depth`). -/
  hisInner : e.isInner = if ℓ < P.depth then 1 else 0
  /-- `xL` bit-width matches `P.idBits ℓ`. -/
  hxLBits : e.xLBits = P.idBits ℓ
  /-- `xR` bit-width fits in a machine word. -/
  hxR_w : e.xRBits ≤ w
  /-- Relative `xR` offset fits inside `itemStride` (`readBitsAt` only needs `off < totalBits`
  via `packedWords` sentinel padding). -/
  hxR_rel : e.xRRelOff ≤ e.itemStride
  /-- Staged `(xL, xR)` item slice lies strictly within `[0, totalBits)`. -/
  hitems_bd : e.itemsBitOff + e.rs.len * e.itemStride < totalBits
  /-- Staged `xR` values lie in `Fin (P.idCompRightUniv ℓ)`. -/
  hitems_xR : ∀ i < e.rs.len,
    readBitsAt e.streamBase (e.itemsBitOff + i * e.itemStride + e.xRRelOff) e.xRBits w s.mem <
      P.idCompRightUniv ℓ
  /-- Trinomial ID-compressor parameter bundle matches level `ℓ` at `nodeBitOff`. -/
  htp : e.tp = mkIdTriParams P ℓ w e.streamBase nodeBitOff clmulBase scratchBase n_clmul
  /-- Node seed slice lies inside `[0, totalBits)`. -/
  hseed_bd : nodeBitOff + P.nodeHashSeedBits ℓ ≤ totalBits
  /-- Word-aligned bit-packed LSD radix-sort workspace is valid. -/
  hrad : RadixSortValid w e.rs s
  /-- Four radix-sort passes cover all `P.idBits ℓ` bits. -/
  hrs_cov : e.rs.keyBits ≤ 4 * e.rs.radBits
  /-- At inner levels, `rp` matches the router parameters after `idCompressorSeedBits`. -/
  hrp : ℓ < P.depth → e.rp = mkRouterEvalParams P ℓ w e.streamBase
    (nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ))
    clmulBase scratchBase n_clmul
  /-- At inner levels, `cnt` is a valid bucket-count descriptor inside `[0, totalBits)`. -/
  hcnt_valid : ℓ < P.depth → BucketCntValid w totalBits e.cnt s
  /-- At inner levels, `cnt.streamBase` shares `e.streamBase`. -/
  hcnt_sb : ℓ < P.depth → e.cnt.streamBase = e.streamBase
  /-- At inner levels, `cnt.numBuckets` equals `2 ^ P.branchBits ℓ`. -/
  hcnt_nb : ℓ < P.depth → e.cnt.numBuckets = 2 ^ P.branchBits ℓ
  /-- At inner levels, bucket counters do not overflow `e.cnt.cntBits`. -/
  hcnt_len : ℓ < P.depth → e.rs.len < 2 ^ e.cnt.cntBits
  /-- At inner levels, router seed slice is bit-disjoint from `cnt`. -/
  hdisj_rt_cnt : ℓ < P.depth →
    (nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ) +
        P.routerSeedBits ℓ ≤ e.cnt.cntBitOff ∨
      e.cnt.cntBitOff + e.cnt.numBuckets * e.cnt.cntBits ≤
        nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ))
  /-- At inner levels, `branchBits` matches `P.branchBits ℓ`. -/
  hbb : ℓ < P.depth → e.branchBits = P.branchBits ℓ
  /-- At inner levels, `maskBranch` matches `2 ^ P.branchBits ℓ - 1`. -/
  hmb : ℓ < P.depth → e.maskBranch = 2 ^ P.branchBits ℓ - 1
  /-- At inner levels, `nLowNext` matches `P.nLow (ℓ + 1)`. -/
  hnl : ℓ < P.depth → e.nLowNext = P.nLow (ℓ + 1)
  /-- At inner levels, `nHighNext` matches `P.nHigh (ℓ + 1)`. -/
  hnh : ℓ < P.depth → e.nHighNext = P.nHigh (ℓ + 1)

/-- Worst-case deterministic `memoryCost` bound for `checkNodeSeedGenProg`. -/
@[expose] def checkNodeSeedCost (P : TreeSchedule) (ℓ n_clmul : ℕ) (e : NodeSeedCheckEnv) : ℕ :=
  e.rs.len * (idCompressorCostBound P ℓ n_clmul + 114) + 4 * e.rs.cntWords +
    24 * 2 ^ e.rs.radBits + if ℓ < P.depth then
      6 * 2 ^ P.branchBits ℓ + e.rs.len * (routerRoundCostBound P ℓ n_clmul + 8) else 0

private def fillIdArrStepProg : NodeSeedCheckEnv × ℕ → Memory.Prog ℕ | (e, i) => do
  let base := e.itemsBitOff + i * e.itemStride
  let xL ← readBitsAtGenProg ⟨e.streamBase, base, e.xLBits, e.w⟩
  let xR ← readBitsAtGenProg ⟨e.streamBase, base + e.xRRelOff, e.xRBits, e.w⟩
  let (idVal, _) ← idCompressorGenProg (e.tp, (xL, xR))
  writePackedGenProg ((((e.rs.keysBase, 0), (e.rs.keyBits, e.rs.w)), i), idVal)
  pure (i + 1)

private def fillIdArrLoopProg : (NodeSeedCheckEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((e, i), fuel) => iterate fillIdArrStepProg e fuel i

private def innerRouterCntStepProg : NodeSeedCheckEnv × ℕ → Memory.Prog ℕ | (e, i) => do
  let idVal ← readPackedGenProg (((e.rs.keysBase, 0), (e.rs.keyBits, e.rs.w)), i)
  let lo := idVal &&& e.maskBranch
  let hi := idVal >>> e.branchBits
  let r ← routerRoundGenProg (e.rp, hi)
  let off := e.cnt.cntBitOff + (lo ^^^ r) * e.cnt.cntBits
  let cur ← readBitsAtGenProg ⟨e.cnt.streamBase, off, e.cnt.cntBits, e.cnt.w⟩
  writeBitsAtGenProg (⟨e.cnt.streamBase, off, e.cnt.cntBits, e.cnt.w⟩, cur + 1)
  pure (i + 1)

private def innerRouterCntLoopProg : (NodeSeedCheckEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((e, i), fuel) => iterate innerRouterCntStepProg e fuel i

private def checkInnerBucketsProg : NodeSeedCheckEnv → Memory.Prog ℕ | e => do
  let _ ← zeroBucketLoopProg ((e.cnt, 0), e.cnt.numBuckets)
  let _ ← innerRouterCntLoopProg ((e, 0), e.rs.len)
  let res ← checkBucketRangeLoopProg
    ((⟨e.cnt, e.nLowNext, e.nHighNext⟩, (0, 1)), e.cnt.numBuckets)
  pure res.2

/-- Deterministic `IsGoodNodeSeed ℓ` checker (`1 ≤ ℓ ≤ depth`) returning `1` iff the node seed at
`nodeBitOff` produces pairwise-distinct `idBits ℓ`-bit IDs on the staged items and (when
`isInner = 1`) maps those IDs into child buckets with loads in `[nLowNext, nHighNext]`. -/
def checkNodeSeedGenProg : NodeSeedCheckEnv → Memory.Prog ℕ | e => do
  let _ ← fillIdArrLoopProg ((e, 0), e.rs.len)
  radixSortEvenProg e.rs 2
  let dup ← hasAdjDupProg ⟨e.rs.keysBase, e.rs.len, e.rs.keyBits, e.rs.w⟩
  if dup = 0 then if e.isInner = 1 then checkInnerBucketsProg e else pure 1 else pure 0

/-- Safety domain for `checkNodeSeedGenProg`. -/
@[expose] def CheckNodeSeedPre (w : ℕ) (e : NodeSeedCheckEnv) (s : Memory.State) : Prop :=
  ∃ P ℓ totalBits nodeBitOff clmulBase scratchBase n_clmul,
    NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s

/-! ## Section 2: `NodeSeedCheckValid` Helpers and `fillIdArrLoop` Specification -/

private noncomputable def fillIdAt (P : TreeSchedule)
    (ℓ w streamBase nodeBitOff n_clmul itemsBitOff itemStride xRRelOff xRBits : ℕ)
    (mem : ℕ → ℕ) (i : ℕ) : ℕ :=
  let base := itemsBitOff + i * itemStride
  let xL : Fin (2 ^ P.idBits ℓ) :=
    ⟨readBitsAt streamBase base (P.idBits ℓ) w mem, readBitsAt_lt _ _ _ _ _⟩
  let xRVal := readBitsAt streamBase (base + xRRelOff) xRBits w mem
  if hxR : xRVal < P.idCompRightUniv ℓ then
    (FeistelPerm.idCompressorHead (P.idBits ℓ) (P.idCompRightUniv ℓ)
      (extractIdSeed P ℓ streamBase nodeBitOff n_clmul w mem) (xL, ⟨xRVal, hxR⟩)).val
  else 0

private noncomputable def routerBucketAt (P : TreeSchedule)
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (w streamBase rtSeedBitOff n_clmul keysBase : ℕ)
    (hsL : P.branchBits ℓ ≤ P.idBits ℓ) (mem : ℕ → ℕ) (i : ℕ) : ℕ :=
  let v := readPacked keysBase (P.idBits ℓ) w mem i
  let z : Fin (P.routerRightUniv ℓ) := ⟨v / 2 ^ P.branchBits ℓ, Nat.div_lt_of_lt_mul (by
    dsimp only [TreeSchedule.routerRightUniv]
    rw [ite_eq_right (Nat.ne_of_gt h1), ← Nat.pow_add, Nat.add_sub_of_le hsL]
    exact readPacked_lt _ _ _ _ _)⟩
  v % 2 ^ P.branchBits ℓ ^^^
    (P.routerRound ℓ (extractRouterSeed P ℓ streamBase rtSeedBitOff n_clmul w mem) z).val

private theorem NodeSeedCheckValid.w_pos {P : TreeSchedule} {ℓ w totalBits nodeBitOff clmulBase
    scratchBase n_clmul : ℕ} {e : NodeSeedCheckEnv} {s : Memory.State}
    (hv : NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s) :
    0 < w := Nat.zero_lt_of_lt hv.hr.h2bTri_lt

private theorem NodeSeedCheckValid.fit_len {P : TreeSchedule} {ℓ w totalBits nodeBitOff clmulBase
    scratchBase n_clmul : ℕ} {e : NodeSeedCheckEnv} {s : Memory.State}
    (hv : NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s) :
    Fits w e.rs.len :=
  hv.hrad.len_lt.trans_le (Nat.pow_le_pow_right two_pos hv.hrad.cntBits_le)

private theorem NodeSeedCheckValid.idB_le_node {P : TreeSchedule} {ℓ w totalBits nodeBitOff
    clmulBase scratchBase n_clmul : ℕ} {e : NodeSeedCheckEnv} {s : Memory.State}
    (hv : NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s) :
    FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ) ≤ P.nodeHashSeedBits ℓ := by
  dsimp only [TreeSchedule.nodeHashSeedBits]
  rw [ite_eq_right (Nat.ne_of_gt hv.h1ℓ)]
  split_ifs <;> omega

private theorem NodeSeedCheckValid.rt_bd {P : TreeSchedule} {ℓ w totalBits nodeBitOff clmulBase
    scratchBase n_clmul : ℕ} {e : NodeSeedCheckEnv} {s : Memory.State}
    (hv : NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s)
    (hlt : ℓ < P.depth) :
    nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ) +
      P.routerSeedBits ℓ ≤ totalBits := by
  have hbd := hv.hseed_bd
  dsimp only [TreeSchedule.nodeHashSeedBits] at hbd
  rw [ite_eq_right (Nat.ne_of_gt hv.h1ℓ), ite_eq_left hlt] at hbd
  omega

private theorem keysReg_sub_workReg (e : NodeSeedCheckEnv) : e.rs.keysReg ⊆ e.rs.workReg :=
  fun _ ha => Or.inl (Or.inl (Or.inl (Or.inl ha)))

private theorem NodeSeedCheckValid.transport_of_modifies {P : TreeSchedule} {ℓ w totalBits
    nodeBitOff clmulBase scratchBase n_clmul : ℕ} {e : NodeSeedCheckEnv} {s s' : Memory.State}
    {S : Set ℕ}
    (hv : NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s)
    (hmod : Memory.Modifies S s s') (hcl : Disjoint S (Set.Ico clmulBase (clmulBase +
      packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w)))
    (hst : Disjoint S (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w))) :
    NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s' :=
  { hv with
    hr := hv.hr.congr_outside hmod.1 fun _ ha1 ha2 => hmod.mem_eq_of_not_mem
      (lt_of_lt_of_le ha2 hv.hr.hfr_cl) (Set.disjoint_right.mp hcl ⟨ha1, ha2⟩),
    hitems_xR := fun i hi => by
      have hbd : e.itemsBitOff + i * e.itemStride + e.xRRelOff < totalBits := by
        have hxR_rel := hv.hxR_rel
        have hitems_bd := hv.hitems_bd
        stride_omega
      exact readBitsAt_congr hv.w_pos hbd (fun _ ha1 ha2 => hmod.mem_eq_of_not_mem
        (lt_of_lt_of_le ha2 hv.hr.hfr_st) (Set.disjoint_right.mp hst ⟨ha1, ha2⟩)) ▸
        hv.hitems_xR i hi,
    hrad := { hv.hrad with work_lt := fun a ha => (hv.hrad.work_lt a ha).trans_le hmod.1 },
    hcnt_valid := fun hlt => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv.hcnt_valid hlt
      exact ⟨h1, h2, h3, h4, h5, h6.trans hmod.1⟩ }

private theorem four_mul_pred_lt_two_pow : ∀ {w : ℕ}, 4 ≤ w → 4 * (w - 1) < 2 ^ w
  | 4, _ => by decide
  | n + 5, _ => by
    have ih := four_mul_pred_lt_two_pow (w := n + 4) (by omega)
    rw [pow_succ']
    omega

private theorem NodeSeedCheckValid.fits_four_mul_radBits {P : TreeSchedule} {ℓ w totalBits
    nodeBitOff clmulBase scratchBase n_clmul : ℕ} {e : NodeSeedCheckEnv} {s : Memory.State}
    (hv : NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s)
    (hwf : Memory.WellFormed w s) : Fits w (4 * e.rs.radBits) := by
  have hw4 : 4 ≤ w := by
    by_contra hlt
    have h1 := clmulChunkBits_pos n_clmul
    have hw3 : w = 3 := by
      have := hv.hr.h2bTri_lt
      omega
    have hcb : clmulChunkBits n_clmul = 1 := by
      have := hv.hr.h2bTri_lt
      omega
    obtain ⟨_, hfr_sc, hcl_sc, _⟩ := hv.hr.hid_tri_ready ℓ hv.h1ℓ hv.hℓd
    have hcl_fr := hv.hr.hfr_cl
    have hpk_cl : 5 ≤ packedWords (2 ^ (2 * clmulChunkBits n_clmul))
        (2 * clmulChunkBits n_clmul) w := by
      rw [hw3, hcb]
      decide
    have hpk_sc : 4 ≤ packedWords (6 * effHalfLimbs n_clmul
        (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)))
        (effChunkBits n_clmul (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ))) w := by
      rw [hw3]
      exact (by decide : 4 ≤ packedWords (6 * 1) 1 3).trans (packedWords_mono
        (Nat.mul_le_mul_left 6 (effHalfLimbs_pos _ _)) (effChunkBits_pos _ _))
    have hfr8 : s.frontier < 2 ^ 3 := hw3 ▸ hwf.frontier_fits
    omega
  exact (Nat.mul_le_mul_left 4 (Nat.le_pred_of_lt hv.hrad.radBits_lt)).trans_lt
    (four_mul_pred_lt_two_pow hw4)

private theorem NodeSeedCheckValid.step_item_bounds {P : TreeSchedule} {ℓ w totalBits nodeBitOff
    clmulBase scratchBase n_clmul i : ℕ} {e : NodeSeedCheckEnv} {s : Memory.State}
    (hv : NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s)
    (hi : i < e.rs.len) : e.itemsBitOff + i * e.itemStride < totalBits ∧
    e.itemsBitOff + i * e.itemStride + e.xRRelOff < totalBits ∧
    e.rs.keysBase + packedWords e.rs.len e.rs.keyBits w ≤ s.frontier ∧ Fits w (i + 1) := by
  have hxR_rel := hv.hxR_rel
  have hitems_bd := hv.hitems_bd
  exact ⟨by stride_omega, by stride_omega, hv.hrad.bounds.1, hv.fit_len.of_le hi⟩

private theorem triKeys_disjoint_of_valid {P : TreeSchedule}
    {ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul : ℕ} {e : NodeSeedCheckEnv}
    {s : Memory.State}
    (hv : NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s) :
    Disjoint (triScratchSet w e.tp ∪ e.rs.keysReg)
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) ∧
    Disjoint (triScratchSet w e.tp ∪ e.rs.keysReg) (Set.Ico clmulBase (clmulBase +
      packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w)) := by
  obtain ⟨_, _, _, _⟩ := hv.hr.hid_tri_ready ℓ hv.h1ℓ hv.hℓd
  rw [hv.htp]
  dsimp only [triScratchSet, mkIdTriParams]
  exact ⟨Set.disjoint_union_left.mpr ⟨Set.Ico_disjoint_Ico.mpr (by omega),
    hv.hdisj_st_rs.mono_left (keysReg_sub_workReg e)⟩, Set.disjoint_union_left.mpr
    ⟨Set.Ico_disjoint_Ico.mpr (by omega), hv.hdisj_cl_rs.mono_left (keysReg_sub_workReg e)⟩⟩

private def FillIdArrStepPre (w : ℕ) : NodeSeedCheckEnv × ℕ → Memory.State → Prop
  | (e, i), s => ∃ P ℓ totalBits nodeBitOff clmulBase scratchBase n_clmul,
    NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s ∧ i < e.rs.len

private theorem realizes_fillIdArrStep : Realizes .exact fillIdArrStepProg
    (WordEncoding.encode (α := NodeSeedCheckEnv × ℕ)) (WordEncoding.encode (α := ℕ))
    FillIdArrStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_idCompressorGen, realizes_writePackedGen]
  all_goals
    rcases d with ⟨e, i⟩
    obtain ⟨P, ℓ, totalBits, nodeBitOff, clmulBase, scratchBase, n_clmul, hv, hi_lt⟩ := h
    obtain ⟨hxl_lt, hxr_lt, hkeys_le, hfit_i1⟩ := hv.step_item_bounds hi_lt
    have hw_pos := hv.w_pos
    have hid_lt_w := hv.hr.idBits_lt hv.h1ℓ hv.hℓd
    have hxR_lt_u := hv.hitems_xR i hi_lt
    have hxR_fit : Fits w (readBitsAt e.streamBase (e.itemsBitOff + i * e.itemStride + e.xRRelOff)
        e.xRBits w s.mem) :=
      (readBitsAt_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos hv.hxR_w)
    have hid_bd := (Nat.add_le_add_left hv.idB_le_node nodeBitOff).trans hv.hseed_bd
    have he_w := hv.hw_eq
    have hrs_w := hv.hrad.w_eq
    try repeat rw [clientState_readBitsAtGenProg] at *
    try repeat rw [clientResult_readBitsAtGenProg] at *
    dsimp only at *
    first
    | exact hv.hr.hfit_tb.of_le hxl_lt.le
    | exact hv.hr.hfit_tb.of_le hxr_lt.le
    | exact ⟨totalBits, he_w, hw_pos, hv.hxLBits ▸ hid_lt_w.le, hxl_lt, hv.hr.hfr_st⟩
    | exact ⟨totalBits, he_w, hw_pos, hv.hxR_w, hxr_lt, hv.hr.hfr_st⟩
    | (rw [hv.htp, hv.hxLBits, he_w]
       exact (idCompressorProg_spec hv.hr hmem hv.h1ℓ hv.hℓd hid_bd
         ⟨_, readBitsAt_lt _ _ _ _ _⟩ ⟨_, hxR_lt_u⟩ hxR_fit).1)
    | exact ⟨e.rs.len, hrs_w.symm, hw_pos, hv.hrad.keyBits_le, hi_lt, by
        simpa only [Nat.add_zero] using hmem.frontier_fits.of_le hkeys_le⟩
    | exact hfit_i1

private theorem realizes_fillIdArrLoop : Realizes .exact fillIdArrLoopProg
    (WordEncoding.encode (α := (NodeSeedCheckEnv × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
    (fun w ((e, i), fuel) s => iterationSafe fillIdArrStepProg FillIdArrStepPre w e fuel i s)
    (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_fillIdArrStep fun _ _ => by
    prog_cost [fillIdArrStepProg, memoryCost_readBitsAtGenProg]

private theorem fillIdArrStep_post {P : TreeSchedule} {ℓ w totalBits nodeBitOff clmulBase
    scratchBase n_clmul k idVal : ℕ} {e : NodeSeedCheckEnv} {s₀ s s₁ : Memory.State}
    (hv : NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s)
    (hk : k < e.rs.len) (hdone : ∀ i < k, readPacked e.rs.keysBase (P.idBits ℓ) w s.mem i =
      fillIdAt P ℓ w e.streamBase nodeBitOff n_clmul e.itemsBitOff e.itemStride e.xRRelOff
        e.xRBits s₀.mem i) (hmod₁ : Memory.Modifies (triScratchSet w e.tp) s s₁)
    (hkeys_le : e.rs.keysBase + packedWords e.rs.len e.rs.keyBits w ≤ s.frontier)
    (hxR_val : readBitsAt e.streamBase (e.itemsBitOff + k * e.itemStride + e.xRRelOff) e.xRBits w
      s₀.mem < P.idCompRightUniv ℓ)
    (hidVal : idVal = (FeistelPerm.idCompressorHead (P.idBits ℓ) (P.idCompRightUniv ℓ)
      (extractIdSeed P ℓ e.streamBase nodeBitOff n_clmul w s₀.mem)
      (⟨readBitsAt e.streamBase (e.itemsBitOff + k * e.itemStride) (P.idBits ℓ) w s₀.mem,
        readBitsAt_lt _ _ _ _ _⟩, ⟨readBitsAt e.streamBase
        (e.itemsBitOff + k * e.itemStride + e.xRRelOff) e.xRBits w s₀.mem, hxR_val⟩)).val) :
    ∀ i < k + 1, readPacked e.rs.keysBase (P.idBits ℓ) w
      (writePacked e.rs.keysBase e.rs.keyBits w s₁.mem k idVal) i =
      fillIdAt P ℓ w e.streamBase nodeBitOff n_clmul e.itemsBitOff e.itemStride e.xRRelOff
        e.xRBits s₀.mem i := by
  intro i hi
  have hw_pos := hv.w_pos
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
  · rw [← hv.hrs_keyBits, readPacked_writePacked_of_ne hw_pos _ hlt.ne]
    rw [readPacked_congr (N := e.rs.len) hw_pos (fun a ⟨ha1, ha2⟩ => hmod₁.mem_eq_of_not_mem
      (lt_of_lt_of_le ha2 hkeys_le) (Set.disjoint_left.mp hv.hdisj_tri_rs (by
        simpa only [RadixSortEnv.keysReg, RadixSortEnv.reg, hv.hrad.w_eq]
          using Set.mem_Ico.mpr ⟨ha1, ha2⟩))) (hlt.trans hk), hv.hrs_keyBits]
    exact hdone i hlt
  · have hlt_kb : idVal < 2 ^ e.rs.keyBits := by
      rw [hv.hrs_keyBits, hidVal]
      exact (FeistelPerm.idCompressorHead _ _ _ _).isLt
    rw [← hv.hrs_keyBits, readPacked_writePacked_self _ _ _ _ _ hlt_kb, hidVal]
    dsimp only [fillIdAt]
    split_ifs
    rfl

private theorem fillIdArrStep_ft {P : TreeSchedule} {ℓ w totalBits nodeBitOff clmulBase scratchBase
    n_clmul k : ℕ} {e : NodeSeedCheckEnv} {s₀ s : Memory.State}
    (hv : NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s)
    (hwf : Memory.WellFormed w s) (hk : k < e.rs.len)
    (hs_st : ∀ a, e.streamBase ≤ a → a < e.streamBase + packedWords totalBits 1 w →
      s.mem a = s₀.mem a)
    (idFn : ℕ → ℕ) (hidFn : idFn = fillIdAt P ℓ w e.streamBase nodeBitOff n_clmul e.itemsBitOff
      e.itemStride e.xRRelOff e.xRBits s₀.mem)
    (hdone : ∀ i < k, readPacked e.rs.keysBase (P.idBits ℓ) w s.mem i = idFn i) :
    Memory.FramedTriple w s (fillIdArrStepProg (e, k)) (idCompressorCostBound P ℓ n_clmul + 8)
      (triScratchSet w e.tp ∪ e.rs.keysReg) fun k' s' => k' = k + 1 ∧
      s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
      ∀ i < k + 1, readPacked e.rs.keysBase (P.idBits ℓ) w s'.mem i = idFn i := by
  obtain ⟨hxl_lt, hxr_lt, hkeys_le, _⟩ := hv.step_item_bounds hk
  have hw_pos := hv.w_pos
  have hid_bd := (Nat.add_le_add_left hv.idB_le_node nodeBitOff).trans hv.hseed_bd
  let base := e.itemsBitOff + k * e.itemStride
  let xL : Fin (2 ^ P.idBits ℓ) :=
    ⟨readBitsAt e.streamBase base (P.idBits ℓ) w s₀.mem, readBitsAt_lt _ _ _ _ _⟩
  have hxr_st := readBitsAt_congr (k := e.xRBits) hw_pos hxr_lt hs_st
  have hxR_lt_u := hv.hitems_xR k hk
  rw [hxr_st] at hxR_lt_u
  have hxR_fit : Fits w (readBitsAt e.streamBase (base + e.xRRelOff) e.xRBits w s₀.mem) :=
    (readBitsAt_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos hv.hxR_w)
  let xR : Fin (P.idCompRightUniv ℓ) :=
    ⟨readBitsAt e.streamBase (base + e.xRRelOff) e.xRBits w s₀.mem, hxR_lt_u⟩
  obtain ⟨_, hid_ft⟩ := idCompressorProg_spec hv.hr hwf hv.h1ℓ hv.hℓd hid_bd xL xR hxR_fit
  unfold fillIdArrStepProg
  dsimp only
  rw [hv.hw_eq, hv.hrad.w_eq]
  refine (readBitsAtGenProg_framedTriple_bind (c₂ := 2 + (idCompressorCostBound P ℓ n_clmul + 4))
    hw_pos e.streamBase base e.xLBits hxl_lt hv.hr.hfr_st ?_).mono (by omega) fun _ _ h => h
  rw [hv.hxLBits, readBitsAt_congr hw_pos hxl_lt hs_st]
  refine readBitsAtGenProg_framedTriple_bind (c₂ := idCompressorCostBound P ℓ n_clmul + 4)
    hw_pos e.streamBase (base + e.xRRelOff) e.xRBits hxr_lt hv.hr.hfr_st ?_
  rw [hxr_st]
  rw [← hv.htp] at hid_ft
  refine hid_ft.call Set.subset_union_left fun res s₁ ⟨hres, hfr₁, hwf₁, _, _, _⟩ hmod₁ => ?_
  rcases res with ⟨idVal, _⟩
  dsimp only
  have hidVal : idVal = (FeistelPerm.idCompressorHead (P.idBits ℓ) (P.idCompRightUniv ℓ)
      (extractIdSeed P ℓ e.streamBase nodeBitOff n_clmul w s₀.mem) (xL, xR)).val := by
    have h : idVal = (FeistelPerm.idCompressorPerm (P.idBits ℓ) (P.idCompRightUniv ℓ)
        (extractIdSeed P ℓ e.streamBase nodeBitOff n_clmul w s.mem) (xL, xR)).1.val :=
      congrArg Prod.fst hres
    rwa [extractIdSeed_congr P hw_pos hid_bd hs_st, FeistelPerm.idCompressorPerm_apply,
      FeistelPerm.feistelPair, ← FeistelPerm.idCompressorHead_apply] at h
  have hwk_ft := framedTriple_writePacked0 (val := idVal) (S := e.rs.keysReg) hw_pos
    hv.hrad.keyBits_le hk hwf₁ (hfr₁.symm ▸ hkeys_le) (by
      unfold RadixSortEnv.keysReg RadixSortEnv.reg
      rw [hv.hrad.w_eq])
  refine (hwk_ft.call (c₂ := 0) Set.subset_union_right fun _ s₂ ⟨_, hs2⟩ _ => ?_).mono le_rfl
    fun _ _ h => h
  rw [hs2]
  refine FramedTriple.pure ⟨rfl, hfr₁, wellFormed_writePacked hv.hrad.keyBits_le hwf₁, ?_⟩
  rw [hidFn]
  exact fillIdArrStep_post hv hk (hidFn ▸ hdone) hmod₁ hkeys_le hxR_lt_u hidVal

private theorem fillIdArrLoop_spec {P : TreeSchedule} {ℓ w totalBits nodeBitOff clmulBase
    scratchBase n_clmul : ℕ} {e : NodeSeedCheckEnv} {s₀ : Memory.State}
    (hv : NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s₀)
    (hwf₀ : Memory.WellFormed w s₀) : let prog := fillIdArrLoopProg ((e, 0), e.rs.len)
    let idFn := fillIdAt P ℓ w e.streamBase nodeBitOff n_clmul e.itemsBitOff e.itemStride
      e.xRRelOff e.xRBits s₀.mem
    iterationSafe fillIdArrStepProg FillIdArrStepPre w e e.rs.len 0 s₀ ∧
    Memory.FramedTriple w s₀ prog (e.rs.len * (idCompressorCostBound P ℓ n_clmul + 8))
      (triScratchSet w e.tp ∪ e.rs.keysReg) fun _ s' => s'.frontier = s₀.frontier ∧
      Memory.WellFormed w s' ∧
      NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s' ∧
      ∀ i < e.rs.len, readPacked e.rs.keysBase (P.idBits ℓ) w s'.mem i = idFn i := by
  obtain ⟨hS_st, hS_cl⟩ := triKeys_disjoint_of_valid hv
  let idFn := fillIdAt P ℓ w e.streamBase nodeBitOff n_clmul e.itemsBitOff e.itemStride
    e.xRRelOff e.xRBits s₀.mem
  let inv (k cur : ℕ) (s : Memory.State) : Prop := cur = k ∧ s.frontier = s₀.frontier ∧
    Memory.WellFormed w s ∧ ∀ i < k, readPacked e.rs.keysBase (P.idBits ℓ) w s.mem i = idFn i
  refine (Memory.FramedTriple.iterate inv ⟨rfl, rfl, hwf₀, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk cur s ⟨hcur, hfr, hwf, hdone⟩ hmod => by
      subst cur
      have hv_s := hv.transport_of_modifies hmod hS_cl hS_st
      have hs_st : ∀ a, e.streamBase ≤ a → a < e.streamBase + packedWords totalBits 1 w →
          s.mem a = s₀.mem a := fun a ha1 ha2 => hmod.mem_eq_of_not_mem
        (lt_of_lt_of_le ha2 hv.hr.hfr_st) (Set.disjoint_right.mp hS_st ⟨ha1, ha2⟩)
      refine ⟨⟨P, ℓ, totalBits, nodeBitOff, clmulBase, scratchBase, n_clmul, hv_s, hk⟩,
        (fillIdArrStep_ft hv_s hwf hk hs_st idFn rfl hdone).mono le_rfl
          fun _ _ ⟨hc, hf, hw, hd⟩ => ⟨hc, hf.trans hfr, hw, hd⟩⟩)
    fun _ s ⟨_, hfr, hwf, hdone⟩ hmod =>
      ⟨hfr, hwf, hv.transport_of_modifies hmod hS_cl hS_st, hdone⟩).imp
    (fun h => h) fun h => h.mono (Nat.mul_comm _ _).le fun _ _ h => h

/-! ## Section 3: Inner Bucket-Load Checking and Radix-Sort Injectivity Bridge -/

private structure InnerCntValid (P : TreeSchedule)
    (ℓ w totalBits rtSeedBitOff clmulBase scratchBase n_clmul : ℕ) (e : NodeSeedCheckEnv)
    (s : Memory.State) : Prop where
  hw_rs : e.rs.w = w
  h1ℓ : 1 ≤ ℓ
  hℓ_lt : ℓ < P.depth
  hr : SeedEvalReady P w totalBits e.streamBase clmulBase scratchBase n_clmul s
  hkeys_fr : e.rs.keysBase + packedWords e.rs.len e.rs.keyBits w ≤ s.frontier
  hrs_keyBits : e.rs.keyBits = P.idBits ℓ
  hfit_len : Fits w e.rs.len
  hdisj_st_rs : Disjoint e.rs.keysReg
    (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w))
  hdisj_rt_rs : Disjoint e.rs.keysReg (routerScratchSet w e.rp)
  hdisj_st_cl : Disjoint (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w))
    (Set.Ico clmulBase (clmulBase + packedWords (2 ^ (2 * clmulChunkBits n_clmul))
      (2 * clmulChunkBits n_clmul) w))
  hrt_bd : rtSeedBitOff + P.routerSeedBits ℓ ≤ totalBits
  hrp : e.rp = mkRouterEvalParams P ℓ w e.streamBase rtSeedBitOff clmulBase scratchBase n_clmul
  hcnt_valid : BucketCntValid w totalBits e.cnt s
  hcnt_sb : e.cnt.streamBase = e.streamBase
  hcnt_nb : e.cnt.numBuckets = 2 ^ P.branchBits ℓ
  hcnt_len : e.rs.len < 2 ^ e.cnt.cntBits
  hdisj_rt_cnt : rtSeedBitOff + P.routerSeedBits ℓ ≤ e.cnt.cntBitOff ∨
    e.cnt.cntBitOff + e.cnt.numBuckets * e.cnt.cntBits ≤ rtSeedBitOff
  hbb : e.branchBits = P.branchBits ℓ
  hmb : e.maskBranch = 2 ^ P.branchBits ℓ - 1

private theorem NodeSeedCheckValid.toInnerCntValid {P : TreeSchedule} {ℓ w totalBits nodeBitOff
    clmulBase scratchBase n_clmul : ℕ} {e : NodeSeedCheckEnv} {s : Memory.State}
    (hv : NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s)
    (hlt : ℓ < P.depth) : InnerCntValid P ℓ w totalBits
      (nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ))
      clmulBase scratchBase n_clmul e s :=
  { hw_rs := hv.hrad.w_eq, h1ℓ := hv.h1ℓ, hℓ_lt := hlt, hr := hv.hr,
    hkeys_fr := hv.hrad.bounds.1, hrs_keyBits := hv.hrs_keyBits, hfit_len := hv.fit_len,
    hdisj_st_rs := hv.hdisj_st_rs.mono_left (keysReg_sub_workReg e),
    hdisj_rt_rs := hv.hdisj_rt_rs hlt, hdisj_st_cl := hv.hdisj_st_cl hlt, hrt_bd := hv.rt_bd hlt,
    hrp := hv.hrp hlt, hcnt_valid := hv.hcnt_valid hlt, hcnt_sb := hv.hcnt_sb hlt,
    hcnt_nb := hv.hcnt_nb hlt, hcnt_len := hv.hcnt_len hlt, hdisj_rt_cnt := hv.hdisj_rt_cnt hlt,
    hbb := hv.hbb hlt, hmb := hv.hmb hlt }

private theorem InnerCntValid.w_pos {P : TreeSchedule} {ℓ w totalBits rtSeedBitOff clmulBase
    scratchBase n_clmul : ℕ} {e : NodeSeedCheckEnv} {s : Memory.State}
    (hv : InnerCntValid P ℓ w totalBits rtSeedBitOff clmulBase scratchBase n_clmul e s) : 0 < w :=
  Nat.zero_lt_of_lt hv.hr.h2bTri_lt

private theorem InnerCntValid.hsL {P : TreeSchedule} {ℓ w totalBits rtSeedBitOff clmulBase
    scratchBase n_clmul : ℕ} {e : NodeSeedCheckEnv} {s : Memory.State}
    (hv : InnerCntValid P ℓ w totalBits rtSeedBitOff clmulBase scratchBase n_clmul e s) :
    P.branchBits ℓ ≤ P.idBits ℓ := by
  have := P.idBits_step_le ℓ hv.h1ℓ hv.hℓ_lt
  omega

private theorem InnerCntValid.cl_le_w {P : TreeSchedule} {ℓ w totalBits rtSeedBitOff clmulBase
    scratchBase n_clmul : ℕ} {e : NodeSeedCheckEnv} {s : Memory.State}
    (hv : InnerCntValid P ℓ w totalBits rtSeedBitOff clmulBase scratchBase n_clmul e s) :
    clmulChunkBits n_clmul ≤ w := by
  have := clmulChunkBits_pos n_clmul
  have := hv.hr.h2bTri_lt
  omega

private theorem InnerCntValid.transport {P : TreeSchedule} {ℓ w totalBits rtSeedBitOff clmulBase
    scratchBase n_clmul : ℕ} {e : NodeSeedCheckEnv} {s s' : Memory.State}
    (hv : InnerCntValid P ℓ w totalBits rtSeedBitOff clmulBase scratchBase n_clmul e s)
    (hfr : s.frontier ≤ s'.frontier)
    (hcl : ∀ a, clmulBase ≤ a → a < clmulBase + packedWords (2 ^ (2 * clmulChunkBits n_clmul))
      (2 * clmulChunkBits n_clmul) w → s'.mem a = s.mem a) :
    InnerCntValid P ℓ w totalBits rtSeedBitOff clmulBase scratchBase n_clmul e s' :=
  { hv with
    hr := hv.hr.congr_outside hfr hcl, hkeys_fr := hv.hkeys_fr.trans hfr,
    hcnt_valid := by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv.hcnt_valid
      exact ⟨h1, h2, h3, h4, h5, h6.trans hfr⟩ }

private def InnerRouterCntStepPre (w : ℕ) : NodeSeedCheckEnv × ℕ → Memory.State → Prop
  | (e, i), s => ∃ P ℓ totalBits rtSeedBitOff clmulBase scratchBase n_clmul,
    InnerCntValid P ℓ w totalBits rtSeedBitOff clmulBase scratchBase n_clmul e s ∧ i < e.rs.len ∧
    ∀ b < 2 ^ P.branchBits ℓ,
      readBitsAt e.cnt.streamBase (e.cnt.cntBitOff + b * e.cnt.cntBits) e.cnt.cntBits w s.mem ≤ i

private theorem innerRouterCnt_step_ctx {P : TreeSchedule}
    {ℓ w totalBits rtSeedBitOff clmulBase scratchBase n_clmul i : ℕ} {e : NodeSeedCheckEnv}
    {s : Memory.State}
    (hv : InnerCntValid P ℓ w totalBits rtSeedBitOff clmulBase scratchBase n_clmul e s) :
    let v := readPacked e.rs.keysBase (P.idBits ℓ) w s.mem i
    let z : Fin (P.routerRightUniv ℓ) := ⟨v / 2 ^ P.branchBits ℓ, Nat.div_lt_of_lt_mul (by
      dsimp only [TreeSchedule.routerRightUniv]
      rw [ite_eq_right (Nat.ne_of_gt hv.h1ℓ), ← Nat.pow_add, Nat.add_sub_of_le hv.hsL]
      exact readPacked_lt _ _ _ _ _)⟩
    v >>> e.branchBits = z.val ∧ Fits w z.val ∧
    routerBucketAt P hv.h1ℓ w e.streamBase rtSeedBitOff n_clmul e.rs.keysBase hv.hsL s.mem i <
      2 ^ P.branchBits ℓ ∧ ∀ b < 2 ^ P.branchBits ℓ,
      e.cnt.cntBitOff + b * e.cnt.cntBits < totalBits ∧
        Fits w (e.cnt.cntBitOff + b * e.cnt.cntBits) := by
  intro v z
  have hlt_v : v < 2 ^ P.idBits ℓ := readPacked_lt _ _ _ _ _
  have hfit_z : Fits w z.val := (Nat.div_le_self _ _).trans_lt
    (hlt_v.trans (Nat.pow_lt_pow_right Nat.one_lt_two (hv.hr.idBits_lt hv.h1ℓ hv.hℓ_lt.le)))
  obtain ⟨_, _, _, hfit_tb, hbd, _⟩ := hv.hcnt_valid
  refine ⟨hv.hbb ▸ Nat.shiftRight_eq_div_pow _ _, hfit_z, Nat.xor_lt_two_pow
    (Nat.mod_lt _ (Nat.two_pow_pos _)) (P.routerRound ℓ _ z).isLt, fun b hb => ?_⟩
  have hnb := hv.hcnt_nb
  have hm : b * e.cnt.cntBits + e.cnt.cntBits ≤ e.cnt.numBuckets * e.cnt.cntBits := by stride_omega
  exact ⟨by omega, hfit_tb.of_le (by omega)⟩

private theorem realizes_innerRouterCntStep : Realizes .exact innerRouterCntStepProg
    (WordEncoding.encode (α := NodeSeedCheckEnv × ℕ)) (WordEncoding.encode (α := ℕ))
    InnerRouterCntStepPre (fun _ _ => 0) := by
  realize [realizes_readPackedGen, realizes_routerRoundGen,
    realizes_readBitsAtGen, realizes_writeBitsAtGen]
  all_goals
    rcases d with ⟨e, i⟩
    obtain ⟨P, ℓ, totalBits, rtSeedBitOff, clmulBase, scratchBase, n_clmul,
      hv, hi_lt, hcnt_le⟩ := h
    have hw_pos := hv.w_pos
    have hid_lt_w := hv.hr.idBits_lt hv.h1ℓ hv.hℓ_lt.le
    obtain ⟨hshr_eq, hfit_z, hb_lt, hcnt_bd⟩ := innerRouterCnt_step_ctx hv
    obtain ⟨hrr_pre, hrr_ft⟩ := routerRoundProg_spec hv.hr hmem hv.hℓ_lt hv.hrt_bd _ hfit_z
    obtain ⟨hrr_res0, hrr_fr0, _, _, hst_mem, _⟩ := hrr_ft.post
    rw [clientResult_width w] at hrr_res0
    rw [clientState_width w] at hrr_fr0 hst_mem
    obtain ⟨hw_cnt, _, hcbw, _, _, _⟩ := hv.hcnt_valid
    let idx := (readPacked e.rs.keysBase (P.idBits ℓ) w s.mem i &&& e.maskBranch) ^^^
      (Memory.spec 0).clientResult s (routerRoundGenProg
        (e.rp, readPacked e.rs.keysBase (P.idBits ℓ) w s.mem i >>> e.branchBits))
    have hb_eq : idx = routerBucketAt P hv.h1ℓ w e.streamBase rtSeedBitOff n_clmul
        e.rs.keysBase hv.hsL s.mem i := by
      dsimp only [idx]
      rw [hv.hmb, Nat.and_two_pow_sub_one_eq_mod, hv.hrp, hshr_eq, hrr_res0]
      rfl
    have hsub : idx < 2 ^ P.branchBits ℓ := hb_eq ▸ hb_lt
    have hcur_eq : readBitsAt e.cnt.streamBase (e.cnt.cntBitOff + idx * e.cnt.cntBits)
        e.cnt.cntBits e.cnt.w ((Memory.spec 0).clientState s (routerRoundGenProg
          (e.rp, readPacked e.rs.keysBase (P.idBits ℓ) w s.mem i >>> e.branchBits))).mem ≤ i := by
      rw [hv.hcnt_sb, hw_cnt, hv.hrp, hshr_eq]
      rw [readBitsAt_congr hw_pos (hcnt_bd _ hsub).1 hst_mem]
      exact hv.hcnt_sb ▸ hcnt_le idx hsub
    dsimp only [readPackedGenProg]
    try repeat rw [clientState_readPackedProg]
    try repeat rw [clientState_readBitsAtGenProg]
    try repeat rw [clientResult_readPackedProg]
    try repeat rw [clientResult_readBitsAtGenProg]
    try simp only [Nat.add_zero]
    have hsub_rw : (readPacked e.rs.keysBase e.rs.keyBits e.rs.w s.mem i &&& e.maskBranch) ^^^
        (Memory.spec 0).clientResult s (routerRoundGenProg (e.rp,
          readPacked e.rs.keysBase e.rs.keyBits e.rs.w s.mem i >>> e.branchBits)) <
        2 ^ P.branchBits ℓ := hv.hw_rs ▸ hv.hrs_keyBits ▸ hsub
    first
    | exact hv.hfit_len.of_le hi_lt
    | exact ⟨e.rs.len, hv.hw_rs.symm, hw_pos, hv.hrs_keyBits ▸ hid_lt_w.le, hi_lt,
        hmem.frontier_fits.of_le hv.hkeys_fr⟩
    | (rw [hv.hrp, hv.hw_rs, hv.hrs_keyBits, hshr_eq]
       exact hrr_pre)
    | (rw [hv.hw_rs, hv.hrs_keyBits]
       exact hsub.trans_le (Nat.pow_le_pow_right two_pos (hv.hsL.trans hid_lt_w.le)))
    | exact (hcnt_bd _ hsub_rw).2
    | (have hoff_b := (hcnt_bd _ hsub_rw).1
       rw [hv.hrp, hv.hw_rs, hv.hrs_keyBits, hshr_eq] at hoff_b ⊢
       exact ⟨totalBits, hw_cnt, hw_pos, hcbw, hoff_b, hrr_fr0.symm ▸ hv.hcnt_sb ▸ hv.hr.hfr_st⟩)
    | (dsimp only [idx] at hcur_eq
       rw [hv.hw_rs, hv.hrs_keyBits]
       exact (Nat.add_one_le_iff.mpr (hcur_eq.trans_lt hi_lt)).trans_lt
         (hv.hcnt_len.trans_le (Nat.pow_le_pow_right two_pos hcbw)))

private theorem realizes_innerRouterCntLoop : Realizes .exact innerRouterCntLoopProg
    (WordEncoding.encode (α := (NodeSeedCheckEnv × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
    (fun w ((e, i), fuel) s =>
      iterationSafe innerRouterCntStepProg InnerRouterCntStepPre w e fuel i s) (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_innerRouterCntStep
    fun _ _ => by prog_cost [innerRouterCntStepProg, memoryCost_readPackedGen]

private abbrev cntDisjoint (cnt : BucketCntEnv) (off width : ℕ) : Prop :=
  off + width ≤ cnt.cntBitOff ∨ cnt.cntBitOff + cnt.numBuckets * cnt.cntBits ≤ off

private noncomputable abbrev bucketLoadCard (P : TreeSchedule)
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (w streamBase rtSeedBitOff n_clmul keysBase : ℕ)
    (hsL : P.branchBits ℓ ≤ P.idBits ℓ) (m : ℕ → ℕ) (k b : ℕ) : ℕ :=
  #((Finset.range k).filter fun i =>
    routerBucketAt P h1 w streamBase rtSeedBitOff n_clmul keysBase hsL m i = b)

private theorem innerRouterCntStep_ft {P : TreeSchedule} {ℓ w totalBits rtSeedBitOff clmulBase
    scratchBase n_clmul k : ℕ} {e : NodeSeedCheckEnv} {s₀ s : Memory.State}
    (hv : InnerCntValid P ℓ w totalBits rtSeedBitOff clmulBase scratchBase n_clmul e s)
    (hwf : Memory.WellFormed w s) (hk : k < e.rs.len)
    (hs_keys : readPacked e.rs.keysBase (P.idBits ℓ) w s.mem k =
      readPacked e.rs.keysBase (P.idBits ℓ) w s₀.mem k)
    (hs_rt : ∀ pos, rtSeedBitOff ≤ pos → pos < rtSeedBitOff + P.routerSeedBits ℓ →
      readBitsAt e.streamBase pos 1 w s.mem = readBitsAt e.streamBase pos 1 w s₀.mem)
    (hcnt : ∀ b < 2 ^ P.branchBits ℓ,
      readBitsAt e.streamBase (e.cnt.cntBitOff + b * e.cnt.cntBits) e.cnt.cntBits w s.mem =
        bucketLoadCard P hv.h1ℓ w e.streamBase rtSeedBitOff n_clmul e.rs.keysBase hv.hsL s₀.mem
          k b) (hout : ∀ off width, off < totalBits → cntDisjoint e.cnt off width →
      readBitsAt e.streamBase off width w s.mem = readBitsAt e.streamBase off width w s₀.mem) :
    Memory.FramedTriple w s (innerRouterCntStepProg (e, k)) (routerRoundCostBound P ℓ n_clmul + 8)
      (routerScratchSet w e.rp ∪ Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w))
      fun k' s' => k' = k + 1 ∧ s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
      (∀ b < 2 ^ P.branchBits ℓ,
        readBitsAt e.streamBase (e.cnt.cntBitOff + b * e.cnt.cntBits) e.cnt.cntBits w s'.mem =
          bucketLoadCard P hv.h1ℓ w e.streamBase rtSeedBitOff n_clmul e.rs.keysBase hv.hsL s₀.mem
            (k + 1) b) ∧ (∀ off width, off < totalBits → cntDisjoint e.cnt off width →
        readBitsAt e.streamBase off width w s'.mem =
          readBitsAt e.streamBase off width w s₀.mem) := by
  have hw_pos := hv.w_pos
  obtain ⟨hshr_eq, hfit_z, _, hcnt_bd⟩ := innerRouterCnt_step_ctx hv
  obtain ⟨hw_cnt, hcb1, hcbw, _, hbd_cnt, _⟩ := hv.hcnt_valid
  have hnb := hv.hcnt_nb
  have hrt_s := extractRouterSeed_congr_bits P
    (fun _ => (effChunkBits_le_clmulChunkBits _ _).trans hv.cl_le_w)
    (fun hdt => ⟨(hv.hr.dt_charBits_lt_w hv.hrt_bd hdt).le, (hv.hr.branchBits_lt hv.hℓ_lt).le⟩)
    hs_rt
  let b := routerBucketAt P hv.h1ℓ w e.streamBase rtSeedBitOff n_clmul e.rs.keysBase hv.hsL s₀.mem k
  have hb_eq : routerBucketAt P hv.h1ℓ w e.streamBase rtSeedBitOff n_clmul e.rs.keysBase hv.hsL
      s.mem k = b := by simp only [routerBucketAt, b, hs_keys, hrt_s]
  have hb_lt : b < 2 ^ P.branchBits ℓ :=
    Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _)) (P.routerRound ℓ _ _).isLt
  have hb_off := (hcnt_bd b hb_lt).1
  unfold innerRouterCntStepProg
  dsimp only
  rw [hv.hw_rs]
  refine ((framedTriple_readPacked0 (s := s) (base := e.rs.keysBase) (k := e.rs.keyBits) hw_pos hk
    (hv.hw_rs ▸ hv.hkeys_fr)).call_eq (c₂ := routerRoundCostBound P ℓ n_clmul + 6)
    (Set.empty_subset _) ?_).mono (by omega) fun _ _ h => h
  · rw [hv.hrs_keyBits, hv.hrp, hshr_eq]
    refine (routerRoundProg_spec hv.hr hwf hv.hℓ_lt hv.hrt_bd _ hfit_z).2.call
      Set.subset_union_left fun r s₁ ⟨hr_eq, hfr₁, hwf₁, _, hst₁, _⟩ _ => ?_
    have hxor : readPacked e.rs.keysBase (P.idBits ℓ) w s.mem k &&& e.maskBranch ^^^ r = b := by
      rw [hv.hmb, Nat.and_two_pow_sub_one_eq_mod, hr_eq, ← hb_eq]
      rfl
    rw [hxor, hv.hcnt_sb, hw_cnt]
    clear hxor hb_eq
    refine readBitsAtGenProg_framedTriple_bind (c₂ := 4) hw_pos e.streamBase
      (e.cnt.cntBitOff + b * e.cnt.cntBits) e.cnt.cntBits hb_off (hfr₁.symm ▸ hv.hr.hfr_st) ?_
    rw [readBitsAt_congr hw_pos hb_off hst₁, hcnt b hb_lt]
    have hcur_lt : bucketLoadCard P hv.h1ℓ w e.streamBase rtSeedBitOff n_clmul e.rs.keysBase hv.hsL
        s₀.mem k b + 1 < 2 ^ e.cnt.cntBits := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt
      (((Finset.card_filter_le _ _).trans (Finset.card_range k).le).trans_lt hk)) hv.hcnt_len
    refine (writeBitsAtGenProg_framedTriple_unit hcbw hb_off hwf₁
      (hfr₁.symm ▸ hv.hr.hfr_st)).call (c₂ := 0) Set.subset_union_right fun _ s₂ ⟨_, hs2⟩ _ => ?_
    rw [hs2]
    refine FramedTriple.pure ⟨rfl, hfr₁, hwf₁.writeBitsAt hcbw _, fun j hj => ?_,
      fun off width hoff hob => ?_⟩
    · dsimp only [bucketLoadCard]
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hjb : j = b
      · subst hjb
        rw [ite_eq_left rfl, Finset.card_insert_of_notMem
          fun hm => absurd (Finset.mem_range.mp (Finset.mem_filter.mp hm).1) (Nat.lt_irrefl k)]
        exact readBitsAt_writeBitsAt_self _ _ _ _ _ hcur_lt
      · rw [ite_eq_right (Ne.symm hjb), readBitsAt_writeBitsAt_of_disjoint hw_pos (Or.symm
          ((lt_or_gt_of_ne hjb).imp
            (fun hj => (Nat.add_assoc _ _ _).le.trans
              (Nat.add_le_add_left (StrideOmega.mul_add_le_of_lt (s := e.cnt.cntBits) hj) _))
            (fun hj => (Nat.add_assoc _ _ _).le.trans
              (Nat.add_le_add_left (StrideOmega.mul_add_le_of_lt (s := e.cnt.cntBits) hj) _)))),
          readBitsAt_congr hw_pos (hcnt_bd j hj).1 hst₁]
        exact hcnt j hj
    · rw [readBitsAt_writeBitsAt_of_disjoint hw_pos (hob.elim (fun _ => Or.inr (by omega))
        (fun h => Or.inl ((Nat.add_assoc _ _ _).le.trans
          ((Nat.add_le_add_left (StrideOmega.mul_add_le_of_lt (hnb ▸ hb_lt)) _).trans h)))),
        readBitsAt_congr hw_pos hoff hst₁]
      exact hout off width hoff hob

private theorem innerRouterCntLoop_spec {P : TreeSchedule} {ℓ w totalBits rtSeedBitOff clmulBase
    scratchBase n_clmul : ℕ} {e : NodeSeedCheckEnv} {s₀ : Memory.State}
    (hv : InnerCntValid P ℓ w totalBits rtSeedBitOff clmulBase scratchBase n_clmul e s₀)
    (hwf₀ : Memory.WellFormed w s₀) (hzero : ∀ b < 2 ^ P.branchBits ℓ,
      readBitsAt e.streamBase (e.cnt.cntBitOff + b * e.cnt.cntBits) e.cnt.cntBits w s₀.mem = 0) :
    iterationSafe innerRouterCntStepProg InnerRouterCntStepPre w e e.rs.len 0 s₀ ∧
    Memory.FramedTriple w s₀ (innerRouterCntLoopProg ((e, 0), e.rs.len))
      (e.rs.len * (routerRoundCostBound P ℓ n_clmul + 8))
      (routerScratchSet w e.rp ∪ Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w))
      fun _ s' => s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' ∧
      InnerCntValid P ℓ w totalBits rtSeedBitOff clmulBase scratchBase n_clmul e s' ∧
      (∀ b < 2 ^ P.branchBits ℓ, readBitsAt e.streamBase (e.cnt.cntBitOff + b * e.cnt.cntBits)
        e.cnt.cntBits w s'.mem = bucketLoadCard P hv.h1ℓ w e.streamBase rtSeedBitOff n_clmul
        e.rs.keysBase hv.hsL s₀.mem e.rs.len b) ∧ ∀ off width, off < totalBits →
      cntDisjoint e.cnt off width → readBitsAt e.streamBase off width w s'.mem =
        readBitsAt e.streamBase off width w s₀.mem := by
  obtain ⟨_, hcl_r, _⟩ := routerScratch_disjoint_of_ready hv.hr hv.hℓ_lt
  have htr {s'} (hmod : Memory.Modifies (routerScratchSet w e.rp ∪
      Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) s₀ s') :=
    hv.transport hmod.1 fun a ha1 ha2 => hmod.mem_eq_of_not_mem (lt_of_lt_of_le ha2 hv.hr.hfr_cl)
      (Set.disjoint_right.mp (Set.disjoint_union_left.mpr ⟨hv.hrp ▸ hcl_r, hv.hdisj_st_cl⟩)
        ⟨ha1, ha2⟩)
  let inv (k cur : ℕ) (s : Memory.State) : Prop := cur = k ∧ s.frontier = s₀.frontier ∧
    Memory.WellFormed w s ∧ (∀ b < 2 ^ P.branchBits ℓ, readBitsAt e.streamBase (e.cnt.cntBitOff +
      b * e.cnt.cntBits) e.cnt.cntBits w s.mem = bucketLoadCard P hv.h1ℓ w e.streamBase
      rtSeedBitOff n_clmul e.rs.keysBase hv.hsL s₀.mem k b) ∧ (∀ off width, off < totalBits →
      cntDisjoint e.cnt off width → readBitsAt e.streamBase off width w s.mem =
      readBitsAt e.streamBase off width w s₀.mem)
  refine (Memory.FramedTriple.iterate inv ⟨rfl, rfl, hwf₀, fun b hb => (hzero b hb).trans
      (by simp only [bucketLoadCard, Finset.range_zero, Finset.filter_empty, Finset.card_empty]),
      fun _ _ _ _ => rfl⟩ (fun k hk cur s ⟨hcur, hfr, hwf, hcnt, hout⟩ hmod => by
      subst cur
      have hv_s := htr hmod
      have hs_k : readPacked e.rs.keysBase (P.idBits ℓ) w s.mem k =
          readPacked e.rs.keysBase (P.idBits ℓ) w s₀.mem k := by
        rw [← hv.hrs_keyBits]
        exact readPacked_congr hv.w_pos (fun a ha => hmod.mem_eq_of_not_mem
          (lt_of_lt_of_le ha.2 hv.hkeys_fr) (Set.disjoint_right.mp (Set.disjoint_union_left.mpr
            ⟨hv.hdisj_rt_rs.symm, hv.hdisj_st_rs.symm⟩) (by simpa only [RadixSortEnv.keysReg,
              RadixSortEnv.reg, hv.hw_rs, hv.hrs_keyBits] using Set.mem_Ico.mpr ha))) hk
      have hs_rt : ∀ pos, rtSeedBitOff ≤ pos → pos < rtSeedBitOff + P.routerSeedBits ℓ →
          readBitsAt e.streamBase pos 1 w s.mem = readBitsAt e.streamBase pos 1 w s₀.mem :=
        fun pos hp1 hp2 => hout pos 1 (by
          have := hv.hrt_bd
          omega) (hv.hdisj_rt_cnt.imp (fun h => by omega) (fun h => by omega))
      refine ⟨⟨P, ℓ, totalBits, rtSeedBitOff, clmulBase, scratchBase, n_clmul, hv_s, hk,
        fun b hb => by
          rw [hv.hcnt_sb, hcnt b hb]
          exact (Finset.card_filter_le _ _).trans (Finset.card_range k).le⟩,
        (innerRouterCntStep_ft hv_s hwf hk hs_k hs_rt hcnt hout).mono le_rfl
          fun _ _ ⟨hc, hf, hw, hcn, ho⟩ => ⟨hc, hf.trans hfr, hw, hcn, ho⟩⟩)
    fun _ s ⟨_, hfr, hwf, hcnt, hout⟩ hmod => ⟨hfr, hwf, htr hmod, hcnt, hout⟩).imp
    (fun h => h) fun h => h.mono (Nat.mul_comm _ _).le fun _ _ h => h

private def CheckInnerBucketsPre (w : ℕ) (e : NodeSeedCheckEnv) (s : Memory.State) : Prop :=
  ∃ P ℓ totalBits rtSeedBitOff clmulBase scratchBase n_clmul,
    InnerCntValid P ℓ w totalBits rtSeedBitOff clmulBase scratchBase n_clmul e s

private abbrev CheckInnerPost (P : TreeSchedule) {ℓ : ℕ} (h1 : 1 ≤ ℓ)
    (hsL : P.branchBits ℓ ≤ P.idBits ℓ) (w totalBits rtSeedBitOff clmulBase scratchBase n_clmul : ℕ)
    (e : NodeSeedCheckEnv) (s₀ : Memory.State) (ok : ℕ) (s' : Memory.State) : Prop :=
  s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' ∧
  SeedEvalReady P w totalBits e.streamBase clmulBase scratchBase n_clmul s' ∧
  (ok = 0 ∨ ok = 1) ∧ (ok = 1 ↔ ∀ b < 2 ^ P.branchBits ℓ,
    e.nLowNext ≤ bucketLoadCard P h1 w e.streamBase rtSeedBitOff n_clmul e.rs.keysBase hsL s₀.mem
      e.rs.len b ∧ bucketLoadCard P h1 w e.streamBase rtSeedBitOff n_clmul e.rs.keysBase hsL s₀.mem
      e.rs.len b ≤ e.nHighNext) ∧ ∀ off width, off < totalBits → cntDisjoint e.cnt off width →
    readBitsAt e.streamBase off width w s'.mem = readBitsAt e.streamBase off width w s₀.mem

private theorem checkInnerBuckets_ft {P : TreeSchedule} {ℓ w totalBits rtSeedBitOff clmulBase
    scratchBase n_clmul : ℕ} {e : NodeSeedCheckEnv} {s₀ : Memory.State}
    (hv : InnerCntValid P ℓ w totalBits rtSeedBitOff clmulBase scratchBase n_clmul e s₀)
    (hwf₀ : Memory.WellFormed w s₀) :
    (ZeroBucketLoopPre w ((e.cnt, 0), e.cnt.numBuckets) s₀ ∧ ∃ s₁,
      s₁ = (Memory.spec 0).clientState s₀ (zeroBucketLoopProg ((e.cnt, 0), e.cnt.numBuckets)) ∧
      iterationSafe innerRouterCntStepProg InnerRouterCntStepPre w e e.rs.len 0 s₁ ∧ ∃ s₂,
      s₂ = (Memory.spec 0).clientState s₁ (innerRouterCntLoopProg ((e, 0), e.rs.len)) ∧
      CheckBucketLoopPre w ((⟨e.cnt, e.nLowNext, e.nHighNext⟩, (0, 1)), e.cnt.numBuckets) s₂) ∧
    Memory.FramedTriple w s₀ (checkInnerBucketsProg e)
      (6 * 2 ^ P.branchBits ℓ + e.rs.len * (routerRoundCostBound P ℓ n_clmul + 8))
      (routerScratchSet w e.rp ∪ Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w))
      (CheckInnerPost P hv.h1ℓ hv.hsL w totalBits rtSeedBitOff clmulBase scratchBase n_clmul
        e s₀) := by
  have hz := zeroBucketLoop_spec hv.hcnt_valid hwf₀
  obtain ⟨_, s₁, _, hs1_eq, hz_eq_ft, hmod_z, hfr₁, hwf₁, hzero₁, hout₁⟩ := hz.2.exists_eq
  have hv₁ := hv.transport hfr₁.ge fun a ha1 ha2 => (hv.hcnt_sb ▸ hmod_z).mem_eq_of_not_mem
    (lt_of_lt_of_le ha2 hv.hr.hfr_cl) (Set.disjoint_right.mp hv.hdisj_st_cl ⟨ha1, ha2⟩)
  have hs1_keys : ∀ i < e.rs.len, readPacked e.rs.keysBase (P.idBits ℓ) w s₁.mem i =
      readPacked e.rs.keysBase (P.idBits ℓ) w s₀.mem i := fun i hi => by
    rw [← hv.hrs_keyBits]
    exact readPacked_congr hv.w_pos (fun a ha => (hv.hcnt_sb ▸ hmod_z).mem_eq_of_not_mem
      (lt_of_lt_of_le ha.2 hv.hkeys_fr) (Set.disjoint_left.mp hv.hdisj_st_rs (by
        simpa only [RadixSortEnv.keysReg, RadixSortEnv.reg, hv.hw_rs, hv.hrs_keyBits]
          using Set.mem_Ico.mpr ha))) hi
  have hrt_eq := extractRouterSeed_congr_bits P (seedBitOff := rtSeedBitOff)
    (fun _ => (effChunkBits_le_clmulChunkBits _ _).trans hv.cl_le_w)
    (fun hdt => ⟨(hv.hr.dt_charBits_lt_w hv.hrt_bd hdt).le, (hv.hr.branchBits_lt hv.hℓ_lt).le⟩)
    fun pos hp1 hp2 => hv.hcnt_sb ▸ hout₁ pos 1 (hv.hdisj_rt_cnt.imp (fun h => by omega)
      (fun h => by omega))
  have hbkt_eq : ∀ i ∈ Finset.range e.rs.len, routerBucketAt P hv.h1ℓ w e.streamBase rtSeedBitOff
      n_clmul e.rs.keysBase hv.hsL s₁.mem i = routerBucketAt P hv.h1ℓ w e.streamBase rtSeedBitOff
      n_clmul e.rs.keysBase hv.hsL s₀.mem i :=
    fun i hi => by simp only [routerBucketAt, hs1_keys i (Finset.mem_range.mp hi), hrt_eq]
  have hc := innerRouterCntLoop_spec hv₁ hwf₁ fun b hb =>
    hv.hcnt_sb ▸ hzero₁ b (hv.hcnt_nb.symm ▸ hb)
  obtain ⟨_, s₂, _, hs2_eq, hc_eq_ft, _, hfr₂, hwf₂, hv₂, hcnt₂, hout₂⟩ := hc.2.exists_eq
  obtain ⟨hb_s, hb_ft⟩ := checkBucketRangeLoop_spec (r := ⟨e.cnt, e.nLowNext, e.nHighNext⟩)
    hv₂.hcnt_valid
  refine ⟨⟨hz.1, s₁, hs1_eq.symm, hc.1, s₂, hs2_eq.symm, hb_s⟩, ?_⟩
  have hcb_ft : Memory.FramedTriple w s₂ (checkBucketRangeLoopProg
      ((⟨e.cnt, e.nLowNext, e.nHighNext⟩, (0, 1)), e.cnt.numBuckets) >>= fun res => pure res.2)
      (2 * e.cnt.numBuckets) ∅ (CheckInnerPost P hv.h1ℓ hv.hsL w totalBits rtSeedBitOff
        clmulBase scratchBase n_clmul e s₀) := by
    refine hb_ft.call (c₂ := 0) Set.Subset.rfl ?_
    intro res s₃ ⟨hs3, h01, hiff⟩ _
    rw [hs3]
    refine FramedTriple.pure ⟨hfr₂.trans hfr₁, hwf₂, hv₂.hr, h01, ?_, fun off width hoff hob =>
      (hout₂ off width hoff hob).trans (hv.hcnt_sb ▸ hout₁ off width hob)⟩
    rw [hiff, hv.hcnt_sb, hv.hcnt_nb]
    exact forall₂_congr fun b hb => by
      rw [hcnt₂ b hb]
      dsimp only [bucketLoadCard]
      rw [Finset.filter_congr fun i hi => iff_of_eq (congrArg (· = b) (hbkt_eq i hi))]
  unfold checkInnerBucketsProg
  refine (hz_eq_ft.call_eq (hv.hcnt_sb ▸ Set.subset_union_right)
    (hc_eq_ft.call_eq Set.Subset.rfl (hcb_ft.frame_mono (Set.empty_subset _)))).mono
    (Nat.le_of_eq (by
      rw [hv.hcnt_nb]
      ring)) fun _ _ h => h

private theorem realizes_checkInnerBuckets : Realizes .exact checkInnerBucketsProg
    (WordEncoding.encode (α := NodeSeedCheckEnv)) (WordEncoding.encode (α := ℕ))
    CheckInnerBucketsPre (fun _ _ => 0) := by
  unfold checkInnerBucketsProg
  realize [realizes_zeroBucketLoop, realizes_innerRouterCntLoop, realizes_checkBucketRangeLoop]
  all_goals
    obtain ⟨P, ℓ, totalBits, rtSeedBitOff, clmulBase, scratchBase, n_clmul, hv⟩ := h
    obtain ⟨⟨hz, s₁, hs1, hc, s₂, hs2, hb⟩, _⟩ := checkInnerBuckets_ft hv hmem
    first
    | exact Nat.one_lt_two_pow hv.w_pos.ne'
    | exact hz
    | exact hs1 ▸ hc
    | exact (hs1 ▸ hs2) ▸ hb

private theorem card_filter_sorted_eq_bucketLoad (P : TreeSchedule) {m : ℕ}
    (θ : P.RouterSeed (m + 1)) {len : ℕ} (ids : List ℕ) (hlen : ids.length = len)
    (hnd : ids.Nodup) (hlt_id : ∀ v ∈ ids, v < 2 ^ P.idBits (m + 1))
    (hsL : P.branchBits (m + 1) ≤ P.idBits (m + 1)) (S_fin : Finset (Fin (2 ^ P.idBits (m + 1))))
    (hmem_iff : ∀ u : Fin (2 ^ P.idBits (m + 1)), u ∈ S_fin ↔ u.val ∈ ids)
    (b : Fin (2 ^ P.branchBits (m + 1))) :
    let S_dom := S_fin.map (FeistelPerm.bitDomainEquiv hsL).toEmbedding
    #(Finset.range len |>.filter fun i => ∃ hi : i < len,
      let v := ids[i]'(hi.trans_eq hlen.symm)
      let z : Fin (P.routerRightUniv (m + 1)) := ⟨v / 2 ^ P.branchBits (m + 1),
        Nat.div_lt_of_lt_mul (by
          change v < 2 ^ P.branchBits (m + 1) * 2 ^ (P.idBits (m + 1) - P.branchBits (m + 1))
          rw [← Nat.pow_add, Nat.add_sub_of_le hsL]
          exact hlt_id _ (List.getElem_mem _))⟩
      (v % 2 ^ P.branchBits (m + 1) ^^^ (P.routerRound (m + 1) θ z).val) = b.val) =
      FeistelPerm.bucketLoad (P.routerRound (m + 1) θ) S_dom b := by
  intro S_dom
  dsimp only [FeistelPerm.bucketLoad]
  have hmul : 2 ^ P.branchBits (m + 1) * 2 ^ (P.idBits (m + 1) - P.branchBits (m + 1)) =
      2 ^ P.idBits (m + 1) := by rw [← Nat.pow_add, Nat.add_sub_of_le hsL]
  have hfh (x : Fin (2 ^ P.branchBits (m + 1)) × Fin (P.routerRightUniv (m + 1))) :
      (FeistelPerm.feistelHead (P.routerRound (m + 1) θ) x).val =
        x.1.val ^^^ (P.routerRound (m + 1) θ x.2).val :=
    FeistelPerm.val_feistelHead (P.routerRound (m + 1) θ) x
  refine Finset.card_bij (fun i hi => FeistelPerm.bitDomainEquiv hsL
      ⟨ids[i]'(Finset.mem_range.mp (Finset.mem_filter.mp hi).1 |>.trans_eq hlen.symm),
        hlt_id _ (List.getElem_mem _)⟩) ?_ ?_ ?_
  · intro i hi
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_map.mpr ⟨_, (hmem_iff _).mpr (List.getElem_mem _), rfl⟩, Fin.ext ?_⟩
    obtain ⟨_, hbi⟩ := (Finset.mem_filter.mp hi).2
    refine (hfh (FeistelPerm.bitDomainEquiv hsL _)).trans ?_
    dsimp only [FeistelPerm.bitDomainEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
    rw [FeistelPerm.val_mixedDomainEquiv_fst]
    exact Eq.trans (congrArg (fun z => _ ^^^ (P.routerRound (m + 1) θ z).val)
      (Fin.ext (FeistelPerm.val_mixedDomainEquiv_snd _ _ _))) hbi
  · intro i₁ hi₁ i₂ hi₂ heq
    exact Fin.val_eq_of_eq (List.nodup_iff_injective_getElem.mp hnd
      (a₁ := ⟨i₁, (Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1).trans_eq hlen.symm⟩)
      (a₂ := ⟨i₂, (Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1).trans_eq hlen.symm⟩)
      (congrArg (fun p => p.val) ((FeistelPerm.bitDomainEquiv hsL).injective heq)))
  · intro p hp
    obtain ⟨hp_dom, hp_eq⟩ := Finset.mem_filter.mp hp
    obtain ⟨u, huS, rfl⟩ := Finset.mem_map.mp hp_dom
    obtain ⟨i, hi_len, hget⟩ := List.mem_iff_getElem.mp ((hmem_iff u).mp huS)
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hi_len.trans_eq hlen),
      ⟨hi_len.trans_eq hlen, ?_⟩⟩, congrArg (FeistelPerm.bitDomainEquiv hsL) (Fin.ext hget)⟩
    have hv := (hfh (FeistelPerm.bitDomainEquiv hsL u)).symm.trans (congrArg Fin.val hp_eq)
    have h1 : (FeistelPerm.bitDomainEquiv hsL u).1.val =
        ids[i]'hi_len % 2 ^ P.branchBits (m + 1) := by
      dsimp only [FeistelPerm.bitDomainEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
      rw [FeistelPerm.val_mixedDomainEquiv_fst, finCongr_apply, Fin.val_cast, ← hget]
      rfl
    have h2 : (FeistelPerm.bitDomainEquiv hsL u).2 = ⟨ids[i]'hi_len / 2 ^ P.branchBits (m + 1),
        Nat.div_lt_of_lt_mul (hmul ▸ hlt_id _ (List.getElem_mem _))⟩ := by
      refine Fin.ext ?_
      dsimp only [FeistelPerm.bitDomainEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
      rw [FeistelPerm.val_mixedDomainEquiv_snd, finCongr_apply, Fin.val_cast, ← hget]
      rfl
    rw [h1, h2] at hv
    exact hv

private theorem checkNodeSeed_dup_iff {P : TreeSchedule} {m len : ℕ}
    {idS : FeistelPerm.IdCompressorSeed (P.idBits (m + 1)) (P.idCompRightUniv (m + 1))}
    {items : Fin len → P.PrimId (m + 1)} (hinj : Function.Injective items) {xs out : List (ℕ × ℕ)}
    (hxs : xs.map Prod.fst = (List.range len).map fun i => if hi : i < len then
      (FeistelPerm.idCompressorHead (P.idBits (m + 1)) (P.idCompRightUniv (m + 1))
        idS (items ⟨i, hi⟩)).val else 0)
    (hperm : out.Perm xs) (hpw : out.Pairwise (fun a b => a.1 ≤ b.1)) {dup : ℕ}
    (hd_iff : (out.map Prod.fst).Pairwise (· ≤ ·) → (dup = 0 ↔ (out.map Prod.fst).Nodup)) :
    dup = 0 ↔ Set.InjOn (FeistelPerm.idCompressorHead (P.idBits (m + 1))
      (P.idCompRightUniv (m + 1)) idS) (Finset.univ.image items : Set (P.PrimId (m + 1))) := by
  let lhs := (List.range len).map fun i => if hi : i < len then
    (FeistelPerm.idCompressorHead (P.idBits (m + 1)) (P.idCompRightUniv (m + 1))
      idS (items ⟨i, hi⟩)).val else 0
  have hnd_inj : (xs.map Prod.fst).Nodup ↔ Function.Injective fun i : Fin lhs.length => lhs[i] := by
    rw [hxs]
    exact List.nodup_iff_injective_getElem
  refine (hd_iff (hpw.map Prod.fst fun _ _ h => h)).trans
    (((hperm.map Prod.fst).nodup_iff.trans hnd_inj).trans ?_)
  have hlen_lhs : lhs.length = len := by simp only [lhs, List.length_map, List.length_range]
  constructor
  · intro hnd x hx y hy hxy
    obtain ⟨ix, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨iy, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have hix : ix.val < lhs.length := by
      simp only [lhs, List.length_map, List.length_range, ix.isLt]
    have hiy : iy.val < lhs.length := by
      simp only [lhs, List.length_map, List.length_range, iy.isLt]
    have heq := @hnd ⟨ix.val, hix⟩ ⟨iy.val, hiy⟩ (by
      dsimp only [lhs]
      simp only [Fin.getElem_fin, List.getElem_map, List.getElem_range, dite_eq_left ix.isLt,
        dite_eq_left iy.isLt]
      exact congrArg Fin.val hxy)
    exact congrArg items (Fin.ext (Fin.mk.inj heq))
  · intro hinj_s ⟨a, ha⟩ ⟨b, hb⟩ hab
    have ha' : a < len := hlen_lhs ▸ ha
    have hb' : b < len := hlen_lhs ▸ hb
    dsimp only [lhs] at hab
    simp only [Fin.getElem_fin, List.getElem_map, List.getElem_range, dite_eq_left ha',
      dite_eq_left hb'] at hab
    exact Fin.ext (congrArg (Fin.val : Fin len → ℕ)
      (hinj (hinj_s (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (Fin.ext hab))))

/-! ## Section 4: Top-Level `realizes_checkNodeSeed`, `checkNodeSeed_spec`, and Witness -/

private abbrev rsPairs (e : NodeSeedCheckEnv) (w : ℕ) (m : ℕ → ℕ) : List (ℕ × ℕ) :=
  extractPairs e.rs.keysBase e.rs.valsBase e.rs.keyBits e.rs.valBits w e.rs.len m

private abbrev CheckPrepPost (P : TreeSchedule) (ℓ w totalBits nodeBitOff clmulBase
    scratchBase n_clmul : ℕ) (e : NodeSeedCheckEnv) (s₀ : Memory.State) (dup : ℕ)
    (s₂ : Memory.State) : Prop := s₂.frontier = s₀.frontier ∧ Memory.WellFormed w s₂ ∧
  NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s₂ ∧
  Fits w (4 * e.rs.radBits) ∧ (∀ a, e.streamBase ≤ a →
    a < e.streamBase + packedWords totalBits 1 w → s₂.mem a = s₀.mem a) ∧ ∃ s₁,
  s₁ = (Memory.spec 0).clientState s₀ (fillIdArrLoopProg ((e, 0), e.rs.len)) ∧
  RadixSortValid w e.rs s₁ ∧ KeyArrayValid w ⟨e.rs.keysBase, e.rs.len, e.rs.keyBits, e.rs.w⟩
    ((Memory.spec 0).clientState s₁ (radixSortEvenProg e.rs 2)) ∧
  (ℓ < P.depth → CheckInnerBucketsPre w e s₂) ∧ (dup = 0 ∨ dup = 1) ∧
  (rsPairs e w s₂.mem).Perm (rsPairs e w s₁.mem) ∧ (rsPairs e w s₂.mem).Pairwise (·.1 ≤ ·.1) ∧
  (((rsPairs e w s₂.mem).map Prod.fst).Pairwise (· ≤ ·) → (dup = 0 ↔
    ((rsPairs e w s₂.mem).map Prod.fst).Nodup)) ∧
  (∀ i < e.rs.len, readPacked e.rs.keysBase (P.idBits ℓ) w s₁.mem i = fillIdAt P ℓ w
    e.streamBase nodeBitOff n_clmul e.itemsBitOff e.itemStride e.xRRelOff e.xRBits s₀.mem i)

private theorem checkNodeSeed_prep {P : TreeSchedule} {ℓ w totalBits nodeBitOff clmulBase
    scratchBase n_clmul : ℕ} {e : NodeSeedCheckEnv} {s₀ : Memory.State}
    (hv : NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s₀)
    (hwf₀ : Memory.WellFormed w s₀) :
    iterationSafe fillIdArrStepProg FillIdArrStepPre w e e.rs.len 0 s₀ ∧
    Memory.FramedTriple w s₀ (do
        let _ ← fillIdArrLoopProg ((e, 0), e.rs.len)
        radixSortEvenProg e.rs 2
        hasAdjDupProg ⟨e.rs.keysBase, e.rs.len, e.rs.keyBits, e.rs.w⟩)
      (e.rs.len * (idCompressorCostBound P ℓ n_clmul + 114) +
        4 * e.rs.cntWords + 24 * 2 ^ e.rs.radBits) ((triScratchSet w e.tp ∪ e.rs.keysReg) ∪
        e.rs.workReg) (CheckPrepPost P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul
        e s₀) := by
  obtain ⟨hf_s, hf_ft⟩ := fillIdArrLoop_spec hv hwf₀
  obtain ⟨_, s₁, _, hs1_eq, hf_eq_ft, hmod_f, hfr₁, hwf₁, hv₁, hf_ids⟩ := hf_ft.exists_eq
  have hcov : e.rs.keyBits ≤ 2 * 2 * e.rs.radBits := Nat.mul_assoc 2 2 _ ▸ hv₁.hrs_cov
  have hsort := radixSortEvenProg_framedTriple hwf₁ hv₁.hrad (hp := 2) hcov
  obtain ⟨_, s₂, _, hs2_eq, hs_eq_ft, hmod_s, ⟨hfr₂, hwf₂⟩, _, hs_perm, hs_pw⟩ := hsort.exists_eq
  have hv₂ := hv₁.transport_of_modifies hmod_s hv.hdisj_cl_rs hv.hdisj_st_rs
  have hka₂ : KeyArrayValid w ⟨e.rs.keysBase, e.rs.len, e.rs.keyBits, e.rs.w⟩ s₂ :=
    ⟨hv₂.hrad.w_eq, hv₂.w_pos, hv₂.hrad.keyBits_le, hv₂.fit_len, hv₂.hrad.bounds.1⟩
  obtain ⟨hS_st, _⟩ := triKeys_disjoint_of_valid hv
  have hs2_st : ∀ a, e.streamBase ≤ a → a < e.streamBase + packedWords totalBits 1 w →
      s₂.mem a = s₀.mem a := fun a ha1 ha2 => (hmod_s.mem_eq_of_not_mem (hfr₁.symm ▸
    lt_of_lt_of_le ha2 hv.hr.hfr_st) (Set.disjoint_right.mp hv.hdisj_st_rs ⟨ha1, ha2⟩)).trans
    (hmod_f.mem_eq_of_not_mem (lt_of_lt_of_le ha2 hv.hr.hfr_st)
      (Set.disjoint_right.mp hS_st ⟨ha1, ha2⟩))
  refine ⟨hf_s, (hf_eq_ft.call_eq Set.subset_union_left (hs_eq_ft.call_eq Set.subset_union_right
    (((hasAdjDupProg_framedTriple hka₂).mono le_rfl fun dup s₃ ⟨hs3, hdup_le, _, hdup_iff⟩ =>
      hs3 ▸ ⟨hfr₂.trans hfr₁, hwf₂, hv₂, hv.fits_four_mul_radBits hwf₀, hs2_st, s₁, hs1_eq.symm,
        hv₁.hrad, hs2_eq.symm ▸ hka₂, fun hlt => ⟨P, ℓ, totalBits, _, clmulBase, scratchBase,
          n_clmul, hv₂.toInnerCntValid hlt⟩, by omega, hs_perm, hs_pw,
        by simpa only [extractPairs, List.map_map, Function.comp_def] using hdup_iff,
        hf_ids⟩).frame_mono (Set.empty_subset _)))).mono (Nat.le_of_eq (by ring))
    fun _ _ h => h⟩

/-- Parameter-free `Realizes .exact` (`work = 0`) certificate for `checkNodeSeedGenProg`. -/
theorem realizes_checkNodeSeed : Realizes .exact checkNodeSeedGenProg
    (WordEncoding.encode (α := NodeSeedCheckEnv)) (WordEncoding.encode (α := ℕ))
    CheckNodeSeedPre (fun _ _ => 0) := by
  unfold checkNodeSeedGenProg
  realize [realizes_fillIdArrLoop, realizes_radixSortEvenProg,
    realizes_hasAdjDupProg, realizes_checkInnerBuckets]
  all_goals
    obtain ⟨P, ℓ, totalBits, nodeBitOff, clmulBase, scratchBase, n_clmul, hv⟩ := h
    obtain ⟨hf_s, hft_pre⟩ := checkNodeSeed_prep hv hmem
    obtain ⟨_, s₂, _, hs2_eq, _, _, _, _, hv₂, hrad_fit, _, s₁, hs1_eq, hrad₁, hka₂, hcb_imp,
      _⟩ := hft_pre.exists_eq
    have h2_lt : 2 < 2 ^ w := (by decide : 2 < 2 ^ 3).trans_le (Nat.pow_le_pow_right two_pos (by
      have := clmulChunkBits_pos n_clmul
      have := hv.hr.h2bTri_lt
      omega))
    first
    | exact Nat.one_lt_two_pow hv.w_pos.ne'
    | exact h2_lt
    | exact hf_s
    | exact hs1_eq ▸ hrad₁
    | exact hrad_fit
    | exact hs1_eq ▸ hka₂
    | (have hlt : ℓ < P.depth := by
         by_contra hge
         rw [hv.hisInner, ite_eq_right hge] at *
         omega
       rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind] at hs2_eq
       exact hs2_eq ▸ hcb_imp hlt)

private theorem checkNodeSeed_good_inner {P : TreeSchedule} {m w totalBits nodeBitOff clmulBase
    scratchBase n_clmul : ℕ} {e : NodeSeedCheckEnv} {s₀ s₂ : Memory.State}
    (hv : NodeSeedCheckValid P (m + 1) w totalBits nodeBitOff clmulBase scratchBase n_clmul e s₀)
    (hlt : m + 1 < P.depth) (items : Fin e.rs.len → P.PrimId (m + 1))
    (hs2_st : ∀ a, e.streamBase ≤ a → a < e.streamBase + packedWords totalBits 1 w →
      s₂.mem a = s₀.mem a) (hxs : (rsPairs e w ((Memory.spec 0).clientState s₀
        (fillIdArrLoopProg ((e, 0), e.rs.len))).mem).map Prod.fst = (List.range e.rs.len).map
      fun i => if hi : i < e.rs.len then (FeistelPerm.idCompressorHead (P.idBits (m + 1))
        (P.idCompRightUniv (m + 1)) (extractIdSeed P (m + 1) e.streamBase nodeBitOff n_clmul w
          s₀.mem) (items ⟨i, hi⟩)).val else 0) (hperm : (rsPairs e w s₂.mem).Perm (rsPairs e w
      ((Memory.spec 0).clientState s₀ (fillIdArrLoopProg ((e, 0), e.rs.len))).mem))
    (hinj_ok : Set.InjOn (FeistelPerm.idCompressorHead (P.idBits (m + 1))
      (P.idCompRightUniv (m + 1)) (extractIdSeed P (m + 1) e.streamBase nodeBitOff n_clmul w
        s₀.mem)) (Finset.univ.image items : Set (P.PrimId (m + 1))))
    (hs2_nd : ((rsPairs e w s₂.mem).map Prod.fst).Nodup)
    (hsL : P.branchBits (m + 1) ≤ P.idBits (m + 1)) :
    let rtOff := nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits (m + 1))
      (P.idCompRightUniv (m + 1))
    P.IsGoodNodeSeed (m + 1) (extractNodeSeed P (m + 1) e.streamBase nodeBitOff n_clmul w s₀.mem)
        (Finset.univ.image items) ↔ ∀ b < 2 ^ P.branchBits (m + 1), e.nLowNext ≤ bucketLoadCard P
      hv.h1ℓ w e.streamBase rtOff n_clmul e.rs.keysBase hsL s₂.mem e.rs.len b ∧ bucketLoadCard P
      hv.h1ℓ w e.streamBase rtOff n_clmul e.rs.keysBase hsL s₂.mem e.rs.len b ≤ e.nHighNext := by
  intro rtOff
  let idS := extractIdSeed P (m + 1) e.streamBase nodeBitOff n_clmul w s₀.mem
  let rtS := extractRouterSeed P (m + 1) e.streamBase rtOff n_clmul w s₀.mem
  have hrt_eq := extractRouterSeed_congr P (seedBitOff := rtOff) (n_clmul := n_clmul) hv.w_pos
    (hv.rt_bd hlt) hs2_st
  rw [show extractNodeSeed P (m + 1) e.streamBase nodeBitOff n_clmul w s₀.mem = .inner hlt idS rtS
    from dite_eq_left hlt]
  have hmem_s : ∀ u : Fin (2 ^ P.idBits (m + 1)), u ∈ (Finset.univ.image items).image
      (FeistelPerm.idCompressorHead (P.idBits (m + 1)) (P.idCompRightUniv (m + 1)) idS) ↔
      u.val ∈ (rsPairs e w s₂.mem).map Prod.fst := fun u => by
    rw [(hperm.map Prod.fst).mem_iff, hxs]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_map, List.mem_range]
    exact ⟨fun ⟨_, ⟨i, rfl⟩, hu⟩ => ⟨i.val, i.isLt, by rw [dite_eq_left i.isLt, hu]⟩,
      fun ⟨i, hi, hu⟩ => ⟨items ⟨i, hi⟩, ⟨⟨i, hi⟩, rfl⟩, Fin.ext (by rwa [dite_eq_left hi] at hu)⟩⟩
  have hlt_id : ∀ v ∈ (rsPairs e w s₂.mem).map Prod.fst, v < 2 ^ P.idBits (m + 1) := fun v hm => by
    obtain ⟨_, hp, rfl⟩ := List.mem_map.mp hm
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    rw [hv.hrs_keyBits]
    exact readPacked_lt _ _ _ _ _
  have hbucket (b : Fin (2 ^ P.branchBits (m + 1))) :
      bucketLoadCard P hv.h1ℓ w e.streamBase rtOff n_clmul e.rs.keysBase hsL
        s₂.mem e.rs.len b.val =
      FeistelPerm.bucketLoad (P.routerRound (m + 1) rtS) (((Finset.univ.image items).image
        (FeistelPerm.idCompressorHead (P.idBits (m + 1)) (P.idCompRightUniv (m + 1)) idS)).map
        (FeistelPerm.bitDomainEquiv hsL).toEmbedding) b := by
    refine Eq.trans ?_ (card_filter_sorted_eq_bucketLoad P rtS (len := e.rs.len)
      ((rsPairs e w s₂.mem).map Prod.fst)
      (by simp only [rsPairs, extractPairs, List.length_map, List.length_range])
      hs2_nd hlt_id hsL _ hmem_s b)
    refine congrArg Finset.card ?_
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff, routerBucketAt, rsPairs,
      extractPairs, List.getElem_map, List.getElem_range, ← hv.hrs_keyBits]
    rw [hrt_eq]
    exact fun hi => ⟨fun h => ⟨hi, h⟩, fun ⟨_, h⟩ => h⟩
  refine ⟨fun ⟨_, hload⟩ b hb => ?_, fun hload => ⟨hinj_ok, fun b => ?_⟩⟩
  · have h1 := hload ⟨b, hb⟩
    rw [← hv.hnl hlt, ← hv.hnh hlt] at h1
    exact ⟨h1.1.trans_eq (hbucket ⟨b, hb⟩).symm, (Nat.le_of_eq (hbucket ⟨b, hb⟩)).trans h1.2⟩
  · have h1 := hload b.val b.isLt
    rw [hv.hnl hlt, hv.hnh hlt] at h1
    exact ⟨h1.1.trans_eq (hbucket b), (Nat.le_of_eq (hbucket b).symm).trans h1.2⟩

private theorem isGood_leaf_iff {P : TreeSchedule} {m w streamBase nodeBitOff n_clmul : ℕ}
    {mem : ℕ → ℕ} (hn : ¬m + 1 < P.depth) (S_prim : Finset (P.PrimId (m + 1))) :
    P.IsGoodNodeSeed (m + 1) (extractNodeSeed P (m + 1) streamBase nodeBitOff n_clmul w mem)
        S_prim ↔ Set.InjOn (FeistelPerm.idCompressorHead (P.idBits (m + 1))
      (P.idCompRightUniv (m + 1)) (extractIdSeed P (m + 1) streamBase nodeBitOff n_clmul w mem))
      (S_prim : Set (P.PrimId (m + 1))) := by
  dsimp only [extractNodeSeed]
  rw [dite_eq_right hn]
  rfl

private theorem not_isGood_of_not_inj {P : TreeSchedule} {m w streamBase nodeBitOff n_clmul : ℕ}
    {mem : ℕ → ℕ} (S_prim : Finset (P.PrimId (m + 1)))
    (hni : ¬ Set.InjOn (FeistelPerm.idCompressorHead (P.idBits (m + 1)) (P.idCompRightUniv (m + 1))
      (extractIdSeed P (m + 1) streamBase nodeBitOff n_clmul w mem))
      (S_prim : Set (P.PrimId (m + 1)))) :
    ¬ P.IsGoodNodeSeed (m + 1) (extractNodeSeed P (m + 1) streamBase nodeBitOff n_clmul w mem)
        S_prim := by
  by_cases hlt : m + 1 < P.depth
  · dsimp only [extractNodeSeed]
    rw [dite_eq_left hlt]
    exact fun hg => hni hg.1
  · rwa [isGood_leaf_iff hlt]

private theorem fillId_xs_eq {P : TreeSchedule}
    {m w totalBits nodeBitOff clmulBase scratchBase n_clmul : ℕ} {e : NodeSeedCheckEnv}
    {s₀ s₁ : Memory.State}
    (hv : NodeSeedCheckValid P (m + 1) w totalBits nodeBitOff clmulBase scratchBase n_clmul e s₀)
    (items : Fin e.rs.len → P.PrimId (m + 1)) (hitems_rep : ∀ i : Fin e.rs.len,
      readBitsAt e.streamBase (e.itemsBitOff + i.val * e.itemStride) (P.idBits (m + 1)) w s₀.mem =
        (items i).1.val ∧ readBitsAt e.streamBase (e.itemsBitOff + i.val * e.itemStride +
        e.xRRelOff) e.xRBits w s₀.mem = (items i).2.val)
    (hf_ids : ∀ i < e.rs.len, readPacked e.rs.keysBase (P.idBits (m + 1)) w s₁.mem i =
      fillIdAt P (m + 1) w e.streamBase nodeBitOff n_clmul e.itemsBitOff e.itemStride e.xRRelOff
        e.xRBits s₀.mem i) :
    (extractPairs e.rs.keysBase e.rs.valsBase e.rs.keyBits e.rs.valBits w e.rs.len s₁.mem).map
        Prod.fst = (List.range e.rs.len).map fun i => if hi : i < e.rs.len then
      (FeistelPerm.idCompressorHead (P.idBits (m + 1)) (P.idCompRightUniv (m + 1))
        (extractIdSeed P (m + 1) e.streamBase nodeBitOff n_clmul w s₀.mem) (items ⟨i, hi⟩)).val
      else 0 := by
  simp only [extractPairs, List.map_map, Function.comp_def]
  refine List.map_congr_left fun i hi => ?_
  have hi_lt : i < e.rs.len := List.mem_range.mp hi
  rw [hv.hrs_keyBits, hf_ids i hi_lt, dite_eq_left hi_lt]
  dsimp only [fillIdAt]
  rw [dite_eq_left (hv.hitems_xR i hi_lt)]
  exact congrArg (fun p => (FeistelPerm.idCompressorHead _ _ _ p).val)
    (Prod.ext (Fin.ext (hitems_rep ⟨i, hi_lt⟩).1) (Fin.ext (hitems_rep ⟨i, hi_lt⟩).2))

/-- Full functional, cost, safety, and frame specification of `checkNodeSeedGenProg` at every
level `1 ≤ m + 1 ≤ depth`. -/
theorem checkNodeSeed_spec {P : TreeSchedule} {m w totalBits nodeBitOff clmulBase scratchBase
    n_clmul : ℕ} {e : NodeSeedCheckEnv} {s₀ : Memory.State}
    (hv : NodeSeedCheckValid P (m + 1) w totalBits nodeBitOff clmulBase scratchBase n_clmul e s₀)
    (hwf₀ : Memory.WellFormed w s₀)
    (items : Fin e.rs.len → P.PrimId (m + 1)) (hinj : Function.Injective items)
    (hitems_rep : ∀ i : Fin e.rs.len,
      readBitsAt e.streamBase (e.itemsBitOff + i.val * e.itemStride)
        (P.idBits (m + 1)) w s₀.mem = (items i).1.val ∧
      readBitsAt e.streamBase (e.itemsBitOff + i.val * e.itemStride + e.xRRelOff)
        e.xRBits w s₀.mem = (items i).2.val) :
    let S : Set ℕ := triScratchSet w e.tp ∪ e.rs.workReg ∪ if m + 1 < P.depth then
      routerScratchSet w e.rp ∪ Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
      else ∅
    CheckNodeSeedPre w e s₀ ∧ Memory.FramedTriple w s₀ (checkNodeSeedGenProg e)
      (checkNodeSeedCost P (m + 1) n_clmul e) S fun res s' => s'.frontier = s₀.frontier ∧
      Memory.WellFormed w s' ∧
      SeedEvalReady P w totalBits e.streamBase clmulBase scratchBase n_clmul s' ∧
      (res = 0 ∨ res = 1) ∧ (res = 1 ↔ P.IsGoodNodeSeed (m + 1)
        (extractNodeSeed P (m + 1) e.streamBase nodeBitOff n_clmul w s₀.mem)
        (Finset.univ.image items)) ∧
      (m + 1 < P.depth → ∀ off width, off < totalBits → (off + width ≤ e.cnt.cntBitOff ∨
          e.cnt.cntBitOff + e.cnt.numBuckets * e.cnt.cntBits ≤ off) →
        readBitsAt e.streamBase off width w s'.mem =
          readBitsAt e.streamBase off width w s₀.mem) := by
  intro S
  obtain ⟨_, hft_pre⟩ := checkNodeSeed_prep hv hwf₀
  refine ⟨⟨P, m + 1, totalBits, nodeBitOff, clmulBase, scratchBase, n_clmul, hv⟩, ?_⟩
  have hprog : checkNodeSeedGenProg e = (do
        let _ ← fillIdArrLoopProg ((e, 0), e.rs.len)
        radixSortEvenProg e.rs 2
        hasAdjDupProg ⟨e.rs.keysBase, e.rs.len, e.rs.keyBits, e.rs.w⟩) >>= fun dup =>
      if dup = 0 then if e.isInner = 1 then checkInnerBucketsProg e else pure 1 else pure 0 := by
    unfold checkNodeSeedGenProg
    simp only [bind_assoc]
  dsimp only [checkNodeSeedCost]
  rw [hprog]
  refine hft_pre.call (Set.union_subset (Set.union_subset Set.subset_union_left
      ((keysReg_sub_workReg e).trans Set.subset_union_right)) Set.subset_union_right |>.trans
      Set.subset_union_left)
    fun dup s₂ ⟨hfr₂, hwf₂, hv₂, _, hs2_st, s₁, hs1_eq, _, _, _, _, hperm, hpw, hdup_iff,
      hf_ids⟩ _ => ?_
  have hxs := fillId_xs_eq hv items hitems_rep hf_ids
  have hinj_iff := checkNodeSeed_dup_iff
    (idS := extractIdSeed P (m + 1) e.streamBase nodeBitOff n_clmul w s₀.mem)
    hinj (hs1_eq ▸ hxs) hperm hpw hdup_iff
  by_cases hdup0 : dup = 0
  · rw [ite_eq_left hdup0]
    by_cases hlt : m + 1 < P.depth
    · rw [ite_eq_left (hv.hisInner.trans (ite_eq_left hlt))]
      obtain ⟨_, hft_cb⟩ := checkInnerBuckets_ft (hv₂.toInnerCntValid hlt) hwf₂
      refine (hft_cb.frame_mono (by
          dsimp only [S]
          rw [ite_eq_left hlt]
          exact Set.subset_union_right)).mono (by rw [ite_eq_left hlt])
        fun res s' ⟨hfr', hwf', hrdy', h01, hcb_iff, hout'⟩ => ⟨hfr'.trans hfr₂, hwf', hrdy', h01,
          hcb_iff.trans (checkNodeSeed_good_inner hv hlt items hs2_st (hs1_eq ▸ hxs)
            (hs1_eq ▸ hperm) (hinj_iff.mp hdup0)
            ((hdup_iff (hpw.map Prod.fst fun _ _ h => h)).mp hdup0)
            (hv₂.toInnerCntValid hlt).hsL).symm,
          fun _ off width hoff hob =>
            (hout' off width hoff hob).trans (readBitsAt_congr hv.w_pos hoff hs2_st)⟩
    · rw [ite_eq_right ((hv.hisInner.trans (ite_eq_right hlt)).symm ▸ zero_ne_one)]
      exact (FramedTriple.pure ⟨hfr₂, hwf₂, hv₂.hr, Or.inr rfl, iff_of_true rfl
        ((isGood_leaf_iff hlt _).mpr (hinj_iff.mp hdup0)), fun h => absurd h hlt⟩).mono
        (Nat.zero_le _) fun _ _ h => h
  · rw [ite_eq_right hdup0]
    exact (FramedTriple.pure ⟨hfr₂, hwf₂, hv₂.hr, Or.inl rfl, iff_of_false zero_ne_one
      (not_isGood_of_not_inj _ (mt hinj_iff.mpr hdup0)), fun _ off width hoff _ =>
      readBitsAt_congr hv.w_pos hoff hs2_st⟩).mono (Nat.zero_le _) fun _ _ h => h

private def sampleSched : TreeSchedule :=
  { univ := 8, valBound := 2, cap := 8, depth := 2, branchBits := fun _ => 1,
    nFloor := fun | 0 => 8 | 1 => 4 | _ => 2, delta := fun _ => 1,
    idBits := fun | 1 => 4 | _ => 2, quotOne := 2, epsInv := 12, alphaInv := 2,
    val_pos := by decide, two_le_cap := by decide, two_le_depth := by decide,
    quotOne_pos := by decide, nFloor_zero := rfl, root_cap_le := by decide,
    univ_le_padded := by decide, inner_cap_le := fun _ _ _ => by omega,
    branchBits_pos := fun _ _ => le_rfl,
    nFloor_pos := fun ℓ h => by rcases ℓ with _ | _ | _ | ℓ <;> first | decide | omega,
    delta_lt_nFloor := fun ℓ h _ => by rcases ℓ with _ | _ | _ | ℓ <;> first | decide | omega,
    nFloor_step_le := fun ℓ h => by rcases ℓ with _ | _ | ℓ <;> first | decide | omega,
    idBits_step_le := fun ℓ h _ => by rcases ℓ with _ | _ | ℓ <;> first | decide | omega,
    nHigh_le_two_pow_idBits := fun ℓ h => by
      rcases ℓ with _ | _ | _ | ℓ <;> first | decide | omega }

private theorem sample_tri_safe {U M : ℕ} (hU : U ≤ 32) (hM : M ≤ 4) :
    2 * 3 ^ trinomialStep U M ≤ 15 ∧ packedWords (6 * effHalfLimbs 1 (trinomialStep U M))
      (effChunkBits 1 (trinomialStep U M)) 64 ≤ 3 ∧ effHalfLimbs 1 (trinomialStep U M) ≤ 7 := by
  have ht : trinomialTargetBits U M ≤ 5 :=
    max_le ((Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)) (by omega)
  have hdeg : 2 * 3 ^ trinomialStep U M ≤ 15 :=
    (two_mul_three_pow_trinomialStepAux_le (trinomialTargetBits U M)).trans (by omega)
  have hm := effHalfLimbs_mul_effChunkBits 1 (trinomialStep U M)
  refine ⟨hdeg, ?_, ((Nat.le_mul_of_pos_right _ (effChunkBits_pos _ _)).trans_eq hm).trans
    (by omega)⟩
  rw [packedWords, Nat.mul_assoc, hm]
  exact Nat.add_le_add_right (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega))) 2

private theorem sample_no_dt : ¬sampleSched.usesDoubleTabRouter 1 := by
  change ¬FeistelPerm.childRouterThreshold 12 2 ≤ sampleSched.nLow 1
  rw [show sampleSched.nLow 1 = 3 by decide, FeistelPerm.childRouterThreshold_eq 12 2,
    FeistelPerm.childRouterChars_eq 12]
  exact fun hle => absurd ((Nat.pow_le_pow_right Nat.two_pos ((Nat.le_mul_of_pos_right _
    (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _)))).trans
    (Nat.mul_le_mul_left _ (le_max_right _ _)))).trans hle) (by decide)

private theorem sample_nodeHash_le : sampleSched.nodeHashSeedBits 1 ≤ 512 := by
  have hhi : FeistelPerm.childRouterHalfInd (sampleSched.nHigh 1) ≤ 16 := by
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      (by decide : max (sampleSched.nHigh 1) 2 ≤ 2 ^ 4)
    rw [FeistelPerm.childRouterHalfInd_eq]
    omega
  obtain ⟨h3_id, _, _⟩ := sample_tri_safe (by decide : sampleSched.idCompRightUniv 1 ≤ 32)
    (by decide : sampleSched.idBits 1 ≤ 4)
  obtain ⟨h3_rt, _, _⟩ := sample_tri_safe (by decide : sampleSched.routerRightUniv 1 ≤ 32)
    (by decide : sampleSched.branchBits 1 ≤ 4)
  dsimp only [TreeSchedule.nodeHashSeedBits, TreeSchedule.routerSeedBits]
  have hno : ¬FeistelPerm.childRouterThreshold sampleSched.epsInv sampleSched.alphaInv ≤
      sampleSched.nLow 1 := sample_no_dt
  rw [ite_eq_right one_ne_zero, ite_eq_left (by decide), ite_eq_right hno,
    FeistelPerm.idCompressorSeedBits_eq]
  dsimp only [trinomialDeg]
  exact (Nat.add_le_add ((Nat.mul_le_mul (Nat.mul_le_mul_left 2 hhi) h3_rt).trans
    (by decide : 2 * 16 * 15 ≤ 480)) ((Nat.mul_le_mul_left 2 h3_id).trans
    (by decide : 2 * 15 ≤ 30))).trans (by decide : 480 + 30 ≤ 512)

private def sampleRs : RadixSortEnv := ⟨200, 0, 210, 0, 220, 3, 1, 4, 0, 1, 1, 64⟩

private theorem sampleRs_valid {s₀ : Memory.State} (hfr : s₀.frontier = 512) :
    sampleRs.workReg ⊆ Set.Ico 200 223 ∧ RadixSortValid 64 sampleRs s₀ := by
  have hp : packedWords 1 4 64 = 3 := by decide
  have hsub : sampleRs.workReg ⊆ Set.Ico 200 223 := fun a ha => by
    simp only [RadixSortEnv.workReg, RadixSortEnv.keysReg, RadixSortEnv.tmpKeysReg,
      RadixSortEnv.valsReg, RadixSortEnv.tmpValsReg, RadixSortEnv.cntReg, RadixSortEnv.reg,
      sampleRs, Nat.lt_irrefl, ite_false, Set.mem_union, Set.mem_Ico, Set.mem_empty_iff_false,
      or_false, hp] at ha ⊢
    omega
  refine ⟨hsub, rfl, by decide, by decide, by decide, by decide, by decide, rfl, fun _ ha =>
    (hsub ha).2.trans_le (hfr ▸ by decide), ?_⟩
  simp only [RadixSortEnv.keysReg, RadixSortEnv.tmpKeysReg, RadixSortEnv.valsReg,
    RadixSortEnv.tmpValsReg, RadixSortEnv.cntReg, RadixSortEnv.reg, sampleRs, Nat.lt_irrefl,
    ite_false, List.pairwise_cons, List.mem_cons, List.mem_nil_iff, false_implies, implies_true,
    forall_eq_or_imp, Set.empty_disjoint, Set.Ico_disjoint_Ico, List.Pairwise.nil, and_true, hp]
  exact ⟨⟨by decide, (Set.empty_disjoint _).symm, (Set.empty_disjoint _).symm, by decide⟩,
    (Set.empty_disjoint _).symm, (Set.empty_disjoint _).symm, by decide⟩

private def sampleState : Memory.State := (Memory.spec 64).clientState ⟨fun _ => 0, 512⟩
  (initClmulTabGenProg (1, ClmulTabProg.clmulLayout 128 1 64))

private def sampleEnv : NodeSeedCheckEnv := ⟨mkIdTriParams sampleSched 1 64 0 0 128 135 1,
  sampleRs, mkRouterEvalParams sampleSched 1 64 0 (0 + FeistelPerm.idCompressorSeedBits
    (sampleSched.idBits 1) (sampleSched.idCompRightUniv 1)) 128 135 1, ⟨64, 0, 2048, 1, 2⟩,
  64, 0, 1, 1024, 8, 4, 4, 1, 1, 1, sampleSched.nLow 2, sampleSched.nHigh 2⟩

private example : ∃ (s₀ : Memory.State) (e : NodeSeedCheckEnv),
    NodeSeedCheckValid sampleSched 1 64 4096 0 128 135 1 e s₀ ∧ CheckNodeSeedPre 64 e s₀ ∧
    ((Memory.spec 0).clientResult s₀ (checkNodeSeedGenProg e) = 0 ∨
      (Memory.spec 0).clientResult s₀ (checkNodeSeedGenProg e) = 1) := by
  obtain ⟨hfr₀, hwf₀, htab₀⟩ := (initClmulTabGenProg_framedTriple (w := 64) (clmulBase := 128)
    (b_tri := 1) (s₀ := ⟨fun _ => 0, 512⟩) ⟨by decide, fun _ => Nat.two_pow_pos 64⟩
    (by decide)).post
  obtain ⟨hsub, hrad⟩ := sampleRs_valid hfr₀
  have htri {U M} (hU : U ≤ 32) (hM : M ≤ 4) : ScratchSafeAt 64 4096 0 128 135 1
      (effHalfLimbs 1 (trinomialStep U M)) (effChunkBits 1 (trinomialStep U M)) sampleState ∧
      Disjoint sampleEnv.rs.keysReg (Set.Ico 135 (135 + packedWords
        (6 * effHalfLimbs 1 (trinomialStep U M)) (effChunkBits 1 (trinomialStep U M)) 64)) := by
    obtain ⟨_, hpk, hhl⟩ := sample_tri_safe hU hM
    exact ⟨⟨(Nat.mul_le_mul_left 6 hhl).trans_lt (by decide),
      hfr₀ ▸ (Nat.add_le_add_left hpk 135).trans (by decide),
      Or.inl (by decide), Or.inl (by decide)⟩, (Set.Ico_disjoint_Ico.mpr ((min_le_right 223 _).trans
      ((Nat.add_le_add_left hpk 135).trans (by decide)))).mono_left
      ((keysReg_sub_workReg sampleEnv).trans hsub)⟩
  have hsnh := sample_nodeHash_le
  have hv : NodeSeedCheckValid sampleSched 1 64 4096 0 128 135 1 sampleEnv sampleState :=
    { hw_eq := rfl, h1ℓ := le_rfl, hℓd := by decide, hrs_keyBits := rfl, htp := rfl,
      hr :=
        { h2bTri_lt := by decide, htab := htab₀, hfit_tb := by decide, hid1_lt := by decide,
          hfr_st := hfr₀ ▸ by decide, hfr_cl := hfr₀ ▸ by decide, hnumNodes_fit := by decide,
          hid_tri_ready := fun ℓ _ hℓ => by
            dsimp only [TreeSchedule.idCompRightUniv, sampleSched] at hℓ ⊢
            rcases ℓ with _ | _ | _ | _ <;> first | omega | exact (htri (by decide) (by decide)).1,
          hrouter_tri_ready := fun ℓ hℓ _ => by
            dsimp only [sampleSched] at hℓ
            rcases ℓ with _ | _ | _ | _ <;>
              first | exact (htri (by decide) (by decide)).1 | omega },
      hisInner := rfl, hxLBits := rfl, hxR_w := by decide, hxR_rel := by decide, hrad := hrad,
      hitems_bd := by decide, hrs_cov := by decide, hrp := fun _ => rfl,
      hcnt_sb := fun _ => rfl, hcnt_nb := fun _ => rfl, hcnt_len := fun _ => by decide,
      hbb := fun _ => rfl, hmb := fun _ => rfl, hnl := fun _ => rfl, hnh := fun _ => rfl,
      hdisj_cl_rs := (Set.Ico_disjoint_Ico.mpr (by decide)).mono_left hsub,
      hdisj_st_rs := (Set.Ico_disjoint_Ico.mpr (by decide)).mono_left hsub,
      hdisj_st_cl := fun _ => Set.Ico_disjoint_Ico.mpr (by decide),
      hdisj_tri_rs := (htri (by decide) (by decide)).2,
      hdisj_rt_rs := fun _ => by
        dsimp only [routerScratchSet, mkRouterEvalParams, triScratchSet, sampleEnv]
        rw [ite_eq_right sample_no_dt, ite_eq_right zero_ne_one]
        exact (htri (by decide) (by decide)).2,
      hitems_xR := fun _ _ => readBitsAt_lt _ _ 1 _ _,
      hseed_bd := (Nat.le_of_eq (Nat.zero_add _)).trans (hsnh.trans (by decide)),
      hcnt_valid := fun _ => ⟨rfl, le_rfl, by decide, by decide, by decide, hfr₀ ▸ by decide⟩,
      hdisj_rt_cnt := fun _ => Or.inl (by
        dsimp only [TreeSchedule.nodeHashSeedBits, sampleEnv] at hsnh ⊢
        rw [ite_eq_right one_ne_zero, ite_eq_left (by decide), Nat.add_comm] at hsnh
        omega) }
  have ⟨hpre, hft⟩ := checkNodeSeed_spec (m := 0) hv hwf₀
    (fun _ => (⟨readBitsAt 0 1024 4 64 sampleState.mem, readBitsAt_lt _ _ _ _ _⟩,
      ⟨readBitsAt 0 1028 1 64 sampleState.mem, readBitsAt_lt _ _ _ _ _⟩))
    (fun a b _ => Fin.ext ((Nat.lt_one_iff.mp a.isLt).trans (Nat.lt_one_iff.mp b.isLt).symm))
    fun | ⟨0, _⟩ => by
            dsimp only [sampleEnv]
            exact ⟨rfl, rfl⟩
        | ⟨k + 1, hk⟩ => absurd hk (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.zero_le k)))
  obtain ⟨_, _, _, h01, _⟩ := hft.post
  rw [clientResult_width 64] at h01
  exact ⟨sampleState, sampleEnv, hv, hpre, h01⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleCheck
end
