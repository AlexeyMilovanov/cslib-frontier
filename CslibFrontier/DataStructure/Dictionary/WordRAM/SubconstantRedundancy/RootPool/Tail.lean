/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool.Base
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega

/-!
# Shared Root Value Pool: Generalized Tail Invariant and `O(1)` Insert/Remove

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Sections 5.2, 5.3,
and 5.6, `arXiv:2310.20536v1`, building on `RootPool.Base`). Introduces the generalized
tail-bijection invariant `PoolRawTailRep`, bridges between `RootPoolRep` and `PoolRawTailRep`, and
compiles `O(1)` worst-case tail append (`poolRawTailInsertGenProg`, `cost ≤ 22`) and
swap-with-last removal (`poolRawTailRemoveGenProg`, `cost ≤ 32`) into parameter-free
(`¬ReadsWidth`) `Memory.Prog` subroutines certified with `Memory.FramedTriple` and
`Realizes .exact`.

Full-slab promotion, amortized push-back, and amortized pop-back with slab demotion are deferred
to subsequent `RootPool` layers.

## Main definitions

* `PoolRawTailRep`: generalized tail-bijection invariant parameterized by a lower protected slot
  boundary `lowBound` and active-ordinal predicate `active`, unifying `O(1)` tail updates with
  multi-step slab promotion and demotion.
* `poolRawTailInsertGenProg`, `PoolRawTailInsertPre`: parameter-free `O(1)` worst-case tail
  insertion program appending `(u₁, ord) ↦ val` at `t_new = T_used`.
* `poolRawTailRemoveGenProg`, `PoolRawTailRemovePre`: parameter-free `O(1)` worst-case tail
  removal program returning `tVals u₁ ord` and swapping the last entry `T_used - 1` into `tRem`.

## Main results

* `PoolRawTailRep.tUsed_lt`, `PoolRawTailRep.congr`, `PoolRawTailRep.relabel`,
  `RootPoolRep.toPoolRawTailRep`: derived tail-capacity slack, tail-region congruence/relabeling,
  and `RootPoolRep` projection.
* `poolRawTailInsert_framedTriple`, `realizes_poolRawTailInsertGen`: `Memory.FramedTriple` and
  `Realizes .exact` certificates for `poolRawTailInsertGenProg`.
* `poolRawTailRemove_framedTriple`, `realizes_poolRawTailRemoveGen`: `Memory.FramedTriple` and
  `Realizes .exact` certificates for `poolRawTailRemoveGenProg`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Finset

/-! ## Section 1: `PoolRawTailRep`, Bridges, and Shared Directory Helpers -/

/-- Generalized tail-bijection invariant parameterized by an active-ordinal predicate
`active : ℕ → ℕ → Prop` and lower protected slot boundary `lowBound`, unifying `O(1)` tail updates
with `K`-step slab promotion and demotion. -/
structure PoolRawTailRep (V : ℕ) (e : RootPoolEnv) (lowBound : ℕ)
    (active : ℕ → ℕ → Prop) (tVals : ℕ → ℕ → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Protected lower slab slots plus allocated tail slots fit in `e.poolCap`. -/
  low_le : lowBound + readDirField e mem dirTUsedIdx ≤ e.poolCap
  /-- Active tail pairs have valid root, ordinal, and value bounds. -/
  active_bounds : ∀ u ord, active u ord → u < e.numRoots ∧ ord < 2 * e.slabSize ∧ tVals u ord < V
  /-- Forward bijection from active `(u, ord)` pairs to physical tail slots `[0, T_used)`. -/
  tail_fwd : ∀ u ord, active u ord →
    readDirField e mem (dirRootTailPosIdx e u ord) < readDirField e mem dirTUsedIdx ∧
    readDirField e mem (dirTailOwnerRootIdx e (readDirField e mem (dirRootTailPosIdx e u ord))) =
      u ∧
    readDirField e mem (dirTailOwnerOrdIdx e (readDirField e mem (dirRootTailPosIdx e u ord))) =
      ord ∧
    readPoolSlot e mem (e.poolCap - 1 - readDirField e mem (dirRootTailPosIdx e u ord)) =
      tVals u ord
  /-- Backward bijection from physical tail slots `[0, T_used)` to active `(u, ord)` pairs. -/
  tail_bwd : ∀ t < readDirField e mem dirTUsedIdx,
    active (readDirField e mem (dirTailOwnerRootIdx e t))
      (readDirField e mem (dirTailOwnerOrdIdx e t)) ∧
    readDirField e mem
      (dirRootTailPosIdx e (readDirField e mem (dirTailOwnerRootIdx e t))
        (readDirField e mem (dirTailOwnerOrdIdx e t))) = t

/-- Tail slots inject into `(root, ord)` pairs, so `T_used + 1 < tailDirCap e` unconditionally. -/
theorem PoolRawTailRep.tUsed_lt {V lowBound : ℕ} {e : RootPoolEnv}
    {active : ℕ → ℕ → Prop} {tVals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ}
    (hraw : PoolRawTailRep V e lowBound active tVals mem) :
    readDirField e mem dirTUsedIdx + 1 < tailDirCap e := by
  let f : Fin (readDirField e mem dirTUsedIdx) → Fin e.numRoots × Fin (2 * e.slabSize) :=
    fun t =>
      let hab := hraw.active_bounds _ _ (hraw.tail_bwd t.val t.isLt).1
      (⟨_, hab.1⟩, ⟨_, hab.2.1⟩)
  have hle : readDirField e mem dirTUsedIdx ≤ e.numRoots * (2 * e.slabSize) := by
    simpa only [Fintype.card_fin, Fintype.card_prod] using
      Fintype.card_le_of_injective f fun t₁ t₂ heq => Fin.ext <|
        (hraw.tail_bwd t₁.val t₁.isLt).2.symm.trans (by
          have hr := congrArg (fun p => p.1.val) heq
          have ho := congrArg (fun p => p.2.val) heq
          dsimp only [f] at hr ho
          rw [hr, ho, (hraw.tail_bwd t₂.val t₂.isLt).2])
  rw [Nat.mul_left_comm, ← Nat.mul_assoc] at hle
  dsimp only [tailDirCap]
  omega

private structure TailDirIdxsLt (e : RootPoolEnv) (u₁ ord t : ℕ) : Prop where
  tu : dirTUsedIdx < poolDirFields e
  rtail : dirRootTailPosIdx e u₁ ord < poolDirFields e
  tor : dirTailOwnerRootIdx e t < poolDirFields e
  too : dirTailOwnerOrdIdx e t < poolDirFields e
  tu_lt_off : dirTUsedIdx < dirRootTailPosOff e
  off_le_rtail : dirRootTailPosOff e ≤ dirRootTailPosIdx e u₁ ord
  rtail_lt_torOff : dirRootTailPosIdx e u₁ ord < dirTailOwnerRootOff e
  torOff_le_tor : dirTailOwnerRootOff e ≤ dirTailOwnerRootIdx e t
  tor_lt_tooOff : dirTailOwnerRootIdx e t < dirTailOwnerOrdOff e
  tooOff_le_too : dirTailOwnerOrdOff e ≤ dirTailOwnerOrdIdx e t

private structure TailGeomLt (w : ℕ) (e : RootPoolEnv) : Prop where
  mrs_lt : e.tableCap1 / e.slabSize + 1 < 2 ^ w
  mps_lt : e.poolCap / e.slabSize + 1 < 2 ^ w
  offTP_lt : dirRootTailPosOff e < 2 ^ w
  tailTab_lt : e.numRoots * (2 * e.slabSize) < 2 ^ w
  offTR_lt : dirTailOwnerRootOff e < 2 ^ w
  td_lt : tailDirCap e < 2 ^ w
  offTO_lt : dirTailOwnerOrdOff e < 2 ^ w

private theorem rootPool_tailDirIdx_lt {e : RootPoolEnv} {u₁ ord t : ℕ}
    (hu : u₁ < e.numRoots) (hord : ord < 2 * e.slabSize) (ht : t < tailDirCap e) :
    TailDirIdxsLt e u₁ ord t := by
  have hm : u₁ * (2 * e.slabSize) + ord < e.numRoots * (2 * e.slabSize) := by stride_omega
  have hmul : e.numRoots * (2 * e.slabSize) = 2 * e.numRoots * e.slabSize := by
    rw [Nat.mul_left_comm, ← Nat.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · dsimp only [dirTUsedIdx, dirRootTailPosIdx, dirTailOwnerRootIdx, dirTailOwnerOrdIdx,
        dirTailOwnerOrdOff, dirTailOwnerRootOff, dirRootTailPosOff, dirSlabOwnerOrdOff,
        dirSlabOwnerRootOff, dirRootSlabOff, tailDirCap, poolDirFields] at *
      omega

private structure TailEntryPtrLt (e : RootPoolEnv) (u ord t : ℕ) : Prop where
  u_lt : u < 2 ^ e.ptrBits
  ord_lt : ord < 2 ^ e.ptrBits
  t_lt : t < 2 ^ e.ptrBits

private structure TailOffs (e : RootPoolEnv) : Prop where
  rtOff : 2 + e.numRoots + e.numRoots * (e.tableCap1 / e.slabSize + 1) +
    2 * (e.poolCap / e.slabSize + 1) = dirRootTailPosOff e
  torOff : dirRootTailPosOff e + e.numRoots * (2 * e.slabSize) = dirTailOwnerRootOff e
  tooOff : dirTailOwnerRootOff e + (2 * e.numRoots * e.slabSize + 2) = dirTailOwnerOrdOff e

private theorem rootPool_tailEntry_ptr_lt {e : RootPoolEnv} {u₁ ord t : ℕ}
    (hK : 1 ≤ e.slabSize) (htd_ptr : tailDirCap e ≤ 2 ^ e.ptrBits)
    (hu : u₁ < e.numRoots) (hord : ord < 2 * e.slabSize) (ht : t < tailDirCap e) :
    TailEntryPtrLt e u₁ ord t := by
  have h1 : 1 ≤ 2 * e.slabSize := by omega
  have hu_le : e.numRoots ≤ e.numRoots * (2 * e.slabSize) := Nat.le_mul_of_pos_right _ h1
  have hord_le : 2 * e.slabSize ≤ e.numRoots * (2 * e.slabSize) :=
    Nat.le_mul_of_pos_left _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hu)
  have hmul : e.numRoots * (2 * e.slabSize) = 2 * e.numRoots * e.slabSize := by
    rw [Nat.mul_left_comm, ← Nat.mul_assoc]
  dsimp only [tailDirCap] at htd_ptr ht
  exact ⟨by omega, by omega, by omega⟩

private theorem rootPool_tail_off_eq (e : RootPoolEnv) (hK : 1 ≤ e.slabSize) :
    TailOffs e := by
  have hmax : max e.slabSize 1 = e.slabSize := max_eq_left hK
  refine ⟨?_, rfl, rfl⟩
  dsimp only [dirRootTailPosOff, dirSlabOwnerOrdOff, dirSlabOwnerRootOff, dirRootSlabOff,
    maxRootSlabs, maxPoolSlabs]
  rw [hmax]
  omega

private theorem rootPool_tail_geom_lt {w totalBits V : ℕ} {e : RootPoolEnv}
    (hv : RootPoolEnvValid w totalBits V e) (hu_pos : 0 < e.numRoots) :
    TailGeomLt w e := by
  have hpow := rootPool_dirFields_lt_pow hv
  have hmax : max e.slabSize 1 = e.slabSize := max_eq_left hv.hslab
  have hm := Nat.le_mul_of_pos_left (maxRootSlabs e) hu_pos
  have hns := Nat.le_mul_of_pos_left (2 * e.slabSize) hu_pos
  have hbd : maxRootSlabs e < poolDirFields e ∧ maxPoolSlabs e < poolDirFields e ∧
      dirRootTailPosOff e < poolDirFields e ∧ e.numRoots * (2 * e.slabSize) < poolDirFields e ∧
      dirTailOwnerRootOff e < poolDirFields e ∧ tailDirCap e < poolDirFields e ∧
      dirTailOwnerOrdOff e < poolDirFields e := by
    dsimp only [poolDirFields, dirTailOwnerOrdOff, dirTailOwnerRootOff, dirRootTailPosOff,
      dirSlabOwnerOrdOff, dirSlabOwnerRootOff, dirRootSlabOff, tailDirCap]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  dsimp only [maxRootSlabs, maxPoolSlabs] at hbd
  rw [hmax] at hbd
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hbd
  exact ⟨h1.trans hpow, h2.trans hpow, h3.trans hpow, h4.trans hpow, h5.trans hpow,
    h6.trans hpow, h7.trans hpow⟩

private theorem clientState_readPoolSlotGenProg (e : RootPoolEnv) (p : ℕ) (s : Memory.State)
    {w totalBits V : ℕ} (hv : RootPoolEnvValid w totalBits V e)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hp : p < e.poolCap) :
    (Memory.spec 0).clientState s (readPoolSlotGenProg (e, p)) = s := by
  rw [← clientState_width w]
  exact (readPoolSlot_framedTriple hv hfr hp).post.2

private theorem clientResult_readPoolSlotGenProg (e : RootPoolEnv) (p : ℕ) (s : Memory.State)
    {w totalBits V : ℕ} (hv : RootPoolEnvValid w totalBits V e)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hp : p < e.poolCap) :
    (Memory.spec 0).clientResult s (readPoolSlotGenProg (e, p)) = readPoolSlot e s.mem p := by
  rw [← clientResult_width w]
  exact (readPoolSlot_framedTriple hv hfr hp).post.1

/-- Tail-region congruence for `PoolRawTailRep`: agreement on `dirTUsedIdx`, tail directory
fields `≥ dirRootTailPosOff e`, and pool slots `≥ lowBound` suffices. -/
theorem PoolRawTailRep.congr {V : ℕ} {e : RootPoolEnv} {lowBound : ℕ}
    {active : ℕ → ℕ → Prop} {tVals : ℕ → ℕ → ℕ} {mem mem' : ℕ → ℕ}
    (hraw : PoolRawTailRep V e lowBound active tVals mem)
    (hd1 : readDirField e mem' dirTUsedIdx = readDirField e mem dirTUsedIdx)
    (hdir : ∀ idx, dirRootTailPosOff e ≤ idx → idx < poolDirFields e →
      readDirField e mem' idx = readDirField e mem idx)
    (hval : ∀ p, lowBound ≤ p → p < e.poolCap → readPoolSlot e mem' p = readPoolSlot e mem p) :
    PoolRawTailRep V e lowBound active tVals mem' := by
  refine ⟨hd1.symm ▸ hraw.low_le, hraw.active_bounds, fun u ord hao => ?_, fun t ht => ?_⟩
  · obtain ⟨hu, hord, _⟩ := hraw.active_bounds u ord hao
    obtain ⟨ht_lt, htor, htoo, hpv⟩ := hraw.tail_fwd u ord hao
    obtain ⟨_, hrt, htr, hto, _, hle_rt, hrt_lt, hle_tr, htr_lt, hle_to⟩ :=
      rootPool_tailDirIdx_lt hu hord (ht_lt.trans (Nat.lt_of_succ_lt hraw.tUsed_lt))
    have := hraw.low_le
    rw [hdir _ hle_rt hrt, hd1, hdir _ (by omega) htr, hdir _ (by omega) hto,
      hval _ (by omega) (by omega)]
    exact ⟨ht_lt, htor, htoo, hpv⟩
  · rw [hd1] at ht
    obtain ⟨hao, htp⟩ := hraw.tail_bwd t ht
    obtain ⟨hu, hord, _⟩ := hraw.active_bounds _ _ hao
    obtain ⟨_, hrt, htr, hto, _, hle_rt, hrt_lt, hle_tr, htr_lt, hle_to⟩ :=
      rootPool_tailDirIdx_lt hu hord (ht.trans (Nat.lt_of_succ_lt hraw.tUsed_lt))
    rw [hdir _ (by omega) htr, hdir _ (by omega) hto, hdir _ hle_rt hrt]
    exact ⟨hao, htp⟩

/-- Transfer `PoolRawTailRep` across a weaker lower bound `lowBound' ≤ lowBound` and equivalent
`active'` / `tVals'` predicates. -/
theorem PoolRawTailRep.relabel {V : ℕ} {e : RootPoolEnv} {lowBound lowBound' : ℕ}
    {active active' : ℕ → ℕ → Prop} {tVals tVals' : ℕ → ℕ → ℕ} {mem : ℕ → ℕ}
    (hraw : PoolRawTailRep V e lowBound active tVals mem) (hlow : lowBound' ≤ lowBound)
    (hact : ∀ u o, active u o ↔ active' u o)
    (hval : ∀ u o, active' u o → tVals u o = tVals' u o) :
    PoolRawTailRep V e lowBound' active' tVals' mem := by
  refine ⟨Nat.le_trans (Nat.add_le_add_right hlow _) hraw.low_le, fun u o hao => ?_,
    fun u o hao => ?_, fun t ht => ?_⟩
  · obtain ⟨hu, ho, hv⟩ := hraw.active_bounds u o ((hact u o).mpr hao)
    exact ⟨hu, ho, hval u o hao ▸ hv⟩
  · obtain ⟨ht_lt, htor, htoo, hpv⟩ := hraw.tail_fwd u o ((hact u o).mpr hao)
    exact ⟨ht_lt, htor, htoo, hpv.trans (hval u o hao)⟩
  · obtain ⟨hao, htp⟩ := hraw.tail_bwd t ht
    exact ⟨(hact _ _).mp hao, htp⟩

private theorem framed_readDir {w totalBits V cost : ℕ} {e : RootPoolEnv} {idx : ℕ}
    {s : Memory.State} {α : Type} {k : ℕ → Memory.Prog α} {Q : α → Memory.State → Prop}
    (hv : RootPoolEnvValid w totalBits V e)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hidx : idx < poolDirFields e)
    (hk : Memory.FramedTriple w s (k (readDirField e s.mem idx)) cost
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) Q) :
    Memory.FramedTriple w s (readDirFieldGenProg (e, idx) >>= k) (2 + cost)
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) Q :=
  ((readDirField_framedTriple hv hfr hidx).mono le_rfl fun _ _ ⟨hr, ht⟩ => by
    rw [ht, hr]
    exact hk).bind.frame_mono (Set.empty_union _).subset

private theorem framed_readPool {w totalBits V cost : ℕ} {e : RootPoolEnv} {p : ℕ}
    {s : Memory.State} {α : Type} {k : ℕ → Memory.Prog α} {Q : α → Memory.State → Prop}
    (hv : RootPoolEnvValid w totalBits V e)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hp : p < e.poolCap)
    (hk : Memory.FramedTriple w s (k (readPoolSlot e s.mem p)) cost
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) Q) :
    Memory.FramedTriple w s (readPoolSlotGenProg (e, p) >>= k) (2 + cost)
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) Q :=
  ((readPoolSlot_framedTriple hv hfr hp).mono le_rfl fun _ _ ⟨hr, ht⟩ => by
    rw [ht, hr]
    exact hk).bind.frame_mono (Set.empty_union _).subset

private theorem PoolRawTailRep.tailPos_ne {V lowBound : ℕ} {e : RootPoolEnv}
    {active : ℕ → ℕ → Prop} {tVals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ}
    (hraw : PoolRawTailRep V e lowBound active tVals mem)
    {u o u₁ o₁ : ℕ} (hao : active u o) (hao₁ : active u₁ o₁) (hne : ¬(u = u₁ ∧ o = o₁)) :
    readDirField e mem (dirRootTailPosIdx e u o) ≠
      readDirField e mem (dirRootTailPosIdx e u₁ o₁) := by
  intro heq
  obtain ⟨_, htr, hto, _⟩ := hraw.tail_fwd u o hao
  obtain ⟨_, htr₁, hto₁, _⟩ := hraw.tail_fwd u₁ o₁ hao₁
  exact hne ⟨by rw [← htr, heq, htr₁], by rw [← hto, heq, hto₁]⟩

private theorem tailDirIdx_ne_tUsed (e : RootPoolEnv) (u o t : ℕ) :
    dirRootTailPosIdx e u o ≠ dirTUsedIdx ∧ dirTailOwnerRootIdx e t ≠ dirTUsedIdx ∧
      dirTailOwnerOrdIdx e t ≠ dirTUsedIdx := by
  dsimp only [dirRootTailPosIdx, dirTailOwnerRootIdx, dirTailOwnerOrdIdx, dirRootTailPosOff,
    dirTailOwnerRootOff, dirTailOwnerOrdOff, dirSlabOwnerOrdOff, dirSlabOwnerRootOff,
    dirRootSlabOff, dirTUsedIdx]
  exact ⟨by omega, by omega, by omega⟩

private theorem rootPool_tail_w_bounds {w totalBits V : ℕ} {e : RootPoolEnv}
    (hv : RootPoolEnvValid w totalBits V e) (hnr_pos : 0 < e.numRoots) (hg : TailGeomLt w e) :
    poolDirFields e < 2 ^ w ∧ e.numRoots < 2 ^ w ∧ 2 * e.slabSize < 2 ^ w ∧
      2 * e.numRoots < 2 ^ w ∧ 1 < 2 ^ w ∧ 2 * e.numRoots * e.slabSize + 2 < 2 ^ w := by
  have hpow := rootPool_dirFields_lt_pow hv
  obtain ⟨_, _, _, hg4, _, hg6, _⟩ := hg
  have := hv.hslab
  dsimp only [tailDirCap] at hg6
  exact ⟨hpow, (Nat.le_mul_of_pos_right _ (by omega)).trans_lt hg4,
    (Nat.le_mul_of_pos_left _ hnr_pos).trans_lt hg4,
    (Nat.le_mul_of_pos_right _ hv.hslab).trans_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ 2) hg6),
    by omega, hg6⟩

/-- Extract `PoolRawTailRep` from `RootPoolRep` with `lowBound = sUsed * slabSize + extraSlack`. -/
theorem RootPoolRep.toPoolRawTailRep {V extraSlack : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ}
    (hrep : RootPoolRep V e counts vals mem)
    (hsum_slack : (∑ u₁ ∈ range e.numRoots, counts u₁) + extraSlack ≤ e.poolCap) :
    let qOf := fun u => readDirField e mem (dirSlabCntIdx u)
    PoolRawTailRep V e (readDirField e mem dirSUsedIdx * e.slabSize + extraSlack)
      (fun u ord => u < e.numRoots ∧ ord < counts u - qOf u * e.slabSize)
      (fun u ord => vals u (qOf u * e.slabSize + ord)) mem := by
  intro qOf
  have hst := hrep.st_eq
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro u ord ⟨hu, hord⟩
    dsimp only [qOf] at hord ⊢
    obtain ⟨_, hqK, h2K, hval_bd⟩ := hrep.root_bounds u hu
    exact ⟨hu, by omega, hval_bd _ (by omega)⟩
  · intro u ord ⟨hu, hord⟩
    exact hrep.tail_fwd u hu ord hord
  · intro t ht
    obtain ⟨hu, hord, htp⟩ := hrep.tail_bwd t ht
    exact ⟨⟨hu, hord⟩, htp⟩

/-- Reconstruct `RootPoolRep` from slab invariants together with `PoolRawTailRep`. -/
theorem RootPoolRep.of_rawTail {V lowBound : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ}
    (hsum_le : (∑ u₁ ∈ range e.numRoots, counts u₁) ≤ e.poolCap)
    (hst_eq :
      readDirField e mem dirSUsedIdx * e.slabSize + readDirField e mem dirTUsedIdx =
        ∑ u₁ ∈ range e.numRoots, counts u₁)
    (hroots : ∀ u₁ < e.numRoots,
      counts u₁ ≤ e.tableCap1 ∧
      readDirField e mem (dirSlabCntIdx u₁) * e.slabSize ≤ counts u₁ ∧
      counts u₁ - readDirField e mem (dirSlabCntIdx u₁) * e.slabSize < 2 * e.slabSize ∧
      (∀ idx < counts u₁, vals u₁ idx < V))
    (hslab_f : ∀ u₁ < e.numRoots, ∀ j < readDirField e mem (dirSlabCntIdx u₁),
      let s := readDirField e mem (dirRootSlabIdx e u₁ j)
      s < readDirField e mem dirSUsedIdx ∧
      readDirField e mem (dirSlabOwnerRootIdx e s) = u₁ ∧
      readDirField e mem (dirSlabOwnerOrdIdx e s) = j ∧
      ∀ off < e.slabSize,
        readPoolSlot e mem (s * e.slabSize + off) = vals u₁ (j * e.slabSize + off))
    (hslab_b : ∀ s < readDirField e mem dirSUsedIdx,
      let u₁ := readDirField e mem (dirSlabOwnerRootIdx e s)
      let j := readDirField e mem (dirSlabOwnerOrdIdx e s)
      u₁ < e.numRoots ∧ j < readDirField e mem (dirSlabCntIdx u₁) ∧
      readDirField e mem (dirRootSlabIdx e u₁ j) = s)
    (hraw : PoolRawTailRep V e lowBound
      (fun u ord => u < e.numRoots ∧
        ord < counts u - readDirField e mem (dirSlabCntIdx u) * e.slabSize)
      (fun u ord => vals u (readDirField e mem (dirSlabCntIdx u) * e.slabSize + ord)) mem) :
    RootPoolRep V e counts vals mem := by
  refine ⟨hsum_le, hst_eq, hroots, hslab_f, hslab_b, ?_, ?_⟩
  · intro u₁ hu₁ ord hord
    exact hraw.tail_fwd u₁ ord ⟨hu₁, hord⟩
  · intro t ht
    obtain ⟨⟨hu₁, hord⟩, htp⟩ := hraw.tail_bwd t ht
    exact ⟨hu₁, hord, htp⟩

/-! ## Section 2: Shared Tail-Entry Writer and `poolRawTailInsertGenProg` -/

private def writeTailEntryProg (e : RootPoolEnv) (tSlot u ord val newTUsed : ℕ) :
    Memory.Prog Unit := do
  let mrs ← pure (e.tableCap1 / e.slabSize + 1)
  let mps ← pure (e.poolCap / e.slabSize + 1)
  let offTP ← pure (2 + e.numRoots + e.numRoots * mrs + 2 * mps)
  let offTR ← pure (offTP + e.numRoots * (2 * e.slabSize))
  let offTO ← pure (offTR + (2 * e.numRoots * e.slabSize + 2))
  writePoolSlotGenProg (e, (e.poolCap - 1 - tSlot, val))
  writeDirFieldGenProg (e, (offTP + u * (2 * e.slabSize) + ord, tSlot))
  writeDirFieldGenProg (e, (offTR + tSlot, u))
  writeDirFieldGenProg (e, (offTO + tSlot, ord))
  writeDirFieldGenProg (e, (1, newTUsed))

private theorem writeTailEntry_framedTriple {w totalBits V : ℕ} {e : RootPoolEnv}
    {tSlot u ord val newTUsed : ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (htd_ptr : tailDirCap e ≤ 2 ^ e.ptrBits)
    (hu : u < e.numRoots) (hord : ord < 2 * e.slabSize) (hval : val < V)
    (ht_pc : tSlot < e.poolCap) (ht_tc : tSlot < tailDirCap e)
    (hnew_tc : newTUsed < tailDirCap e) :
    Memory.FramedTriple w s (writeTailEntryProg e tSlot u ord val newTUsed) 20
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧
      readPoolSlot e t.mem (e.poolCap - 1 - tSlot) = val ∧
      (∀ p' < e.poolCap, p' ≠ e.poolCap - 1 - tSlot →
        readPoolSlot e t.mem p' = readPoolSlot e s.mem p') ∧
      readDirField e t.mem (dirRootTailPosIdx e u ord) = tSlot ∧
      readDirField e t.mem (dirTailOwnerRootIdx e tSlot) = u ∧
      readDirField e t.mem (dirTailOwnerOrdIdx e tSlot) = ord ∧
      readDirField e t.mem dirTUsedIdx = newTUsed ∧
      (∀ fidx < poolDirFields e, fidx ≠ dirRootTailPosIdx e u ord →
        fidx ≠ dirTailOwnerRootIdx e tSlot → fidx ≠ dirTailOwnerOrdIdx e tSlot →
        fidx ≠ dirTUsedIdx → readDirField e t.mem fidx = readDirField e s.mem fidx) ∧
      (∀ off width,
        (off + width ≤ e.dirBitOff ∨
          (e.dirBitOff + poolDirBits e ≤ off ∧ off + width ≤ e.valPoolBitOff) ∨
          e.valPoolBitOff + poolValBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem =
          readBitsAt e.streamBase off width w s.mem) := by
  have hidx := rootPool_tailDirIdx_lt hu hord ht_tc
  have hptr := rootPool_tailEntry_ptr_lt hv.hslab htd_ptr hu hord ht_tc
  have hnew_ptr := rootPool_tailEntry_ptr_lt hv.hslab htd_ptr hu hord hnew_tc
  have hoff := rootPool_tail_off_eq e hv.hslab
  dsimp only [writeTailEntryProg]
  rw [pure_bind, pure_bind, pure_bind, pure_bind, pure_bind, hoff.rtOff, hoff.torOff, hoff.tooOff]
  change Memory.FramedTriple w s (writePoolSlotGenProg (e, (e.poolCap - 1 - tSlot, val)) >>=
    fun _ => writeDirFieldGenProg (e, (dirRootTailPosIdx e u ord, tSlot)) >>=
    fun _ => writeDirFieldGenProg (e, (dirTailOwnerRootIdx e tSlot, u)) >>=
    fun _ => writeDirFieldGenProg (e, (dirTailOwnerOrdIdx e tSlot, ord)) >>=
    fun _ => writeDirFieldGenProg (e, (dirTUsedIdx, newTUsed))) (4 + (4 + (4 + (4 + 4)))) _ _
  refine (((writePoolSlot_framedTriple hv hwf hfr (by omega : e.poolCap - 1 - tSlot < e.poolCap)
    hval).wellFormed hwf).mono le_rfl fun _ t₁ ⟨⟨hfr1, hp0, hp_oth, hd_0, hdis0⟩, hwf1⟩ =>
      ?_).bind_same
  refine (((writeDirField_framedTriple hv hwf1 (hfr1 ▸ hfr) hidx.rtail hptr.t_lt).wellFormed
    hwf1).mono le_rfl fun _ t₂ ⟨⟨hfr2, htp2, hd_2, hp_2, hdis2⟩, hwf2⟩ => ?_).bind_same
  refine (((writeDirField_framedTriple hv hwf2 (hfr2 ▸ hfr1 ▸ hfr) hidx.tor hptr.u_lt).wellFormed
    hwf2).mono le_rfl fun _ t₃ ⟨⟨hfr3, htr3, hd_3, hp_3, hdis3⟩, hwf3⟩ => ?_).bind_same
  refine (((writeDirField_framedTriple hv hwf3 (hfr3 ▸ hfr2 ▸ hfr1 ▸ hfr) hidx.too
    hptr.ord_lt).wellFormed hwf3).mono le_rfl
    fun _ t₄ ⟨⟨hfr4, hto4, hd_4, hp_4, hdis4⟩, hwf4⟩ => ?_).bind_same
  refine (writeDirField_framedTriple hv hwf4 (hfr4 ▸ hfr3 ▸ hfr2 ▸ hfr1 ▸ hfr) hidx.tu
    hnew_ptr.t_lt).mono le_rfl fun _ t₅ ⟨hfr5, htu5, hd_5, hp_5, hdis5⟩ => ?_
  have htu_lt_off := hidx.tu_lt_off
  have hoff_rtail := hidx.off_le_rtail
  have hrtail_torOff := hidx.rtail_lt_torOff
  have htorOff_tor := hidx.torOff_le_tor
  have htor_tooOff := hidx.tor_lt_tooOff
  have htooOff_too := hidx.tooOff_le_too
  refine ⟨by rw [hfr5, hfr4, hfr3, hfr2, hfr1], ?_, ?_, ?_, ?_, ?_, htu5, ?_, ?_⟩
  · rw [hp_5 _ (by omega), hp_4 _ (by omega), hp_3 _ (by omega), hp_2 _ (by omega), hp0]
  · intro p' hp' hne
    rw [hp_5 p' hp', hp_4 p' hp', hp_3 p' hp', hp_2 p' hp', hp_oth p' hne]
  · rw [hd_5 _ (by omega), hd_4 _ (by omega), hd_3 _ (by omega), htp2]
  · rw [hd_5 _ (by omega), hd_4 _ (by omega), htr3]
  · rw [hd_5 _ (by omega), hto4]
  · intro fidx hf hne1 hne2 hne3 hne4
    rw [hd_5 _ hne4, hd_4 _ hne3, hd_3 _ hne2, hd_2 _ hne1, hd_0 fidx hf]
  · intro off width hdis
    have hd_dir : off + width ≤ e.dirBitOff ∨ e.dirBitOff + poolDirBits e ≤ off := by
      rcases hdis with h1 | ⟨h2, _⟩ | h3
      · exact Or.inl h1
      · exact Or.inr h2
      · exact Or.inr (hv.hdir_val.trans (le_trans (Nat.le_add_right _ _) h3))
    have hd_val : off + width ≤ e.valPoolBitOff ∨ e.valPoolBitOff + poolValBits e ≤ off := by
      rcases hdis with h1 | ⟨_, h2⟩ | h3
      · exact Or.inl (h1.trans (le_trans (Nat.le_add_right _ _) hv.hdir_val))
      · exact Or.inl h2
      · exact Or.inr h3
    rw [hdis5 _ _ hd_dir, hdis4 _ _ hd_dir, hdis3 _ _ hd_dir, hdis2 _ _ hd_dir,
      hdis0 _ _ hd_val]

private theorem writeTailEntry_other_fwd {e : RootPoolEnv} {s t : Memory.State}
    {tSlot uPut oPut u o : ℕ} (hu : u < e.numRoots) (hord : o < 2 * e.slabSize)
    (hu_put : uPut < e.numRoots) (ho_put : oPut < 2 * e.slabSize)
    (ht_old : readDirField e s.mem (dirRootTailPosIdx e u o) < tailDirCap e)
    (ht_put : tSlot < tailDirCap e)
    (huo_ne : ¬(u = uPut ∧ o = oPut))
    (hp_lt : e.poolCap - 1 - readDirField e s.mem (dirRootTailPosIdx e u o) < e.poolCap)
    (hp_ne : e.poolCap - 1 - readDirField e s.mem (dirRootTailPosIdx e u o) ≠ e.poolCap - 1 - tSlot)
    (hp_oth : ∀ p' < e.poolCap, p' ≠ e.poolCap - 1 - tSlot →
      readPoolSlot e t.mem p' = readPoolSlot e s.mem p')
    (hd_oth : ∀ fidx < poolDirFields e, fidx ≠ dirRootTailPosIdx e uPut oPut →
      fidx ≠ dirTailOwnerRootIdx e tSlot → fidx ≠ dirTailOwnerOrdIdx e tSlot →
      fidx ≠ dirTUsedIdx → readDirField e t.mem fidx = readDirField e s.mem fidx) :
    readDirField e t.mem (dirRootTailPosIdx e u o) =
      readDirField e s.mem (dirRootTailPosIdx e u o) ∧
    readDirField e t.mem (dirTailOwnerRootIdx e (readDirField e s.mem (dirRootTailPosIdx e u o))) =
      readDirField e s.mem
        (dirTailOwnerRootIdx e (readDirField e s.mem (dirRootTailPosIdx e u o))) ∧
    readDirField e t.mem (dirTailOwnerOrdIdx e (readDirField e s.mem (dirRootTailPosIdx e u o))) =
      readDirField e s.mem (dirTailOwnerOrdIdx e (readDirField e s.mem (dirRootTailPosIdx e u o))) ∧
    readPoolSlot e t.mem (e.poolCap - 1 - readDirField e s.mem (dirRootTailPosIdx e u o)) =
      readPoolSlot e s.mem (e.poolCap - 1 - readDirField e s.mem (dirRootTailPosIdx e u o)) := by
  have hidx_old := rootPool_tailDirIdx_lt hu hord ht_old
  have hidx_put := rootPool_tailDirIdx_lt hu_put ho_put ht_put
  have := hidx_old.off_le_rtail
  have := hidx_old.rtail_lt_torOff
  have := hidx_old.torOff_le_tor
  have := hidx_old.tor_lt_tooOff
  have := hidx_old.tooOff_le_too
  have := hidx_put.off_le_rtail
  have := hidx_put.rtail_lt_torOff
  have := hidx_put.torOff_le_tor
  have := hidx_put.tor_lt_tooOff
  have := hidx_put.tooOff_le_too
  have := hidx_old.tu_lt_off
  refine ⟨hd_oth _ hidx_old.rtail (fun heq => huo_ne (dirRootTailPosIdx_inj hord ho_put heq))
      (by omega) (by omega) (by omega),
    hd_oth _ hidx_old.tor (by omega)
      (by
        dsimp only [dirTailOwnerRootIdx]
        omega)
      (by omega) (by omega),
    hd_oth _ hidx_old.too (by omega) (by omega)
      (by
        dsimp only [dirTailOwnerOrdIdx]
        omega)
      (by omega),
    hp_oth _ hp_lt hp_ne⟩

private theorem writeTailEntry_other_bwd {e : RootPoolEnv} {s t : Memory.State}
    {tSlot uPut oPut t' u' o' : ℕ} (hu' : u' < e.numRoots) (hord' : o' < 2 * e.slabSize)
    (hu_put : uPut < e.numRoots) (ho_put : oPut < 2 * e.slabSize)
    (ht' : t' < tailDirCap e) (ht_put : tSlot < tailDirCap e) (ht_ne : t' ≠ tSlot)
    (huo_ne : ¬(u' = uPut ∧ o' = oPut))
    (hd_oth : ∀ fidx < poolDirFields e, fidx ≠ dirRootTailPosIdx e uPut oPut →
      fidx ≠ dirTailOwnerRootIdx e tSlot → fidx ≠ dirTailOwnerOrdIdx e tSlot →
      fidx ≠ dirTUsedIdx → readDirField e t.mem fidx = readDirField e s.mem fidx) :
    readDirField e t.mem (dirTailOwnerRootIdx e t') =
      readDirField e s.mem (dirTailOwnerRootIdx e t') ∧
    readDirField e t.mem (dirTailOwnerOrdIdx e t') =
      readDirField e s.mem (dirTailOwnerOrdIdx e t') ∧
    readDirField e t.mem (dirRootTailPosIdx e u' o') =
      readDirField e s.mem (dirRootTailPosIdx e u' o') := by
  have hidx_old := rootPool_tailDirIdx_lt hu' hord' ht'
  have hidx_put := rootPool_tailDirIdx_lt hu_put ho_put ht_put
  have := hidx_old.off_le_rtail
  have := hidx_old.rtail_lt_torOff
  have := hidx_old.torOff_le_tor
  have := hidx_old.tor_lt_tooOff
  have := hidx_old.tooOff_le_too
  have := hidx_put.off_le_rtail
  have := hidx_put.rtail_lt_torOff
  have := hidx_put.torOff_le_tor
  have := hidx_put.tor_lt_tooOff
  have := hidx_put.tooOff_le_too
  have := hidx_old.tu_lt_off
  exact ⟨hd_oth _ hidx_old.tor (by omega)
      (by
        dsimp only [dirTailOwnerRootIdx]
        omega)
      (by omega) (by omega),
    hd_oth _ hidx_old.too (by omega) (by omega)
      (by
        dsimp only [dirTailOwnerOrdIdx]
        omega)
      (by omega),
    hd_oth _ hidx_old.rtail (fun heq => huo_ne (dirRootTailPosIdx_inj hord' ho_put heq))
      (by omega) (by omega) (by omega)⟩

/-- Parameter-free `O(1)` worst-case tail append `(u₁, ord) ↦ val` at `t_new = T_used`. -/
def poolRawTailInsertGenProg : RootPoolEnv × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | (e, (u₁, (ord, val))) => do
    let tNew ← readDirFieldGenProg (e, 1)
    writeTailEntryProg e tNew u₁ ord val (tNew + 1)

/-- Admissibility domain for `poolRawTailInsertGenProg`. -/
@[expose] def PoolRawTailInsertPre (w : ℕ) : RootPoolEnv × (ℕ × (ℕ × ℕ)) → Memory.State → Prop
  | (e, (u₁, (ord, val))), s =>
    ∃ totalBits V,
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      tailDirCap e ≤ 2 ^ e.ptrBits ∧
      u₁ < e.numRoots ∧
      ord < 2 * e.slabSize ∧
      val < V ∧
      readDirField e s.mem dirTUsedIdx < e.poolCap ∧
      readDirField e s.mem dirTUsedIdx + 1 < tailDirCap e

/-- `Memory.FramedTriple` specification for `poolRawTailInsertGenProg`. -/
theorem poolRawTailInsert_framedTriple {w totalBits V lowBound : ℕ} {e : RootPoolEnv}
    {active : ℕ → ℕ → Prop} {tVals : ℕ → ℕ → ℕ} {u₁ ord val : ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (htd_ptr : tailDirCap e ≤ 2 ^ e.ptrBits)
    (hraw : PoolRawTailRep V e (lowBound + 1) active tVals s.mem)
    (hu : u₁ < e.numRoots) (hord : ord < 2 * e.slabSize) (hval : val < V)
    (hnot : ¬active u₁ ord) :
    Memory.FramedTriple w s (poolRawTailInsertGenProg (e, (u₁, (ord, val)))) 22
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧
      PoolRawTailRep V e lowBound
        (fun u o => active u o ∨ (u = u₁ ∧ o = ord))
        (Function.update tVals u₁ (Function.update (tVals u₁) ord val)) t.mem ∧
      readDirField e t.mem dirTUsedIdx = readDirField e s.mem dirTUsedIdx + 1 ∧
      (∀ fidx < dirRootTailPosOff e, fidx ≠ dirTUsedIdx →
        readDirField e t.mem fidx = readDirField e s.mem fidx) ∧
      (∀ p < lowBound, readPoolSlot e t.mem p = readPoolSlot e s.mem p) ∧
      (∀ off width,
        (off + width ≤ e.dirBitOff ∨
          (e.dirBitOff + poolDirBits e ≤ off ∧ off + width ≤ e.valPoolBitOff) ∨
          e.valPoolBitOff + poolValBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem =
          readBitsAt e.streamBase off width w s.mem) := by
  have htu_lt := (rootPool_tailDirIdx_lt hu hord (Nat.lt_of_succ_lt hraw.tUsed_lt)).tu
  dsimp only [poolRawTailInsertGenProg]
  rw [show (22 : ℕ) = 2 + 20 from rfl]
  refine framed_readDir hv hfr htu_lt ?_
  have hlow := hraw.low_le
  have htu_lt_cap := hraw.tUsed_lt
  obtain ⟨_, _, _, _, h1, h2, h3, h4, h5, h6⟩ :=
    rootPool_tailDirIdx_lt hu hord (Nat.lt_of_succ_lt htu_lt_cap)
  refine (writeTailEntry_framedTriple hv hwf hfr htd_ptr hu hord hval
    (tSlot := readDirField e s.mem dirTUsedIdx) (newTUsed := readDirField e s.mem dirTUsedIdx + 1)
    (by omega) (by omega) (by omega)).mono le_rfl fun _ t
    ⟨hfr_t, hp_new, hp_oth, htp_new, htr_new, hto_new, htu_t, hd_oth, hdis⟩ => ?_
  refine ⟨hfr_t, ⟨by omega, ?_, ?_, ?_⟩, htu_t, ?_, ?_, hdis⟩
  · rintro u o (hao | ⟨rfl, rfl⟩)
    · obtain ⟨hu', hord', hv'⟩ := hraw.active_bounds u o hao
      have hne : ¬(u = u₁ ∧ o = ord) := fun ⟨h1, h2⟩ => hnot (h1 ▸ h2 ▸ hao)
      rcases eq_or_ne u u₁ with rfl | hu_ne
      · have ho_ne : o ≠ ord := fun ho => hnot (ho ▸ hao)
        rw [Function.update_self, Function.update_of_ne ho_ne]
        exact ⟨hu', hord', hv'⟩
      · rw [Function.update_of_ne hu_ne]
        exact ⟨hu', hord', hv'⟩
    · rw [Function.update_self, Function.update_self]
      exact ⟨hu, hord, hval⟩
  · rintro u o (hao | ⟨rfl, rfl⟩)
    · obtain ⟨hu', hord', _⟩ := hraw.active_bounds u o hao
      obtain ⟨ht_old, htr_old, hto_old, hpv_old⟩ := hraw.tail_fwd u o hao
      have hne : ¬(u = u₁ ∧ o = ord) := fun ⟨h1, h2⟩ => hnot (h1 ▸ h2 ▸ hao)
      obtain ⟨heq_rt, heq_tor, heq_too, heq_pv⟩ := writeTailEntry_other_fwd hu' hord' hu hord
        (ht_old.trans (Nat.lt_of_succ_lt htu_lt_cap)) (Nat.lt_of_succ_lt htu_lt_cap)
        hne (by omega) (by omega) hp_oth hd_oth
      rw [heq_rt, htu_t, heq_tor, heq_too, heq_pv, hpv_old]
      refine ⟨by omega, htr_old, hto_old, ?_⟩
      rcases eq_or_ne u u₁ with rfl | hu_ne
      · have ho_ne : o ≠ ord := fun ho => hne ⟨rfl, ho⟩
        rw [Function.update_self, Function.update_of_ne ho_ne]
      · rw [Function.update_of_ne hu_ne]
    · rw [htp_new, htu_t, htr_new, hto_new, hp_new, Function.update_self, Function.update_self]
      exact ⟨Nat.lt_succ_self _, rfl, rfl, rfl⟩
  · intro t' ht'
    rw [htu_t] at ht'
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with hlt | rfl
    · obtain ⟨hao, htp_old⟩ := hraw.tail_bwd t' hlt
      obtain ⟨hu', hord', _⟩ := hraw.active_bounds _ _ hao
      obtain ⟨heq_tor, heq_too, heq_rt⟩ := writeTailEntry_other_bwd hu' hord' hu hord
        (hlt.trans (Nat.lt_of_succ_lt htu_lt_cap)) (Nat.lt_of_succ_lt htu_lt_cap) (by omega)
        (fun ⟨h1, h2⟩ => hnot (h1 ▸ h2 ▸ hao)) hd_oth
      rw [heq_tor, heq_too, heq_rt]
      exact ⟨Or.inl hao, htp_old⟩
    · rw [htr_new, hto_new, htp_new]
      exact ⟨Or.inr ⟨rfl, rfl⟩, rfl⟩
  · exact fun fidx hf hne => hd_oth fidx (by omega) (by omega) (by omega) (by omega) hne
  · exact fun p hp => hp_oth p (by omega) (by omega)

/-- Uniform parameter-free `Realizes .exact` certificate for `poolRawTailInsertGenProg`. -/
theorem realizes_poolRawTailInsertGen :
    Realizes .exact poolRawTailInsertGenProg WordEncoding.encode WordEncoding.encode
      PoolRawTailInsertPre (fun _ _ => 0) := by
  realize [realizes_readDirFieldGen, realizes_writePoolSlotGen, realizes_writeDirFieldGen]
  all_goals
    rcases d with ⟨e, ⟨u₁, ⟨ord, val⟩⟩⟩
    obtain ⟨totalBits, V, hv, hfr, htd_ptr, hu, hord, hval, ht_pc, ht_cap⟩ := h
    have hg := rootPool_tail_geom_lt hv (Nat.lt_of_le_of_lt (Nat.zero_le u₁) hu)
    have hidx := rootPool_tailDirIdx_lt hu hord (Nat.lt_of_succ_lt ht_cap)
    have hpc_w : e.poolCap < 2 ^ w := by
      have h6 := rootPool_coord_fit hwords 6
      rw [encRootPoolEnv_coord_6] at h6
      exact h6
    have hm_t : u₁ * (2 * e.slabSize) + ord < e.numRoots * (2 * e.slabSize) := by stride_omega
    have hval_w : val < 2 ^ w :=
      (hval.trans_le hv.hV_vb).trans_le (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hv.hval_w)
    have hptr := rootPool_tailEntry_ptr_lt hv.hslab htd_ptr hu hord (Nat.lt_of_succ_lt ht_cap)
    have hptr1 := rootPool_tailEntry_ptr_lt hv.hslab htd_ptr hu hord ht_cap
    have hoff := rootPool_tail_off_eq e hv.hslab
    dsimp only [ReadDirFieldPre, WritePoolSlotPre, WriteDirFieldPre, Fits] at *
    try rw [clientState_readDirFieldGenProg] at *
    try simp only [clientResult_readDirFieldGenProg] at *
    obtain ⟨hpow, hnr_w, h2K_w, h2nr_w, h1_w, hg6⟩ := rootPool_tail_w_bounds hv (by omega) hg
    obtain ⟨hg1, hg2, hg3, hg4, hg5, _, hg7⟩ := hg
    try rw [hoff.rtOff] at *
    try rw [hoff.torOff] at *
    try rw [hoff.tooOff] at *
    obtain ⟨htu_f, hrt_f, htor_f, htoo_f, _⟩ := hidx
    dsimp only [dirTUsedIdx, dirRootTailPosIdx, dirTailOwnerRootIdx, dirTailOwnerOrdIdx] at *
    first
    | exact ⟨totalBits, V, hv, hfr, htu_f⟩
    | exact ⟨totalBits, V, hv, hfr, by omega, hval⟩
    | (refine ⟨totalBits, V, hv, ?_, ?_, ?_⟩
       · repeat (first | exact hfr | refine le_trans ?_ (frontier_le_clientState _ _))
       · first | exact hrt_f | exact htor_f | exact htoo_f | exact htu_f
       · first | exact hptr.t_lt | exact hptr.u_lt | exact hptr.ord_lt | exact hptr1.t_lt)
    | omega

/-! ## Section 3: `rawTailSwapTopGenProg` and `poolRawTailRemoveGenProg` -/

private structure RawTailSwapArgs where
  env : RootPoolEnv
  vRem : ℕ
  tRem : ℕ
  tTop : ℕ

private word_enc_structure encRawTailSwapArgs : RawTailSwapArgs where
  env : encRootPoolEnv, vRem : wordWords, tRem : wordWords, tTop : wordWords

private instance : WordEncoding RawTailSwapArgs := ⟨13, encRawTailSwapArgs⟩

private def rawTailSwapTopGenProg : RawTailSwapArgs → Memory.Prog ℕ
  | ⟨e, vRem, tRem, tTop⟩ => do
    let mrs ← pure (e.tableCap1 / e.slabSize + 1)
    let mps ← pure (e.poolCap / e.slabSize + 1)
    let offTP ← pure (2 + e.numRoots + e.numRoots * mrs + 2 * mps)
    let offTR ← pure (offTP + e.numRoots * (2 * e.slabSize))
    let offTO ← pure (offTR + (2 * e.numRoots * e.slabSize + 2))
    let uTop ← readDirFieldGenProg (e, offTR + tTop)
    let oTop ← readDirFieldGenProg (e, offTO + tTop)
    let vTop ← readPoolSlotGenProg (e, e.poolCap - 1 - tTop)
    writeTailEntryProg e tRem uTop oTop vTop tTop
    pure vRem

private def RawTailSwapTopPre (w : ℕ) : RawTailSwapArgs → Memory.State → Prop
  | ⟨e, vRem, tRem, tTop⟩, s =>
    ∃ (totalBits V lowBound : ℕ) (active : ℕ → ℕ → Prop) (tVals : ℕ → ℕ → ℕ),
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      tailDirCap e ≤ 2 ^ e.ptrBits ∧
      PoolRawTailRep V e lowBound active tVals s.mem ∧
      vRem < 2 ^ w ∧
      tRem < tTop ∧
      tTop + 1 = readDirField e s.mem dirTUsedIdx

private theorem rawTailSwapTop_framedTriple {w totalBits V lowBound : ℕ} {e : RootPoolEnv}
    {active : ℕ → ℕ → Prop} {tVals : ℕ → ℕ → ℕ} {u₁ ord vRem tRem tTop : ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (htd_ptr : tailDirCap e ≤ 2 ^ e.ptrBits)
    (hraw : PoolRawTailRep V e lowBound active tVals s.mem)
    (hact : active u₁ ord) (ht_rem : readDirField e s.mem (dirRootTailPosIdx e u₁ ord) = tRem)
    (hlt : tRem < tTop) (htop : tTop + 1 = readDirField e s.mem dirTUsedIdx) :
    Memory.FramedTriple w s (rawTailSwapTopGenProg ⟨e, vRem, tRem, tTop⟩) 26
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun r t =>
      r = vRem ∧
      t.frontier = s.frontier ∧
      PoolRawTailRep V e (lowBound + 1) (fun u o => active u o ∧ ¬(u = u₁ ∧ o = ord)) tVals
        t.mem ∧
      readDirField e t.mem dirTUsedIdx + 1 = readDirField e s.mem dirTUsedIdx ∧
      (∀ fidx < dirRootTailPosOff e, fidx ≠ dirTUsedIdx →
        readDirField e t.mem fidx = readDirField e s.mem fidx) ∧
      (∀ p < lowBound + 1, readPoolSlot e t.mem p = readPoolSlot e s.mem p) ∧
      (∀ off width,
        (off + width ≤ e.dirBitOff ∨
          (e.dirBitOff + poolDirBits e ≤ off ∧ off + width ≤ e.valPoolBitOff) ∨
          e.valPoolBitOff + poolValBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem =
          readBitsAt e.streamBase off width w s.mem) := by
  have hlow := hraw.low_le
  have htu_lt_cap := hraw.tUsed_lt
  obtain ⟨hact_top, htp_top⟩ := hraw.tail_bwd tTop (by omega)
  obtain ⟨hu_top, ho_top, hval_top⟩ := hraw.active_bounds _ _ hact_top
  obtain ⟨_, _, _, hpv_top⟩ := hraw.tail_fwd _ _ hact_top
  rw [htp_top] at hpv_top
  obtain ⟨_, _, htor, htoo, h5, h6, h7, h8, h9, h10⟩ :=
    rootPool_tailDirIdx_lt hu_top ho_top (t := tTop) (by omega)
  have hoff := rootPool_tail_off_eq e hv.hslab
  dsimp only [rawTailSwapTopGenProg]
  rw [pure_bind, pure_bind, pure_bind, pure_bind, pure_bind, hoff.rtOff, hoff.torOff, hoff.tooOff,
    show dirTailOwnerRootOff e + tTop = dirTailOwnerRootIdx e tTop from rfl,
    show dirTailOwnerOrdOff e + tTop = dirTailOwnerOrdIdx e tTop from rfl,
    show (26 : ℕ) = 2 + (2 + (2 + (20 + 0))) from rfl]
  refine framed_readDir hv hfr htor (framed_readDir hv hfr htoo
    (framed_readPool hv hfr (by omega : e.poolCap - 1 - tTop < e.poolCap) ?_))
  refine ((writeTailEntry_framedTriple hv hwf hfr htd_ptr hu_top ho_top
    (hpv_top ▸ hval_top) (by omega) (by omega) (by omega)).mono le_rfl
    fun _ t ⟨hfr_t, hp_new, hp_oth, htp_new, htr_new, hto_new, htu_t', hd_oth, hdis⟩ =>
      FramedTriple.pure ?_).bind.frame_mono (Set.union_empty _).subset
  refine ⟨rfl, hfr_t, ⟨by omega,
    fun _ _ ⟨hao, _⟩ => hraw.active_bounds _ _ hao, ?_, ?_⟩, by omega,
    fun fidx hf hne => hd_oth fidx (by omega) (by omega)
      (show fidx ≠ dirTailOwnerRootOff e + tRem by omega)
      (show fidx ≠ dirTailOwnerOrdOff e + tRem by omega) hne,
    fun p hp => hp_oth p (by omega) (by omega), hdis⟩
  · rintro u o ⟨hao, hne⟩
    obtain ⟨hu', hord', _⟩ := hraw.active_bounds u o hao
    obtain ⟨ht_old, htr_old, hto_old, hpv_old⟩ := hraw.tail_fwd u o hao
    by_cases htop_uo : u = readDirField e s.mem (dirTailOwnerRootIdx e tTop) ∧
        o = readDirField e s.mem (dirTailOwnerOrdIdx e tTop)
    · rcases htop_uo with ⟨rfl, rfl⟩
      rw [htp_new, htu_t', htr_new, hto_new, hp_new, hpv_top]
      exact ⟨hlt, rfl, rfl, rfl⟩
    · have hne_tRem := ht_rem ▸ hraw.tailPos_ne hao hact hne
      have hne_tTop := htp_top ▸ hraw.tailPos_ne hao hact_top htop_uo
      obtain ⟨heq_rt, heq_tor, heq_too, heq_pv⟩ := writeTailEntry_other_fwd hu' hord' hu_top ho_top
        (by omega) (by omega) htop_uo (by omega) (by omega) hp_oth hd_oth
      rw [heq_rt, htu_t', heq_tor, heq_too, heq_pv, hpv_old]
      exact ⟨by omega, htr_old, hto_old, rfl⟩
  · intro t' ht'
    rw [htu_t'] at ht'
    rcases eq_or_ne t' tRem with rfl | hne_rem
    · rw [htr_new, hto_new, htp_new]
      exact ⟨⟨hact_top, fun ⟨h1, h2⟩ =>
        absurd (htp_top.symm.trans (by rw [h1, h2, ht_rem])) (by omega)⟩, rfl⟩
    · obtain ⟨hao, htp_old⟩ := hraw.tail_bwd t' (by omega)
      obtain ⟨hu', hord', _⟩ := hraw.active_bounds _ _ hao
      obtain ⟨heq_tor, heq_too, heq_rt⟩ := writeTailEntry_other_bwd hu' hord' hu_top ho_top
        (by omega) (by omega) hne_rem
        (fun ⟨h1, h2⟩ => absurd (htp_old.symm.trans (by rw [h1, h2, htp_top])) (by omega)) hd_oth
      rw [heq_tor, heq_too, heq_rt]
      exact ⟨⟨hao, fun ⟨h1, h2⟩ => hne_rem (by rw [← htp_old, h1, h2, ht_rem])⟩, htp_old⟩

private theorem realizes_rawTailSwapTopGen :
    Realizes .exact rawTailSwapTopGenProg WordEncoding.encode WordEncoding.encode
      RawTailSwapTopPre (fun _ _ => 0) := by
  realize [realizes_readDirFieldGen, realizes_readPoolSlotGen,
    realizes_writePoolSlotGen, realizes_writeDirFieldGen]
  all_goals
    rcases d with ⟨e, vRem, tRem, tTop⟩
    obtain ⟨totalBits, V, lowBound, active, tVals, hv, hfr, htd_ptr, hraw, hvRem_w, hlt_top,
      htTop_eq⟩ := h
    obtain ⟨hact_top, htp_top⟩ := hraw.tail_bwd tTop (by omega)
    obtain ⟨hu_top, ho_top, hval_top⟩ := hraw.active_bounds _ _ hact_top
    obtain ⟨_, _, _, hpv_top⟩ := hraw.tail_fwd _ _ hact_top
    have htu_lt_cap := hraw.tUsed_lt
    have hg := rootPool_tail_geom_lt hv (Nat.lt_of_le_of_lt (Nat.zero_le _) hu_top)
    have hidx := rootPool_tailDirIdx_lt hu_top ho_top (t := tTop) (by omega)
    have hidx_rem := rootPool_tailDirIdx_lt hu_top ho_top (t := tRem) (by omega)
    have hpc_w : e.poolCap < 2 ^ w := by
      have h6 : Fits w (encRawTailSwapArgs ⟨e, vRem, tRem, tTop⟩ 6) := hwords 6
      rwa [encRawTailSwapArgs_coord_6] at h6
    have hlow := hraw.low_le
    have hoff := rootPool_tail_off_eq e hv.hslab
    have hm_top : readDirField e s.mem (dirTailOwnerRootIdx e tTop) * (2 * e.slabSize) +
        readDirField e s.mem (dirTailOwnerOrdIdx e tTop) < e.numRoots * (2 * e.slabSize) :=
      by stride_omega
    have hptr := rootPool_tailEntry_ptr_lt hv.hslab htd_ptr hu_top ho_top (t := tRem) (by omega)
    have hptr_top := rootPool_tailEntry_ptr_lt hv.hslab htd_ptr hu_top ho_top
      (t := tTop) (by omega)
    have hvTop_lt : readPoolSlot e s.mem (e.poolCap - 1 - tTop) < V := htp_top ▸ hpv_top ▸ hval_top
    have hvTop_w : readPoolSlot e s.mem (e.poolCap - 1 - tTop) < 2 ^ w :=
      (hvTop_lt.trans_le hv.hV_vb).trans_le (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hv.hval_w)
    dsimp only [ReadDirFieldPre, ReadPoolSlotPre, WritePoolSlotPre, WriteDirFieldPre, Fits] at *
    try rw [hoff.rtOff] at *
    try rw [hoff.torOff] at *
    try rw [hoff.tooOff] at *
    repeat (rw [clientState_readDirFieldGenProg] at *)
    try simp only [clientResult_readDirFieldGenProg] at *
    try rw [clientState_readPoolSlotGenProg e (e.poolCap - 1 - tTop) s hv hfr (by omega)] at *
    try simp only [clientResult_readPoolSlotGenProg e (e.poolCap - 1 - tTop) s hv hfr
      (by omega)] at *
    obtain ⟨hpow, hnr_w, h2K_w, h2nr_w, h1_w, hg6⟩ := rootPool_tail_w_bounds hv (by omega) hg
    obtain ⟨hg1, hg2, hg3, hg4, hg5, _, hg7⟩ := hg
    obtain ⟨htu_f, hrt_f, htor_f, htoo_f, _⟩ := hidx
    obtain ⟨_, _, hr_tor, hr_too, _⟩ := hidx_rem
    dsimp only [dirTUsedIdx, dirRootTailPosIdx, dirTailOwnerRootIdx, dirTailOwnerOrdIdx] at *
    first
    | exact ⟨totalBits, V, hv, hfr, htor_f⟩
    | exact ⟨totalBits, V, hv, hfr, htoo_f⟩
    | exact ⟨totalBits, V, hv, hfr, by omega⟩
    | (refine ⟨totalBits, V, hv, ?_, ?_, ?_⟩
       · repeat (first | exact hfr | refine le_trans ?_ (frontier_le_clientState _ _))
       · first | exact hrt_f | exact hr_tor | exact hr_too | exact htu_f
       · first | exact hptr.t_lt | exact hptr.u_lt | exact hptr.ord_lt | exact hptr_top.t_lt)
    | omega

/-- Parameter-free `O(1)` worst-case tail removal returning `tVals u₁ ord` and swapping the last
tail entry `T_used - 1` into `tRem` when `tRem < T_used - 1`. -/
def poolRawTailRemoveGenProg : RootPoolEnv × (ℕ × ℕ) → Memory.Prog ℕ
  | (e, (u₁, ord)) => do
    let mrs ← pure (e.tableCap1 / e.slabSize + 1)
    let mps ← pure (e.poolCap / e.slabSize + 1)
    let offTP ← pure (2 + e.numRoots + e.numRoots * mrs + 2 * mps)
    let tU ← readDirFieldGenProg (e, 1)
    let tTop ← pure (tU - 1)
    let tRem ← readDirFieldGenProg (e, offTP + u₁ * (2 * e.slabSize) + ord)
    let vRem ← readPoolSlotGenProg (e, e.poolCap - 1 - tRem)
    if tRem < tTop then
      rawTailSwapTopGenProg ⟨e, vRem, tRem, tTop⟩
    else
      writeDirFieldGenProg (e, (1, tTop))
      pure vRem

/-- Admissibility domain for `poolRawTailRemoveGenProg`. -/
@[expose] def PoolRawTailRemovePre (w : ℕ) : RootPoolEnv × (ℕ × ℕ) → Memory.State → Prop
  | (e, (u₁, ord)), s =>
    ∃ totalBits V lowBound active tVals,
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      tailDirCap e ≤ 2 ^ e.ptrBits ∧
      PoolRawTailRep V e lowBound active tVals s.mem ∧
      active u₁ ord

/-- `Memory.FramedTriple` specification for `poolRawTailRemoveGenProg`. -/
theorem poolRawTailRemove_framedTriple {w totalBits V lowBound : ℕ} {e : RootPoolEnv}
    {active : ℕ → ℕ → Prop} {tVals : ℕ → ℕ → ℕ} {u₁ ord : ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (htd_ptr : tailDirCap e ≤ 2 ^ e.ptrBits)
    (hraw : PoolRawTailRep V e lowBound active tVals s.mem) (hact : active u₁ ord) :
    Memory.FramedTriple w s (poolRawTailRemoveGenProg (e, (u₁, ord))) 32
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun r t =>
      r = tVals u₁ ord ∧
      t.frontier = s.frontier ∧
      PoolRawTailRep V e (lowBound + 1) (fun u o => active u o ∧ ¬(u = u₁ ∧ o = ord)) tVals
        t.mem ∧
      readDirField e t.mem dirTUsedIdx + 1 = readDirField e s.mem dirTUsedIdx ∧
      (∀ fidx < dirRootTailPosOff e, fidx ≠ dirTUsedIdx →
        readDirField e t.mem fidx = readDirField e s.mem fidx) ∧
      (∀ p < lowBound + 1, readPoolSlot e t.mem p = readPoolSlot e s.mem p) ∧
      (∀ off width,
        (off + width ≤ e.dirBitOff ∨
          (e.dirBitOff + poolDirBits e ≤ off ∧ off + width ≤ e.valPoolBitOff) ∨
          e.valPoolBitOff + poolValBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem =
          readBitsAt e.streamBase off width w s.mem) := by
  obtain ⟨hu, hord, _⟩ := hraw.active_bounds u₁ ord hact
  obtain ⟨ht_rem, _, _, hpv_rem⟩ := hraw.tail_fwd u₁ ord hact
  have hlow := hraw.low_le
  have htu_lt_cap := hraw.tUsed_lt
  have hidx := rootPool_tailDirIdx_lt hu hord (ht_rem.trans (Nat.lt_of_succ_lt htu_lt_cap))
  have hoff := rootPool_tail_off_eq e hv.hslab
  dsimp only [poolRawTailRemoveGenProg]
  rw [pure_bind, pure_bind, pure_bind, hoff.rtOff,
    show readDirFieldGenProg (e, 1) = readDirFieldGenProg (e, dirTUsedIdx) from rfl,
    show dirRootTailPosOff e + u₁ * (2 * e.slabSize) + ord = dirRootTailPosIdx e u₁ ord from rfl,
    show (32 : ℕ) = 2 + (2 + (2 + 26)) from rfl]
  refine framed_readDir hv hfr hidx.tu ?_
  rw [pure_bind]
  refine framed_readDir hv hfr hidx.rtail (framed_readPool hv hfr (by omega) ?_)
  rw [hpv_rem]
  refine Memory.FramedTriple.ite (fun hlt => ?_) (fun hlt => ?_)
  · exact rawTailSwapTop_framedTriple hv hwf hfr htd_ptr hraw hact rfl hlt (by omega)
  · have htu_ptr := (rootPool_tailEntry_ptr_lt hv.hslab htd_ptr hu hord
      (t := readDirField e s.mem dirTUsedIdx - 1) (by omega)).t_lt
    refine ((((writeDirField_framedTriple hv hwf hfr hidx.tu htu_ptr).mono le_rfl
      fun _ t ⟨hfr_t, htu_t, hd_oth, hp_oth, hdis⟩ => FramedTriple.pure ?_).bind_same
        (c₂ := 0)).mono (by omega : 4 + 0 ≤ 26) fun _ _ h => h)
    refine ⟨rfl, hfr_t, ⟨by omega,
      fun _ _ ⟨hao, _⟩ => hraw.active_bounds _ _ hao, ?_, ?_⟩, by omega,
      fun fidx hf hne => hd_oth fidx hne, fun p hp => hp_oth p (by omega), fun off width hd => ?_⟩
    · rintro u o ⟨hao, hne⟩
      obtain ⟨hu', hord', _⟩ := hraw.active_bounds u o hao
      obtain ⟨ht_old, htr_old, hto_old, hpv_old⟩ := hraw.tail_fwd u o hao
      obtain ⟨hd_rt, hd_tor, hd_too⟩ := tailDirIdx_ne_tUsed e u o
        (readDirField e s.mem (dirRootTailPosIdx e u o))
      rw [hd_oth _ hd_rt, htu_t, hd_oth _ hd_tor, hd_oth _ hd_too, hp_oth _ (by omega), hpv_old]
      have hne_rem := hraw.tailPos_ne hao hact hne
      exact ⟨by omega, htr_old, hto_old, rfl⟩
    · intro t' ht'
      rw [htu_t] at ht'
      obtain ⟨hao, htp_old⟩ := hraw.tail_bwd t' (by omega)
      obtain ⟨hu', hord', _⟩ := hraw.active_bounds _ _ hao
      obtain ⟨hd_rt, hd_tor, hd_too⟩ := tailDirIdx_ne_tUsed e
        (readDirField e s.mem (dirTailOwnerRootIdx e t'))
        (readDirField e s.mem (dirTailOwnerOrdIdx e t')) t'
      rw [hd_oth _ hd_tor, hd_oth _ hd_too, hd_oth _ hd_rt]
      exact ⟨⟨hao, fun ⟨h1, h2⟩ =>
        absurd (htp_old.symm.trans (by rw [h1, h2])) (by omega)⟩, htp_old⟩
    · exact hdis off width (hd.elim Or.inl (fun h2 => h2.elim (fun ⟨h2, _⟩ => Or.inr h2)
        fun h3 => Or.inr (hv.hdir_val.trans (le_trans (Nat.le_add_right _ _) h3))))

/-- Uniform parameter-free `Realizes .exact` certificate for `poolRawTailRemoveGenProg`. -/
theorem realizes_poolRawTailRemoveGen :
    Realizes .exact poolRawTailRemoveGenProg WordEncoding.encode WordEncoding.encode
      PoolRawTailRemovePre (fun _ _ => 0) := by
  realize [realizes_readDirFieldGen, realizes_readPoolSlotGen, realizes_rawTailSwapTopGen,
    realizes_writeDirFieldGen]
  all_goals
    rcases d with ⟨e, ⟨u₁, ord⟩⟩
    obtain ⟨totalBits, V, lowBound, active, tVals, hv, hfr, htd_ptr, hraw, hact⟩ := h
    obtain ⟨hu, hord, hval_rem⟩ := hraw.active_bounds u₁ ord hact
    obtain ⟨ht_rem, _, _, hpv_rem⟩ := hraw.tail_fwd u₁ ord hact
    have hg := rootPool_tail_geom_lt hv (Nat.lt_of_le_of_lt (Nat.zero_le u₁) hu)
    have hidx := rootPool_tailDirIdx_lt hu hord (ht_rem.trans (Nat.lt_of_succ_lt hraw.tUsed_lt))
    have hpc_w : e.poolCap < 2 ^ w := by
      have h6 := rootPool_coord_fit hwords 6
      rw [encRootPoolEnv_coord_6] at h6
      exact h6
    have hlow := hraw.low_le
    have hoff := rootPool_tail_off_eq e hv.hslab
    have hm_t : u₁ * (2 * e.slabSize) + ord < e.numRoots * (2 * e.slabSize) := by stride_omega
    have hptr := rootPool_tailEntry_ptr_lt hv.hslab htd_ptr hu hord
      ((Nat.sub_le _ 1).trans_lt (Nat.lt_of_succ_lt hraw.tUsed_lt))
    have hvRem_w : readPoolSlot e s.mem
        (e.poolCap - 1 - readDirField e s.mem (dirRootTailPosIdx e u₁ ord)) < 2 ^ w := by
      rw [hpv_rem]
      exact (hval_rem.trans_le hv.hV_vb).trans_le
        (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hv.hval_w)
    dsimp only [ReadDirFieldPre, ReadPoolSlotPre, RawTailSwapTopPre, WriteDirFieldPre, Fits] at *
    try rw [hoff.rtOff] at *
    repeat (rw [clientState_readDirFieldGenProg] at *)
    try simp only [clientResult_readDirFieldGenProg] at *
    obtain ⟨htu_f, hrt_f, _, _, _⟩ := hidx
    dsimp only [dirTUsedIdx, dirRootTailPosIdx, dirTailOwnerRootIdx, dirTailOwnerOrdIdx] at *
    try rw [clientState_readPoolSlotGenProg e
      (e.poolCap - 1 - readDirField e s.mem (dirRootTailPosOff e + u₁ * (2 * e.slabSize) + ord))
      s hv hfr (by omega)] at *
    try simp only [clientResult_readPoolSlotGenProg e
      (e.poolCap - 1 - readDirField e s.mem (dirRootTailPosOff e + u₁ * (2 * e.slabSize) + ord))
      s hv hfr (by omega)] at *
    obtain ⟨hpow, _, h2K_w, h2nr_w, h1_w, hg6⟩ := rootPool_tail_w_bounds hv (by omega) hg
    obtain ⟨hg1, hg2, hg3, hg4, hg5, _, hg7⟩ := hg
    first
    | exact ⟨totalBits, V, hv, hfr, htu_f⟩
    | exact ⟨totalBits, V, hv, hfr, hrt_f⟩
    | exact ⟨totalBits, V, hv, hfr, by omega⟩
    | exact ⟨totalBits, V, lowBound, active, tVals, hv, hfr, htd_ptr, hraw, hvRem_w,
        by assumption, by omega⟩
    | exact ⟨totalBits, V, hv, hfr, htu_f, hptr.t_lt⟩
    | omega

/-! ## Section 4: Non-vacuity witness -/

private def sampleTailEnv : RootPoolEnv :=
  { w := 64, streamBase := 0, dirBitOff := 0, valPoolBitOff := 100, numRoots := 1,
    tableCap1 := 2, poolCap := 2, slabSize := 2, ptrBits := 4, valBits := 4 }

private example :
    ∃ (e : RootPoolEnv) (s0 : Memory.State),
      PoolRawTailInsertPre 64 (e, (0, (0, 9))) s0 ∧ Memory.WellFormed 64 s0 ∧
        let s1 := (Memory.spec 64).clientState s0 (poolRawTailInsertGenProg (e, (0, (0, 9))))
        PoolRawTailRemovePre 64 (e, (0, 0)) s1 ∧
          s1.mem ≠ s0.mem ∧
          ((Memory.spec 64).clientState s1 (poolRawTailRemoveGenProg (e, (0, 0)))).mem 4 = 77 ∧
          (Memory.spec 64).clientResult s1 (poolRawTailRemoveGenProg (e, (0, 0))) = 9 := by
  let s0 : Memory.State := { mem := fun a => if a = 4 then 77 else 0, frontier := 5 }
  have hwf0 : Memory.WellFormed 64 s0 := ⟨by decide, fun a => by
    dsimp only [s0]
    split_ifs <;> decide⟩
  have hv0 : RootPoolEnvValid 64 112 16 sampleTailEnv :=
    ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide⟩
  have hfr0 : sampleTailEnv.streamBase + packedWords 112 1 64 ≤ s0.frontier := by decide
  have htd0 : tailDirCap sampleTailEnv ≤ 2 ^ sampleTailEnv.ptrBits := by decide
  have hd1 : readDirField sampleTailEnv s0.mem dirTUsedIdx = 0 := by decide
  have hraw0 : PoolRawTailRep 16 sampleTailEnv 1 (fun _ _ => False) (fun _ _ => 0) s0.mem :=
    { low_le := by decide
      active_bounds := fun _ _ h => False.elim h
      tail_fwd := fun _ _ h => False.elim h
      tail_bwd := fun t ht => by omega }
  have hft_ins := poolRawTailInsert_framedTriple (u₁ := 0) (ord := 0) (val := 9)
    hv0 hwf0 hfr0 htd0 hraw0 (by decide) (by decide) (by decide) (fun h => h)
  obtain ⟨hfr1, hraw1, htu1, _, _, hdis1⟩ := hft_ins.post
  have hwf1 : Memory.WellFormed 64
      ((Memory.spec 64).clientState s0 (poolRawTailInsertGenProg (sampleTailEnv, (0, (0, 9))))) :=
    (hft_ins.wellFormed hwf0).post.2
  have hfr1_le : sampleTailEnv.streamBase + packedWords 112 1 64 ≤
      ((Memory.spec 64).clientState s0
        (poolRawTailInsertGenProg (sampleTailEnv, (0, (0, 9))))).frontier := hfr1 ▸ hfr0
  have hft_rem := poolRawTailRemove_framedTriple hv0 hwf1 hfr1_le htd0 hraw1
    (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨hres, hfr2, _, _, _, _, _⟩ := hft_rem.post
  have hpres : ((Memory.spec 64).clientState
      ((Memory.spec 64).clientState s0 (poolRawTailInsertGenProg (sampleTailEnv, (0, (0, 9)))))
      (poolRawTailRemoveGenProg (sampleTailEnv, (0, 0)))).mem 4 = 77 := by
    rw [Memory.FramedTriple.mem_eq_of_frontier_eq hft_rem hfr2 4 (by decide),
      Memory.FramedTriple.mem_eq_of_frontier_eq hft_ins hfr1 4 (by decide)]
    decide
  refine ⟨sampleTailEnv, s0, ⟨112, 16, hv0, hfr0, htd0, by decide, by decide, by decide,
    by decide, by decide⟩, hwf0,
    ⟨112, 16, 0, _, _, hv0, hfr1_le, htd0, hraw1, Or.inr ⟨rfl, rfl⟩⟩, fun hm => ?_, hpres,
    hres.trans (by rw [Function.update_self, Function.update_self])⟩
  rw [hm, hd1] at htu1
  exact absurd htu1 (by decide)

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool

end

