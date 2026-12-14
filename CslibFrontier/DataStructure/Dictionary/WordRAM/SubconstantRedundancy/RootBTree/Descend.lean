/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.Base
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg.Cost
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Ring

/-!
# Bitstream-Backed SWAR B+-Tree Root Setup and Proactive-Split Descent

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024],
[arXiv:2310.20536v1, Section 5.2](https://arxiv.org/html/2310.20536v1#S5)).
Compiles the proactive-splitting top-down phases of `btreeInsert` (`SuccinctWhpSwarBTree`) atop
`RootBTree.Base` into parameter-free (`¬ReadsWidth`) `Memory.Prog` subroutines with
`Memory.FramedTriple` (preserving frontier, outside memory, and intra-stream disjoint bits) and
`Realizes .exact` certificates for downstream root-B-tree callers under `#5349`: empty-root setup
(`ensureRootSliceGenProg`), root splitting (`splitRootIfFullGenProg`), and bounded descent
(`descendSplitLoopProg`).

## Implementation notes

* Shared slice/node geometry, `BitAccessPre`, and `Fits` helpers (`slice_header_lt_totalBits`,
  `disjoint_slice_imp_disjoint_node`, `node_field_fits`, etc.) are reused from `RootBTree.Base`;
  shared B+-tree bounds (`splitFullNode_bits_lt`, `rootValsWord_lt`, `splitFullChild_next_valid`)
  are reused from `SuccinctWhpSwarBTreeSpec`.
* `WriteSplitFourArgs` and `DescendSplitChildArgs` wrap split-write and step-split inputs as
  named `word_enc_structure` records, avoiding nested homogeneous `ℕ` tuples and depth-`≥ 2`
  projections.

## Main definitions

* `RootBTree.ensureRootSliceGenProg`, `RootBTree.splitRootIfFullGenProg`,
  `RootBTree.SplitRootIfFullPre`, `RootBTree.descendSplitLoopProg`,
  `RootBTree.DescendSplitLoopPre`: root setup, proactive root split, and descent programs/domains.

## Main results

* `RootBTree.ensureRootSliceGenProg_framedTriple`, `RootBTree.realizes_ensureRootSliceGen`,
  `RootBTree.ensureRootSlice_rep`: framed spec (`cost ≤ 22`), `Realizes .exact`, and
  representation preservation for `ensureRootSliceGenProg`.
* `RootBTree.splitRootIfFullGenProg_framedTriple`, `RootBTree.realizes_splitRootIfFullGen`,
  `RootBTree.descendSplitLoopProg_framedTriple`, `RootBTree.realizes_descendSplitLoop`:
  proactive root split (`cost ≤ 50`) and bounded descent (`cost ≤ 54 * fuel`) specs/certificates.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul,
  *Modern Hashing Made Simple*, Section 4][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream

/-! ## Section 1: Bitstream slice geometry helpers and node/alloc splitting writes -/

private structure SplitNodeBitsLt (e : BTreeSliceEnv) (nd : BTreeNode) : Prop where
  leftMeta : (splitFullNode e.fpBits e.valLaneBits e.tMin nd).left.metaWord < 2 ^ e.nodeMetaBits
  leftKeys : (splitFullNode e.fpBits e.valLaneBits e.tMin nd).left.keysWord < 2 ^ btreeKeysBits e
  leftVals : (splitFullNode e.fpBits e.valLaneBits e.tMin nd).left.valsWord < 2 ^ btreeValsBits e
  sepFp : (splitFullNode e.fpBits e.valLaneBits e.tMin nd).sep < 2 ^ (e.fpBits + 2)
  sepKeys : (splitFullNode e.fpBits e.valLaneBits e.tMin nd).sep < 2 ^ btreeKeysBits e
  rightMeta : (splitFullNode e.fpBits e.valLaneBits e.tMin nd).right.metaWord < 2 ^ e.nodeMetaBits
  rightKeys : (splitFullNode e.fpBits e.valLaneBits e.tMin nd).right.keysWord < 2 ^ btreeKeysBits e
  rightVals : (splitFullNode e.fpBits e.valLaneBits e.tMin nd).right.valsWord < 2 ^ btreeValsBits e

private theorem SplitNodeBitsLt.of_bounds {e : BTreeSliceEnv} (nd : BTreeNode)
    (ht1 : 1 ≤ e.tMin) (h4t : 4 * e.tMin ≤ 2 ^ e.nodeMetaBits)
    (hkw : nd.keysWord < 2 ^ btreeKeysBits e) (hvw : nd.valsWord < 2 ^ btreeValsBits e) :
    SplitNodeBitsLt e nd := by
  obtain ⟨hmL, hkL, hvL, hsep, hmR, hkR, hvR⟩ :=
    SuccinctWhp.splitFullNode_bits_lt ht1 h4t hkw hvw
  exact ⟨hmL, hkL, hvL, hsep, hsep.trans_le (Nat.pow_le_pow_right Nat.two_pos
    (Nat.le_mul_of_pos_left _ (by omega))), hmR, hkR, hvR⟩

private theorem SplitNodeBitsLt.fits {w totalBits nSlice : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} {nd : BTreeNode} (hv : BTreeEnvValid w totalBits nSlice e s)
    (hsp : SplitNodeBitsLt e nd) :
    Fits w (splitFullNode e.fpBits e.valLaneBits e.tMin nd).left.metaWord ∧
    Fits w (splitFullNode e.fpBits e.valLaneBits e.tMin nd).left.keysWord ∧
    Fits w (splitFullNode e.fpBits e.valLaneBits e.tMin nd).left.valsWord ∧
    Fits w (splitFullNode e.fpBits e.valLaneBits e.tMin nd).right.metaWord ∧
    Fits w (splitFullNode e.fpBits e.valLaneBits e.tMin nd).right.keysWord ∧
    Fits w (splitFullNode e.fpBits e.valLaneBits e.tMin nd).right.valsWord ∧
    Fits w (splitFullNode e.fpBits e.valLaneBits e.tMin nd).sep :=
  ⟨hsp.leftMeta.trans_le (Nat.pow_le_pow_right Nat.two_pos hv.nodeMetaBits_le),
   hsp.leftKeys.trans_le (Nat.pow_le_pow_right Nat.two_pos hv.keysBits_le),
   hsp.leftVals.trans_le (Nat.pow_le_pow_right Nat.two_pos hv.valsBits_lt.le),
   hsp.rightMeta.trans_le (Nat.pow_le_pow_right Nat.two_pos hv.nodeMetaBits_le),
   hsp.rightKeys.trans_le (Nat.pow_le_pow_right Nat.two_pos hv.keysBits_le),
   hsp.rightVals.trans_le (Nat.pow_le_pow_right Nat.two_pos hv.valsBits_lt.le),
   hsp.sepKeys.trans_le (Nat.pow_le_pow_right Nat.two_pos hv.keysBits_le)⟩

private def writeBTreeAllocGenProg : BTreeSliceEnv × ℕ → Memory.Prog Unit
  | (e, newAlloc) =>
    writeBitsAtGenProg (⟨e.streamBase, e.sliceBitOff, e.valLaneBits, e.w⟩, newAlloc)

private def WriteBTreeAllocPre (w : ℕ) : BTreeSliceEnv × ℕ → Memory.State → Prop
  | (e, _), s => ∃ totalBits nSlice, BTreeEnvValid w totalBits nSlice e s

private theorem clientState_writeBTreeAllocGenProg_frontier (a : BTreeSliceEnv × ℕ)
    (s : Memory.State) :
    ((Memory.spec 0).clientState s (writeBTreeAllocGenProg a)).frontier = s.frontier := by
  rcases a with ⟨e, newAlloc⟩
  dsimp only [writeBTreeAllocGenProg]
  rw [clientState_writeBitsAtGenProg]

private theorem realizes_writeBTreeAllocGen :
    Realizes .exact writeBTreeAllocGenProg encode encode WriteBTreeAllocPre (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen]
  rcases d with ⟨e, newAlloc⟩
  obtain ⟨totalBits, nSlice, hv⟩ := h
  have hhd := slice_header_lt_totalBits hv
  rcases hv.w_eq with rfl
  exact ⟨totalBits, rfl, hv.w_pos, hv.valLaneBits_le, (by omega : e.sliceBitOff < totalBits),
    hv.frontier_le⟩

private theorem writeBTreeAlloc_ft {w totalBits nSlice newAlloc : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} (hv : BTreeEnvValid w totalBits nSlice e s)
    (hwf : Memory.WellFormed w s) (ha_lt : newAlloc < 2 ^ e.valLaneBits) :
    Memory.FramedTriple w s (writeBTreeAllocGenProg (e, newAlloc)) 4 (e.writeRegion totalBits)
      fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
        extractBTreeSlice e nSlice t.mem =
          { extractBTreeSlice e nSlice s.mem with alloc := newAlloc } ∧
        (∀ off width,
          (off + width ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e nSlice ≤ off) →
          readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) ∧
        (∀ a, a ∉ e.writeRegion totalBits → t.mem a = s.mem a) := by
  have hw_pos := hv.w_pos
  have hvl_w := hv.valLaneBits_le
  have hhd := slice_header_lt_totalBits hv
  have hfr := hv.frontier_le
  rcases hv.w_eq with rfl
  have h1 := writeBitsAtGenProg_framedTriple_unit (w := e.w) (base := e.streamBase)
    (endBit := totalBits) (bitPos := e.sliceBitOff) (width := e.valLaneBits) (val := newAlloc)
    hvl_w (by omega) hwf hfr
  have hwf1 : Memory.WellFormed e.w
      { mem := writeBitsAt e.streamBase e.sliceBitOff e.valLaneBits e.w s.mem newAlloc,
        frontier := s.frontier } := hwf.writeBitsAt hvl_w newAlloc
  unfold writeBTreeAllocGenProg BTreeSliceEnv.writeRegion
  framed_triple
  refine ⟨hwf1, rfl, BTreeSlice.ext (readBitsAt_writeBitsAt_self _ _ _ _ _ ha_lt)
    ?_ fun u => ?_, fun off width hdisj => ?_, fun a ha => ?_⟩
  · dsimp only [extractBTreeSlice]
    exact readBitsAt_writeBitsAt_of_disjoint hw_pos (Or.inl le_rfl) _ _
  · dsimp only [extractBTreeSlice]
    split_ifs with hu
    · dsimp only [extractBTreeNode, btreeNodeOff, btreeNodeKeysOff, btreeNodeValsOff]
      congr 1 <;> exact readBitsAt_writeBitsAt_of_disjoint hw_pos (Or.inl (by omega)) _ _
    · rfl
  · dsimp only [btreeSliceBits] at hdisj
    exact readBitsAt_writeBitsAt_of_disjoint hw_pos (by omega) _ _
  · exact writeBitsAt_outside hw_pos (by omega) _ _ ha

/-! ## Section 2: Empty-root initialization (`ensureRootSliceGenProg`) -/

/-- Ensure `sl.alloc ≥ 1` on a bitstream `BTreeSlice`, initializing an empty leaf root at node `0`
whenever `alloc = 0` (`cost ≤ 22`). -/
def ensureRootSliceGenProg : BTreeSliceEnv → Memory.Prog Unit
  | e => do
    let alloc ← readBitsAtGenProg ⟨e.streamBase, e.sliceBitOff, e.valLaneBits, e.w⟩
    if alloc = 0 then
      writeBTreeAllocGenProg (e, 1)
      writeBitsAtGenProg (⟨e.streamBase, e.sliceBitOff + e.valLaneBits, e.valLaneBits, e.w⟩, 0)
      writeBTreeNodeGenProg ((e, 0), ⟨1, 0, 0⟩)
    else
      pure ()

/-- Uniform `Realizes .exact` certificate for `ensureRootSliceGenProg`. -/
theorem realizes_ensureRootSliceGen :
    Realizes .exact ensureRootSliceGenProg encode encode BTreeResetPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_writeBTreeAllocGen, realizes_writeBitsAtGen,
    realizes_writeBTreeNodeGen]
  all_goals
    clear hwords
    obtain ⟨totalBits, nSlice, hv⟩ := h
    have hw_pos := hv.w_pos
    have hvl_w := hv.valLaneBits_le
    have hhd := slice_header_lt_totalBits hv
    rcases hv.w_eq with rfl
    have h2_fits := hv.two_fits
    have hhd_fits := hv.slice_header_fits.2
    have hv1 := hv.of_frontier (clientState_writeBTreeAllocGenProg_frontier (d, 1) _).symm.le
    repeat rw [clientState_readBitsAtGenProg] at *
    repeat rw [clientResult_readBitsAtGenProg] at *
    try rw [clientState_writeBitsAtGenProg] at *
    dsimp only at *
    first
    | exact ⟨totalBits, rfl, hw_pos, hvl_w, (by omega : d.sliceBitOff < totalBits), hv.frontier_le⟩
    | exact ⟨totalBits, rfl, hw_pos, hvl_w,
        (by omega : d.sliceBitOff + d.valLaneBits < totalBits), hv1.frontier_le⟩
    | exact ⟨totalBits, nSlice, hv⟩
    | exact ⟨totalBits, nSlice, hv1.of_frontier le_rfl, hv.nSlice_pos⟩
    | fits

/-- `Memory.FramedTriple` specification of `ensureRootSliceGenProg` (`cost ≤ 22`). -/
theorem ensureRootSliceGenProg_framedTriple {w totalBits nSlice : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} (hv : BTreeEnvValid w totalBits nSlice e s)
    (hwf : Memory.WellFormed w s) :
    Memory.FramedTriple w s (ensureRootSliceGenProg e) 22 (e.writeRegion totalBits) fun _ t =>
      Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
      extractBTreeSlice e nSlice t.mem = ensureRootSlice (extractBTreeSlice e nSlice s.mem) ∧
      (∀ off width,
        (off + width ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e nSlice ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) ∧
      (∀ a, a ∉ e.writeRegion totalBits → t.mem a = s.mem a) := by
  have hhd := slice_header_lt_totalBits hv
  rcases hv.w_eq with rfl
  unfold ensureRootSliceGenProg
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 20) hv.w_pos e.streamBase e.sliceBitOff
    e.valLaneBits (by omega) hv.frontier_le ?_
  by_cases ha0 : (extractBTreeSlice e nSlice s.mem).alloc = 0
  · rw [ite_eq_left (by simpa only [extractBTreeSlice] using ha0)]
    have hwa := writeBTreeAlloc_ft hv hwf (Nat.one_lt_two_pow (Nat.ne_of_gt hv.valLaneBits_pos))
    obtain ⟨_, t₁, _, hst₁, _, _, hwf₁, hfr₁, hsl₁, hdisj₁, hmem₁⟩ := hwa.exists_eq
    refine hwa.seq (c₂ := 16) le_rfl ?_
    rw [hst₁]
    have hv₁ := hv.of_frontier hfr₁.symm.le
    have hwr := writeBitsAtGenProg_framedTriple_unit (w := e.w) (base := e.streamBase)
      (endBit := totalBits) (bitPos := e.sliceBitOff + e.valLaneBits) (width := e.valLaneBits)
      (val := 0) hv.valLaneBits_le (by omega) hwf₁ hv₁.frontier_le
    obtain ⟨_, t₂, _, hst₂, _, _, _, ht₂_eq⟩ := hwr.exists_eq
    refine hwr.seq (c₂ := 12) (fun _ ha => ha) ?_
    rw [hst₂]
    refine (writeBTreeNodeGenProg_framedTriple
      (hv₁.of_frontier (congrArg Memory.State.frontier ht₂_eq).symm.le)
      (ht₂_eq.symm ▸ hwf₁.writeBitsAt hv.valLaneBits_le 0) hv.nSlice_pos (nd := ⟨1, 0, 0⟩)
      (Nat.one_lt_two_pow (Nat.ne_of_gt hv.nodeMetaBits_pos)) (Nat.two_pow_pos _)
      (Nat.two_pow_pos _)).mono le_rfl fun _ t₃ ⟨hwf₃, hfr₃, hsl₃, hdisj₃, hmem₃⟩ =>
      ⟨hwf₃, hfr₃.trans (ht₂_eq ▸ hfr₁), ?_, fun off width hd => ?_, fun a ha => (hmem₃ a ha).trans
        (ht₂_eq ▸ (writeBitsAt_outside hv.w_pos (by omega) _ _ ha).trans (hmem₁ a ha))⟩
    · rw [hsl₃, ensureRootSlice, ite_eq_left ha0]
      refine BTreeSlice.ext ?_ ?_ fun v => ?_
      · exact ht₂_eq ▸ (readBitsAt_writeBitsAt_of_disjoint hv.w_pos (Or.inr le_rfl) _ _).trans
          (by simpa only [extractBTreeSlice] using congrArg BTreeSlice.alloc hsl₁)
      · exact ht₂_eq ▸ readBitsAt_writeBitsAt_self _ _ _ _ _ (Nat.two_pow_pos _)
      dsimp only
      rcases eq_or_ne v 0 with rfl | hv0
      · simp only [Function.update_self, mkNodeMeta, ↓reduceIte]
      · rw [Function.update_of_ne hv0, Function.update_of_ne hv0, ht₂_eq]
        dsimp only [extractBTreeSlice]
        split_ifs with hv_ns
        · dsimp only [extractBTreeNode, btreeNodeOff, btreeNodeKeysOff, btreeNodeValsOff]
          rw [readBitsAt_writeBitsAt_of_disjoint hv.w_pos (Or.inl (by omega)),
            readBitsAt_writeBitsAt_of_disjoint hv.w_pos (Or.inl (by omega)),
            readBitsAt_writeBitsAt_of_disjoint hv.w_pos (Or.inl (by omega))]
          simpa only [extractBTreeSlice, hv_ns, ↓reduceIte, extractBTreeNode, btreeNodeOff,
            btreeNodeKeysOff, btreeNodeValsOff] using congrFun (congrArg BTreeSlice.nodes hsl₁) v
        · rfl
    · dsimp only [btreeSliceBits] at hd
      exact (hdisj₃ _ _ (disjoint_slice_imp_disjoint_node hv.nSlice_pos hd)).trans (ht₂_eq ▸
        (readBitsAt_writeBitsAt_of_disjoint hv.w_pos (by omega) _ _).trans
          (hdisj₁ off width (by simpa only [btreeSliceBits] using hd)))
  · rw [ite_eq_right (by simpa only [extractBTreeSlice] using ha0)]
    framed_triple
    exact ⟨hwf, rfl, by simp only [ensureRootSlice, ite_eq_right ha0], fun _ _ _ => rfl,
      fun _ _ => rfl⟩

/-- `ensureRootSlice` turns a height-bounded `BTreeSliceRep` into a non-empty `ValidSubtree` slice
with `1 ≤ alloc` and `alloc = max sl.alloc 1`. -/
theorem ensureRootSlice_rep {e : BTreeSliceEnv} {nSlice : ℕ} {sl : BTreeSlice}
    {mapFn : ℕ → Option ℕ} (hrep : BTreeSliceRep e nSlice sl mapFn) :
    let sl₀ := ensureRootSlice sl
    1 ≤ sl₀.alloc ∧ sl₀.alloc = max sl.alloc 1 ∧
    ∃ T₀ : BTreeTree, T₀.rootIdx = sl₀.root ∧ T₀.height < hMaxBTree ∧
      ValidSubtree true e.fpBits e.valLaneBits e.tMin sl₀.alloc sl₀.nodes 0 (2 ^ e.fpBits - 1)
        mapFn T₀ := by
  obtain ⟨_, ⟨h0, rfl⟩ | ⟨ha_pos, T, hrt, hht, hT⟩⟩ := hrep
  · simp only [ensureRootSlice, ite_eq_left h0]
    refine ⟨le_rfl, ?_, .leaf 0 0, rfl, hMaxBTree_eq ▸ by decide, ?_⟩
    · rw [h0]
      rfl
    simp only [ValidSubtree, Function.update_self]
    exact ⟨Nat.one_pos, trivial, by omega, Nat.two_pow_pos _, Nat.two_pow_pos _,
      fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ _ hj => absurd hj (Nat.not_lt_zero _),
      fun _ _ _ => Or.inr ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), trivial⟩⟩
  · have hne : sl.alloc ≠ 0 := by omega
    simp only [ensureRootSlice, ite_eq_right hne]
    exact ⟨ha_pos, (Nat.max_eq_left ha_pos).symm, T, hrt, hht, hT⟩

/-! ## Section 3: Four-write split helper and proactive root split (`splitRootIfFullGenProg`) -/

private structure WriteSplitFourArgs where
  env : BTreeSliceEnv
  idx1 : ℕ
  node1 : BTreeNode
  idx2 : ℕ
  node2 : BTreeNode
  idx3 : ℕ
  node3 : BTreeNode
  newAlloc : ℕ
  deriving DecidableEq

private word_enc_structure encWriteSplitFourArgs : WriteSplitFourArgs where
  env : encBTreeSliceEnv, idx1 : wordWords, node1 : encBTreeNode,
  idx2 : wordWords, node2 : encBTreeNode, idx3 : wordWords, node3 : encBTreeNode,
  newAlloc : wordWords

private instance : WordEncoding WriteSplitFourArgs := ⟨20, encWriteSplitFourArgs⟩

private def writeSplitFourGenProg : WriteSplitFourArgs → Memory.Prog Unit
  | a => do
    writeBTreeNodeGenProg ((a.env, a.idx1), a.node1)
    writeBTreeNodeGenProg ((a.env, a.idx2), a.node2)
    writeBTreeNodeGenProg ((a.env, a.idx3), a.node3)
    writeBTreeAllocGenProg (a.env, a.newAlloc)

private def WriteSplitFourPre (w : ℕ) : WriteSplitFourArgs → Memory.State → Prop
  | a, s =>
    ∃ totalBits nSlice,
      BTreeEnvValid w totalBits nSlice a.env s ∧
      a.idx1 < nSlice ∧ a.idx2 < nSlice ∧ a.idx3 < nSlice

private theorem realizes_writeSplitFourGen :
    Realizes .exact writeSplitFourGenProg encode encode WriteSplitFourPre (fun _ _ => 0) := by
  realize [realizes_writeBTreeNodeGen, realizes_writeBTreeAllocGen]
  · obtain ⟨totalBits, nSlice, hv, h1, _, _⟩ := h
    exact ⟨totalBits, nSlice, hv, h1⟩
  · obtain ⟨totalBits, nSlice, hv, _, h2, _⟩ := h
    exact ⟨totalBits, nSlice,
      hv.of_frontier
        (clientState_writeBTreeNodeGenProg_frontier ((d.env, d.idx1), d.node1) s).symm.le,
      h2⟩
  · obtain ⟨totalBits, nSlice, hv, _, _, h3⟩ := h
    have hv1 := hv.of_frontier
      (clientState_writeBTreeNodeGenProg_frontier ((d.env, d.idx1), d.node1) s).symm.le
    exact ⟨totalBits, nSlice,
      hv1.of_frontier
        (clientState_writeBTreeNodeGenProg_frontier ((d.env, d.idx2), d.node2) _).symm.le,
      h3⟩
  · obtain ⟨totalBits, nSlice, hv, _⟩ := h
    have hv1 := hv.of_frontier
      (clientState_writeBTreeNodeGenProg_frontier ((d.env, d.idx1), d.node1) s).symm.le
    have hv2 := hv1.of_frontier
      (clientState_writeBTreeNodeGenProg_frontier ((d.env, d.idx2), d.node2) _).symm.le
    exact ⟨totalBits, nSlice,
      hv2.of_frontier
        (clientState_writeBTreeNodeGenProg_frontier ((d.env, d.idx3), d.node3) _).symm.le⟩

private theorem writeSplitFour_ft {w totalBits nSlice i₁ i₂ i₃ newAlloc : ℕ}
    {nd₁ nd₂ nd₃ : BTreeNode} {e : BTreeSliceEnv} {s : Memory.State}
    (hv : BTreeEnvValid w totalBits nSlice e s) (hwf : Memory.WellFormed w s)
    (hi₁ : i₁ < nSlice) (hi₂ : i₂ < nSlice) (hi₃ : i₃ < nSlice)
    (hm₁ : nd₁.metaWord < 2 ^ e.nodeMetaBits) (hk₁ : nd₁.keysWord < 2 ^ btreeKeysBits e)
    (hv₁ : nd₁.valsWord < 2 ^ btreeValsBits e)
    (hm₂ : nd₂.metaWord < 2 ^ e.nodeMetaBits) (hk₂ : nd₂.keysWord < 2 ^ btreeKeysBits e)
    (hv₂ : nd₂.valsWord < 2 ^ btreeValsBits e)
    (hm₃ : nd₃.metaWord < 2 ^ e.nodeMetaBits) (hk₃ : nd₃.keysWord < 2 ^ btreeKeysBits e)
    (hv₃ : nd₃.valsWord < 2 ^ btreeValsBits e)
    (ha_lt : newAlloc < 2 ^ e.valLaneBits) :
    Memory.FramedTriple w s (writeSplitFourGenProg ⟨e, i₁, nd₁, i₂, nd₂, i₃, nd₃, newAlloc⟩)
      40 (e.writeRegion totalBits) fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
        extractBTreeSlice e nSlice t.mem =
          { alloc := newAlloc,
            root := (extractBTreeSlice e nSlice s.mem).root,
            nodes := Function.update (Function.update (Function.update
              (extractBTreeSlice e nSlice s.mem).nodes i₁ nd₁) i₂ nd₂) i₃ nd₃ } ∧
        (∀ off width,
          (off + width ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e nSlice ≤ off) →
          readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) ∧
        (∀ a, a ∉ e.writeRegion totalBits → t.mem a = s.mem a) := by
  unfold writeSplitFourGenProg
  obtain ⟨_, t₁, -, -, h1, -, hwf₁, hfr₁, hsl₁, hdj₁, hmem₁⟩ :=
    (writeBTreeNodeGenProg_framedTriple hv hwf hi₁ hm₁ hk₁ hv₁).exists_eq
  have he₁ := hv.of_frontier hfr₁.symm.le
  obtain ⟨_, t₂, -, -, h2, -, hwf₂, hfr₂, hsl₂, hdj₂, hmem₂⟩ :=
    (writeBTreeNodeGenProg_framedTriple he₁ hwf₁ hi₂ hm₂ hk₂ hv₂).exists_eq
  have he₂ := he₁.of_frontier hfr₂.symm.le
  obtain ⟨_, t₃, -, -, h3, -, hwf₃, hfr₃, hsl₃, hdj₃, hmem₃⟩ :=
    (writeBTreeNodeGenProg_framedTriple he₂ hwf₂ hi₃ hm₃ hk₃ hv₃).exists_eq
  have he₃ := he₂.of_frontier hfr₃.symm.le
  obtain ⟨_, t₄, -, -, h4, -, hwf₄, hfr₄, hsl₄, hdj₄, hmem₄⟩ :=
    (writeBTreeAlloc_ft he₃ hwf₃ ha_lt).exists_eq
  framed_triple
  refine ⟨hwf₄, hfr₄.trans (hfr₃.trans (hfr₂.trans hfr₁)), by rw [hsl₄, hsl₃, hsl₂, hsl₁],
    fun off width hd => (hdj₄ off width hd).trans ((hdj₃ _ _ (disjoint_slice_imp_disjoint_node
      hi₃ hd)).trans ((hdj₂ _ _ (disjoint_slice_imp_disjoint_node hi₂ hd)).trans
      (hdj₁ _ _ (disjoint_slice_imp_disjoint_node hi₁ hd)))),
    fun a ha => (hmem₄ a ha).trans ((hmem₃ a ha).trans ((hmem₂ a ha).trans (hmem₁ a ha)))⟩

/-- Proactively split the root node of `e`'s `BTreeSlice` when `metaCount root = 2 * tMin - 1`
(`cost ≤ 50`). -/
def splitRootIfFullGenProg : BTreeSliceEnv → Memory.Prog Unit
  | e => do
    let alloc ← readBitsAtGenProg ⟨e.streamBase, e.sliceBitOff, e.valLaneBits, e.w⟩
    let root ← readBitsAtGenProg ⟨e.streamBase, e.sliceBitOff + e.valLaneBits, e.valLaneBits, e.w⟩
    let nd ← readBTreeNodeGenProg (e, root)
    if nd.metaWord / 2 = 2 * e.tMin - 1 then do
      let ⟨leftNd, (sep, rightNd)⟩ ←
        splitFullNodeScalarProg (((e.fpBits + 2, e.valLaneBits), e.tMin), nd)
      let newVals ← pure (alloc + ((alloc + 1) <<< e.valLaneBits))
      writeSplitFourGenProg
        ⟨e, alloc, leftNd, alloc + 1, rightNd, root, ⟨2, sep, newVals⟩, alloc + 2⟩
    else
      pure ()

/-- Precondition for `splitRootIfFullGenProg` at word width `w`. -/
@[expose] def SplitRootIfFullPre (w : ℕ) : BTreeSliceEnv → Memory.State → Prop
  | e, s =>
    ∃ totalBits nSlice,
      BTreeEnvValid w totalBits nSlice e s ∧
      let sl := extractBTreeSlice e nSlice s.mem
      sl.root < nSlice ∧
      (metaCount (sl.nodes sl.root).metaWord = 2 * e.tMin - 1 → sl.alloc + 2 ≤ nSlice)

/-- Uniform `Realizes .exact` certificate for `splitRootIfFullGenProg`. -/
theorem realizes_splitRootIfFullGen :
    Realizes .exact splitRootIfFullGenProg encode encode SplitRootIfFullPre (fun _ _ => 0) := by
  have hr := realizes_readBitsAtGen
  have hrn := realizes_readBTreeNodeGen
  have hsp := realizesBounded_splitFullNodeScalar.toRealizes
  have hw4 := realizes_writeSplitFourGen
  realize
  all_goals
    clear hwords
    obtain ⟨totalBits, nSlice, hv, hrt_ns, hfull⟩ := h
    have hhd := slice_header_lt_totalBits hv
    rcases hv.w_eq with rfl
    have h2_fits := hv.two_fits
    have hfp2_fits : Fits d.w (d.fpBits + 2) := hv.fpBits_add_two_lt.trans Nat.lt_two_pow_self
    have h2t_fits : Fits d.w (2 * d.tMin) := hv.two_tMin_lt
    have hhd_fits := hv.slice_header_fits.2
    repeat rw [clientState_readBitsAtGenProg] at *
    repeat rw [clientResult_readBitsAtGenProg] at *
    dsimp only at *
    have := hv.tMin_ge
    have h2k_s := hv.keysBits_lt
    first
    | exact (by decide : (2 : ℕ) ≠ 0) | exact (by omega : 1 ≤ 2 * d.tMin)
    | exact ⟨totalBits, rfl, hv.w_pos, hv.valLaneBits_le,
        (by omega : d.sliceBitOff < totalBits), hv.frontier_le⟩
    | exact ⟨totalBits, rfl, hv.w_pos, hv.valLaneBits_le,
        (by omega : d.sliceBitOff + d.valLaneBits < totalBits), hv.frontier_le⟩
    | exact ⟨totalBits, nSlice, hv, hrt_ns⟩
    | exact hv.tMin_ge.trans' (by decide) | exact (by omega : 2 ≤ d.fpBits + 2) | exact h2k_s
    | exact hv.two_valsBits_lt | fits
    | (obtain ⟨_, -, _, hnd_res, hnd_st⟩ :=
         framedTriple_iff_realization.mp (readBTreeNodeGenProg_framedTriple hv hrt_ns)
       dsimp only [extractBTreeSlice] at hnd_res hnd_st hrt_ns
       simp only [hnd_st, hnd_res, clientResult_splitFullNodeScalarProg] at *
       try rw [clientState_splitFullNodeScalarProg] at *
       have ha2 : readBitsAt d.streamBase d.sliceBitOff d.valLaneBits d.w s.mem + 2 ≤ nSlice :=
         hfull (by
           dsimp only [metaCount, extractBTreeSlice]
           rw [ite_eq_left hrt_ns]
           exact hc)
       have hns := hv.nSlice_lt_pow
       have hnewVals_lt :
           readBitsAt d.streamBase d.sliceBitOff d.valLaneBits d.w s.mem +
             ((readBitsAt d.streamBase d.sliceBitOff d.valLaneBits d.w s.mem + 1) <<<
               d.valLaneBits) < 2 ^ btreeValsBits d :=
         (SuccinctWhp.rootValsWord_lt (ha2.trans_lt hns).le).trans_le
           (Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_right _ (by omega)))
       have ha2_fits :
           Fits d.w (readBitsAt d.streamBase d.sliceBitOff d.valLaneBits d.w s.mem + 2) :=
         (ha2.trans_lt hns).trans_le (Nat.pow_le_pow_right Nat.two_pos hv.valLaneBits_le)
       have hnv_fits : Fits d.w _ :=
         hnewVals_lt.trans_le (Nat.pow_le_pow_right Nat.two_pos hv.valsBits_lt.le)
       have hspb := SplitNodeBitsLt.of_bounds (extractBTreeNode d s.mem
         (readBitsAt d.streamBase (d.sliceBitOff + d.valLaneBits) d.valLaneBits d.w s.mem))
         (Nat.le_trans (by decide : 1 ≤ 3) hv.tMin_ge) hv.four_tMin_le_pow
         (readBitsAt_lt _ _ _ _ _) (readBitsAt_lt _ _ _ _ _)
       obtain ⟨_, _, _, _, _, _, _⟩ := hspb.fits hv
       first | fits | exact ⟨totalBits, nSlice, hv,
         (Nat.lt_add_of_pos_right Nat.two_pos).trans_le ha2, (Nat.lt_succ_self _).trans_le ha2,
         hrt_ns⟩)

/-- `Memory.FramedTriple` specification of `splitRootIfFullGenProg` (`cost ≤ 50`). -/
theorem splitRootIfFullGenProg_framedTriple {w totalBits nSlice : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} (hv : BTreeEnvValid w totalBits nSlice e s)
    (hwf : Memory.WellFormed w s)
    (hrt_ns : (extractBTreeSlice e nSlice s.mem).root < nSlice)
    (halloc2 : metaCount ((extractBTreeSlice e nSlice s.mem).nodes
        (extractBTreeSlice e nSlice s.mem).root).metaWord = 2 * e.tMin - 1 →
      (extractBTreeSlice e nSlice s.mem).alloc + 2 ≤ nSlice) :
    Memory.FramedTriple w s (splitRootIfFullGenProg e) 50 (e.writeRegion totalBits) fun _ t =>
      Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
      extractBTreeSlice e nSlice t.mem =
        splitRootIfFull e.fpBits e.valLaneBits e.tMin (extractBTreeSlice e nSlice s.mem) ∧
      (∀ off width,
        (off + width ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e nSlice ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) ∧
      (∀ a, a ∉ e.writeRegion totalBits → t.mem a = s.mem a) := by
  have hw_pos := hv.w_pos
  have hhd := slice_header_lt_totalBits hv
  have ht3 := hv.tMin_ge
  have h4t := hv.four_tMin_le_pow
  rcases hv.w_eq with rfl
  set sl := extractBTreeSlice e nSlice s.mem
  have hrdN := readBTreeNodeGenProg_framedTriple hv hrt_ns
  have hnd_eq : extractBTreeNode e s.mem sl.root = sl.nodes sl.root :=
    (ite_eq_left hrt_ns : sl.nodes sl.root = extractBTreeNode e s.mem sl.root).symm
  unfold splitRootIfFullGenProg
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 48) hw_pos e.streamBase e.sliceBitOff
    e.valLaneBits (by omega) hv.frontier_le ?_
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 46) hw_pos e.streamBase
    (e.sliceBitOff + e.valLaneBits) e.valLaneBits (by omega) hv.frontier_le ?_
  refine hrdN.seq (c₂ := 40) (Set.empty_subset (e.writeRegion totalBits)) ?_
  obtain ⟨_, -, _, hnd_res, hnd_st⟩ := framedTriple_iff_realization.mp hrdN
  rw [hnd_st, hnd_res, hnd_eq]
  by_cases hfull : metaCount (sl.nodes sl.root).metaWord = 2 * e.tMin - 1
  · have hdiv : (sl.nodes sl.root).metaWord / 2 = 2 * e.tMin - 1 := hfull
    rw [ite_eq_left hdiv, splitFullNodeScalarProg_eq_pure, pure_bind]
    have ha_bd := halloc2 hfull
    obtain ⟨hmL, hkL, hvL, _, hsepK, hmR, hkR, hvR⟩ := SplitNodeBitsLt.of_bounds
      (sl.nodes sl.root) (Nat.le_trans (by decide : 1 ≤ 3) ht3) h4t
      (hnd_eq ▸ readBitsAt_lt _ _ _ _ _) (hnd_eq ▸ readBitsAt_lt _ _ _ _ _)
    have hns := hv.nSlice_lt_pow
    have ha2_lt : sl.alloc + 2 < 2 ^ e.valLaneBits := by omega
    have hnewVals_lt : sl.alloc + ((sl.alloc + 1) <<< e.valLaneBits) < 2 ^ btreeValsBits e :=
      (SuccinctWhp.rootValsWord_lt ha2_lt.le).trans_le
        (Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_right _ (by omega)))
    have ha1_ns : sl.alloc < nSlice := by omega
    have ha1p_ns : sl.alloc + 1 < nSlice := by omega
    dsimp only [sl, extractBTreeSlice] at ha1_ns ha1p_ns hrt_ns
    refine (writeSplitFour_ft hv hwf ha1_ns ha1p_ns hrt_ns hmL hkL hvL hmR hkR hvR
      (by omega : (2 : ℕ) < 2 ^ e.nodeMetaBits) hsepK hnewVals_lt ha2_lt).mono le_rfl ?_
    rintro _ t ⟨hwf', hfr', hsl', hdj', hmem'⟩
    refine ⟨hwf', hfr', ?_, hdj', hmem'⟩
    simp only [splitRootIfFull, hfull, beq_self_eq_true, ↓reduceIte, mkNodeMeta,
      Bool.false_eq_true, zero_add] at hsl' ⊢
    exact hsl'
  · have hdiv : (sl.nodes sl.root).metaWord / 2 ≠ 2 * e.tMin - 1 := hfull
    rw [ite_eq_right hdiv]
    framed_triple
    exact ⟨hwf, rfl, by
      dsimp only [sl] at hfull
      rw [splitRootIfFull, ite_eq_right (by simpa only [beq_iff_eq] using hfull)],
      fun _ _ _ => rfl, fun _ _ => rfl⟩

/-! ## Section 4: Proactive-splitting descent step and bounded loop (`descendSplitLoopProg`) -/

private theorem splitFullChild_branch_valid {isRoot : Bool} {fp wV t lo hi q idx c0 : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {cs : Fin (c0 + 1) → BTreeTree}
    {r_fin : Fin (c0 + 1)} (ht2 : 2 ≤ t)
    (hclo : childLo (fp + 2) lo (sl.nodes idx).keysWord r_fin.val ≤ q)
    (hqchi : q ≤ childHi (fp + 2) hi c0 (sl.nodes idx).keysWord r_fin.val)
    (hchi_lt : childHi (fp + 2) hi c0 (sl.nodes idx).keysWord r_fin.val < 2 ^ fp)
    (hv : ValidSubtree isRoot fp wV t sl.alloc sl.nodes lo hi mf (.branch idx c0 cs))
    (hfull : metaCount (sl.nodes (cs r_fin).rootIdx).metaWord = 2 * t - 1) :
    let sp := splitFullNode fp wV t (sl.nodes (cs r_fin).rootIdx)
    let nodes3 := Function.update (Function.update (Function.update sl.nodes
      (cs r_fin).rootIdx sp.left) sl.alloc sp.right) idx
      ⟨mkNodeMeta false (c0 + 1),
        wordInsertAt (fp + 2) r_fin.val sp.sep (sl.nodes idx).keysWord,
        wordInsertAt wV (r_fin.val + 1) sl.alloc (sl.nodes idx).valsWord⟩
    let nextCur := if sp.sep < q then sl.alloc else (cs r_fin).rootIdx
    ∃ isR Tn lon hin,
      Tn.rootIdx = nextCur ∧ metaCount (nodes3 nextCur).metaWord < 2 * t - 1 ∧
      Tn.height ≤ (cs r_fin).height ∧ lon ≤ q ∧ q ≤ hin ∧ hin < 2 ^ fp ∧
      ValidSubtree isR fp wV t (sl.alloc + 1) nodes3 lon hin mf Tn := by
  intro sp nodes3 nextCur
  obtain ⟨_, leftT, rightT, hrtL, hrtR, hcntL, hcntR, hhtL, hhtR, hsep_chi, hvL, hvR⟩ :=
    SuccinctWhp.splitFullChild_next_valid ht2 hv hfull
  dsimp only [nextCur]
  split_ifs with hsq
  · exact ⟨false, rightT, sp.sep + 1, _, hrtR, hcntR, hhtR.le, hsq, hqchi, hchi_lt, hvR⟩
  · exact ⟨false, leftT, _, sp.sep, hrtL, hcntL, hhtL.le, hclo, le_of_not_gt hsq,
      Nat.lt_trans hsep_chi hchi_lt, hvL⟩

private structure DescendSplitChildArgs where
  env : BTreeSliceEnv
  cur : ℕ
  query : ℕ
  cnt : ℕ
  rank : ℕ
  childIdx : ℕ
  node : BTreeNode
  childNode : BTreeNode
  deriving DecidableEq

private word_enc_structure encDescendSplitChildArgs : DescendSplitChildArgs where
  env : encBTreeSliceEnv, cur : wordWords, query : wordWords, cnt : wordWords,
  rank : wordWords, childIdx : wordWords, node : encBTreeNode, childNode : encBTreeNode

private instance : WordEncoding DescendSplitChildArgs := ⟨18, encDescendSplitChildArgs⟩

private def descendSplitChildSplitGenProg : DescendSplitChildArgs → Memory.Prog (ℕ × ℕ)
  | a => do
    let alloc ← readBitsAtGenProg ⟨a.env.streamBase, a.env.sliceBitOff, a.env.valLaneBits, a.env.w⟩
    let ⟨leftNd, (sep, rightNd)⟩ ←
      splitFullNodeScalarProg (((a.env.fpBits + 2, a.env.valLaneBits), a.env.tMin), a.childNode)
    let pKeys ← wordInsertAtGenProg (((a.env.fpBits + 2, a.rank), sep), a.node.keysWord)
    let pVals ← wordInsertAtGenProg (((a.env.valLaneBits, a.rank + 1), alloc), a.node.valsWord)
    writeSplitFourGenProg ⟨a.env, a.childIdx, leftNd, alloc, rightNd, a.cur,
      ⟨2 * (a.cnt + 1), pKeys, pVals⟩, alloc + 1⟩
    if sep < a.query then pure (alloc, a.query) else pure (a.childIdx, a.query)

private def descendSplitStepGenProg : BTreeSliceEnv × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (e, (cur, q)) => do
    let metaWord ← readBitsAtGenProg ⟨e.streamBase, btreeNodeOff e cur, e.nodeMetaBits, e.w⟩
    if metaWord % 2 = 1 then
      pure (cur, q)
    else do
      let cnt ← pure (metaWord / 2)
      let keysWord ← readBitsAtGenProg
        ⟨e.streamBase, btreeNodeKeysOff e cur, btreeKeysBits e, e.w⟩
      let valsWord ← readBitsAtGenProg
        ⟨e.streamBase, btreeNodeValsOff e cur, btreeValsBits e, e.w⟩
      let r ← swarRankScalarProg ((e.fpBits, e.tMin), ((cnt, q), keysWord))
      let childIdx ← laneGetGenProg ((e.valLaneBits, valsWord), r)
      let childNd ← readBTreeNodeGenProg (e, childIdx)
      if childNd.metaWord / 2 = 2 * e.tMin - 1 then
        descendSplitChildSplitGenProg
          ⟨e, cur, q, cnt, r, childIdx, ⟨metaWord, keysWord, valsWord⟩, childNd⟩
      else
        pure (childIdx, q)

private def DescendSplitStepPre (w : ℕ) : BTreeSliceEnv × (ℕ × ℕ) → Memory.State → Prop
  | (e, (cur, q)), s =>
    ∃ totalBits nSlice isR lo hi mf T,
      BTreeEnvValid w totalBits nSlice e s ∧
      let sl := extractBTreeSlice e nSlice s.mem
      sl.alloc ≤ nSlice ∧
      (0 < T.height → sl.alloc + 1 ≤ nSlice) ∧
      T.rootIdx = cur ∧
      metaCount (sl.nodes cur).metaWord < 2 * e.tMin - 1 ∧
      lo ≤ q ∧ q ≤ hi ∧ hi < 2 ^ e.fpBits ∧
      ValidSubtree isR e.fpBits e.valLaneBits e.tMin sl.alloc sl.nodes lo hi mf T

private structure DescendBranchInfo (e : BTreeSliceEnv) (nSlice cur q c0 : ℕ)
    (cs : Fin (c0 + 1) → BTreeTree) (sl : BTreeSlice) (lo hi : ℕ) (mf : ℕ → Option ℕ)
    (r_val childIdx : ℕ) : Prop where
  cur_ns : cur < nSlice
  cnt_lt : c0 < 2 * e.tMin - 1
  meta_eq : (sl.nodes cur).metaWord = mkNodeMeta false c0
  mod0 : (sl.nodes cur).metaWord % 2 ≠ 1
  kw_lt : (sl.nodes cur).keysWord < 2 ^ (c0 * (e.fpBits + 2))
  vw_lt : (sl.nodes cur).valsWord < 2 ^ ((c0 + 1) * e.valLaneBits)
  lanes_lt : ∀ j < c0, laneGet (e.fpBits + 2) (sl.nodes cur).keysWord j < 2 ^ e.fpBits
  rank_eq : r_val = swarRank e.fpBits (2 * e.tMin) c0 q (sl.nodes cur).keysWord
  rank_le : r_val ≤ c0
  rank_lt : r_val < c0 + 1
  child_rt : childIdx = (cs ⟨r_val, rank_lt⟩).rootIdx
  child_eq : laneGet e.valLaneBits (sl.nodes cur).valsWord r_val = childIdx
  child_ns : childIdx < nSlice
  alloc_lt_pow : sl.alloc < 2 ^ e.valLaneBits
  child_kw_lt : (sl.nodes childIdx).keysWord < 2 ^ btreeKeysBits e
  child_vw_lt : (sl.nodes childIdx).valsWord < 2 ^ btreeValsBits e
  child_lo_le : childLo (e.fpBits + 2) lo (sl.nodes cur).keysWord r_val ≤ q
  child_q_le : q ≤ childHi (e.fpBits + 2) hi c0 (sl.nodes cur).keysWord r_val
  child_hi_lt : childHi (e.fpBits + 2) hi c0 (sl.nodes cur).keysWord r_val < 2 ^ e.fpBits
  child_ht : (cs ⟨r_val, rank_lt⟩).height ≤ (BTreeTree.branch cur c0 cs).height - 1
  child_valid : ValidSubtree false e.fpBits e.valLaneBits e.tMin sl.alloc sl.nodes
    (childLo (e.fpBits + 2) lo (sl.nodes cur).keysWord r_val)
    (childHi (e.fpBits + 2) hi c0 (sl.nodes cur).keysWord r_val) mf (cs ⟨r_val, rank_lt⟩)

private theorem descendSplitStep_branch_info {w totalBits nSlice q cur c0 : ℕ}
    {cs : Fin (c0 + 1) → BTreeTree} {e : BTreeSliceEnv} {s : Memory.State}
    {isR : Bool} {lo hi : ℕ} {mf : ℕ → Option ℕ}
    (hv : BTreeEnvValid w totalBits nSlice e s)
    (halloc_le : (extractBTreeSlice e nSlice s.mem).alloc ≤ nSlice)
    (hnf : metaCount ((extractBTreeSlice e nSlice s.mem).nodes cur).metaWord < 2 * e.tMin - 1)
    (hqlo : lo ≤ q) (hqhi : q ≤ hi) (hhi : hi < 2 ^ e.fpBits)
    (hT : ValidSubtree isR e.fpBits e.valLaneBits e.tMin
      (extractBTreeSlice e nSlice s.mem).alloc
      (extractBTreeSlice e nSlice s.mem).nodes lo hi mf (.branch cur c0 cs)) :
    let sl := extractBTreeSlice e nSlice s.mem
    let r_val := swarRank e.fpBits (2 * e.tMin) c0 q (sl.nodes cur).keysWord
    DescendBranchInfo e nSlice cur q c0 cs sl lo hi mf r_val
      (laneGet e.valLaneBits (sl.nodes cur).valsWord r_val) := by
  set sl := extractBTreeSlice e nSlice s.mem
  have ht3 := hv.tMin_ge
  obtain ⟨hr_le, hclo_q, hq_chi, _⟩ :=
    branch_child_routing (by omega) hv.two_tMin_lt_pow hT hhi hqlo hqhi
  obtain ⟨hidx, hmeta, _, _, hkw, hvw, _, hhi_last, hmono, _, _, hht, hcs⟩ := hT
  have hcnt_lt : c0 < 2 * e.tMin - 1 := by rwa [hmeta, metaCount_mkNodeMeta] at hnf
  have hmod0 : (sl.nodes cur).metaWord % 2 ≠ 1 :=
    hmeta ▸ (Nat.add_mul_mod_self_left 0 2 c0 ▸ by decide)
  let r_fin : Fin (c0 + 1) :=
    ⟨swarRank e.fpBits (2 * e.tMin) c0 q (sl.nodes cur).keysWord, Nat.lt_succ_of_le hr_le⟩
  obtain ⟨hch_rt, hch_valid⟩ := hcs r_fin
  have hc_lt : (cs r_fin).rootIdx < sl.alloc := hch_valid.rootIdx_lt_alloc
  obtain ⟨_, hck, hcv⟩ := hch_valid.node_bits_lt (by omega) hv.four_tMin_le_pow _
    (cs r_fin).rootIdx_mem_nodeSet
  have hlanes : ∀ j < c0, laneGet (e.fpBits + 2) (sl.nodes cur).keysWord j < 2 ^ e.fpBits :=
    fun j hj => (eq_or_lt_of_le (by omega : j ≤ c0 - 1)).elim
      (· ▸ hhi_last.trans hhi) fun h => ((hmono j (c0 - 1) h (by omega)).trans hhi_last).trans hhi
  have hch_ht : (cs r_fin).height ≤ (BTreeTree.branch cur c0 cs).height - 1 := by
    rw [BTreeTree.height_branch_of_eq hht, ← hht r_fin]
    omega
  exact ⟨hidx.trans_le halloc_le, hcnt_lt, hmeta, hmod0, hkw, hvw, hlanes, rfl, hr_le, r_fin.isLt,
    hch_rt, rfl, hch_rt.symm ▸ hc_lt.trans_le halloc_le, halloc_le.trans_lt hv.nSlice_lt_pow,
    hch_rt.symm ▸ hck, hch_rt.symm ▸ hcv, hclo_q, hq_chi,
    (childHi_le hhi_last.le hmono).trans_lt hhi, hch_ht, hch_valid⟩

private theorem descendSplitStep_of_nonleaf {w totalBits nSlice q cur : ℕ}
    {isR : Bool} {lo hi : ℕ} {mf : ℕ → Option ℕ} {T : BTreeTree}
    {e : BTreeSliceEnv} {s : Memory.State} (hv : BTreeEnvValid w totalBits nSlice e s)
    (hal_le : (extractBTreeSlice e nSlice s.mem).alloc ≤ nSlice)
    (hnf : metaCount ((extractBTreeSlice e nSlice s.mem).nodes cur).metaWord < 2 * e.tMin - 1)
    (hqlo : lo ≤ q) (hqhi : q ≤ hi) (hhi : hi < 2 ^ e.fpBits) (hrt : T.rootIdx = cur)
    (hT : ValidSubtree isR e.fpBits e.valLaneBits e.tMin
      (extractBTreeSlice e nSlice s.mem).alloc (extractBTreeSlice e nSlice s.mem).nodes lo hi mf T)
    (hbr_nd : ((extractBTreeSlice e nSlice s.mem).nodes cur).metaWord % 2 ≠ 1) :
    ∃ c0 cs, T = .branch cur c0 cs ∧
      DescendBranchInfo e nSlice cur q c0 cs (extractBTreeSlice e nSlice s.mem) lo hi mf
        (swarRank e.fpBits (2 * e.tMin) c0 q
          ((extractBTreeSlice e nSlice s.mem).nodes cur).keysWord)
        (laneGet e.valLaneBits ((extractBTreeSlice e nSlice s.mem).nodes cur).valsWord
          (swarRank e.fpBits (2 * e.tMin) c0 q
            ((extractBTreeSlice e nSlice s.mem).nodes cur).keysWord)) := by
  cases T with
  | leaf idx c0 =>
    obtain rfl : cur = idx := hrt.symm
    obtain ⟨_, hmeta, _⟩ := hT
    exact absurd (hmeta ▸ Nat.add_mul_mod_self_left 1 2 c0 : _) hbr_nd
  | branch idx c0 cs =>
    obtain rfl : cur = idx := hrt.symm
    exact ⟨c0, cs, rfl, descendSplitStep_branch_info hv hal_le hnf hqlo hqhi hhi hT⟩

private theorem descendSplitStep_split_bounds {w totalBits nSlice cnt r alloc : ℕ}
    {e : BTreeSliceEnv} {s : Memory.State} {kw vw : ℕ} (nd : BTreeNode)
    (hv : BTreeEnvValid w totalBits nSlice e s)
    (hcnt_lt : cnt < 2 * e.tMin - 1)
    (hal1_le : alloc + 1 ≤ nSlice) (halloc_lt : alloc < 2 ^ e.valLaneBits)
    (hkw_lt : kw < 2 ^ (cnt * (e.fpBits + 2))) (hvw_lt : vw < 2 ^ ((cnt + 1) * e.valLaneBits))
    (hr_le : r ≤ cnt) (hk_c : nd.keysWord < 2 ^ btreeKeysBits e)
    (hv_c : nd.valsWord < 2 ^ btreeValsBits e) :
    SplitNodeBitsLt e nd ∧
    wordInsertAt (e.fpBits + 2) r (splitFullNode e.fpBits e.valLaneBits e.tMin nd).sep kw <
      2 ^ btreeKeysBits e ∧
    wordInsertAt e.valLaneBits (r + 1) alloc vw < 2 ^ btreeValsBits e ∧
    alloc + 1 < 2 ^ e.valLaneBits := by
  have hsp := SplitNodeBitsLt.of_bounds nd (Nat.le_trans (by decide : 1 ≤ 3) hv.tMin_ge)
    hv.four_tMin_le_pow hk_c hv_c
  refine ⟨hsp,
    (wordInsertAt_lt hr_le hsp.sepFp hkw_lt).trans_le (Nat.pow_le_pow_right Nat.two_pos (by
      dsimp only [btreeKeysBits]
      stride_omega)),
    (wordInsertAt_lt (Nat.succ_le_succ hr_le) halloc_lt hvw_lt).trans_le
      (Nat.pow_le_pow_right Nat.two_pos (by
        dsimp only [btreeValsBits]
        stride_omega)),
    Nat.lt_of_le_of_lt hal1_le hv.nSlice_lt_pow⟩

private def DescendSplitChildSplitPre (w : ℕ) : DescendSplitChildArgs → Memory.State → Prop
  | a, s =>
    ∃ totalBits nSlice,
      BTreeEnvValid w totalBits nSlice a.env s ∧
      let sl := extractBTreeSlice a.env nSlice s.mem
      a.cur < nSlice ∧ a.childIdx < nSlice ∧ sl.alloc + 1 ≤ nSlice ∧
      a.cnt < 2 * a.env.tMin - 1 ∧ a.rank ≤ a.cnt ∧
      a.node.keysWord < 2 ^ (a.cnt * (a.env.fpBits + 2)) ∧
      a.node.valsWord < 2 ^ ((a.cnt + 1) * a.env.valLaneBits) ∧
      a.childNode.keysWord < 2 ^ btreeKeysBits a.env ∧
      a.childNode.valsWord < 2 ^ btreeValsBits a.env

private theorem node_step_fits {totalBits nSlice v q : ℕ} {e : BTreeSliceEnv} {s : Memory.State}
    (hv : BTreeEnvValid e.w totalBits nSlice e s) (hv_lt : v < nSlice) (hq : q < 2 ^ e.fpBits) :
    Fits e.w (btreeNodeOff e v) ∧ Fits e.w (btreeNodeKeysOff e v) ∧
    Fits e.w (btreeNodeKeysOff e v + btreeKeysBits e) ∧
    Fits e.w (btreeNodeValsOff e v + btreeValsBits e) ∧ Fits e.w (btreeNodeBits e) ∧
    Fits e.w e.nodeMetaBits ∧ Fits e.w (btreeKeysBits e) ∧ Fits e.w (btreeValsBits e) ∧
    Fits e.w (e.fpBits + 2) ∧ Fits e.w (2 * e.tMin) ∧ Fits e.w 2 ∧ Fits e.w 1 ∧
    Fits e.w v ∧ Fits e.w q := by
  have hfp2 := hv.fpBits_add_two_lt
  have h2_fits := hv.two_fits
  refine ⟨node_field_fits hv hv_lt (by wram_omega),
    node_field_fits hv hv_lt (by wram_omega),
    node_field_fits hv hv_lt (by wram_omega),
    node_field_fits hv hv_lt le_rfl,
    hv.nodeBits_lt,
    node_field_fits hv hv_lt (by wram_omega),
    hv.keysBits_lt.trans Nat.lt_two_pow_self,
    hv.valsBits_lt.trans Nat.lt_two_pow_self,
    hfp2.trans Nat.lt_two_pow_self, hv.two_tMin_lt, h2_fits, Nat.one_lt_two.trans h2_fits,
    hv_lt.trans hv.nSlice_lt,
    hq.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))⟩

private theorem descendSplitChild_pre_widths {totalBits nSlice cnt : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} (hv : BTreeEnvValid e.w totalBits nSlice e s)
    (hcnt : cnt < 2 * e.tMin - 1) :
    2 < 2 ^ e.w ∧
    2 * e.tMin * (e.fpBits + 2) < e.w ∧
    (cnt + 2) * e.valLaneBits < e.w ∧
    (cnt + 1) * (e.fpBits + 2) < e.w := by
  have := hv.tMin_ge
  have := hv.fpBits_pos
  exact ⟨hv.two_fits, hv.keysBits_lt,
    (Nat.mul_le_mul_right _ (by omega : cnt + 2 ≤ 2 * e.tMin)).trans_lt hv.two_valsBits_lt,
    (Nat.mul_lt_mul_of_pos_right (by omega : cnt + 1 < 2 * e.tMin) (by omega)).trans_le
      hv.keysBits_le⟩

private theorem realizes_descendSplitChildSplitGen :
    Realizes .exact descendSplitChildSplitGenProg encode encode
      DescendSplitChildSplitPre (fun _ _ => 0) := by
  have hr := realizes_readBitsAtGen
  have hsp := realizesBounded_splitFullNodeScalar.toRealizes
  have hwi := realizesBounded_wordInsertAtGen.toRealizes
  have hw4 := realizes_writeSplitFourGen
  realize
  all_goals
    clear hwords
    rcases d with ⟨e, cur, q, cnt, r, childIdx, nd, childNd⟩
    obtain ⟨totalBits, nSlice, hv, hcur_ns, hch_ns, hal1, hcnt_lt, hr_le, hkw_lt, hvw_lt,
      hk_c, hv_c⟩ := h
    rcases hv.w_eq with rfl
    obtain ⟨_, h2k_s, hvb_lt, hkb_lt⟩ := descendSplitChild_pre_widths hv hcnt_lt
    have hhd := slice_header_lt_totalBits hv
    have := hv.tMin_ge
    have hhd_fits := hv.slice_header_fits.2
    first
    | exact ⟨totalBits, rfl, hv.w_pos, hv.valLaneBits_le,
        (Nat.le_add_right _ _).trans_lt hhd, hv.frontier_le⟩
    | fits
    | (repeat rw [clientState_readBitsAtGenProg] at *
       simp only [clientResult_readBitsAtGenProg, clientResult_splitFullNodeScalarProg,
         clientResult_wordInsertAtGenProg] at *
       try rw [clientState_splitFullNodeScalarProg] at *
       try repeat rw [clientState_wordInsertAtGenProg] at *
       have hal_lt_pow : (extractBTreeSlice e nSlice s.mem).alloc < 2 ^ e.valLaneBits :=
         (by omega : (extractBTreeSlice e nSlice s.mem).alloc < nSlice).trans hv.nSlice_lt_pow
       obtain ⟨hsp, hp_k, hp_v, hal1_lt⟩ :=
         descendSplitStep_split_bounds childNd hv hcnt_lt hal1 hal_lt_pow hkw_lt hvw_lt hr_le
           hk_c hv_c
       dsimp only [extractBTreeSlice] at hal_lt_pow hal1_lt hp_v
       have h2_fits := hv.two_fits
       have hmP : 2 * (cnt + 1) < 2 ^ e.nodeMetaBits :=
         (by omega : 2 * (cnt + 1) < 4 * e.tMin).trans_le hv.four_tMin_le_pow
       have hmP_fits : Fits e.w (2 * (cnt + 1)) :=
         hmP.trans_le (Nat.pow_le_pow_right Nat.two_pos hv.nodeMetaBits_le)
       have hfp2_fits : Fits e.w (e.fpBits + 2) := hv.fpBits_add_two_lt.trans Nat.lt_two_pow_self
       have h2t_fits : Fits e.w (2 * e.tMin) := hv.two_tMin_lt
       have hal_fits : Fits e.w _ :=
         hal_lt_pow.trans_le (Nat.pow_le_pow_right Nat.two_pos hv.valLaneBits_le)
       have hal1_fits : Fits e.w _ :=
         hal1_lt.trans_le (Nat.pow_le_pow_right Nat.two_pos hv.valLaneBits_le)
       have hpk_fits : Fits e.w _ :=
         hp_k.trans_le (Nat.pow_le_pow_right Nat.two_pos hv.keysBits_le)
       have hpv_fits : Fits e.w _ :=
         hp_v.trans_le (Nat.pow_le_pow_right Nat.two_pos hv.valsBits_lt.le)
       obtain ⟨_, _, _, _, _, _, _⟩ := hsp.fits hv
       first
       | exact hv.two_valsBits_lt
       | exact hv.tMin_ge.trans' (by decide) | exact (by omega : 2 ≤ e.fpBits + 2) | exact h2k_s
       | exact ⟨cnt, hr_le, hkb_lt, hsp.sepFp, hkw_lt⟩
       | exact ⟨cnt + 1, Nat.succ_le_succ hr_le, hvb_lt, hal_lt_pow, hvw_lt⟩
       | exact ⟨totalBits, nSlice, hv, hch_ns, Nat.lt_of_succ_le hal1, hcur_ns⟩
       | fits)

private theorem realizes_descendSplitStepGen :
    Realizes .exact descendSplitStepGenProg encode encode DescendSplitStepPre (fun _ _ => 0) := by
  have hsr := realizesBounded_swarRankScalar.toRealizes
  have hlg := realizesBounded_laneGetGen.toRealizes
  have hcs := realizes_descendSplitChildSplitGen
  realize [realizes_readBitsAtGen, realizes_readBTreeNodeGen]
  all_goals
    clear hwords
    rcases d with ⟨e, cur, q⟩
    obtain ⟨totalBits, nSlice, isR, lo, hi, mf, T, hv, hal_le, hal1_imp, hrt, hnf,
      hqlo, hqhi, hhi, hT⟩ := h
    have hcur_ns : cur < nSlice := (hrt ▸ hT.rootIdx_lt_alloc).trans_le hal_le
    rcases hv.w_eq with rfl
    obtain ⟨hM_fits, hK_fits, hKV_fits, hV_fits, hnb_fits, hnm_fits, hkb_fits, hvb_fits, hfp2_fits,
      h2t_fits, h2_fits, h1_fits, hcur_fits, hq_fits⟩ :=
      node_step_fits hv hcur_ns (hqhi.trans_lt hhi)
    dsimp only [btreeNodeOff, btreeNodeKeysOff, btreeNodeValsOff, btreeNodeBits,
      btreeKeysBits, btreeValsBits] at hM_fits hK_fits hKV_fits hV_fits hnb_fits hkb_fits hvb_fits
    have ht := hv.tMin_ge
    first
    | exact (by decide : (2 : ℕ) ≠ 0)
    | exact (by omega : 1 ≤ 2 * e.tMin)
    | (try dsimp only [btreeNodeOff, btreeNodeKeysOff, btreeNodeValsOff, btreeNodeBits,
         btreeKeysBits, btreeValsBits]
       fits)
    | (repeat rw [clientState_readBitsAtGenProg] at *
       repeat rw [clientResult_readBitsAtGenProg] at *
       dsimp only at *
       first
       | exact node_meta_bitAccess hv hcur_ns rfl
       | exact node_keys_bitAccess hv hcur_ns rfl
       | exact node_vals_bitAccess hv hcur_ns rfl
       | (have hbr_nd : ((extractBTreeSlice e nSlice s.mem).nodes cur).metaWord % 2 ≠ 1 := by
            simp only [extractBTreeSlice, ite_eq_left hcur_ns, extractBTreeNode]
            assumption
          obtain ⟨c0, cs, rfl, _, hcnt_lt, hmeta_br, _, hkw_lt, hvw_lt, hlanes, _, hr_le, _,
            _, hch_eq, hch_ns, _, hk_c, hv_c, _⟩ :=
            descendSplitStep_of_nonleaf hv hal_le hnf hqlo hqhi hhi hrt hT hbr_nd
          simp only [extractBTreeSlice, ite_eq_left hcur_ns, extractBTreeNode] at hmeta_br
          have hcnt_eq := (congrArg (· / 2) hmeta_br).trans (metaCount_mkNodeMeta false c0)
          try rw [hcnt_eq]
          repeat (first
            | rw [clientState_swarRankScalarProg] at * | rw [clientState_laneGetGenProg] at *
            | rw [clientResult_swarRankScalarProg] at * | rw [clientResult_laneGetGenProg] at *)
          simp only [extractBTreeSlice, ite_eq_left hcur_ns, extractBTreeNode] at hcnt_lt hkw_lt
          simp only [extractBTreeSlice, ite_eq_left hcur_ns, extractBTreeNode] at hvw_lt hlanes
          simp only [extractBTreeSlice, ite_eq_left hcur_ns, extractBTreeNode] at hr_le hch_eq
          simp only [extractBTreeSlice, ite_eq_left hcur_ns, extractBTreeNode] at hch_ns hk_c hv_c
          first
          | exact hv.tMin_ge.trans' (by decide) | exact hkw_lt | exact hlanes
          | exact (le_of_eq (by ring : 4 * e.tMin * (e.fpBits + 2) = _)).trans hv.two_keysBits_le
          | exact hcnt_lt.trans_le (Nat.sub_le _ _)
          | exact hv.valLaneBits_lt | exact ⟨totalBits, nSlice, hv, hch_ns⟩
          | exact ((Nat.mul_le_mul_right _ (hr_le.trans (hcnt_lt.le.trans
              (Nat.sub_le _ _)))).trans_lt hv.two_valsBits_lt).trans Nat.lt_two_pow_self
          | (obtain ⟨_, -, _, hch_res, hch_st⟩ :=
               framedTriple_iff_realization.mp (readBTreeNodeGenProg_framedTriple hv hch_ns)
             rw [hch_st, hch_res] at *
             simp only [ite_eq_left hch_ns] at hk_c hv_c
             exact ⟨totalBits, nSlice, hv, hcur_ns, hch_ns, hal1_imp (Nat.le_add_right 1 _),
               hcnt_lt, hr_le, hkw_lt, hvw_lt, hk_c, hv_c⟩)))

private theorem descendSplitStep_nonleaf_ft {w totalBits nSlice q cur c0 c₂ r_val childIdx : ℕ}
    {cs : Fin (c0 + 1) → BTreeTree} {e : BTreeSliceEnv} {s : Memory.State}
    {lo hi : ℕ} {mf : ℕ → Option ℕ} {reg : Set ℕ} {post : ℕ × ℕ → Memory.State → Prop}
    (hv : BTreeEnvValid w totalBits nSlice e s)
    (hbr : DescendBranchInfo e nSlice cur q c0 cs (extractBTreeSlice e nSlice s.mem)
      lo hi mf r_val childIdx)
    (hcont : let sl := extractBTreeSlice e nSlice s.mem
      Memory.FramedTriple w s
        (if (sl.nodes childIdx).metaWord / 2 = 2 * e.tMin - 1 then
          descendSplitChildSplitGenProg
            ⟨e, cur, q, c0, r_val, childIdx, sl.nodes cur, sl.nodes childIdx⟩
        else pure (childIdx, q)) c₂ reg post) :
    Memory.FramedTriple w s (descendSplitStepGenProg (e, (cur, q))) (12 + c₂) reg post := by
  set sl := extractBTreeSlice e nSlice s.mem
  have hnd_eq : extractBTreeNode e s.mem cur = sl.nodes cur :=
    (ite_eq_left hbr.cur_ns : sl.nodes cur = _).symm
  rcases hv.w_eq with rfl
  have hrdC := readBTreeNodeGenProg_framedTriple hv hbr.child_ns
  unfold descendSplitStepGenProg
  refine (readBitsAtGenProg_framedTriple_bind (c₂ := 10 + c₂) hv.w_pos e.streamBase
    (btreeNodeOff e cur) e.nodeMetaBits (nodeOff_lt hv hbr.cur_ns) hv.frontier_le ?_).mono
    (by omega) fun _ _ h => h
  have hm_eq : readBitsAt e.streamBase (btreeNodeOff e cur) e.nodeMetaBits e.w s.mem =
      (sl.nodes cur).metaWord := congrArg BTreeNode.metaWord hnd_eq
  dsimp only [sl] at hm_eq ⊢
  rw [hm_eq, ite_eq_right hbr.mod0, hbr.meta_eq,
    show mkNodeMeta false c0 / 2 = c0 from metaCount_mkNodeMeta false c0, pure_bind]
  refine (readBitsAtGenProg_framedTriple_bind (c₂ := 8 + c₂) hv.w_pos e.streamBase
    (btreeNodeKeysOff e cur) (btreeKeysBits e) (nodeKeysOff_lt hv hbr.cur_ns) hv.frontier_le
    ?_).mono (by omega) fun _ _ h => h
  refine (readBitsAtGenProg_framedTriple_bind (c₂ := 6 + c₂) hv.w_pos e.streamBase
    (btreeNodeValsOff e cur) (btreeValsBits e) (nodeValsOff_lt hv hbr.cur_ns) hv.frontier_le
    ?_).mono (by omega) fun _ _ h => h
  have hk_eq : readBitsAt e.streamBase (btreeNodeKeysOff e cur) (btreeKeysBits e) e.w s.mem =
      (sl.nodes cur).keysWord := congrArg BTreeNode.keysWord hnd_eq
  have hv_eq : readBitsAt e.streamBase (btreeNodeValsOff e cur) (btreeValsBits e) e.w s.mem =
      (sl.nodes cur).valsWord := congrArg BTreeNode.valsWord hnd_eq
  rw [hk_eq, hv_eq, swarRankScalarProg_eq_pure, pure_bind, ← hbr.rank_eq,
    laneGetGenProg_eq_pure, pure_bind, hbr.child_eq]
  refine hrdC.seq (c₂ := c₂) (Set.empty_subset _) ?_
  obtain ⟨_, -, _, hch_res, hch_st⟩ := framedTriple_iff_realization.mp hrdC
  rw [hch_st, hch_res, (ite_eq_left hbr.child_ns : sl.nodes childIdx = _).symm,
    (hbr.meta_eq ▸ rfl : BTreeNode.mk (mkNodeMeta false c0) (sl.nodes cur).keysWord
      (sl.nodes cur).valsWord = sl.nodes cur)]
  exact hcont

private theorem descendSplitStep_full_ft {w totalBits nSlice q cur rem c0 r_val childIdx : ℕ}
    {cs : Fin (c0 + 1) → BTreeTree} {e : BTreeSliceEnv} {s : Memory.State}
    {isR : Bool} {lo hi : ℕ} {mf : ℕ → Option ℕ}
    (hv : BTreeEnvValid w totalBits nSlice e s) (hwf : Memory.WellFormed w s)
    (hal_rem : (extractBTreeSlice e nSlice s.mem).alloc +
      min (rem + 1) (BTreeTree.branch cur c0 cs).height ≤ nSlice)
    (hT : ValidSubtree isR e.fpBits e.valLaneBits e.tMin
      (extractBTreeSlice e nSlice s.mem).alloc
      (extractBTreeSlice e nSlice s.mem).nodes lo hi mf (.branch cur c0 cs))
    (hbr : DescendBranchInfo e nSlice cur q c0 cs (extractBTreeSlice e nSlice s.mem)
      lo hi mf r_val childIdx)
    (hfull : metaCount ((extractBTreeSlice e nSlice s.mem).nodes childIdx).metaWord =
      2 * e.tMin - 1) :
    Memory.FramedTriple w s (descendSplitStepGenProg (e, (cur, q))) 54
      (e.writeRegion totalBits) fun res t =>
        Memory.WellFormed w t ∧ t.frontier = s.frontier ∧ res.2 = q ∧
        (extractBTreeSlice e nSlice t.mem).alloc ≤ nSlice ∧
        (∀ off width,
          (off + width ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e nSlice ≤ off) →
          readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) ∧
        (∀ a, a ∉ e.writeRegion totalBits → t.mem a = s.mem a) ∧
        (∀ f, descendSplitToLeaf e.fpBits e.valLaneBits e.tMin (f + 1)
            (extractBTreeSlice e nSlice s.mem) cur q =
          descendSplitToLeaf e.fpBits e.valLaneBits e.tMin f
            (extractBTreeSlice e nSlice t.mem) res.1 q) ∧
        ∃ (isR' : Bool) (lo' hi' : ℕ) (T' : BTreeTree),
          (extractBTreeSlice e nSlice t.mem).alloc + min rem T'.height ≤ nSlice ∧
          T'.rootIdx = res.1 ∧
          metaCount ((extractBTreeSlice e nSlice t.mem).nodes res.1).metaWord < 2 * e.tMin - 1 ∧
          T'.height ≤ (BTreeTree.branch cur c0 cs).height - 1 ∧
          lo' ≤ q ∧ q ≤ hi' ∧ hi' < 2 ^ e.fpBits ∧
          ValidSubtree isR' e.fpBits e.valLaneBits e.tMin
            (extractBTreeSlice e nSlice t.mem).alloc
            (extractBTreeSlice e nSlice t.mem).nodes lo' hi' mf T' := by
  set sl := extractBTreeSlice e nSlice s.mem
  have halloc1 : sl.alloc + 1 ≤ nSlice :=
    (Nat.add_le_add_left (le_min_iff.mpr ⟨Nat.succ_pos _, Nat.le_add_right 1 _⟩) _).trans hal_rem
  refine descendSplitStep_nonleaf_ft (c₂ := 42) hv hbr ?_
  dsimp only
  rw [ite_eq_left (show (sl.nodes childIdx).metaWord / 2 = 2 * e.tMin - 1 from hfull)]
  rcases hv.w_eq with rfl
  unfold descendSplitChildSplitGenProg
  have hhd := slice_header_lt_totalBits hv
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 40) hv.w_pos e.streamBase e.sliceBitOff
    e.valLaneBits (by omega) hv.frontier_le ?_
  rw [splitFullNodeScalarProg_eq_pure, pure_bind]
  dsimp only
  rw [wordInsertAtGenProg_eq_pure, pure_bind, wordInsertAtGenProg_eq_pure, pure_bind]
  obtain ⟨hsp, hp_k, hp_v, hal1_lt⟩ := descendSplitStep_split_bounds (sl.nodes childIdx) hv
    hbr.cnt_lt halloc1 hbr.alloc_lt_pow hbr.kw_lt hbr.vw_lt hbr.rank_le
    hbr.child_kw_lt hbr.child_vw_lt
  have hcnt4 : 2 * (c0 + 1) < 4 * e.tMin := by
    have := hbr.cnt_lt
    have := hv.tMin_ge
    omega
  have hw4 := writeSplitFour_ft (i₂ := sl.alloc) (nd₃ := ⟨2 * (c0 + 1), _, _⟩) hv hwf
    hbr.child_ns (by omega) hbr.cur_ns hsp.leftMeta hsp.leftKeys hsp.leftVals
    hsp.rightMeta hsp.rightKeys hsp.rightVals (hcnt4.trans_le hv.four_tMin_le_pow)
    hp_k hp_v hal1_lt
  obtain ⟨_, t', _, hws_st, _, _, hwf', hfr', hsl', hdj', hmem'⟩ := hw4.exists_eq
  refine hw4.seq (c₂ := 0) le_rfl ?_
  rw [hws_st, ← apply_ite pure]
  obtain ⟨isRn, Tn, lon, hin, hrtn, hcntn, hhtn, hlon, hhin, hhin_lt, hvTn⟩ :=
    splitFullChild_branch_valid (r_fin := ⟨r_val, hbr.rank_lt⟩) (hv.tMin_ge.trans' (by decide))
      hbr.child_lo_le hbr.child_q_le hbr.child_hi_lt hT (hbr.child_rt ▸ hfull)
  framed_triple
  rw [apply_ite Prod.fst, (rfl : readBitsAt _ _ _ _ _ = sl.alloc)]
  have hci_ht : Tn.height ≤ (BTreeTree.branch cur c0 cs).height - 1 := hhtn.trans hbr.child_ht
  have hrk_eq := hbr.rank_eq
  dsimp only [sl] at hrk_eq hsl' hrtn hcntn hvTn
  rw [← hbr.child_rt] at hrtn hcntn hvTn
  simp only [wordInsertAt] at hrtn hcntn hvTn
  have hmk : mkNodeMeta false (c0 + 1) = 2 * (c0 + 1) := by
    simp only [mkNodeMeta, Bool.false_eq_true, ↓reduceIte, zero_add]
  rw [hmk] at hcntn hvTn
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hht, _⟩ := hT
  have hht_pos : 1 ≤ (BTreeTree.branch cur c0 cs).height :=
    (BTreeTree.height_branch_of_eq hht).symm ▸ Nat.le_add_right 1 _
  refine ⟨hwf', hfr', by split_ifs <;> rfl, hsl' ▸ halloc1, hdj', hmem', fun f => by
      simp only [sl, descendSplitToLeaf, hbr.meta_eq, metaIsLeaf_mkNodeMeta,
        metaCount_mkNodeMeta, Bool.false_eq_true, ↓reduceIte, ← hrk_eq, hbr.child_eq,
        beq_iff_eq, ite_eq_left hfull, hsl', hmk, wordInsertAt]
      split_ifs <;> rfl, isRn, lon, hin, Tn, by
      rw [hsl']
      have hm1 := Nat.min_le_left rem Tn.height
      have hm2 := Nat.min_le_right rem Tn.height
      have hmin : 1 + min rem Tn.height ≤ min (rem + 1) (BTreeTree.branch cur c0 cs).height :=
        le_min (by omega) (by omega)
      exact (Nat.add_assoc _ 1 _).symm ▸ hal_rem.trans' (Nat.add_le_add_left hmin _),
    hrtn, hsl' ▸ hcntn, hci_ht, hlon, hhin, hhin_lt, hsl' ▸ hvTn⟩

private theorem descendSplitStep_ft {w totalBits nSlice q cur rem : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} {isR : Bool} {lo hi : ℕ} {mf : ℕ → Option ℕ} {T : BTreeTree}
    (hv : BTreeEnvValid w totalBits nSlice e s) (hwf : Memory.WellFormed w s)
    (hal_rem : (extractBTreeSlice e nSlice s.mem).alloc + min (rem + 1) T.height ≤ nSlice)
    (hrt : T.rootIdx = cur)
    (hnf : metaCount ((extractBTreeSlice e nSlice s.mem).nodes cur).metaWord < 2 * e.tMin - 1)
    (hqlo : lo ≤ q) (hqhi : q ≤ hi) (hhi : hi < 2 ^ e.fpBits)
    (hT : ValidSubtree isR e.fpBits e.valLaneBits e.tMin
      (extractBTreeSlice e nSlice s.mem).alloc
      (extractBTreeSlice e nSlice s.mem).nodes lo hi mf T) :
    let sl := extractBTreeSlice e nSlice s.mem
    DescendSplitStepPre w (e, (cur, q)) s ∧
    Memory.FramedTriple w s (descendSplitStepGenProg (e, (cur, q))) 54
      (e.writeRegion totalBits) fun res t =>
        Memory.WellFormed w t ∧ t.frontier = s.frontier ∧ res.2 = q ∧
        (extractBTreeSlice e nSlice t.mem).alloc ≤ nSlice ∧
        (∀ off width,
          (off + width ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e nSlice ≤ off) →
          readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) ∧
        (∀ a, a ∉ e.writeRegion totalBits → t.mem a = s.mem a) ∧
        (∀ f, descendSplitToLeaf e.fpBits e.valLaneBits e.tMin (f + 1) sl cur q =
          descendSplitToLeaf e.fpBits e.valLaneBits e.tMin f
            (extractBTreeSlice e nSlice t.mem) res.1 q) ∧
        ∃ (isR' : Bool) (lo' hi' : ℕ) (T' : BTreeTree),
          (extractBTreeSlice e nSlice t.mem).alloc + min rem T'.height ≤ nSlice ∧
          T'.rootIdx = res.1 ∧
          metaCount ((extractBTreeSlice e nSlice t.mem).nodes res.1).metaWord < 2 * e.tMin - 1 ∧
          T'.height ≤ T.height - 1 ∧ lo' ≤ q ∧ q ≤ hi' ∧ hi' < 2 ^ e.fpBits ∧
          ValidSubtree isR' e.fpBits e.valLaneBits e.tMin
            (extractBTreeSlice e nSlice t.mem).alloc
            (extractBTreeSlice e nSlice t.mem).nodes lo' hi' mf T' := by
  set sl := extractBTreeSlice e nSlice s.mem
  have hal_le : sl.alloc ≤ nSlice := (Nat.le_add_right _ _).trans hal_rem
  have hcur_ns : cur < nSlice := (hrt ▸ hT.rootIdx_lt_alloc).trans_le hal_le
  refine ⟨⟨totalBits, nSlice, isR, lo, hi, mf, T, hv, hal_le, fun hpos =>
    (Nat.add_le_add_left (Nat.le_min.mpr ⟨Nat.succ_pos _, hpos⟩) sl.alloc).trans hal_rem,
    hrt, hnf, hqlo, hqhi, hhi, hT⟩, ?_⟩
  cases T with
  | leaf idx c0 =>
    obtain rfl : cur = idx := hrt.symm
    have ⟨_, hmeta', _⟩ := hT
    have hmeta : ((extractBTreeSlice e nSlice s.mem).nodes cur).metaWord = mkNodeMeta true c0 :=
      hmeta'
    rcases hv.w_eq with rfl
    have hnd_eq : extractBTreeNode e s.mem cur = sl.nodes cur := (ite_eq_left hcur_ns : _).symm
    unfold descendSplitStepGenProg
    refine (readBitsAtGenProg_framedTriple_bind (c₂ := 0) hv.w_pos e.streamBase (btreeNodeOff e cur)
      e.nodeMetaBits (nodeOff_lt hv hcur_ns) hv.frontier_le ?_).mono (by omega) fun _ _ h => h
    rw [show readBitsAt e.streamBase (btreeNodeOff e cur) e.nodeMetaBits e.w s.mem =
        (sl.nodes cur).metaWord from congrArg BTreeNode.metaWord hnd_eq,
      ite_eq_left (hmeta ▸ Nat.add_mul_mod_self_left 1 2 c0)]
    framed_triple
    exact ⟨hwf, rfl, rfl, hal_le, fun _ _ _ => rfl, fun _ _ => rfl, fun f => by
        dsimp only [sl]
        cases f <;> simp only [descendSplitToLeaf, hmeta, metaIsLeaf_mkNodeMeta, ↓reduceIte],
      isR, lo, hi, .leaf cur c0, by simpa only [BTreeTree.height, Nat.min_zero] using hal_rem,
      rfl, hnf, le_rfl, hqlo, hqhi, hhi, hT⟩
  | branch idx c0 cs =>
    obtain rfl : cur = idx := hrt.symm
    have hbr := descendSplitStep_branch_info hv hal_le hnf hqlo hqhi hhi hT
    set r_val := swarRank e.fpBits (2 * e.tMin) c0 q (sl.nodes cur).keysWord
    set childIdx := laneGet e.valLaneBits (sl.nodes cur).valsWord r_val
    by_cases hfull : metaCount (sl.nodes childIdx).metaWord = 2 * e.tMin - 1
    · exact descendSplitStep_full_ft hv hwf hal_rem hT hbr hfull
    · refine (descendSplitStep_nonleaf_ft (c₂ := 0) hv hbr ?_).mono
        (by omega) fun _ _ h => h
      dsimp only
      rw [ite_eq_right (show (sl.nodes childIdx).metaWord / 2 ≠ _ from hfull)]
      framed_triple
      dsimp only
      refine ⟨hwf, rfl, rfl, hal_le, fun _ _ _ => rfl, fun _ _ => rfl, fun f => by
          dsimp only [sl, childIdx, r_val]
          simp only [descendSplitToLeaf, hbr.meta_eq, metaIsLeaf_mkNodeMeta,
            metaCount_mkNodeMeta, Bool.false_eq_true, ↓reduceIte]
          rw [ite_eq_right (by simpa only [beq_iff_eq] using hfull)],
        false, _, _, _, hal_rem.trans' (Nat.add_le_add_left (le_min
          (min_le_of_left_le (Nat.le_succ _)) (min_le_of_right_le
            (hbr.child_ht.trans (Nat.sub_le _ _)))) _),
        hbr.child_rt.symm, lt_of_le_of_ne
          (hbr.child_rt ▸ hbr.child_valid.root_metaCount_le)
          (by simpa only [← hbr.child_rt] using hfull),
        hbr.child_ht, hbr.child_lo_le, hbr.child_q_le, hbr.child_hi_lt, hbr.child_valid⟩

/-- Bounded iterative proactive-splitting root-to-leaf descent (`((e, (cur₀, q)), fuel) ↦
(leafIdx, q)`). -/
def descendSplitLoopProg : (BTreeSliceEnv × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((e, st₀), fuel) => iterate descendSplitStepGenProg e fuel st₀

/-- Loop safety precondition for `descendSplitLoopProg` (`d = ((e, st₀), fuel)`). -/
def DescendSplitLoopPre (w : ℕ) : (BTreeSliceEnv × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((e, st₀), fuel), s =>
    iterationSafe descendSplitStepGenProg DescendSplitStepPre w e fuel st₀ s

/-- Uniform `Realizes .exact` certificate for `descendSplitLoopProg`. -/
theorem realizes_descendSplitLoop :
    Realizes .exact descendSplitLoopProg encode encode DescendSplitLoopPre (fun _ _ => 0) :=
  Realizes.iterate₀ encode encode realizes_descendSplitStepGen fun ⟨e, cur, q⟩ s => by
    dsimp only [descendSplitStepGenProg]
    prog_cost [memoryCost_readBitsAtGenProg]

/-- `Memory.FramedTriple` specification of `descendSplitLoopProg` (`cost ≤ 54 * fuel`). -/
theorem descendSplitLoopProg_framedTriple {w totalBits nSlice fuel q : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} {mapFn : ℕ → Option ℕ} {T₀ : BTreeTree}
    (hv : BTreeEnvValid w totalBits nSlice e s) (hwf : Memory.WellFormed w s)
    (hal_ht : (extractBTreeSlice e nSlice s.mem).alloc + T₀.height ≤ nSlice)
    (hnf : metaCount ((extractBTreeSlice e nSlice s.mem).nodes T₀.rootIdx).metaWord <
      2 * e.tMin - 1)
    (hht_le : T₀.height ≤ fuel) (hq_lt : q < 2 ^ e.fpBits)
    (hT : ValidSubtree true e.fpBits e.valLaneBits e.tMin
      (extractBTreeSlice e nSlice s.mem).alloc
      (extractBTreeSlice e nSlice s.mem).nodes 0 (2 ^ e.fpBits - 1) mapFn T₀) :
    let sl := extractBTreeSlice e nSlice s.mem
    let prog := descendSplitLoopProg ((e, (T₀.rootIdx, q)), fuel)
    DescendSplitLoopPre w ((e, (T₀.rootIdx, q)), fuel) s ∧
    Memory.FramedTriple w s prog (54 * fuel) (e.writeRegion totalBits) fun res t =>
      Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
      (∀ off width,
        (off + width ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e nSlice ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) ∧
      (∀ a, a ∉ e.writeRegion totalBits → t.mem a = s.mem a) ∧
      (extractBTreeSlice e nSlice t.mem, res.1) =
        descendSplitToLeaf e.fpBits e.valLaneBits e.tMin fuel sl T₀.rootIdx q ∧
      res.2 = q ∧
      (extractBTreeSlice e nSlice t.mem).alloc ≤ nSlice ∧
      ∃ (isR' : Bool) (cntL loL hiL : ℕ),
        cntL < 2 * e.tMin - 1 ∧ loL ≤ q ∧ q ≤ hiL ∧ hiL < 2 ^ e.fpBits ∧
        ValidSubtree isR' e.fpBits e.valLaneBits e.tMin
          (extractBTreeSlice e nSlice t.mem).alloc
          (extractBTreeSlice e nSlice t.mem).nodes loL hiL mapFn (.leaf res.1 cntL) := by
  intro sl prog
  dsimp only [prog, descendSplitLoopProg]
  have hal_le : sl.alloc ≤ nSlice := (Nat.le_add_right _ _).trans hal_ht
  have hhi : 2 ^ e.fpBits - 1 < 2 ^ e.fpBits := Nat.sub_one_lt (Nat.two_pow_pos _).ne'
  refine Memory.FramedTriple.iterate
    (fun k st t =>
      Memory.WellFormed w t ∧ t.frontier = s.frontier ∧ st.2 = q ∧
      (extractBTreeSlice e nSlice t.mem).alloc ≤ nSlice ∧
      (∀ off width,
        (off + width ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e nSlice ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) ∧
      (∀ a, a ∉ e.writeRegion totalBits → t.mem a = s.mem a) ∧
      (∀ f, descendSplitToLeaf e.fpBits e.valLaneBits e.tMin (k + f) sl T₀.rootIdx q =
        descendSplitToLeaf e.fpBits e.valLaneBits e.tMin f
          (extractBTreeSlice e nSlice t.mem) st.1 q) ∧
      ∃ (isR : Bool) (lo hi : ℕ) (T : BTreeTree),
        (extractBTreeSlice e nSlice t.mem).alloc + min (fuel - k) T.height ≤ nSlice ∧
        T.rootIdx = st.1 ∧
        metaCount ((extractBTreeSlice e nSlice t.mem).nodes st.1).metaWord < 2 * e.tMin - 1 ∧
        T.height ≤ fuel - k ∧ lo ≤ q ∧ q ≤ hi ∧ hi < 2 ^ e.fpBits ∧
        ValidSubtree isR e.fpBits e.valLaneBits e.tMin
          (extractBTreeSlice e nSlice t.mem).alloc
          (extractBTreeSlice e nSlice t.mem).nodes lo hi mapFn T)
    ⟨hwf, rfl, rfl, hal_le, fun _ _ _ => rfl, fun _ _ => rfl, fun f => by rw [Nat.zero_add],
      true, 0, 2 ^ e.fpBits - 1, T₀, (Nat.add_le_add_left (Nat.min_le_right _ _) _).trans hal_ht,
      rfl, hnf, by omega, Nat.zero_le q, Nat.le_sub_one_of_lt hq_lt, hhi, hT⟩
    (fun k hk ⟨cur, q'⟩ t ⟨hwf_t, hfr_t, hq_t, _, hdj_t, hmem_t, hdesc,
        isR, lo, hi, T, hal_rem, hrt_t, hnf_t, hht_t, hqlo, hqhi, hhi_t, hv_T⟩ _ => by
      subst hq_t
      have hrem_eq : fuel - k = (fuel - (k + 1)) + 1 := by omega
      rw [hrem_eq] at hal_rem
      obtain ⟨hpre, hstep⟩ := descendSplitStep_ft (rem := fuel - (k + 1))
        (hv.of_frontier hfr_t.symm.le) hwf_t hal_rem hrt_t hnf_t hqlo hqhi hhi_t hv_T
      refine ⟨hpre, hstep.mono le_rfl fun res t' ⟨hwf', hfr', hq', hal', hdj', hmem', hd',
          isR', lo', hi', T', hrem', hrt', hnf', hht', hlo', hhi', hlt', hv'⟩ =>
        ⟨hwf', hfr'.trans hfr_t, hq', hal', fun o wi hd => (hdj' o wi hd).trans (hdj_t o wi hd),
          fun a ha => (hmem' a ha).trans (hmem_t a ha), fun f => by
            rw [Nat.add_assoc, Nat.add_comm 1 f, hdesc (f + 1), hd' f],
          isR', lo', hi', T', hrem', hrt', hnf', by omega, hlo', hhi', hlt', hv'⟩⟩)
    fun res t ⟨hwf_t, hfr_t, hq_t, hal_t, hdj_t, hmem_t, hdesc, isR, lo, hi, T, _, hrt_t, hnf_t,
        hht_t, hqlo, hqhi, hhi_t, hv_T⟩ _ => by
      have hd0 := hdesc 0
      rw [Nat.add_zero, descendSplitToLeaf] at hd0
      cases T with
      | branch =>
        simp only [BTreeTree.height, Nat.sub_self] at hht_t
        omega
      | leaf idx cnt =>
        rw [BTreeTree.rootIdx] at hrt_t
        have ⟨_, hmeta_l, _⟩ := hv_T
        rw [← hrt_t] at hnf_t
        have hcnt : cnt < 2 * e.tMin - 1 := by rwa [hmeta_l, metaCount_mkNodeMeta] at hnf_t
        exact ⟨hwf_t, hfr_t, hdj_t, hmem_t, hd0.symm, hq_t, hal_t,
          isR, cnt, lo, hi, hcnt, hqlo, hqhi, hhi_t, hrt_t ▸ hv_T⟩

private example :
    ∃ (e : BTreeSliceEnv) (s₀ s₁ s₂ s₃ : Memory.State) (leafIdx : ℕ),
      Memory.FramedTriple 128 s₀ (ensureRootSliceGenProg e) 22 (e.writeRegion 4000)
        (fun _ t => t = s₁) ∧
      Memory.FramedTriple 128 s₁ (splitRootIfFullGenProg e) 50 (e.writeRegion 4000)
        (fun _ t => t = s₂) ∧
      DescendSplitLoopPre 128 ((e, ((extractBTreeSlice e 48 s₂.mem).root, 3)), hMaxBTree) s₂ ∧
      Memory.FramedTriple 128 s₂
        (descendSplitLoopProg ((e, ((extractBTreeSlice e 48 s₂.mem).root, 3)), hMaxBTree))
        (54 * hMaxBTree) (e.writeRegion 4000) (fun r t => r = (leafIdx, 3) ∧ t = s₃) ∧
      (∀ off width,
        (off + width ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e 48 ≤ off) →
        readBitsAt e.streamBase off width 128 s₃.mem =
          readBitsAt e.streamBase off width 128 s₀.mem) := by
  let e : BTreeSliceEnv := ⟨128, 0, 0, 4, 6, 4, 3⟩
  let sInit : Memory.State := { mem := fun _ => 0, frontier := 50 }
  have hvInit : BTreeEnvValid 128 4000 48 e sInit :=
    ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, (by decide : 0 + btreeSliceBits e 48 < 2 ^ 12).trans
        (Nat.pow_lt_pow_right (by decide) (by decide)), by decide⟩
  have hwfInit : Memory.WellFormed 128 sInit := ⟨by decide, fun _ => Nat.two_pow_pos 128⟩
  obtain ⟨_, s₀, _, _, -, _, hwf₀, hfr₀, ha₀, _, hrep₀, _, _⟩ :=
    (btreeResetGenProg_framedTriple hvInit hwfInit).exists_eq
  have hv₀ := hvInit.of_frontier hfr₀.symm.le
  obtain ⟨ha0_pos, ha0_eq, T₀, hT0_rt, _, hT0⟩ := ensureRootSlice_rep hrep₀
  obtain ⟨_, s₁, _, _, hens, _, hwf₁, hfr₁, hsl₁, hdj₁, _⟩ :=
    (ensureRootSliceGenProg_framedTriple hv₀ hwf₀).exists_eq
  have hv₁ := hv₀.of_frontier hfr₁.symm.le
  rw [← hsl₁] at hT0 hT0_rt
  have ha0_bd : (extractBTreeSlice e 48 s₁.mem).alloc + hMaxBTree + 2 ≤ 48 := by
    rw [hsl₁, ha0_eq, ha₀, hMaxBTree_eq]
    decide
  have hrt₁_ns : (extractBTreeSlice e 48 s₁.mem).root < 48 :=
    (hT0_rt ▸ hT0.rootIdx_lt_alloc).trans_le (by omega)
  obtain ⟨_, s₂, _, _, hsp, _, hwf₂, hfr₂, hsl₂, hdj₂, _⟩ :=
    (splitRootIfFullGenProg_framedTriple hv₁ hwf₁ hrt₁_ns (fun _ => by omega)).exists_eq
  have hv₂ := hv₁.of_frontier hfr₂.symm.le
  obtain ⟨_, ha1_le, _, T₁, hT1_rt, hT1_nf, _, _, hT1⟩ := splitRootIfFull_spec hv₀.tMin_ge
    (hsl₁ ▸ ha0_pos) (Nat.lt_of_le_of_lt (by omega) hv₀.nSlice_lt_pow) hT0_rt hT0
  rw [← hsl₂] at ha1_le hT1_rt hT1_nf hT1
  obtain ⟨hsafe, hloop⟩ := descendSplitLoopProg_framedTriple (fuel := hMaxBTree) (q := 3)
    hv₂ hwf₂ (by omega) (hT1_rt ▸ hT1_nf) (by omega) (by decide) hT1
  obtain ⟨⟨leafIdx, _⟩, s₃, -, -, hlp_ft, -, _, _, hdj₃, _, _, hq', _⟩ := hloop.exists_eq
  refine ⟨e, s₀, s₁, s₂, s₃, leafIdx, hens.mono le_rfl fun _ _ h => h.2,
    hsp.mono le_rfl fun _ _ h => h.2, hT1_rt ▸ hsafe,
    hT1_rt ▸ hlp_ft.mono le_rfl fun r t ⟨hr, ht⟩ => ⟨hr.trans (hq' ▸ rfl), ht⟩,
    fun o wi hd => (hdj₃ o wi hd).trans ((hdj₂ o wi hd).trans (hdj₁ o wi hd))⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree

end
