/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FallbackPromoteProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.UpdateSimp

/-!
# Fallback Pool Conditional Promotion and Block Demotion (`FallbackDemoteProg`)

This module is an intermediate certified-execution building block toward the `#3167` and `#5356`
resizable succinct dictionary realizations ([BenderFarachColtonKuszmaulKuszmaul2024]), built atop
`FallbackPromoteProg`. Downstream fallback tail-pop, deletion, and transition routines consume
`fbMaybePromoteProg` and `fbDemoteBlkProg` under `#3167` and `#5356`.

1. **Conditional single-block promotion (`fbMaybePromoteProg`):**
   Reads `nSide` and `fullBlocks` from `L.mp`, invokes `fbPromoteOneBlockProg` whenever
   `5 * L.mp.M * L.mp.K < tailLen`, and leaves memory untouched otherwise (`RealizesBounded .exact`,
   `¬ReadsWidth`, frame `L.OwnsAddr`), establishing `tailLen' + L.mp.K ≤ 6 * L.mp.M * L.mp.K`.
2. **Tail right-shift and head-fill loops:**
   Private `Memory.FramedTriple.iterate` loops over `BlockPoolLayout × ℕ` to shift
   `ownerTail[0 .. count)` right by `shift` (upper-bound cost `7 * count`) and fill
   `ownerTail[0 .. count)` with a bucket index (upper-bound cost `5 * count`) inside `tailOwnerReg`.
3. **Full-block demotion (`fbDemoteBlkProg`):**
   Demotes full block `blk < fullBlocks` by swapping its `K` virtual slots and block-owner lane with
   `lastBlk = fullBlocks - 1` via `fbSwapRangeProg`, shifting `ownerTail` right by `K`, filling
   `ownerTail[0 .. K)` with the demoted block owner, and writing `fullBlocks := lastBlk`
   (`RealizesBounded .exact`, `¬ReadsWidth`, upper-bound cost `7 * tailLen + 86 * L.mp.K + 15`,
   frame `L.OwnsAddr`, plus cost-`2` `fbDemoteBlkProg_noop_spec` when `fullBlocks ≤ blk`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fbMaybePromoteProg`: conditional
  heavy-tail promotion routine invoking `fbPromoteOneBlockProg` when `5 * M * K < tailLen`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fbDemoteBlkProg`: full-block
  demotion routine swapping block `blk` with `fullBlocks - 1` and prepending it to `ownerTail`.

## Main results

* `frontier_fbMaybePromoteProg`, `realizesBounded_fbMaybePromote`, `fbMaybePromoteProg_spec`:
  frontier preservation, `RealizesBounded .exact` (`¬ReadsWidth`), and `Memory.FramedTriple`
  specification for `fbMaybePromoteProg`.
* `frontier_fbDemoteBlkProg`, `realizesBounded_fbDemoteBlk`, `fbDemoteBlkProg_noop_spec`,
  `fbDemoteBlkProg_framed`, `fbDemoteBlkProg_spec`: frontier preservation, `RealizesBounded .exact`
  (`¬ReadsWidth`), out-of-bounds no-op specification, structural `Memory.FramedTriple` summary,
  and full `FallbackState.ValidWith` / `PoolItemsRefines` preservation for `fbDemoteBlkProg`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.WordRAM.Resizable

private theorem blk_lane_eq {mp : BlockPoolLayout} {mem : ℕ → ℕ} {blk : ℕ}
    (hblk : blk < mp.maxBlks) :
    readPacked mp.blkBase mp.ptrBits mp.w mem (4 * blk + 1) =
      (extractFallback mp mem).ownerBlk blk := by
  dsimp only [extractFallback, BlockPoolLayout.rdBlkMeta1]
  exact (ite_eq_left hblk).symm

private theorem wrTail_extract_step {mp : BlockPoolLayout} {w idx val : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hv : mp.Valid w) (hfr : mp.inFrontier s.frontier)
    (hidx : idx < 8 * mp.M * mp.K) (hval : val < 2 ^ mp.ptrBits) :
    Memory.FramedTriple w s (wrTailOwnerProg (mp, (2 * idx, val))) 4 mp.tailOwnerReg
      fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
        extractFallback mp t.mem =
          { extractFallback mp s.mem with
            ownerTail := Function.update (extractFallback mp s.mem).ownerTail idx val } := by
  obtain ⟨_, _, _, _, _, htoFr⟩ := BlockPoolLayout.inFrontier_bounds hfr
  refine ((ft_wrPacked hv hwf htoFr (BlockPoolLayout.tailOwner_idx_lt hidx).1 Set.Subset.rfl
    (val := val)).wellFormed hwf).mono le_rfl fun _ t ⟨⟨_, ht⟩, hwfT⟩ =>
    ⟨hwfT, ht ▸ rfl, (congrArg (extractFallback mp ∘ Memory.State.mem) ht).trans
      (extractFallback_writeOwnerTail hv hidx hval)⟩

private theorem demote_range_disj {blk lastBlk fb0 k nSide : ℕ}
    (hblk : blk < fb0) (hlast : lastBlk = fb0 - 1) (hbl : fb0 * k ≤ nSide) :
    blk * k + k ≤ nSide ∧ lastBlk * k + k ≤ nSide ∧
      (blk * k = lastBlk * k ∨ blk * k + k ≤ lastBlk * k ∨ lastBlk * k + k ≤ blk * k) := by
  refine ⟨by stride_omega, by stride_omega, ?_⟩
  rcases Nat.eq_or_lt_of_le (show blk ≤ lastBlk by omega) with rfl | hlt
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (by stride_omega))

private theorem demote_sigma_last {blk lastBlk k off : ℕ} (hle : blk ≤ lastBlk) (hoff : off < k) :
    swapRangeIdx (blk * k) (lastBlk * k) k (lastBlk * k + off) = blk * k + off := by
  unfold swapRangeIdx
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · rw [ite_eq_left ⟨Nat.le_add_right _ _, by omega⟩, Nat.add_sub_cancel_left]
  · have hsep : blk * k + k ≤ lastBlk * k := by stride_omega
    rw [ite_eq_right (by omega), ite_eq_left ⟨Nat.le_add_right _ _, by omega⟩,
      Nat.add_sub_cancel_left]

/-! ## Section 1: Conditional Single-Block Promotion (`fbMaybePromoteProg`) -/

private def fbMaybePromoteCheckProg : BlockPoolSysLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (nSide, fb0)) =>
    if fb0 ≤ nSide / L.mp.K then
      if 5 * L.mp.M * L.mp.K < nSide - fb0 * L.mp.K then
        fbPromoteOneBlockProg L
      else pure ()
    else pure ()

private theorem realizesBounded_fbMaybePromoteCheck :
    RealizesBounded .exact fbMaybePromoteCheckProg
      (WordEncoding.encode (α := BlockPoolSysLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hpr := realizesBounded_fbPromoteOneBlock
  realize
  all_goals
    rcases d with ⟨L, nSide, fb0⟩
    obtain ⟨hv, hmpFr, hioFr⟩ := h
    have hnsW : nSide < 2 ^ w := hwords 27
    have h16 : 16 * L.mp.M * L.mp.K < 2 ^ w := hv.mp_valid.fit_tailOwner
    have h11 := hv.mp_valid.eleven_le_w
    have h5m : 5 * L.mp.M ≤ 5 * L.mp.M * L.mp.K := Nat.le_mul_of_pos_right _ hv.mp_valid.K_pos
    have h5le : 5 * L.mp.M * L.mp.K ≤ 16 * L.mp.M * L.mp.K :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have hK := hv.mp_valid.K_pos
    dsimp only [Fits] at *
    first | exact hv | exact ⟨hmpFr, hioFr⟩ | exact hK.ne' | stride_omega

/-- Conditionally promote one heavy tail block via `fbPromoteOneBlockProg` whenever
`5 * L.mp.M * L.mp.K < tailLen`, guaranteeing `tailLen' + L.mp.K ≤ 6 * L.mp.M * L.mp.K`
(`¬ReadsWidth`, frame `L.OwnsAddr`). -/
def fbMaybePromoteProg (L : BlockPoolSysLayout) : Memory.Prog Unit := do
  let nSide ← Memory.read L.mp.hdrBase
  let fb0 ← Memory.read (L.mp.hdrBase + 1)
  fbMaybePromoteCheckProg (L, (nSide, fb0))

/-- `fbMaybePromoteProg` preserves `s.frontier`. -/
theorem frontier_fbMaybePromoteProg (L : BlockPoolSysLayout) (s : Memory.State)
    (hw : 0 < L.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbMaybePromoteProg L)).frontier = s.frontier := by
  unfold fbMaybePromoteProg fbMaybePromoteCheckProg
  rw [StateTransitionSpec.clientState_bind, clientState_read,
    StateTransitionSpec.clientState_bind, clientState_read]
  dsimp only
  split_ifs
  · exact frontier_fbPromoteOneBlockProg L s hw
  all_goals rfl

/-- Parameter-free `RealizesBounded .exact` certificate for `fbMaybePromoteProg` (`¬ReadsWidth`).
-/
theorem realizesBounded_fbMaybePromote :
    RealizesBounded .exact fbMaybePromoteProg
      (WordEncoding.encode (α := BlockPoolSysLayout)) (WordEncoding.encode (α := Unit))
      (fun w L s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hchk := realizesBounded_fbMaybePromoteCheck
  realize
  all_goals
    obtain ⟨hv, hmpFr, hioFr⟩ := h
    have hhb := (BlockPoolLayout.inFrontier_bounds hmpFr).1
    have hfrW := hmem.frontier_fits
    have h11 := hv.mp_valid.eleven_le_w
    dsimp only [Fits] at *
    first | exact hv | exact ⟨hmpFr, hioFr⟩ | omega

/-- `Memory.FramedTriple` specification for `fbMaybePromoteProg` (frame `L.OwnsAddr`).
Requires `fullBlocks < L.mp.maxBlks` only when promotion actually triggers
(`5 * L.mp.M * L.mp.K < tailLen`). -/
theorem fbMaybePromoteProg_spec {U V bBits w slack : ℕ} {hBkt : ℕ → ℕ}
    {s_abs : Fin U → Option (Fin V)} {L : BlockPoolSysLayout} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hfb : (extractFallback L.mp s₀.mem).Valid)
    (hfbMb : 5 * L.mp.M * L.mp.K < (extractFallback L.mp s₀.mem).tailLen →
      (extractFallback L.mp s₀.mem).fullBlocks < L.mp.maxBlks)
    (hio : L.io.StateInvWithSlack s₀.mem (extractFallback L.mp s₀.mem).nSide slack)
    (href : PoolItemsRefines U V bBits hBkt (extractFallback L.mp s₀.mem).nSide
      (extractFallback L.mp s₀.mem).owner (slotIoPairAt L.io s₀.mem) s_abs) :
    let fb := extractFallback L.mp s₀.mem
    let tl := fb.tailLen
    Memory.FramedTriple w s₀ (fbMaybePromoteProg L)
      ((3 * tl + 1) * L.mp.M + (3 * tl + 93) * L.mp.K + 7 * (tl - L.mp.K) + 9) L.OwnsAddr
      fun r t =>
        let fb' := extractFallback L.mp t.mem
        r = () ∧ Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        fb'.nSide = fb.nSide ∧ fb.fullBlocks ≤ fb'.fullBlocks ∧
        fb'.tailLen + L.mp.K ≤ 6 * L.mp.M * L.mp.K ∧ fb'.Valid ∧
        L.io.StateInvWithSlack t.mem fb.nSide slack ∧
        PoolItemsRefines U V bBits hBkt fb.nSide fb'.owner (slotIoPairAt L.io t.mem) s_abs ∧
        (∀ p < fb.fullBlocks * L.mp.K,
          slotIoPairAt L.io t.mem p = slotIoPairAt L.io s₀.mem p ∧ fb'.owner p = fb.owner p) ∧
        (L.io.usePaged ≠ 0 →
          extractPageUnperm L.io.pgL t.mem = extractPageUnperm L.io.pgL s₀.mem ∧
          ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
            slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  dsimp only
  set fb := extractFallback L.mp s₀.mem
  set tl := fb.tailLen
  have hhb := (BlockPoolLayout.inFrontier_bounds hfr.1).1
  have hK := hv.mp_valid.K_pos
  have hdiv : fb.fullBlocks ≤ fb.nSide / L.mp.K := by
    have hbl : fb.fullBlocks * L.mp.K ≤ fb.nSide := hfb.blocks_le
    stride_omega
  have hkMk : L.mp.K ≤ L.mp.M * L.mp.K := Nat.le_mul_of_pos_left _ hv.mp_valid.hM
  have h56 : 5 * L.mp.M * L.mp.K + L.mp.M * L.mp.K = 6 * L.mp.M * L.mp.K := by
    rw [← Nat.add_mul]
    exact congrArg (· * L.mp.K) (by omega : 5 * L.mp.M + L.mp.M = 6 * L.mp.M)
  unfold fbMaybePromoteProg fbMaybePromoteCheckProg
  iterate 2 framed_triple_step
  dsimp only
  change Memory.FramedTriple w s₀
    (if fb.fullBlocks ≤ fb.nSide / L.mp.K then
      if 5 * L.mp.M * L.mp.K < tl then fbPromoteOneBlockProg L else pure ()
    else pure ()) _ _ _
  rw [ite_eq_left hdiv]
  by_cases hgt : 5 * L.mp.M * L.mp.K < tl
  · rw [ite_eq_left hgt]
    have hmk : L.mp.M * L.mp.K ≤ tl :=
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega : 0 < 5))).trans hgt.le
    have h68 : 6 * L.mp.M * L.mp.K ≤ 8 * L.mp.M * L.mp.K :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    refine (fbPromoteOneBlockProg_spec hwf hv hfr hfb h68 (hfbMb hgt) hio href hmk).mono
      (by
        dsimp only [tl, fb]
        omega)
      fun r t ⟨hr, hwf', hfr', hns', hfb', htl', hval', hio', href', hlow, hpg⟩ => ?_
    have htlLe : tl ≤ 6 * L.mp.M * L.mp.K := hfb.tail_le
    change (extractFallback L.mp t.mem).fullBlocks = fb.fullBlocks + 1 at hfb'
    change (extractFallback L.mp t.mem).tailLen = tl - L.mp.K at htl'
    exact ⟨hr, hwf', hfr', hns', by omega, by omega, hval', hio', href', hlow, hpg⟩
  · rw [ite_eq_right hgt]
    exact (Memory.FramedTriple.pure ⟨rfl, hwf, rfl, rfl, le_rfl,
      show tl + L.mp.K ≤ 6 * L.mp.M * L.mp.K by omega, hfb, hio, href,
      fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩).mono (Nat.zero_le _) fun _ _ h => h

/-! ## Section 2: Tail Right-Shift and Head-Fill Loops -/

private def fbShiftRightStepProg : (BlockPoolLayout × ℕ) × ℕ → Memory.Prog ℕ
  | ((mp, shift), rem) => do
    -- Unconditional header read guarantees `1 ≤ memoryCost` for `RealizesBounded.iterate₀`.
    let _ ← Memory.read mp.hdrBase
    if 0 < rem then
      if rem ≤ 8 * mp.M * mp.K then
        if shift ≤ 8 * mp.M * mp.K - rem then do
          let idx := rem - 1
          let v ← rdTailOwnerProg (mp, 2 * idx)
          wrTailOwnerProg (mp, (2 * (idx + shift), v))
          pure idx
        else pure rem
      else pure rem
    else pure rem

private theorem frontier_fbShiftRightStep (d : BlockPoolLayout × ℕ) (rem : ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (fbShiftRightStepProg (d, rem))).frontier = s.frontier := by
  rcases d with ⟨mp, shift⟩
  unfold fbShiftRightStepProg
  rw [StateTransitionSpec.clientState_bind, clientState_read]
  split_ifs
  · rw [StateTransitionSpec.clientState_bind, clientState_rdTailOwnerProg,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
    rfl
  all_goals rfl

private theorem realizesBounded_fbShiftRightStep :
    RealizesBounded .exact fbShiftRightStepProg
      (WordEncoding.encode (α := (BlockPoolLayout × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w ((mp, _), _) s => mp.Valid w ∧ mp.inFrontier s.frontier) (fun _ _ => 0) := by
  have hrt := realizesBounded_rdTailOwner
  have hwt := realizesBounded_wrTailOwner
  realize
  all_goals
    rcases d with ⟨⟨mp, shift⟩, rem⟩
    obtain ⟨hv, hfr⟩ := h
    have hb := meta_tail_step_bounds hv hfr hmem
    have hshW : shift < 2 ^ w := hwords 13
    have hremW : rem < 2 ^ w := hwords 14
    dsimp only [Fits] at *
    try rw [clientResult_rdTailOwnerProg] at *
    first | exact hv | exact hv.fits_readPacked_ptr | omega |
      exact (BlockPoolLayout.tailOwner_idx_lt (by omega : rem - 1 < _)).1 |
      exact (BlockPoolLayout.tailOwner_idx_lt (by omega : rem - 1 + shift < _)).1

private theorem fbShiftRightLoop_spec {mp : BlockPoolLayout} {w shift count : ℕ}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : mp.Valid w)
    (hfr : mp.inFrontier s₀.frontier) (hbound : count + shift ≤ 8 * mp.M * mp.K) :
    let fb := extractFallback mp s₀.mem
    Memory.FramedTriple w s₀ (iterate fbShiftRightStepProg (mp, shift) count count)
      (7 * count) mp.tailOwnerReg fun _ t =>
        let fb' := extractFallback mp t.mem
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ fb'.nSide = fb.nSide ∧
        fb'.fullBlocks = fb.fullBlocks ∧ fb'.ownerBlk = fb.ownerBlk ∧
        ∀ j < count, fb'.ownerTail (j + shift) = fb.ownerTail j := by
  set fb := extractFallback mp s₀.mem
  have hhb := (BlockPoolLayout.inFrontier_bounds hfr).1
  refine (Memory.FramedTriple.iterate (body := fbShiftRightStepProg)
    (safe := fun w' ((m', _), _) s' => m'.Valid w' ∧ m'.inFrontier s'.frontier)
    (w := w) (s := s₀) (c := 7) (S := mp.tailOwnerReg) (d := (mp, shift)) (n := count)
    (a₀ := count)
    (fun step rem t => rem + step = count ∧ Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
      (extractFallback mp t.mem).nSide = fb.nSide ∧
      (extractFallback mp t.mem).fullBlocks = fb.fullBlocks ∧
      (extractFallback mp t.mem).ownerBlk = fb.ownerBlk ∧
      (∀ i < rem, (extractFallback mp t.mem).ownerTail i = fb.ownerTail i) ∧
      ∀ j, rem ≤ j → j < count → (extractFallback mp t.mem).ownerTail (j + shift) =
        fb.ownerTail j)
    ⟨Nat.add_zero count, hwf, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ h1 h2 => by omega⟩
    (fun step hstep rem t ⟨hsum, hwfT, hfrT, hnsT, hfbT, hobT, hloT, hhiT⟩ _ => by
      have hi8 : rem - 1 < 8 * mp.M * mp.K := by omega
      have his8 : rem - 1 + shift < 8 * mp.M * mp.K := by omega
      refine ⟨⟨hv, hfrT ▸ hfr⟩, ?_⟩
      unfold fbShiftRightStepProg
      have hhbT : mp.hdrBase < t.frontier := by omega
      framed_triple_step
      rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      refine ((ft_rdTailOwner hv (hfrT ▸ hfr) (BlockPoolLayout.tailOwner_idx_lt hi8).1).call_eq
        (c₂ := 4) (Set.empty_subset _) ?_).mono (by omega) fun _ _ h => h
      rw [tailOwner_eq_extract hi8, hloT (rem - 1) (by omega)]
      refine (wrTail_extract_step hwfT hv (hfrT ▸ hfr) his8
        (tailOwner_eq_extract hi8 ▸ readPacked_lt _ mp.ptrBits _ s₀.mem _)).call (c₂ := 0)
        Set.Subset.rfl fun _ t₁ ⟨hwf₁, hfr₁, hfb₁⟩ _ => Memory.FramedTriple.pure
          ⟨by omega, hwf₁, hfr₁.trans hfrT, (congrArg FallbackState.nSide hfb₁).trans hnsT,
            (congrArg FallbackState.fullBlocks hfb₁).trans hfbT,
            (congrArg FallbackState.ownerBlk hfb₁).trans hobT,
            fun i hi => by
              rw [congrArg FallbackState.ownerTail hfb₁]
              update_simp
              exact hloT i (by omega),
            fun j h1 h2 => by
              rw [congrArg FallbackState.ownerTail hfb₁]
              rcases Nat.eq_or_lt_of_le h1 with rfl | hgt
              · update_simp
              · update_simp
                exact hhiT j (by omega) h2⟩)
    fun _ _ ⟨hsum, h1, h2, h3, h4, h5, _, h6⟩ _ =>
      ⟨h1, h2, h3, h4, h5, fun j hj => h6 j (by omega) hj⟩).2

private def fbFillHeadStepProg : (BlockPoolLayout × ℕ) × ℕ → Memory.Prog ℕ
  | ((mp, val), i) => do
    -- Unconditional header read guarantees `1 ≤ memoryCost` for `RealizesBounded.iterate₀`.
    let _ ← Memory.read mp.hdrBase
    if i < 8 * mp.M * mp.K then do
      wrTailOwnerProg (mp, (2 * i, val))
      pure (i + 1)
    else pure i

private theorem frontier_fbFillHeadStep (d : BlockPoolLayout × ℕ) (i : ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (fbFillHeadStepProg (d, i))).frontier = s.frontier := by
  rcases d with ⟨mp, val⟩
  unfold fbFillHeadStepProg
  rw [StateTransitionSpec.clientState_bind, clientState_read]
  split_ifs
  · rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
    rfl
  · rfl

private theorem realizesBounded_fbFillHeadStep :
    RealizesBounded .exact fbFillHeadStepProg
      (WordEncoding.encode (α := (BlockPoolLayout × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w ((mp, _), _) s => mp.Valid w ∧ mp.inFrontier s.frontier) (fun _ _ => 0) := by
  have hwt := realizesBounded_wrTailOwner
  realize
  all_goals
    rcases d with ⟨⟨mp, val⟩, i⟩
    obtain ⟨hv, hfr⟩ := h
    have hb := meta_tail_step_bounds hv hfr hmem
    have hvalW : val < 2 ^ w := hwords 13
    have hiW : i < 2 ^ w := hwords 14
    dsimp only [Fits] at *
    first | exact hv | omega |
      exact (BlockPoolLayout.tailOwner_idx_lt (by omega : i < 8 * mp.M * mp.K)).1

private theorem fbFillHeadLoop_spec {mp : BlockPoolLayout} {w count val : ℕ} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : mp.Valid w) (hfr : mp.inFrontier s₀.frontier)
    (hcnt : count ≤ 8 * mp.M * mp.K) (hval : val < 2 ^ mp.ptrBits) :
    let fb := extractFallback mp s₀.mem
    Memory.FramedTriple w s₀ (iterate fbFillHeadStepProg (mp, val) count 0)
      (5 * count) mp.tailOwnerReg fun _ t =>
        let fb' := extractFallback mp t.mem
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ fb'.nSide = fb.nSide ∧
        fb'.fullBlocks = fb.fullBlocks ∧ fb'.ownerBlk = fb.ownerBlk ∧
        (∀ j < count, fb'.ownerTail j = val) ∧
        ∀ j, count ≤ j → fb'.ownerTail j = fb.ownerTail j := by
  set fb := extractFallback mp s₀.mem
  have hhb := (BlockPoolLayout.inFrontier_bounds hfr).1
  refine (Memory.FramedTriple.iterate (body := fbFillHeadStepProg)
    (safe := fun w' ((m', _), _) s' => m'.Valid w' ∧ m'.inFrontier s'.frontier)
    (w := w) (s := s₀) (c := 5) (S := mp.tailOwnerReg) (d := (mp, val)) (n := count) (a₀ := 0)
    (fun k i t => i = k ∧ Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
      (extractFallback mp t.mem).nSide = fb.nSide ∧
      (extractFallback mp t.mem).fullBlocks = fb.fullBlocks ∧
      (extractFallback mp t.mem).ownerBlk = fb.ownerBlk ∧
      (∀ j < k, (extractFallback mp t.mem).ownerTail j = val) ∧
      ∀ j, count ≤ j → (extractFallback mp t.mem).ownerTail j = fb.ownerTail j)
    ⟨rfl, hwf, rfl, rfl, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
    (fun k hk i t ⟨hi, hwfT, hfrT, hnsT, hfbT, hobT, hloT, hhiT⟩ _ => by
      subst i
      have hk8 : k < 8 * mp.M * mp.K := hk.trans_le hcnt
      refine ⟨⟨hv, hfrT ▸ hfr⟩, ?_⟩
      unfold fbFillHeadStepProg
      have hhbT : mp.hdrBase < t.frontier := by omega
      framed_triple_step
      rw [ite_eq_left hk8]
      refine ((wrTail_extract_step hwfT hv (hfrT ▸ hfr) hk8 hval).call (c₂ := 0) Set.Subset.rfl
        fun _ t₁ ⟨hwf₁, hfr₁, hfb₁⟩ _ => Memory.FramedTriple.pure
          ⟨rfl, hwf₁, hfr₁.trans hfrT, (congrArg FallbackState.nSide hfb₁).trans hnsT,
            (congrArg FallbackState.fullBlocks hfb₁).trans hfbT,
            (congrArg FallbackState.ownerBlk hfb₁).trans hobT,
            fun j hj => by
              rw [congrArg FallbackState.ownerTail hfb₁]
              rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
              · update_simp
              · update_simp
                exact hloT j hlt,
            fun j hj => by
              rw [congrArg FallbackState.ownerTail hfb₁]
              update_simp
              exact hhiT j hj⟩).mono (by omega) fun _ _ h => h)
    fun _ _ h _ => h.2).2

/-! ## Section 3: Full-Block Demotion (`fbDemoteBlkProg`) -/

private structure FbDemoteSwapArgs where
  sysL : BlockPoolSysLayout
  blk : ℕ
  lastBlk : ℕ

private word_enc_structure encFbDemoteSwapArgs : FbDemoteSwapArgs where
  sysL : encBlockPoolSysLayout, blk : wordWords, lastBlk : wordWords

private instance : WordEncoding FbDemoteSwapArgs := ⟨29, encFbDemoteSwapArgs⟩

private def fbDemoteSwapProg : FbDemoteSwapArgs → Memory.Prog ℕ
  | ⟨L, blk, lastBlk⟩ =>
    let k := L.mp.K
    if blk < L.mp.maxBlks then
      if lastBlk < L.mp.maxBlks then
        if blk ≤ L.io.pgL.nCap / k then
          if lastBlk ≤ L.io.pgL.nCap / k then do
            let bBlk ← rdBlkArrProg (L.mp, 4 * blk + 1)
            let bLast ← rdBlkArrProg (L.mp, 4 * lastBlk + 1)
            fbSwapRangeProg ⟨L, blk * k, lastBlk * k, k⟩
            wrBlkArrProg (L.mp, (4 * blk + 1, bLast))
            wrBlkArrProg (L.mp, (4 * lastBlk + 1, bBlk))
            pure bBlk
          else pure 0
        else pure 0
      else pure 0
    else pure 0

private theorem frontier_fbDemoteSwapProg (args : FbDemoteSwapArgs) (s : Memory.State)
    (hw : 0 < args.sysL.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbDemoteSwapProg args)).frontier = s.frontier := by
  rcases args with ⟨L, blk, lastBlk⟩
  unfold fbDemoteSwapProg
  dsimp only
  split_ifs
  · have hwr : ∀ a b t,
        ((Memory.spec 0).clientState t (wrBlkArrProg (L.mp, (a, b)))).frontier = t.frontier :=
      fun _ _ _ => rfl
    rw [StateTransitionSpec.clientState_bind, clientState_rdBlkArrProg,
      StateTransitionSpec.clientState_bind, clientState_rdBlkArrProg,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure, hwr, hwr]
    exact frontier_fbSwapRangeProg ⟨L, blk * L.mp.K, lastBlk * L.mp.K, L.mp.K⟩ s hw
  all_goals rfl

private theorem realizesBounded_fbDemoteSwap :
    RealizesBounded .exact fbDemoteSwapProg
      (WordEncoding.encode (α := FbDemoteSwapArgs)) (WordEncoding.encode (α := ℕ))
      (fun w args s => args.sysL.Valid w ∧ args.sysL.inFrontier s.frontier) (fun _ _ => 0) := by
  have hrb := realizesBounded_rdBlkArr
  have hsr := realizesBounded_fbSwapRange
  have hwb := realizesBounded_wrBlkArr
  realize
  all_goals
    rcases d with ⟨L, blk, lastBlk⟩
    obtain ⟨hv, hmpFr, hioFr⟩ := h
    have hbd := hv.mp_valid.bounds_for_omega
    have hncW : L.io.pgL.nCap < 2 ^ w := hwords 21
    have h11 := hv.mp_valid.eleven_le_w
    have hK := hv.mp_valid.K_pos
    dsimp only [Fits] at *
    try rw [clientState_rdBlkArrProg] at *
    try rw [clientResult_rdBlkArrProg] at *
    first | exact hv | exact hv.mp_valid | exact hv.mp_valid.fits_readPacked_ptr |
      exact ⟨hmpFr, hioFr⟩ | exact hK.ne' | stride_omega

private theorem fbDemoteSwap_wrBlk {L : BlockPoolSysLayout} {w nSide slack blk lastBlk : ℕ}
    {fb : FallbackState} {s₀ s₁ : Memory.State} (hv : L.Valid w) (hwf₁ : Memory.WellFormed w s₁)
    (hfr : L.inFrontier s₀.frontier) (hfr₁ : s₁.frontier = s₀.frontier)
    (hblk : blk < L.mp.maxBlks) (hlast : lastBlk < L.mp.maxBlks)
    (hbB : fb.ownerBlk blk < 2 ^ L.mp.ptrBits) (hbL : fb.ownerBlk lastBlk < 2 ^ L.mp.ptrBits)
    (hfb₁ : extractFallback L.mp s₁.mem = fb) (hio₁ : L.io.StateInvWithSlack s₁.mem nSide slack)
    (harr₁ : ∀ p < nSide, slotIoPairAt L.io s₁.mem p =
      slotIoPairAt L.io s₀.mem (swapRangeIdx (blk * L.mp.K) (lastBlk * L.mp.K) L.mp.K p))
    (hpart₁ : L.io.usePaged ≠ 0 →
      extractPageUnperm L.io.pgL s₁.mem = extractPageUnperm L.io.pgL s₀.mem ∧
      ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
        slotIoPairAt L.io.partner s₁.mem idx = slotIoPairAt L.io.partner s₀.mem idx) :
    Memory.FramedTriple w s₁
      (wrBlkArrProg (L.mp, (4 * blk + 1, fb.ownerBlk lastBlk)) >>= fun _ =>
        wrBlkArrProg (L.mp, (4 * lastBlk + 1, fb.ownerBlk blk)) >>= fun _ =>
          pure (fb.ownerBlk blk))
      8 (L.mp.blkReg ∪ L.io.ownedSet) fun r t =>
        r = fb.ownerBlk blk ∧ Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        extractFallback L.mp t.mem = { fb with
          ownerBlk := Function.update (Function.update fb.ownerBlk blk (fb.ownerBlk lastBlk))
            lastBlk (fb.ownerBlk blk) } ∧
        L.io.StateInvWithSlack t.mem nSide slack ∧
        (∀ p < nSide, slotIoPairAt L.io t.mem p =
          slotIoPairAt L.io s₀.mem (swapRangeIdx (blk * L.mp.K) (lastBlk * L.mp.K) L.mp.K p)) ∧
        (L.io.usePaged ≠ 0 →
          extractPageUnperm L.io.pgL t.mem = extractPageUnperm L.io.pgL s₀.mem ∧
          ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
            slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  obtain ⟨_, _, _, _, hblkFr, _⟩ := BlockPoolLayout.inFrontier_bounds (hfr₁ ▸ hfr.1)
  have hw1 := (ft_wrPacked hv.mp_valid hwf₁ hblkFr (idx := 4 * blk + 1) (by omega)
    Set.Subset.rfl (val := fb.ownerBlk lastBlk)).wellFormed hwf₁
  refine hw1.call (c₂ := 4) Set.subset_union_left fun _ s₂ ⟨⟨_, hs₂⟩, hwf₂⟩ hm₁ => ?_
  have hw2 := (ft_wrPacked hv.mp_valid hwf₂ (congrArg Memory.State.frontier hs₂ ▸ hblkFr)
    (idx := 4 * lastBlk + 1) (by omega) Set.Subset.rfl (val := fb.ownerBlk blk)).wellFormed hwf₂
  refine hw2.call (c₂ := 0) Set.subset_union_left fun _ s₃ ⟨⟨_, hs₃⟩, hwf₃⟩ hm₂ => ?_
  obtain ⟨_, _, _, _, hblkSub, _⟩ := L.mp.reg_sub_fp
  have hioEq : ∀ a ∈ L.io.ownedSet, s₃.mem a = s₁.mem a := fun a ha =>
    (hm₁.trans hm₂).2 a (hfr₁ ▸ hfr.2.mem_owned_lt ha)
      (Set.disjoint_right.mp (hv.disjoint.mono_left hblkSub) ha)
  have hwIo : 0 < L.io.pgL.w := hv.io_valid.hwEq ▸ hv.io_valid.hw
  obtain ⟨hio₃, harr₃⟩ := L.io.congr_of_outside hwIo hio₁ hioEq
  have hfb₃ : extractFallback L.mp s₃.mem = { fb with
      ownerBlk := Function.update (Function.update fb.ownerBlk blk (fb.ownerBlk lastBlk))
        lastBlk (fb.ownerBlk blk) } := by
    rw [hs₃, extractFallback_writeOwnerBlk hv.mp_valid hlast hbB,
      hs₂, extractFallback_writeOwnerBlk hv.mp_valid hblk hbL, hfb₁]
  refine Memory.FramedTriple.pure ⟨rfl, hwf₃,
    (congrArg Memory.State.frontier hs₃).trans ((congrArg Memory.State.frontier hs₂).trans hfr₁),
    hfb₃, hio₃, fun p hp => (harr₃ p hp).trans (harr₁ p hp), fun hnz => ?_⟩
  obtain ⟨hu₁, hp₁⟩ := hpart₁ hnz
  obtain ⟨hu₃, hp₃⟩ := L.io.partner_congr_of_outside hwIo hio₁ hioEq hnz
  exact ⟨hu₃.trans hu₁, fun idx hi =>
    (hp₃ idx (congrArg (fun u => u.st.virtLen L.io.partner.side) hu₁.symm ▸ hi)).trans (hp₁ idx hi)⟩

private theorem fbDemoteSwapProg_spec {L : BlockPoolSysLayout} {w nSide slack blk lastBlk fb0 : ℕ}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hio : L.io.StateInvWithSlack s₀.mem nSide slack)
    (hblk : blk < fb0) (hlast : lastBlk = fb0 - 1) (hfbMb : fb0 ≤ L.mp.maxBlks)
    (hbl : fb0 * L.mp.K ≤ nSide) :
    let fb := extractFallback L.mp s₀.mem
    Memory.FramedTriple w s₀ (fbDemoteSwapProg ⟨L, blk, lastBlk⟩) (81 * L.mp.K + 12)
      (L.mp.blkReg ∪ L.io.ownedSet) fun r t =>
        r = fb.ownerBlk blk ∧ Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        extractFallback L.mp t.mem = { fb with
          ownerBlk := Function.update (Function.update fb.ownerBlk blk (fb.ownerBlk lastBlk))
            lastBlk (fb.ownerBlk blk) } ∧
        L.io.StateInvWithSlack t.mem nSide slack ∧
        (∀ p < nSide, slotIoPairAt L.io t.mem p =
          slotIoPairAt L.io s₀.mem (swapRangeIdx (blk * L.mp.K) (lastBlk * L.mp.K) L.mp.K p)) ∧
        (L.io.usePaged ≠ 0 →
          extractPageUnperm L.io.pgL t.mem = extractPageUnperm L.io.pgL s₀.mem ∧
          ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
            slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  set fb := extractFallback L.mp s₀.mem
  have hblkMb : blk < L.mp.maxBlks := hblk.trans_le hfbMb
  have hlastMb : lastBlk < L.mp.maxBlks := by omega
  have hnsCap := hio.len_le_nCap
  have hK := hv.mp_valid.K_pos
  obtain ⟨hb1, hb2, hdisj⟩ := demote_range_disj hblk hlast hbl
  have hblkDiv : blk ≤ L.io.pgL.nCap / L.mp.K := by stride_omega
  have hlastDiv : lastBlk ≤ L.io.pgL.nCap / L.mp.K := by stride_omega
  unfold fbDemoteSwapProg
  dsimp only
  rw [ite_eq_left hblkMb, ite_eq_left hlastMb, ite_eq_left hblkDiv, ite_eq_left hlastDiv]
  have hr1 := ft_rdBlk hv.mp_valid hfr.1 (idx := 4 * blk + 1) (by omega)
  have hr2 := ft_rdBlk hv.mp_valid hfr.1 (idx := 4 * lastBlk + 1) (by omega)
  have hsr := fbSwapRangeProg_spec (args := ⟨L, blk * L.mp.K, lastBlk * L.mp.K, L.mp.K⟩)
    hwf hv hfr hio hb1 hb2 hdisj
  dsimp only at hsr
  refine (hr1.call_eq (Set.empty_subset _) (hr2.call_eq (Set.empty_subset _)
    (hsr.call (c₂ := 8) Set.subset_union_right
      fun _ s₁ ⟨_, hwf₁, hfr₁, hio₁, harr₁, hpart₁⟩ hm₀ => ?_))).mono (by omega) fun _ _ h => h
  rw [blk_lane_eq hblkMb, blk_lane_eq hlastMb]
  have hfb₁ : extractFallback L.mp s₁.mem = fb :=
    extractFallback_congr hv.mp_valid.w_pos fun a ha =>
      hm₀.2 a (hfr.1 a ha) (Set.disjoint_left.mp hv.disjoint ha)
  have hbB := blk_lane_eq hblkMb ▸ readPacked_lt _ L.mp.ptrBits _ s₀.mem _
  have hbL := blk_lane_eq hlastMb ▸ readPacked_lt _ L.mp.ptrBits _ s₀.mem _
  exact fbDemoteSwap_wrBlk hv hwf₁ hfr hfr₁ hblkMb hlastMb hbB hbL hfb₁ hio₁ harr₁ hpart₁

private structure FbDemoteTailArgs where
  mp : BlockPoolLayout
  lastBlk : ℕ
  tailLen : ℕ
  bBlk : ℕ

private word_enc_structure encFbDemoteTailArgs : FbDemoteTailArgs where
  mp : encBlockPoolLayout, lastBlk : wordWords, tailLen : wordWords, bBlk : wordWords

private instance : WordEncoding FbDemoteTailArgs := ⟨16, encFbDemoteTailArgs⟩

private def fbDemoteTailProg : FbDemoteTailArgs → Memory.Prog Unit
  | ⟨mp, lastBlk, tailLen, bBlk⟩ => do
    let _ ← iterate fbShiftRightStepProg (mp, mp.K) tailLen tailLen
    let _ ← iterate fbFillHeadStepProg (mp, bBlk) mp.K 0
    Memory.write (mp.hdrBase + 1) lastBlk

private theorem frontier_fbDemoteTailProg (args : FbDemoteTailArgs) (s : Memory.State) :
    ((Memory.spec 0).clientState s (fbDemoteTailProg args)).frontier = s.frontier := by
  rcases args with ⟨mp, lastBlk, tailLen, bBlk⟩
  unfold fbDemoteTailProg
  rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind, clientState_write]
  dsimp only
  have h1 := (iterationSafe_of_frontier fbShiftRightStepProg (fun _ _ _ => True) (w := 0)
    (fun a t _ => frontier_fbShiftRightStep (mp, mp.K) a t) trivial tailLen tailLen (s := s)).2
  exact ((iterationSafe_of_frontier fbFillHeadStepProg (fun _ _ _ => True) (w := 0)
    (fun a t _ => frontier_fbFillHeadStep (mp, bBlk) a t) trivial mp.K 0).2).trans h1

private theorem realizesBounded_fbDemoteTail :
    RealizesBounded .exact fbDemoteTailProg
      (WordEncoding.encode (α := FbDemoteTailArgs)) (WordEncoding.encode (α := Unit))
      (fun w args s => args.mp.Valid w ∧ args.mp.inFrontier s.frontier) (fun _ _ => 0) := by
  have hsr := realizesBounded_iterate₀_frontier fbShiftRightStepProg
    (fun w d fr => d.1.Valid w ∧ d.1.inFrontier fr) realizesBounded_fbShiftRightStep
    (fun ⟨⟨_, _⟩, _⟩ s => one_le_memoryCost_bind_left (le_rfl : 1 ≤ memoryCost (Memory.read _) s))
    (fun _ d r t _ => frontier_fbShiftRightStep d r t)
  have hfh := realizesBounded_iterate₀_frontier fbFillHeadStepProg
    (fun w d fr => d.1.Valid w ∧ d.1.inFrontier fr) realizesBounded_fbFillHeadStep
    (fun ⟨⟨_, _⟩, _⟩ s => one_le_memoryCost_bind_left (le_rfl : 1 ≤ memoryCost (Memory.read _) s))
    (fun _ d i t _ => frontier_fbFillHeadStep d i t)
  realize
  all_goals
    rcases d with ⟨mp, lastBlk, tailLen, bBlk⟩
    obtain ⟨hv, hfr⟩ := h
    have h1 := (iterationSafe_of_frontier fbShiftRightStepProg (fun _ _ _ => True) (w := 0)
      (fun a t _ => frontier_fbShiftRightStep (mp, mp.K) a t) trivial tailLen tailLen (s := s)).2
    have hhb := (BlockPoolLayout.inFrontier_bounds hfr).1
    have hfrW := hmem.frontier_fits
    have h11 := hv.eleven_le_w
    dsimp only [Fits, StateTransitionSpec.clientState] at *
    first | exact hv | exact hfr | exact h1.symm ▸ hfr | omega

private theorem fbDemoteTailProg_spec {args : FbDemoteTailArgs} {w : ℕ} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : args.mp.Valid w) (hfr : args.mp.inFrontier s₀.frontier)
    (htl8 : args.tailLen + args.mp.K ≤ 8 * args.mp.M * args.mp.K)
    (hbLt : args.bBlk < 2 ^ args.mp.ptrBits) (hlastW : args.lastBlk < 2 ^ w) :
    let mp := args.mp
    let fb := extractFallback mp s₀.mem
    Memory.FramedTriple w s₀ (fbDemoteTailProg args) (7 * args.tailLen + 5 * mp.K + 1)
      ({mp.hdrBase + 1} ∪ mp.tailOwnerReg) fun r t =>
        let fb' := extractFallback mp t.mem
        r = () ∧ Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ fb'.nSide = fb.nSide ∧
        fb'.fullBlocks = args.lastBlk ∧ fb'.ownerBlk = fb.ownerBlk ∧
        (∀ j < mp.K, fb'.ownerTail j = args.bBlk) ∧
        ∀ j < args.tailLen, fb'.ownerTail (j + mp.K) = fb.ownerTail j := by
  rcases args with ⟨mp, lastBlk, tailLen, bBlk⟩
  dsimp only at *
  set modS : Set ℕ := {mp.hdrBase + 1} ∪ mp.tailOwnerReg
  have hhb := (BlockPoolLayout.inFrontier_bounds hfr).1
  unfold fbDemoteTailProg
  have hsr := fbShiftRightLoop_spec (mp := mp) (shift := mp.K) (count := tailLen) hwf hv hfr htl8
  refine (hsr.call (c₂ := 5 * mp.K + 1) Set.subset_union_right
    fun _ s₁ ⟨hwf₁, hfr₁, hns₁, _, hob₁, hot₁⟩ _ => ?_).mono (by omega) fun _ _ h => h
  have hfh := fbFillHeadLoop_spec (mp := mp) (count := mp.K) (val := bBlk) hwf₁ hv (hfr₁ ▸ hfr)
    (by omega) hbLt
  refine hfh.call (c₂ := 1) Set.subset_union_right
    fun _ s₂ ⟨hwf₂, hfr₂, hns₂, _, hob₂, hlo₂, hhi₂⟩ _ => ?_
  refine ((Memory.FramedTriple.write (w := w) (s := s₂) (S := modS) (a := mp.hdrBase + 1)
    (v := lastBlk)
    (Q := fun r t => r = () ∧ t = ⟨Function.update s₂.mem (mp.hdrBase + 1) lastBlk, s₂.frontier⟩)
    (by omega) hlastW (Or.inl rfl) ⟨rfl, rfl⟩).wellFormed hwf₂).mono
    le_rfl fun r s₃ ⟨⟨hr, hs₃⟩, hwf₃⟩ => ?_
  have hfb₃ := (congrArg (extractFallback mp ∘ Memory.State.mem) hs₃).trans
    (extractFallback_writeFullBlocks (val := lastBlk) hv)
  refine ⟨hr, hwf₃, (hs₃ ▸ rfl : s₃.frontier = s₂.frontier).trans (hfr₂.trans hfr₁),
    (congrArg FallbackState.nSide hfb₃).trans (hns₂.trans hns₁),
    (congrArg FallbackState.fullBlocks hfb₃).trans rfl,
    (congrArg FallbackState.ownerBlk hfb₃).trans (hob₂.trans hob₁),
    fun j hj => (congrArg (fun f => f.ownerTail j) hfb₃).trans (hlo₂ j hj),
    fun j hj => (congrArg (fun f => f.ownerTail (j + mp.K)) hfb₃).trans
      ((hhi₂ (j + mp.K) (Nat.le_add_left _ _)).trans (hot₁ j hj))⟩

private structure FbDemoteCheckArgs where
  sysL : BlockPoolSysLayout
  blk : ℕ
  nSide : ℕ
  fb0 : ℕ

private word_enc_structure encFbDemoteCheckArgs : FbDemoteCheckArgs where
  sysL : encBlockPoolSysLayout, blk : wordWords, nSide : wordWords, fb0 : wordWords

private instance : WordEncoding FbDemoteCheckArgs := ⟨30, encFbDemoteCheckArgs⟩

private def fbDemoteCheckProg : FbDemoteCheckArgs → Memory.Prog Unit
  | ⟨L, blk, nSide, fb0⟩ =>
    if blk < fb0 then
      if fb0 ≤ nSide / L.mp.K then do
        let lastBlk := fb0 - 1
        let tailLen := nSide - fb0 * L.mp.K
        let bBlk ← fbDemoteSwapProg ⟨L, blk, lastBlk⟩
        fbDemoteTailProg ⟨L.mp, lastBlk, tailLen, bBlk⟩
      else pure ()
    else pure ()

private theorem frontier_fbDemoteCheckProg (args : FbDemoteCheckArgs) (s : Memory.State)
    (hw : 0 < args.sysL.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbDemoteCheckProg args)).frontier = s.frontier := by
  rcases args with ⟨L, blk, nSide, fb0⟩
  unfold fbDemoteCheckProg
  dsimp only
  split_ifs
  · rw [StateTransitionSpec.clientState_bind, frontier_fbDemoteTailProg]
    exact frontier_fbDemoteSwapProg ⟨L, blk, fb0 - 1⟩ s hw
  all_goals rfl

private theorem realizesBounded_fbDemoteCheck :
    RealizesBounded .exact fbDemoteCheckProg
      (WordEncoding.encode (α := FbDemoteCheckArgs)) (WordEncoding.encode (α := Unit))
      (fun w args s => args.sysL.Valid w ∧ args.sysL.inFrontier s.frontier) (fun _ _ => 0) := by
  have hds := realizesBounded_fbDemoteSwap
  have hdt := realizesBounded_fbDemoteTail
  realize
  all_goals
    rcases d with ⟨L, blk, nSide, fb0⟩
    obtain ⟨hv, hmpFr, hioFr⟩ := h
    have hnsW : nSide < 2 ^ w := hwords 28
    have hfbW : fb0 < 2 ^ w := hwords 29
    have h11 := hv.mp_valid.eleven_le_w
    have hK := hv.mp_valid.K_pos
    have hfrS := frontier_fbDemoteSwapProg ⟨L, blk, fb0 - 1⟩ s (hv.io_valid.hwEq ▸ hv.io_valid.hw)
    dsimp only [Fits, StateTransitionSpec.clientState] at *
    first | exact hv | exact hv.mp_valid | exact ⟨hmpFr, hioFr⟩ | exact hK.ne' |
      exact hfrS.symm ▸ hmpFr | stride_omega

private theorem demote_owner_lo {ob : ℕ → ℕ} {blk lastBlk fb0 k p : ℕ}
    (hk : 0 < k) (hblk : blk < fb0) (hlast : lastBlk = fb0 - 1) (hpLo : p < lastBlk * k) :
    swapRangeIdx (blk * k) (lastBlk * k) k p < fb0 * k ∧
      Function.update (Function.update ob blk (ob lastBlk)) lastBlk (ob blk) (p / k) =
        ob (swapRangeIdx (blk * k) (lastBlk * k) k p / k) := by
  have hfb0 : lastBlk * k + k = fb0 * k :=
    Nat.add_one_mul lastBlk k ▸ congrArg (· * k) (by omega : lastBlk + 1 = fb0)
  by_cases hpB : blk * k ≤ p ∧ p < blk * k + k
  · have hltL : blk < lastBlk := Nat.lt_of_mul_lt_mul_right (hpB.1.trans_lt hpLo)
    have hσ : swapRangeIdx (blk * k) (lastBlk * k) k p = lastBlk * k + (p - blk * k) :=
      ite_eq_left hpB
    have hd1 : p / k = blk := by stride_omega
    have hd2 : (lastBlk * k + (p - blk * k)) / k = lastBlk := by stride_omega
    rw [hσ, hd1, hd2]
    update_simp
    exact ⟨by omega, rfl⟩
  · have hσ : swapRangeIdx (blk * k) (lastBlk * k) k p = p :=
      (ite_eq_right hpB).trans (ite_eq_right (by omega))
    have hneB : p / k ≠ blk := by stride_omega
    have hneL : p / k ≠ lastBlk := by stride_omega
    rw [hσ]
    update_simp
    exact ⟨by omega, rfl⟩

private theorem demote_owner_eq {fb fb' : FallbackState} {blk lastBlk k p : ℕ}
    (hk : 0 < k) (hK : fb.K = k) (hK' : fb'.K = k)
    (hblk : blk < fb.fullBlocks) (hlast : lastBlk = fb.fullBlocks - 1)
    (hfb' : fb'.fullBlocks = lastBlk)
    (hob' : fb'.ownerBlk = Function.update (Function.update fb.ownerBlk blk (fb.ownerBlk lastBlk))
      lastBlk (fb.ownerBlk blk))
    (hlo : ∀ j < k, fb'.ownerTail j = fb.ownerBlk blk)
    (hhi : ∀ j < fb.tailLen, fb'.ownerTail (j + k) = fb.ownerTail j)
    (hp : p < fb.nSide) :
    fb'.owner p = fb.owner (swapRangeIdx (blk * k) (lastBlk * k) k p) := by
  have hfb0 : lastBlk * k + k = fb.fullBlocks * k :=
    Nat.add_one_mul lastBlk k ▸ congrArg (· * k) (by omega : lastBlk + 1 = fb.fullBlocks)
  have hle : blk * k ≤ lastBlk * k := Nat.mul_le_mul_right k (by omega)
  unfold FallbackState.owner
  rw [hfb', hK', hK]
  by_cases hpLo : p < lastBlk * k
  · obtain ⟨hs, heq⟩ := demote_owner_lo (ob := fb.ownerBlk) hk hblk hlast hpLo
    rw [ite_eq_left hpLo, ite_eq_left hs, hob', heq]
  · rw [ite_eq_right hpLo]
    by_cases hpLast : p < fb.fullBlocks * k
    · have hoff : p - lastBlk * k < k := by omega
      have hσ := demote_sigma_last (k := k) (by omega : blk ≤ lastBlk) hoff
      rw [Nat.add_sub_cancel' (Nat.le_of_not_lt hpLo)] at hσ
      rw [hlo _ hoff, hσ, ite_eq_left (by omega), show (blk * k + (p - lastBlk * k)) / k = blk
        by stride_omega]
    · have hσ : swapRangeIdx (blk * k) (lastBlk * k) k p = p := by
        unfold swapRangeIdx
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have hjLt : p - fb.fullBlocks * k < fb.tailLen := by
        rw [FallbackState.tailLen, hK]
        omega
      rw [show p - lastBlk * k = (p - fb.fullBlocks * k) + k by omega, hhi _ hjLt, hσ,
        ite_eq_right hpLast]

private theorem demote_validWith {fb fb' : FallbackState} {blk lastBlk k maxT : ℕ}
    (hK : fb.K = k) (hK' : fb'.K = k) (hM' : fb'.M = fb.M) (hns' : fb'.nSide = fb.nSide)
    (hblk : blk < fb.fullBlocks) (hlast : lastBlk = fb.fullBlocks - 1)
    (hfb' : fb'.fullBlocks = lastBlk)
    (hob' : fb'.ownerBlk = Function.update (Function.update fb.ownerBlk blk (fb.ownerBlk lastBlk))
      lastBlk (fb.ownerBlk blk))
    (hlo : ∀ j < k, fb'.ownerTail j = fb.ownerBlk blk)
    (hhi : ∀ j < fb.tailLen, fb'.ownerTail (j + k) = fb.ownerTail j)
    (hval : fb.ValidWith maxT) (htlPlus : fb.tailLen + k ≤ maxT) :
    fb'.ValidWith maxT := by
  have hfb0 : lastBlk * k + k = fb.fullBlocks * k :=
    Nat.add_one_mul lastBlk k ▸ congrArg (· * k) (by omega : lastBlk + 1 = fb.fullBlocks)
  have hbl := hval.blocks_le
  refine ⟨?_, ?_, fun b hb => ?_, fun t ht => ?_⟩
  · rw [hns', hfb', hK']
    exact (Nat.mul_le_mul_right k (by omega)).trans (hK ▸ hbl)
  · simp only [FallbackState.tailLen, hns', hfb', hK', hK] at htlPlus hbl ⊢
    omega
  · rw [hfb'] at hb
    rw [hob', hM']
    by_cases hbb : b = blk
    · subst hbb
      update_simp
      exact hval.blk_lt lastBlk (by omega)
    · update_simp
      exact hval.blk_lt b (by omega)
  · simp only [FallbackState.tailLen, hns', hfb', hK', hK] at ht hbl
    rw [hM']
    by_cases htK : t < k
    · exact (hlo t htK).trans_lt (hval.blk_lt blk hblk)
    · have htkLt : t - k < fb.tailLen := by
        rw [FallbackState.tailLen, hK]
        omega
      rw [show t = (t - k) + k by omega, hhi (t - k) htkLt]
      exact hval.tail_lt (t - k) htkLt

private theorem demote_sub_owns (L : BlockPoolSysLayout) :
    L.mp.blkReg ∪ L.io.ownedSet ⊆ L.OwnsAddr ∧
      {L.mp.hdrBase + 1} ∪ L.mp.tailOwnerReg ⊆ L.OwnsAddr := by
  obtain ⟨hHdr, _, _, _, hBlk, hTo⟩ := L.mp.reg_sub_fp
  refine ⟨Set.union_subset_union_left _ hBlk, Set.union_subset ?_ (hTo.trans Set.subset_union_left)⟩
  exact Set.singleton_subset_iff.mpr (Or.inl (hHdr ⟨Nat.le_succ _, by omega⟩))

/-- Demote full block `blk < fullBlocks` by swapping it with `lastBlk = fullBlocks - 1` and
absorbing `[lastBlk * L.mp.K, fullBlocks * L.mp.K)` into the front of `ownerTail` (`¬ReadsWidth`,
upper-bound cost `7 * tailLen + 86 * L.mp.K + 15`, frame `L.OwnsAddr`). -/
def fbDemoteBlkProg : BlockPoolSysLayout × ℕ → Memory.Prog Unit
  | (L, blk) => do
    let nSide ← Memory.read L.mp.hdrBase
    let fb0 ← Memory.read (L.mp.hdrBase + 1)
    fbDemoteCheckProg ⟨L, blk, nSide, fb0⟩

/-- `fbDemoteBlkProg` preserves `s.frontier`. -/
theorem frontier_fbDemoteBlkProg (x : BlockPoolSysLayout × ℕ) (s : Memory.State)
    (hw : 0 < x.1.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbDemoteBlkProg x)).frontier = s.frontier := by
  rcases x with ⟨L, blk⟩
  unfold fbDemoteBlkProg
  rw [StateTransitionSpec.clientState_bind, clientState_read,
    StateTransitionSpec.clientState_bind, clientState_read]
  exact frontier_fbDemoteCheckProg ⟨L, blk, _, _⟩ s hw

/-- Parameter-free `RealizesBounded .exact` certificate for `fbDemoteBlkProg` (`¬ReadsWidth`). -/
theorem realizesBounded_fbDemoteBlk :
    RealizesBounded .exact fbDemoteBlkProg
      (WordEncoding.encode (α := BlockPoolSysLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hchk := realizesBounded_fbDemoteCheck
  realize
  all_goals
    rcases d with ⟨L, blk⟩
    obtain ⟨hv, hmpFr, hioFr⟩ := h
    have hhb := (BlockPoolLayout.inFrontier_bounds hmpFr).1
    have hfrW := hmem.frontier_fits
    have h11 := hv.mp_valid.eleven_le_w
    dsimp only [Fits] at *
    first | exact hv | exact ⟨hmpFr, hioFr⟩ | omega

/-- Out-of-bounds no-op specification for `fbDemoteBlkProg`: when `fullBlocks ≤ blk`, reads the
two header words in cost `2` and leaves `s₀` unchanged (`S = ∅`). -/
theorem fbDemoteBlkProg_noop_spec {w : ℕ} {L : BlockPoolSysLayout} {blk : ℕ} {s₀ : Memory.State}
    (hfr : L.mp.inFrontier s₀.frontier) (hblk : (extractFallback L.mp s₀.mem).fullBlocks ≤ blk) :
    Memory.FramedTriple w s₀ (fbDemoteBlkProg (L, blk)) 2 ∅ fun r t => r = () ∧ t = s₀ := by
  obtain ⟨hhdr, _⟩ := BlockPoolLayout.inFrontier_bounds hfr
  unfold fbDemoteBlkProg fbDemoteCheckProg
  iterate 2 framed_triple_step
  dsimp only
  change Memory.FramedTriple w s₀
    (if blk < (extractFallback L.mp s₀.mem).fullBlocks then _ else pure ()) _ _ _
  rw [ite_eq_right (Nat.not_lt_of_ge hblk)]
  exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-- Structural `Memory.FramedTriple` specification for `fbDemoteBlkProg` without `ValidWith` or
`PoolItemsRefines` assumptions (upper-bound cost `7 * tailLen + 86 * L.mp.K + 15`, frame
`L.OwnsAddr`). -/
theorem fbDemoteBlkProg_framed {L : BlockPoolSysLayout} {w slack blk : ℕ} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hbl : (extractFallback L.mp s₀.mem).fullBlocks * L.mp.K ≤ (extractFallback L.mp s₀.mem).nSide)
    (hfbMb : (extractFallback L.mp s₀.mem).fullBlocks ≤ L.mp.maxBlks)
    (htl8 : (extractFallback L.mp s₀.mem).tailLen + L.mp.K ≤ 8 * L.mp.M * L.mp.K)
    (hblk : blk < (extractFallback L.mp s₀.mem).fullBlocks)
    (hio : L.io.StateInvWithSlack s₀.mem (extractFallback L.mp s₀.mem).nSide slack) :
    let fb := extractFallback L.mp s₀.mem
    let lastBlk := fb.fullBlocks - 1
    let σ := swapRangeIdx (blk * L.mp.K) (lastBlk * L.mp.K) L.mp.K
    Memory.FramedTriple w s₀ (fbDemoteBlkProg (L, blk))
      (7 * fb.tailLen + 86 * L.mp.K + 15) L.OwnsAddr fun r t =>
        let fb' := extractFallback L.mp t.mem
        r = () ∧ Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ fb'.nSide = fb.nSide ∧
        fb'.fullBlocks = lastBlk ∧
        fb'.ownerBlk = Function.update (Function.update fb.ownerBlk blk (fb.ownerBlk lastBlk))
          lastBlk (fb.ownerBlk blk) ∧
        (∀ j < L.mp.K, fb'.ownerTail j = fb.ownerBlk blk) ∧
        (∀ j < fb.tailLen, fb'.ownerTail (j + L.mp.K) = fb.ownerTail j) ∧
        L.io.StateInvWithSlack t.mem fb.nSide slack ∧
        (∀ p < fb.nSide, slotIoPairAt L.io t.mem p = slotIoPairAt L.io s₀.mem (σ p)) ∧
        (∀ p < fb.nSide, fb'.owner p = fb.owner (σ p)) ∧
        (L.io.usePaged ≠ 0 →
          extractPageUnperm L.io.pgL t.mem = extractPageUnperm L.io.pgL s₀.mem ∧
          ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
            slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  dsimp only
  set fb := extractFallback L.mp s₀.mem
  set lastBlk := fb.fullBlocks - 1
  have hhb := (BlockPoolLayout.inFrontier_bounds hfr.1).1
  have hbd := hv.mp_valid.bounds_for_omega
  have hK := hv.mp_valid.K_pos
  have hdiv : fb.fullBlocks ≤ fb.nSide / L.mp.K := by stride_omega
  obtain ⟨hSub1, hSub2⟩ := demote_sub_owns L
  obtain ⟨hHdr, _, _, _, _, hTo⟩ := L.mp.reg_sub_fp
  unfold fbDemoteBlkProg fbDemoteCheckProg
  iterate 2 framed_triple_step
  dsimp only
  change Memory.FramedTriple w s₀ (if blk < fb.fullBlocks then
    if fb.fullBlocks ≤ fb.nSide / L.mp.K then _ else pure () else pure ()) _ _ _
  rw [ite_eq_left hblk, ite_eq_left hdiv]
  refine ((fbDemoteSwapProg_spec hwf hv hfr hio hblk rfl hfbMb hbl).call
    (c₂ := 7 * fb.tailLen + 5 * L.mp.K + 1) hSub1
    fun bBlk s₁ ⟨hr₁, hwf₁, hfr₁, hfb₁, hio₁, harr₁, hpart₁⟩ _ => ?_).mono (by omega) fun _ _ h => h
  subst hr₁
  have hbLt : fb.ownerBlk blk < 2 ^ L.mp.ptrBits :=
    blk_lane_eq (hblk.trans_le hfbMb) ▸ readPacked_lt _ L.mp.ptrBits _ s₀.mem _
  have htl := fbDemoteTailProg_spec (args := ⟨L.mp, lastBlk, fb.tailLen, fb.ownerBlk blk⟩)
    hwf₁ hv.mp_valid (hfr₁ ▸ hfr.1) htl8 hbLt (by omega : lastBlk < 2 ^ w)
  dsimp only at htl
  refine htl.weaken hSub2 fun r s₂ ⟨hr₂, hwf₂, hfr₂, hns₂, hfb₂, hob₂, hlo₂, hhi₂⟩ hm₂ => ?_
  have hioEq : ∀ a ∈ L.io.ownedSet, s₂.mem a = s₁.mem a := fun a ha =>
    hm₂.2 a (hfr₁ ▸ hfr.2.mem_owned_lt ha) (Set.disjoint_right.mp (hv.disjoint.mono_left
      (Set.union_subset (Set.singleton_subset_iff.mpr (hHdr ⟨Nat.le_succ _, by omega⟩)) hTo)) ha)
  have hwIo : 0 < L.io.pgL.w := hv.io_valid.hwEq ▸ hv.io_valid.hw
  obtain ⟨hio₂, harr₂⟩ := L.io.congr_of_outside hwIo hio₁ hioEq
  have hhiF : ∀ j < fb.tailLen,
      (extractFallback L.mp s₂.mem).ownerTail (j + L.mp.K) = fb.ownerTail j :=
    fun j hj => (hhi₂ j hj).trans ((congrArg (fun f => f.ownerTail j) hfb₁).trans rfl)
  have hobF := hob₂.trans ((congrArg FallbackState.ownerBlk hfb₁).trans rfl)
  refine ⟨hr₂, hwf₂, hfr₂.trans hfr₁, hns₂.trans ((congrArg FallbackState.nSide hfb₁).trans rfl),
    hfb₂, hobF, hlo₂, hhiF, hio₂, fun p hp => (harr₂ p hp).trans (harr₁ p hp),
    fun p hp => demote_owner_eq (fb := fb) (fb' := extractFallback L.mp s₂.mem)
      hv.mp_valid.K_pos rfl rfl hblk rfl hfb₂ hobF hlo₂ hhiF hp, fun hnz => ?_⟩
  obtain ⟨hu₁, hp₁⟩ := hpart₁ hnz
  obtain ⟨hu₂, hp₂⟩ := L.io.partner_congr_of_outside hwIo hio₁ hioEq hnz
  exact ⟨hu₂.trans hu₁, fun idx hi =>
    (hp₂ idx (congrArg (fun u => u.st.virtLen L.io.partner.side) hu₁.symm ▸ hi)).trans (hp₁ idx hi)⟩

/-- `Memory.FramedTriple` specification for `fbDemoteBlkProg` preserving `FallbackState.ValidWith`
and `PoolItemsRefines` (upper-bound cost `7 * tailLen + 86 * L.mp.K + 15`, frame `L.OwnsAddr`). -/
theorem fbDemoteBlkProg_spec {U V bBits w slack maxT blk : ℕ} {hBkt : ℕ → ℕ}
    {s_abs : Fin U → Option (Fin V)} {L : BlockPoolSysLayout} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hfb : (extractFallback L.mp s₀.mem).ValidWith maxT)
    (hmaxT : maxT ≤ 8 * L.mp.M * L.mp.K)
    (hfbMb : (extractFallback L.mp s₀.mem).fullBlocks ≤ L.mp.maxBlks)
    (htlPlus : (extractFallback L.mp s₀.mem).tailLen + L.mp.K ≤ maxT)
    (hblk : blk < (extractFallback L.mp s₀.mem).fullBlocks)
    (hio : L.io.StateInvWithSlack s₀.mem (extractFallback L.mp s₀.mem).nSide slack)
    (href : PoolItemsRefines U V bBits hBkt (extractFallback L.mp s₀.mem).nSide
      (extractFallback L.mp s₀.mem).owner (slotIoPairAt L.io s₀.mem) s_abs) :
    let fb := extractFallback L.mp s₀.mem
    let lastBlk := fb.fullBlocks - 1
    Memory.FramedTriple w s₀ (fbDemoteBlkProg (L, blk))
      (7 * fb.tailLen + 86 * L.mp.K + 15) L.OwnsAddr fun r t =>
        let fb' := extractFallback L.mp t.mem
        r = () ∧ Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ fb'.nSide = fb.nSide ∧
        fb'.fullBlocks = lastBlk ∧ fb'.ValidWith maxT ∧
        L.io.StateInvWithSlack t.mem fb.nSide slack ∧
        PoolItemsRefines U V bBits hBkt fb.nSide fb'.owner (slotIoPairAt L.io t.mem) s_abs ∧
        (∀ off < L.mp.K,
          slotIoPairAt L.io t.mem (lastBlk * L.mp.K + off) =
            slotIoPairAt L.io s₀.mem (blk * L.mp.K + off) ∧
          fb'.owner (lastBlk * L.mp.K + off) = fb.owner (blk * L.mp.K + off)) ∧
        (L.io.usePaged ≠ 0 →
          extractPageUnperm L.io.pgL t.mem = extractPageUnperm L.io.pgL s₀.mem ∧
          ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
            slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  dsimp only
  set fb := extractFallback L.mp s₀.mem
  set lastBlk := fb.fullBlocks - 1
  obtain ⟨hb1, hb2, hdisj⟩ := demote_range_disj hblk rfl hfb.blocks_le
  refine (fbDemoteBlkProg_framed hwf hv hfr hfb.blocks_le hfbMb (htlPlus.trans hmaxT) hblk hio).mono
    le_rfl fun r t ⟨hr, hwf', hfr', hns', hfb', hob', hlo', hhi', hio', harr', how', hpg'⟩ => ?_
  refine ⟨hr, hwf', hfr', hns', hfb',
    demote_validWith (fb := fb) (fb' := extractFallback L.mp t.mem)
      rfl rfl rfl hns' hblk rfl hfb' hob' hlo' hhi' hfb htlPlus, hio',
    href.comp_involution (swapRangeIdx (blk * L.mp.K) (lastBlk * L.mp.K) L.mp.K)
      (fun _ _ => swapRangeIdx_involutive hdisj) (fun _ hp => swapRangeIdx_lt hb1 hb2 hp)
      how' harr', fun off hoff => ?_, hpg'⟩
  have hpLt : lastBlk * L.mp.K + off < fb.nSide :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hoff (lastBlk * L.mp.K)) hb2
  have hσ := demote_sigma_last (k := L.mp.K) (by omega : blk ≤ lastBlk) hoff
  exact ⟨(harr' _ hpLt).trans (congrArg _ hσ), (how' _ hpLt).trans (congrArg _ hσ)⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
