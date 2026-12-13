/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.SmallEpochProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FallbackSwapProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.StrideOmega

/-!
# Pure-Slab Prefix Compaction (`FallbackCompactProg`)

This module is an intermediate certified-execution building block toward the `#3167` and `#5356`
resizable succinct dictionary realizations ([BenderFarachColtonKuszmaulKuszmaul2024], Sections
4–6), stacked on `FallbackSwapProg`. Downstream fallback transition routines consume
`fbCompactPureProg` under `#3167` and `#5356`.

Sweeps `[0, nSide / L.mp.K)` across packed block metadata and `L.io` virtual slots (`(curBlk,
sPure)` starting from `(0, 0)`), swapping each encountered pure slab (`blkTag = 1`) into prefix
position `sPure` across virtual slots and packed `blkReg` lanes `0, 1, 2`, returning `sPure`.
Establishes that `[0, sPure)` holds only pure slabs, `[sPure, bFull)` holds only non-pure blocks,
the remaining `[sPure * K, nSide)` tail has length `< 6 * M * K`, and `PoolItemsRefines` transfers
along the induced slot permutation.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.CompactPost`: postcondition record
  capturing the induced block permutation `π`, `[0, sPure)` / `[sPure, bFull)` partition, packed
  block lanes, `SlotIoLayout.StateInvWithSlack`, partner state, and `< 6 * M * K` tail bound.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fbCompactPureProg`: deterministic
  width-oblivious (`¬ReadsWidth`) pure-slab prefix compaction routine (`BlockPoolSysLayout →
  Memory.Prog ℕ`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.frontier_fbCompactPureProg`:
  `s.frontier` preservation for `fbCompactPureProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_fbCompactPure`:
  parameter-free `RealizesBounded .exact` (`¬ReadsWidth`, zero auxiliary work) certificate for
  `fbCompactPureProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fbCompactPureProg_spec`: end-to-end
  `Memory.FramedTriple` specification (cost `≤ (81 * L.mp.K + 39) * bp.bFull + 1`, frame
  `L.mp.blkReg ∪ L.io.ownedSet`) establishing `CompactPost` and `PoolItemsRefines` transport along
  the induced slot permutation via `PoolItemsRefines.comp_perm`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Finset

/-! ## Section 1: Private Pure-Slab Block Swap and Loop Step Primitives -/

private def fbSwapSlabLaneProg : (BlockPoolLayout × ℕ) × (ℕ × ℕ) → Memory.Prog Unit
  | ((mp, lane), (curBlk, sPure)) => do
    let v₁ ← rdBlkArrProg (mp, 4 * sPure + lane)
    let v₂ ← rdBlkArrProg (mp, 4 * curBlk + lane)
    wrBlkArrProg (mp, (4 * sPure + lane, v₂))
    wrBlkArrProg (mp, (4 * curBlk + lane, v₁))

private theorem realizesBounded_fbSwapSlabLane :
    RealizesBounded .exact fbSwapSlabLaneProg
      (WordEncoding.encode (α := (BlockPoolLayout × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w ((mp, lane), (curBlk, sPure)) _ =>
        mp.Valid w ∧ lane < 4 ∧ curBlk < mp.maxBlks ∧ sPure < mp.maxBlks)
      (fun _ _ => 0) := by
  have hrd := realizesBounded_rdBlkArr
  have hwr := realizesBounded_wrBlkArr
  realize
  all_goals
    rcases d with ⟨⟨mp, lane⟩, ⟨curBlk, sPure⟩⟩
    obtain ⟨hv, hlane, hcur, hsp⟩ := h
    have hfit := hv.hfitBlk
    have h2w : 16 ≤ 2 ^ w :=
      (by decide : 16 ≤ 2 ^ 11).trans (Nat.pow_le_pow_right (by decide) hv.eleven_le_w)
    have hv1 : Fits w (readPacked mp.blkBase mp.ptrBits mp.w s.mem (4 * sPure + lane)) :=
      hv.fits_readPacked_ptr
    have hv2 : Fits w (readPacked mp.blkBase mp.ptrBits mp.w s.mem (4 * curBlk + lane)) :=
      hv.fits_readPacked_ptr
    dsimp only [Fits, StateTransitionSpec.clientState, StateTransitionSpec.clientResult] at *
    first | exact hv | exact hv1 | exact hv2 | omega

private theorem ft_fbSwapSlabLane {w lane curBlk sPure : ℕ} {mp : BlockPoolLayout}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : mp.Valid w)
    (hfr : mp.inFrontier s₀.frontier) (hlane : lane < 4)
    (hcur : curBlk < mp.maxBlks) (hsp : sPure < mp.maxBlks) :
    Memory.FramedTriple w s₀ (fbSwapSlabLaneProg ((mp, lane), (curBlk, sPure))) 12 mp.blkReg
      fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        ∀ b < mp.maxBlks, ∀ ln < 4,
          readPacked mp.blkBase mp.ptrBits mp.w t.mem (4 * b + ln) =
            readPacked mp.blkBase mp.ptrBits mp.w s₀.mem
              (4 * (if ln = lane then Equiv.swap sPure curBlk b else b) + ln) := by
  set v₁ := readPacked mp.blkBase mp.ptrBits mp.w s₀.mem (4 * sPure + lane)
  set v₂ := readPacked mp.blkBase mp.ptrBits mp.w s₀.mem (4 * curBlk + lane)
  have hr1 := ft_rdBlk hv hfr (idx := 4 * sPure + lane) (by omega)
  have hr2 := ft_rdBlk hv hfr (idx := 4 * curBlk + lane) (by omega)
  unfold fbSwapSlabLaneProg
  refine Memory.FramedTriple.mono (c := 2 + (2 + 8)) ?_ (by decide) fun _ _ h => h
  iterate 2 framed_triple_step
  refine (ft_wrBlk hv hwf hfr (idx := 4 * sPure + lane) (val := v₂) (by omega)
    (readPacked_lt mp.blkBase mp.ptrBits mp.w s₀.mem _)).call (c₂ := 4) Set.Subset.rfl
    fun _ s₁ ⟨_, hfr₁, hwf₁, hself₁, hne₁⟩ _ => ?_
  refine (ft_wrBlk hv hwf₁ (hfr₁.symm ▸ hfr) (idx := 4 * curBlk + lane) (val := v₁) (by omega)
    (readPacked_lt mp.blkBase mp.ptrBits mp.w s₀.mem _)).mono le_rfl
    fun _ t ⟨_, hfr₂, hwf₂, hself₂, hne₂⟩ =>
    ⟨hwf₂, hfr₂.trans hfr₁, fun b _ ln hln => ?_⟩
  by_cases hle : ln = lane
  · subst hle
    rw [ite_eq_left rfl]
    by_cases hbc : b = curBlk
    · rw [hbc, hself₂, Equiv.swap_apply_right]
    · rw [hne₂ _ (by omega)]
      by_cases hbs : b = sPure
      · rw [hbs, hself₁, Equiv.swap_apply_left]
      · rw [hne₁ _ (by omega), Equiv.swap_apply_of_ne_of_ne hbs hbc]
  · rw [ite_eq_right hle, hne₂ _ (by omega), hne₁ _ (by omega)]

private def fbCompactSwapBlkProg : BlockPoolSysLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (curBlk, sPure)) => do
    let k := L.mp.K
    fbSwapRangeProg ⟨L, sPure * k, curBlk * k, k⟩
    fbSwapSlabLaneProg ((L.mp, 0), (curBlk, sPure))
    fbSwapSlabLaneProg ((L.mp, 1), (curBlk, sPure))
    fbSwapSlabLaneProg ((L.mp, 2), (curBlk, sPure))

private theorem frontier_fbCompactSwapBlkProg (x : BlockPoolSysLayout × (ℕ × ℕ))
    (s : Memory.State) (hw : 0 < x.1.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbCompactSwapBlkProg x)).frontier = s.frontier := by
  rcases x with ⟨L, ⟨curBlk, sPure⟩⟩
  have hln : ∀ lane t,
      let st := (Memory.spec 0).clientState t (fbSwapSlabLaneProg ((L.mp, lane), (curBlk, sPure)))
      st.frontier = t.frontier := fun _ _ => rfl
  unfold fbCompactSwapBlkProg
  dsimp only
  rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
    StateTransitionSpec.clientState_bind, hln, hln, hln]
  exact frontier_fbSwapRangeProg _ s hw

private theorem realizesBounded_fbCompactSwapBlk :
    RealizesBounded .exact fbCompactSwapBlkProg
      (WordEncoding.encode (α := BlockPoolSysLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, (curBlk, sPure)) s =>
        L.Valid w ∧ L.inFrontier s.frontier ∧ curBlk * L.mp.K < 2 ^ w ∧
        sPure * L.mp.K < 2 ^ w ∧ curBlk < L.mp.maxBlks ∧ sPure < L.mp.maxBlks)
      (fun _ _ => 0) := by
  have hsr := realizesBounded_fbSwapRange
  have hsl := realizesBounded_fbSwapSlabLane
  realize
  all_goals
    rcases d with ⟨L, ⟨curBlk, sPure⟩⟩
    obtain ⟨hv, hfr, hcurK, hspK, hcur, hsp⟩ := h
    have h2w : 16 ≤ 2 ^ w :=
      (by decide : 16 ≤ 2 ^ 11).trans (Nat.pow_le_pow_right (by decide) hv.mp_valid.eleven_le_w)
    dsimp only [Fits] at *
    first | exact hv | exact hv.mp_valid | exact hfr | exact hcur | exact hsp | omega

private theorem ft_fbSwapThreeLanes {w curBlk sPure : ℕ} {mp : BlockPoolLayout}
    {s₁ : Memory.State} (hwf : Memory.WellFormed w s₁) (hv : mp.Valid w)
    (hfr : mp.inFrontier s₁.frontier) (hcur : curBlk < mp.maxBlks) (hsp : sPure < mp.maxBlks) :
    Memory.FramedTriple w s₁
      (do
        fbSwapSlabLaneProg ((mp, 0), (curBlk, sPure))
        fbSwapSlabLaneProg ((mp, 1), (curBlk, sPure))
        fbSwapSlabLaneProg ((mp, 2), (curBlk, sPure)))
      36 mp.blkReg fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₁.frontier ∧
        ∀ b < mp.maxBlks, ∀ ln < 4,
          readPacked mp.blkBase mp.ptrBits mp.w t.mem (4 * b + ln) =
            readPacked mp.blkBase mp.ptrBits mp.w s₁.mem
              (4 * (if ln < 3 then Equiv.swap sPure curBlk b else b) + ln) := by
  refine (ft_fbSwapSlabLane hwf hv hfr (by decide) hcur hsp).call
    (c₂ := 24) Set.Subset.rfl fun _ s₂ ⟨hwf₂, hfr₂, hl0⟩ _ => ?_
  refine (ft_fbSwapSlabLane hwf₂ hv (hfr₂.symm ▸ hfr) (by decide) hcur hsp).call
    (c₂ := 12) Set.Subset.rfl fun _ s₃ ⟨hwf₃, hfr₃, hl1⟩ _ => ?_
  refine (ft_fbSwapSlabLane hwf₃ hv (hfr₃.symm ▸ hfr₂.symm ▸ hfr) (by decide) hcur hsp).mono
    le_rfl fun _ t ⟨hwf₄, hfr₄, hl2⟩ =>
    ⟨hwf₄, hfr₄.trans (hfr₃.trans hfr₂), fun b hb ln hln => ?_⟩
  have hsb : Equiv.swap sPure curBlk b < mp.maxBlks := by
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  rcases (by omega : ln = 2 ∨ ln = 1 ∨ ln = 0 ∨ ln = 3) with rfl | rfl | rfl | rfl
  · rw [hl2 _ hb _ hln, ite_eq_left rfl, hl1 _ hsb _ hln, ite_eq_right (by decide),
      hl0 _ hsb _ hln, ite_eq_right (by decide), ite_eq_left (by decide)]
  · rw [hl2 _ hb _ hln, ite_eq_right (by decide), hl1 _ hb _ hln, ite_eq_left rfl,
      hl0 _ hsb _ hln, ite_eq_right (by decide), ite_eq_left (by decide)]
  · rw [hl2 _ hb _ hln, ite_eq_right (by decide), hl1 _ hb _ hln, ite_eq_right (by decide),
      hl0 _ hb _ hln, ite_eq_left rfl, ite_eq_left (by decide)]
  · rw [hl2 _ hb _ hln, ite_eq_right (by decide), hl1 _ hb _ hln, ite_eq_right (by decide),
      hl0 _ hb _ hln, ite_eq_right (by decide), ite_eq_right (by decide)]

private theorem ft_fbCompactSwapBlk {w nSide slack curBlk sPure : ℕ} {L : BlockPoolSysLayout}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hio : L.io.StateInvWithSlack s₀.mem nSide slack)
    (hspLe : sPure ≤ curBlk) (hcurMb : curBlk < L.mp.maxBlks)
    (hcurNs : (curBlk + 1) * L.mp.K ≤ nSide) :
    Memory.FramedTriple w s₀ (fbCompactSwapBlkProg (L, (curBlk, sPure)))
      (81 * L.mp.K + 36) (L.mp.blkReg ∪ L.io.ownedSet) fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        L.io.StateInvWithSlack t.mem nSide slack ∧
        (∀ p < nSide, slotIoPairAt L.io t.mem p =
          slotIoPairAt L.io s₀.mem (swapRangeIdx (sPure * L.mp.K) (curBlk * L.mp.K) L.mp.K p)) ∧
        (∀ b < L.mp.maxBlks, ∀ ln < 4,
          readPacked L.mp.blkBase L.mp.ptrBits L.mp.w t.mem (4 * b + ln) =
            readPacked L.mp.blkBase L.mp.ptrBits L.mp.w s₀.mem
              (4 * (if ln < 3 then Equiv.swap sPure curBlk b else b) + ln)) ∧
        (L.io.usePaged ≠ 0 →
          extractPageUnperm L.io.pgL t.mem = extractPageUnperm L.io.pgL s₀.mem ∧
          ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
            slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  rw [Nat.add_one_mul] at hcurNs
  have hb1 : sPure * L.mp.K + L.mp.K ≤ nSide := by stride_omega
  have hdisj : sPure * L.mp.K = curBlk * L.mp.K ∨
      sPure * L.mp.K + L.mp.K ≤ curBlk * L.mp.K ∨ curBlk * L.mp.K + L.mp.K ≤ sPure * L.mp.K :=
    (eq_or_lt_of_le hspLe).elim (fun h => Or.inl (by rw [h])) fun hlt =>
      Or.inr (Or.inl (by stride_omega))
  have hspMb : sPure < L.mp.maxBlks := hspLe.trans_lt hcurMb
  have hsr := fbSwapRangeProg_spec (args := ⟨L, sPure * L.mp.K, curBlk * L.mp.K, L.mp.K⟩)
    hwf hv hfr hio hb1 hcurNs hdisj
  dsimp only at hsr
  have hblkSub : L.mp.blkReg ⊆ L.mp.footprint := fun _ ha => Or.inl (Or.inr ha)
  unfold fbCompactSwapBlkProg
  dsimp only
  refine hsr.call (c₂ := 36) Set.subset_union_right
    fun _ s₁ ⟨_, hwf₁, hfr₁, hio₁, harr₁, hpg₁⟩ hm₁ => ?_
  have hblk₁ : ∀ b < L.mp.maxBlks, ∀ ln < 4,
      readPacked L.mp.blkBase L.mp.ptrBits L.mp.w s₁.mem (4 * b + ln) =
        readPacked L.mp.blkBase L.mp.ptrBits L.mp.w s₀.mem (4 * b + ln) := fun b hb ln hln =>
    rdPacked_eq_of_modifies_disj hv.mp_valid hfr.1 hblkSub
      (hv.disjoint.symm.mono_right hblkSub) (by omega) hm₁
  refine (ft_fbSwapThreeLanes hwf₁ hv.mp_valid (hfr₁.symm ▸ hfr.1) hcurMb hspMb).weaken
    Set.subset_union_left fun _ t ⟨hwf₄, hfr₄, hlanes⟩ hm₂ => ?_
  have hioEq : ∀ a ∈ L.io.ownedSet, t.mem a = s₁.mem a := fun a ha =>
    hm₂.2 a (hfr₁.symm ▸ hfr.2.mem_owned_lt ha)
      (Set.disjoint_right.mp (hv.disjoint.mono_left hblkSub) ha)
  have hwIo : 0 < L.io.pgL.w := hv.io_valid.hwEq ▸ hv.io_valid.hw
  obtain ⟨hio₄, harr₄⟩ := L.io.congr_of_outside hwIo hio₁ hioEq
  refine ⟨hwf₄, hfr₄.trans hfr₁, hio₄,
    fun p hp => (harr₄ p hp).trans (harr₁ p hp), fun b hb ln hln => ?_, fun hnz => ?_⟩
  · have hsb : Equiv.swap sPure curBlk b < L.mp.maxBlks := by
      rw [Equiv.swap_apply_def]
      split_ifs <;> omega
    rw [hlanes _ hb _ hln]
    split_ifs <;> exact hblk₁ _ (by first | exact hsb | exact hb) _ hln
  · obtain ⟨hu₁, hp₁⟩ := hpg₁ hnz
    obtain ⟨hu₄, hp₄⟩ := L.io.partner_congr_of_outside hwIo hio₁ hioEq hnz
    exact ⟨hu₄.trans hu₁, fun idx hi =>
      (hp₄ idx (congrArg (fun u => u.st.virtLen L.io.partner.side) hu₁.symm ▸ hi)).trans
        (hp₁ idx hi)⟩

private def fbCompactPureStepProg : (BlockPoolSysLayout × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((L, bFull), (curBlk, sPure)) => do
    -- Unconditional header read ensures `1 ≤ memoryCost` for `RealizesBounded.iterate₀`.
    let nSide ← Memory.read L.mp.hdrBase
    if curBlk < bFull then
      if curBlk < L.mp.maxBlks then do
        let tag ← rdBlkArrProg (L.mp, 4 * curBlk)
        if tag = 1 then
          if sPure ≤ curBlk then
            if bFull ≤ nSide / L.mp.K then do
              fbCompactSwapBlkProg (L, (curBlk, sPure))
              pure (curBlk + 1, sPure + 1)
            else pure (curBlk + 1, sPure)
          else pure (curBlk + 1, sPure)
        else pure (curBlk + 1, sPure)
      else pure (curBlk, sPure)
    else pure (curBlk, sPure)

private theorem frontier_fbCompactPureStepProg (ctx : BlockPoolSysLayout × ℕ) (acc : ℕ × ℕ)
    (s : Memory.State) (hw : 0 < ctx.1.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbCompactPureStepProg (ctx, acc))).frontier = s.frontier := by
  rcases ctx with ⟨L, bFull⟩
  rcases acc with ⟨curBlk, sPure⟩
  unfold fbCompactPureStepProg
  rw [StateTransitionSpec.clientState_bind, clientState_read]
  by_cases h1 : curBlk < bFull
  · by_cases h2 : curBlk < L.mp.maxBlks
    · rw [ite_eq_left h1, ite_eq_left h2, StateTransitionSpec.clientState_bind,
        clientState_rdBlkArrProg]
      split_ifs
      · rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
        exact frontier_fbCompactSwapBlkProg (L, (curBlk, sPure)) s hw
      all_goals rfl
    · rw [ite_eq_left h1, ite_eq_right h2]
      rfl
  · rw [ite_eq_right h1]
    rfl

private theorem realizesBounded_fbCompactPureStep :
    RealizesBounded .exact fbCompactPureStepProg
      (WordEncoding.encode (α := (BlockPoolSysLayout × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w (ctx, _) s => ctx.1.Valid w ∧ ctx.1.inFrontier s.frontier) (fun _ _ => 0) := by
  have hrd := realizesBounded_rdBlkArr
  have hsw := realizesBounded_fbCompactSwapBlk
  realize
  all_goals
    rcases d with ⟨⟨L, bFull⟩, ⟨curBlk, sPure⟩⟩
    obtain ⟨hv, hfr⟩ := h
    have hhb := (BlockPoolLayout.inFrontier_bounds hfr.1).1
    have hfrW := hmem.frontier_fits
    have hnsW := hmem.mem_fits L.mp.hdrBase
    have hdivW : s.mem L.mp.hdrBase / L.mp.K < 2 ^ w := (Nat.div_le_self _ _).trans_lt hnsW
    have h2w : 16 ≤ 2 ^ w :=
      (by decide : 16 ≤ 2 ^ 11).trans (Nat.pow_le_pow_right (by decide) hv.mp_valid.eleven_le_w)
    have hK := hv.mp_valid.K_pos
    have hfitK := hv.mp_valid.fits_K
    have hfit := hv.mp_valid.hfitBlk
    have hspW : sPure < 2 ^ w := hwords 29
    dsimp only [Fits, StateTransitionSpec.clientState] at *
    first | exact hv | exact hv.mp_valid | exact hfr | exact hK.ne' | stride_omega

private def fbCompactPureLoopProg : ((BlockPoolSysLayout × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((ctx, acc), fuel) => iterate fbCompactPureStepProg ctx fuel acc

private theorem realizesBounded_fbCompactPureLoop :
    RealizesBounded .exact fbCompactPureLoopProg
      (WordEncoding.encode (α := ((BlockPoolSysLayout × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w ((ctx, _), _) s => ctx.1.Valid w ∧ ctx.1.inFrontier s.frontier) (fun _ _ => 0) :=
  (realizesBounded_iterate₀_frontier fbCompactPureStepProg
    (fun w ctx fr => ctx.1.Valid w ∧ ctx.1.inFrontier fr) realizesBounded_fbCompactPureStep
    (fun ⟨⟨L, _⟩, _⟩ s =>
      one_le_memoryCost_bind_left (le_rfl : 1 ≤ memoryCost (Memory.read L.mp.hdrBase) s))
    (fun _ ctx a s h => frontier_fbCompactPureStepProg ctx a s
      (h.1.io_valid.hwEq ▸ h.1.io_valid.hw))).consequence
    (fun _ _ _ _ _ h => h) (fun _ _ => le_rfl)

/-! ## Section 2: Loop Invariant, Tail Bound, and `CompactPost` -/

private theorem swapRangeIdx_div_mod {b₁ b₂ K p : ℕ} (hK : 0 < K) :
    let σ := swapRangeIdx (b₁ * K) (b₂ * K) K
    σ p / K = Equiv.swap b₁ b₂ (p / K) ∧ σ p % K = p % K := by
  have hdm := Nat.div_mul_le_self p K
  have hlt := Nat.lt_mul_div_succ p hK
  have hiff (b : ℕ) : (b * K ≤ p ∧ p < b * K + K) ↔ p / K = b :=
    ⟨fun ⟨hlo, hhi⟩ => by
      rcases lt_trichotomy (p / K) b with h | h | h
      · exfalso
        stride_omega
      · exact h
      · exfalso
        stride_omega,
     fun h => h ▸ ⟨hdm, Nat.mul_comm K (p / K) ▸ hlt⟩⟩
  have hstep (a b : ℕ) (ha : p / K = a) :
      (b * K + (p - a * K)) / K = b ∧ (b * K + (p - a * K)) % K = p % K := by
    have hm := Nat.div_add_mod p K
    rw [ha, Nat.mul_comm] at hm
    have hsub : p - a * K = p % K := by omega
    rw [hsub, Nat.add_comm (b * K), Nat.add_mul_div_right _ _ hK,
      Nat.div_eq_of_lt (Nat.mod_lt p hK), Nat.zero_add, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (Nat.mod_lt p hK)]
    exact ⟨rfl, rfl⟩
  dsimp only [swapRangeIdx]
  by_cases h1 : b₁ * K ≤ p ∧ p < b₁ * K + K
  · have hb1 := (hiff b₁).mp h1
    rw [ite_eq_left h1, hb1, Equiv.swap_apply_left]
    exact hstep b₁ b₂ hb1
  · by_cases h2 : b₂ * K ≤ p ∧ p < b₂ * K + K
    · have hb2 := (hiff b₂).mp h2
      rw [ite_eq_right h1, ite_eq_left h2, hb2, Equiv.swap_apply_right]
      exact hstep b₂ b₁ hb2
    · rw [ite_eq_right h1, ite_eq_right h2,
        Equiv.swap_apply_of_ne_of_ne (mt (hiff b₁).mpr h1) (mt (hiff b₂).mpr h2)]
      exact ⟨rfl, rfl⟩

private theorem perm_lt_of_fix {n : ℕ} {π : Equiv.Perm ℕ} (hfix : ∀ B, n ≤ B → π B = B)
    {B : ℕ} (hB : B < n) : π B < n := by
  by_contra hge
  have heq : π B = B := π.injective (hfix (π B) (not_lt.mp hge))
  omega

private theorem perm_slot_lt {n K bFull : ℕ} {π : Equiv.Perm ℕ} (hK : 0 < K)
    (hbFull : bFull * K ≤ n) (hfix : ∀ B, bFull ≤ B → π B = B) {p : ℕ} (hp : p < n) :
    π (p / K) * K + p % K < n := by
  by_cases hB : p / K < bFull
  · have hlt := perm_lt_of_fix hfix hB
    have hmod := Nat.mod_lt p hK
    stride_omega
  · rw [hfix _ (Nat.le_of_not_lt hB), Nat.mul_comm, Nat.div_add_mod]
    exact hp

private structure CompactInv (w slack : ℕ) (L : BlockPoolSysLayout) (bp : BlockPoolState)
    (s₀ : Memory.State) (P sPure : ℕ) (π : Equiv.Perm ℕ) (st : Memory.State) : Prop where
  sPure_le : sPure ≤ P
  wf : Memory.WellFormed w st
  fr_eq : st.frontier = s₀.frontier
  fix_mid : ∀ B, P ≤ B → π B = B
  lo_pure : ∀ B < sPure, bp.blkTag (π B) = 1
  mid_nonpure : ∀ B, sPure ≤ B → B < P → bp.blkTag (π B) ≠ 1
  blkTag_eq : ∀ B ≤ bp.bFull, L.mp.rdBlkTag st.mem B = bp.blkTag (π B)
  blkMeta1_eq : ∀ B < bp.bFull, L.mp.rdBlkMeta1 st.mem B = bp.blkMeta1 (π B)
  blkMeta2_eq : ∀ B ≤ bp.bFull, L.mp.rdBlkMeta2 st.mem B = bp.blkMeta2 (π B)
  io_inv : L.io.StateInvWithSlack st.mem bp.nSide slack
  slot_eq : ∀ p < bp.nSide,
    slotIoPairAt L.io st.mem p = slotIoPairAt L.io s₀.mem (π (p / L.mp.K) * L.mp.K + p % L.mp.K)
  partner_eq : L.io.usePaged ≠ 0 →
    extractPageUnperm L.io.pgL st.mem = extractPageUnperm L.io.pgL s₀.mem ∧
    ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
      slotIoPairAt L.io.partner st.mem idx = slotIoPairAt L.io.partner s₀.mem idx

private theorem compactInv_step_pure {w slack P sPure : ℕ} {L : BlockPoolSysLayout}
    {bp : BlockPoolState} {s₀ t s₂ : Memory.State} {π : Equiv.Perm ℕ}
    (hP : P < bp.bFull) (hK : 0 < L.mp.K) (hK₁ : bp.K = L.mp.K)
    (hi : CompactInv w slack L bp s₀ P sPure π t) (htag1 : bp.blkTag (π P) = 1)
    (hwf₂ : Memory.WellFormed w s₂) (hfr₂ : s₂.frontier = t.frontier)
    (hio₂ : L.io.StateInvWithSlack s₂.mem bp.nSide slack)
    (harr₂ : ∀ p < bp.nSide, slotIoPairAt L.io s₂.mem p =
      slotIoPairAt L.io t.mem (swapRangeIdx (sPure * L.mp.K) (P * L.mp.K) L.mp.K p))
    (hblk₂ : ∀ b < L.mp.maxBlks, ∀ ln < 4,
      readPacked L.mp.blkBase L.mp.ptrBits L.mp.w s₂.mem (4 * b + ln) =
        readPacked L.mp.blkBase L.mp.ptrBits L.mp.w t.mem
          (4 * (if ln < 3 then Equiv.swap sPure P b else b) + ln))
    (hpg₂ : L.io.usePaged ≠ 0 →
      extractPageUnperm L.io.pgL s₂.mem = extractPageUnperm L.io.pgL t.mem ∧
      ∀ idx < (extractPagePair L.io.pgL t.mem).virtLen L.io.partner.side,
        slotIoPairAt L.io.partner s₂.mem idx = slotIoPairAt L.io.partner t.mem idx)
    (hbfMb : bp.bFull < L.mp.maxBlks) :
    CompactInv w slack L bp s₀ (P + 1) (sPure + 1) ((Equiv.swap sPure P).trans π) s₂ := by
  have hspP := hi.sPure_le
  have hbfLe : bp.bFull * L.mp.K ≤ bp.nSide := hK₁ ▸ Nat.div_mul_le_self _ _
  have hsw_le : ∀ B ≤ bp.bFull, Equiv.swap sPure P B ≤ bp.bFull := fun B hB => by
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  have hsw_lt : ∀ B < bp.bFull, Equiv.swap sPure P B < bp.bFull := fun B hB => by
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  have hblk_sw (B : ℕ) (hB : B ≤ bp.bFull) (ln : ℕ) (hln : ln < 3) :=
    ite_eq_left hln ▸ hblk₂ B (hB.trans_lt hbfMb) ln (by omega)
  exact
    { sPure_le := Nat.succ_le_succ hspP, wf := hwf₂, fr_eq := hfr₂.trans hi.fr_eq
      fix_mid := fun B hB => by
        rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
        exact hi.fix_mid B (by omega)
      lo_pure := fun B hB => by
        rw [Equiv.trans_apply, Equiv.swap_apply_def]
        split_ifs <;> first | exact htag1 | omega | exact hi.lo_pure B (by omega)
      mid_nonpure := fun B h1 h2 => by
        rw [Equiv.trans_apply, Equiv.swap_apply_def]
        split_ifs
        · omega
        · exact hi.mid_nonpure sPure le_rfl (by omega)
        · exact hi.mid_nonpure B (by omega) (by omega)
      blkTag_eq := fun B hB => (hblk_sw B hB 0 (by decide)).trans
        ((Equiv.trans_apply (Equiv.swap sPure P) π B).symm ▸ hi.blkTag_eq _ (hsw_le B hB))
      blkMeta1_eq := fun B hB => (hblk_sw B hB.le 1 (by decide)).trans
        ((Equiv.trans_apply (Equiv.swap sPure P) π B).symm ▸ hi.blkMeta1_eq _ (hsw_lt B hB))
      blkMeta2_eq := fun B hB => (hblk_sw B hB 2 (by decide)).trans
        ((Equiv.trans_apply (Equiv.swap sPure P) π B).symm ▸ hi.blkMeta2_eq _ (hsw_le B hB))
      io_inv := hio₂
      slot_eq := fun p hp => by
        obtain ⟨hd, hm⟩ := swapRangeIdx_div_mod (b₁ := sPure) (b₂ := P) hK (p := p)
        rw [harr₂ p hp, hi.slot_eq _ (swapRangeIdx_lt (by stride_omega) (by stride_omega) hp),
          hd, hm, Equiv.trans_apply]
      partner_eq := fun hnz =>
        let ⟨hu₁, hp₁⟩ := hi.partner_eq hnz
        let ⟨hu₂, hp₂⟩ := hpg₂ hnz
        ⟨hu₂.trans hu₁, fun idx hi =>
          (hp₂ idx ((congrArg (fun u => u.st.virtLen L.io.partner.side) hu₁).symm ▸ hi)).trans
            (hp₁ idx hi)⟩ }

private theorem fbCompactPure_loop_step {w slack k sPure : ℕ} {L : BlockPoolSysLayout}
    {bp : BlockPoolState} {s₀ t : Memory.State} {π : Equiv.Perm ℕ}
    (hK : 0 < L.mp.K) (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L.mp bp s₀.mem)
    (hbfMb : bp.bFull < L.mp.maxBlks) (hbfNs : bp.bFull * L.mp.K ≤ bp.nSide)
    (hv : L.Valid w) (hk : k < bp.bFull) (hiT : CompactInv w slack L bp s₀ k sPure π t)
    (hframe : ∀ a < s₀.frontier, a ∉ L.mp.blkReg ∪ L.io.ownedSet → t.mem a = s₀.mem a) :
    Memory.FramedTriple w t (fbCompactPureStepProg ((L, bp.bFull), (k, sPure)))
      (81 * L.mp.K + 39) (L.mp.blkReg ∪ L.io.ownedSet) fun a t₂ =>
        ∃ π' : Equiv.Perm ℕ, a.1 = k + 1 ∧ CompactInv w slack L bp s₀ (k + 1) a.2 π' t₂ := by
  obtain ⟨⟨_, _, _, hhb, _⟩, _⟩ := hv.mp_valid.disj_pairs
  obtain ⟨hhdr, _⟩ := BlockPoolLayout.inFrontier_bounds hfr.1
  have hnsT : t.mem L.mp.hdrBase = bp.nSide := (hframe L.mp.hdrBase (by omega) fun h => h.elim
    (Set.disjoint_left.mp hhb ⟨le_rfl, by omega⟩)
    (Set.disjoint_left.mp hv.disjoint (L.mp.reg_sub_fp.1 ⟨le_rfl, by omega⟩))).trans hrep.hdr_nSide
  have hcurMb : k < L.mp.maxBlks := hk.trans hbfMb
  have hbfDiv : bp.bFull ≤ bp.nSide / L.mp.K := by stride_omega
  have hcurNs : (k + 1) * L.mp.K ≤ bp.nSide := (Nat.mul_le_mul_right L.mp.K hk).trans hbfNs
  have hrd := ft_rdBlk hv.mp_valid (hiT.fr_eq ▸ hfr.1) (idx := 4 * k) (by omega)
  have hhdrT : L.mp.hdrBase + 8 ≤ t.frontier := hiT.fr_eq ▸ hhdr
  unfold fbCompactPureStepProg
  dsimp only
  refine Memory.FramedTriple.mono (c := (2 + (81 * L.mp.K + 36)) + 1) ?_ (by omega)
    fun _ _ h => h
  framed_triple_step
  rw [hnsT, ite_eq_left hk, ite_eq_left hcurMb]
  refine hrd.call_eq (Set.empty_subset _) (c₂ := 81 * L.mp.K + 36) ?_
  rw [show readPacked L.mp.blkBase L.mp.ptrBits L.mp.w t.mem (4 * k) =
    L.mp.rdBlkTag t.mem k from rfl]
  by_cases hp : L.mp.rdBlkTag t.mem k = 1
  · rw [ite_eq_left hp, ite_eq_left hiT.sPure_le, ite_eq_left hbfDiv]
    refine (ft_fbCompactSwapBlk hiT.wf hv (hiT.fr_eq ▸ hfr) hiT.io_inv hiT.sPure_le
      hcurMb hcurNs).call (c₂ := 0) Set.Subset.rfl
      fun _ s₂ ⟨hwf₂, hfr₂, hio₂, harr₂, hblk₂, hpg₂⟩ _ => Memory.FramedTriple.pure ?_
    exact ⟨(Equiv.swap sPure k).trans π, rfl, compactInv_step_pure hk hK hrep.K_eq hiT
      (hiT.blkTag_eq k hk.le ▸ hp) hwf₂ hfr₂ hio₂ harr₂ hblk₂ hpg₂ hbfMb⟩
  · rw [ite_eq_right hp]
    exact (Memory.FramedTriple.pure ⟨π, rfl, { hiT with
      sPure_le := hiT.sPure_le.trans (Nat.le_succ k)
      fix_mid := fun B hB => hiT.fix_mid B (by omega)
      mid_nonpure := fun B h1 h2 => (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h2)).elim
        (hiT.mid_nonpure B h1) (fun h => h ▸ hiT.blkTag_eq k hk.le ▸ hp) }⟩).mono
      (Nat.zero_le _) fun _ _ h => h

private theorem compactPure_tail_le_six_MK {bp : BlockPoolState} {sPure : ℕ}
    {π : Equiv.Perm ℕ} (hcv : bp.CoreValid) (hsp_le : sPure ≤ bp.bFull)
    (hfix : ∀ B, bp.bFull ≤ B → π B = B)
    (hmid : ∀ B, sPure ≤ B → B < bp.bFull → bp.blkTag (π B) ≠ 1) :
    sPure * bp.K ≤ bp.nSide ∧ bp.nSide - sPure * bp.K < 6 * bp.M * bp.K := by
  have hK := hcv.K_pos
  have hn := bp.nSide_eq
  have hsp_mul : sPure * bp.K ≤ bp.nSide := by stride_omega
  have hq_le : ∑ b ∈ Finset.range bp.M, bp.q b ≤ sPure := by
    simpa only [card_sigma, card_range] using Finset.card_le_card_of_injOn
      (s := (Finset.range bp.M).sigma (fun b => Finset.range (bp.q b)))
      (t := Finset.range sPure) (fun x => π.symm (bp.slabOf x.1 x.2))
      (fun x hx => by
        simp only [mem_coe, mem_sigma, mem_range] at hx ⊢
        obtain ⟨hP, htg, _, _⟩ := hcv.slab_fwd x.1 hx.1 x.2 hx.2
        by_contra hge
        exact hmid _ (not_lt.mp hge)
          (perm_lt_of_fix (fun B hB => π.symm_apply_eq.mpr (hfix B hB).symm) hP)
          ((Equiv.apply_symm_apply π _).symm ▸ htg))
      fun x₁ hx₁ x₂ hx₂ heq => by
        simp only [mem_coe, mem_sigma, mem_range] at hx₁ hx₂
        obtain ⟨_, _, hb₁, hv₁⟩ := hcv.slab_fwd x₁.1 hx₁.1 x₁.2 hx₁.2
        obtain ⟨_, _, hb₂, hv₂⟩ := hcv.slab_fwd x₂.1 hx₂.1 x₂.2 hx₂.2
        rw [π.symm.injective heq] at hb₁ hv₁
        exact Sigma.ext (hb₁.symm.trans hb₂) (heq_of_eq (hv₁.symm.trans hv₂))
  have hsum := hcv.sum_bktCount_eq_nSide
  unfold BlockPoolState.bktCount at hsum
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  have hsum_lt : ∑ b ∈ Finset.range bp.M, bp.r b < bp.M * (6 * bp.K) := by
    simpa only [Finset.sum_const, Finset.card_range, smul_eq_mul] using
      Finset.sum_lt_sum_of_nonempty ⟨0, mem_range.mpr hcv.M_pos⟩
        fun b hb => match hcv.bkt_bounds b (mem_range.mp hb) with | ⟨_, hr_lt, _⟩ => hr_lt
  have hq_mul := Nat.mul_le_mul_right bp.K hq_le
  rw [show 6 * bp.M * bp.K = bp.M * (6 * bp.K) by ac_rfl]
  exact ⟨hsp_mul, by omega⟩

/-- Postcondition record for `fbCompactPureProg` after sweeping `[0, bp.bFull)`: `π` permutes
`[0, bp.bFull)` (fixing `[bp.bFull, ∞)`) to pack pure slabs (`blkTag = 1`) into `[0, sPure)` and
non-pure blocks into `[sPure, bp.bFull)`, preserving `L.mp` packed block lanes,
`SlotIoLayout.StateInvWithSlack`, partner state, and the `< 6 * M * K` tail bound. -/
structure CompactPost (w slack : ℕ) (L : BlockPoolSysLayout) (bp : BlockPoolState)
    (s₀ : Memory.State) (sPure : ℕ) (π : Equiv.Perm ℕ) (t : Memory.State) : Prop where
  /-- Number of compacted pure slabs `sPure ≤ bp.bFull`. -/
  sPure_le : sPure ≤ bp.bFull
  /-- Machine-word well-formedness of post-compaction state `t`. -/
  wf : Memory.WellFormed w t
  /-- Compaction leaves `s₀.frontier` unchanged. -/
  fr_eq : t.frontier = s₀.frontier
  /-- `π` fixes all blocks `bp.bFull ≤ B`. -/
  fix_hi : ∀ B, bp.bFull ≤ B → π B = B
  /-- All blocks in `[0, sPure)` are pure slabs (`blkTag = 1`). -/
  lo_pure : ∀ B < sPure, bp.blkTag (π B) = 1
  /-- All blocks in `[sPure, bp.bFull)` are non-pure (`blkTag ≠ 1`). -/
  mid_nonpure : ∀ B, sPure ≤ B → B < bp.bFull → bp.blkTag (π B) ≠ 1
  /-- Compacted `blkTag` lane `0` agrees with `bp.blkTag ∘ π`. -/
  blkTag_eq : ∀ B ≤ bp.bFull, L.mp.rdBlkTag t.mem B = bp.blkTag (π B)
  /-- Compacted `blkMeta1` lane `1` agrees with `bp.blkMeta1 ∘ π`. -/
  blkMeta1_eq : ∀ B < bp.bFull, L.mp.rdBlkMeta1 t.mem B = bp.blkMeta1 (π B)
  /-- Compacted `blkMeta2` lane `2` agrees with `bp.blkMeta2 ∘ π`. -/
  blkMeta2_eq : ∀ B ≤ bp.bFull, L.mp.rdBlkMeta2 t.mem B = bp.blkMeta2 (π B)
  /-- `SlotIoLayout.StateInvWithSlack` is preserved across compaction. -/
  io_inv : L.io.StateInvWithSlack t.mem bp.nSide slack
  /-- Virtual `(q, v)` pairs in `[0, bp.nSide)` are reindexed by block permutation `π`. -/
  slot_eq : ∀ p < bp.nSide,
    slotIoPairAt L.io t.mem p = slotIoPairAt L.io s₀.mem (π (p / L.mp.K) * L.mp.K + p % L.mp.K)
  /-- Partner page metadata and pairs are preserved when `usePaged ≠ 0`. -/
  partner_eq : L.io.usePaged ≠ 0 →
    extractPageUnperm L.io.pgL t.mem = extractPageUnperm L.io.pgL s₀.mem ∧
    ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
      slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx
  /-- Remaining `[sPure * L.mp.K, bp.nSide)` tail satisfies `nSide - sPure * K < 6 * M * K`. -/
  tail_lt : sPure * L.mp.K ≤ bp.nSide ∧ bp.nSide - sPure * L.mp.K < 6 * L.mp.M * L.mp.K

/-! ## Section 3: Public `fbCompactPureProg` and Specifications -/

/-- Deterministic width-oblivious (`¬ReadsWidth`) pure-slab prefix compaction routine: sweeps
`[0, nSide / L.mp.K)`, swaps encountered pure slabs (`blkTag = 1`) into prefix blocks
`[0, sPure)` across `L.io` virtual slots and `L.mp.blkReg` lanes `0, 1, 2`, and returns
`sPure`, framing `L.mp.blkReg ∪ L.io.ownedSet`. -/
def fbCompactPureProg (L : BlockPoolSysLayout) : Memory.Prog ℕ := do
  let nSide ← Memory.read L.mp.hdrBase
  let res ← fbCompactPureLoopProg (((L, nSide / L.mp.K), (0, 0)), nSide / L.mp.K)
  pure res.2

/-- `fbCompactPureProg` leaves `s.frontier` unchanged when `0 < L.io.pgL.w`. -/
theorem frontier_fbCompactPureProg (L : BlockPoolSysLayout) (s : Memory.State)
    (hw : 0 < L.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbCompactPureProg L)).frontier = s.frontier := by
  unfold fbCompactPureProg fbCompactPureLoopProg
  rw [StateTransitionSpec.clientState_bind, clientState_read,
    StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
  exact (@iterationSafe_of_frontier (BlockPoolSysLayout × ℕ) (ℕ × ℕ) fbCompactPureStepProg
    (fun _ _ _ => True) 0 (L, s.mem L.mp.hdrBase / L.mp.K)
    (fun _ _ _ => frontier_fbCompactPureStepProg _ _ _ hw) s trivial _ (0, 0)).2

/-- Parameter-free `RealizesBounded .exact` certificate for `fbCompactPureProg` (`¬ReadsWidth`,
zero auxiliary local work). -/
theorem realizesBounded_fbCompactPure :
    RealizesBounded .exact fbCompactPureProg
      (WordEncoding.encode (α := BlockPoolSysLayout)) (WordEncoding.encode (α := ℕ))
      (fun w L s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hlp := realizesBounded_fbCompactPureLoop
  realize
  all_goals
    obtain ⟨hv, hfr⟩ := h
    obtain ⟨hhb, _⟩ := BlockPoolLayout.inFrontier_bounds hfr.1
    have hfrW := hmem.frontier_fits
    have hnsW := hmem.mem_fits d.mp.hdrBase
    have hdivW : s.mem d.mp.hdrBase / d.mp.K < 2 ^ w := (Nat.div_le_self _ _).trans_lt hnsW
    have hKf := hv.mp_valid.fits_K
    have hKp := hv.mp_valid.K_pos
    dsimp only [Fits] at *
    first | exact hv | exact hfr | omega

/-- End-to-end `Memory.FramedTriple` specification for `fbCompactPureProg` on a `CoreValid`
`BlockPoolState`: sweeps `bp.bFull` iterations in cost `≤ (81 * L.mp.K + 39) * bp.bFull + 1`
over frame `L.mp.blkReg ∪ L.io.ownedSet`, returning `sPure` and `π : Equiv.Perm ℕ` satisfying
`CompactPost`, and transferring `PoolItemsRefines` along the induced slot permutation
`p ↦ π (p / L.mp.K) * L.mp.K + p % L.mp.K`. -/
theorem fbCompactPureProg_spec {U V bBits w slack : ℕ} {hBkt : ℕ → ℕ}
    {s_abs : Fin U → Option (Fin V)} {L : BlockPoolSysLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hcv : bp.CoreValid)
    (hrep : BlockPoolRep L.mp bp s₀.mem) (hio : L.io.StateInvWithSlack s₀.mem bp.nSide slack)
    (href : PoolItemsRefines U V bBits hBkt bp.nSide (fun p => (bp.ownerOf p).1)
      (slotIoPairAt L.io s₀.mem) s_abs) :
    Memory.FramedTriple w s₀ (fbCompactPureProg L) ((81 * L.mp.K + 39) * bp.bFull + 1)
      (L.mp.blkReg ∪ L.io.ownedSet) fun sPure t =>
        ∃ π : Equiv.Perm ℕ, CompactPost w slack L bp s₀ sPure π t ∧
          PoolItemsRefines U V bBits hBkt bp.nSide
            (fun p => (bp.ownerOf (π (p / L.mp.K) * L.mp.K + p % L.mp.K)).1)
            (slotIoPairAt L.io t.mem) s_abs := by
  have hK := hv.mp_valid.K_pos
  have hbfMb : bp.bFull < L.mp.maxBlks :=
    hcv.bFull_lt_maxBlks (maxBlks := L.mp.maxBlks) (hrep.K_eq ▸ hrep.nSide_lt)
  have hbfNs : bp.bFull * L.mp.K ≤ bp.nSide := hrep.K_eq ▸ Nat.div_mul_le_self _ _
  have hinv0 : CompactInv w slack L bp s₀ 0 0 (Equiv.refl ℕ) s₀ :=
    { sPure_le := le_rfl, wf := hwf, fr_eq := rfl, fix_mid := fun _ _ => rfl,
      lo_pure := fun _ h => absurd h (Nat.not_lt_zero _),
      mid_nonpure := fun _ _ h => absurd h (Nat.not_lt_zero _), blkTag_eq := hrep.blkTag,
      blkMeta1_eq := hrep.blkMeta1, blkMeta2_eq := hrep.blkMeta2, io_inv := hio,
      partner_eq := fun _ => ⟨rfl, fun _ _ => rfl⟩,
      slot_eq := fun p _ => congrArg (slotIoPairAt L.io s₀.mem)
        (by rw [Equiv.refl_apply, Nat.mul_comm, Nat.div_add_mod]) }
  have hcp := (Memory.FramedTriple.iterate (a₀ := (0, 0)) (safe := fun _ _ _ => True)
    (fun (k : ℕ) (acc : ℕ × ℕ) (t : Memory.State) => ∃ π : Equiv.Perm ℕ,
      acc.1 = k ∧ CompactInv w slack L bp s₀ k acc.2 π t)
    ⟨Equiv.refl ℕ, rfl, hinv0⟩
    (fun k hk ⟨_, sPure⟩ t ⟨π, hkEq, hiT⟩ hm => by
      dsimp only at hkEq hiT
      subst hkEq
      exact ⟨trivial, fbCompactPure_loop_step hK hfr hrep hbfMb hbfNs hv hk hiT hm.2⟩)
    fun _ _ h _ => h).2
  obtain ⟨hhdr, _⟩ := BlockPoolLayout.inFrontier_bounds hfr.1
  unfold fbCompactPureProg fbCompactPureLoopProg
  refine (Memory.FramedTriple.read_bind (c := (81 * L.mp.K + 39) * bp.bFull) (by omega) ?_).mono
    (by omega) fun _ _ h => h
  have hns0 := hrep.hdr_nSide
  rw [Nat.add_zero] at hns0
  have hbFull_eq : s₀.mem L.mp.hdrBase / L.mp.K = bp.bFull := hns0 ▸ hrep.K_eq ▸ rfl
  rw [hbFull_eq]
  dsimp only
  refine (hcp.call (c₂ := 0) Set.Subset.rfl fun res t ⟨π, _, hi₂⟩ _ =>
    Memory.FramedTriple.pure (a := res.2) ?_).mono (Nat.add_zero _).le fun _ _ h => h
  have htl := compactPure_tail_le_six_MK hcv hi₂.sPure_le hi₂.fix_mid hi₂.mid_nonpure
  rw [hrep.K_eq, hrep.M_eq] at htl
  set σ : ℕ → ℕ := fun p => π (p / L.mp.K) * L.mp.K + p % L.mp.K
  have hσ_lt : ∀ p < bp.nSide, σ p < bp.nSide := fun p hp => perm_slot_lt hK hbfNs hi₂.fix_mid hp
  have hσ_inj : ∀ p₁ < bp.nSide, ∀ p₂ < bp.nSide, σ p₁ = σ p₂ → p₁ = p₂ := fun p₁ _ p₂ _ heq => by
    have heq' : p₁ % L.mp.K + π (p₁ / L.mp.K) * L.mp.K =
        p₂ % L.mp.K + π (p₂ / L.mp.K) * L.mp.K := by
      rw [Nat.add_comm _ (π (p₁ / L.mp.K) * L.mp.K), Nat.add_comm _ (π (p₂ / L.mp.K) * L.mp.K)]
      exact heq
    have hd : p₁ / L.mp.K = p₂ / L.mp.K := π.injective (by
      have h1 := congrArg (· / L.mp.K) heq'
      rwa [Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt (Nat.mod_lt p₁ hK), Nat.zero_add,
        Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt (Nat.mod_lt p₂ hK), Nat.zero_add] at h1)
    have hm : p₁ % L.mp.K = p₂ % L.mp.K := by
      have h2 := congrArg (· % L.mp.K) heq'
      rwa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt p₁ hK),
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt p₂ hK)] at h2
    rw [← Nat.div_add_mod p₁ L.mp.K, ← Nat.div_add_mod p₂ L.mp.K, hd, hm]
  refine ⟨π,
    { sPure_le := hi₂.sPure_le, wf := hi₂.wf, fr_eq := hi₂.fr_eq, fix_hi := hi₂.fix_mid,
      lo_pure := hi₂.lo_pure, mid_nonpure := hi₂.mid_nonpure, blkTag_eq := hi₂.blkTag_eq,
      blkMeta1_eq := hi₂.blkMeta1_eq, blkMeta2_eq := hi₂.blkMeta2_eq, io_inv := hi₂.io_inv,
      slot_eq := hi₂.slot_eq, partner_eq := hi₂.partner_eq, tail_lt := htl },
    href.comp_perm σ hσ_lt hσ_inj (fun _ _ => rfl) hi₂.slot_eq⟩

/-! ## Section 4: Non-Vacuous Concrete Witness -/

private def compactTestMp : BlockPoolLayout :=
  { M := 2, K := 64, maxSlabs := 2, maxBlks := 2, bktStride := 16, ptrBits := 11, w := 14,
    hdrBase := 0, bktMetaBase := 8, slabOfBase := 36, tailRingBase := 42,
    blkBase := 673, tailOwnerBase := 682 }

private theorem compactTestSys_valid :
    let sysL : BlockPoolSysLayout := ⟨compactTestMp, directSlotIo 14 8 4 128 2300⟩
    sysL.Valid 14 ∧ sysL.inFrontier 2499 := by
  have hmp : compactTestMp.Valid 14 := by
    refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, ?_, ?_⟩
    · dsimp only [compactTestMp, BlockPoolLayout.endOf, BlockPoolLayout.tailRingCap, packedWords]
      exact compactTestMp.hdisj_of_le (by decide) (by decide) (by decide) (by decide) (by decide)
    · dsimp only [compactTestMp, BlockPoolLayout.endOf, BlockPoolLayout.tailRingCap, packedWords]
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  refine ⟨BlockPoolSysLayout.Valid.of_ico hmp
      { hw := by decide, hwEq := rfl, hqBits := by decide, hvBits := by decide,
        hsplit := fun _ h => absurd rfl h, hpaged := fun h => absurd rfl h }
      (lo := 0) (hi := 2294) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
      ⟨by decide, by decide⟩ (Set.disjoint_left.mpr fun a ha₁ ha₂ => by
        simp only [SlotIoLayout.ownedSet, directSlotIo, PageArenaLayout.itemSet, Set.mem_Ico,
          ↓reduceIte] at ha₁ ha₂
        omega), fun a ha => ?_, ?_⟩
  · simp only [compactTestMp, BlockPoolLayout.footprint, BlockPoolLayout.hdrReg,
      BlockPoolLayout.bktMetaReg, BlockPoolLayout.slabOfReg, BlockPoolLayout.tailRingReg,
      BlockPoolLayout.blkReg, BlockPoolLayout.tailOwnerReg, BlockPoolLayout.reg,
      BlockPoolLayout.endOf, BlockPoolLayout.tailRingCap, packedWords, Set.mem_union,
      Set.mem_Ico] at ha
    omega
  · simp only [SlotIoLayout.inFrontier, directSlotIo, ↓reduceIte]
    exact (by decide : 2300 + packedWords 128 (8 + 4) 14 ≤ 2499)

/-- Concrete non-vacuous witness instantiating `fbCompactPureProg_spec` (empty `BlockPoolState`,
`sPure = 0`) and `realizesBounded_fbCompactPure` (`¬Code.ReadsWidth`, native `ExecBounded 14`). -/
private example :
    let sysL : BlockPoolSysLayout := ⟨compactTestMp, directSlotIo 14 8 4 128 2300⟩
    let mem : ℕ → ℕ := fun a => if a = 2499 then 99 else if a = 2 then 1 else 0
    (Memory.spec 14).clientResult ⟨mem, 2500⟩ (fbCompactPureProg sysL) = 0 ∧
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = mem ∧ x.regs fr = 2500 ∧
      ExecBounded 14 (y.regs fr) c x y
        (C * (memoryCost (fbCompactPureProg sysL) ⟨mem, 2500⟩ + 1)) ∧ y.mem 2499 = 99 := by
  dsimp only
  set sysL : BlockPoolSysLayout := ⟨compactTestMp, directSlotIo 14 8 4 128 2300⟩
  set mem : ℕ → ℕ := fun a => if a = 2499 then 99 else if a = 2 then 1 else 0
  obtain ⟨hv, hfr2499⟩ := compactTestSys_valid
  have hfr : sysL.inFrontier 2500 :=
    ⟨fun a ha => (hfr2499.1 a ha).trans (by decide), le_trans hfr2499.2 (by decide)⟩
  have hwf : Memory.WellFormed 14 ⟨mem, 2500⟩ := ⟨by decide, fun a => by
    dsimp only [mem]
    split_ifs <;> decide⟩
  have hcp := fbCompactPureProg_spec (U := 1) (V := 1) (bBits := 0) (slack := 0)
    (hBkt := fun _ => 0) (s_abs := fun _ => none) (L := sysL)
    (bp := BlockPoolState.empty 2 64 2) (s₀ := ⟨mem, 2500⟩) hwf hv hfr
    (BlockPoolState.empty_coreValid (by decide) (by decide))
    (BlockPoolRep.of_zero hv.mp_valid (fun a ha hne => by
      have hlt := hfr2499.mem_owned_lt (Or.inl ha)
      change a ≠ 2 at hne
      exact (ite_eq_right (by omega)).trans (ite_eq_right hne)) rfl)
    (show (BlockPoolState.empty 2 64 2).nSide ≤ sysL.io.pgL.nCap from by decide)
    (PoolItemsRefines.empty 1 1 0 _ _ _)
  obtain ⟨_, hc, _⟩ := hcp.post
  have hOut : 2499 ∉ sysL.mp.blkReg ∪ sysL.io.ownedSet := fun h => Nat.lt_irrefl 2499 (h.elim
    (fun h1 => hfr2499.1 _ (Or.inl (Or.inr h1))) (fun h2 => hfr2499.mem_owned_lt (Or.inr h2)))
  obtain ⟨n, C, emit, he⟩ := realizesBounded_fbCompactPure
  let r := 27 + (1 + n + 1) + 1
  let fr : Fin r := ⟨27 + (1 + n + 1), by omega⟩
  let src : Fin 27 → Fin r := fun i => ⟨i.val, by omega⟩
  let tmp : Fin (1 + n + 1) → Fin r := fun j => ⟨27 + j.val, by omega⟩
  obtain ⟨hnw, hrun⟩ := he fr src tmp
    (fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
    (fun i j h => Nat.ne_of_lt (i.isLt.trans_le (Nat.le_add_right _ _)) (congrArg Fin.val h))
    (fun j h => Nat.ne_of_lt (Nat.add_lt_add_left j.isLt 27) (congrArg Fin.val h))
    (fun i h => Nat.ne_of_lt (i.isLt.trans_le (Nat.le_add_right _ _)) (congrArg Fin.val h))
  let x : Data r := { mem := mem, regs := fun i =>
    if h : i.val < 27 then WordEncoding.encode sysL ⟨i.val, h⟩ else if i = fr then 2500 else 0 }
  have hEnc : ∀ k : Fin 27, Fits 14 (WordEncoding.encode sysL k) := fun k => by
    fin_cases k <;> decide
  have hregFit : ∀ i, Fits 14 (x.regs i) := fun i => by
    dsimp only [x]
    split_ifs with h1 <;> [exact hEnc ⟨i.val, h1⟩; decide; decide]
  have hxFr : x.regs fr = 2500 := by
    dsimp only [x, fr]
    rw [dite_eq_right (by omega), ite_eq_left rfl]
  have hxSt : memoryState fr x = ⟨mem, 2500⟩ := Memory.State.ext rfl hxFr
  obtain ⟨y, hyExec, hymEq, _, _⟩ := hrun 14 sysL x ⟨hregFit, hwf.mem_fits⟩
    (funext fun i => dite_eq_left (i.isLt : i.val < 27))
    (hxSt ▸ ⟨hv, hfr⟩) (hxSt ▸ hcp.validHistory)
  have hm1 : ((Memory.spec 14).clientState ⟨mem, 2500⟩ (fbCompactPureProg sysL)).mem 2499 = 99 := by
    have h1 := hcp.modifies.2 2499 (by decide) hOut
    dsimp only [mem] at h1
    rwa [ite_eq_left rfl] at h1
  exact ⟨Nat.le_zero.mp hc.sPure_le, r, C, emit fr src tmp, fr, x, y, hnw, rfl, hxFr,
    hxSt ▸ hyExec, (congrArg (fun st => st.mem 2499) hymEq).trans
      ((congrArg (fun st => ((Memory.spec 14).clientState st (fbCompactPureProg sysL)).mem 2499)
        hxSt).trans hm1)⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
