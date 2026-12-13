/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctDeleteOps
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg
import CslibFrontier.Tactic.WramOmega

/-!
# Memory History Admissibility (`ValidHistory`) for Succinct Dictionary Programs

This module proves `(Memory.spec w).ValidHistory` for all `Memory.Prog` operations of the
fixed-capacity succinct dictionary (`queryBodyProg`, `insertBodyProg`, `deletePrepProg`, and
`deleteFinishProg`), discharging the admissibility obligation required when extracting native
Word-RAM `Code` via `Realizes.code_spec`. The generic `ValidMem` / `ValidProg` predicate and loop
combinators live in `CslibFrontier.DataStructure.Dictionary.WordRAM.ValidProg` and are publicly
re-exported here.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.dictFrontier`: standard dictionary frontier
  `base + totalSpace U V w n_max h_space`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.validProg_queryBody`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.validProg_insertBody`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.validProg_deletePrep`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.validProg_deleteFinish`: memory history
  admissibility for the four top-level `Memory.Prog` dictionary subroutines.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.Succinct

open Cslib.WordRAM Cslib.WordRAM.ExactLog Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM Cslib.DataStructure.WordRAM.Randomized
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Section 1: Dictionary frontier and bit-packed array primitives -/

/-- Standard dictionary frontier `base + totalSpace U V w n_max h_space`. -/
@[wram_arith]
abbrev dictFrontier (U V w n_max h_space base : ℕ) : ℕ :=
  base + totalSpace U V w n_max h_space

theorem validProg_readQuot {U V w n_max h_space base idx : ℕ} {s : Memory.State}
    (hw : 0 < w) (hidx : idx < n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (readQuotProg U w n_max h_space (base, idx)) := by
  intro ⟨_, hf⟩
  exact validHistory_readPackedProg hw hidx (by wram_omega [hf])

theorem validProg_writeQuot {U V w n_max h_space base idx val : ℕ} {s : Memory.State}
    (hw : 0 < w) (hU : U ≤ 2 ^ w) (hidx : idx < n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (writeQuotProg U w n_max h_space ((base, idx), val)) := by
  intro ⟨hwf, hf⟩
  exact validHistory_writePackedProg hw (quotientBits_le_of_le_pow hU) hidx hwf
    (by dsimp only [dictArgBase]; wram_omega [hf])

theorem validProg_readVal {U V w n_max h_space base idx : ℕ} {s : Memory.State}
    (hw : 0 < w) (hidx : idx < n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (readValProg U V w n_max h_space (base, idx)) := by
  intro ⟨_, hf⟩
  exact validHistory_readPackedProg hw hidx (by wram_omega [hf])

theorem validProg_writeVal {U V w n_max h_space base idx val : ℕ} {s : Memory.State}
    (hw : 0 < w) (hV : V ≤ 2 ^ w) (hidx : idx < n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (writeValProg U V w n_max h_space ((base, idx), val)) := by
  intro ⟨hwf, hf⟩
  exact validHistory_writePackedProg hw (Nat.clog_le_of_le_pow hV) hidx hwf
    (by dsimp only [dictArgBase]; wram_omega [hf])

theorem validProg_readLM {U V w n_max h_space c base idx : ℕ} {s : Memory.State}
    (hw : 0 < w) (hc : c < 9) (hidx : idx < totalMicroBuckets n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (readLMProg U V w n_max h_space c (base, idx)) := by
  intro ⟨_, hf⟩
  exact validHistory_readPackedProg hw hidx (by stride_omega [hf])

theorem validProg_writeLM {U V w n_max h_space c base idx val : ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hc : c < 9)
    (hidx : idx < totalMicroBuckets n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (writeLMProg U V w n_max h_space c ((base, idx), val)) := by
  intro ⟨hwf, hf⟩
  exact validHistory_writePackedProg hw (effBucketPosBits_le_of_lt_pow hnU hU) hidx hwf
    (by dsimp only [dictArgBase]; stride_omega [hf])

theorem validProg_readGM {U V w n_max h_space base idx : ℕ} {s : Memory.State}
    (hw : 0 < w) (hidx : idx < globalMetaLen n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (readGMProg U V w n_max h_space (base, idx)) := by
  intro ⟨_, hf⟩
  exact validHistory_readPackedProg hw hidx (by wram_omega [hf])

theorem validProg_bind_readGM_eq {α : Type} {U V w n_max h_space base idx v : ℕ} {s : Memory.State}
    {k : ℕ → Memory.Prog α}
    (hw : 0 < w) (hidx : idx < globalMetaLen n_max)
    (hval : gmAt base U V w n_max h_space s.mem idx = v)
    (hk : ValidProg w (dictFrontier U V w n_max h_space base) s (k v)) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (readGMProg U V w n_max h_space (base, idx) >>= k) := by
  refine validProg_bind (validProg_readGM hw hidx) ?_
  rwa [clientState_readGMProg, clientResult_readGMProg s hidx, hval]

theorem validProg_writeGM {U V w n_max h_space base idx val : ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hidx : idx < globalMetaLen n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (writeGMProg U V w n_max h_space ((base, idx), val)) := by
  intro ⟨hwf, hf⟩
  exact validHistory_writePackedProg hw (globalPtrBits_le_of_lt_pow hnU hU) hidx hwf
    (by dsimp only [dictArgBase]; wram_omega [hf])

/-! ## Section 2: Slot resolution, tail pool, and slab pool operations -/

-- The remaining proofs compose the validity lemmas above. Keep unification from
-- unfolding the client history while matching a subprogram with its certificate.
attribute [local irreducible] ValidProg

attribute [local valid_prog]
  validProg_pure validProg_bind validProg_ite
  validProg_readQuot validProg_writeQuot validProg_readVal validProg_writeVal
  validProg_readLM validProg_writeLM validProg_readGM validProg_writeGM

/-- Loop-invariant environment `d.1.1` of an `iterate` input `((env, init), steps)`. -/
abbrev loopEnv {α β : Type} (d : (α × β) × ℕ) : α := d.1.1

/-- Initial accumulator `d.1.2` of an `iterate` input `((env, init), steps)`. -/
abbrev loopInit {α β : Type} (d : (α × β) × ℕ) : β := d.1.2

theorem validProg_resolveIndexedSlot {U V w n_max h_space : ℕ} {d : (ℕ × ℕ) × ℕ} {s : Memory.State}
    (hw : 0 < w)
    (hinv : SlotStoreInv n_max (gmAt (dictArgBase d) U V w n_max h_space s.mem))
    (hb : dictArgIdx d < numBuckets n_max)
    (hj_bc : d.2 < bCount n_max (gmAt (dictArgBase d) U V w n_max h_space s.mem) (dictArgIdx d))
    (hj_cap : d.2 < effBucketCap n_max) :
    ValidProg w (dictFrontier U V w n_max h_space (dictArgBase d)) s
      (resolveIndexedSlotProg U V w n_max h_space d) := by
  dsimp +instances only [resolveIndexedSlotProg, resolveIndexedSlotGenProg, succinct_param_simps,
    readGMGenProg_mk]
  split_ifs with hb0
  · exact validProg_pure _
  · have hb_pos : 0 < bucketBits n_max := Nat.pos_of_ne_zero hb0
    have hq_lt : 4 + 3 * d.1.2 < globalMetaLen n_max := gmQIdx_lt hb_pos hb
    valid_prog with [clientState_readGMProg, clientResult_readGMProg]
    · exact gmSlabDirIdx_lt hb_pos hb (by
        stride_omega [effBucketCap_eq_dirSlabs_mul_slabSize hb_pos])
    · exact gmTailPtrIdx_lt hb_pos hb (hinv.tailOffset_lt hb_pos hb hj_bc ‹_›).2

theorem validProg_appendTailItem {U V w n_max h_space : ℕ} {d : ℕ × ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hb_pos : 0 < bucketBits n_max)
    (htail : TailBijection n_max (gmAt d.1 U V w n_max h_space s.mem)
      (fun b => gmAt d.1 U V w n_max h_space s.mem (gmRIdx b))
      (gmAt d.1 U V w n_max h_space s.mem 1))
    (hb : d.2 < numBuckets n_max)
    (hr_lt : gmAt d.1 U V w n_max h_space s.mem (gmRIdx d.2) < tailCapPerBucket n_max) :
    ValidProg w (dictFrontier U V w n_max h_space d.1) s
      (appendTailItemProg U V w n_max h_space d) := by
  obtain ⟨hr_idx, h1_idx, hptr_lt, hown_lt, -, -⟩ :=
    appendTailItem_bounds (V := V) (h_space := h_space) ⟨htail, hb, hr_lt, hb_pos⟩
  simp only [appendTailItemProg, appendTailItemGenProg, readGMGenProg_mk, writeGMGenProg_mk,
    succinct_param_simps]
  valid_prog

theorem validProg_removeLastTailItem {U V w n_max h_space : ℕ} {d : ℕ × ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hV : V ≤ 2 ^ w)
    (hb_pos : 0 < bucketBits n_max)
    (htail : TailBijection n_max (gmAt d.1 U V w n_max h_space s.mem)
      (fun b => gmAt d.1 U V w n_max h_space s.mem (gmRIdx b))
      (gmAt d.1 U V w n_max h_space s.mem 1))
    (hb : d.2 < numBuckets n_max)
    (hr_pos : 1 ≤ gmAt d.1 U V w n_max h_space s.mem (gmRIdx d.2)) :
    ValidProg w (dictFrontier U V w n_max h_space d.1) s
      (removeLastTailItemProg U V w n_max h_space d) := by
  obtain ⟨_, _, _, hgm1_pos, hnt_le, ht_del_lt, _, hptr_last, hown_del⟩ :=
    gmRemoveTail_idxBounds hb_pos hb hr_pos htail
  have hfr : gmFrontier d.1 (offGM U V w n_max h_space) n_max w ≤
      dictFrontier U V w n_max h_space d.1 := (gmFrontier_dict_eq ..).le
  set gm := gmAt d.1 U V w n_max h_space s.mem
  set info : GmTailRemoveInfo :=
    ⟨gm (gmRIdx d.2) - 1, gm (gmTailPtrIdx n_max d.2 (gm (gmRIdx d.2) - 1)),
      gm 1 - 1, gm (gmTailOwnerIdx n_max (gm 1 - 1))⟩
  simp only [removeLastTailItemProg, removeLastTailItemGenProg, readQuotGenProg_mk,
    writeQuotGenProg_mk, readValGenProg_mk, writeValGenProg_mk, succinct_param_simps]
  refine validProg_bind ((validProg_gmRemoveTailRead hw hb_pos hb htail hr_pos).of_le hfr) ?_
  rw [clientState_gmRemoveTailReadProg, clientResult_gmRemoveTailReadProg s hb_pos hb htail hr_pos,
    gmSliceAt_dict_eq]
  have hg_last : n_max - 1 - info.tLast < n_max := by dsimp only [info, gm]; omega
  have hg_del : n_max - 1 - info.tDel < n_max := by dsimp only [info, gm]; omega
  refine validProg_bind (validProg_readQuot hw hg_last) ?_
  refine validProg_bind (validProg_writeQuot hw hU.le hg_del) ?_
  refine validProg_bind (validProg_readVal hw hg_last) ?_
  refine validProg_bind (validProg_writeVal hw hV hg_del) ?_
  exact (validProg_gmRemoveTailWrite (info := info) hw (hnU.trans_lt hU) hb_pos hb
    hptr_last hown_del).of_le hfr

theorem validProg_gmUnlinkTopSlab {U V w n_max h_space : ℕ} {d : ℕ × ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hb_pos : 0 < bucketBits n_max)
    (hslab : SlabBijection n_max (gmAt d.1 U V w n_max h_space s.mem)
      (fun b' => gmAt d.1 U V w n_max h_space s.mem (gmQIdx b'))
      (gmAt d.1 U V w n_max h_space s.mem 0))
    (hb : d.2 < numBuckets n_max)
    (hq_pos : 1 ≤ gmAt d.1 U V w n_max h_space s.mem (gmQIdx d.2)) :
    ValidProg w (dictFrontier U V w n_max h_space d.1) s
      (gmUnlinkTopSlabProg U V w n_max h_space d) := by
  obtain ⟨hq_idx_lt, htop_idx_lt, hbel_idx_lt, -⟩ :=
    gmUnlinkTopSlab_bounds (V := V) (h_space := h_space) ⟨hslab, hb, hq_pos, hb_pos⟩
  simp only [gmUnlinkTopSlabProg, gmUnlinkTopSlabGenProg, readGMGenProg_mk, writeGMGenProg_mk,
    p_gmSlabMetaBase_mk]
  valid_prog

theorem validProg_gmRelinkMovedSlab {U V w n_max h_space : ℕ} {d : (ℕ × ℕ) × ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hb_pos : 0 < bucketBits n_max)
    (hpre : GmMovedSlabInv U V w n_max h_space (dictArgBase d) (dictArgIdx d) d.2 s) :
    ValidProg w (dictFrontier U V w n_max h_space (dictArgBase d)) s
      (gmRelinkMovedSlabProg U V w n_max h_space d) := by
  obtain ⟨hownB_last_lt, hownS_last_lt, hq_last_lt, hdir_lt, -, htop_lt⟩ :=
    gmRelinkMovedSlab_bounds hb_pos hpre
  simp only [gmRelinkMovedSlabProg, gmRelinkMovedSlabGenProg, readGMGenProg_mk, writeGMGenProg_mk,
    succinct_param_simps]
  valid_prog

theorem validProg_gmLinkMovedNeighbors {U V w n_max h_space : ℕ} {d : (ℕ × ℕ) × ℕ}
    {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hb_pos : 0 < bucketBits n_max)
    (hpre : GmMovedSlabInv U V w n_max h_space (dictArgBase d) (dictArgIdx d) d.2 s) :
    ValidProg w (dictFrontier U V w n_max h_space (dictArgBase d)) s
      (gmLinkMovedNeighborsProg U V w n_max h_space d) := by
  obtain ⟨hownB_last_lt, hownS_last_lt, hbel_last_lt, habv_last_lt, hq_last_lt, habv_bel_lt, -,
      hbel_abv_lt, hownB_del_lt, hownS_del_lt, hbel_del_lt, habv_del_lt⟩ :=
    gmLinkMovedNeighbors_bounds hb_pos hpre
  simp only [gmLinkMovedNeighborsProg, gmLinkMovedNeighborsGenProg, readGMGenProg_mk,
    writeGMGenProg_mk, p_gmSlabMetaBase_mk]
  valid_prog

theorem validProg_gmCompactSlab {U V w n_max h_space : ℕ} {d : ℕ × ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hb_pos : 0 < bucketBits n_max)
    (hpre : GmCompactSlabInv U V w n_max h_space d.1 d.2 s) :
    ValidProg w (dictFrontier U V w n_max h_space d.1) s
      (gmCompactSlabProg U V w n_max h_space d) := by
  have h0_lt : 0 < globalMetaLen n_max := by wram_omega
  simp only [gmCompactSlabProg, gmCompactSlabGenProg, readGMGenProg_mk,
    gmRelinkMovedSlabGenProg_mk, gmLinkMovedNeighborsGenProg_mk, writeGMGenProg_mk]
  valid_prog with [clientState_readGMProg, clientResult_readGMProg]
  · exact validProg_gmRelinkMovedSlab (d := (d, _)) hw hnU hU hb_pos (hpre.2.2.2 ‹_›)
  · exact validProg_gmLinkMovedNeighbors (d := (d, _)) hw hnU hU hb_pos
      (gmMovedSlabInv_after_relink hw hb_pos (hpre.2.2.2 ‹_›))

theorem validProg_gmPopSlab {U V w n_max h_space : ℕ} {d : ℕ × ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hb_pos : 0 < bucketBits n_max)
    (hslab : SlabBijection n_max (gmAt d.1 U V w n_max h_space s.mem)
      (fun b' => gmAt d.1 U V w n_max h_space s.mem (gmQIdx b'))
      (gmAt d.1 U V w n_max h_space s.mem 0))
    (hb : d.2 < numBuckets n_max)
    (hq_pos : 1 ≤ gmAt d.1 U V w n_max h_space s.mem (gmQIdx d.2)) :
    ValidProg w (dictFrontier U V w n_max h_space d.1) s
      (gmPopSlabProg U V w n_max h_space d) := by
  simp only [gmPopSlabProg, gmPopSlabGenProg, gmUnlinkTopSlabGenProg_mk, gmCompactSlabGenProg_mk]
  refine validProg_bind (validProg_gmUnlinkTopSlab hw hnU hU hb_pos hslab hb hq_pos) ?_
  exact validProg_gmCompactSlab
    (d := (d.1,
      (Memory.spec 0).clientResult s (gmUnlinkTopSlabProg U V w n_max h_space (d.1, d.2))))
    hw hnU hU hb_pos (gmCompactSlabInv_of_slabBijection hw hb_pos hb s hslab hq_pos)

/-! ## Section 3: Slab promotion, demotion, and amortized slot operations -/

theorem validProg_promoteStep {U V w n_max h_space : ℕ} {x : (ℕ × ℕ) × ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hV : V ≤ 2 ^ w)
    (hb_pos : 0 < bucketBits n_max)
    (hpre : PromoteStepInv U V w n_max h_space (dictArgBase x) (dictArgIdx x) x.2 s) :
    ValidProg w (dictFrontier U V w n_max h_space (dictArgBase x)) s
      (promoteStepProg U V w n_max h_space x) := by
  obtain ⟨-, -, hptr_u_lt, hptr_top_lt, h0_lt, -, -, hgu_lt, hgtop_lt, hgslab_lt, htail2,
      hr2_pos, -⟩ := promoteStep_bounds hw ⟨hpre, hb_pos⟩
  have hhb := hpre.1
  simp only [promoteStepProg, promoteStepGenProg, succinct_param_simps, readGMGenProg_mk,
    readQuotGenProg_mk, readValGenProg_mk, writeQuotGenProg_mk, writeValGenProg_mk,
    removeLastTailItemGenProg_mk]
  valid_prog [validProg_removeLastTailItem]
  · exact htail2
  · exact hr2_pos

theorem validProg_promoteLoop {U V w n_max h_space : ℕ} {d : ((ℕ × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hV : V ≤ 2 ^ w)
    (hb_pos : 0 < bucketBits n_max)
    (hsafe : iterationSafe (promoteStepProg U V w n_max h_space)
      (fun w' x s' =>
        PromoteStepPre U V w n_max h_space w' (dictArgBase x) (dictArgIdx x) x.2 s')
      w (loopEnv d) d.2 (loopInit d) s) :
    ValidProg w (dictFrontier U V w n_max h_space (bucketCallBase d)) s
      (promoteLoopProg U V w n_max h_space d) := by
  unfold promoteLoopProg
  exact validProg_iterate d.2 d.1.2 s
    (fun a' s' h => validProg_promoteStep (x := (d.1.1, a')) hw hnU hU hV hb_pos h.2.1) hsafe

theorem validProg_promoteSlab {U V w n_max h_space : ℕ} {d : ℕ × ℕ} {s : Memory.State}
    (hb_pos : 0 < bucketBits n_max)
    (hdenv : DictEnvGen w (mkDictParams U V w n_max h_space) d.1)
    (hpre : PromoteSlabInv U V w n_max h_space d.1 d.2 s) :
    ValidProg w (dictFrontier U V w n_max h_space d.1) s
      (promoteSlabProg U V w n_max h_space d) := by
  obtain ⟨hw, hnU, hU, hV⟩ := dictEnvGen_mk_bounds hdenv
  obtain ⟨hloopK, _, hsafe⟩ :=
    iterate_promoteStepProg_spec (w := w) hw hb_pos (slabSize n_max) 0 s
      (by omega) (promoteLoopInv_zero hpre)
  rw [Nat.zero_add] at hloopK
  let s₁ := (Memory.spec 0).clientState s
    (promoteLoopProg U V w n_max h_space ((d, 0), slabSize n_max))
  have hp_lt1 : gmAt d.1 U V w n_max h_space s₁.mem 0 < maxFullSlabs n_max := by
    have := hloopK.tot_le
    dsimp only [s₁, promoteLoopProg] at this ⊢
    rw [Prod.mk.eta] at this
    exact nslabs_lt_maxFullSlabs_of_mul_le hb_pos (by rw [Nat.add_one_mul]; omega)
  simp only [promoteSlabProg, promoteSlabGenProg, succinct_param_simps, promoteLoopGenProg_mk]
  exact validProg_bind
    (validProg_promoteLoop (d := ((d, 0), slabSize n_max)) hw hnU hU hV hb_pos (hsafe hdenv))
    ((validProg_gmPushSlab hw (hnU.trans_lt hU) hb_pos hloopK.b_lt hloopK.slab_bij hp_lt1
      ).of_le (gmFrontier_dict_eq ..).le)

theorem validProg_demoteStep {U V w n_max h_space : ℕ} {x : (ℕ × ℕ) × ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hV : V ≤ 2 ^ w)
    (hb_pos : 0 < bucketBits n_max)
    (hpre : DemoteStepInv U V w n_max h_space (dictArgBase x) (dictArgIdx x) x.2 s) :
    ValidProg w (dictFrontier U V w n_max h_space (dictArgBase x)) s
      (demoteStepProg U V w n_max h_space x) := by
  obtain ⟨-, htop_idx_lt, h0_idx_lt, -, hg_del_lt, hg_last_lt, ⟨htail, hb, hr_cap, -⟩, -,
      hg_tail_lt, -⟩ := demoteStep_bounds hw ⟨hpre, hb_pos⟩
  simp only [demoteStepProg, demoteStepGenProg, succinct_param_simps, readGMGenProg_mk,
    readQuotGenProg_mk, readValGenProg_mk, writeQuotGenProg_mk, writeValGenProg_mk,
    appendTailItemGenProg_mk]
  valid_prog [validProg_appendTailItem]

theorem validProg_demoteLoop {U V w n_max h_space : ℕ} {d : ((ℕ × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hV : V ≤ 2 ^ w)
    (hb_pos : 0 < bucketBits n_max)
    (hsafe : iterationSafe (demoteStepProg U V w n_max h_space)
      (fun w' x s' =>
        DemoteStepPre U V w n_max h_space w' (dictArgBase x) (dictArgIdx x) x.2 s')
      w (loopEnv d) d.2 (loopInit d) s) :
    ValidProg w (dictFrontier U V w n_max h_space (bucketCallBase d)) s
      (demoteLoopProg U V w n_max h_space d) := by
  unfold demoteLoopProg
  exact validProg_iterate d.2 d.1.2 s
    (fun a' s' h => validProg_demoteStep (x := (d.1.1, a')) hw hnU hU hV hb_pos h.2.1) hsafe

theorem validProg_demoteSlab {U V w n_max h_space : ℕ} {d : ℕ × ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hV : V ≤ 2 ^ w)
    (hb_pos : 0 < bucketBits n_max)
    (hdenv : DictEnvGen w (mkDictParams U V w n_max h_space) d.1)
    (hpre : DemoteSlabInv U V w n_max h_space d.1 d.2 s) :
    ValidProg w (dictFrontier U V w n_max h_space d.1) s
      (demoteSlabProg U V w n_max h_space d) := by
  obtain ⟨hloopK, _, hsafe⟩ :=
    iterate_demoteStepProg_spec (w := w) hw hb_pos (slabSize n_max) 0 s
      (by omega) (demoteLoopInv_zero hpre)
  rw [Nat.zero_add] at hloopK
  simp only [demoteSlabProg, demoteSlabGenProg, p_slabSize_mk, demoteLoopGenProg_mk,
    gmPopSlabGenProg_mk]
  exact validProg_bind
    (validProg_demoteLoop (d := ((d, 0), slabSize n_max)) hw hnU hU hV hb_pos (hsafe hdenv))
    (validProg_gmPopSlab (d := d) hw hnU hU hb_pos hloopK.slab_bij hloopK.b_lt hloopK.qb_pos)

theorem validProg_pushBackTailWrite {U V w n_max h_space : ℕ}
    {d : ((ℕ × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hV : V ≤ 2 ^ w)
    (hb_pos : 0 < bucketBits n_max)
    (hinv : SlotStoreInv n_max (gmAt (bucketCallBase d) U V w n_max h_space s.mem))
    (hb : bucketCallBucket d < numBuckets n_max)
    (htot : totalSlots n_max (gmAt (bucketCallBase d) U V w n_max h_space s.mem) < n_max) :
    ValidProg w (dictFrontier U V w n_max h_space (bucketCallBase d)) s
      (pushBackTailWriteProg U V w n_max h_space d) := by
  have htail₀ := hinv.multi_tail hb_pos
  have hr_lt := (hinv.multi_r_bounds hb_pos d.1.1.2 hb).1
  have hres_app := (appendTailItemProg_effect (U := U) (V := V) (h_space := h_space)
    hw hb_pos hb s htail₀ hr_lt).1
  have hg_new_lt : (n_max - 1) - gmAt d.1.1.1 U V w n_max h_space s.mem 1 < n_max := by omega
  have hr_idx_lt : 4 + 3 * d.1.1.2 + 1 < globalMetaLen n_max := gmRIdx_lt hb_pos hb
  simp only [pushBackTailWriteProg, pushBackTailWriteGenProg, p_nMaxSubOne_mk,
    appendTailItemGenProg_mk, writeQuotGenProg_mk, writeValGenProg_mk, readGMGenProg_mk]
  valid_prog [validProg_appendTailItem] with [hres_app]

theorem validProg_pushBackSlot {U V w n_max h_space : ℕ}
    {d : ((ℕ × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hV : V ≤ 2 ^ w)
    (hpre : PushBackSlotPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space (bucketCallBase d)) s
      (pushBackSlotProg U V w n_max h_space d) := by
  rcases d with ⟨⟨⟨base', b'⟩, q_val⟩, v_val⟩
  rcases hpre with ⟨hdenv, hinv, hb, htot, hq_lt, hv_lt⟩
  simp only [pushBackSlotProg, pushBackSlotGenProg, ite_bucketBits_mk, p_twoSlabSize_mk,
    readGMGenProg_mk, writeQuotGenProg_mk, writeValGenProg_mk, writeGMGenProg_mk,
    pushBackTailWriteGenProg_mk, promoteSlabGenProg_mk]
  split_ifs with hb0
  · have h0_lt : 0 < globalMetaLen n_max := by wram_omega
    have hc_lt : gmAt base' U V w n_max h_space s.mem 0 < n_max := by
      simpa [totalSlots, hb0] using htot
    valid_prog with [clientState_readGMProg, clientResult_readGMProg]
  · have hb_pos : 0 < bucketBits n_max := Nat.pos_of_ne_zero hb0
    have htot0_lt : gmAt base' U V w n_max h_space s.mem 0 * slabSize n_max +
        gmAt base' U V w n_max h_space s.mem 1 < n_max := by
      simpa [totalSlots, hb0] using htot
    let s₁ := (Memory.spec 0).clientState s
      (pushBackTailWriteProg U V w n_max h_space (((base', b'), q_val), v_val))
    obtain ⟨hres1, _, _, _, _, htail1, hslab1, htot1, _, hrb1, hother1, _⟩ :=
      pushBackTailWriteProg_effect (U := U) (V := V) (h_space := h_space)
        hw hb_pos s hinv hb htot hq_lt hv_lt
    refine validProg_bind
      (validProg_pushBackTailWrite (d := (((base', b'), q_val), v_val))
        hw hnU hU hV hb_pos hinv hb htot) ?_
    refine validProg_ite (fun hc => ?_) (fun _ => validProg_pure ())
    rw [hres1] at hc
    have htot1_le : gmAt base' U V w n_max h_space s₁.mem 0 * slabSize n_max +
        gmAt base' U V w n_max h_space s₁.mem 1 ≤ n_max := by
      dsimp only [s₁] at htot1 ⊢; omega
    have hpre_prom : PromoteSlabInv U V w n_max h_space base' b' s₁ :=
      promoteSlabInv_of_other_and_tail hb_pos hinv hb htail1 hslab1 (by rw [hrb1, hc])
        hother1 htot1_le
    exact validProg_promoteSlab (d := (base', b')) hb_pos hdenv hpre_prom

theorem validProg_popBackSlot {U V w n_max h_space : ℕ}
    {d : ℕ × ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hV : V ≤ 2 ^ w)
    (hpre : PopBackSlotPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space d.1) s
      (popBackSlotProg U V w n_max h_space d) := by
  rcases d with ⟨base', b'⟩
  rcases hpre with ⟨hdenv, hinv, hb, hbc⟩
  simp only [popBackSlotProg, popBackSlotGenProg, ite_bucketBits_mk, readGMGenProg_mk,
    writeGMGenProg_mk, removeLastTailItemGenProg_mk, demoteSlabGenProg_mk]
  split_ifs with hb0
  · have h0_lt : 0 < globalMetaLen n_max := by wram_omega
    valid_prog
  · have hb_pos : 0 < bucketBits n_max := Nat.pos_of_ne_zero hb0
    have hr0_pos := pos_gmRIdx_of_pos_bCount hb_pos hinv hb hbc
    obtain ⟨hdemote, _⟩ :=
      popBackTailRemove_effect (U := U) (V := V) (h_space := h_space) hw hb_pos s hinv hb hbc
    have hr_idx_lt : 4 + 3 * b' + 1 < globalMetaLen n_max := gmRIdx_lt hb_pos hb
    have hq_idx_lt : 4 + 3 * b' < globalMetaLen n_max := gmQIdx_lt hb_pos hb
    refine validProg_bind
      (validProg_removeLastTailItem (d := (base', b')) hw hnU hU hV hb_pos
        (hinv.multi_tail hb_pos) hb hr0_pos) ?_
    generalize
      (Memory.spec 0).clientState s (removeLastTailItemProg U V w n_max h_space (base', b')) = s₁
      at hdemote ⊢
    valid_prog with [clientState_readGMProg,
      clientResult_readGMProg s₁ hr_idx_lt, clientResult_readGMProg s₁ hq_idx_lt]
    exact validProg_demoteSlab (d := (base', b')) hw hnU hU hV hb_pos hdenv (hdemote ‹_› ‹_›)

/-! ## Section 4: Micro-Chain Accessors, Prepend/Unlink, and Search Loops -/

-- Specialize parameter projections through their named equations rather than reducing the
-- packed layout when comparing programs and intermediate states.
attribute [local irreducible] mkDictParams

theorem validProg_readLMHead {U V w n_max h_space base b m : ℕ}
    (hw : 0 < w) {s : Memory.State}
    (hb : b < numBuckets n_max) (hm : m < numMicroPerBucket n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (readLMHeadProg U V w n_max h_space ((base, b), m)) := by
  simp only [readLMHeadProg, readLMHeadGenProg, p_numMicro_mk, readLMGenProg_mk]
  exact validProg_readLM hw (by decide) (lmHeadIdx_lt hb hm)

theorem validProg_writeLMHead {U V w n_max h_space base b m v : ℕ}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) {s : Memory.State}
    (hb : b < numBuckets n_max) (hm : m < numMicroPerBucket n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (writeLMHeadProg U V w n_max h_space (((base, b), m), v)) := by
  simp only [writeLMHeadProg, writeLMHeadGenProg, p_numMicro_mk, writeLMGenProg_mk]
  exact validProg_writeLM hw hnU hU (by decide) (lmHeadIdx_lt hb hm)

theorem validProg_readLMMod4 {U V w n_max h_space c_base base b j : ℕ}
    (hw : 0 < w) (hc : c_base + 3 < 9) {s : Memory.State}
    (hb : b < numBuckets n_max) (hj : j < effBucketCap n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (readLMMod4Prog U V w n_max h_space c_base hc ((base, b), j)) := by
  simp only [readLMMod4Prog, readLMMod4GenProg, lmReadBase, lmReadBucket, lmReadIdx,
    p_numMicro_mk, readLMGenProg_mk, pure_bind]
  split_ifs <;> exact validProg_readLM hw (by omega) (lmSlotIdx_lt hb hj)

theorem validProg_writeLMMod4 {U V w n_max h_space c_base base b j v : ℕ}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hc : c_base + 3 < 9)
    {s : Memory.State}
    (hb : b < numBuckets n_max) (hj : j < effBucketCap n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (writeLMMod4Prog U V w n_max h_space c_base hc (((base, b), j), v)) := by
  simp only [writeLMMod4Prog, writeLMMod4GenProg, lmWriteBase, lmWriteBucket, lmWriteIdx,
    lmWriteVal, p_numMicro_mk, writeLMGenProg_mk, pure_bind]
  split_ifs <;> exact validProg_writeLM hw hnU hU (by omega) (lmSlotIdx_lt hb hj)

theorem validProg_readLMPrev {U V w n_max h_space base b j : ℕ}
    (hw : 0 < w) {s : Memory.State}
    (hb : b < numBuckets n_max) (hj : j < effBucketCap n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (readLMPrevProg U V w n_max h_space ((base, b), j)) :=
  validProg_readLMMod4 hw (by decide) hb hj

theorem validProg_writeLMPrev {U V w n_max h_space base b j v : ℕ}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) {s : Memory.State}
    (hb : b < numBuckets n_max) (hj : j < effBucketCap n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (writeLMPrevProg U V w n_max h_space (((base, b), j), v)) :=
  validProg_writeLMMod4 hw hnU hU (by decide) hb hj

theorem validProg_readLMNext {U V w n_max h_space base b j : ℕ}
    (hw : 0 < w) {s : Memory.State}
    (hb : b < numBuckets n_max) (hj : j < effBucketCap n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (readLMNextProg U V w n_max h_space ((base, b), j)) :=
  validProg_readLMMod4 hw (by decide) hb hj

theorem validProg_writeLMNext {U V w n_max h_space base b j v : ℕ}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) {s : Memory.State}
    (hb : b < numBuckets n_max) (hj : j < effBucketCap n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (writeLMNextProg U V w n_max h_space (((base, b), j), v)) :=
  validProg_writeLMMod4 hw hnU hU (by decide) hb hj

theorem validProg_lmPrepend {U V w n_max h_space : ℕ}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w)
    {d : ((ℕ × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hpre : LMPrependPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space (bucketCallBase d)) s
      (lmPrependProg U V w n_max h_space d) := by
  rcases d with ⟨⟨⟨base, b⟩, m⟩, j⟩
  rcases hpre with ⟨_, hb, hm, hj, _, hold⟩
  dsimp only [lmEntryBase, lmEntryBucket, lmEntryIdx] at hb hm hj hold
  simp only [lmPrependProg, lmPrependGenProg, lmWriteLoc, lmWriteVal, lmWriteHeadArg,
    readLMHeadGenProg_mk, writeLMPrevGenProg_mk, writeLMNextGenProg_mk, writeLMHeadGenProg_mk,
    pure_bind]
  valid_prog [validProg_readLMHead, validProg_writeLMPrev, validProg_writeLMNext,
    validProg_writeLMHead] with [clientState_readLMHeadProg, clientResult_readLMHeadProg]
  omega

theorem validProg_lmUnlink {U V w n_max h_space : ℕ}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w)
    {d : ((ℕ × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hpre : LMUnlinkPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space (bucketCallBase d)) s
      (lmUnlinkProg U V w n_max h_space d) := by
  rcases d with ⟨⟨⟨base, b⟩, m⟩, j⟩
  rcases hpre with ⟨_, hb, hm, hj, hp, hn⟩
  dsimp only [lmEntryBase, lmEntryBucket, lmEntryIdx] at hb hm hj hp hn
  simp only [lmUnlinkProg, lmUnlinkGenProg, lmWriteLoc, lmWriteVal, lmWriteHeadArg,
    readLMPrevGenProg_mk, readLMNextGenProg_mk, writeLMNextGenProg_mk, writeLMHeadGenProg_mk,
    writeLMPrevGenProg_mk, pure_bind]
  valid_prog [validProg_readLMPrev, validProg_readLMNext, validProg_writeLMNext,
    validProg_writeLMHead, validProg_writeLMPrev]
    with [clientState_readLMPrevProg, clientResult_readLMPrevProg,
      clientState_readLMNextProg, clientResult_readLMNextProg]
  all_goals omega

theorem validProg_microStep {U V w n_max h_space : ℕ}
    (hw : 0 < w) {x : (((ℕ × ℕ) × ℕ) × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ)} {s : Memory.State}
    (hpre : MicroStepPre U V w n_max h_space w x s) :
    ValidProg w (dictFrontier U V w n_max h_space (nestedCallBase x)) s
      (microStepProg U V w n_max h_space x) := by
  rcases hpre with ⟨_, hb, _, hj_cap, hj_bc, hinv⟩
  dsimp only [microStepBase, microStepBucket, microStepPtr] at hb hj_cap hj_bc hinv
  have hphys_lt := (slotOf_lt_and_injective hinv).1 x.1.1.1.2 hb (x.2.1.1.1 - 1) hj_bc
  simp only [microStepProg, microStepGenProg, microLoopCtxParams, microStepGenLoc,
    microStepGenBase, microStepGenQuot, microStepQuery, microStepPtr, microStepMatchIdx,
    microStepPhys, readLMNextGenProg_mk, resolveIndexedSlotGenProg_mk, readQuotGenProg_mk,
    pure_bind]
  valid_prog [validProg_readLMNext]
    with [clientState_readLMNextProg, clientState_resolveIndexedSlotProg,
      clientResult_resolveIndexedSlotProg]
  exact validProg_resolveIndexedSlot (d := (x.1.1.1, x.2.1.1.1 - 1)) hw hinv hb hj_bc hj_cap

theorem validProg_microLoop {U V w n_max h_space : ℕ}
    (hw : 0 < w) {x : (((ℕ × ℕ) × ℕ) × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ)} {s : Memory.State}
    (hsafe : whileSafe microLoopGuard (microStepProg U V w n_max h_space)
      (MicroStepPre U V w n_max h_space) w x.1 (effBucketCap n_max) x.2 s) :
    ValidProg w (dictFrontier U V w n_max h_space (nestedCallBase x)) s
      (microLoopProg U V w n_max h_space x) := by
  simp only [microLoopProg, microLoopGenProg, microLoopCtxParams, microStepQuery, microStepTag,
    p_nMax_mk, boundedWhile_microStepGenProg_mk]
  exact validProg_boundedWhile (effBucketCap n_max) x.2 s
    (fun a' s' h => validProg_microStep (x := (x.1, a')) hw h) hsafe

theorem validProg_searchMicroChain {U V w n_max h_space : ℕ}
    (hw : 0 < w) {d : ((ℕ × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hpre : SearchMicroChainPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space (bucketCallBase d)) s
      (searchMicroChainProg U V w n_max h_space d) := by
  rcases hpre with ⟨henv, hb, hm, hinv, L, hchain, hc_lt⟩
  simp only [searchMicroChainProg, searchMicroChainGenProg, lmWriteLoc, lmWriteVal,
    lmWriteHeadArg, readLMHeadGenProg_mk, microLoopGenProg_mk, pure_bind]
  refine validProg_bind (validProg_readLMHead hw hb hm) ?_
  rw [clientState_readLMHeadProg, clientResult_readLMHeadProg s hb hm]
  exact validProg_microLoop
    (x := ((d.1, 0),
      (((lmHead n_max (lmAt d.1.1.1 U V w n_max h_space s.mem) d.1.1.2 d.2, 0), 0), 0)))
    hw (searchMicroChainProg_spec henv hb hm hinv hchain hc_lt).2.2.1

theorem validProg_ovfStep {U V w n_max h_space : ℕ}
    (hw : 0 < w) (_hb_pos : 0 < bucketBits n_max)
    {x : ((ℕ × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)} {s : Memory.State}
    (hpre : OvfStepPre U V w n_max h_space w x s) :
    ValidProg w (dictFrontier U V w n_max h_space (bucketCallBase x)) s
      (ovfStepProg U V w n_max h_space x) := by
  rcases hpre with ⟨henv, hb, hj_bc, hinv, hp, hb_pos⟩
  simp only [ovfStepProg, ovfStepGenProg, ovfGenParams, ovfStepGenBase, ovfStepGenBucket,
    ovfStepGenQuot, succinct_param_simps, readQuotGenProg_mk, pure_bind]
  refine validProg_bind
    ((validProg_gmResolveOvfStep hw hb_pos hb hj_bc hinv hp).of_le
      (gmFrontier_dict_eq ..).le) ?_
  rw [clientState_gmResolveOvfStepProg,
    (clientResult_gmResolveOvfStepProg s hb_pos hb hj_bc hinv hp).1, gmSliceAt_dict_eq]
  have hphys_lt := (slotOf_lt_and_injective hinv).1 x.1.1.2 hb x.2.1.1.1.1 hj_bc
  valid_prog

theorem validProg_ovfLoop {U V w n_max h_space : ℕ}
    (hw : 0 < w) (hb_pos : 0 < bucketBits n_max)
    {d : (((ℕ × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) × ℕ} {s : Memory.State}
    (hsafe : iterationSafe (ovfStepProg U V w n_max h_space)
      (OvfStepPre U V w n_max h_space) w (loopEnv d) d.2 (loopInit d) s) :
    ValidProg w (dictFrontier U V w n_max h_space (nestedCallBase d)) s
      (ovfLoopProg U V w n_max h_space d) := by
  unfold ovfLoopProg
  exact validProg_iterate d.2 d.1.2 s
    (fun a' s' h => validProg_ovfStep (x := (d.1.1, a')) hw hb_pos h) hsafe

theorem validProg_searchOverflow {U V w n_max h_space : ℕ}
    (hw : 0 < w) {d : (ℕ × ℕ) × ℕ} {s : Memory.State}
    (hpre : SearchOverflowPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space (dictArgBase d)) s
      (searchOverflowProg U V w n_max h_space d) := by
  rcases hpre with ⟨henv, hb, hinv⟩
  by_cases hb0 : bucketBits n_max = 0 <;>
    simp only [searchOverflowProg, searchOverflowGenProg, succinct_param_simps, hb0, ↓reduceIte,
      ovfSearchBase, ovfSearchBucket, ovfLoopGenProg_mk, pure_bind]
  · exact validProg_pure _
  · have hb_pos : 0 < bucketBits n_max := Nat.pos_of_ne_zero hb0
    refine validProg_bind
      ((validProg_gmInitOvfSearch hw hb_pos hb hinv).of_le (gmFrontier_dict_eq ..).le) ?_
    rw [clientState_gmInitOvfSearchProg]
    exact validProg_bind
      (validProg_ovfLoop
        (d := ((d, ((((min n_max (effBucketCap n_max),
          ((Memory.spec 0).clientResult s
            (gmInitOvfSearchProg ((mkGmParams w n_max (offGM U V w n_max h_space), d.1.1),
              d.1.2))).1), 0), 0), 0)),
          ((Memory.spec 0).clientResult s
            (gmInitOvfSearchProg ((mkGmParams w n_max (offGM U V w n_max h_space), d.1.1),
              d.1.2))).2))
        hw hb_pos ((searchOverflowProg_spec henv hb hinv).2.2.1 hb_pos))
      (validProg_pure _)

theorem validProg_searchBucket {U V w n_max h_space : ℕ}
    {d : ((ℕ × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hpre : SearchMicroChainPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space (bucketCallBase d)) s
      (searchBucketProg U V w n_max h_space d) := by
  have hw := (dictEnvGen_mk_bounds hpre.env).1
  obtain ⟨L, hchain, hc_lt⟩ := hpre.chain_exists
  simp only [searchBucketProg, searchBucketGenProg, searchBucketGenQuery,
    searchMicroChainGenProg_mk, searchOverflowGenProg_mk, pure_bind]
  refine validProg_bind (validProg_searchMicroChain hw hpre) ?_
  rw [(searchMicroChainProg_spec hpre.env hpre.bucket_lt hpre.micro_lt
    hpre.slotStoreInv hchain hc_lt).1]
  exact validProg_ite (fun _ => validProg_pure _)
    (fun _ => validProg_searchOverflow (d := d.1) hw ⟨hpre.env, hpre.bucket_lt, hpre.slotStoreInv⟩)

private theorem searchBucket_found_slot_lt {U V w n_max h_space : ℕ}
    {d : ((ℕ × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hpre : SearchMicroChainPre U V w n_max h_space w d s)
    (hf1 : ((Memory.spec 0).clientResult s (searchBucketProg U V w n_max h_space d)).1.1 = 1) :
    ((Memory.spec 0).clientResult s (searchBucketProg U V w n_max h_space d)).2 < n_max := by
  obtain ⟨L, hchain, hc_lt⟩ := hpre.chain_exists
  have hspec := (searchBucketProg_spec hpre.env hpre.bucket_lt hpre.micro_lt
    hpre.slotStoreInv hchain hc_lt).2.2
  dsimp only [ovfQueryBase, ovfQueryBucket, ovfQueryQuot, ovfSearchFound,
    ovfSearchIdx] at hspec
  split_ifs at hspec with hex
  · rw [hspec.2.2.2.2]
    exact (slotOf_lt_and_injective hpre.slotStoreInv).1 d.1.1.2 hpre.bucket_lt _ hspec.2.1
  · omega

theorem validProg_queryBody {U V w n_max h_space : ℕ}
    (hw : 0 < w) {d : ((ℕ × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hpre : SearchMicroChainPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space (bucketCallBase d)) s
      (queryBodyProg U V w n_max h_space d) := by
  obtain ⟨L, hchain, hc_lt⟩ := hpre.chain_exists
  simp only [queryBodyProg, queryBodyGenProg, searchBucketGenProg_mk, readValGenProg_mk, pure_bind]
  refine validProg_bind (validProg_searchBucket hpre) ?_
  rw [(searchBucketProg_spec hpre.env hpre.bucket_lt hpre.micro_lt
    hpre.slotStoreInv hchain hc_lt).1]
  exact validProg_ite
    (fun hf1 => validProg_bind (validProg_readVal hw (searchBucket_found_slot_lt hpre hf1))
      (validProg_pure _))
    (fun _ => validProg_pure _)

/-! ## Section 5: Chain Prepend/Unlink, Insert, and Delete Operations -/

theorem validProg_prependIfIndexed {U V w n_max h_space : ℕ}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w)
    {d : ((ℕ × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hpre : PrependIfIndexedPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space (bucketCallBase d)) s
      (prependIfIndexedProg U V w n_max h_space d) := by
  rcases hpre with ⟨hdenv, hb, hm, hold⟩
  simp only [prependIfIndexedProg, prependIfIndexedGenProg, p_minCap_mk, lmPrependGenProg_mk,
    pure_bind]
  exact validProg_ite
    (fun hj_min => validProg_lmPrepend (d := d) hw hnU hU ⟨hdenv, hb, hm, by omega, by omega, hold⟩)
    (fun _ => validProg_pure ())

theorem validProg_unlinkIfIndexed {U V w n_max h_space : ℕ}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w)
    {d : ((ℕ × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hpre : UnlinkIfIndexedPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space (bucketCallBase d)) s
      (unlinkIfIndexedProg U V w n_max h_space d) := by
  rcases hpre with ⟨hdenv, hb, hm, hbound⟩
  simp only [unlinkIfIndexedProg, unlinkIfIndexedGenProg, p_minCap_mk, lmUnlinkGenProg_mk,
    pure_bind]
  refine validProg_ite (fun hj_min => ?_) (fun _ => validProg_pure ())
  have hj_cap : d.2 < effBucketCap n_max := by omega
  rcases hbound hj_cap with ⟨hp, hn⟩
  exact validProg_lmUnlink (d := d) hw hnU hU ⟨hdenv, hb, hm, hj_cap, hp, hn⟩

theorem validProg_readTotalSlots {U V w n_max h_space : ℕ}
    (hw : 0 < w) {base : ℕ} {s : Memory.State} :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (readTotalSlotsProg U V w n_max h_space base) := by
  simp only [readTotalSlotsProg, readTotalSlotsGenProg, ite_bucketBits_mk, readGMGenProg_mk,
    p_slabSize_mk, pure_bind]
  have h0_lt : 0 < globalMetaLen n_max := by wram_omega
  have h1_lt : 1 < globalMetaLen n_max := by wram_omega
  split_ifs <;> valid_prog

theorem validProg_copyLastPayload {U V w n_max h_space : ℕ}
    (hw : 0 < w) (hU : U < 2 ^ w) (hV : V ≤ 2 ^ w)
    {d : (ℕ × ℕ) × ℕ} {s : Memory.State}
    (hpre : CopyLastPayloadPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space (dictArgBase d)) s
      (copyLastPayloadProg U V w n_max h_space d) := by
  rcases hpre with ⟨_, hinv, hb, hbc, hdst⟩
  have hsrc : slotOf n_max (gmAt (dictArgBase d) U V w n_max h_space s.mem) (dictArgIdx d)
      (bCount n_max (gmAt (dictArgBase d) U V w n_max h_space s.mem) (dictArgIdx d) - 1) <
        n_max :=
    (slotOf_lt_and_injective hinv).1 (dictArgIdx d) hb _ (by omega)
  simp only [copyLastPayloadProg, copyLastPayloadGenProg, succinct_param_simps,
    readQuotGenProg_mk, readValGenProg_mk, writeQuotGenProg_mk, writeValGenProg_mk]
  refine validProg_bind
    ((validProg_gmLastSlotOf hw hinv hb).of_le (gmFrontier_dict_eq ..).le) ?_
  rw [clientState_gmLastSlotOfProg, clientResult_gmLastSlotOfProg s hinv hb hbc, gmSliceAt_dict_eq]
  valid_prog with [clientState_readQuotProg, clientState_readValProg]

theorem validProg_insertNew {U V w n_max h_space : ℕ}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hV : V ≤ 2 ^ w)
    {d : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hpre : InsertNewPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space (nestedCallBase d)) s
      (insertNewProg U V w n_max h_space d) := by
  rcases hpre with ⟨hdenv, hb, hm, hq_lt, hv_lt, hinv, hold⟩
  simp only [insertNewProg, insertNewGenProg, readTotalSlotsGenProg_mk, succinct_param_simps,
    nestedCallBase, nestedCallBucket, nestedCallPair, pushBackSlotGenProg_mk,
    prependIfIndexedGenProg_mk, pure_bind]
  refine validProg_bind (validProg_readTotalSlots hw) ?_
  rw [clientState_readTotalSlotsProg, clientResult_readTotalSlotsProg]
  refine validProg_ite (fun htot => ?_) (fun _ => validProg_pure ())
  refine validProg_bind
    ((validProg_gmReadBucketCount hw hb).of_le (gmFrontier_dict_eq ..).le) ?_
  rw [clientState_gmReadBucketCountProg]
  refine validProg_bind
    (validProg_pushBackSlot (d := d.1) hw hnU hU hV ⟨hdenv, hinv, hb, htot, hq_lt, hv_lt⟩) ?_
  have eff := pushBackSlotProg_effect (U := U) (V := V) (w := w) (n_max := n_max)
    (h_space := h_space) (base := d.1.1.1.1) (b := d.1.1.1.2) (q_val := d.1.1.2)
    (v_val := d.1.2) hw s hinv hb htot hq_lt hv_lt
  exact validProg_prependIfIndexed
    (d := ((d.1.1.1, d.2), (Memory.spec 0).clientResult s
      (gmReadBucketCountProg ((mkGmParams w n_max (offGM U V w n_max h_space), d.1.1.1.1),
        d.1.1.1.2))))
    hw hnU hU ⟨hdenv, hb, hm, eff.2.2.1 ▸ hold⟩

theorem validProg_insertBody {U V w n_max h_space : ℕ}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hV : V ≤ 2 ^ w)
    {d : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hpre : InsertBodyPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space (nestedCallBase d)) s
      (insertBodyProg U V w n_max h_space d) := by
  rcases hpre with ⟨hsb_pre, hq_lt, hv_lt⟩
  obtain ⟨L, hchain, hc_lt⟩ := hsb_pre.chain_exists
  simp only [insertBodyProg, insertBodyGenProg, searchBucketGenProg_mk, writeValGenProg_mk,
    insertNewGenProg_mk, pure_bind]
  refine validProg_bind (validProg_searchBucket (d := (d.1.1, d.2)) hsb_pre) ?_
  rw [(searchBucketProg_spec hsb_pre.env hsb_pre.bucket_lt hsb_pre.micro_lt
    hsb_pre.slotStoreInv hchain hc_lt).1]
  exact validProg_ite
    (fun hf1 => validProg_writeVal hw hV (searchBucket_found_slot_lt hsb_pre hf1))
    (fun _ => validProg_insertNew (d := d) hw hnU hU hV
      ⟨hsb_pre.env, hsb_pre.bucket_lt, hsb_pre.micro_lt, hq_lt, hv_lt,
        hsb_pre.slotStoreInv, hchain.head_le_cap⟩)

theorem validProg_deletePrep {U V w n_max h_space : ℕ}
    (hw : 0 < w) {d : ((ℕ × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hpre : SearchMicroChainPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space (bucketCallBase d)) s
      (deletePrepProg U V w n_max h_space d) := by
  rcases d with ⟨⟨⟨base, b⟩, q_target⟩, m⟩
  rcases hpre with ⟨hdenv, hb, hm, hslot, L, hchain, hc_lt⟩
  simp only [deletePrepProg, deletePrepGenProg, searchBucketGenProg_mk, succinct_param_simps,
    bucketCallBase, bucketCallBucket, readQuotGenProg_mk, pure_bind]
  refine validProg_bind (validProg_searchBucket ⟨hdenv, hb, hm, hslot, L, hchain, hc_lt⟩) ?_
  rw [(searchBucketProg_spec hdenv hb hm hslot hchain hc_lt).1]
  refine validProg_ite (fun hf1 => ?_) (fun _ => validProg_pure _)
  have hbc := searchBucketProg_found_imp_pos_bCount ⟨hdenv, hb, hm, hslot, L, hchain, hc_lt⟩ hf1
  refine validProg_bind
    ((validProg_gmLastSlotOf hw hslot hb).of_le (gmFrontier_dict_eq ..).le) ?_
  rw [clientState_gmLastSlotOfProg, clientResult_gmLastSlotOfProg s hslot hb hbc, gmSliceAt_dict_eq]
  have hlast_lt : slotOf n_max (gmAt base U V w n_max h_space s.mem) b
      (bCount n_max (gmAt base U V w n_max h_space s.mem) b - 1) < n_max :=
    (slotOf_lt_and_injective hslot).1 b hb _ (Nat.sub_lt hbc Nat.one_pos)
  exact validProg_bind (validProg_readQuot hw hlast_lt) (validProg_pure _)

theorem validProg_deleteSwap {U V w n_max h_space : ℕ}
    {d : DeleteSwapArgs} {s : Memory.State}
    (hpre : DeleteSwapPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space d.base) s
      (deleteSwapProg U V w n_max h_space d) := by
  obtain ⟨hw, hnU, hU, hV⟩ := dictEnvGen_mk_bounds hpre.1
  obtain ⟨hu_pre, hc_pre, hp_pre⟩ := deleteSwapPre_steps hpre
  simp only [deleteSwapProg, deleteSwapGenProg, unlinkIfIndexedGenProg_mk,
    copyLastPayloadGenProg_mk, prependIfIndexedGenProg_mk]
  exact validProg_bind (validProg_unlinkIfIndexed hw hnU hU hu_pre) <|
    validProg_bind (validProg_copyLastPayload hw hU hV hc_pre) <|
      validProg_prependIfIndexed hw hnU hU hp_pre

theorem validProg_deleteFound {U V w n_max h_space : ℕ}
    {d : DeleteFoundArgs} {s : Memory.State}
    (hpre : DeleteFoundPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space d.base) s
      (deleteFoundProg U V w n_max h_space d) := by
  obtain ⟨hw, hnU, hU, hV⟩ := dictEnvGen_mk_bounds hpre.1
  obtain ⟨hu_pre, hgm_u, hpop_no, hswap_branch⟩ := deleteFoundPre_steps hpre
  have hb : d.bucket < numBuckets n_max := hpre.2.2.1
  simp only [deleteFoundProg, deleteFoundGenProg, unlinkIfIndexedGenProg_mk,
    succinct_param_simps, deleteSwapGenProg_mk, popBackSlotGenProg_mk, pure_bind]
  refine validProg_bind (validProg_unlinkIfIndexed hw hnU hU hu_pre) ?_
  refine validProg_bind
    ((validProg_gmReadBucketCount hw hb).of_le (gmFrontier_dict_eq ..).le) ?_
  rw [clientState_gmReadBucketCountProg, clientResult_gmReadBucketCountProg _ hb,
    gmSliceAt_dict_eq, hgm_u]
  exact validProg_ite
    (fun hc => validProg_bind (validProg_deleteSwap (hswap_branch hc).1)
      (validProg_popBackSlot hw hnU hU hV (hswap_branch hc).2))
    (fun _ => validProg_popBackSlot hw hnU hU hV hpop_no)

theorem validProg_deleteFinish {U V w n_max h_space : ℕ}
    {d : DeleteFinishArgs} {s : Memory.State}
    (hpre : DeleteFinishPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space d.base) s
      (deleteFinishProg U V w n_max h_space d) := by
  simp only [deleteFinishProg, deleteFinishGenProg, deleteFoundGenProg_mk, pure_bind]
  exact validProg_ite
    (fun hfound => validProg_deleteFound (hpre.2 hfound))
    (fun _ => validProg_pure ())

end Cslib.DataStructure.Dictionary.WordRAM.Succinct
