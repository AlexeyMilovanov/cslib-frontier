/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpFastProb.WorkPotential
import CslibFrontier.DataStructure.Dictionary.SuccinctWhpFastProb.ScanMeta

/-!
# `fastDelete` Preservation of Clean-Window State for `SuccinctWhpFastProb`

Internal proof (`fastDelete_clean_props`) that `fastDelete` preserves `epochClock`, `curEp`,
`(fs.buf fs.curEp).itemAlloc`, `bufEverPresent`, `stageWorkRemaining ≤`, and `SaltBoundAt`
(not re-exported by `SuccinctWhpFastProb`).
-/

public section

namespace Cslib.DataStructure.Dictionary.SuccinctWhp

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Finset

private theorem fastDeleteMoveSlices_rebSliceIdx (n_max b loc_del loc_last fp : ℕ)
    (s : FastState)
    (hroles : s.liveRole b < 3 ∧ s.overmarsRole b < 3 ∧ s.liveRole b ≠ s.overmarsRole b) :
    (fastDeleteMoveSlices n_max b loc_del loc_last fp s).1 (s.rebSliceIdx b) =
      s.slices (s.rebSliceIdx b) := by
  have hne : s.rebSliceIdx b ≠ s.liveSliceIdx b ∧ s.rebSliceIdx b ≠ s.overmarsSliceIdx b := by
    dsimp [FastState.rebSliceIdx, FastState.liveSliceIdx, FastState.overmarsSliceIdx,
      FastState.rebRole]; omega
  dsimp only [fastDeleteMoveSlices, fastDeleteMoveLiveSlice]
  split_ifs <;> simp [Function.update_of_ne hne.1, Function.update_of_ne hne.2]

private theorem fastDeleteRemove_rebSliceIdx (c U n_max : ℕ) (θ : SeedWhp c U n_max)
    (s : FastState) (u : Fin U) (b loc_del : ℕ)
    (hroles : s.liveRole b < 3 ∧ s.overmarsRole b < 3 ∧ s.liveRole b ≠ s.overmarsRole b) :
    (fastDeleteRemove c U n_max θ s u b loc_del).slices (s.rebSliceIdx b) =
      if (decide (s.rebStage = 2 ∧ s.dirtyIdx < s.dirtyCount ∧
            s.dirtyBuckets s.dirtyIdx = b ∧ s.rebCandSalt < sMaxWhp c n_max ∧
            s.rebCollision = 0) &&
          decide (loc_del < s.rebScanCursor ∧
            (s.locState b loc_del = 1 ∨ s.locState b loc_del = 2 + s.oldEp))) = true then
        btreeDelete (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
          (s.slices (s.rebSliceIdx b)) (fpOfSalt c U n_max θ.fp s.rebCandSalt u)
      else s.slices (s.rebSliceIdx b) := by
  have hne : s.rebSliceIdx b ≠ s.liveSliceIdx b ∧ s.rebSliceIdx b ≠ s.overmarsSliceIdx b := by
    dsimp [FastState.rebSliceIdx, FastState.liveSliceIdx, FastState.overmarsSliceIdx,
      FastState.rebRole]; omega
  dsimp only [fastDeleteRemove, fastDeleteLiveSlice, fastDeleteOvermarsSlice,
    fastDeleteRebuildSlice]
  split_ifs <;> simp [Function.update_of_ne hne.1, Function.update_of_ne hne.2]

private theorem fastDelete_rKey_ne {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {dict : State U} (hc : CoreFastInv c U V n_max θ fs dict)
    {u : Fin U} {b loc_del : ℕ} (hb : b < numBucketsWhp n_max) (hloc_del : loc_del < fs.bktCount b)
    (hb_eq : b = feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val)
    (hst_cur : fs.locState b loc_del = 2 + fs.curEp)
    (hfl_sp : fs.quotArr (fs.physSlot n_max b loc_del) = keyQuotient (bWhp n_max) u.val)
    {m : ℕ → Option (ℕ × ℕ)}
    (hrel : BufMapRel (numBucketsWhp n_max) (2 + fs.curEp) fs.bktCount fs.locState
      (fs.rKeyAt c U n_max θ) m)
    {rk b' l' : ℕ} (hne : l' ≠ loc_del) (hm : m rk = some (b', l')) :
    rk ≠ fpReducedKey c U n_max θ.fp u := by
  intro heq; subst heq
  obtain ⟨hb', hl', hst', hrk'⟩ := (hrel.2 _ b' l').mp hm
  have hkv_del : fs.keyValAt c U n_max θ.bkt b loc_del = u.val := by
    rw [FastState.keyValAt, hfl_sp, hb_eq, feistelReconstruct_feistelBucket]
  have hrk_del : fs.rKeyAt c U n_max θ b loc_del = fpReducedKey c U n_max θ.fp u := by
    simp [FastState.rKeyAt, hkv_del, u.isLt]
  rcases hc.curEp_or with hcep | hcep <;>
    exact hne (hc.rKey_buf_inj b' hb' l' hl' b hb loc_del hloc_del
      (by omega) (by omega) (hrk'.trans hrk_del.symm)).2

private theorem buf_update23_apply {α : Type*} (f : ℕ → α) (g : α → α) (st ep : ℕ)
    (hep : ep = 0 ∨ ep = 1) :
    (if st = 2 then Function.update f 0 (g (f 0))
     else if st = 3 then Function.update f 1 (g (f 1)) else f) ep =
      if st = 2 + ep then g (f ep) else f ep := by
  rcases hep with rfl | rfl <;> split_ifs <;> simp_all

theorem fastDelete_clean_props {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {W_keys : Finset (Fin U)} {fs : FastState} {dict : State U}
    (hv : ValidFastState c U V n_max θ fs dict)
    (hdom_sub : (Dictionary.dom dict : Set (Fin U)) ⊆ (W_keys : Set (Fin U)))
    (hsalt_cur : SaltBoundAt c U n_max θ W_keys fs) (u : Fin U) :
    let fs' := fastDelete c U n_max θ fs u
    fs'.epochClock = fs.epochClock ∧
    fs'.curEp = fs.curEp ∧
    (fs'.buf fs'.curEp).itemAlloc = (fs.buf fs.curEp).itemAlloc ∧
    (∀ k < 2 ^ (cTabWhp c * bCharWhp n_max),
      bufEverPresent (cTabWhp c) (bCharWhp n_max) (fs'.buf fs'.curEp) k =
        bufEverPresent (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) k) ∧
    stageWorkRemaining c n_max fs' ≤ stageWorkRemaining c n_max fs ∧
    SaltBoundAt c U n_max θ W_keys fs' := by
  have hc := hv.toCore
  set b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
  have hb : b < numBucketsWhp n_max := feistelBucket_lt (bWhp n_max) _ u.val
  dsimp only [fastDelete]
  cases hfl : fastFindLoc c U n_max θ fs u with
  | none =>
    have hm := overmarsStep_meta c U n_max b θ fs
    exact ⟨hm.1, hm.2.1, congrArg BufTrie.itemAlloc (overmarsStep_buf_curEp c U n_max b θ fs),
      fun k _ => by rw [overmarsStep_buf_curEp], (stageWorkRemaining_overmarsStep ..).le,
      (saltBoundAt_overmarsStep_iff ..).mpr hsalt_cur⟩
  | some loc_del =>
    dsimp only
    have hfl_sp := hv.fastFindLoc_spec u
    dsimp only at hfl_sp; rw [hfl] at hfl_sp
    have hloc_del : loc_del < fs.bktCount b := hfl_sp.1
    set loc_last := fs.bktCount b - 1
    have hloc_last : loc_last < fs.bktCount b := by omega
    set rebActiveB : Bool :=
      decide (fs.rebStage = 2 ∧ fs.dirtyIdx < fs.dirtyCount ∧
        fs.dirtyBuckets fs.dirtyIdx = b ∧ fs.rebCandSalt < sMaxWhp c n_max ∧
        fs.rebCollision = 0)
    set fs1 := fastDeleteRemove c U n_max θ fs u b loc_del
    set fs2 := if loc_del < loc_last then
      fastDeleteMoveLast c U n_max θ b loc_del loc_last rebActiveB fs1 else fs1
    set fs3 := fastDeleteShrink n_max b loc_last fs2
    obtain ⟨hclk3, hep3, hold3, hst3, hsc3, hdc3, hdi3, hdb3⟩ :
        fs3.epochClock = fs.epochClock ∧ fs3.curEp = fs.curEp ∧ fs3.oldEp = fs.oldEp ∧
          fs3.rebStage = fs.rebStage ∧ fs3.stageCursor = fs.stageCursor ∧
          fs3.dirtyCount = fs.dirtyCount ∧ fs3.dirtyIdx = fs.dirtyIdx ∧
          fs3.dirtyBuckets = fs.dirtyBuckets := by
      dsimp only [fs3, fastDeleteShrink, fs2]
      split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    -- Buffer preservation across `fs1` and `fs2`:
    have hbuf1_at (ep : ℕ) (hep : ep = 0 ∨ ep = 1) : fs1.buf ep =
        if fs.locState b loc_del = 2 + ep then
          bufDelete (cTabWhp c) (bCharWhp n_max) (fs.buf ep) (fpReducedKey c U n_max θ.fp u)
        else fs.buf ep := by
      dsimp only [fs1, fastDeleteRemove]
      exact buf_update23_apply fs.buf
        (fun t => bufDelete (cTabWhp c) (bCharWhp n_max) t (fpReducedKey c U n_max θ.fp u))
        _ _ hep
    have hbuf2_at (ep : ℕ) (hep : ep = 0 ∨ ep = 1) (hlt : loc_del < loc_last) : fs2.buf ep =
        if fs1.locState b loc_last = 2 + ep then
          bufInsert (cTabWhp c) (bCharWhp n_max) (fs1.buf ep)
            (fs.rKeyAt c U n_max θ b loc_last) b loc_del
        else fs1.buf ep := by
      dsimp only [fs2]
      rw [ite_eq_left hlt]
      dsimp only [fastDeleteMoveLast]
      exact buf_update23_apply fs1.buf
        (fun t => bufInsert (cTabWhp c) (bCharWhp n_max) t
          (fs.rKeyAt c U n_max θ b loc_last) b loc_del) _ _ hep
    obtain ⟨_, _, curMap, hv_c, hrel_c⟩ := hc.bufCur_valid
    have hbuf1_c :
        (∃ m1, ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs1.buf fs.curEp) m1 ∧
          ∀ rk b' l', l' ≠ loc_del → curMap rk = some (b', l') → m1 rk = some (b', l')) ∧
        (fs1.buf fs.curEp).itemAlloc = (fs.buf fs.curEp).itemAlloc ∧
        (∀ k < 2 ^ (cTabWhp c * bCharWhp n_max),
          bufEverPresent (cTabWhp c) (bCharWhp n_max) (fs1.buf fs.curEp) k =
            bufEverPresent (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) k) := by
      rw [hbuf1_at fs.curEp hc.curEp_or]
      split_ifs with hst_cur
      · obtain ⟨hv_d, _, hia_d, _, _⟩ := hv_c.delete_spec (fpReducedKey_lt c U n_max θ.fp u)
        exact ⟨⟨_, hv_d, fun rk b' l' hne hm => by
          rwa [Function.update_of_ne
            (fastDelete_rKey_ne hc hb hloc_del rfl hst_cur hfl_sp.2 hrel_c hne hm)]⟩,
          hia_d, fun k _ => bufDelete_everPresent _ _ _ _ k⟩
      · exact ⟨⟨curMap, hv_c, fun _ _ _ _ h => h⟩, rfl, fun _ _ => rfl⟩
    obtain ⟨⟨m1, hv_m1, hm1_pres⟩, hia1, hev1⟩ := hbuf1_c
    have hbuf2_c :
        (fs2.buf fs.curEp).itemAlloc = (fs.buf fs.curEp).itemAlloc ∧
        (∀ k < 2 ^ (cTabWhp c * bCharWhp n_max),
          bufEverPresent (cTabWhp c) (bCharWhp n_max) (fs2.buf fs.curEp) k =
            bufEverPresent (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) k) := by
      by_cases hlt_dl : loc_del < loc_last
      · rw [hbuf2_at fs.curEp hc.curEp_or hlt_dl]
        split_ifs with hsl_cur
        · have hrk_last_lt := rKeyAt_lt θ fs b loc_last
          have hm1_last := hm1_pres _ b loc_last (by omega)
            ((hrel_c.2 _ b loc_last).mpr ⟨hb, hloc_last, hsl_cur, rfl⟩)
          have hev_last := hv_m1.everPresent_of_map_some hrk_last_lt hm1_last
          have hins := hv_m1.insert_spec (b := b) (loc := loc_del) hrk_last_lt
          refine ⟨(hins.2.2.2.2.2.1 hev_last).2.trans hia1, fun k hk => ?_⟩
          rw [hins.2.2.2.2.1 k hk]
          split_ifs with hkr
          · subst hkr; rw [← hev1 _ hrk_last_lt, hev_last]
          · exact hev1 k hk
        · exact ⟨hia1, hev1⟩
      · dsimp only [fs2]; rw [ite_eq_right hlt_dl]; exact ⟨hia1, hev1⟩
    -- `rebCandSalt` / `rebScanCursor` are unchanged unless relocating `loc_last` collides in the
    -- stage-2 rebuild slice, which bumps `rebCandSalt` while staying below an injective salt.
    have hcand3 : (fs3.rebCandSalt = fs.rebCandSalt ∧ fs3.rebScanCursor = fs.rebScanCursor) ∨
        (fs.rebStage = 2 ∧ fs3.rebScanCursor = 0 ∧ fs3.rebCandSalt = fs.rebCandSalt + 1 ∧
          ∃ s_opt : Fin (sMaxWhp c n_max),
            Set.InjOn (fpHash c U n_max θ.fp s_opt)
              (W_keys.filter (fun w =>
                feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) w.val =
                  fs.dirtyBuckets fs.dirtyIdx) : Set (Fin U)) ∧
            fs.rebCandSalt + 1 ≤ s_opt.val) := by
      dsimp only [fs3, fastDeleteShrink, fs2]
      split_ifs with hlt_dl
      · dsimp only [fastDeleteMoveLast, fastDeleteMoveRebuild]
        split_ifs with hreb_act hll_sc hld_sc <;> try exact .inl ⟨rfl, rfl⟩
        rcases hlk : btreeLookup (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
            ((fastDeleteMoveSlices n_max b loc_del loc_last
              (fs1.fpAt c U n_max θ (fs1.bktSalt b) b loc_last) fs1).1
              (fs1.rebSliceIdx b))
            (fs1.fpAt c U n_max θ fs1.rebCandSalt b loc_last) with _ | prev_loc
        · exact .inl ⟨rfl, rfl⟩
        obtain ⟨hs2, hd2, hdb_eq, hcs_lt, -⟩ :=
          of_decide_eq_true (Bool.and_eq_true_iff.mp hreb_act).1
        obtain ⟨s_opt, hs_opt_inj, hc_le_s⟩ := hsalt_cur hs2 hd2
        refine .inr ⟨hs2, rfl, rfl, s_opt, hs_opt_inj,
          Nat.lt_of_le_of_ne hc_le_s fun heq_s => ?_⟩
        have hstg := hv.stage_valid
        simp only [ValidEpochStage, hs2, Nat.reduceEqDiff, ↓reduceIte, hdb_eq] at hstg
        obtain ⟨hcur_r, _, rm0, hvr0, hrr0⟩ := hstg.2.2.2.2.2.2 hcs_lt
        rw [fastDeleteMoveSlices_rebSliceIdx n_max b loc_del loc_last _ fs1
          (hc.roles_valid b hb)] at hlk
        change btreeLookup _ _ _ (fs1.slices (fs.rebSliceIdx b))
          (fs.fpAt c U n_max θ fs.rebCandSalt b loc_last) = some prev_loc at hlk
        have hins_le8 : fs.rebInsCount ≤ 8 * (slabScale n_max) ^ 12 := by
          have := (hc.bktCount_le b hb).trans totalLocalCoordsWhp_le_three_mul
          have : 4096 ≤ (slabScale n_max) ^ 12 := Nat.pow_le_pow_left (two_le_slabScale n_max) 12
          rcases hcur_r with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
        have hfp_cl_lt := fpAt_lt θ fs fs.rebCandSalt b loc_last
        have hrm_prev : rm0 (fs.fpAt c U n_max θ fs.rebCandSalt b loc_last) =
            some prev_loc := by
          dsimp only [fs1] at hlk
          rw [fastDeleteRemove_rebSliceIdx _ _ _ _ _ _ _ _ (hc.roles_valid b hb)] at hlk
          split_ifs at hlk
          · rw [(hvr0.delete_spec hc.hth hins_le8 (fpOfSalt_lt θ.fp fs.rebCandSalt u)).lookup_eq
              hc.hth hins_le8 hfp_cl_lt, Function.update_apply] at hlk
            split_ifs at hlk
            exact hlk
          · rwa [hvr0.lookup_eq hc.hth hins_le8 hfp_cl_lt] at hlk
        obtain ⟨hprev_min, _, hfp_prev⟩ := (hrr0.2 _ prev_loc).mp hrm_prev
        have := hprev_min.trans_le (Nat.min_le_right _ _)
        have hl_eq := hc.injOn_fpAt_of_injOn_fpHash hdom_sub hb (hdb_eq ▸ hs_opt_inj)
          (hprev_min.trans_le (Nat.min_le_left _ _)) hloc_last (heq_s ▸ hfp_prev)
        change loc_del < fs.rebScanCursor at hld_sc
        change ¬(loc_last < fs.rebScanCursor) at hll_sc
        omega
      · exact .inl ⟨rfl, rfl⟩
    have hm := overmarsStep_meta c U n_max b θ fs3
    have hbuf3_c : fs3.buf fs3.curEp = fs2.buf fs.curEp := by rw [hep3]; rfl
    rw [overmarsStep_buf_curEp, hbuf3_c, stageWorkRemaining_overmarsStep,
      saltBoundAt_overmarsStep_iff]
    refine ⟨hm.1.trans hclk3, hm.2.1.trans hep3, hbuf2_c.1, hbuf2_c.2, ?_, ?_⟩
    · by_cases hs4 : fs.rebStage = 4
      · have hold_or : fs.oldEp = 0 ∨ fs.oldEp = 1 := by
          dsimp only [FastState.oldEp]; rcases hc.curEp_or with h | h <;> omega
        have hbo := hc.bufOld_valid
        simp only [hs4, Nat.reduceLeDiff, ↓reduceIte] at hbo
        have h1_na : fs1.buf fs.oldEp = fs.buf fs.oldEp := by
          rw [hbuf1_at fs.oldEp hold_or, ite_eq_right (hbo.1 b hb loc_del hloc_del)]
        have h2_na : fs2.buf fs.oldEp = fs.buf fs.oldEp := by
          by_cases hlt_dl : loc_del < loc_last
          · rw [hbuf2_at fs.oldEp hold_or hlt_dl,
              ite_eq_right (show fs1.locState b loc_last ≠ 2 + fs.oldEp from
                hbo.1 b hb loc_last hloc_last), h1_na]
          · dsimp only [fs2]; rw [ite_eq_right hlt_dl, h1_na]
        simp only [stageWorkRemaining, hst3, hold3, hs4, Nat.reduceEqDiff, ↓reduceIte]
        exact congrArg BufTrie.nodeAlloc h2_na |>.le
      rcases hcand3 with ⟨hcs3, hcur3⟩ | ⟨hs2, hcur3, hcs3, s_opt, -, hle⟩ <;>
        simp only [stageWorkRemaining, hst3, hsc3, hdc3, hdi3, hcs3, hcur3, hs4, ↓reduceIte]
      · exact le_rfl
      · simp only [hs2, Nat.reduceEqDiff, ↓reduceIte, Nat.min_zero]
        have hsub1 : sMaxWhp c n_max - 1 - fs.rebCandSalt =
            (sMaxWhp c n_max - 1 - (fs.rebCandSalt + 1)) + 1 := by
          have := s_opt.isLt; omega
        rw [hsub1, Nat.add_mul, one_mul]; omega
    · intro hs2' hdi'
      rw [hdb3, hdi3]
      rcases hcand3 with ⟨hcs3, -⟩ | ⟨-, -, hcs3, hbump⟩ <;> rw [hcs3]
      exacts [hsalt_cur (hst3 ▸ hs2') (hdc3 ▸ hdi3 ▸ hdi'), hbump]

end Cslib.DataStructure.Dictionary.SuccinctWhp
