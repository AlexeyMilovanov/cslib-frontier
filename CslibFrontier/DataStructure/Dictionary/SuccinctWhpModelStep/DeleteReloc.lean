/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpModelStep.Invariants
import CslibFrontier.DataStructure.Dictionary.SuccinctWhpModelStep.MapRel
import CslibFrontier.DataStructure.Dictionary.SuccinctWhpModelStep.DeleteHelpers

/-!
# Fast-Mode Deletion With Swap-Last Relocation (`fastDelete_afterDel_reloc_spec`)

This module proves `fastDelete_afterDel_reloc_spec`: when `fastFindLoc` locates key `u` at an
interior coordinate `loc_del < fs.bktCount b - 1`, `fastDeleteRemove` followed by
`fastDeleteMoveLast` and `fastDeleteShrink` relocates the terminal item `loc_last` into `loc_del`
across physical arrays, epoch buffers, the live B+-tree, the Overmars shadow B+-tree, and any
in-progress Stage-2 bucket rebuild, preserving `CoreFastInv`, `OvermarsBucketInv` on other buckets,
`PreOvermarsBucketInv` on bucket `b`, and `ValidEpochStagePreTick`.

## Main results

* `Cslib.DataStructure.Dictionary.SuccinctWhp.fastDelete_afterDel_reloc_spec`: invariant
  preservation for fast-mode deletion with last-element relocation.
-/

public section

namespace Cslib.DataStructure.Dictionary.SuccinctWhp

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctWhp.ModelStepAux

private theorem sliceMapRel_delete_eq_none_ne {f : ℕ → ℕ} {P : ℕ → Prop} [DecidablePred P]
    {loc_del cur fp : ℕ} {m0 : ℕ → Option ℕ}
    (hrel : SliceMapRel f P cur m0) (hlt_del : loc_del < cur)
    (hnone : (if P loc_del then Function.update m0 (f loc_del) none else m0) fp = none) :
    ∀ l < cur, l ≠ loc_del → P l → f l ≠ fp := by
  intro l hl hne hpl heq
  have hm : m0 fp = none := by
    split_ifs at hnone with hpd
    · rwa [Function.update_of_ne fun hfe =>
        hne (hrel.inj hl hlt_del hpl hpd (heq.trans hfe))] at hnone
    · exact hnone
  exact (hrel.1 fp).mp hm l hl hpl heq

/-- Overmars shadow-slice preservation across `fastDeleteMoveSlices` on bucket `b` when
`overmarsActive b = 1` and `overmarsCursor b ≤ loc_last`. -/
private theorem fastDeleteMoveSlices_overmars_spec {c U V n_max b loc_del loc_last : ℕ}
    {θ : SeedWhp c U n_max} {fs fsA : FastState} {u : Fin U} {omM : ℕ → Option ℕ}
    (hth : whpThreshold c ≤ n_max) (hb : b < numBucketsWhp n_max)
    (hcnt_3L : loc_last + 1 ≤ 3 * (slabScale n_max) ^ 12)
    (hloc_val : loc_del < 2 ^ valLaneBitsWhp n_max) (hlt_ll : loc_del < loc_last)
    (hframe : FastDeleteFrame c U V n_max θ fs fsA u b loc_del loc_last)
    (hroles : fs.liveRole b < 3 ∧ fs.overmarsRole b < 3 ∧ fs.liveRole b ≠ fs.overmarsRole b)
    (ha1 : fs.overmarsActive b = 1) (hcur_lt : fs.overmarsCursor b < loc_last + 1)
    (hins : 16 * fs.overmarsInsCount b + 16 ≤ 17 * fs.overmarsCursor b)
    (hno_coll :
      inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc_last) = true →
      ∀ l < fs.overmarsCursor b, l ≠ loc_del →
        inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b l) = true →
        fs.fpAt c U n_max θ (fs.bktSalt b) b l ≠ fs.fpAt c U n_max θ (fs.bktSalt b) b loc_last)
    (hv_om : ValidWhpSlice n_max (fs.overmarsInsCount b) (fs.slices (fs.overmarsSliceIdx b)) omM)
    (hr_om : SliceMapRel (fs.fpAt c U n_max θ (fs.bktSalt b) b)
      (fun loc => inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b)
        (fs.locState b loc) = true) (fs.overmarsCursor b) omM)
    (hrm_om : (fastDeleteRemove c U n_max θ fs u b loc_del).slices (fs.overmarsSliceIdx b) =
      if fs.overmarsActive b = 1 ∧ loc_del < fs.overmarsCursor b ∧
          inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc_del) = true then
        btreeDelete (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
          (fs.slices (fs.overmarsSliceIdx b)) (fs.fpAt c U n_max θ (fs.bktSalt b) b loc_del)
      else fs.slices (fs.overmarsSliceIdx b)) :
    let fs1 := fastDeleteRemove c U n_max θ fs u b loc_del
    let omPair := fastDeleteMoveSlices n_max b loc_del loc_last
      (fs.fpAt c U n_max θ (fs.bktSalt b) b loc_last) fs1
    16 * omPair.2 b ≤ 17 * fs.overmarsCursor b ∧
    ∃ omMap, ValidWhpSlice n_max (omPair.2 b) (omPair.1 (fs.overmarsSliceIdx b)) omMap ∧
      SliceMapRel (fsA.fpAt c U n_max θ (fs.bktSalt b) b)
        (fun loc => inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fsA.locState b loc) = true)
        (fs.overmarsCursor b) omMap := by
  intro fs1 omPair
  have hcur_le : fs.overmarsCursor b ≤ loc_last := by omega
  have hoi_ub : fs.overmarsInsCount b ≤ 8 * (slabScale n_max) ^ 12 := by omega
  have hnll : ¬(loc_last < fs.overmarsCursor b) := by omega
  let P := fun tag => inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) tag = true
  obtain ⟨hf_pres, hf_del, hP_pres, hP_del⟩ :=
    hframe.reloc_view hb hlt_ll P (fs.bktSalt b) hcur_le
  have hlive_om : fastDeleteMoveLiveSlice n_max b loc_del loc_last
      (fs.fpAt c U n_max θ (fs.bktSalt b) b loc_last) fs1 (fs.overmarsSliceIdx b) =
      fs1.slices (fs.overmarsSliceIdx b) :=
    fastDeleteMoveLiveSlice_overmars (n_max := n_max) (fs1 := fs1)
      (loc_del := loc_del) (loc_last := loc_last)
      (fp := fs.fpAt c U n_max θ (fs.bktSalt b) b loc_last) hroles
  have hfs1_om : fs1.overmarsActive = fs.overmarsActive ∧
      fs1.overmarsCursor = fs.overmarsCursor ∧
      fs1.overmarsInsCount = fs.overmarsInsCount ∧ fs1.rebStage = fs.rebStage ∧
      fs1.oldEp = fs.oldEp ∧ fs1.rebDoneFlag = fs.rebDoneFlag ∧ fs1.locState = fs.locState ∧
      fs1.overmarsSliceIdx b = fs.overmarsSliceIdx b :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  by_cases hld_cur : loc_del < fs.overmarsCursor b
  · simp only [ha1, hld_cur, true_and] at hrm_om
    have hv1 := (hlive_om.trans hrm_om).symm ▸ validWhpSlice_delete_if hv_om hth hoi_ub
      (fpAt_lt θ fs (fs.bktSalt b) b loc_del) (P := P (fs.locState b loc_del))
    have hr2 := sliceMapRel_relocate_prefix hr_om hld_cur hno_coll hf_pres hf_del hP_pres hP_del
    dsimp only [omPair, fastDeleteMoveSlices] at hr2 ⊢
    simp only [hfs1_om]
    by_cases hin_l : P (fs.locState b loc_last)
    · rw [ite_eq_left ⟨ha1, hin_l⟩, ite_eq_right hnll, ite_eq_left hld_cur]
      dsimp only
      rw [Function.update_self, Function.update_self]
      rw [ite_eq_left hin_l] at hr2
      exact ⟨by omega, _,
        (hv1.insert_spec hth hoi_ub (fpAt_lt θ fs (fs.bktSalt b) b loc_last) hloc_val).2, hr2⟩
    · rw [ite_eq_right fun ⟨_, h⟩ => hin_l h]
      dsimp only
      rw [ite_eq_right hin_l] at hr2
      exact ⟨by omega, _, hv1, hr2⟩
  · have hom_eq : omPair =
        (fastDeleteMoveLiveSlice n_max b loc_del loc_last
          (fs.fpAt c U n_max θ (fs.bktSalt b) b loc_last) fs1, fs.overmarsInsCount) := by
      dsimp only [omPair, fastDeleteMoveSlices]
      simp only [hfs1_om]
      rw [ite_eq_right hnll, ite_eq_right hld_cur, ite_self]
    rw [hom_eq]
    dsimp only
    rw [hlive_om, hrm_om, ite_eq_right fun ⟨_, h, _⟩ => hld_cur h]
    exact ⟨by omega, omM, hv_om, hr_om.congr
      (fun l hl => hf_pres l hl fun h => hld_cur (h ▸ hl))
      (fun l hl => hP_pres l hl fun h => hld_cur (h ▸ hl))⟩

/-- Stage-2 candidate-rebuild preservation across `fastDeleteMoveRebuild` when `rebActiveB = true`
and `rebScanCursor ≤ loc_last`: handles untouched prefix (`¬ loc_del < cur`), non-rebuilt last item,
collision-triggered candidate reset (`btreeLookup = some _`), and collision-free insertion. -/
private theorem fastDeleteMoveRebuild_spec {c U V n_max b loc_del loc_last : ℕ}
    {θ : SeedWhp c U n_max} {fs fsA : FastState} {u : Fin U}
    {sl0 : BTreeSlice} {slices : ℕ → BTreeSlice} {rm0 : ℕ → Option ℕ}
    (hth : whpThreshold c ≤ n_max) (hb : b < numBucketsWhp n_max)
    (hcnt_3L : loc_last + 1 ≤ 3 * (slabScale n_max) ^ 12)
    (hloc_val : loc_del < 2 ^ valLaneBitsWhp n_max) (hlt_ll : loc_del < loc_last)
    (hframe : FastDeleteFrame c U V n_max θ fs fsA u b loc_del loc_last)
    (hcur_r : (fs.rebScanCursor = 0 ∧ fs.rebInsCount = 0) ∨
      (16 ≤ fs.rebScanCursor ∧ fs.rebScanCursor < loc_last + 1 ∧
       16 * fs.rebInsCount + 16 ≤ 17 * fs.rebScanCursor))
    (hvr0 : ValidWhpSlice n_max fs.rebInsCount sl0 rm0)
    (hrr0 : SliceMapRel (fs.fpAt c U n_max θ fs.rebCandSalt b)
      (fun loc => fs.locState b loc = 1 ∨ fs.locState b loc = 2 + fs.oldEp)
      (min (loc_last + 1) fs.rebScanCursor) rm0)
    (hsl_eq : slices (fs.rebSliceIdx b) =
      if loc_del < fs.rebScanCursor ∧
          (fs.locState b loc_del = 1 ∨ fs.locState b loc_del = 2 + fs.oldEp) then
        btreeDelete (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
          sl0 (fs.fpAt c U n_max θ fs.rebCandSalt b loc_del)
      else sl0) :
    let r := fastDeleteMoveRebuild n_max b loc_del loc_last (fs.locState b loc_last)
      (fs.fpAt c U n_max θ fs.rebCandSalt b loc_last) fs true slices
    ((r.cursor = 0 ∧ r.insertions = 0) ∨
     (16 ≤ r.cursor ∧ r.cursor ≤ loc_last ∧ 16 * r.insertions ≤ 17 * r.cursor)) ∧
    ∃ rebMap, ValidWhpSlice n_max r.insertions (r.slices (fs.rebSliceIdx b)) rebMap ∧
      SliceMapRel (fsA.fpAt c U n_max θ r.salt b)
        (fun loc => fsA.locState b loc = 1 ∨ fsA.locState b loc = 2 + fs.oldEp)
        (min loc_last r.cursor) rebMap := by
  intro r
  have hcur_le : fs.rebScanCursor ≤ loc_last := by
    rcases hcur_r with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
  have hnll : ¬(loc_last < fs.rebScanCursor) := Nat.not_lt.mpr hcur_le
  let P := fun tag => tag = 1 ∨ tag = 2 + fs.oldEp
  obtain ⟨hf_pres, hf_del, hP_pres, hP_del⟩ :=
    hframe.reloc_view hb hlt_ll P fs.rebCandSalt hcur_le
  rw [Nat.min_eq_right (Nat.le_succ_of_le hcur_le)] at hrr0
  by_cases hld_r : loc_del < fs.rebScanCursor
  · rcases hcur_r with ⟨hc0, _⟩ | ⟨h16, _, hins⟩
    · omega
    have hri_ub : fs.rebInsCount ≤ 8 * (slabScale n_max) ^ 12 := by omega
    simp only [hld_r, true_and] at hsl_eq
    have hv_r1 : ValidWhpSlice n_max fs.rebInsCount (slices (fs.rebSliceIdx b))
        (if P (fs.locState b loc_del) then
          Function.update rm0 (fs.fpAt c U n_max θ fs.rebCandSalt b loc_del) none else rm0) :=
      hsl_eq.symm ▸ validWhpSlice_delete_if hvr0 hth hri_ub (fpAt_lt θ fs fs.rebCandSalt b loc_del)
        (P := P (fs.locState b loc_del))
    by_cases hpl_r : P (fs.locState b loc_last)
    · have hlk_eq := hv_r1.lookup_eq hth hri_ub (fpAt_lt θ fs fs.rebCandSalt b loc_last)
      dsimp only [r, fastDeleteMoveRebuild]
      rw [Bool.true_and, decide_eq_true hpl_r, ite_eq_left rfl, ite_eq_right hnll,
        ite_eq_left hld_r]
      cases hlk : btreeLookup (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
          (slices (fs.rebSliceIdx b)) (fs.fpAt c U n_max θ fs.rebCandSalt b loc_last) with
      | some _ =>
        dsimp only
        rw [Nat.min_zero, Function.update_self]
        exact ⟨Or.inl ⟨rfl, rfl⟩, fun _ => none, validWhpSlice_zero _ 0 _,
          SliceMapRel.empty_of_not _ _ 0 fun _ h => absurd h (Nat.not_lt_zero _)⟩
      | none =>
        dsimp only
        rw [Nat.min_eq_right hcur_le, Function.update_self]
        have hno_coll := sliceMapRel_delete_eq_none_ne hrr0 hld_r (hlk_eq.symm.trans hlk)
        have hrel := sliceMapRel_relocate_prefix hrr0 hld_r (fun _ => hno_coll)
          hf_pres hf_del hP_pres hP_del
        dsimp only at hrel
        rw [ite_eq_left hpl_r] at hrel
        exact ⟨Or.inr ⟨h16, hcur_le, by omega⟩, _,
          (hv_r1.insert_spec hth hri_ub (fpAt_lt θ fs fs.rebCandSalt b loc_last) hloc_val).2, hrel⟩
    · dsimp only [r, fastDeleteMoveRebuild]
      rw [Bool.true_and, decide_eq_false hpl_r, ite_eq_right (by decide)]
      dsimp only
      rw [Nat.min_eq_right hcur_le]
      have hrel := sliceMapRel_relocate_prefix hrr0 hld_r (fun h => absurd h hpl_r)
        hf_pres hf_del hP_pres hP_del
      dsimp only at hrel
      rw [ite_eq_right hpl_r] at hrel
      exact ⟨Or.inr ⟨h16, hcur_le, by omega⟩, _, hv_r1, hrel⟩
  · have hr_eq : r = ⟨slices, fs.rebCandSalt, fs.rebScanCursor, fs.rebInsCount⟩ := by
      dsimp only [r, fastDeleteMoveRebuild]
      by_cases h : (true && decide (P (fs.locState b loc_last))) = true
      · rw [ite_eq_left h, ite_eq_right hnll, ite_eq_right hld_r]
      · rw [ite_eq_right h]
    rw [hr_eq]
    dsimp only
    rw [Nat.min_eq_right hcur_le, hsl_eq, ite_eq_right fun ⟨h, _⟩ => hld_r h]
    exact ⟨hcur_r.imp id fun ⟨h16, _, hins⟩ => ⟨h16, hcur_le, by omega⟩, rm0, hvr0, hrr0.congr
      (fun l hl => hf_pres l hl fun h => hld_r (h ▸ hl))
      (fun l hl => hP_pres l hl fun h => hld_r (h ▸ hl))⟩

/-- Intermediate `fsAfterDel` invariant when `fastFindLoc` finds `loc_del < loc_last`. -/
theorem fastDelete_afterDel_reloc_spec {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {dict : State U} (hv : ValidFastState c U V n_max θ fs dict)
    (u : Fin U) {loc_del : ℕ}
    (hld_lt : loc_del < fs.bktCount (feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val))
    (hq_del : fs.quotArr
      (fs.physSlot n_max (feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val) loc_del) =
      keyQuotient (bWhp n_max) u.val)
    (hlt_ll : loc_del <
      fs.bktCount (feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val) - 1) :
    let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
    let loc_last := fs.bktCount b - 1
    let rebActiveB : Bool :=
      decide (fs.rebStage = 2 ∧ fs.dirtyIdx < fs.dirtyCount ∧
        fs.dirtyBuckets fs.dirtyIdx = b ∧ fs.rebCandSalt < sMaxWhp c n_max ∧
        fs.rebCollision = 0)
    let fs1 := fastDeleteRemove c U n_max θ fs u b loc_del
    let fs2 := fastDeleteMoveLast c U n_max θ b loc_del loc_last rebActiveB fs1
    let fsA := fastDeleteShrink n_max b loc_last fs2
    CoreFastInv c U V n_max θ fsA (Function.update dict u none) ∧
    (∀ b' < numBucketsWhp n_max, b' ≠ b → OvermarsBucketInv c U n_max θ fsA b') ∧
    PreOvermarsBucketInv c U n_max θ fsA b ∧
    ValidEpochStagePreTick c U n_max θ fsA := by
  intro b loc_last rebActiveB fs1 fs2 fsA
  have hb : b < numBucketsWhp n_max := feistelBucket_lt _ _ _
  have hlt_ll_b : loc_del < loc_last := hlt_ll
  have hcnt : fs.bktCount b = loc_last + 1 := by
    dsimp only [loc_last] at hlt_ll_b ⊢
    omega
  have hcnt_3L : fs.bktCount b ≤ 3 * (slabScale n_max) ^ 12 :=
    (hv.bktCount_le b hb).trans totalLocalCoordsWhp_le_three_mul
  have hloc_val : loc_del < 2 ^ valLaneBitsWhp n_max := by
    rw [two_pow_valLaneBitsWhp]
    omega
  have hroles := hv.roles_valid b hb
  obtain ⟨hrm_l, hrm_om, hrm_r⟩ := fastDeleteRemove_slices (θ := θ) (b := b) rfl hq_del hroles
  obtain ⟨hmv_l, hmv_om, hmv_r⟩ :=
    fastDeleteMoveLast_slices (θ := θ) (loc_del := loc_del) (loc_last := loc_last)
      (rebActiveB := rebActiveB) (fs1 := fs1) hroles
  have hfp1 (salt : ℕ) : fs1.fpAt c U n_max θ salt b loc_last =
      fs.fpAt c U n_max θ salt b loc_last :=
    congrFun (fpAt_eq_of_fields (fs₁ := fs1) (fs₂ := fs) rfl rfl salt b) loc_last
  have hframe := FastDeleteFrame.of_reloc hv u rebActiveB hb hcnt hlt_ll_b
  refine fastDelete_afterDel_of_slices hv rfl hcnt hld_lt hq_del hframe ?_ ?_ ?_
  · obtain ⟨lm0, hvl0, hrl0⟩ := hv.live_valid b hb
    rw [hcnt] at hrl0
    have hlic := hv.liveInsCount_le hb
    let P := fun tag => inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) tag = true
    obtain ⟨hf, hf_del, hp, hp_del⟩ := hframe.reloc_view hb hlt_ll_b P (fs.bktSalt b) le_rfl
    obtain ⟨hm1_some, hr2⟩ := sliceMapRel_relocate_full hrl0 hlt_ll_b hf hf_del hp hp_del
    have hv1 := hrm_l.symm ▸ validWhpSlice_delete_if hvl0 hv.hth hlic
      (fpAt_lt θ fs (fs.bktSalt b) b loc_del) (P := P (fs.locState b loc_del))
    rw [hframe.bktCount_self]
    refine ⟨_, ?_, hr2⟩
    rw [show fsA.slices (fsA.liveSliceIdx b) = _ from hmv_l, hfp1]
    change ValidWhpSlice n_max (fs.liveInsCount b) (if P (fs.locState b loc_last) then _ else _) _
    by_cases hin : P (fs.locState b loc_last)
    · rw [ite_eq_left hin, ite_eq_left hin]
      have hupd := hv1.update_spec hv.hth hlic (fpAt_lt θ fs (fs.bktSalt b) b loc_last) hloc_val
      rwa [ite_eq_left (hm1_some hin)] at hupd
    · rw [ite_eq_right hin, ite_eq_right hin]
      exact hv1
  · intro ha1 _ hcur_lt _ hins ⟨omM, hv_om, hr_om⟩
    rw [show fsA.slices (fsA.overmarsSliceIdx b) = _ from hmv_om]
    change 16 * (fastDeleteMoveSlices _ _ _ _ (fs1.fpAt c U n_max θ (fs1.bktSalt b) b loc_last)
        fs1).2 b ≤ _ ∧ _
    rw [hfp1]
    exact fastDeleteMoveSlices_overmars_spec hv.hth hb (hcnt ▸ hcnt_3L) hloc_val
      hlt_ll_b hframe hroles ha1 (hcnt ▸ hcur_lt) hins
      (fun hpl l hl _ hpl_l heq => Nat.ne_of_lt (by omega : l < loc_last)
        (hv.live_fp_inj b hb l (hl.trans hcur_lt) loc_last (by omega) hpl_l hpl heq))
      hv_om hr_om hrm_om
  · intro hs2 hd2 hd3 hreb hcs_new
    set bc := fs.dirtyBuckets fs.dirtyIdx
    have hbc : bc < numBucketsWhp n_max := hd3 fs.dirtyIdx hd2
    have hreb_inact (hrbf : rebActiveB = false) :
        fsA.rebCandSalt = fs.rebCandSalt ∧ fsA.rebScanCursor = fs.rebScanCursor ∧
        fsA.rebInsCount = fs.rebInsCount := by
      dsimp only [fsA, fastDeleteShrink, fs2, fastDeleteMoveLast, fastDeleteMoveRebuild]
      rw [hrbf]
      exact ⟨rfl, rfl, rfl⟩
    rcases eq_or_ne bc b with hbb | hbb
    · have hcs0 : fs.rebCandSalt < sMaxWhp c n_max := by
        by_contra hge
        exact hge ((hreb_inact (decide_eq_false fun h => hge h.2.2.2.1)).1 ▸ hcs_new)
      have hrbt : rebActiveB = true :=
        decide_eq_true ⟨hs2, hd2, hbb, hcs0, hv.rebCollision_zero⟩
      obtain ⟨hcur_r, rm0, hvr0, hrr0⟩ := hreb hcs0
      rw [hbb] at hcur_r hvr0 hrr0
      obtain ⟨hcur', rm', hvr', hrr'⟩ := fastDeleteMoveRebuild_spec (fs := fs)
        (slices := (fastDeleteMoveSlices n_max b loc_del loc_last
          (fs1.fpAt c U n_max θ (fs1.bktSalt b) b loc_last) fs1).1)
        hv.hth hb (hcnt ▸ hcnt_3L) hloc_val hlt_ll_b hframe (hcnt ▸ hcur_r) hvr0 (hcnt ▸ hrr0)
        (by
          rw [show (fastDeleteMoveSlices _ _ _ _ _ fs1).1 (fs.rebSliceIdx b) = _ from hmv_r,
            show fs1.slices (fs1.rebSliceIdx b) = fs1.slices (fs.rebSliceIdx b) from rfl,
            hrm_r, show decide (fs.rebStage = 2 ∧ fs.dirtyIdx < fs.dirtyCount ∧
              fs.dirtyBuckets fs.dirtyIdx = b ∧ fs.rebCandSalt < sMaxWhp c n_max ∧
              fs.rebCollision = 0) = true from hrbt]
          simp only [Bool.true_and, decide_eq_true_eq])
      dsimp only
      rw [hbb, hframe.bktCount_self]
      change _ ∧ ∃ rebMap,
        ValidWhpSlice n_max fsA.rebInsCount (fsA.slices (fs.rebSliceIdx b)) rebMap ∧ _
      dsimp only [fsA, fastDeleteShrink, fs2, fastDeleteMoveLast]
      rw [hrbt, hfp1]
      exact ⟨hcur', rm', hvr', hrr'⟩
    · obtain ⟨hsalt, hcur, hins⟩ := hreb_inact (decide_eq_false fun h => hbb h.2.2.1)
      exact hframe.stage2_unchanged hcnt hbc hsalt hcur hins
        (hframe.slices_reb_of_ne (hv.roles_valid bc hbc) hbc hbb) (fun h => absurd h hbb)
        (hreb (hsalt ▸ hcs_new))

end Cslib.DataStructure.Dictionary.SuccinctWhp

end
