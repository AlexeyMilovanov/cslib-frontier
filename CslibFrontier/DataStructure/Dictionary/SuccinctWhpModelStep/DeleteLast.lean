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
# Fast-Mode Deletion Without Relocation (`fastDelete_afterDel_last_spec`)

This module proves `fastDelete_afterDel_last_spec`: when `fastFindLoc` locates key `u` at the
terminal bucket coordinate `loc_del = fs.bktCount b - 1`, `fastDeleteRemove` followed by
`fastDeleteShrink` preserves `CoreFastInv` (on `Function.update dict u none`), `OvermarsBucketInv`
on all other buckets, `PreOvermarsBucketInv` on bucket `b`, and `ValidEpochStagePreTick`.

## Main results

* `Cslib.DataStructure.Dictionary.SuccinctWhp.fastDelete_afterDel_last_spec`: invariant
  preservation for fast-mode deletion at the last occupied bucket coordinate.
-/

public section

namespace Cslib.DataStructure.Dictionary.SuccinctWhp

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctWhp.ModelStepAux

/-- Intermediate `fsAfterDel` invariant when `fastFindLoc` finds `loc_del = loc_last`. -/
theorem fastDelete_afterDel_last_spec {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {dict : State U} (hv : ValidFastState c U V n_max θ fs dict)
    (u : Fin U) {loc_del : ℕ}
    (hld_lt : loc_del < fs.bktCount (feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val))
    (hq_del : fs.quotArr
      (fs.physSlot n_max (feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val) loc_del) =
      keyQuotient (bWhp n_max) u.val)
    (hnot_lt : ¬(loc_del <
      fs.bktCount (feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val) - 1)) :
    let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
    let loc_last := fs.bktCount b - 1
    let fs1 := fastDeleteRemove c U n_max θ fs u b loc_del
    let fsA := fastDeleteShrink n_max b loc_last fs1
    CoreFastInv c U V n_max θ fsA (Function.update dict u none) ∧
    (∀ b' < numBucketsWhp n_max, b' ≠ b → OvermarsBucketInv c U n_max θ fsA b') ∧
    PreOvermarsBucketInv c U n_max θ fsA b ∧
    ValidEpochStagePreTick c U n_max θ fsA := by
  intro b loc_last fs1 fsA
  have hb : b < numBucketsWhp n_max := feistelBucket_lt _ _ _
  have hcnt : fs.bktCount b = loc_last + 1 := by dsimp only [b, loc_last] at hld_lt ⊢; omega
  have heq_ll : loc_del = loc_last := by dsimp only [b, loc_last] at hld_lt hnot_lt ⊢; omega
  have hroles := hv.roles_valid b hb
  obtain ⟨hrm_l, hrm_om, hrm_r⟩ := fastDeleteRemove_slices (θ := θ) (b := b) rfl hq_del hroles
  have hframe := FastDeleteFrame.of_last hv u hb hcnt heq_ll
  have hpres {loc : ℕ} (hl : loc < loc_last) :=
    hframe.orig_of_ne hb (hframe.bktCount_self.symm ▸ hl) fun ⟨_, h⟩ => by omega
  refine fastDelete_afterDel_of_slices hv rfl hcnt hld_lt hq_del hframe ?_ ?_ ?_
  · obtain ⟨lm0, hvl0, hrl0⟩ := hv.live_valid b hb
    rw [hcnt] at hrl0
    rw [hframe.bktCount_self, show fsA.slices (fsA.liveSliceIdx b) = _ from hrm_l]
    refine ⟨_, validWhpSlice_delete_if hvl0 hv.hth (hv.liveInsCount_le hb)
        (fpAt_lt θ fs (fs.bktSalt b) b loc_del), ?_⟩
    by_cases hinL :
        inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc_del) = true
    · rw [ite_eq_left hinL, heq_ll]
      exact (sliceMapRel_delete_last hrl0 (heq_ll ▸ hinL)).congr
        (fun l hl => (hpres hl).2 _) (fun l hl => by rw [(hpres hl).1]; exact Iff.rfl)
    · rw [ite_eq_right hinL]
      exact (sliceMapRel_skip_last hrl0 (heq_ll ▸ hinL)).congr
        (fun l hl => (hpres hl).2 _) (fun l hl => by rw [(hpres hl).1]; exact Iff.rfl)
  · intro _ _ hcur_lt _ hins ⟨omM, hv_om, hr_om⟩
    have hcur_le : fs.overmarsCursor b ≤ loc_last := by omega
    have hsl : fsA.slices (fsA.overmarsSliceIdx b) = fs.slices (fs.overmarsSliceIdx b) := by
      change fs1.slices (fs.overmarsSliceIdx b) = _
      rw [hrm_om]
      exact ite_eq_right fun ⟨_, hlt, _⟩ => by omega
    refine ⟨by change 16 * fs.overmarsInsCount b ≤ _; omega, omM, by rwa [hsl],
      hr_om.congr (fun l hl => (hpres (hl.trans_le hcur_le)).2 _)
        (fun l hl => by rw [(hpres (hl.trans_le hcur_le)).1])⟩
  · intro _ hd2 hd3 hreb hcs
    set bc := fs.dirtyBuckets fs.dirtyIdx
    have hbc : bc < numBucketsWhp n_max := hd3 fs.dirtyIdx hd2
    have hreb0 := hreb hcs
    have hskip : bc = b → ¬(loc_del < fs.rebScanCursor) := fun hbb => by
      have hcur_r := hreb0.1; rw [hbb] at hcur_r
      rcases hcur_r with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
    have hsl : fsA.slices (fsA.rebSliceIdx bc) = fs.slices (fs.rebSliceIdx bc) := by
      rcases eq_or_ne bc b with hbb | hbb
      · rw [hbb]
        refine hrm_r.trans (ite_eq_right fun hcond => ?_)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact hskip hbb hcond.2.1
      · exact hframe.slices_reb_of_ne (hv.roles_valid bc hbc) hbc hbb
    exact hframe.stage2_unchanged hcnt hbc rfl rfl rfl hsl hskip hreb0

end Cslib.DataStructure.Dictionary.SuccinctWhp

end
