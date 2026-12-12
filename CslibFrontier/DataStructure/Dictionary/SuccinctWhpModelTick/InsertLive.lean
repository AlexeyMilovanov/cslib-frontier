/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpModelStep
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpModelTick.InsertBase
import CslibFrontier.DataStructure.Dictionary.SuccinctWhpModelTick.Common

/-!
# Collision-Free Live-Slice Branch of `fastInsert`

Internal correctness proof for the `hasFpCollision = false` branch of `fastInsertFresh`, inserting
the newly allocated coordinate directly into the bucket's live B-tree slice `fs.slices lIdx` with
state `1` [BenderFarachColtonKuszmaulKuszmaul2024].

## Main results

* `Cslib.DataStructure.Dictionary.SuccinctWhp.fastInsertFresh_live_spec`: proves `CoreFastInv`,
  off-bucket `OvermarsBucketInv`, target-bucket `PreOvermarsBucketInv`, and `ValidEpochStage` in
  the collision-free live-slice branch.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul,
  *Modern Hashing Made Simple*, Sections 3–5][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.SuccinctWhp

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Finset
open scoped BigOperators


/-- Invariant preservation for `fastInsertFresh` in the `hasFpCollision = false` branch. -/
theorem fastInsertFresh_live_spec {c U V n_max : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {dict : State U}
    (hv : ValidFastState c U V n_max θ fs dict) {u : Fin U} {v : ℕ}
    (hX_lt : fs.bktCount (feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val) <
      totalLocalCoordsWhp n_max)
    {hasFpCollision : Bool}
    (hbase : FastInsertFreshBase c U V n_max θ fs dict u v hasFpCollision)
    (hfp_def :
      let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
      hasFpCollision =
        (btreeLookup (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
          (fs.slices (fs.liveSliceIdx b))
          (fpOfSalt c U n_max θ.fp (fs.bktSalt b) u)).isSome)
    (hfp_coll : ¬(hasFpCollision = true)) :
    let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
    let X := fs.bktCount b
    let fsIns := fastInsertFresh c n_max b X (keyQuotient (bWhp n_max) u.val) v
      (fpReducedKey c U n_max θ.fp u) (fpOfSalt c U n_max θ.fp (fs.bktSalt b) u)
      (fs.liveSliceIdx b) hasFpCollision (fastInsertAlloc n_max b X fs)
    CoreFastInv c U V n_max θ fsIns (Function.update dict u (some v)) ∧
    (∀ b' < numBucketsWhp n_max, b' ≠ b → OvermarsBucketInv c U n_max θ fsIns b') ∧
    PreOvermarsBucketInv c U n_max θ fsIns b ∧
    ValidEpochStage c U n_max θ fsIns ∧
    fsIns.epochClock = fs.epochClock := by
  have hfp_false : hasFpCollision = false := Bool.eq_false_iff.mpr hfp_coll
  subst hfp_false
  have hspec := hbase.spec_of_live_cur hv
  obtain ⟨-, hfp_pres, hrk_pres, hfp_new⟩ := hbase
  dsimp only at *
  set b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
  have hb : b < numBucketsWhp n_max := feistelBucket_lt _ _ _
  set X := fs.bktCount b
  set fp := fpOfSalt c U n_max θ.fp (fs.bktSalt b) u
  set lIdx := fs.liveSliceIdx b
  set fsIns := fastInsertFresh c n_max b X (keyQuotient (bWhp n_max) u.val) v
    (fpReducedKey c U n_max θ.fp u) fp lIdx false (fastInsertAlloc n_max b X fs)
  have hls_pres : ∀ loc < X, fsIns.locState b loc = fs.locState b loc :=
    fun _ => fastInsertFresh_locState_of_lt
  have hls_new : fsIns.locState b X = 1 := by
    rw [fastInsertFresh_locState, ite_eq_left ⟨rfl, rfl⟩]; rfl
  -- The new coordinate enters the live slice under the fingerprint `fp`, which is fresh there.
  obtain ⟨liveMap0, hv_live0, hrel_live0⟩ := hv.live_valid b hb
  have hfp_lt : fp < 2 ^ fpBitsWhp n_max := fpOfSalt_lt θ.fp _ u
  have hX_val : X < 2 ^ valLaneBitsWhp n_max := by
    have hX3 : X < 3 * (slabScale n_max) ^ 12 :=
      hX_lt.trans_le totalLocalCoordsWhp_le_three_mul
    rw [two_pow_valLaneBitsWhp n_max]; omega
  have hlic_le8 := liveInsCount_le_eight hv.toCore hb (hv.overmars_valid b hb)
  have hlm0_none : liveMap0 fp = none := (hv_live0.lookup_eq hv.hth hlic_le8 hfp_lt).symm.trans
    (Option.not_isSome_iff_eq_none.mp (by rw [← hfp_def]; decide))
  have hno_fp_coll := (hrel_live0.1 fp).mp hlm0_none
  have hrl' := hrel_live0.congr (f' := fsIns.fpAt c U n_max θ (fs.bktSalt b) b)
    (P' := fun loc => inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b)
      (fsIns.locState b loc) = true)
    (fun loc hlt => hfp_pres _ b hb loc hlt) (fun loc hlt => by rw [hls_pres loc hlt])
  have hstep := hrl'.step_true (by rw [hls_new]; rfl) fun loc hlt hin => by
    rw [hfp_pres _ b hb loc hlt, hfp_new]
    rw [hls_pres loc hlt] at hin
    exact hno_fp_coll loc hlt hin
  rw [hfp_new] at hstep
  obtain ⟨hia_cur, hna_cur, curMap, hv_cur, hrel_cur⟩ := hv.bufCur_valid
  refine hspec ⟨_, ?_, hstep⟩ hia_cur hna_cur ⟨curMap, hv_cur, hrel_cur.insert_skip
    (by rw [hls_new]; rcases hv.curEp_or with hc | hc <;> omega)
    (fun _ _ _ => fastInsertFresh_locState_of_lt) hrk_pres⟩
  simp only [fsIns, fastInsertFresh, Bool.false_eq_true, ↓reduceIte, Function.update_self]
  exact (hv_live0.insert_spec hv.hth hlic_le8 hfp_lt hX_val).2

end Cslib.DataStructure.Dictionary.SuccinctWhp

end
