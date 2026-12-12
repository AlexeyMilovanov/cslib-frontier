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

/-!
# Colliding-Fingerprint Buffer Branch of `fastInsert`

Internal correctness proof for the `hasFpCollision = true` branch of `fastInsertFresh`, inserting
the newly allocated coordinate into the current-epoch buffer trie `fs.buf fs.curEp` with state
`2 + fs.curEp` [BenderFarachColtonKuszmaulKuszmaul2024].

## Main results

* `Cslib.DataStructure.Dictionary.SuccinctWhp.fastInsertFresh_collision_spec`: proves `CoreFastInv`,
  off-bucket `OvermarsBucketInv`, target-bucket `PreOvermarsBucketInv`, and `ValidEpochStage` in
  the colliding-fingerprint branch.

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


/-- Invariant preservation for `fastInsertFresh` in the `hasFpCollision = true` branch. -/
theorem fastInsertFresh_collision_spec {c U V n_max : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {dict : State U}
    (hv : ValidFastState c U V n_max θ fs dict) {u : Fin U} {v : ℕ}
    {hasFpCollision : Bool}
    (hbase : FastInsertFreshBase c U V n_max θ fs dict u v hasFpCollision)
    (hg3 : ¬(hasFpCollision ∧
      !bufEverPresent (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp)
        (fpReducedKey c U n_max θ.fp u) ∧
      2 * sMaxWhp c n_max ≤ (fs.buf fs.curEp).itemAlloc))
    (hfp_coll : hasFpCollision = true) :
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
  subst hasFpCollision
  have hspec := hbase.spec_of_live_cur hv
  obtain ⟨-, hfp_pres, hrk_pres, -, hrk_new, hno_rk_cur⟩ := hbase
  dsimp only at *
  set b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
  have hb : b < numBucketsWhp n_max := feistelBucket_lt _ _ _
  set X := fs.bktCount b
  set rKey := fpReducedKey c U n_max θ.fp u
  have hrk_lt : rKey < 2 ^ (cTabWhp c * bCharWhp n_max) := fpReducedKey_lt c U n_max θ.fp u
  set fsIns := fastInsertFresh c n_max b X (keyQuotient (bWhp n_max) u.val) v rKey
    (fpOfSalt c U n_max θ.fp (fs.bktSalt b) u) (fs.liveSliceIdx b) true
    (fastInsertAlloc n_max b X fs)
  have hls_pres : ∀ b' < numBucketsWhp n_max, ∀ l' < fs.bktCount b',
      fsIns.locState b' l' = fs.locState b' l' := fun _ _ _ => fastInsertFresh_locState_of_lt
  have hls_new : fsIns.locState b X = 2 + fs.curEp := by
    rw [fastInsertFresh_locState, ite_eq_left ⟨rfl, rfl⟩]; rfl
  -- The new coordinate is buffered in the current epoch, outside the live slice.
  obtain ⟨lm, hvl, hrl⟩ := hv.live_valid b hb
  have hlive := (hrl.congr (f' := fsIns.fpAt c U n_max θ (fs.bktSalt b) b)
    (P' := fun loc => inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b)
      (fsIns.locState b loc) = true)
    (fun loc hlt => hfp_pres _ b hb loc hlt)
    (fun loc hlt => by rw [hls_pres b hb loc hlt])).step_false
    (by rw [hls_new]; rcases hv.curEp_or with h | h <;> simp [inLiveTree, FastState.oldEp, h])
  obtain ⟨hia_cur, hna_cur, curMap, hv_cur, hrel_cur⟩ := hv.bufCur_valid
  have hins_cur := hv_cur.insert_spec (b := b) (loc := X) hrk_lt
  set tr' := bufInsert (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) rKey b X
  have hia_tr' : tr'.itemAlloc ≤ 2 * sMaxWhp c n_max := by
    by_cases hev : bufEverPresent (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) rKey = true
    · rw [(hins_cur.2.2.2.2.2.1 hev).2]; exact hia_cur
    · have hlt_cap : (fs.buf fs.curEp).itemAlloc < 2 * sMaxWhp c n_max := by
        by_contra hge
        exact hg3 ⟨rfl, by simpa using hev, Nat.not_lt.mp hge⟩
      have hia_eq : tr'.itemAlloc = (fs.buf fs.curEp).itemAlloc + 1 :=
        hins_cur.2.2.2.1.trans (ite_eq_right hev)
      omega
  have hbuf_cur_eq : fsIns.buf fs.curEp = tr' := Function.update_self ..
  refine hspec ⟨lm, hvl, hlive⟩ (hbuf_cur_eq ▸ hia_tr')
    (hbuf_cur_eq ▸ hv_cur.insert_nodeAlloc_le hrk_lt hna_cur)
    ⟨Function.update curMap rKey (some (b, X)), hbuf_cur_eq ▸ hins_cur.1, ?_⟩
  rw [← hrk_new]
  exact hrel_cur.insert_fresh hb hls_new hls_pres hrk_pres
    (fun b' hb' loc hloc hst => hrk_new.symm ▸ hno_rk_cur b' hb' loc hloc hst)

end Cslib.DataStructure.Dictionary.SuccinctWhp

end
