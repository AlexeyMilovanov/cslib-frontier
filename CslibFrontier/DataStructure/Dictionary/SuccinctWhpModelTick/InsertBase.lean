/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpModelStep
import CslibFrontier.DataStructure.Dictionary.SuccinctWhpModelTick.Common
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Tactic.UpdateSimp

/-!
# Backyard-Pool Allocation and Shared Fresh-Insertion Invariants

Internal backyard-pool slot allocation (`pool_alloc_new`), fresh-insertion `locState` / `BufMapRel`
helpers (`BufMapRel.insert_skip`, `fastInsertFresh_locState`, `fastInsertFresh_locState_of_lt`),
and common `CoreFastInv` field proofs (`FastInsertFreshBase`, `fastInsertFresh_base`,
`FastInsertFreshBase.spec_of_live_cur`) shared by both the colliding-fingerprint buffer branch and
the collision-free live-slice branch of `fastInsert` [BenderFarachColtonKuszmaulKuszmaul2024].

## Main definitions

* `Cslib.DataStructure.Dictionary.SuccinctWhp.FastInsertFreshBase`: bundle of common `CoreFastInv`
  and coordinate-preservation properties of `fastInsertFresh` independent of `hasFpCollision`.

## Main results

* `Cslib.DataStructure.Dictionary.SuccinctWhp.BufMapRel.insert_skip`: preserves `BufMapRel` when
  incrementing a bucket count with a coordinate whose state differs from `tag`.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.fastInsertFresh_locState`,
  `Cslib.DataStructure.Dictionary.SuccinctWhp.fastInsertFresh_locState_of_lt`: `locState` update
  and preservation laws for `fastInsertFresh`.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.fastInsertFresh_base`: establishes
  `FastInsertFreshBase` whenever `fastFindLoc` misses and capacity/buffer-lookup guards pass.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.FastInsertFreshBase.spec_of_live_cur`: the invariant
  assembly shared by both branches, given the branch's live slice and current-epoch buffer.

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

/-- The coordinates below a bucket count incremented at `b` are the old ones and the new
`(b, f b)`. -/
private theorem lt_update_succ_iff {f : ℕ → ℕ} {b b' l : ℕ} :
    l < Function.update f b (f b + 1) b' ↔ l < f b' ∨ (b' = b ∧ l = f b) := by
  rcases eq_or_ne b' b with rfl | hne
  · simp [le_iff_lt_or_eq]
  · simp [hne]

/-- Incrementing bucket `b₀`'s count with a new coordinate whose state differs from `tag` preserves
`BufMapRel` without changing the map `m`. -/
theorem BufMapRel.insert_skip {M tag b₀ : ℕ} {bktCnt : ℕ → ℕ}
    {locSt locSt' rKeyOf rKeyOf' : ℕ → ℕ → ℕ} {m : ℕ → Option (ℕ × ℕ)}
    (hrel : BufMapRel M tag bktCnt locSt rKeyOf m)
    (hst_new : locSt' b₀ (bktCnt b₀) ≠ tag)
    (hst_pres : ∀ b < M, ∀ loc < bktCnt b, locSt' b loc = locSt b loc)
    (hrk_pres : ∀ b < M, ∀ loc < bktCnt b, rKeyOf' b loc = rKeyOf b loc) :
    BufMapRel M tag (Function.update bktCnt b₀ (bktCnt b₀ + 1)) locSt' rKeyOf' m := by
  refine BufMapRel.of_some_iff fun rk b loc => ?_
  rw [hrel.2 rk b loc]
  refine ⟨fun ⟨hb, hloc, hst0, hrk0⟩ => ?_, fun ⟨hb, hloc_upd, hst', hrk'⟩ => ?_⟩
  · exact ⟨hb, lt_update_succ_iff.mpr (.inl hloc), (hst_pres b hb loc hloc).trans hst0,
      (hrk_pres b hb loc hloc).trans hrk0⟩
  · have hlt : loc < bktCnt b := (lt_update_succ_iff.mp hloc_upd).resolve_right
      fun ⟨hbb, hl⟩ => by subst hbb hl; exact hst_new hst'
    exact ⟨hb, hlt, (hst_pres b hb loc hlt).symm.trans hst',
      (hrk_pres b hb loc hlt).symm.trans hrk'⟩

/-- `fastInsertFresh` writes the new coordinate `(b, fs.bktCount b)` with state `2 + curEp` in the
collision branch and `1` in the live branch, and leaves every other `locState` entry unchanged. -/
theorem fastInsertFresh_locState {c n_max b q v rk fp lIdx : ℕ} {col : Bool}
    {fs : FastState} (b' l' : ℕ) :
    (fastInsertFresh c n_max b (fs.bktCount b) q v rk fp lIdx col
      (fastInsertAlloc n_max b (fs.bktCount b) fs)).locState b' l' =
      if b' = b ∧ l' = fs.bktCount b then (if col then 2 + fs.curEp else 1)
      else fs.locState b' l' := by
  rcases eq_or_ne b' b with rfl | hne <;> cases col <;>
    simp [fastInsertFresh, fastInsertAlloc, Function.update_apply, *]

/-- `fastInsertFresh` leaves the `locState` of every existing coordinate unchanged. -/
theorem fastInsertFresh_locState_of_lt {c n_max b q v rk fp lIdx : ℕ} {col : Bool}
    {fs : FastState} {b' l' : ℕ} (hl : l' < fs.bktCount b') :
    (fastInsertFresh c n_max b (fs.bktCount b) q v rk fp lIdx col
      (fastInsertAlloc n_max b (fs.bktCount b) fs)).locState b' l' = fs.locState b' l' := by
  rw [fastInsertFresh_locState, ite_eq_right]
  rintro ⟨rfl, rfl⟩
  exact lt_irrefl _ hl

/-- The state `fastInsertFresh` gives the new coordinate is active and never the old-epoch tag. -/
private theorem fastInsertFresh_tag {fs : FastState} (hep : fs.curEp = 0 ∨ fs.curEp = 1)
    (col : Bool) :
    1 ≤ (if col then 2 + fs.curEp else 1) ∧ (if col then 2 + fs.curEp else 1) ≤ 3 ∧
      (if col then 2 + fs.curEp else 1) ≠ 2 + fs.oldEp := by
  rcases hep with h | h <;> cases col <;> simp [FastState.oldEp, h]

/-- Fresh insertion preserves the epoch scan and the rebuilding bucket's scanned prefix.
The new coordinate is never an old-epoch item, and both insertion branches preserve the old
buffer, the existing fingerprints, and the rebuild slice. -/
private theorem ValidEpochStage.fastInsertFresh {c U n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs fs' : FastState} {b q v rk fp : ℕ} {collision : Bool}
    (h : ValidEpochStage c U n_max θ fs) (hep : fs.curEp = 0 ∨ fs.curEp = 1)
    (hins : fs' = fastInsertFresh c n_max b (fs.bktCount b) q v rk fp (fs.liveSliceIdx b)
      collision (fastInsertAlloc n_max b (fs.bktCount b) fs))
    (hfp : ∀ salt, ∀ b' < numBucketsWhp n_max, ∀ loc < fs.bktCount b',
      fs'.fpAt c U n_max θ salt b' loc = fs.fpAt c U n_max θ salt b' loc)
    (hsl : ∀ bc < numBucketsWhp n_max,
      fs'.slices (fs'.rebSliceIdx bc) = fs.slices (fs.rebSliceIdx bc)) :
    ValidEpochStage c U n_max θ fs' := by
  obtain ⟨hcnt, hold, hst, hsc, hdc, hdb, hdi, hdf, hrq, hcs, hrc, hri, hbuf⟩ :
      fs'.bktCount = Function.update fs.bktCount b (fs.bktCount b + 1) ∧
      fs'.oldEp = fs.oldEp ∧ fs'.rebStage = fs.rebStage ∧ fs'.stageCursor = fs.stageCursor ∧
      fs'.dirtyCount = fs.dirtyCount ∧ fs'.dirtyBuckets = fs.dirtyBuckets ∧
      fs'.dirtyIdx = fs.dirtyIdx ∧ fs'.rebDoneFlag = fs.rebDoneFlag ∧
      fs'.rebQueued = fs.rebQueued ∧ fs'.rebCandSalt = fs.rebCandSalt ∧
      fs'.rebScanCursor = fs.rebScanCursor ∧ fs'.rebInsCount = fs.rebInsCount ∧
      fs'.buf fs'.oldEp = fs.buf fs.oldEp := by
    subst fs'
    cases collision <;> refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · rfl
    · exact Function.update_of_ne (curEp_ne_oldEp hep).symm _ _
  have hloc_pres {b' loc : ℕ} (hl : loc < fs.bktCount b') :
      fs'.locState b' loc = fs.locState b' loc := hins ▸ fastInsertFresh_locState_of_lt hl
  have hcnt_le (bc : ℕ) : fs.bktCount bc ≤ fs'.bktCount bc :=
    le_of_forall_lt fun _ h => by rw [hcnt]; exact lt_update_succ_iff.mpr (.inl h)
  dsimp only [ValidEpochStage] at h ⊢
  rw [hbuf, hold, hst, hsc, hdc, hdb, hdi, hdf, hrq, hcs, hrc, hri]
  split_ifs at h ⊢
  · exact h
  · exact h
  · obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6, hreb⟩ := h
    refine ⟨hd1, hd2, hd3, hd4, hd5, ?_, fun hs => ?_⟩
    · intro b' hb' loc hlt hst'
      rcases lt_update_succ_iff.mp (hcnt ▸ hlt) with hlt | ⟨rfl, rfl⟩
      · exact hd6 _ hb' loc hlt ((hloc_pres hlt).symm ▸ hst')
      · rw [hins, fastInsertFresh_locState, ite_eq_left ⟨rfl, rfl⟩] at hst'
        exact ((fastInsertFresh_tag hep collision).2.2 hst').elim
    · obtain ⟨hcur, hinj, rm, hvalid, hrel⟩ := hreb hs
      let bc := fs.dirtyBuckets fs.dirtyIdx
      have hbc := hd3 _ hd2
      have hmin : min (fs'.bktCount bc) fs.rebScanCursor =
          min (fs.bktCount bc) fs.rebScanCursor := by
        rcases hcur with ⟨hc0, _⟩ | ⟨_, hc, _⟩
        · simp [hc0]
        · rw [Nat.min_eq_right (hc.le.trans (hcnt_le bc)), Nat.min_eq_right hc.le]
      rw [hmin, hsl _ hbc]
      have hfp_pres {l : ℕ} (hl : l < min (fs.bktCount bc) fs.rebScanCursor) :=
        hfp fs.rebCandSalt bc hbc l (hl.trans_le (Nat.min_le_left _ _))
      have hls_pres {l : ℕ} (hl : l < min (fs.bktCount bc) fs.rebScanCursor) :=
        hloc_pres (hl.trans_le (Nat.min_le_left _ _))
      refine ⟨?_, ?_, rm, hvalid, hrel.congr (fun _ hl => hfp_pres hl)
        (fun _ hl => by rw [hls_pres hl])⟩
      · rcases hcur with ⟨hc0, hi0⟩ | ⟨h16, hc, hi⟩
        · exact Or.inl ⟨hc0, hi0⟩
        · exact Or.inr ⟨h16, hc.trans_le (hcnt_le bc), hi⟩
      · intro l₁ hl₁ l₂ hl₂ hp₁ hp₂ heq
        rw [hls_pres hl₁] at hp₁
        rw [hls_pres hl₂] at hp₂
        rw [hfp_pres hl₁, hfp_pres hl₂] at heq
        exact hinj _ hl₁ _ hl₂ hp₁ hp₂ heq
  · exact h

/-- Any projection of `fastInsertFresh` that reduces to the same value `y` in both `hasFpCollision`
branches equals `y` uniformly. -/
private theorem fastInsertFresh_eq {α : Type*} {c n_max b X q v rk fp lIdx : ℕ}
    {col : Bool} {fsA : FastState} (f : FastState → α) (y : α)
    (hf : f (fastInsertFresh c n_max b X q v rk fp lIdx false fsA) = y := by rfl)
    (ht : f (fastInsertFresh c n_max b X q v rk fp lIdx true fsA) = y := by rfl) :
    f (fastInsertFresh c n_max b X q v rk fp lIdx col fsA) = y := by
  cases col <;> assumption

/-- Allocating coordinate `X = fs.bktCount b` (with `0 < fs.poolFreeTop` whenever
`capFrontWhp n_max ≤ X`) preserves all backyard-pool invariants on `fastInsertFresh`, preserves
`physSlot` on all existing active coordinates `loc < fs.bktCount b'`, and yields a fresh physical
slot `fsIns.physSlot n_max b X` disjoint from all existing active slots. -/
private theorem pool_alloc_new {c U V n_max b q v rk fp lIdx : ℕ} {col : Bool}
    {θ : SeedWhp c U n_max} {fs : FastState} {dict : State U}
    (hc : CoreFastInv c U V n_max θ fs dict) (hb : b < numBucketsWhp n_max)
    (htop_pos : capFrontWhp n_max ≤ fs.bktCount b → 0 < fs.poolFreeTop) :
    let X := fs.bktCount b
    let fsIns := fastInsertFresh c n_max b X q v rk fp lIdx col (fastInsertAlloc n_max b X fs)
    (∀ b' < numBucketsWhp n_max, ∀ loc < fs.bktCount b',
      fsIns.physSlot n_max b' loc = fs.physSlot n_max b' loc ∧
      fsIns.physSlot n_max b' loc ≠ fsIns.physSlot n_max b X) ∧
    fsIns.poolFreeTop ≤ poolSizeWhp n_max ∧
    (∀ b' < numBucketsWhp n_max, ∀ k < fsIns.bktCount b' - capFrontWhp n_max,
      fsIns.backPtr b' k < poolSizeWhp n_max ∧
      fsIns.poolOwner (fsIns.backPtr b' k) = b' * capBackWhp n_max + k) ∧
    (∀ j < fsIns.poolFreeTop, fsIns.poolFreeStack j < poolSizeWhp n_max) ∧
    (∀ b₁ < numBucketsWhp n_max, ∀ k₁ < fsIns.bktCount b₁ - capFrontWhp n_max,
     ∀ b₂ < numBucketsWhp n_max, ∀ k₂ < fsIns.bktCount b₂ - capFrontWhp n_max,
       fsIns.backPtr b₁ k₁ = fsIns.backPtr b₂ k₂ → b₁ = b₂ ∧ k₁ = k₂) ∧
    (∀ j₁ < fsIns.poolFreeTop, ∀ j₂ < fsIns.poolFreeTop,
      fsIns.poolFreeStack j₁ = fsIns.poolFreeStack j₂ → j₁ = j₂) ∧
    (∀ b' < numBucketsWhp n_max, ∀ k < fsIns.bktCount b' - capFrontWhp n_max,
     ∀ j < fsIns.poolFreeTop, fsIns.backPtr b' k ≠ fsIns.poolFreeStack j) ∧
    fsIns.poolFreeTop +
      ∑ b' ∈ range (numBucketsWhp n_max), (fsIns.bktCount b' - capFrontWhp n_max) =
      poolSizeWhp n_max := by
  dsimp only
  set X := fs.bktCount b
  let cf := capFrontWhp n_max
  set fsA := fastInsertAlloc n_max b X fs
  set bkt' := Function.update fs.bktCount b (X + 1)
  rw [fastInsertFresh_eq (·.bktCount) bkt', fastInsertFresh_eq (·.poolFreeTop) fsA.poolFreeTop,
    fastInsertFresh_eq (·.poolFreeStack) fs.poolFreeStack,
    fastInsertFresh_eq (·.backPtr) fsA.backPtr, fastInsertFresh_eq (·.poolOwner) fsA.poolOwner,
    fastInsertFresh_eq (·.physSlot n_max) (fsA.physSlot n_max)]
  have hlt_mul {a c d : ℕ} (ha : a < c) (hd : d < capFrontWhp n_max) :
      a * capFrontWhp n_max + d < c * capFrontWhp n_max := by
    have := Nat.mul_le_mul_right (capFrontWhp n_max) ha
    rw [Nat.succ_mul] at this
    omega
  by_cases hcf : cf ≤ X
  · have htop0 := htop_pos hcf
    obtain ⟨htop', hbp', hown'⟩ : fsA.poolFreeTop = fs.poolFreeTop - 1 ∧
        fsA.backPtr = Function.update fs.backPtr b
          (Function.update (fs.backPtr b) (X - cf) (fs.poolFreeStack (fs.poolFreeTop - 1))) ∧
        fsA.poolOwner = Function.update fs.poolOwner
          (fs.poolFreeStack (fs.poolFreeTop - 1)) (b * capBackWhp n_max + (X - cf)) := by
      simp [fsA, fastInsertAlloc, cf, hcf]
    have hback_iff : ∀ b' k, k < bkt' b' - cf ↔
        k < fs.bktCount b' - cf ∨ (b' = b ∧ k = X - cf) := fun b' k => by
      rcases eq_or_ne b' b with rfl | hne <;> simp [bkt', *]; omega
    have hbp_pres : ∀ b' k, k < fs.bktCount b' - cf → fsA.backPtr b' k = fs.backPtr b' k :=
      fun b' k hk => by
        rcases eq_or_ne b' b with rfl | hne
        · rw [hbp', Function.update_self, Function.update_of_ne (by omega)]
        · rw [hbp', Function.update_of_ne hne]
    have hbp_new : fsA.backPtr b (X - cf) = fs.poolFreeStack (fs.poolFreeTop - 1) := by
      simp [hbp']
    have hphys_pres : ∀ b' loc, loc < fs.bktCount b' →
        fsA.physSlot n_max b' loc = fs.physSlot n_max b' loc := fun b' loc hloc => by
      dsimp only [FastState.physSlot]
      split_ifs with hlt
      · rfl
      · exact congrArg _ (hbp_pres b' (loc - cf) (by omega))
    refine ⟨fun b' hb' loc hloc => ⟨hphys_pres b' loc hloc, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hphys_pres b' loc hloc]
      dsimp only [FastState.physSlot]
      rw [ite_eq_right (by omega : ¬(X < cf)), hbp_new]
      split_ifs with hlt
      · have := hlt_mul hb' hlt; omega
      · intro heq
        exact hc.back_free_disj b' hb' (loc - capFrontWhp n_max) (by omega)
          (fs.poolFreeTop - 1) (by omega) (by omega)
    · have := hc.poolFreeTop_le; omega
    · intro b' hb' k hk
      rcases (hback_iff b' k).mp hk with hk0 | ⟨rfl, rfl⟩
      · rw [hbp_pres b' k hk0]
        update_simp [hown', hc.back_free_disj b' hb' k hk0 (fs.poolFreeTop - 1) (by omega)]
          using hc.backPtr_valid b' hb' k hk0
      · rw [hbp_new, hown', Function.update_self]
        exact ⟨hc.freeStack_lt _ (by omega), rfl⟩
    · exact fun j hj => hc.freeStack_lt j (by omega)
    · intro b₁ hb₁ k₁ hk₁ b₂ hb₂ k₂ hk₂ heq
      rcases (hback_iff b₁ k₁).mp hk₁ with hk1 | ⟨rfl, rfl⟩ <;>
        rcases (hback_iff b₂ k₂).mp hk₂ with hk2 | ⟨rfl, rfl⟩
      · rw [hbp_pres _ _ hk1, hbp_pres _ _ hk2] at heq
        exact hc.backPtr_inj b₁ hb₁ k₁ hk1 b₂ hb₂ k₂ hk2 heq
      · rw [hbp_pres _ _ hk1, hbp_new] at heq
        exact absurd heq (hc.back_free_disj b₁ hb₁ k₁ hk1 _ (by omega))
      · rw [hbp_new, hbp_pres _ _ hk2] at heq
        exact absurd heq.symm (hc.back_free_disj b₂ hb₂ k₂ hk2 _ (by omega))
      · exact ⟨rfl, rfl⟩
    · exact fun j₁ hj₁ j₂ hj₂ => hc.freeStack_inj j₁ (by omega) j₂ (by omega)
    · intro b' hb' k hk j hj
      rcases (hback_iff b' k).mp hk with hk0 | ⟨rfl, rfl⟩
      · rw [hbp_pres b' k hk0]; exact hc.back_free_disj b' hb' k hk0 j (by omega)
      · rw [hbp_new]
        intro heq
        have := hc.freeStack_inj _ (by omega) j (by omega) heq
        omega
    · have hpc := hc.pool_conservation
      rw [← Finset.add_sum_erase _ (fun j => fs.bktCount j - cf) (Finset.mem_range.mpr hb)] at hpc
      rw [htop',
        Finset.sum_apply_update_of_mem (Finset.mem_range.mpr hb) (fun _ count => count - cf)]
      omega
  · have hfsA : fsA = fs := by simp [fsA, fastInsertAlloc, cf, hcf]
    have hsub : ∀ b', bkt' b' - capFrontWhp n_max = fs.bktCount b' - capFrontWhp n_max := fun b' =>
      by rcases eq_or_ne b' b with rfl | hne <;> simp [bkt', *]; omega
    rw [hfsA]
    simp only [hsub]
    refine ⟨fun b' hb' loc hloc => ⟨trivial, ?_⟩, hc.poolFreeTop_le, hc.backPtr_valid,
      hc.freeStack_lt, hc.backPtr_inj, hc.freeStack_inj, hc.back_free_disj, hc.pool_conservation⟩
    dsimp only [FastState.physSlot]
    have hp : X < cf := Nat.lt_of_not_ge hcf
    split_ifs with hlt
    · rcases lt_trichotomy b' b with h | rfl | h
      · have := hlt_mul h hlt; omega
      · omega
      · have := hlt_mul h hp; omega
    · have := hlt_mul hb hp; omega


/-- Common coordinate-preservation, dictionary-refinement, backyard-pool, and reduced-key
non-collision properties of `fastInsertFresh` shared by both `hasFpCollision` branches. -/
structure FastInsertFreshBase (c U V n_max : ℕ) (θ : SeedWhp c U n_max)
    (fs : FastState) (dict : State U) (u : Fin U) (v : ℕ) (hasFpCollision : Bool) : Prop where
  /-- Updated `bktCount` increments bucket `b` by `1`. -/
  hfsIns_bkt :
    let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
    let X := fs.bktCount b
    let fsIns := fastInsertFresh c n_max b X (keyQuotient (bWhp n_max) u.val) v
      (fpReducedKey c U n_max θ.fp u) (fpOfSalt c U n_max θ.fp (fs.bktSalt b) u)
      (fs.liveSliceIdx b) hasFpCollision (fastInsertAlloc n_max b X fs)
    fsIns.bktCount = Function.update fs.bktCount b (X + 1)
  /-- Fingerprints at all pre-existing active coordinates are preserved. -/
  hfp_pres :
    let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
    let X := fs.bktCount b
    let fsIns := fastInsertFresh c n_max b X (keyQuotient (bWhp n_max) u.val) v
      (fpReducedKey c U n_max θ.fp u) (fpOfSalt c U n_max θ.fp (fs.bktSalt b) u)
      (fs.liveSliceIdx b) hasFpCollision (fastInsertAlloc n_max b X fs)
    ∀ salt, ∀ b' < numBucketsWhp n_max, ∀ loc < fs.bktCount b',
      fsIns.fpAt c U n_max θ salt b' loc = fs.fpAt c U n_max θ salt b' loc
  /-- Reduced keys at all pre-existing active coordinates are preserved. -/
  hrk_pres :
    let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
    let X := fs.bktCount b
    let fsIns := fastInsertFresh c n_max b X (keyQuotient (bWhp n_max) u.val) v
      (fpReducedKey c U n_max θ.fp u) (fpOfSalt c U n_max θ.fp (fs.bktSalt b) u)
      (fs.liveSliceIdx b) hasFpCollision (fastInsertAlloc n_max b X fs)
    ∀ b' < numBucketsWhp n_max, ∀ loc < fs.bktCount b',
      fsIns.rKeyAt c U n_max θ b' loc = fs.rKeyAt c U n_max θ b' loc
  /-- Fingerprint at the newly allocated coordinate `(b, X)` equals `fpOfSalt`. -/
  hfp_new :
    let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
    let X := fs.bktCount b
    let fsIns := fastInsertFresh c n_max b X (keyQuotient (bWhp n_max) u.val) v
      (fpReducedKey c U n_max θ.fp u) (fpOfSalt c U n_max θ.fp (fs.bktSalt b) u)
      (fs.liveSliceIdx b) hasFpCollision (fastInsertAlloc n_max b X fs)
    ∀ salt, fsIns.fpAt c U n_max θ salt b X = fpOfSalt c U n_max θ.fp salt u
  /-- Reduced key at the newly allocated coordinate `(b, X)` equals `fpReducedKey`. -/
  hrk_new :
    let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
    let X := fs.bktCount b
    let fsIns := fastInsertFresh c n_max b X (keyQuotient (bWhp n_max) u.val) v
      (fpReducedKey c U n_max θ.fp u) (fpOfSalt c U n_max θ.fp (fs.bktSalt b) u)
      (fs.liveSliceIdx b) hasFpCollision (fastInsertAlloc n_max b X fs)
    fsIns.rKeyAt c U n_max θ b X = fpReducedKey c U n_max θ.fp u
  /-- No pre-existing `curEp`-buffered coordinate shares `u`'s reduced key. -/
  hno_rk_cur : ∀ b' < numBucketsWhp n_max, ∀ l' < fs.bktCount b',
    fs.locState b' l' = 2 + fs.curEp → fs.rKeyAt c U n_max θ b' l' ≠ fpReducedKey c U n_max θ.fp u
  /-- No pre-existing buffered coordinate (`2 ≤ locState`) shares `u`'s reduced key. -/
  hno_rk_any : ∀ b' < numBucketsWhp n_max, ∀ l' < fs.bktCount b',
    2 ≤ fs.locState b' l' → fs.rKeyAt c U n_max θ b' l' ≠ fpReducedKey c U n_max θ.fp u
  /-- Global quotient/value word bounds on `fsIns`. -/
  hqv_glob' :
    let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
    let X := fs.bktCount b
    let fsIns := fastInsertFresh c n_max b X (keyQuotient (bWhp n_max) u.val) v
      (fpReducedKey c U n_max θ.fp u) (fpOfSalt c U n_max θ.fp (fs.bktSalt b) u)
      (fs.liveSliceIdx b) hasFpCollision (fastInsertAlloc n_max b X fs)
    ∀ p, fsIns.quotArr p < 2 ^ quotBitsWhp U n_max ∧ fsIns.valArr p < max V 1
  /-- Active coordinate count bound on `fsIns`. -/
  hbkt_le' :
    let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
    let X := fs.bktCount b
    let fsIns := fastInsertFresh c n_max b X (keyQuotient (bWhp n_max) u.val) v
      (fpReducedKey c U n_max θ.fp u) (fpOfSalt c U n_max θ.fp (fs.bktSalt b) u)
      (fs.liveSliceIdx b) hasFpCollision (fastInsertAlloc n_max b X fs)
    ∀ b' < numBucketsWhp n_max, fsIns.bktCount b' ≤ totalLocalCoordsWhp n_max
  /-- Out-of-range bucket counts remain `0` on `fsIns`. -/
  hbkt_ge0' :
    let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
    let X := fs.bktCount b
    let fsIns := fastInsertFresh c n_max b X (keyQuotient (bWhp n_max) u.val) v
      (fpReducedKey c U n_max θ.fp u) (fpOfSalt c U n_max θ.fp (fs.bktSalt b) u)
      (fs.liveSliceIdx b) hasFpCollision (fastInsertAlloc n_max b X fs)
    ∀ b', numBucketsWhp n_max ≤ b' → fsIns.bktCount b' = 0
  /-- Active item reconstruction validity on `fsIns`. -/
  hact_item' :
    let h1 := bktHash c U n_max θ.bkt
    let b := feistelBucket (bWhp n_max) h1 u.val
    let X := fs.bktCount b
    let fsIns := fastInsertFresh c n_max b X (keyQuotient (bWhp n_max) u.val) v
      (fpReducedKey c U n_max θ.fp u) (fpOfSalt c U n_max θ.fp (fs.bktSalt b) u)
      (fs.liveSliceIdx b) hasFpCollision (fastInsertAlloc n_max b X fs)
    ∀ b' < numBucketsWhp n_max, ∀ l' < fsIns.bktCount b',
      let kv := fsIns.keyValAt c U n_max θ.bkt b' l'
      kv < U ∧ feistelBucket (bWhp n_max) h1 kv = b' ∧
      keyQuotient (bWhp n_max) kv = fsIns.quotArr (fsIns.physSlot n_max b' l') ∧
      fsIns.valArr (fsIns.physSlot n_max b' l') < V
  /-- Intra-bucket quotient injectivity on `fsIns`. -/
  hquot_inj' :
    let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
    let X := fs.bktCount b
    let fsIns := fastInsertFresh c n_max b X (keyQuotient (bWhp n_max) u.val) v
      (fpReducedKey c U n_max θ.fp u) (fpOfSalt c U n_max θ.fp (fs.bktSalt b) u)
      (fs.liveSliceIdx b) hasFpCollision (fastInsertAlloc n_max b X fs)
    ∀ b' < numBucketsWhp n_max, ∀ l₁ < fsIns.bktCount b', ∀ l₂ < fsIns.bktCount b',
      fsIns.quotArr (fsIns.physSlot n_max b' l₁) = fsIns.quotArr (fsIns.physSlot n_max b' l₂) →
      l₁ = l₂
  /-- Exact `Function.update dict u (some v)` refinement on `fsIns`. -/
  hdict_map' :
    let h1 := bktHash c U n_max θ.bkt
    let b := feistelBucket (bWhp n_max) h1 u.val
    let X := fs.bktCount b
    let fsIns := fastInsertFresh c n_max b X (keyQuotient (bWhp n_max) u.val) v
      (fpReducedKey c U n_max θ.fp u) (fpOfSalt c U n_max θ.fp (fs.bktSalt b) u)
      (fs.liveSliceIdx b) hasFpCollision (fastInsertAlloc n_max b X fs)
    ∀ u' : Fin U,
      let b' := feistelBucket (bWhp n_max) h1 u'.val
      let q' := keyQuotient (bWhp n_max) u'.val
      (Function.update dict u (some v) u' = none ↔
        ∀ loc < fsIns.bktCount b', fsIns.quotArr (fsIns.physSlot n_max b' loc) ≠ q') ∧
      (∀ v', Function.update dict u (some v) u' = some v' ↔
        ∃ loc < fsIns.bktCount b',
          fsIns.quotArr (fsIns.physSlot n_max b' loc) = q' ∧
          fsIns.valArr (fsIns.physSlot n_max b' loc) = v')
  /-- Backyard pool top bound on `fsIns`. -/
  hpoolTop' :
    let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
    let X := fs.bktCount b
    let fsIns := fastInsertFresh c n_max b X (keyQuotient (bWhp n_max) u.val) v
      (fpReducedKey c U n_max θ.fp u) (fpOfSalt c U n_max θ.fp (fs.bktSalt b) u)
      (fs.liveSliceIdx b) hasFpCollision (fastInsertAlloc n_max b X fs)
    fsIns.poolFreeTop ≤ poolSizeWhp n_max
  /-- Backyard pointer/owner correspondence on `fsIns`. -/
  hbp_val' :
    let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
    let X := fs.bktCount b
    let fsIns := fastInsertFresh c n_max b X (keyQuotient (bWhp n_max) u.val) v
      (fpReducedKey c U n_max θ.fp u) (fpOfSalt c U n_max θ.fp (fs.bktSalt b) u)
      (fs.liveSliceIdx b) hasFpCollision (fastInsertAlloc n_max b X fs)
    ∀ b' < numBucketsWhp n_max, ∀ k < fsIns.bktCount b' - capFrontWhp n_max,
      fsIns.backPtr b' k < poolSizeWhp n_max ∧
      fsIns.poolOwner (fsIns.backPtr b' k) = b' * capBackWhp n_max + k
  /-- Free-stack slot bounds on `fsIns`. -/
  hfree_lt' :
    let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
    let X := fs.bktCount b
    let fsIns := fastInsertFresh c n_max b X (keyQuotient (bWhp n_max) u.val) v
      (fpReducedKey c U n_max θ.fp u) (fpOfSalt c U n_max θ.fp (fs.bktSalt b) u)
      (fs.liveSliceIdx b) hasFpCollision (fastInsertAlloc n_max b X fs)
    ∀ j < fsIns.poolFreeTop, fsIns.poolFreeStack j < poolSizeWhp n_max
  /-- Backyard pointer injectivity on `fsIns`. -/
  hbp_inj' :
    let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
    let X := fs.bktCount b
    let fsIns := fastInsertFresh c n_max b X (keyQuotient (bWhp n_max) u.val) v
      (fpReducedKey c U n_max θ.fp u) (fpOfSalt c U n_max θ.fp (fs.bktSalt b) u)
      (fs.liveSliceIdx b) hasFpCollision (fastInsertAlloc n_max b X fs)
    ∀ b₁ < numBucketsWhp n_max, ∀ k₁ < fsIns.bktCount b₁ - capFrontWhp n_max,
    ∀ b₂ < numBucketsWhp n_max, ∀ k₂ < fsIns.bktCount b₂ - capFrontWhp n_max,
      fsIns.backPtr b₁ k₁ = fsIns.backPtr b₂ k₂ → b₁ = b₂ ∧ k₁ = k₂
  /-- Free-stack injectivity on `fsIns`. -/
  hfree_inj' :
    let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
    let X := fs.bktCount b
    let fsIns := fastInsertFresh c n_max b X (keyQuotient (bWhp n_max) u.val) v
      (fpReducedKey c U n_max θ.fp u) (fpOfSalt c U n_max θ.fp (fs.bktSalt b) u)
      (fs.liveSliceIdx b) hasFpCollision (fastInsertAlloc n_max b X fs)
    ∀ j₁ < fsIns.poolFreeTop, ∀ j₂ < fsIns.poolFreeTop,
      fsIns.poolFreeStack j₁ = fsIns.poolFreeStack j₂ → j₁ = j₂
  /-- Disjointness of allocated backyard slots and free-stack slots on `fsIns`. -/
  hdisj' :
    let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
    let X := fs.bktCount b
    let fsIns := fastInsertFresh c n_max b X (keyQuotient (bWhp n_max) u.val) v
      (fpReducedKey c U n_max θ.fp u) (fpOfSalt c U n_max θ.fp (fs.bktSalt b) u)
      (fs.liveSliceIdx b) hasFpCollision (fastInsertAlloc n_max b X fs)
    ∀ b' < numBucketsWhp n_max, ∀ k < fsIns.bktCount b' - capFrontWhp n_max,
    ∀ j < fsIns.poolFreeTop, fsIns.backPtr b' k ≠ fsIns.poolFreeStack j
  /-- Backyard pool slot conservation on `fsIns`. -/
  hcons' :
    let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
    let X := fs.bktCount b
    let fsIns := fastInsertFresh c n_max b X (keyQuotient (bWhp n_max) u.val) v
      (fpReducedKey c U n_max θ.fp u) (fpOfSalt c U n_max θ.fp (fs.bktSalt b) u)
      (fs.liveSliceIdx b) hasFpCollision (fastInsertAlloc n_max b X fs)
    fsIns.poolFreeTop +
      ∑ b' ∈ range (numBucketsWhp n_max), (fsIns.bktCount b' - capFrontWhp n_max) =
      poolSizeWhp n_max

/-- Establishes `FastInsertFreshBase` when `u` is absent from `fs` and all fresh-insertion capacity
and buffer-collision guards pass. -/
theorem fastInsertFresh_base {c U V n_max : ℕ} (hnU : n_max ≤ U)
    {θ : SeedWhp c U n_max} {fs : FastState} {dict : State U}
    (hv : ValidFastState c U V n_max θ fs dict) {u : Fin U} {v : ℕ}
    (hv_lt : v < V)
    (hno_q : ∀ loc < fs.bktCount (feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val),
      fs.quotArr (fs.physSlot n_max
        (feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val) loc) ≠
        keyQuotient (bWhp n_max) u.val)
    (hX_lt : fs.bktCount (feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val) <
      totalLocalCoordsWhp n_max)
    (htop_pos : capFrontWhp n_max ≤
      fs.bktCount (feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val) →
      0 < fs.poolFreeTop)
    (hcur_lk_none : bufLookup (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp)
      (fpReducedKey c U n_max θ.fp u) = none)
    (hold_lk_none : fs.rebStage ≤ 3 →
      bufLookup (cTabWhp c) (bCharWhp n_max) (fs.buf fs.oldEp)
        (fpReducedKey c U n_max θ.fp u) = none)
    (hasFpCollision : Bool) :
    FastInsertFreshBase c U V n_max θ fs dict u v hasFpCollision := by
  have hv_max : v < max V 1 := hv_lt.trans_le (le_max_left V 1)
  set h1 := bktHash c U n_max θ.bkt
  set b := feistelBucket (bWhp n_max) h1 u.val
  set q_val := keyQuotient (bWhp n_max) u.val
  have hb : b < numBucketsWhp n_max := feistelBucket_lt _ _ _
  set X := fs.bktCount b
  set rKey := fpReducedKey c U n_max θ.fp u
  have hrk_lt : rKey < 2 ^ (cTabWhp c * bCharWhp n_max) := fpReducedKey_lt c U n_max θ.fp u
  set fsAlloc := fastInsertAlloc n_max b X fs
  set fsIns := fastInsertFresh c n_max b X q_val v rKey
    (fpOfSalt c U n_max θ.fp (fs.bktSalt b) u) (fs.liveSliceIdx b) hasFpCollision fsAlloc
  set p_new := fsAlloc.physSlot n_max b X
  have hfsIns_bkt : fsIns.bktCount = Function.update fs.bktCount b (X + 1) :=
    fastInsertFresh_eq (·.bktCount) _
  have hp_new_eq : fsIns.physSlot n_max b X = p_new := fastInsertFresh_eq (·.physSlot n_max b X) _
  have hfsIns_q : fsIns.quotArr = Function.update fs.quotArr p_new q_val :=
    fastInsertFresh_eq (·.quotArr) _
  have hfsIns_v : fsIns.valArr = Function.update fs.valArr p_new v :=
    fastInsertFresh_eq (·.valArr) _
  obtain ⟨hphys_pair, hpoolTop', hbp_val', hfree_lt', hbp_inj', hfree_inj', hdisj', hcons'⟩ :=
    pool_alloc_new hv.toCore hb htop_pos
  have hqv_pres : ∀ b' < numBucketsWhp n_max, ∀ loc < fs.bktCount b',
      fsIns.quotArr (fsIns.physSlot n_max b' loc) = fs.quotArr (fs.physSlot n_max b' loc) ∧
      fsIns.valArr (fsIns.physSlot n_max b' loc) = fs.valArr (fs.physSlot n_max b' loc) :=
    fun b' hb' loc hloc => by
      obtain ⟨hp_eq, hp_ne⟩ := hphys_pair b' hb' loc hloc
      rw [hp_eq]
      update_simp [hfsIns_q, hfsIns_v, hp_new_eq ▸ hp_ne] using ⟨rfl, rfl⟩
  have hq_new : fsIns.quotArr (fsIns.physSlot n_max b X) = q_val := by simp [hp_new_eq, hfsIns_q]
  have hv_new : fsIns.valArr (fsIns.physSlot n_max b X) = v := by simp [hp_new_eq, hfsIns_v]
  have hkv_pres : ∀ b' < numBucketsWhp n_max, ∀ loc < fs.bktCount b',
      fsIns.keyValAt c U n_max θ.bkt b' loc = fs.keyValAt c U n_max θ.bkt b' loc :=
    fun b' hb' loc hloc => congrArg (feistelReconstruct _ _ b') (hqv_pres b' hb' loc hloc).1
  have hkv_new : fsIns.keyValAt c U n_max θ.bkt b X = u.val := by
    dsimp only [FastState.keyValAt]
    rw [hq_new]
    exact feistelReconstruct_feistelBucket ..
  -- `rKey` does not collide with any existing buffered item (`2 ≤ fs.locState b' l'`)
  obtain ⟨-, -, curMap, hv_cur, hrel_cur⟩ := hv.bufCur_valid
  have hno_rk_cur : ∀ b' < numBucketsWhp n_max, ∀ l' < fs.bktCount b',
      fs.locState b' l' = 2 + fs.curEp → fs.rKeyAt c U n_max θ b' l' ≠ rKey :=
    (hrel_cur.1 rKey).mp ((hv_cur.lookup_eq hrk_lt).symm.trans hcur_lk_none)
  have hno_rk_old : ∀ b' < numBucketsWhp n_max, ∀ l' < fs.bktCount b',
      fs.locState b' l' = 2 + fs.oldEp → fs.rKeyAt c U n_max θ b' l' ≠ rKey := by
    have hbo := hv.bufOld_valid
    split_ifs at hbo with hle3
    · obtain ⟨-, -, oldMap, hv_old, hrel_old⟩ := hbo
      exact (hrel_old.1 rKey).mp ((hv_old.lookup_eq hrk_lt).symm.trans (hold_lk_none hle3))
    all_goals exact fun b' hb' l' hl' hst => absurd hst (hbo.1 b' hb' l' hl')
  have hlt_new : ∀ b' loc, loc < fsIns.bktCount b' ↔ loc < fs.bktCount b' ∨ (b' = b ∧ loc = X) :=
    fun _ _ => hfsIns_bkt ▸ lt_update_succ_iff
  have hdu_none : dict u = none := (hv.dict_map u).1.mpr hno_q
  refine
    { hfsIns_bkt, hno_rk_cur, hpoolTop', hbp_val', hfree_lt', hbp_inj', hfree_inj', hdisj', hcons'
      hfp_pres := fun salt b' hb' loc hloc => by
        dsimp only [FastState.fpAt]; rw [hkv_pres b' hb' loc hloc]
      hrk_pres := fun b' hb' loc hloc => by
        dsimp only [FastState.rKeyAt]; rw [hkv_pres b' hb' loc hloc]
      hfp_new := fun salt => by
        change fsIns.fpAt c U n_max θ salt b X = fpOfSalt c U n_max θ.fp salt u
        dsimp only [FastState.fpAt]
        rw [hkv_new]
        simp [fpOfSalt, u.isLt]
      hrk_new := by
        change fsIns.rKeyAt c U n_max θ b X = rKey
        dsimp only [FastState.rKeyAt]
        rw [hkv_new]
        simp [rKey, u.isLt]
      hno_rk_any := fun b' hb' l' hl' h2 => by
        have := hv.locState_active b' hb' l' hl'
        have hst_or : fs.locState b' l' = 2 + fs.curEp ∨ fs.locState b' l' = 2 + fs.oldEp := by
          rcases hv.curEp_or with hc | hc <;> (simp only [FastState.oldEp, hc]; omega)
        exact hst_or.elim (hno_rk_cur b' hb' l' hl') (hno_rk_old b' hb' l' hl')
      hqv_glob' := fun p => by
        rw [hfsIns_q, hfsIns_v]
        rcases eq_or_ne p p_new with rfl | hp
        · exact ⟨by simp [q_val, keyQuotient_lt_two_pow_quotBitsWhp hnU u], by simp [hv_max]⟩
        · simp [hp, hv.qv_global p]
      hbkt_le' := fun b' hb' => by
        rw [hfsIns_bkt, Function.update_apply]
        split_ifs
        · omega
        · exact hv.bktCount_le b' hb'
      hbkt_ge0' := fun b' hb' => by
        update_simp [hfsIns_bkt] using hv.bktCount_ge_zero b' hb'
      hact_item' := fun b' hb' l' hl' => by
        dsimp only
        rcases (hlt_new b' l').mp hl' with hlt | ⟨rfl, rfl⟩
        · rw [hkv_pres b' hb' l' hlt, (hqv_pres b' hb' l' hlt).1, (hqv_pres b' hb' l' hlt).2]
          exact hv.active_item b' hb' l' hlt
        · rw [hkv_new, hq_new, hv_new]
          exact ⟨u.isLt, rfl, rfl, hv_lt⟩
      hquot_inj' := fun b' hb' l₁ hl₁ l₂ hl₂ heq => by
        rcases (hlt_new b' l₁).mp hl₁ with hl₁' | ⟨hbb, rfl⟩ <;>
          rcases (hlt_new b' l₂).mp hl₂ with hl₂' | ⟨hbb', rfl⟩
        · exact hv.quot_inj b' hb' l₁ hl₁' l₂ hl₂'
            (by rwa [(hqv_pres b' hb' l₁ hl₁').1, (hqv_pres b' hb' l₂ hl₂').1] at heq)
        · subst hbb'
          exact absurd (by rwa [(hqv_pres b hb l₁ hl₁').1, hq_new] at heq) (hno_q l₁ hl₁')
        · subst hbb
          exact absurd (Eq.symm (by rwa [(hqv_pres b hb l₂ hl₂').1, hq_new] at heq)) (hno_q l₂ hl₂')
        · rfl
      hdict_map' := fun u' => by
        dsimp only
        set b' := feistelBucket (bWhp n_max) h1 u'.val
        set q' := keyQuotient (bWhp n_max) u'.val
        have hb' : b' < numBucketsWhp n_max := feistelBucket_lt _ _ _
        have hsome : ∀ v', Function.update dict u (some v) u' = some v' ↔
            ∃ loc < fsIns.bktCount b',
              fsIns.quotArr (fsIns.physSlot n_max b' loc) = q' ∧
              fsIns.valArr (fsIns.physSlot n_max b' loc) = v' := fun v' => by
          refine ⟨fun hupd => ?_, fun ⟨loc, hloc, hql, hvl⟩ => ?_⟩
          · rcases eq_or_ne u' u with rfl | hne
            · rw [Function.update_self, Option.some.injEq] at hupd
              exact ⟨X, (hlt_new b X).mpr (.inr ⟨rfl, rfl⟩), hq_new, hv_new.trans hupd⟩
            · rw [Function.update_of_ne hne] at hupd
              obtain ⟨loc, hlt, hql, hvl⟩ := ((hv.dict_map u').2 v').mp hupd
              exact ⟨loc, (hlt_new b' loc).mpr (.inl hlt),
                (hqv_pres b' hb' loc hlt).1.trans hql, (hqv_pres b' hb' loc hlt).2.trans hvl⟩
          · rcases (hlt_new b' loc).mp hloc with hlt | ⟨hbb, rfl⟩
            · have hdu' := ((hv.dict_map u').2 v').mpr
                ⟨loc, hlt, (hqv_pres b' hb' loc hlt).1 ▸ hql, (hqv_pres b' hb' loc hlt).2 ▸ hvl⟩
              rwa [Function.update_of_ne fun h => by cases (h ▸ hdu').symm.trans hdu_none]
            · rw [hbb, hq_new] at hql
              rw [hbb, hv_new] at hvl
              rw [Fin.ext (eq_of_feistelBucket_eq_of_keyQuotient_eq hbb hql.symm),
                Function.update_self, hvl]
        exact ⟨⟨fun hn loc hloc hql =>
            (by cases hn.symm.trans ((hsome _).mpr ⟨loc, hloc, hql, rfl⟩)),
          fun hall => Option.eq_none_iff_forall_ne_some.mpr fun v' h =>
            let ⟨loc, hloc, hql, _⟩ := (hsome v').mp h; hall loc hloc hql⟩, hsome⟩ }

/-- Invariant assembly shared by both branches of `fastInsertFresh`. Given the branch's live slice
of the target bucket `b` and its current-epoch buffer, the inserted state satisfies `CoreFastInv`,
every off-bucket `OvermarsBucketInv`, the target-bucket `PreOvermarsBucketInv`, and
`ValidEpochStage`: the new coordinate `(b, X)` gets the active state `1` or `2 + curEp`, never the
old-epoch tag, and the only slice that changes is the live slice of `b`. -/
theorem FastInsertFreshBase.spec_of_live_cur {c U V n_max : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {dict : State U}
    (hv : ValidFastState c U V n_max θ fs dict) {u : Fin U} {v : ℕ} {hasFpCollision : Bool}
    (hbase : FastInsertFreshBase c U V n_max θ fs dict u v hasFpCollision) :
    let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
    let X := fs.bktCount b
    let fsIns := fastInsertFresh c n_max b X (keyQuotient (bWhp n_max) u.val) v
      (fpReducedKey c U n_max θ.fp u) (fpOfSalt c U n_max θ.fp (fs.bktSalt b) u)
      (fs.liveSliceIdx b) hasFpCollision (fastInsertAlloc n_max b X fs)
    (∃ liveMap,
      ValidWhpSlice n_max (fsIns.liveInsCount b) (fsIns.slices (fs.liveSliceIdx b)) liveMap ∧
      SliceMapRel (fsIns.fpAt c U n_max θ (fs.bktSalt b) b)
        (fun loc => inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b)
          (fsIns.locState b loc) = true) (X + 1) liveMap) →
    (fsIns.buf fs.curEp).itemAlloc ≤ 2 * sMaxWhp c n_max →
    (fsIns.buf fs.curEp).nodeAlloc ≤ 1 + cTabWhp c * (fsIns.buf fs.curEp).itemAlloc →
    (∃ curMap, ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fsIns.buf fs.curEp) curMap ∧
      BufMapRel (numBucketsWhp n_max) (2 + fs.curEp) (Function.update fs.bktCount b (X + 1))
        fsIns.locState (fsIns.rKeyAt c U n_max θ) curMap) →
    CoreFastInv c U V n_max θ fsIns (Function.update dict u (some v)) ∧
    (∀ b' < numBucketsWhp n_max, b' ≠ b → OvermarsBucketInv c U n_max θ fsIns b') ∧
    PreOvermarsBucketInv c U n_max θ fsIns b ∧
    ValidEpochStage c U n_max θ fsIns ∧
    fsIns.epochClock = fs.epochClock := by
  obtain ⟨hfsIns_bkt, hfp_pres, hrk_pres, -, hrk_new, -, hno_rk_any, hqv_glob', hbkt_le',
    hbkt_ge0', hact_item', hquot_inj', hdict_map', hpoolTop', hbp_val', hfree_lt', hbp_inj',
    hfree_inj', hdisj', hcons'⟩ := hbase
  dsimp only at *
  have hep := hv.curEp_or
  set b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
  have hb : b < numBucketsWhp n_max := feistelBucket_lt _ _ _
  set X := fs.bktCount b
  set lIdx := fs.liveSliceIdx b
  set fsIns := fastInsertFresh c n_max b X (keyQuotient (bWhp n_max) u.val) v
    (fpReducedKey c U n_max θ.fp u) (fpOfSalt c U n_max θ.fp (fs.bktSalt b) u) lIdx
    hasFpCollision (fastInsertAlloc n_max b X fs)
  have hpres {α : Type} (f : FastState → α)
      (h : ∀ col, f (fastInsertFresh c n_max b X (keyQuotient (bWhp n_max) u.val) v
        (fpReducedKey c U n_max θ.fp u) (fpOfSalt c U n_max θ.fp (fs.bktSalt b) u) lIdx col
        (fastInsertAlloc n_max b X fs)) = f fs := by rintro (_ | _) <;> rfl) :
      f fsIns = f fs := h hasFpCollision
  obtain ⟨hbuf_old, hsl_off, hlic_le, hlic_off⟩ :
      fsIns.buf fs.oldEp = fs.buf fs.oldEp ∧ (∀ i ≠ lIdx, fsIns.slices i = fs.slices i) ∧
      fsIns.liveInsCount b ≤ fs.liveInsCount b + 1 ∧
      (∀ b' ≠ b, fsIns.liveInsCount b' = fs.liveInsCount b') := by
    cases hasFpCollision
    · exact ⟨rfl, fun _ hi => Function.update_of_ne hi _ _, (Function.update_self ..).le,
        fun _ hb' => Function.update_of_ne hb' _ _⟩
    · exact ⟨Function.update_of_ne (curEp_ne_oldEp hep).symm _ _, fun _ _ => rfl, Nat.le_succ _,
        fun _ _ => rfl⟩
  intro hlive_b hia hna hcur
  have hls_pres : ∀ b' < numBucketsWhp n_max, ∀ l' < fs.bktCount b',
      fsIns.locState b' l' = fs.locState b' l' := fun _ _ _ => fastInsertFresh_locState_of_lt
  have hls_new : fsIns.locState b X = if hasFpCollision then 2 + fs.curEp else 1 := by
    rw [fastInsertFresh_locState, ite_eq_left ⟨rfl, rfl⟩]
  obtain ⟨htag1, htag3, htag_old⟩ := fastInsertFresh_tag hep hasFpCollision
  have hlt_new : ∀ b' l', l' < fsIns.bktCount b' ↔ l' < fs.bktCount b' ∨ (b' = b ∧ l' = X) :=
    fun _ _ => hfsIns_bkt ▸ lt_update_succ_iff
  -- Every slice index other than the live slice of `b` is untouched.
  have hsl_pres : ∀ b' < numBucketsWhp n_max, ∀ r < 3, (b' = b → r ≠ fs.liveRole b) →
      fsIns.slices (3 * b' + r) = fs.slices (3 * b' + r) := fun b' _ r hr hne =>
    hsl_off _ fun heq => let ⟨h1, h2⟩ := sliceIdx_inj hr (hv.roles_valid b hb).1 heq; hne h1 h2
  have hom_sl : ∀ b' < numBucketsWhp n_max,
      fsIns.slices (fsIns.overmarsSliceIdx b') = fs.slices (fs.overmarsSliceIdx b') :=
    fun b' hb' =>
      let ⟨_, hor', hne'⟩ := hv.roles_valid b' hb'
      (hpres (·.overmarsSliceIdx b')).symm ▸ hsl_pres b' hb' _ hor' (· ▸ hne'.symm)
  have hlive : ∀ b' < numBucketsWhp n_max, ∃ liveMap,
      ValidWhpSlice n_max (fsIns.liveInsCount b') (fsIns.slices (fsIns.liveSliceIdx b'))
        liveMap ∧
      SliceMapRel (fsIns.fpAt c U n_max θ (fsIns.bktSalt b') b')
        (fun loc => inLiveTree fsIns.rebStage fsIns.oldEp (fsIns.rebDoneFlag b')
          (fsIns.locState b' loc) = true) (fsIns.bktCount b') liveMap := fun b' hb' => by
    rw [hpres (·.rebStage), hpres (·.oldEp), hpres (·.rebDoneFlag), hpres (·.bktSalt),
      hpres (·.liveSliceIdx), hfsIns_bkt]
    rcases eq_or_ne b' b with rfl | hbb
    · rwa [Function.update_self]
    obtain ⟨lm, hvl, hrl⟩ := hv.live_valid b' hb'
    rw [Function.update_of_ne hbb, hlic_off b' hbb,
      show fsIns.slices (fs.liveSliceIdx b') = fs.slices (fs.liveSliceIdx b') from
        hsl_pres b' hb' _ (hv.roles_valid b' hb').1 (absurd · hbb)]
    exact ⟨lm, hvl, hrl.congr (fun _ => hfp_pres _ b' hb' _)
      fun _ hlt => by rw [hls_pres b' hb' _ hlt]⟩
  refine ⟨
    { hth := hv.hth
      curEp_or := (hpres (·.curEp)).symm ▸ hep
      epochClock_lt := (hpres (·.epochClock)).symm ▸ hv.epochClock_lt
      rebStage_le := (hpres (·.rebStage)).symm ▸ hv.rebStage_le
      rebCollision_zero := (hpres (·.rebCollision)).symm ▸ hv.rebCollision_zero
      qv_global := hqv_glob'
      bktCount_le := hbkt_le'
      bktCount_ge_zero := hbkt_ge0'
      locState_active := fun b' hb' l' hl' => ((hlt_new b' l').mp hl').elim
        (fun hlt => hls_pres b' hb' l' hlt ▸ hv.locState_active b' hb' l' hlt)
        (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hls_new ▸ ⟨htag1, htag3⟩)
      locState_inactive := fun b' l' hnot => by
        rw [fastInsertFresh_locState, ite_eq_right fun ⟨h1, h2⟩ =>
          hnot ⟨h1 ▸ hb, (hlt_new b' l').mpr (.inr ⟨h1, h2⟩)⟩]
        exact hv.locState_inactive b' l' fun ⟨h1, h2⟩ => hnot ⟨h1, (hlt_new b' l').mpr (.inl h2)⟩
      active_item := hact_item'
      quot_inj := hquot_inj'
      dict_map := hdict_map'
      poolFreeTop_le := hpoolTop'
      backPtr_valid := hbp_val'
      freeStack_lt := hfree_lt'
      backPtr_inj := hbp_inj'
      freeStack_inj := hfree_inj'
      back_free_disj := hdisj'
      pool_conservation := hcons'
      roles_valid := by rw [hpres (·.liveRole), hpres (·.overmarsRole)]; exact hv.roles_valid
      bktSalt_lt := (hpres (·.bktSalt)).symm ▸ hv.bktSalt_lt
      live_fp_inj := fun b' hb' _ hl₁ _ hl₂ hin₁ hin₂ hfeq =>
        let ⟨_, _, hrl⟩ := hlive b' hb'
        hrl.inj hl₁ hl₂ hin₁ hin₂ hfeq
      live_valid := hlive
      rKey_buf_inj := fun b₁ hb₁ l₁ hl₁ b₂ hb₂ l₂ hl₂ h2₁ h2₂ hrkeq => by
        rcases (hlt_new b₁ l₁).mp hl₁ with hl1 | ⟨rfl, rfl⟩ <;>
          rcases (hlt_new b₂ l₂).mp hl₂ with hl2 | ⟨rfl, rfl⟩
        · exact hv.rKey_buf_inj b₁ hb₁ l₁ hl1 b₂ hb₂ l₂ hl2
            (hls_pres b₁ hb₁ l₁ hl1 ▸ h2₁) (hls_pres b₂ hb₂ l₂ hl2 ▸ h2₂)
            (by rwa [hrk_pres b₁ hb₁ l₁ hl1, hrk_pres b₂ hb₂ l₂ hl2] at hrkeq)
        · exact absurd (by rwa [hrk_pres b₁ hb₁ l₁ hl1, hrk_new] at hrkeq)
            (hno_rk_any b₁ hb₁ l₁ hl1 (hls_pres b₁ hb₁ l₁ hl1 ▸ h2₁))
        · exact absurd (Eq.symm (by rwa [hrk_new, hrk_pres b₂ hb₂ l₂ hl2] at hrkeq))
            (hno_rk_any b₂ hb₂ l₂ hl2 (hls_pres b₂ hb₂ l₂ hl2 ▸ h2₂))
        · exact ⟨rfl, rfl⟩
      bufCur_valid := by rw [hpres (·.curEp), hfsIns_bkt]; exact ⟨hia, hna, hcur⟩
      bufOld_valid := by
        have hbo := hv.bufOld_valid
        rw [hpres (·.rebStage), hpres (·.oldEp), hbuf_old, hfsIns_bkt]
        split_ifs at hbo ⊢
        · obtain ⟨hia_o, hna_o, oldMap, hv_o, hrel_o⟩ := hbo
          exact ⟨hia_o, hna_o, oldMap, hv_o,
            hrel_o.insert_skip (hls_new ▸ htag_old) hls_pres hrk_pres⟩
        all_goals exact ⟨fun b' hb' l' hl' => (lt_update_succ_iff.mp hl').elim
          (fun hlt => hls_pres b' hb' l' hlt ▸ hbo.1 b' hb' l' hlt)
          (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hls_new ▸ htag_old), hbo.2⟩ }, ?_, ?_, ?_,
    hpres (·.epochClock)⟩
  · intro b' hb' hne
    exact OvermarsBucketInv.of_eq_lt (hv.overmars_valid b' hb') (hpres (·.bktSalt b'))
      (fun loc hlt => hfp_pres _ b' hb' loc hlt) (hpres (·.rebStage)) (hpres (·.curEp))
      (hpres (·.rebDoneFlag b')) (fun loc hlt => hls_pres b' hb' loc hlt)
      (by rw [hfsIns_bkt, Function.update_of_ne hne]) (hlic_off b' hne)
      (hpres (·.overmarsActive b')) (hpres (·.overmarsCursor b'))
      (hpres (·.overmarsInsCount b')) (hom_sl b' hb')
  · dsimp only [PreOvermarsBucketInv]
    rw [hpres (·.overmarsActive), hpres (·.overmarsCursor), hpres (·.overmarsInsCount),
      hpres (·.bktSalt), hpres (·.rebStage), hpres (·.oldEp), hpres (·.rebDoneFlag),
      hfsIns_bkt, Function.update_self, hom_sl b hb]
    rcases hv.overmars_valid b hb with
      ⟨ha0, hlt5⟩ | ⟨ha1, h16, hcur, hlin, hins_om, omM, hvO, hrO⟩
    · exact Or.inl ⟨ha0, by omega⟩
    · exact Or.inr ⟨ha1, h16, by omega, by omega, by omega, omM, hvO, by
        rw [Nat.min_eq_right (by omega : fs.overmarsCursor b ≤ X + 1)]
        exact hrO.congr (fun loc hlt => hfp_pres _ b hb loc (hlt.trans hcur))
          (fun loc hlt => by rw [hls_pres b hb loc (hlt.trans hcur)])⟩
  · refine hv.stage_valid.fastInsertFresh hep rfl hfp_pres fun bc hbc => ?_
    obtain ⟨hlr', hor', hne'⟩ := hv.roles_valid bc hbc
    rw [hpres (·.rebSliceIdx)]
    exact hsl_pres bc hbc _ (by dsimp only [FastState.rebRole]; omega)
      fun h => by subst h; dsimp only [FastState.rebRole]; omega

end Cslib.DataStructure.Dictionary.SuccinctWhp

end
