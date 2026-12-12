/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpFastProb.WorkPotential
import CslibFrontier.DataStructure.Dictionary.SuccinctWhpModelTick.Stage2

/-!
# Bucket Bijection and Rebuild/Overmars Metadata Lemmas for `SuccinctWhpFastProb`

Internal cardinality, `rebScanSteps`, `ClearableBufTrie`, `overmarsStep`, and `bufDelete` helper
lemmas used across the `SuccinctWhpFastProb` proof submodules (not re-exported by
`SuccinctWhpFastProb`).
-/

public section

namespace Cslib.DataStructure.Dictionary.SuccinctWhp

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Finset

/-- Helper: every active coordinate `(b, loc)` (`b < M`, `loc < fs.bktCount b`) in `CoreFastInv`
yields a key `u : Fin U` in `Dictionary.dom dict` with bucket `b` and quotient
`fs.quotArr (fs.physSlot n_max b loc)`. -/
theorem CoreFastInv.mem_dom_of_loc {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {dict : State U} (hc : CoreFastInv c U V n_max θ fs dict)
    {b loc : ℕ} (hb : b < numBucketsWhp n_max) (hloc : loc < fs.bktCount b) :
    let u : Fin U := ⟨fs.keyValAt c U n_max θ.bkt b loc, (hc.active_item b hb loc hloc).1⟩
    u ∈ Dictionary.dom dict ∧
    feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val = b := by
  obtain ⟨hkv_lt, hfb, hq_eq, _⟩ := hc.active_item b hb loc hloc
  let u : Fin U := ⟨fs.keyValAt c U n_max θ.bkt b loc, hkv_lt⟩
  refine ⟨Dictionary.mem_dom_iff.mpr ⟨fs.valArr (fs.physSlot n_max b loc), ?_⟩, hfb⟩
  exact ((hc.dict_map u).2 _).mpr ⟨loc, hfb.symm ▸ hloc, hfb.symm ▸ hq_eq.symm, hfb.symm ▸ rfl⟩

/-- A salt separating the keys in a bucket also separates its occupied coordinates. -/
theorem CoreFastInv.injOn_fpAt_of_injOn_fpHash {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {dict : State U} (hc : CoreFastInv c U V n_max θ fs dict)
    {W : Finset (Fin U)} (hdom : (Dictionary.dom dict : Set (Fin U)) ⊆ W)
    {b : ℕ} (hb : b < numBucketsWhp n_max) {salt : Fin (sMaxWhp c n_max)}
    (hinj : Set.InjOn (fpHash c U n_max θ.fp salt) (W.filter
      (fun u => feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val = b) : Set (Fin U))) :
    Set.InjOn (fs.fpAt c U n_max θ salt b) (Set.Iio (fs.bktCount b)) := by
  let key (i : ℕ) (hi : i < fs.bktCount b) : Fin U :=
    ⟨fs.keyValAt c U n_max θ.bkt b i, (hc.active_item b hb i hi).1⟩
  have hmem (i : ℕ) (hi : i < fs.bktCount b) :
      key i hi ∈ W.filter (feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) ·.val = b) :=
    (hc.mem_dom_of_loc hb hi).elim fun hm hfb => mem_filter.mpr ⟨hdom hm, hfb⟩
  intro i hi j hj heq
  apply hc.injOn_keyValAt hb hi hj
  apply congrArg Fin.val (a₁ := key i hi) (a₂ := key j hj)
  apply hinj (hmem i hi) (hmem j hj)
  simpa [FastState.fpAt, salt.isLt, (hc.active_item b hb i hi).1,
    (hc.active_item b hb j hj).1, key] using heq

/-- In any `CoreFastInv` state, `fs.bktCount b` equals the exact number of keys in
`Dictionary.dom dict` hashing to Feistel bucket `b`. -/
theorem CoreFastInv.bktCount_eq_card_filter {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {dict : State U} (hc : CoreFastInv c U V n_max θ fs dict)
    {b : ℕ} (hb : b < numBucketsWhp n_max) :
    fs.bktCount b =
      #((Dictionary.dom dict).filter
        fun u => feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val = b) := by
  classical
  let S := (Dictionary.dom dict).filter
    fun u => feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val = b
  let toKey : (loc : Fin (fs.bktCount b)) → Fin U :=
    fun loc => ⟨fs.keyValAt c U n_max θ.bkt b loc.val, (hc.active_item b hb loc.val loc.isLt).1⟩
  have hmem (loc : Fin (fs.bktCount b)) : toKey loc ∈ S :=
    mem_filter.mpr (hc.mem_dom_of_loc hb loc.isLt)
  have hinj : Function.Injective toKey := fun l₁ l₂ heq =>
    Fin.ext (hc.injOn_keyValAt hb l₁.isLt l₂.isLt (congrArg Fin.val heq))
  have hsurj : ∀ u ∈ S, ∃ loc : Fin (fs.bktCount b), toKey loc = u := by
    intro u hu
    rw [mem_filter, Dictionary.mem_dom_iff] at hu
    obtain ⟨⟨v, hv⟩, hfb⟩ := hu
    obtain ⟨loc, hloc, hq_loc, _⟩ := ((hc.dict_map u).2 v).mp hv
    rw [hfb] at hloc hq_loc
    refine ⟨⟨loc, hloc⟩, Fin.ext ?_⟩
    dsimp only [toKey, FastState.keyValAt]
    rw [hq_loc, ← hfb]
    exact feistelReconstruct_feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
  exact (by simp : fs.bktCount b = #(univ : Finset (Fin (fs.bktCount b)))).trans
    (Finset.card_bij (fun loc _ => toKey loc) (fun loc _ => hmem loc)
      (fun _ _ _ _ h => hinj h) fun u hu => (hsurj u hu).elim fun loc hl => ⟨loc, mem_univ loc, hl⟩)

/-- When `fs.fpAt c U n_max θ fs.rebCandSalt b` is injective on all active Stage-2 coordinates of
bucket `b`, `rebScanSteps` never sets `rebCollision` to non-zero. -/
theorem rebScanSteps_rebCollision_eq_zero_of_inj {c U n_max b : ℕ}
    (hth : whpThreshold c ≤ n_max)
    (θ : SeedWhp c U n_max) (rem : ℕ) (fs : FastState)
    (hcoll0 : fs.rebCollision = 0)
    (hcnt_le : fs.bktCount b ≤ 3 * (slabScale n_max) ^ 12)
    (hins_ub : fs.rebInsCount + rem ≤ 8 * (slabScale n_max) ^ 12)
    (hinj_all : ∀ l₁ < fs.bktCount b, ∀ l₂ < fs.bktCount b,
      (fs.locState b l₁ = 1 ∨ fs.locState b l₁ = 2 + fs.oldEp) →
      (fs.locState b l₂ = 1 ∨ fs.locState b l₂ = 2 + fs.oldEp) →
      fs.fpAt c U n_max θ fs.rebCandSalt b l₁ = fs.fpAt c U n_max θ fs.rebCandSalt b l₂ →
      l₁ = l₂)
    (hreb0 : ∃ rebMap,
      ValidWhpSlice n_max fs.rebInsCount (fs.slices (fs.rebSliceIdx b)) rebMap ∧
      SliceMapRel (fs.fpAt c U n_max θ fs.rebCandSalt b)
        (fun loc => fs.locState b loc = 1 ∨ fs.locState b loc = 2 + fs.oldEp)
        (min (fs.bktCount b) fs.rebScanCursor) rebMap) :
    (rebScanSteps c U n_max θ b rem fs).rebCollision = 0 := by
  rcases rebScanSteps_spec hth θ rem fs hcoll0 hcnt_le hins_ub hreb0 with
    ⟨_, cur, _, _, hcur, htag, prev, hprev, htag', heq⟩ | ⟨_, _, _, hs, _⟩
  · exact (hprev.ne (hinj_all prev (hprev.trans hcur) cur hcur htag' htag heq)).elim
  · rw [hs]
    exact hcoll0

/-- `bufClearSteps k` on a `ClearableBufTrie` sets `nodeAlloc = max 1 (tr.nodeAlloc - k)`. -/
theorem ClearableBufTrie.clearSteps_nodeAlloc_eq :
    ∀ (k : ℕ) {tr : BufTrie}, ClearableBufTrie tr →
      (bufClearSteps k tr).nodeAlloc = max 1 (tr.nodeAlloc - k)
  | 0, _, hc => (Nat.max_eq_right hc.bounds.1).symm
  | k + 1, tr, hc => by
    obtain ⟨hc1, hna1⟩ := hc.clearOne_step
    dsimp only [bufClearSteps]
    rw [hc1.clearSteps_nodeAlloc_eq k, hna1]
    have := hc.bounds.1
    omega

theorem rebScanSteps_meta (c U n_max b : ℕ) (θ : SeedWhp c U n_max) :
    ∀ (k : ℕ) (s : FastState),
      (rebScanSteps c U n_max θ b k s).epochClock = s.epochClock ∧
      (rebScanSteps c U n_max θ b k s).curEp = s.curEp ∧
      (rebScanSteps c U n_max θ b k s).buf = s.buf ∧
      (rebScanSteps c U n_max θ b k s).rebStage = s.rebStage ∧
      (rebScanSteps c U n_max θ b k s).dirtyCount = s.dirtyCount ∧
      (rebScanSteps c U n_max θ b k s).dirtyIdx = s.dirtyIdx ∧
      (rebScanSteps c U n_max θ b k s).dirtyBuckets = s.dirtyBuckets ∧
      (rebScanSteps c U n_max θ b k s).rebCandSalt = s.rebCandSalt ∧
      (rebScanSteps c U n_max θ b k s).bktCount = s.bktCount := by
  intro k; induction k with
  | zero => intro s; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    intro s; dsimp only [rebScanSteps]
    split_ifs
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases btreeLookup (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
        (s.slices (s.rebSliceIdx b))
        (s.fpAt c U n_max θ s.rebCandSalt b s.rebScanCursor) <;> exact ih _
    · exact ih _

theorem rebScanSteps_cursor_of_zero (c U n_max b : ℕ) (θ : SeedWhp c U n_max) :
    ∀ (k : ℕ) (s : FastState),
      (rebScanSteps c U n_max θ b k s).rebCollision = 0 →
      (rebScanSteps c U n_max θ b k s).rebScanCursor = s.rebScanCursor + k := by
  intro k; induction k with
  | zero => intro s _; simp [rebScanSteps]
  | succ k ih =>
    intro s hcz; dsimp only [rebScanSteps] at hcz ⊢
    by_cases hsnz : s.rebCollision ≠ 0
    · rw [ite_eq_left hsnz] at hcz; exact absurd hcz hsnz
    rw [ite_eq_right hsnz] at hcz ⊢
    split_ifs at hcz ⊢
    · cases hlk : btreeLookup (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
        (s.slices (s.rebSliceIdx b))
        (s.fpAt c U n_max θ s.rebCandSalt b s.rebScanCursor)
      · rw [hlk] at hcz; dsimp only at hcz ⊢
        have h := ih _ hcz; dsimp only at h; omega
      · rw [hlk] at hcz
        cases k <;> simp [rebScanSteps] at hcz
    · have h := ih _ hcz; dsimp only at h; omega

private theorem overmarsScanSteps_meta (c U n_max b : ℕ) (θ : SeedWhp c U n_max) :
    ∀ (k : ℕ) (s : FastState),
      (overmarsScanSteps c U n_max θ b k s).epochClock = s.epochClock ∧
      (overmarsScanSteps c U n_max θ b k s).curEp = s.curEp ∧
      (overmarsScanSteps c U n_max θ b k s).buf = s.buf ∧
      (overmarsScanSteps c U n_max θ b k s).rebStage = s.rebStage ∧
      (overmarsScanSteps c U n_max θ b k s).stageCursor = s.stageCursor ∧
      (overmarsScanSteps c U n_max θ b k s).dirtyCount = s.dirtyCount ∧
      (overmarsScanSteps c U n_max θ b k s).dirtyIdx = s.dirtyIdx ∧
      (overmarsScanSteps c U n_max θ b k s).dirtyBuckets = s.dirtyBuckets ∧
      (overmarsScanSteps c U n_max θ b k s).rebCandSalt = s.rebCandSalt ∧
      (overmarsScanSteps c U n_max θ b k s).rebScanCursor = s.rebScanCursor := by
  intro k; induction k with
  | zero => intro s; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    intro s; dsimp only [overmarsScanSteps]; split_ifs <;> exact ih _

theorem overmarsStep_meta (c U n_max b : ℕ) (θ : SeedWhp c U n_max) (s : FastState) :
    (overmarsStep c U n_max θ b s).epochClock = s.epochClock ∧
    (overmarsStep c U n_max θ b s).curEp = s.curEp ∧
    (overmarsStep c U n_max θ b s).buf = s.buf ∧
    (overmarsStep c U n_max θ b s).rebStage = s.rebStage ∧
    (overmarsStep c U n_max θ b s).stageCursor = s.stageCursor ∧
    (overmarsStep c U n_max θ b s).dirtyCount = s.dirtyCount ∧
    (overmarsStep c U n_max θ b s).dirtyIdx = s.dirtyIdx ∧
    (overmarsStep c U n_max θ b s).dirtyBuckets = s.dirtyBuckets ∧
    (overmarsStep c U n_max θ b s).rebCandSalt = s.rebCandSalt ∧
    (overmarsStep c U n_max θ b s).rebScanCursor = s.rebScanCursor := by
  unfold overmarsStep overmarsAfterActivate
  dsimp only
  split_ifs <;> simp only [overmarsScanSteps_meta, and_self]

theorem overmarsStep_buf_curEp (c U n_max b : ℕ) (θ : SeedWhp c U n_max) (s : FastState) :
    (overmarsStep c U n_max θ b s).buf (overmarsStep c U n_max θ b s).curEp = s.buf s.curEp := by
  obtain ⟨_, h2, h3, _⟩ := overmarsStep_meta c U n_max b θ s
  rw [h3, h2]

theorem stageWorkRemaining_overmarsStep (c U n_max b : ℕ) (θ : SeedWhp c U n_max)
    (s : FastState) :
    stageWorkRemaining c n_max (overmarsStep c U n_max θ b s) =
      stageWorkRemaining c n_max s := by
  obtain ⟨_, h2, h3, h4, h5, h6, h7, _, h9, h10⟩ := overmarsStep_meta c U n_max b θ s
  exact stageWorkRemaining_eq_of_meta c n_max h4 h5 h6 h7 h9 h10
    (by dsimp only [FastState.oldEp]; rw [h3, h2])

theorem saltBoundAt_overmarsStep_iff (c U n_max b : ℕ) (θ : SeedWhp c U n_max)
    (W_keys : Finset (Fin U)) (s : FastState) :
    SaltBoundAt c U n_max θ W_keys (overmarsStep c U n_max θ b s) ↔
      SaltBoundAt c U n_max θ W_keys s := by
  obtain ⟨_, _, _, h4, _, h6, h7, h8, h9, _⟩ := overmarsStep_meta c U n_max b θ s
  simp only [SaltBoundAt, h4, h6, h7, h8, h9]

theorem bufDelete_everPresent (cTab bChar : ℕ) (tr : BufTrie) (rKey k : ℕ) :
    bufEverPresent cTab bChar (bufDelete cTab bChar tr rKey) k =
      bufEverPresent cTab bChar tr k := by
  dsimp only [bufDelete]
  cases bufWalk bChar tr.trieChild rKey cTab 0 0 with
  | none => rfl
  | some leaf => dsimp only; split_ifs <;> rfl


theorem ValidBufTrie.everPresent_of_map_some {cTab bChar k b loc : ℕ} {tr : BufTrie}
    {mapFn : ℕ → Option (ℕ × ℕ)} (hv : ValidBufTrie cTab bChar tr mapFn)
    (hk : k < 2 ^ (cTab * bChar)) (hm : mapFn k = some (b, loc)) :
    bufEverPresent cTab bChar tr k = true := by
  have hlk : bufLookup cTab bChar tr k = some (b, loc) := (hv.lookup_eq hk).trans hm
  dsimp only [bufLookup, bufEverPresent] at hlk ⊢
  cases hw : bufWalk bChar tr.trieChild k cTab 0 0 with
  | none => simp [hw] at hlk
  | some leaf => by_cases hz : tr.nodeLeafItem leaf = 0 <;> simp [hw, hz] at hlk ⊢

end Cslib.DataStructure.Dictionary.SuccinctWhp
