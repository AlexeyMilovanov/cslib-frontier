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
import Mathlib.Tactic.Positivity

/-!
# `fastInsert` Success and Clean-Window Preservation for `SuccinctWhpFastProb`

Internal proof (`fastInsert_some_and_clean_props`) showing `fastInsert` always returns `some fs1`
and maintains the clean-epoch buffer-allocation and rebuild-work invariants under `GoodSeedOnWindow`
(not re-exported by `SuccinctWhpFastProb`).
-/

public section

namespace Cslib.DataStructure.Dictionary.SuccinctWhp

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Finset
open scoped BigOperators

private theorem not_mem_dom_of_bufLookup_some {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {W_keys : Finset (Fin U)} {fs : FastState} {dict : State U}
    (hc : CoreFastInv c U V n_max θ fs dict) {u : Fin U} (hu_ndom : u ∉ Dictionary.dom dict)
    (hdom_sub : (Dictionary.dom dict : Set (Fin U)) ⊆ (W_keys : Set (Fin U))) (hu_W : u ∈ W_keys)
    (hinj_rkey : Set.InjOn (fpReducedKey c U n_max θ.fp) (W_keys : Set (Fin U)))
    {tr : BufTrie} {m : ℕ → Option (ℕ × ℕ)} {st_tag : ℕ}
    (hv_tr : ValidBufTrie (cTabWhp c) (bCharWhp n_max) tr m)
    (hrel : BufMapRel (numBucketsWhp n_max) st_tag fs.bktCount fs.locState
      (fs.rKeyAt c U n_max θ) m)
    (hlk_some :
      (bufLookup (cTabWhp c) (bCharWhp n_max) tr (fpReducedKey c U n_max θ.fp u)).isSome = true) :
    False := by
  have hrk_lt := fpReducedKey_lt c U n_max θ.fp u
  obtain ⟨⟨b', l'⟩, hlk⟩ := Option.isSome_iff_exists.mp hlk_some
  rw [hv_tr.lookup_eq hrk_lt] at hlk
  obtain ⟨hb', hl', _, hrk_eq⟩ := (hrel.2 _ b' l').mp hlk
  obtain ⟨hm', _⟩ := hc.mem_dom_of_loc hb' hl'
  let u' : Fin U := ⟨fs.keyValAt c U n_max θ.bkt b' l', (hc.active_item b' hb' l' hl').1⟩
  have hrk_u' : fpReducedKey c U n_max θ.fp u' = fpReducedKey c U n_max θ.fp u := by
    simpa only [FastState.rKeyAt, u'.isLt, ↓reduceDIte, u'] using hrk_eq
  exact hu_ndom (hinj_rkey (hdom_sub hm') hu_W hrk_u' ▸ hm')

theorem fastInsert_some_and_clean_props {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {W_keys W_ins BadIns : Finset (Fin U)} {fs : FastState} {dict : State U}
    (hcw : CleanWindowFast c U V n_max θ W_keys BadIns fs dict)
    {u : Fin U} {v : ℕ} (hval : Dynamic.valid V n_max dict (.insert u v))
    (hu_ins : u ∈ W_ins)
    (hdom_sub : (Dictionary.dom dict : Set (Fin U)) ⊆ (W_keys : Set (Fin U)))
    (hu_W : u ∈ W_keys)
    (hinj_rkey : Set.InjOn (fpReducedKey c U n_max θ.fp) (W_keys : Set (Fin U)))
    (hbal_nxt : BalancedBuckets U n_max (bktHash c U n_max θ.bkt)
      (Dictionary.dom (Dynamic.step dict (.insert u v)).1))
    (hbad_def : ∀ x ∈ W_ins,
      (∃ y ∈ W_keys.filter (fun w =>
        feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) w.val =
          feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) x.val),
        x ≠ y ∧ ∃ salt : Fin (sMaxWhp c n_max),
          fpHash c U n_max θ.fp salt x = fpHash c U n_max θ.fp salt y) →
      x ∈ BadIns)
    (hbad_lt : #BadIns < 2 * sMaxWhp c n_max) :
    ∃ fs1,
      fastInsert c U n_max θ fs u v = some fs1 ∧
      fs1.epochClock = fs.epochClock ∧
      (fs1.buf fs1.curEp).itemAlloc ≤
        #(BadIns.filter fun x =>
          bufEverPresent (cTabWhp c) (bCharWhp n_max) (fs1.buf fs1.curEp)
            (fpReducedKey c U n_max θ.fp x)) ∧
      stageWorkRemaining c n_max fs1 = stageWorkRemaining c n_max fs ∧
      SaltBoundAt c U n_max θ W_keys fs1 := by
  have hv := hcw.valid
  have hc := hv.toCore
  set h1 := bktHash c U n_max θ.bkt
  set b := feistelBucket (bWhp n_max) h1 u.val
  have hb : b < numBucketsWhp n_max := feistelBucket_lt (bWhp n_max) h1 u.val
  unfold fastInsert fastInsertAlloc fastInsertFresh
  dsimp only
  cases hfl : fastFindLoc c U n_max θ fs u with
  | some loc =>
    refine ⟨_, rfl, (overmarsStep_meta c U n_max b θ _).1, ?_, ?_, ?_⟩
    · rw [overmarsStep_buf_curEp]; exact hcw.buf_alloc
    · rw [stageWorkRemaining_overmarsStep]; rfl
    · exact (saltBoundAt_overmarsStep_iff ..).mpr hcw.salt_bound
  | none =>
    dsimp only
    have hfl_sp : dict u = none := by simpa only [hfl] using hv.fastFindLoc_spec u
    have hu_ndom : u ∉ Dictionary.dom dict := Dictionary.notMem_dom_iff.mpr hfl_sp
    -- 1. Guard 1 (`totalLocalCoordsWhp n_max ≤ X ∨ (cf ≤ X ∧ fs.poolFreeTop = 0)`) is false:
    have hg1 : ¬(totalLocalCoordsWhp n_max ≤ fs.bktCount b ∨
        (capFrontWhp n_max ≤ fs.bktCount b ∧ fs.poolFreeTop = 0)) := by
      set dict' := (Dynamic.step dict (.insert u v)).1
      have hdom' : Dictionary.dom dict' = insert u (Dictionary.dom dict) :=
        Dictionary.dom_insert dict u v
      have hcard_dom' : #(Dictionary.dom dict') ≤ n_max := by
        simpa [hdom', Finset.card_insert_of_notMem hu_ndom, hfl_sp, Nat.lt_succ_iff] using hval.1
      let X' : Fin (numBucketsWhp n_max) → ℕ :=
        fun b' => #((Dictionary.dom dict').filter fun w =>
          feistelBucket (bWhp n_max) h1 w.val = b'.val)
      have hX'_eq (b' : Fin (numBucketsWhp n_max)) :
          X' b' = if b'.val = b then fs.bktCount b + 1 else fs.bktCount b'.val := by
        dsimp only [X']
        rw [hdom', Finset.filter_insert]
        by_cases hbb : b = b'.val
        · rw [ite_eq_left hbb, Finset.card_insert_of_notMem
            (fun hm => hu_ndom (mem_filter.mp hm).1), ite_eq_left hbb.symm, ← hbb,
            hc.bktCount_eq_card_filter hb]
        · rw [ite_eq_right hbb, ite_eq_right (Ne.symm hbb), hc.bktCount_eq_card_filter b'.isLt]
      have hsum_X' : ∑ b', X' b' = #(Dictionary.dom dict') := by
        rw [card_eq_sum_card_fiberwise (t := univ)
          (f := fun w => (⟨_, feistelBucket_lt (bWhp n_max) h1 w.val⟩ : Fin (numBucketsWhp n_max)))
          fun _ _ => mem_univ _]
        exact Fintype.sum_congr _ _ fun b' => by simp [X', Fin.ext_iff]
      obtain ⟨hcb_lt, _, hpool_le⟩ := sum_sub_capFront_le_poolSize hc.hth X'
        (hsum_X'.trans_le hcard_dom')
        (fun b' => hsum_X' ▸ (hbal_nxt b').1) (fun b' => hsum_X' ▸ (hbal_nxt b').2)
      have hb_cb := hcb_lt ⟨b, hb⟩
      rw [hX'_eq ⟨b, hb⟩, ite_eq_left rfl] at hb_cb
      have hcb_pos : 0 < capBackWhp n_max := by
        unfold capBackWhp; have := slabScale_pos n_max; positivity
      rintro (hge | ⟨hcf_le, htop0⟩)
      · unfold totalLocalCoordsWhp at hge; omega
      · have hsum_add1 :
            (∑ b' ∈ range (numBucketsWhp n_max), (fs.bktCount b' - capFrontWhp n_max)) + 1 =
              ∑ b' : Fin (numBucketsWhp n_max), (X' b' - capFrontWhp n_max) := by
          rw [← Fin.sum_univ_eq_sum_range]
          have hpt (b' : Fin (numBucketsWhp n_max)) :
              X' b' - capFrontWhp n_max =
                (fs.bktCount b'.val - capFrontWhp n_max) + (if b' = ⟨b, hb⟩ then 1 else 0) := by
            rcases eq_or_ne b' ⟨b, hb⟩ with rfl | hbb
            · simp only [hX'_eq, ↓reduceIte]; omega
            · simp [hX'_eq, hbb, Fin.ext_iff.not.mp hbb]
          simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have := hc.pool_conservation
        omega
    rw [ite_eq_right hg1]
    -- 2. Guard 2 (Stage-1 `rKey` collision in `buf curEp` or `buf oldEp`) is false:
    set rKey := fpReducedKey c U n_max θ.fp u
    have hrk_lt : rKey < 2 ^ (cTabWhp c * bCharWhp n_max) := fpReducedKey_lt c U n_max θ.fp u
    have hg2 : ¬((bufLookup (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) rKey).isSome = true ∨
        (fs.rebStage ≤ 3 ∧
          (bufLookup (cTabWhp c) (bCharWhp n_max) (fs.buf fs.oldEp) rKey).isSome = true)) := by
      rintro (hcur_some | ⟨hs3, hold_some⟩)
      · obtain ⟨_, _, cm, hvc, hrc⟩ := hc.bufCur_valid
        exact not_mem_dom_of_bufLookup_some hc hu_ndom hdom_sub hu_W hinj_rkey hvc hrc hcur_some
      · obtain ⟨_, _, om, hvo, hro⟩ := ite_eq_left hs3 ▸ hc.bufOld_valid
        exact not_mem_dom_of_bufLookup_some hc hu_ndom hdom_sub hu_W hinj_rkey hvo hro hold_some
    rw [ite_eq_right hg2]
    -- 3. Guard 3 (`2 * sMaxWhp ≤ itemAlloc`) is false since `itemAlloc ≤ #BadIns`:
    have hia_lt : (fs.buf fs.curEp).itemAlloc < 2 * sMaxWhp c n_max :=
      hcw.buf_alloc.trans_lt ((Finset.card_filter_le _ _).trans_lt hbad_lt)
    have hg3 : ¬((btreeLookup (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
        (fs.slices (fs.liveSliceIdx b)) (fpOfSalt c U n_max θ.fp (fs.bktSalt b) u)).isSome = true ∧
        (!bufEverPresent (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) rKey) = true ∧
        2 * sMaxWhp c n_max ≤ (fs.buf fs.curEp).itemAlloc) := by
      rintro ⟨_, _, hge⟩; omega
    rw [ite_eq_right hg3]
    -- Now `fastInsert` returns `some (overmarsStep ... fsInserted)`.
    have hne_ep : fs.oldEp ≠ fs.curEp := by
      dsimp only [FastState.oldEp]; rcases hc.curEp_or with h | h <;> omega
    by_cases hfpc : (btreeLookup (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
        (fs.slices (fs.liveSliceIdx b)) (fpOfSalt c U n_max θ.fp (fs.bktSalt b) u)).isSome = true
    · rw [ite_eq_left hfpc]
      refine ⟨_, rfl, (overmarsStep_meta c U n_max b θ _).1, ?_, ?_,
        (saltBoundAt_overmarsStep_iff ..).mpr hcw.salt_bound⟩
      · rw [overmarsStep_buf_curEp]
        simp only [Function.update_self]
        have hu_bad : u ∈ BadIns := by
          obtain ⟨lm, hvl, hrl⟩ := hc.live_valid b hb
          have hs_b := hc.bktSalt_lt b hb
          obtain ⟨loc_v, hlk⟩ := Option.isSome_iff_exists.mp hfpc
          rw [hvl.lookup_eq hc.hth (hv.liveInsCount_le hb) (fpOfSalt_lt θ.fp _ u)] at hlk
          obtain ⟨hlv, _, hfp_v⟩ := (hrl.2 _ loc_v).mp hlk
          obtain ⟨hm_v, hfb_v⟩ := hc.mem_dom_of_loc hb hlv
          let y : Fin U := ⟨fs.keyValAt c U n_max θ.bkt b loc_v, (hc.active_item b hb loc_v hlv).1⟩
          refine hbad_def u hu_ins ⟨y, mem_filter.mpr ⟨hdom_sub hm_v, hfb_v⟩,
            fun h => hu_ndom (h ▸ hm_v), ⟨fs.bktSalt b, hs_b⟩, ?_⟩
          simpa [fpOfSalt, FastState.fpAt, hs_b, y.isLt, y] using hfp_v.symm
        obtain ⟨_, _, _, hvc, _⟩ := hc.bufCur_valid
        have hins := hvc.insert_spec (b := b) (loc := fs.bktCount b) hrk_lt
        set tr' := bufInsert (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) rKey b (fs.bktCount b)
        let filt (t : BufTrie) := BadIns.filter fun x =>
          bufEverPresent (cTabWhp c) (bCharWhp n_max) t (fpReducedKey c U n_max θ.fp x)
        have hsub_ev : filt (fs.buf fs.curEp) ⊆ filt tr' := fun x hx => by
          obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
          exact mem_filter.mpr
            ⟨hx1, by rw [hins.2.2.2.2.1 _ (fpReducedKey_lt c U n_max θ.fp x), hx2, ite_self]⟩
        by_cases hev : bufEverPresent (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) rKey = true
        · rw [(hins.2.2.2.2.2.1 hev).2]
          exact hcw.buf_alloc.trans (Finset.card_le_card hsub_ev)
        · have hu_nin : u ∉ filt (fs.buf fs.curEp) := fun hm => hev (mem_filter.mp hm).2
          have hu_in' : u ∈ filt tr' :=
            mem_filter.mpr ⟨hu_bad, by rw [hins.2.2.2.2.1 _ hrk_lt, ite_eq_left rfl]⟩
          calc tr'.itemAlloc
              ≤ (fs.buf fs.curEp).itemAlloc + 1 := by rw [hins.2.2.2.1]; split_ifs; omega
            _ ≤ #(filt (fs.buf fs.curEp)) + 1 := Nat.add_le_add_right hcw.buf_alloc 1
            _ = #(insert u (filt (fs.buf fs.curEp))) := (Finset.card_insert_of_notMem hu_nin).symm
            _ ≤ #(filt tr') := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hu_in', hsub_ev⟩)
      · rw [stageWorkRemaining_overmarsStep]
        exact stageWorkRemaining_eq_of_meta c n_max rfl rfl rfl rfl rfl rfl (by
          change (Function.update fs.buf fs.curEp _ fs.oldEp).nodeAlloc = _
          rw [Function.update_of_ne hne_ep])
    · rw [ite_eq_right hfpc]
      refine ⟨_, rfl, (overmarsStep_meta c U n_max b θ _).1, ?_,
        stageWorkRemaining_overmarsStep .., (saltBoundAt_overmarsStep_iff ..).mpr hcw.salt_bound⟩
      rw [overmarsStep_buf_curEp]
      exact hcw.buf_alloc

end Cslib.DataStructure.Dictionary.SuccinctWhp
