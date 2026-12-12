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
import CslibFrontier.Tactic.UpdateSimp

/-!
# Epoch Rebuild Stages 0 and 1 (Flag Reset and Dirty-Bucket Collection)

Internal correctness proofs for `epochTickStage0` and `epochTickStage1`
[BenderFarachColtonKuszmaulKuszmaul2024].

## Main results

* `Cslib.DataStructure.Dictionary.SuccinctWhp.epochTickStage0_spec`: Stage 0 preserves
  `CoreFastInv` and `OvermarsBucketInv` and restores `ValidEpochStage`.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.epochTickStage1_spec`: Stage 1 preserves
  `CoreFastInv` and `OvermarsBucketInv` and restores `ValidEpochStage`.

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

/-- Stage-0 tick clears `rebQueued` and `rebDoneFlag` across `buf oldEp` slots. -/
theorem epochTickStage0_spec {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {dict : State U}
    (hc : CoreFastInv c U V n_max θ fs dict)
    (hom : ∀ b < numBucketsWhp n_max, OvermarsBucketInv c U n_max θ fs b)
    (hs0 : fs.rebStage = 0)
    (hpre : ValidEpochStagePreTick c U n_max θ fs) :
    let fs1 := epochTickStage0 fs
    CoreFastInv c U V n_max θ fs1 dict ∧
    (∀ b < numBucketsWhp n_max, OvermarsBucketInv c U n_max θ fs1 b) ∧
    ValidEpochStage c U n_max θ fs1 ∧
    fs1.epochClock = fs.epochClock := by
  simp only [ValidEpochStagePreTick, hs0, ↓reduceIte] at hpre
  obtain ⟨hsc_le, hzero0⟩ := hpre
  let oldTr := fs.buf fs.oldEp
  have hbo := hc.bufOld_valid
  simp only [hs0, Nat.reduceLeDiff, ↓reduceIte] at hbo
  have hinL_eq : ∀ stg, (stg = 0 ∨ stg = 1) → ∀ (df : ℕ → ℕ) b,
      inLiveTree stg fs.oldEp (df b) = inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) := by
    intro stg hstg df b; funext st
    rcases hstg with rfl | rfl <;> simp [inLiveTree, hs0]
  -- Entering Stage 1 once the flags of every slot of `oldTr` are cleared.
  have henter : ∀ rq df : ℕ → ℕ,
      (∀ id < oldTr.itemAlloc, ∀ b' loc', bufCheckSlot oldTr id = some (b', loc') →
        rq b' = 0 ∧ df b' = 0) →
      let fs1 : FastState := { fs with
        rebQueued := rq, rebDoneFlag := df, rebStage := 1, stageCursor := 0, dirtyCount := 0 }
      CoreFastInv c U V n_max θ fs1 dict ∧
      (∀ b < numBucketsWhp n_max, OvermarsBucketInv c U n_max θ fs1 b) ∧
      ValidEpochStage c U n_max θ fs1 ∧ fs1.epochClock = fs.epochClock := by
    intro rq df hz
    refine step_of_inLiveTree_eq hc hom hc.epochClock_lt (Nat.le_add_left 1 4)
      hc.rebCollision_zero
      rfl (fun _ _ => rfl)
      (fun _ _ => rfl) (fun b _ loc _ => congrFun (hinL_eq 1 (Or.inr rfl) _ b) _)
      (by dsimp only; exact hbo) ?_ rfl
    simp only [ValidEpochStage, Nat.reduceEqDiff, ↓reduceIte]
    exact ⟨Nat.zero_le _, le_rfl, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun id hid b' loc' hc' => Or.inl (hz id hid b' loc' hc'),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  -- Continuing Stage 0 with the flags of the slots below the cursor `sc` cleared.
  have hcont : ∀ (rq df : ℕ → ℕ) (sc : ℕ), sc ≤ oldTr.itemAlloc →
      (∀ id < sc, ∀ b' loc', bufCheckSlot oldTr id = some (b', loc') →
        rq b' = 0 ∧ df b' = 0) →
      let fs1 : FastState := { fs with rebQueued := rq, rebDoneFlag := df, stageCursor := sc }
      CoreFastInv c U V n_max θ fs1 dict ∧
      (∀ b < numBucketsWhp n_max, OvermarsBucketInv c U n_max θ fs1 b) ∧
      ValidEpochStage c U n_max θ fs1 ∧ fs1.epochClock = fs.epochClock := by
    intro rq df sc hsc hz
    refine step_of_inLiveTree_eq hc hom hc.epochClock_lt hc.rebStage_le hc.rebCollision_zero
      rfl (fun _ _ => rfl)
      (fun _ _ => rfl) (fun b _ loc _ => congrFun (hinL_eq fs.rebStage (Or.inl hs0) _ b) _)
      hc.bufOld_valid ?_ rfl
    dsimp only [ValidEpochStage]; rw [ite_eq_left hs0]
    exact ⟨hsc, hz⟩
  dsimp only [epochTickStage0]
  by_cases hlt : fs.stageCursor < oldTr.itemAlloc
  · rw [ite_eq_left hlt]
    cases hchk : bufCheckSlot oldTr fs.stageCursor with
    | some bloc =>
      rcases bloc with ⟨b₀, loc₀⟩
      dsimp only
      have hzero_next : ∀ id < fs.stageCursor + 1, ∀ b' loc',
          bufCheckSlot oldTr id = some (b', loc') →
          Function.update fs.rebQueued b₀ 0 b' = 0 ∧
          Function.update fs.rebDoneFlag b₀ 0 b' = 0 := by
        intro id hid b' loc' hc'
        by_cases hbb : b' = b₀
        · simp [hbb]
        · rw [Function.update_of_ne hbb, Function.update_of_ne hbb]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hid with hid' | rfl
          · exact hzero0 id hid' b' loc' hc'
          · exact absurd (Prod.mk.inj (Option.some.inj (hc'.symm.trans hchk))).1 hbb
      split_ifs with hdone
      · exact henter _ _ fun id hid => hzero_next id (hid.trans_le hdone)
      · exact hcont _ _ _ (Nat.lt_of_not_le hdone).le hzero_next
    | none =>
      dsimp only
      have hzero_next : ∀ id < fs.stageCursor + 1, ∀ b' loc',
          bufCheckSlot oldTr id = some (b', loc') →
          fs.rebQueued b' = 0 ∧ fs.rebDoneFlag b' = 0 := fun id hid b' loc' hc' =>
        (Nat.lt_succ_iff_lt_or_eq.mp hid).elim (fun hid' => hzero0 id hid' b' loc' hc')
          fun h => by simp [h, hchk] at hc'
      split_ifs with hdone
      · exact henter _ _ fun id hid => hzero_next id (hid.trans_le hdone)
      · exact hcont _ _ _ (Nat.lt_of_not_le hdone).le hzero_next
  · rw [ite_eq_right hlt]
    exact henter _ _ fun id hid => hzero0 id (hid.trans_le (Nat.le_of_not_lt hlt))

private theorem epochTickStage1Finish_spec {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {s : FastState} {dict : State U}
    (hc : CoreFastInv c U V n_max θ s dict)
    (hom : ∀ b < numBucketsWhp n_max, OvermarsBucketInv c U n_max θ s b)
    (hs1 : s.rebStage = 1)
    (hdc_le : s.dirtyCount ≤ (s.buf s.oldEp).itemAlloc)
    (hd_props : ∀ j < s.dirtyCount,
      s.dirtyBuckets j < numBucketsWhp n_max ∧
      s.rebQueued (s.dirtyBuckets j) = 1 ∧
      s.rebDoneFlag (s.dirtyBuckets j) = 0)
    (hd_inj : ∀ j₁ < s.dirtyCount, ∀ j₂ < s.dirtyCount,
      s.dirtyBuckets j₁ = s.dirtyBuckets j₂ → j₁ = j₂)
    (hall_queued : ∀ id < (s.buf s.oldEp).itemAlloc, ∀ b loc,
      bufCheckSlot (s.buf s.oldEp) id = some (b, loc) →
        ∃ j < s.dirtyCount, s.dirtyBuckets j = b) :
    let fs1 := epochTickStage1Finish s
    CoreFastInv c U V n_max θ fs1 dict ∧
    (∀ b < numBucketsWhp n_max, OvermarsBucketInv c U n_max θ fs1 b) ∧
    ValidEpochStage c U n_max θ fs1 ∧
    fs1.epochClock = s.epochClock := by
  have hbo := hc.bufOld_valid
  simp only [hs1, Nat.reduceLeDiff, ↓reduceIte] at hbo
  have ⟨hia_o, hna_o, oldMap, hv_o, hrel_o⟩ := hbo
  have hold_dirty : ∀ b < numBucketsWhp n_max, ∀ loc < s.bktCount b,
      s.locState b loc = 2 + s.oldEp → ∃ j < s.dirtyCount, s.dirtyBuckets j = b := by
    intro b hb loc hloc hst
    obtain ⟨id, hid, hchk⟩ :=
      hv_o.exists_checkSlot_of_map_some ((hrel_o.2 _ b loc).mpr ⟨hb, hloc, hst, rfl⟩)
    exact hall_queued id hid b loc hchk
  dsimp only [epochTickStage1Finish]
  by_cases hdc0 : s.dirtyCount = 0
  · rw [ite_eq_left hdc0]
    have hno_old : ∀ b < numBucketsWhp n_max, ∀ loc < s.bktCount b,
        s.locState b loc ≠ 2 + s.oldEp := fun b hb loc hloc hst =>
      let ⟨j, hj, _⟩ := hold_dirty b hb loc hloc hst
      Nat.not_lt_zero j (hdc0 ▸ hj)
    refine step_of_inLiveTree_eq hc hom hc.epochClock_lt
      (Nat.le_add_left 3 2) hc.rebCollision_zero rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (fun b hb loc hloc => by
        change inLiveTree 3 s.oldEp (s.rebDoneFlag b) (s.locState b loc) =
          inLiveTree s.rebStage s.oldEp (s.rebDoneFlag b) (s.locState b loc)
        simp [inLiveTree, hs1, hno_old b hb loc hloc])
      (by
        simp only [FastState.oldEp, Nat.reduceLeDiff, ↓reduceIte]
        exact hbo) ?_ rfl
    simp only [ValidEpochStage, Nat.reduceEqDiff, ↓reduceIte]
    exact ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · rw [ite_eq_right hdc0]
    have hdc_pos : 0 < s.dirtyCount := Nat.pos_of_ne_zero hdc0
    set b0 := s.dirtyBuckets 0
    have hb0 : b0 < numBucketsWhp n_max := (hd_props 0 hdc_pos).1
    set rIdx0 := s.rebSliceIdx b0
    obtain ⟨hlr0, hor0, hne0⟩ := hc.roles_valid b0 hb0
    have hrr0 : s.rebRole b0 < 3 ∧ s.rebRole b0 ≠ s.liveRole b0 ∧
        s.rebRole b0 ≠ s.overmarsRole b0 := by
      dsimp only [FastState.rebRole]; omega
    have hne : ∀ b < numBucketsWhp n_max,
        s.liveSliceIdx b ≠ rIdx0 ∧ s.overmarsSliceIdx b ≠ rIdx0 := by
      intro b hb
      dsimp only [FastState.liveSliceIdx, FastState.overmarsSliceIdx, rIdx0,
        FastState.rebSliceIdx]
      by_cases hbb : b = b0
      · subst hbb; omega
      · exact ⟨fun heq => hbb (sliceIdx_inj (hc.roles_valid b hb).1 hrr0.1 heq).1,
          fun heq => hbb (sliceIdx_inj (hc.roles_valid b hb).2.1 hrr0.1 heq).1⟩
    refine step_of_inLiveTree_eq hc hom hc.epochClock_lt
      (Nat.le_add_left 2 3) rfl rfl
      (fun b hb => Function.update_of_ne (hne b hb).1 _ _)
      (fun b hb => Function.update_of_ne (hne b hb).2 _ _)
      (fun b hb loc hloc => by
        change inLiveTree 2 s.oldEp (s.rebDoneFlag b) (s.locState b loc) =
          inLiveTree s.rebStage s.oldEp (s.rebDoneFlag b) (s.locState b loc)
        by_cases hst : s.locState b loc = 2 + s.oldEp
        · obtain ⟨j, hj, rfl⟩ := hold_dirty b hb loc hloc hst
          simp [inLiveTree, hs1, hst, (hd_props j hj).2.2]
        · simp [inLiveTree, hs1, hst])
      (by
        simp only [FastState.oldEp, Nat.reduceLeDiff, ↓reduceIte]
        exact hbo) ?_ rfl
    simp only [ValidEpochStage, Nat.reduceEqDiff, ↓reduceIte]
    refine ⟨hdc_le.trans hia_o, hdc_pos, fun j hj => (hd_props j hj).1, hd_inj,
      fun j hj => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => (hd_props j hj).2.2⟩,
      hold_dirty, fun _ => ⟨Or.inl ⟨trivial, trivial⟩,
        fun _ hl => absurd (hl.trans_le (Nat.min_le_right _ _)) (Nat.not_lt_zero _),
        fun _ => none, ?_, SliceMapRel.empty_of_not _ _ _ fun _ h =>
          absurd (h.trans_le (Nat.min_le_right _ _)) (Nat.not_lt_zero _)⟩⟩
    simpa only [rIdx0, b0, FastState.rebSliceIdx, FastState.rebRole, Function.update_self,
      resetBTreeSlice] using validWhpSlice_zero n_max 0 _

/-- Stage-1 tick collects distinct dirty buckets from `buf oldEp` into `dirtyBuckets`. -/
theorem epochTickStage1_spec {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {dict : State U}
    (hc : CoreFastInv c U V n_max θ fs dict)
    (hom : ∀ b < numBucketsWhp n_max, OvermarsBucketInv c U n_max θ fs b)
    (hs1 : fs.rebStage = 1)
    (hpre : ValidEpochStagePreTick c U n_max θ fs) :
    let fs1 := epochTickStage1 fs
    CoreFastInv c U V n_max θ fs1 dict ∧
    (∀ b < numBucketsWhp n_max, OvermarsBucketInv c U n_max θ fs1 b) ∧
    ValidEpochStage c U n_max θ fs1 ∧
    fs1.epochClock = fs.epochClock := by
  simp only [ValidEpochStagePreTick, hs1, Nat.reduceEqDiff, ↓reduceIte] at hpre
  rcases hpre with ⟨hsc_le, hdc_sc, hd_props, hd_inj, hall_or, hlt_sc⟩
  obtain ⟨_, _, _, hv_o, hrel_o⟩ := ite_eq_left (by omega : fs.rebStage ≤ 3) ▸ hc.bufOld_valid
  let oldTr := fs.buf fs.oldEp
  dsimp only [epochTickStage1]
  by_cases hlt : fs.stageCursor < oldTr.itemAlloc
  · rw [ite_eq_left hlt]
    let nextCur := fs.stageCursor + 1
    have hstep (rq db : ℕ → ℕ) (dc : ℕ)
        (hves' : ValidEpochStage c U n_max θ
          { fs with
            rebQueued := rq, dirtyBuckets := db, dirtyCount := dc, stageCursor := nextCur }) :
        let s : FastState :=
          { fs with rebQueued := rq, dirtyBuckets := db, dirtyCount := dc, stageCursor := nextCur }
        let fs1 := if oldTr.itemAlloc ≤ nextCur then epochTickStage1Finish s else s
        CoreFastInv c U V n_max θ fs1 dict ∧
        (∀ b < numBucketsWhp n_max, OvermarsBucketInv c U n_max θ fs1 b) ∧
        ValidEpochStage c U n_max θ fs1 ∧
        fs1.epochClock = fs.epochClock := by
      obtain ⟨hc', hom'⟩ := core_and_om_of_inLiveTree_eq
        { fs with rebQueued := rq, dirtyBuckets := db, dirtyCount := dc, stageCursor := nextCur }
        hc hom hc.epochClock_lt hc.rebStage_le
        hc.rebCollision_zero rfl
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) hc.bufOld_valid
      by_cases hdone : oldTr.itemAlloc ≤ nextCur
      · simp only [hdone, ↓reduceIte]
        simp only [ValidEpochStage, FastState.oldEp, hs1, Nat.reduceEqDiff, ↓reduceIte] at hves'
        obtain ⟨_, hdc', hd_p', hd_i', _, hlt_s'⟩ := hves'
        exact epochTickStage1Finish_spec hc' hom' hs1 (hdc'.trans hlt) hd_p' hd_i'
          fun id hid b loc hchk => hlt_s' id (hid.trans_le hdone) b loc hchk
      · simp only [hdone, ↓reduceIte]
        exact ⟨hc', hom', hves', trivial⟩
    by_cases hnew : ∃ b₀ loc₀, bufCheckSlot oldTr fs.stageCursor = some (b₀, loc₀) ∧
        fs.rebQueued b₀ = 0
    · obtain ⟨b₀, loc₀, hchk, hq0⟩ := hnew
      obtain ⟨_, k, _, _, hmk⟩ := hv_o.checkSlot_some hchk
      have hb₀ : b₀ < numBucketsWhp n_max := ((hrel_o.2 k b₀ loc₀).mp hmk).1
      have hne_prev : ∀ j < fs.dirtyCount, fs.dirtyBuckets j ≠ b₀ := fun j hj heq =>
        absurd ((heq ▸ (hd_props j hj).2.1).symm.trans hq0) (by decide)
      have hdf₀ : fs.rebDoneFlag b₀ = 0 :=
        (hall_or fs.stageCursor hlt b₀ loc₀ hchk).elim And.right fun ⟨j, hj, hdb⟩ =>
          absurd hdb (hne_prev j hj)
      rw [show bufCheckSlot (fs.buf fs.oldEp) fs.stageCursor = some (b₀, loc₀) from hchk]
      simp only [hq0, ↓reduceIte]
      apply hstep
      simp only [ValidEpochStage, FastState.oldEp, hs1, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨hlt, Nat.succ_le_succ hdc_sc,
        fun j hj => (Nat.lt_succ_iff_lt_or_eq.mp hj).elim
          (fun hj' => by update_simp [hne_prev j hj'] using hd_props j hj')
          (fun h => h ▸ by simp [hb₀, hdf₀]),
        fun j₁ hj₁ j₂ hj₂ heq => ?_,
        fun id hid b' loc' hc' => (eq_or_ne b' b₀).elim
          (fun h => h ▸ Or.inr ⟨fs.dirtyCount, Nat.lt_succ_self _, by simp⟩)
          (fun hbb => by
            update_simp using (hall_or id hid b' loc' hc').imp_right fun ⟨j, hj, hdb⟩ =>
              ⟨j, Nat.lt_succ_of_lt hj, Function.update_of_ne hj.ne _ _ ▸ hdb⟩),
        fun id hid b' loc' hc' => (Nat.lt_succ_iff_lt_or_eq.mp hid).elim
          (fun hid' => let ⟨j, hj, hdb⟩ := hlt_sc id hid' b' loc' hc'
            ⟨j, Nat.lt_succ_of_lt hj, (Function.update_of_ne hj.ne _ _).trans hdb⟩)
          (fun h => by
            have hbb : b' = b₀ := congrArg Prod.fst (Option.some.inj ((h ▸ hc').symm.trans hchk))
            exact ⟨fs.dirtyCount, Nat.lt_succ_self _, by simp [hbb]⟩)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj₁ with hj₁' | rfl <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj₂ with hj₂' | rfl
      · rw [Function.update_of_ne hj₁'.ne, Function.update_of_ne hj₂'.ne] at heq
        exact hd_inj j₁ hj₁' j₂ hj₂' heq
      · exact absurd (by simpa [Function.update_of_ne hj₁'.ne] using heq) (hne_prev j₁ hj₁')
      · exact absurd (by simpa [Function.update_of_ne hj₂'.ne] using heq.symm) (hne_prev j₂ hj₂')
      · rfl
    · have hsame := hstep fs.rebQueued fs.dirtyBuckets fs.dirtyCount (by
        simp only [ValidEpochStage, FastState.oldEp, hs1, Nat.reduceEqDiff, ↓reduceIte]
        exact ⟨hlt, hdc_sc.trans (Nat.le_succ _), hd_props, hd_inj, hall_or,
          fun id hid b' loc' hc' => (Nat.lt_succ_iff_lt_or_eq.mp hid).elim
            (fun hid' => hlt_sc id hid' b' loc' hc')
            fun h => by
              subst h
              exact (hall_or _ hlt b' loc' hc').resolve_left fun ⟨hq, _⟩ =>
                hnew ⟨b', loc', hc', hq⟩⟩)
      cases hchk : bufCheckSlot (fs.buf fs.oldEp) fs.stageCursor with
      | none => exact hsame
      | some p =>
        rcases p with ⟨b₀, loc₀⟩
        simp only [ite_eq_right fun hq => hnew ⟨b₀, loc₀, hchk, hq⟩]
        exact hsame
  · rw [ite_eq_right hlt]
    exact epochTickStage1Finish_spec hc hom hs1 (hdc_sc.trans hsc_le) hd_props hd_inj
      (fun id hid b loc hchk => hlt_sc id (hid.trans_le (Nat.le_of_not_lt hlt)) b loc hchk)


end Cslib.DataStructure.Dictionary.SuccinctWhp

end
