/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Migration.Exec.Witness
import CslibFrontier.Tactic.Fits

/-!
# Active-Epoch Migration Parameter-Staging Subprogram (`migrateSetupParamsCode`)

Internal first half of `migrateSetupCode`: loads active-epoch header and parameter blocks, stages
the new capacity parameters `(targetCap U n, n, n)` in scratch `[base + 63, base + 126)`, loads
`mNewHp` / `mNewCp`, evaluates `mIwNew`, and computes the single-tape `1 · OPT` arena bounds.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.Dynamic
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.DataStructure.HashFamily.WordRAM.ReducedKWise
open Cslib.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise
open Cslib.Probability
open scoped BigOperators ENNReal

/-- Load `n`, `oldHp`, `oldCp`, evaluate `iwOld`, reconstruct `mNewMeta = base + offOld` and
`mFr = x.frontier`, and evaluate `mNNew = targetCap U n`. -/
private noncomputable def migrateLoadOldCode : RCode .exact rResize :=
  .seq (loadAtOffCode mBase mCnt mCur 6) <|
  .seq (loadBlockUpTo mBase mCur mOldHp offHashParams 18 (by decide)) <|
  .seq (loadBlockUpTo mBase mCur mOldCp offCompParams 35 (by decide)) <|
  .seq (.op (.const mFr 0)) <|
  .seq (RCode.ofCode (wItemWords.code mFr srcOldIw tmpOldIw)) <|
  .seq (.op (.exactBin .add mNewMeta mBase (mOldCp ⟨34, by decide⟩))) <|
  .seq (.op (.exactBin .add mFr mNewMeta mIwOld))
       (RCode.ofCode (wTargetCap.code mFr srcTargetCap tmpTargetCap))

/-- Compute `mArenaWords = max iwOld iwNew + 6`, `mArena = newMetaBase + offNew`,
`mPeakFront = mArena + mArenaWords`, `mK = mPeakFront - mFr`, and
`mOldItemDst = mPeakFront - mIwOld`. -/
private noncomputable def migrateComputeArenaCode : RCode .exact rResize :=
  .seq (.branch (.lt mIwOld mIwNew)
    (.op (.copy mArenaWords mIwNew))
    (.op (.copy mArenaWords mIwOld))) <|
  .seq (.op (.const mCur 6)) <|
  .seq (.op (.exactBin .add mArenaWords mArenaWords mCur)) <|
  .seq (.op (.exactBin .add mArena mNewMeta mOffNew)) <|
  .seq (.op (.exactBin .add mPeakFront mArena mArenaWords)) <|
  .seq (.op (.exactBin .sub mK mPeakFront mFr))
       (.op (.exactBin .sub mOldItemDst mPeakFront mIwOld))

/-- First half of `migrateSetupCode`: loads old epoch parameters, stages new parameters at
`base + 63`, loads `mNewHp`/`mNewCp`, computes `mIwNew`, and computes arena bounds. -/
noncomputable def migrateSetupParamsCode : RCode .exact rResize :=
  .seq migrateLoadOldCode <|
  .seq (.op (.const mCur 63)) <|
  .seq (.op (.exactBin .add mTmpA mBase mCur)) <|
  .seq (RCode.ofCode (wWriteParams.code mFr srcWriteParams tmpWriteParams)) <|
  .seq (loadBlockUpTo mBase mCur mNewHp (63 + offHashParams) 18 (by decide)) <|
  .seq (loadBlockUpTo mBase mCur mNewCp (63 + offCompParams) 35 (by decide)) <|
  .seq (RCode.ofCode (wItemWords.code mFr srcNewIw tmpNewIw))
       migrateComputeArenaCode

private theorem not_readsWidth_migrateLoadOldCode : ¬migrateLoadOldCode.ReadsWidth := by
  simp [migrateLoadOldCode, RCode.ReadsWidth, Op.ReadsWidth, Op.exactBin,
    not_readsWidth_loadAtOffCode, not_readsWidth_loadBlockUpTo]

private theorem not_readsWidth_migrateComputeArenaCode : ¬migrateComputeArenaCode.ReadsWidth := by
  simp [migrateComputeArenaCode, RCode.ReadsWidth, Op.ReadsWidth, Op.exactBin]

theorem not_readsWidth_migrateSetupParamsCode : ¬migrateSetupParamsCode.ReadsWidth := by
  simp [migrateSetupParamsCode, RCode.ReadsWidth, Op.ReadsWidth, Op.exactBin,
    not_readsWidth_migrateLoadOldCode, not_readsWidth_migrateComputeArenaCode,
    not_readsWidth_loadBlockUpTo]

private theorem migrateLoadOldCode_exec {U V w N_old n n_init base L_peak : ℕ}
    {θ_old : QuotHashSeed U N_old} {s_abs : Dictionary.State U} {x : RData rResize}
    (hx : x.Bounded w) (hn : 1 ≤ n) (hev : EpochValid U n N_old)
    (hfr : x.frontier = base + compactedEpochWords U V w N_old n)
    (hL : x.frontier ≤ L_peak)
    (hsplit : CompactedSplitRep base (base + offCompItems U w N_old) U V w N_old n n_init θ_old
      s_abs ⟨x.mem, x.frontier⟩)
    (hbase : x.regs mBase = base) :
    ∃ y : RData rResize,
      RDemonicExec w L_peak migrateLoadOldCode x (3 * migFactor + 175) (· = y) ∧
      y.Bounded w ∧ y.mem = x.mem ∧ y.frontier = x.frontier ∧
      abiPreserved x y ∧
      y.regs mCnt = n ∧
      y.regs mIwOld = compactedItemWords U V w N_old n ∧
      y.regs mNewMeta = base + offCompItems U w N_old ∧
      y.regs mFr = x.frontier ∧
      y.regs mNNew = targetCap U n ∧
      (∀ i : Fin 19, y.regs (mOldHp i) =
        mkHashParams w (epochQBits U N_old) (epochHashB N_old) (totalMicroBits N_old) 3 i) ∧
      (∀ i : Fin 36, y.regs (mOldCp i) = mkCompParams U V w N_old i) := by
  obtain ⟨hw, hU, hV⟩ := rootHeaderValid_bounds hx hsplit.root_hdr
  obtain ⟨hn_old, _, hNU_old⟩ := epochValid_iff_capacity_bounds.mp hev
  have hnU : n ≤ U := hn_old.trans hNU_old
  have hce_old : compactedEpochWords U V w N_old n =
      offCompItems U w N_old + compactedItemWords U V w N_old n := by
    unfold compactedEpochWords; rw [ite_eq_right (by omega)]
  have h225_old : 225 ≤ offCompItems U w N_old := le_offCompItems_225 U w N_old
  have hfit_fr : Fits w x.frontier := hx.frontier_fits
  obtain ⟨hex_ldn, hx₁b⟩ := loadAtOffCode_exec (off := 6) (rAddr := mBase) (rDst := mCnt)
    (rTmp := mCur) hx hL (mReg_ne (by decide)) hbase (by fits) (by rw [hfr, hce_old]; omega)
  set x₁ := (x.set mCur (base + 6)).set mCnt (x.mem (base + 6))
  have hf₁ : MigFrame _ x x₁ := MigFrame.of_set.set_right
  have hx₁_cnt : x₁.regs mCnt = n :=
    (by simp [x₁, RData.set] : x₁.regs mCnt = x.mem (base + 6)).trans hsplit.root_hdr.hdr_n
  obtain ⟨x₃, hcont_op, hx₃b, hx₃m, hx₃f, hx₃_hp, hx₃_cp, hf₃⟩ :=
    loadOldParams_exec hx₁b hL ((hf₁ _ rfl).trans hbase) hsplit.params_stored
      (by change base + 63 ≤ x.frontier; rw [hfr, hce_old]; omega)
  obtain ⟨hex_zfr, hx₄b⟩ := RDemonicExec.const_bdd mFr 0 hx₃b (hx₃f.le.trans hL) (fits_zero w)
  set x₄ := x₃.set mFr 0
  have hf₄ : MigFrame _ x₃ x₄ := MigFrame.of_set
  obtain ⟨x₅, hex_iw, hx₅b, hx₅m, hx₅f, -, hx₅_iw, hf₅⟩ :=
    exec_wOldItemWords hx₄b (hx₃f.le.trans hL) (by simp [x₄, RData.set]) hw hNU_old hU hV
      (hfit_fr.of_le (by rw [hfr, hce_old]; omega))
      (fun i => (hf₄.oldCp rfl i).trans (hx₃_cp i)) ((hf₄ _ rfl).trans ((hf₃ _ rfl).trans hx₁_cnt))
  have hf_3_5 := hf₄.trans hf₅
  have hx₅_base : x₅.regs mBase = base := (((hf₁.trans hf₃).trans hf_3_5) _ rfl).trans hbase
  let idx34 : Fin 36 := ⟨34, by decide⟩
  obtain ⟨hex_nm, hx₆b⟩ := RDemonicExec.add_bdd mNewMeta mBase (mOldCp idx34)
    (base + offCompItems U w N_old) hx₅b ((hx₅f.trans hx₃f).le.trans hL)
    (by rw [hx₅_base, (hf_3_5.oldCp rfl idx34).trans (hx₃_cp idx34)]; rfl)
    (hfit_fr.of_le (by rw [hfr, hce_old]; omega))
  set x₆ := x₅.set mNewMeta (base + offCompItems U w N_old)
  obtain ⟨hex_fr, hx₇b⟩ := RDemonicExec.add_bdd mFr mNewMeta mIwOld x.frontier hx₆b
    ((hx₅f.trans hx₃f).le.trans hL) (by simp [x₆, RData.set, hx₅_iw, hfr, hce_old]; omega) hfit_fr
  set x₇ := x₆.set mFr x.frontier
  have hf_3_7 : MigFrame _ x₃ x₇ := hf_3_5.set_right.set_right
  have hx₅m_eq : x₅.mem = x.mem := hx₅m.trans hx₃m
  obtain ⟨y, hex_tc, hyb, hym, hyf, hy_fr, hy_nnew, hf_y⟩ :=
    exec_wTargetCap hx₇b hL (hx₅f.trans hx₃f) (by simp [x₇, RData.set])
      (hx₅m_eq.symm ▸ hsplit.root_hdr) (by rw [hfr, hce_old]; omega) hnU
      (((hf₁.trans hf₃).trans hf_3_7) _ rfl |>.trans hbase)
      ((hf_3_7 _ rfl).trans ((hf₃ _ rfl).trans hx₁_cnt))
  have hf_3_y := hf_3_7.trans hf_y
  have hf_all := (hf₁.trans hf₃).trans hf_3_y
  have hex_all := hex_ldn.seq_eq (hcont_op (hex_zfr.seq_eq
    (hex_iw.seq_eq (hex_nm.seq_eq (hex_fr.seq_eq hex_tc)))))
  refine ⟨y, hex_all.mono (by omega) (fun _ h => h), hyb, hym.trans hx₅m_eq, hyf,
    hf_all.abi rfl, (hf_3_y _ rfl).trans ((hf₃ _ rfl).trans hx₁_cnt),
    ((hf_y _ rfl).trans (by simp [x₇, x₆, RData.set, hx₅_iw])),
    ((hf_y _ rfl).trans (by simp [x₇, x₆, RData.set])), hy_fr, hy_nnew,
    fun i => (hf_3_y.oldHp rfl i).trans (hx₃_hp i),
    fun i => (hf_3_y.oldCp rfl i).trans (hx₃_cp i)⟩

private theorem migrateComputeArenaCode_exec {w L_peak newMeta offNew iwOld iwNew frOld : ℕ}
    {x : RData rResize}
    (hx : x.Bounded w) (hL : x.frontier ≤ L_peak)
    (hfr_eq : frOld = newMeta + iwOld)
    (hfit_peak : Fits w (newMeta + offNew + (max iwOld iwNew + 6)))
    (h_nm : x.regs mNewMeta = newMeta)
    (h_on : x.regs mOffNew = offNew)
    (h_iwo : x.regs mIwOld = iwOld)
    (h_iwn : x.regs mIwNew = iwNew)
    (h_fr : x.regs mFr = frOld) :
    let arenaW := max iwOld iwNew + 6
    let arenaB := newMeta + offNew
    let peakF := arenaB + arenaW
    ∃ y : RData rResize,
      RDemonicExec w L_peak migrateComputeArenaCode x 10 (· = y) ∧
      y.Bounded w ∧ y.mem = x.mem ∧ y.frontier = x.frontier ∧
      y.regs mArenaWords = arenaW ∧
      y.regs mArena = arenaB ∧
      y.regs mPeakFront = peakF ∧
      y.regs mK = peakF - frOld ∧
      y.regs mOldItemDst = arenaB + (arenaW - iwOld) ∧
      MigFrame (fun c => c == 154 || c == 9 || c == 147 || c == 155 || c == 7 || c == 148) x y := by
  intro arenaW arenaB peakF
  set x₁ := x.set mArenaWords (max iwOld iwNew)
  obtain ⟨hex₁, hx₁b⟩ : RDemonicExec (B := .exact) w L_peak
      (.branch (.lt mIwOld mIwNew) (.op (.copy mArenaWords mIwNew))
        (.op (.copy mArenaWords mIwOld))) x 3 (· = x₁) ∧ x₁.Bounded w := by
    by_cases hlt : iwOld < iwNew
    · obtain ⟨hcp, hb⟩ := RDemonicExec.copy_bdd mArenaWords mIwNew (max iwOld iwNew) hx hL
        (h_iwn.trans (Nat.max_eq_right hlt.le).symm)
      exact ⟨(RDemonicExec.branch_pos (c := .lt mIwOld mIwNew)
        (h_iwo.trans_lt (hlt.trans_eq h_iwn.symm)) hcp).mono (by omega) fun _ h => h, hb⟩
    · obtain ⟨hcp, hb⟩ := RDemonicExec.copy_bdd mArenaWords mIwOld (max iwOld iwNew) hx hL
        (h_iwo.trans (Nat.max_eq_left (Nat.le_of_not_lt hlt)).symm)
      exact ⟨RDemonicExec.branch_neg (c := .lt mIwOld mIwNew)
        (fun h : x.regs mIwOld < x.regs mIwNew => hlt (h_iwo.symm.trans_lt (h.trans_eq h_iwn)))
        hcp, hb⟩
  obtain ⟨hex₂, hx₂b⟩ := RDemonicExec.const_bdd mCur 6 hx₁b hL (by fits)
  set x₂ := x₁.set mCur 6
  obtain ⟨hex₃, hx₃b⟩ := RDemonicExec.add_bdd mArenaWords mArenaWords mCur arenaW hx₂b hL
    (by simp [x₂, x₁, RData.set, arenaW]) (by fits)
  set x₃ := x₂.set mArenaWords arenaW
  obtain ⟨hex₄, hx₄b⟩ := RDemonicExec.add_bdd mArena mNewMeta mOffNew arenaB hx₃b hL
    (by simp [x₃, x₂, x₁, RData.set, h_nm, h_on, arenaB]) (by fits)
  set x₄ := x₃.set mArena arenaB
  obtain ⟨hex₅, hx₅b⟩ := RDemonicExec.add_bdd mPeakFront mArena mArenaWords peakF hx₄b hL
    (by simp [x₄, x₃, RData.set, peakF]) hfit_peak
  set x₅ := x₄.set mPeakFront peakF
  have hiwo_le_aw : iwOld ≤ arenaW := (le_max_left _ _).trans (Nat.le_add_right _ 6)
  have hfr_le_peak : frOld ≤ peakF := by omega
  obtain ⟨hex₆, hx₆b⟩ := RDemonicExec.sub_bdd mK mPeakFront mFr (peakF - frOld) hx₅b hL
    (by simpa [x₅, x₄, x₃, x₂, x₁, RData.set, h_fr] using hfr_le_peak)
    (by simp [x₅, x₄, x₃, x₂, x₁, RData.set, h_fr])
  set x₆ := x₅.set mK (peakF - frOld)
  obtain ⟨hex₇, hyb⟩ := RDemonicExec.sub_bdd mOldItemDst mPeakFront mIwOld
    (arenaB + (arenaW - iwOld)) hx₆b hL
    (by simp [x₆, x₅, x₄, x₃, x₂, x₁, RData.set, h_iwo]; omega)
    (by simp [x₆, x₅, x₄, x₃, x₂, x₁, RData.set, h_iwo]; omega)
  set y := x₆.set mOldItemDst (arenaB + (arenaW - iwOld))
  have hf_y : MigFrame _ x y :=
    MigFrame.of_set.set_right.set_right.set_right.set_right.set_right.set_right
  refine ⟨y,
    (hex₁.seq_eq (hex₂.seq_eq (hex₃.seq_eq (hex₄.seq_eq (hex₅.seq_eq
      (hex₆.seq_eq hex₇)))))).mono (by omega) (fun _ h => h),
    hyb, rfl, rfl, by simp [y, x₆, x₅, x₄, x₃, RData.set],
    by simp [y, x₆, x₅, x₄, RData.set], by simp [y, x₆, x₅, RData.set],
    by simp [y, x₆, RData.set], by simp [y, RData.set],
    fun c hc => hf_y c (by simp only [Bool.or_eq_false_iff] at hc ⊢; tauto)⟩


theorem migrateSetupParamsCode_exec {U V w N_old n n_init base : ℕ}
    {θ_old : QuotHashSeed U N_old} {s_abs : Dictionary.State U} {x : RData rResize}
    (hx : x.Bounded w) (hn : 1 ≤ n) (hev : EpochValid U n N_old)
    (hfr : x.frontier = base + compactedEpochWords U V w N_old n)
    (hfit_peak : Fits w (base + migratePeakWords U V w N_old n))
    (hsplit : CompactedSplitRep base (base + offCompItems U w N_old) U V w N_old n n_init θ_old
      s_abs ⟨x.mem, x.frontier⟩)
    (hbase : x.regs mBase = base) :
    let N_new := targetCap U n
    let newMeta := base + offCompItems U w N_old
    let offNew := offCompItems U w N_new
    let iwOld := compactedItemWords U V w N_old n
    let iwNew := compactedItemWords U V w N_new n
    let arenaW := migrateArenaWords U V w N_old N_new n
    let arenaB := newMeta + offNew
    let peakF := base + migratePeakWords U V w N_old n
    ∃ (s₈ : RData rResize) (steps_p : ℕ),
      RDemonicExec w peakF migrateSetupParamsCode x steps_p (· = s₈) ∧
      steps_p ≤ (131 * migFactor + 350) * n ∧
      s₈.Bounded w ∧
      s₈.frontier = x.frontier ∧
      abiPreserved x s₈ ∧
      (∀ addr < base, s₈.mem addr = x.mem addr) ∧
      CompactedSplitRep base newMeta U V w N_old n n_init θ_old s_abs ⟨s₈.mem, s₈.frontier⟩ ∧
      s₈.regs mBase = base ∧
      s₈.regs mCnt = n ∧
      s₈.regs mNNew = N_new ∧
      s₈.regs mNewMeta = newMeta ∧
      s₈.regs mOffNew = offNew ∧
      s₈.regs mIwOld = iwOld ∧
      s₈.regs mIwNew = iwNew ∧
      s₈.regs mArena = arenaB ∧
      s₈.regs mPeakFront = peakF ∧
      s₈.regs mK = peakF - x.frontier ∧
      s₈.regs mOldItemDst = arenaB + (arenaW - iwOld) ∧
      (∀ i : Fin 19, s₈.regs (mOldHp i) =
        mkHashParams w (epochQBits U N_old) (epochHashB N_old) (totalMicroBits N_old) 3 i) ∧
      (∀ i : Fin 36, s₈.regs (mOldCp i) = mkCompParams U V w N_old i) ∧
      (∀ i : Fin 19, s₈.regs (mNewHp i) =
        mkHashParams w (epochQBits U N_new) (epochHashB N_new) (totalMicroBits N_new) 3 i) ∧
      (∀ i : Fin 36, s₈.regs (mNewCp i) = mkCompParams U V w N_new i) := by
  intro N_new newMeta offNew iwOld iwNew arenaW arenaB peakF
  obtain ⟨hw, hU, hV⟩ := rootHeaderValid_bounds hx hsplit.root_hdr
  obtain ⟨hn_old, _, hNU_old⟩ := epochValid_iff_capacity_bounds.mp hev
  have hnU : n ≤ U := hn_old.trans hNU_old
  obtain ⟨hN_new_pos, _, hN_new_2n, hNU_new⟩ := targetCap_bounds_of_pos hn hnU
  have hce_old : compactedEpochWords U V w N_old n = offCompItems U w N_old + iwOld := by
    unfold compactedEpochWords; rw [ite_eq_right (by omega)]
  have h225_old : 225 ≤ offCompItems U w N_old := le_offCompItems_225 U w N_old
  have h225_new : 225 ≤ offNew := le_offCompItems_225 U w N_new
  have hpeak_eq : peakF = arenaB + arenaW :=
    base_add_migratePeakWords base U V w N_old n
  have hfit_ar : Fits w (arenaB + arenaW) := hpeak_eq ▸ hfit_peak
  have haw_def : arenaW = max iwOld iwNew + 6 := rfl
  have hiwn_le_aw : iwNew ≤ arenaW := (le_max_right _ _).trans (Nat.le_add_right _ 6)
  have hfr_le_peak : x.frontier ≤ peakF := by
    simp only [hfr, hce_old, hpeak_eq, arenaB, newMeta]; omega
  obtain ⟨s₁, hex₁, hs₁b, hs₁m, hs₁f, habi₁, hs₁_cnt, hs₁_iwo, hs₁_nm, hs₁_fr, hs₁_nn,
      hs₁_ohp, hs₁_ocp⟩ :=
    migrateLoadOldCode_exec hx hn hev hfr hfr_le_peak hsplit hbase
  have hs₁_base : s₁.regs mBase = base := habi₁.1.trans hbase
  obtain ⟨hex₂, hs₂b⟩ := RDemonicExec.const_bdd mCur 63 hs₁b (hs₁f.le.trans hfr_le_peak)
    (by dsimp only [arenaB] at hfit_ar; fits)
  set s₂ := s₁.set mCur 63
  obtain ⟨hex₃, hs₃b⟩ := RDemonicExec.add_bdd mTmpA mBase mCur (base + 63) hs₂b
    (hs₁f.le.trans hfr_le_peak) (by simp [s₂, RData.set, hs₁_base])
    (by dsimp only [arenaB, newMeta] at hfit_ar; fits)
  set s₃ := s₂.set mTmpA (base + 63)
  have hf_1_3 : MigFrame _ s₁ s₃ := MigFrame.of_set.set_right
  obtain ⟨s₄, hex_wp1, hs₄b, hs₄f, hs₄_fr, hs₄_off, -, hpar_wp1, hframe_wp1, hf₄⟩ :=
    exec_wWriteParams (base + 63) hs₃b hfr_le_peak hs₁f ((hf_1_3 _ rfl).trans hs₁_fr)
      hw hN_new_pos hNU_new hV (by fits) (hs₁m.symm ▸ hsplit.root_hdr)
      (by rw [hfr, hce_old]; omega) (by rw [hfr, hce_old]; omega)
      (by dsimp only [arenaB, newMeta, offNew, N_new] at hfit_ar ⊢; fits)
      ((hf_1_3 _ rfl).trans hs₁_base) (by simp [s₃, RData.set])
      ((hf_1_3 _ rfl).trans hs₁_nn) ((hf_1_3 _ rfl).trans hs₁_cnt)
  have hs₄_out : ∀ a, (a < base + offScratch ∨ base + epochHdrWords ≤ a) → s₄.mem a = x.mem a :=
    fun a ha => (hframe_wp1 a (by simp only [offScratch, epochHdrWords] at *; omega)).trans
      (congrFun hs₁m a)
  have hsplit₄ : CompactedSplitRep base newMeta U V w N_old n n_init θ_old s_abs
      ⟨s₄.mem, s₄.frontier⟩ :=
    compactedSplitRep_of_scratch_mod hw hsplit hs₄f hs₄_out
  have hf_1_4 := hf_1_3.trans hf₄
  obtain ⟨s₆, hcont_np, hs₆b, hs₆m, hs₆f, hs₆_nhp, hs₆_ncp, hf₆⟩ :=
    loadNewParams_exec hs₄b (hs₄f.le.trans hfr_le_peak) ((hf_1_4 _ rfl).trans hs₁_base) hpar_wp1
      (Nat.add_assoc _ _ _).symm (Nat.add_assoc _ _ _).symm
      (by rw [hs₄f, hfr, hce_old]; omega)
  have hf_1_6 := hf_1_4.trans hf₆
  have hs₆_fr : s₆.regs mFr = x.frontier := (hf₆ _ rfl).trans hs₄_fr
  obtain ⟨s₇, hex_niw, hs₇b, hs₇m, hs₇f, hs₇_fr, hs₇_iwn, hf₇⟩ :=
    exec_wNewItemWords hs₆b ((hs₆f.trans hs₄f).le.trans hfr_le_peak) (by rw [hs₆_fr, hs₆f, hs₄f])
      hw hNU_new hU hV
        (by dsimp only [arenaB, newMeta, iwNew, N_new] at hfit_ar hiwn_le_aw ⊢; fits)
      hs₆_ncp ((hf_1_6 _ rfl).trans hs₁_cnt)
  have hf_1_7 := hf_1_6.trans hf₇
  have hs₇_nm : s₇.regs mNewMeta = newMeta := (hf_1_7 _ rfl).trans hs₁_nm
  have hs₇_off : s₇.regs mOffNew = offNew := ((hf₆.trans hf₇) _ rfl).trans hs₄_off
  have hs₇_iwo : s₇.regs mIwOld = iwOld := (hf_1_7 _ rfl).trans hs₁_iwo
  obtain ⟨s₈, hex_ca, hs₈b, hs₈m, hs₈f, -, hs₈_ar, hs₈_pf, hs₈_k, hs₈_oid, hf₈⟩ :=
    migrateComputeArenaCode_exec hs₇b ((hs₇f.trans (hs₆f.trans hs₄f)).le.trans hfr_le_peak)
      (by rw [hfr, hce_old]; dsimp only [newMeta]; omega)
      (by simpa only [arenaB, haw_def] using hfit_ar)
      hs₇_nm hs₇_off hs₇_iwo hs₇_iwn (hs₇_fr.trans hs₆_fr)
  have hf_1_8 := hf_1_7.trans hf₈
  have hf_6_8 := hf₇.trans hf₈
  have hs₈m_eq : s₈.mem = s₄.mem := hs₈m.trans (hs₇m.trans hs₆m)
  have hs₈f_eq : s₈.frontier = x.frontier := hs₈f.trans (hs₇f.trans (hs₆f.trans hs₄f))
  have hex_params :=
    hex₁.seq_eq (hex₂.seq_eq (hex₃.seq_eq
      ((hex_wp1.mono (Nat.mul_le_mul_left migFactor
          (by clear * - hN_new_2n; omega : 11 * N_new + 101 ≤ 22 * n + 101))
        (fun _ h => h)).seq_eq (hcont_np (hex_niw.seq_eq hex_ca)))))
  refine ⟨s₈, _, hex_params, ?_, hs₈b, hs₈f_eq,
    abiPreserved_trans habi₁ (hf_1_8.abi rfl),
    fun addr haddr => (congrFun hs₈m_eq addr).trans
      (hs₄_out addr (Or.inl (Nat.lt_add_right _ haddr))),
    Memory.State.ext (x := ⟨s₈.mem, s₈.frontier⟩) (y := ⟨s₄.mem, s₄.frontier⟩)
      hs₈m_eq (hs₈f_eq.trans hs₄f.symm) ▸ hsplit₄,
    (hf_1_8 _ rfl).trans hs₁_base, (hf_1_8 _ rfl).trans hs₁_cnt, (hf_1_8 _ rfl).trans hs₁_nn,
    (hf₈ _ rfl).trans hs₇_nm, (hf₈ _ rfl).trans hs₇_off, (hf₈ _ rfl).trans hs₇_iwo,
    (hf₈ _ rfl).trans hs₇_iwn, hs₈_ar, hs₈_pf.trans hpeak_eq.symm,
    hs₈_k.trans (congrArg (· - x.frontier) hpeak_eq.symm), hs₈_oid,
    fun i => (hf_1_8.oldHp rfl i).trans (hs₁_ohp i),
    fun i => (hf_1_8.oldCp rfl i).trans (hs₁_ocp i),
    fun i => (hf_6_8.newHp rfl i).trans (hs₆_nhp i),
    fun i => (hf_6_8.newCp rfl i).trans (hs₆_ncp i)⟩
  have hmn := Nat.le_mul_of_pos_right migFactor hn
  have hf1 := one_le_migFactor
  clear * - hn hmn hf1
  simp only [mul_add, add_mul, mul_assoc, Nat.mul_left_comm migFactor]
  omega


end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
