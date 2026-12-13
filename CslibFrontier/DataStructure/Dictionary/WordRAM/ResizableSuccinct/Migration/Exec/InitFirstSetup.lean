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
# First-Epoch Initialization Parameter-Write and Arena-Growth Setup (`initFirstSetupCode`)

Internal deterministic setup half of `initFirstEpochCode` before `resampleHashCode`: computes
`N₁ = targetCap U 1`, grows `[base + 8, base + 63)` and writes first-epoch parameters, loads
`mNewHp` / `mNewCp`, evaluates `iw₁`, and grows to `base + compactedEpochWords U V w N₁ 1`.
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

private noncomputable def initFirstParamsCode : RCode .exact rResize :=
  .seq (.op (.const mCur 8)) <|
  .seq (.op (.exactBin .add mFr mBase mCur)) <|
  .seq (.op (.const mCnt 1)) <|
  .seq (RCode.ofCode (wTargetCap.code mFr srcTargetCap tmpTargetCap)) <|
  .seq (.op (.const mK 55)) <|
  .seq (growZeroCode mK mRes mCur mIdx mZero mOne) <|
  .seq (.op (.const mCur 63)) <|
  .seq (.op (.exactBin .add mFr mBase mCur)) <|
  .seq (.op (.copy mTmpA mBase)) <|
  .seq (RCode.ofCode (wWriteParams.code mFr srcWriteParams tmpWriteParams)) <|
  .seq (loadBlockUpTo mBase mCur mNewHp offHashParams 18 (by decide)) <|
  .seq (loadBlockUpTo mBase mCur mNewCp offCompParams 35 (by decide))
       (RCode.ofCode (wItemWords.code mFr srcNewIw tmpNewIw))

private noncomputable def initFirstGrowCode : RCode .exact rResize :=
  .seq (.op (.exactBin .add mItemBase mBase mOffNew)) <|
  .seq (.op (.exactBin .add mPeakFront mItemBase mIwNew)) <|
  .seq (.op (.exactBin .sub mK mPeakFront mFr)) <|
  .seq (growZeroCode mK mRes mCur mIdx mZero mOne) <|
  .seq (.op (.copy mFr mPeakFront)) <|
  .seq (.op (.const mCur 225))
       (.op (.exactBin .add mHashBase mBase mCur))

/-- Deterministic setup half of `initFirstEpochCode` before `resampleHashCode`. -/
noncomputable def initFirstSetupCode : RCode .exact rResize :=
  .seq initFirstParamsCode initFirstGrowCode


theorem not_readsWidth_initFirstSetupCode : ¬initFirstSetupCode.ReadsWidth := by
  have hb1 := not_readsWidth_loadBlockUpTo mBase mCur mNewHp offHashParams 18 (by decide)
  have hb2 := not_readsWidth_loadBlockUpTo mBase mCur mNewCp offCompParams 35 (by decide)
  simp [initFirstSetupCode, initFirstParamsCode, initFirstGrowCode,
    RCode.ReadsWidth, Op.ReadsWidth, Op.exactBin, growZeroCode_not_readsWidth, hb1, hb2]

private theorem initFirstParamsCode_exec {U V w base : ℕ} {x : RData rResize}
    (hx : x.Bounded w)
    (hfr : x.frontier = base + 8)
    (hhdr : RootHeaderValid U V w 0 0 0 base x.mem)
    (hfit_peak : Fits w (base + compactedEpochWords U V w (targetCap U 1) 1))
    (hbase : x.regs mBase = base) :
    let N₁ := targetCap U 1
    let off₁ := offCompItems U w N₁
    let iw₁ := compactedItemWords U V w N₁ 1
    let fr₁ := base + compactedEpochWords U V w N₁ 1
    ∃ (s₁₀ : RData rResize) (steps_p : ℕ),
      RDemonicExec w fr₁ initFirstParamsCode x steps_p (· = s₁₀) ∧
      steps_p ≤ 126 * migFactor + 460 ∧
      s₁₀.Bounded w ∧
      s₁₀.frontier = base + 63 ∧
      abiPreserved x s₁₀ ∧
      (∀ addr < base, s₁₀.mem addr = x.mem addr) ∧
      RootHeaderValid U V w N₁ 1 1 base s₁₀.mem ∧
      EpochParamsStored U V w N₁ base s₁₀.mem ∧
      s₁₀.regs mBase = base ∧
      s₁₀.regs mFr = base + 63 ∧
      s₁₀.regs mOffNew = off₁ ∧
      s₁₀.regs mIwNew = iw₁ ∧
      (∀ i : Fin 19, s₁₀.regs (mNewHp i) =
        mkHashParams w (epochQBits U N₁) (epochHashB N₁) (totalMicroBits N₁) 3 i) ∧
      (∀ i : Fin 36, s₁₀.regs (mNewCp i) = mkCompParams U V w N₁ i) := by
  intro N₁ off₁ iw₁ fr₁
  obtain ⟨hw, hU, hV⟩ := rootHeaderValid_bounds hx hhdr
  obtain ⟨hN₁_pos, _, hN₁_le2, hN₁U⟩ := targetCap_bounds_of_pos (le_rfl : 1 ≤ 1) hhdr.pos_U
  have hce₁ : compactedEpochWords U V w N₁ 1 = off₁ + iw₁ := by
    unfold compactedEpochWords; simp [off₁, iw₁]
  have h225_le : 225 ≤ off₁ := le_offCompItems_225 U w N₁
  have hfr₁_eq : fr₁ = base + off₁ + iw₁ := by dsimp only [fr₁]; rw [hce₁, Nat.add_assoc]
  have hfit_off : Fits w (base + off₁) := by rw [hce₁] at hfit_peak; fits
  have hfr_le : x.frontier ≤ fr₁ := by rw [hfr, hfr₁_eq]; omega
  -- 1. `mCur := 8; mFr := mBase + mCur; mCnt := 1; wTargetCap`
  obtain ⟨hex₁, hs₁b⟩ := RDemonicExec.const_bdd mCur 8 hx hfr_le (by fits)
  set s₁ := x.set mCur 8
  obtain ⟨hex₂, hs₂b⟩ := RDemonicExec.add_bdd mFr mBase mCur (base + 8) hs₁b hfr_le
    (by simp [s₁, RData.set, hbase]) (by fits)
  set s₂ := s₁.set mFr (base + 8)
  obtain ⟨hex₃, hs₃b⟩ := RDemonicExec.const_bdd mCnt 1 hs₂b hfr_le (by fits)
  set s₃ := s₂.set mCnt 1
  have hf₃ : MigFrame _ x s₃ := MigFrame.of_set.set_right.set_right
  obtain ⟨s₄, hex_tc, hs₄b, hs₄m, hs₄f, -, hs₄_nn, hf₄⟩ :=
    exec_wTargetCap hs₃b hfr_le rfl (by simp [s₃, s₂, RData.set, hfr]) hhdr
      (by rw [hfr]; omega) hhdr.pos_U ((hf₃ _ rfl).trans hbase) (by simp [s₃, RData.set])
  -- 2. `mK := 55; growZeroCode` (`frontier = base + 63`)
  have h63_le : base + 63 ≤ fr₁ := by rw [hfr₁_eq]; omega
  obtain ⟨hex₅, hs₅b⟩ := RDemonicExec.const_bdd mK 55 hs₄b (hs₄f.le.trans hfr_le) (by fits)
  set s₅ := s₄.set mK 55
  obtain ⟨hex_gz1, hs₆b, hs₆m, hs₆f, hf₆⟩ :=
    exec_growZero 55 hs₅b (by fits) (by simp [s₅, RData.set]) (by simp [s₅, RData.set, hs₄f, hfr])
      h63_le (by fits)
  set s₆ := growZeroPost mK mRes mCur mIdx mZero mOne s₅
  -- 3. `mCur := 63; mFr := mBase + mCur; mTmpA := mBase; wWriteParams`
  have hf_6 : MigFrame _ x s₆ := ((hf₃.trans hf₄).trans MigFrame.of_set).trans hf₆
  have hs₆_base : s₆.regs mBase = base := (hf_6 _ rfl).trans hbase
  obtain ⟨hex_6a, hs₆ab⟩ := RDemonicExec.const_bdd mCur 63 hs₆b (hs₆f.le.trans h63_le) (by fits)
  set s₆a := s₆.set mCur 63
  obtain ⟨hex_6b, hs₆bb⟩ := RDemonicExec.add_bdd mFr mBase mCur (base + 63) hs₆ab
    (hs₆f.le.trans h63_le) (by simp [s₆a, RData.set, hs₆_base]) (by fits)
  set s₆b := s₆a.set mFr (base + 63)
  obtain ⟨hex_6c, hs₆cb⟩ := RDemonicExec.copy_bdd mTmpA mBase base hs₆bb (hs₆f.le.trans h63_le)
    (by simp [s₆b, s₆a, RData.set, hs₆_base])
  set s₆c := s₆b.set mTmpA base
  have hf_4_6c : MigFrame _ s₄ s₆c :=
    (MigFrame.of_set.trans hf₆).set_right.set_right.set_right
  have hf_6c : MigFrame _ x s₆c := (hf₃.trans hf₄).trans hf_4_6c
  have hs₆c_cnt : s₆c.regs mCnt = 1 :=
    ((hf₄.trans hf_4_6c) _ rfl).trans (by simp [s₃, RData.set])
  obtain ⟨s₇, hex_wp, hs₇b, hs₇f, hs₇_fr, hs₇_off, hhdr_wp, hpar_wp, hframe_wp, hf₇⟩ :=
    exec_wWriteParams base hs₆cb h63_le hs₆f (by simp [s₆c, s₆b, RData.set])
      hw hN₁_pos hN₁U hV (by fits) ((hs₆m.trans hs₄m).symm ▸ hhdr) (by omega) le_rfl hfit_off
      ((hf_6c _ rfl).trans hbase) (by simp [s₆c, RData.set])
      ((hf_4_6c _ rfl).trans hs₄_nn) hs₆c_cnt
  -- 4. Load `mNewHp`, `mNewCp`, and run `wItemWords`
  obtain ⟨s₉, hcont_np, hs₉b, hs₉m, hs₉f, hs₉_nhp, hs₉_ncp, hf₉⟩ :=
    loadNewParams_exec hs₇b (hs₇f.le.trans h63_le) (((hf_6c.trans hf₇) _ rfl).trans hbase)
      hpar_wp rfl rfl hs₇f.ge
  have hs₉_fr : s₉.regs mFr = base + 63 := (hf₉ _ rfl).trans hs₇_fr
  obtain ⟨s₁₀, hex_niw, hs₁₀b, hs₁₀m, hs₁₀f, hs₁₀_fr, hs₁₀_iw, hf₁₀⟩ :=
    exec_wNewItemWords hs₉b ((hs₉f.trans hs₇f).le.trans h63_le) (by rw [hs₉_fr, hs₉f, hs₇f])
      hw hN₁U hU hV
        (by dsimp only [off₁, iw₁, N₁] at hce₁ h225_le; rw [hce₁] at hfit_peak; fits)
      hs₉_ncp (((hf₇.trans hf₉) _ rfl).trans hs₆c_cnt)
  have hf_all := ((hf_6c.trans hf₇).trans hf₉).trans hf₁₀
  have hs₁₀m_eq : s₁₀.mem = s₇.mem := hs₁₀m.trans hs₉m
  have hc_wp_mul : migFactor * (11 * N₁ + 101) ≤ migFactor * 123 :=
    Nat.mul_le_mul_left migFactor (by omega)
  have hex_all :=
    hex₁.seq_eq (hex₂.seq_eq (hex₃.seq_eq (hex_tc.seq_eq
      (hex₅.seq_eq (hex_gz1.seq_eq (hex_6a.seq_eq (hex_6b.seq_eq (hex_6c.seq_eq
        ((hex_wp.mono hc_wp_mul fun _ h => h).seq_eq (hcont_np hex_niw))))))))))
  refine ⟨s₁₀, _, hex_all, by have := one_le_migFactor; omega, hs₁₀b,
    hs₁₀f.trans (hs₉f.trans hs₇f), hf_all.abi rfl,
    fun addr haddr => by
      rw [hs₁₀m_eq]; exact (hframe_wp addr (fun h => by omega)).trans
        (congrFun (hs₆m.trans hs₄m) addr),
    hs₁₀m_eq.symm ▸ hhdr_wp, hs₁₀m_eq.symm ▸ hpar_wp,
    (hf_all _ rfl).trans hbase, hs₁₀_fr.trans hs₉_fr,
    ((hf₉.trans hf₁₀) _ rfl).trans hs₇_off, hs₁₀_iw,
    fun i => (hf₁₀.newHp rfl i).trans (hs₉_nhp i),
    fun i => (hf₁₀.newCp rfl i).trans (hs₉_ncp i)⟩

private theorem initFirstGrowCode_exec {U V w base : ℕ} {x s₁₀ : RData rResize}
    (hfit_peak : Fits w (base + compactedEpochWords U V w (targetCap U 1) 1))
    (hs₁₀b : s₁₀.Bounded w)
    (hs₁₀f : s₁₀.frontier = base + 63)
    (habi₁₀ : abiPreserved x s₁₀)
    (hbelow₁₀ : ∀ addr < base, s₁₀.mem addr = x.mem addr)
    (hhdr₁₀ : RootHeaderValid U V w (targetCap U 1) 1 1 base s₁₀.mem)
    (hpar₁₀ : EpochParamsStored U V w (targetCap U 1) base s₁₀.mem)
    (hs₁₀_base : s₁₀.regs mBase = base)
    (hs₁₀_fr : s₁₀.regs mFr = base + 63)
    (hs₁₀_off : s₁₀.regs mOffNew = offCompItems U w (targetCap U 1))
    (hs₁₀_iw : s₁₀.regs mIwNew = compactedItemWords U V w (targetCap U 1) 1)
    (hs₁₀_nhp : ∀ i : Fin 19, s₁₀.regs (mNewHp i) =
      mkHashParams w (epochQBits U (targetCap U 1)) (epochHashB (targetCap U 1))
        (totalMicroBits (targetCap U 1)) 3 i)
    (hs₁₀_ncp : ∀ i : Fin 36, s₁₀.regs (mNewCp i) = mkCompParams U V w (targetCap U 1) i) :
    let N₁ := targetCap U 1
    let off₁ := offCompItems U w N₁
    let fr₁ := base + compactedEpochWords U V w N₁ 1
    ∃ (y : RData rResize) (steps_g : ℕ),
      RDemonicExec w fr₁ initFirstGrowCode s₁₀ steps_g (· = y) ∧
      steps_g ≤ 4800 ∧
      y.Bounded w ∧
      y.frontier = fr₁ ∧
      abiPreserved x y ∧
      (∀ addr < base, y.mem addr = x.mem addr) ∧
      RootHeaderValid U V w N₁ 1 1 base y.mem ∧
      EpochParamsStored U V w N₁ base y.mem ∧
      y.regs mBase = base ∧
      y.regs mFr = fr₁ ∧
      y.regs mItemBase = base + off₁ ∧
      y.regs mHashBase = base + epochHdrWords ∧
      (∀ i : Fin 19, y.regs (mNewHp i) =
        mkHashParams w (epochQBits U N₁) (epochHashB N₁) (totalMicroBits N₁) 3 i) ∧
      (∀ i : Fin 36, y.regs (mNewCp i) = mkCompParams U V w N₁ i) := by
  intro N₁ off₁ fr₁
  obtain ⟨hw, hU, hV⟩ := rootHeaderValid_bounds hs₁₀b hhdr₁₀
  obtain ⟨_, _, hN₁_le2, hN₁U⟩ := targetCap_bounds_of_pos (le_rfl : 1 ≤ 1) hhdr₁₀.pos_U
  set iw₁ := compactedItemWords U V w N₁ 1
  have hce₁ : compactedEpochWords U V w N₁ 1 = off₁ + iw₁ := by
    unfold compactedEpochWords; simp [off₁, iw₁]
  have hfr₁_eq : fr₁ = base + off₁ + iw₁ := by dsimp only [fr₁]; rw [hce₁, Nat.add_assoc]
  have h225_le : 225 ≤ off₁ := le_offCompItems_225 U w N₁
  have h63_le : base + 63 ≤ fr₁ := by rw [hfr₁_eq]; omega
  have hfit_off : Fits w (base + off₁) := by rw [hce₁] at hfit_peak; fits
  obtain ⟨hex₁, hy₁b⟩ := RDemonicExec.add_bdd mItemBase mBase mOffNew (base + off₁) hs₁₀b
    (hs₁₀f.le.trans h63_le) (by rw [hs₁₀_base, hs₁₀_off]) hfit_off
  set y₁ := s₁₀.set mItemBase (base + off₁)
  obtain ⟨hex₂, hy₂b⟩ := RDemonicExec.add_bdd mPeakFront mItemBase mIwNew fr₁ hy₁b
    (hs₁₀f.le.trans h63_le) (by simp [y₁, RData.set, hs₁₀_iw, hfr₁_eq]) hfit_peak
  set y₂ := y₁.set mPeakFront fr₁
  obtain ⟨hex₃, hy₃b⟩ := RDemonicExec.sub_bdd mK mPeakFront mFr (fr₁ - (base + 63)) hy₂b
    (hs₁₀f.le.trans h63_le) (by simpa [y₂, y₁, RData.set, hs₁₀_fr] using h63_le)
    (by simp [y₂, y₁, RData.set, hs₁₀_fr])
  set y₃ := y₂.set mK (fr₁ - (base + 63))
  obtain ⟨hex_gz, hy₄b, hy₄m, hy₄f, hf₄⟩ :=
    exec_growZero (fr₁ - (base + 63)) hy₃b (by fits) (by simp [y₃, RData.set])
      (by rw [show y₃.frontier = base + 63 from hs₁₀f, Nat.add_sub_of_le h63_le]) le_rfl hfit_peak
  set y₄ := growZeroPost mK mRes mCur mIdx mZero mOne y₃
  obtain ⟨hex₅, hy₅b⟩ := RDemonicExec.copy_bdd mFr mPeakFront fr₁ hy₄b hy₄f.le
    ((hf₄ _ rfl).trans (by simp [y₃, y₂, RData.set]))
  set y₅ := y₄.set mFr fr₁
  obtain ⟨hex₆, hy₆b⟩ := RDemonicExec.const_bdd mCur 225 hy₅b hy₄f.le (by fits)
  set y₆ := y₅.set mCur 225
  have hf_6 : MigFrame _ s₁₀ y₆ :=
    ((MigFrame.of_set.set_right.set_right).trans hf₄).set_right.set_right
  obtain ⟨hex₇, hyb⟩ := RDemonicExec.add_bdd mHashBase mBase mCur (base + epochHdrWords)
    hy₆b hy₄f.le (by rw [(hf_6 _ rfl).trans hs₁₀_base]; simp [y₆, RData.set, epochHdrWords])
    (by unfold epochHdrWords; fits)
  set y := y₆.set mHashBase (base + epochHdrWords)
  have hf_y : MigFrame _ s₁₀ y := hf_6.set_right
  have hoff_lin : off₁ ≤ 943 :=
    (offCompItems_le_linear hw hN₁U hhdr₁₀.fits_U).trans (by omega)
  have hiw_lin : iw₁ ≤ 4 :=
    (compactedItemWords_le_linear (U := U) (V := V) (w := w) (N := N₁) (n := 1) hw hU.le hV).trans
      (by decide)
  have hc_gz : 5 * (fr₁ - (base + 63)) + 6 ≤ 4750 := by omega
  have hex_all :=
    hex₁.seq_eq (hex₂.seq_eq (hex₃.seq_eq
      ((hex_gz.mono hc_gz (fun _ h => h)).seq_eq (hex₅.seq_eq (hex₆.seq_eq hex₇)))))
  refine ⟨y, _, hex_all, by omega, hyb, hy₄f,
    abiPreserved_trans habi₁₀ (hf_y.abi rfl),
    hbelow₁₀, hhdr₁₀, hpar₁₀, (hf_y _ rfl).trans hs₁₀_base,
    by simp [y, y₆, y₅, RData.set],
    (((MigFrame.of_set.set_right.trans hf₄).set_right.set_right.set_right) _ rfl).trans
      (by simp [y₁, RData.set]),
    by simp [y, RData.set],
    fun i => (hf_y.newHp rfl i).trans (hs₁₀_nhp i),
    fun i => (hf_y.newCp rfl i).trans (hs₁₀_ncp i)⟩

theorem initFirstSetupCode_exec {U V w base : ℕ} {x : RData rResize}
    (hx : x.Bounded w)
    (hfr : x.frontier = base + 8)
    (hhdr : RootHeaderValid U V w 0 0 0 base x.mem)
    (hfit_peak : Fits w (base + compactedEpochWords U V w (targetCap U 1) 1))
    (hbase : x.regs mBase = base) :
    let N₁ := targetCap U 1
    let off₁ := offCompItems U w N₁
    let fr₁ := base + compactedEpochWords U V w N₁ 1
    ∃ (y_set : RData rResize) (steps_set : ℕ),
      RDemonicExec w fr₁ initFirstSetupCode x steps_set (· = y_set) ∧
      steps_set ≤ 126 * migFactor + 5260 ∧
      y_set.Bounded w ∧
      y_set.frontier = fr₁ ∧
      abiPreserved x y_set ∧
      (∀ addr < base, y_set.mem addr = x.mem addr) ∧
      RootHeaderValid U V w N₁ 1 1 base y_set.mem ∧
      EpochParamsStored U V w N₁ base y_set.mem ∧
      y_set.regs mBase = base ∧
      y_set.regs mFr = fr₁ ∧
      y_set.regs mItemBase = base + off₁ ∧
      y_set.regs mHashBase = base + epochHdrWords ∧
      (∀ i : Fin 19, y_set.regs (mNewHp i) =
        mkHashParams w (epochQBits U N₁) (epochHashB N₁) (totalMicroBits N₁) 3 i) ∧
      (∀ i : Fin 36, y_set.regs (mNewCp i) = mkCompParams U V w N₁ i) := by
  intro N₁ off₁ fr₁
  obtain ⟨s₁₀, steps_p, hex_p, hc_p, hs₁₀b, hs₁₀f, habi₁₀, hbelow₁₀, hhdr₁₀, hpar₁₀,
      hs₁₀_base, hs₁₀_fr, hs₁₀_off, hs₁₀_iw, hs₁₀_nhp, hs₁₀_ncp⟩ :=
    initFirstParamsCode_exec hx hfr hhdr hfit_peak hbase
  obtain ⟨y_set, steps_g, hex_g, hc_g, hrest⟩ :=
    initFirstGrowCode_exec hfit_peak hs₁₀b hs₁₀f habi₁₀ hbelow₁₀ hhdr₁₀ hpar₁₀
      hs₁₀_base hs₁₀_fr hs₁₀_off hs₁₀_iw hs₁₀_nhp hs₁₀_ncp
  exact ⟨y_set, steps_p + steps_g, hex_p.seq_eq hex_g, by omega, hrest⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
