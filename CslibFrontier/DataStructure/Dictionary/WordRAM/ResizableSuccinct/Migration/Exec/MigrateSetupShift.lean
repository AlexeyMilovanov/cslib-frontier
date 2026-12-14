/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Migration.Exec.Witness

/-!
# Active-Epoch Migration Arena Growth and Rightward Item Shift (`migrateSetupShiftCode`)

Internal second half of `migrateSetupCode`: grows `[x.frontier, peakF)` with zeroed words, shifts
the compacted old item region rightward to `mOldItemDst` (`copyRightwardProg`), writes the new
epoch header/parameters at `mNewMeta`, and prepares `mHashBase = mNewMeta + 225`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.AddressSpace (growZeroCode growZeroCode_not_readsWidth growZeroPost)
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

/-- Second half of `migrateSetupCode`: grows `[x.frontier, peakF)` with zeroed words, shifts old
items rightward to `mOldItemDst`, writes new header/params at `mNewMeta`, and sets `mHashBase`. -/
noncomputable def migrateSetupShiftCode : SCode rResize :=
  .seq (growZeroCode () sCanGrow mK mRes mCur mIdx mZero mOne) <|
  .seq (.op (.copy mFr mPeakFront)) <|
  .seq (AddressSpace.Code.ofCode () sCanWrite (wCopyRight.code mFr srcCopyRight tmpCopyRight)) <|
  .seq (.op (.copy mTmpA mNewMeta)) <|
  .seq (AddressSpace.Code.ofCode () sCanWrite
    (wWriteParams.code mFr srcWriteParams tmpWriteParams)) <|
  .seq (.op (.const mCur 225))
       (.op (.exactBin .add mHashBase mNewMeta mCur))

theorem not_readsWidth_migrateSetupShiftCode : ¬migrateSetupShiftCode.ReadsWidth := by
  simp [migrateSetupShiftCode, AddressSpace.Op.ReadsWidth, AddressSpace.Op.exactBin,
    growZeroCode_not_readsWidth]

theorem migrateSetupShiftCode_exec {U V w N_old n n_init base : ℕ}
    {θ_old : QuotHashSeed U N_old} {s_abs : Dictionary.State U} {x s₈ : SData rResize}
    (hn : 1 ≤ n) (hev : EpochValid U n N_old)
    (hfr : x.frontier = base + compactedEpochWords U V w N_old n)
    (hfit_peak : Fits w (base + migratePeakWords U V w N_old n))
    (hs₈b : SingleBounded w s₈) (hs₈f : s₈.frontier = x.frontier)
    (habi₈ : abiPreserved x s₈)
    (hbelow₈ : ∀ addr < base, s₈.mem addr = x.mem addr)
    (hsplit₈ : CompactedSplitRep base (base + offCompItems U w N_old) U V w N_old n n_init θ_old
      s_abs ⟨s₈.mem, s₈.frontier⟩)
    (hs₈_base : s₈.regs mBase = base)
    (hs₈_cnt : s₈.regs mCnt = n)
    (hs₈_nn : s₈.regs mNNew = targetCap U n)
    (hs₈_nm : s₈.regs mNewMeta = base + offCompItems U w N_old)
    (hs₈_off : s₈.regs mOffNew = offCompItems U w (targetCap U n))
    (hs₈_iwo : s₈.regs mIwOld = compactedItemWords U V w N_old n)
    (hs₈_iwn : s₈.regs mIwNew = compactedItemWords U V w (targetCap U n) n)
    (hs₈_ar : s₈.regs mArena = base + offCompItems U w N_old + offCompItems U w (targetCap U n))
    (hs₈_pf : s₈.regs mPeakFront = base + migratePeakWords U V w N_old n)
    (hs₈_k : s₈.regs mK = (base + migratePeakWords U V w N_old n) - x.frontier)
    (hs₈_oid : s₈.regs mOldItemDst =
      (base + offCompItems U w N_old + offCompItems U w (targetCap U n)) +
        (migrateArenaWords U V w N_old (targetCap U n) n - compactedItemWords U V w N_old n))
    (hs₈_ohp : ∀ i : Fin 19, s₈.regs (mOldHp i) =
      mkHashParams w (epochQBits U N_old) (epochHashB N_old) (totalMicroBits N_old) 3 i)
    (hs₈_ocp : ∀ i : Fin 36, s₈.regs (mOldCp i) = mkCompParams U V w N_old i)
    (hs₈_nhp : ∀ i : Fin 19, s₈.regs (mNewHp i) =
      mkHashParams w (epochQBits U (targetCap U n)) (epochHashB (targetCap U n))
        (totalMicroBits (targetCap U n)) 3 i)
    (hs₈_ncp : ∀ i : Fin 36, s₈.regs (mNewCp i) = mkCompParams U V w (targetCap U n) i) :
    let N_new := targetCap U n
    let newMeta := base + offCompItems U w N_old
    let offNew := offCompItems U w N_new
    let iwOld := compactedItemWords U V w N_old n
    let iwNew := compactedItemWords U V w N_new n
    let arenaW := migrateArenaWords U V w N_old N_new n
    let arenaB := newMeta + offNew
    let peakF := base + migratePeakWords U V w N_old n
    ∃ (y : SData rResize) (steps_s : ℕ),
      SingleExec w peakF migrateSetupShiftCode s₈ steps_s (· = y) ∧
      steps_s ≤ (132 * migFactor + 12050) * n ∧
      SingleBounded w y ∧
      y.frontier = peakF ∧
      abiPreserved x y ∧
      (∀ addr < base, y.mem addr = x.mem addr) ∧
      RootHeaderValid U V w N_new n n newMeta y.mem ∧
      EpochParamsStored U V w N_new newMeta y.mem ∧
      ReducedKWise.Rep (base + epochHdrWords) w (qBits U N_old) (hashB N_old)
        (totalMicroBits N_old) 3 θ_old y.mem ∧
      (∃ s_fix_old : Memory.State,
        DictStateInv U V (ghostW w) N_old 0 θ_old s_abs s_fix_old ∧
        totalSlots N_old (compGmAt base U w N_old y.mem) = n ∧
        FixedCoupled base (arenaB + (arenaW - iwOld)) U V w N_old s_fix_old ⟨y.mem, y.frontier⟩) ∧
      y.regs mBase = base ∧
      y.regs mCnt = n ∧
      y.regs mFr = peakF ∧
      y.regs mNewMeta = newMeta ∧
      y.regs mOffNew = offNew ∧
      y.regs mIwNew = iwNew ∧
      y.regs mArena = arenaB ∧
      y.regs mPeakFront = peakF ∧
      y.regs mOldItemDst = arenaB + (arenaW - iwOld) ∧
      y.regs mHashBase = newMeta + epochHdrWords ∧
      (∀ i : Fin 19, y.regs (mOldHp i) =
        mkHashParams w (epochQBits U N_old) (epochHashB N_old) (totalMicroBits N_old) 3 i) ∧
      (∀ i : Fin 36, y.regs (mOldCp i) = mkCompParams U V w N_old i) ∧
      (∀ i : Fin 19, y.regs (mNewHp i) =
        mkHashParams w (epochQBits U N_new) (epochHashB N_new) (totalMicroBits N_new) 3 i) ∧
      (∀ i : Fin 36, y.regs (mNewCp i) = mkCompParams U V w N_new i) := by
  intro N_new newMeta offNew iwOld iwNew arenaW arenaB peakF
  obtain ⟨hw, hU, hV⟩ := rootHeaderValid_bounds hs₈b hsplit₈.root_hdr
  obtain ⟨hn_old, _, hNU_old⟩ := epochValid_iff_capacity_bounds.mp hev
  have hnU : n ≤ U := hn_old.trans hNU_old
  obtain ⟨hN_new_pos, hn_new, hN_new_2n, hNU_new⟩ := targetCap_bounds_of_pos hn hnU
  have hce_old : compactedEpochWords U V w N_old n = offCompItems U w N_old + iwOld := by
    unfold compactedEpochWords; rw [ite_eq_right (by omega)]
  have h225_old : 225 ≤ offCompItems U w N_old := le_offCompItems_225 U w N_old
  have h225_new : 225 ≤ offNew := le_offCompItems_225 U w N_new
  have hpeak_eq : peakF = arenaB + arenaW :=
    base_add_migratePeakWords base U V w N_old n
  have hfit_ar : Fits w (newMeta + offNew + arenaW) := hpeak_eq ▸ hfit_peak
  let _ := hs₈_off
  have hiwo_le_aw : iwOld ≤ arenaW := (le_max_left _ _).trans (Nat.le_add_right _ 6)
  have hfr_le_peak : x.frontier ≤ peakF := by
    rw [hfr, hce_old, hpeak_eq, ← Nat.add_assoc]
    exact (Nat.add_le_add_left hiwo_le_aw newMeta).trans
      (Nat.add_le_add_right (Nat.le_add_right newMeta offNew) arenaW)
  have hfit_1 : Fits w 1 :=
    hfit_ar.of_le (((Nat.le_trans (by decide) h225_new).trans (Nat.le_add_left _ _)).trans
      (Nat.le_add_right _ _))
  obtain ⟨hex_gz, hs₉b, -, hs₉f, hf₉⟩ :=
    exec_growZero (peakF - x.frontier) hs₈b hfit_1 hs₈_k
      (by rw [hs₈f, Nat.add_sub_of_le hfr_le_peak]) le_rfl hfit_peak
  set s₉ := growZeroPost () mK mRes mCur mIdx mZero mOne s₈
  obtain ⟨hex_fr10, hs₁₀b⟩ := SingleExec.copy_bdd mFr mPeakFront peakF hs₉b hs₉f.le
    ((hf₉ _ rfl).trans hs₈_pf)
  set s₁₀ := s₉.set mFr peakF
  have hf_8_10 : MigFrame _ s₈ s₁₀ := hf₉.set_right
  let oldItemDst := arenaB + (arenaW - iwOld)
  have hdst_end : oldItemDst + iwOld = arenaB + arenaW := by
    dsimp only [oldItemDst]; rw [Nat.add_assoc, Nat.sub_add_cancel hiwo_le_aw]
  have hnm_le_oid : newMeta ≤ oldItemDst := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hin_cr : s₁₀.regs ∘ srcCopyRight = WordEncoding.encode ((newMeta, oldItemDst), iwOld) :=
    (regs_pairSrc (regs_pairSrc (regs_reg1_eq mNewMeta ((hf_8_10 _ rfl).trans hs₈_nm))
      (regs_reg1_eq mOldItemDst ((hf_8_10 _ rfl).trans hs₈_oid)))
      (regs_reg1_eq mIwOld ((hf_8_10 _ rfl).trans hs₈_iwo))).eq
  obtain ⟨hpre_cr, hv_cr, hc_cr, hfr_cr, hcp_cr, hout_cr⟩ :=
    copyRightwardProg_spec (w := w) (srcBase := newMeta) (dstBase := oldItemDst) (len := iwOld)
      (s₀ := ⟨s₈.mem, peakF⟩) (fun a _ => hs₈b.mem_fits a) hnm_le_oid
      (by change oldItemDst + iwOld ≤ peakF; rw [hdst_end, hpeak_eq]) hfit_1
  obtain ⟨s₁₁, hex_cr, hs₁₁b, hs₁₁f, hs₁₁_fr, hs₁₁_mem, -, -, hf₁₁⟩ :=
    execWitness_mig wCopyRight factor_wCopyRight_le srcCopyRight ![] (fun i => Fin.elim0 i)
      tmpCopyRight_inj srcCopyRight_ne_tmp tmpCopyRight_ne_mFr srcCopyRight_ne_mFr
      ((newMeta, oldItemDst), iwOld) hs₁₀b le_rfl hs₉f (by simp [s₁₀, peakF])
      hin_cr hpre_cr hv_cr hfr_cr
  have hf_8_11 := hf_8_10.trans hf₁₁
  obtain ⟨hex_cp12, hs₁₂b⟩ := SingleExec.copy_bdd mTmpA mNewMeta newMeta hs₁₁b hs₁₁f.le
    ((hf_8_11 _ rfl).trans hs₈_nm)
  set s₁₂ : SData _ := s₁₁.set mTmpA newMeta
  have hf_8_12 : MigFrame _ s₈ s₁₂ := hf_8_11.set_right
  have hhdr₁₁ : RootHeaderValid U V w N_old n n_init base s₁₁.mem :=
    rootHeaderValid_congr hsplit₈.root_hdr fun a ha => hs₁₁_mem.symm ▸ hout_cr a fun h =>
      (ha.2.trans_le (Nat.add_le_add_left (le_trans (by decide) h225_old) base)).not_ge
        (hnm_le_oid.trans h.1)
  have h63_new : newMeta + 63 ≤ newMeta + offNew :=
    Nat.add_le_add_left ((by decide : 63 ≤ 225).trans h225_new) newMeta
  have hnm_le_peak : newMeta + offNew ≤ peakF := hpeak_eq ▸ Nat.le_add_right _ _
  obtain ⟨s₁₃, hex_wp2, hs₁₃b, hs₁₃f, hs₁₃_fr, hs₁₃_off, hhdr_wp2, hpar_wp2, hframe_wp2, hf₁₃⟩ :=
    exec_wWriteParams newMeta hs₁₂b le_rfl hs₁₁f (by simp [s₁₂, hs₁₁_fr])
      hw hN_new_pos hNU_new hV (hsplit₈.root_hdr.fits_U.of_le hnU) hhdr₁₁
      ((Nat.add_le_add_left ((by decide : 5 ≤ 225).trans h225_old) base).trans
        ((Nat.le_add_right _ _).trans hnm_le_peak))
      (h63_new.trans hnm_le_peak) (hfit_ar.of_le (Nat.le_add_right _ _))
      ((hf_8_12 _ rfl).trans hs₈_base) (by simp [s₁₂])
      ((hf_8_12 _ rfl).trans hs₈_nn) ((hf_8_12 _ rfl).trans hs₈_cnt)
  have hf_8_13 := hf_8_12.trans hf₁₃
  obtain ⟨hex_c225, hs₁₄b⟩ := SingleExec.const_bdd mCur 225 hs₁₃b hs₁₃f.le
    (hfit_ar.of_le ((h225_new.trans (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _)))
  set s₁₄ := s₁₃.set mCur 225
  obtain ⟨hex_hb, hyb⟩ := SingleExec.add_bdd mHashBase mNewMeta mCur (newMeta + epochHdrWords)
    hs₁₄b hs₁₃f.le
    (by simp [s₁₄, (hf_8_13 _ rfl).trans hs₈_nm, epochHdrWords, newMeta])
    (hfit_ar.of_le ((Nat.add_le_add_left h225_new _).trans (Nat.le_add_right _ _)))
  set y : SData _ := s₁₄.set mHashBase (newMeta + epochHdrWords)
  have hf_8_y : MigFrame _ s₈ y := hf_8_13.set_right.set_right
  have hs₁₂_mem : s₁₂.mem = ((Memory.spec 0).clientState ⟨s₈.mem, peakF⟩
      (copyRightwardProg ((newMeta, oldItemDst), iwOld))).mem := hs₁₁_mem
  have hold_lt_nm : ∀ a < newMeta, y.mem a = s₈.mem a := fun a ha =>
    (hframe_wp2 a (fun h => ha.not_ge h.1)).trans <| hs₁₂_mem.symm ▸
      hout_cr a (fun h => ha.not_ge (hnm_le_oid.trans h.1))
  have hold_item_eq : ∀ j < iwOld, y.mem (oldItemDst + j) = s₈.mem (newMeta + j) := fun j hj =>
    (hframe_wp2 (oldItemDst + j) (fun h => h.2.not_ge <|
      h63_new.trans ((Nat.le_add_right arenaB _).trans (Nat.le_add_right oldItemDst j)))).trans <|
      hs₁₂_mem.symm ▸ hcp_cr j hj
  have hrep_old_y := epochHashRep_congr hsplit₈.hash_rep (mem' := y.mem) fun a _ hhi =>
    hold_lt_nm a <| hhi.trans_le (Nat.add_le_add_left (offCompLM_le_offCompItems U w N_old) base)
  obtain ⟨s_fix_old, hinv_old, htot_old, hcpl_old⟩ := hsplit₈.coupled
  obtain ⟨hcpl_old_y, hgm_old_y⟩ := fixedCoupled_of_shift (s₀ := ⟨s₈.mem, s₈.frontier⟩)
    (s₁ := ⟨y.mem, y.frontier⟩) (dstItemBase := oldItemDst) hw hcpl_old htot_old
    (fun a ha => hold_lt_nm a ha.2) hold_item_eq
  have hpeak_lin := migratePeakWords_le_linear (V := V) hw hsplit₈.root_hdr.fits_U hV hn hev
  have hiwo_lin := compactedItemWords_le_linear (U := U) (V := V) (w := w) (N := N_old) (n := n)
    hw hU.le hV
  have hc_gz : 5 * (peakF - x.frontier) + 7 ≤ 7570 * n + 4437 := by
    have hsub : peakF - x.frontier ≤ migratePeakWords U V w N_old n := by
      rw [hfr]; dsimp only [peakF]
      rw [Nat.add_sub_add_left]; exact Nat.sub_le _ _
    clear * - hsub hpeak_lin; omega
  refine ⟨y, _,
    (hex_gz.mono hc_gz (fun _ h => h)).seq_eq (hex_fr10.seq_eq
      ((hex_cr.mono (Nat.mul_le_mul_left migFactor
          (by change memoryCost _ ⟨s₈.mem, peakF⟩ + 1 ≤ 4 * n + 5
              change memoryCost _ ⟨s₈.mem, peakF⟩ ≤
                2 * compactedItemWords U V w N_old n + 0 at hc_cr
              clear * - hc_cr hiwo_lin; omega))
        (fun _ h => h)).seq_eq (hex_cp12.seq_eq
        ((hex_wp2.mono (Nat.mul_le_mul_left migFactor
            (by clear * - hN_new_2n; omega : 11 * N_new + 101 ≤ 22 * n + 101))
          (fun _ h => h)).seq_eq (hex_c225.seq_eq hex_hb))))),
    ?_, hyb, hs₁₃f,
    abiPreserved_trans habi₈ (hf_8_y.abi rfl),
    fun addr haddr =>
      (hold_lt_nm addr (haddr.trans_le (Nat.le_add_right _ _))).trans (hbelow₈ addr haddr),
    hhdr_wp2, hpar_wp2, hrep_old_y,
    ⟨s_fix_old, hinv_old, (congrArg (totalSlots N_old) hgm_old_y).trans htot_old, hcpl_old_y⟩,
    (hf_8_y _ rfl).trans hs₈_base, (hf_8_y _ rfl).trans hs₈_cnt,
    by simp [y, s₁₄, hs₁₃_fr, peakF], (hf_8_y _ rfl).trans hs₈_nm,
    by simp [y, s₁₄, hs₁₃_off, offNew, N_new], (hf_8_y _ rfl).trans hs₈_iwn,
    (hf_8_y _ rfl).trans hs₈_ar, (hf_8_y _ rfl).trans hs₈_pf, (hf_8_y _ rfl).trans hs₈_oid,
    by simp [y],
    fun i => (hf_8_y.oldHp rfl i).trans (hs₈_ohp i),
    fun i => (hf_8_y.oldCp rfl i).trans (hs₈_ocp i),
    fun i => (hf_8_y.newHp rfl i).trans (hs₈_nhp i),
    fun i => (hf_8_y.newCp rfl i).trans (hs₈_ncp i)⟩
  have hmn := Nat.le_mul_of_pos_right migFactor hn
  have hf1 := one_le_migFactor
  clear * - hn hmn hf1
  simp only [mul_add, add_mul, mul_assoc, Nat.mul_left_comm migFactor]
  omega


end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
