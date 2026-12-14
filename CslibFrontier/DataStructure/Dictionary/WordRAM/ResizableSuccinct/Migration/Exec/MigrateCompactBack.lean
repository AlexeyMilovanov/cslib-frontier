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
import CslibFrontier.Tactic.WramOmega

/-!
# Post-Rebuild Leftward Compaction and Tail Shrink (`migrateCompactBackCode`)

Internal second half of `migrateFinishCleanCode`: copies the rebuilt metadata and item regions
leftward from `(mNewMeta, mArena)` back to `(base, base + offNew)` and shrinks `[frNew, peakF)`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.AddressSpace (shrinkCode shrinkCode_not_readsWidth shrinkPost)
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

/-- Second half of `migrateFinishCleanCode`: copies `(mNewMeta, mArena)` leftward to
`(base, base + offNew)` and shrinks `[frNew, peakF)`. -/
noncomputable def migrateCompactBackCode : SCode rResize :=
  .seq (.op (.copy mTmpA mNewMeta)) <|
  .seq (.op (.copy mTmpB mBase)) <|
  .seq (.op (.copy mCur mOffNew)) <|
  .seq (AddressSpace.Code.ofCode () sCanWrite (wCopyLeft.code mFr srcCopyLeft tmpCopyLeft)) <|
  .seq (.op (.exactBin .add mItemBase mBase mOffNew)) <|
  .seq (.op (.copy mTmpA mArena)) <|
  .seq (.op (.copy mTmpB mItemBase)) <|
  .seq (.op (.copy mCur mIwNew)) <|
  .seq (AddressSpace.Code.ofCode () sCanWrite (wCopyLeft.code mFr srcCopyLeft tmpCopyLeft)) <|
  .seq (.op (.exactBin .add mCur mItemBase mIwNew)) <|
  .seq (.op (.exactBin .sub mK mPeakFront mCur))
       (shrinkCode () sCanShrink mK mIdx mOne)

theorem not_readsWidth_migrateCompactBackCode : ¬migrateCompactBackCode.ReadsWidth := by
  simp [migrateCompactBackCode, AddressSpace.Op.ReadsWidth, AddressSpace.Op.exactBin,
    shrinkCode_not_readsWidth]

private theorem copyLeftStep_exec {w peakF src dst len C : ℕ}
    (rSrc rDst rLen : Fin rResize) {x : SData rResize}
    (hx : SingleBounded w x) (hxf : x.frontier = peakF) (hfr : x.regs mFr = peakF)
    (hsrc : x.regs rSrc = src) (hdst : x.regs rDst = dst) (hlen : x.regs rLen = len)
    (hrDst_ne : rDst ≠ mTmpA) (hrLen_neA : rLen ≠ mTmpA) (hrLen_neB : rLen ≠ mTmpB)
    (hle : dst ≤ src) (hend : src + len ≤ peakF) (hfit1 : Fits w 1)
    (hC : 2 * len + 1 ≤ C) :
    ∃ y : SData rResize,
      (∀ {rest : SCode rResize} {T : ℕ} {z : SData rResize},
        SingleExec w peakF rest y T (· = z) →
        SingleExec w peakF
          (.seq (.op (.copy mTmpA rSrc)) <|
           .seq (.op (.copy mTmpB rDst)) <|
           .seq (.op (.copy mCur rLen)) <|
           .seq (AddressSpace.Code.ofCode () sCanWrite
             (wCopyLeft.code mFr srcCopyLeft tmpCopyLeft)) rest) x
          (3 + migFactor * C + T) (· = z)) ∧
      SingleBounded w y ∧ y.frontier = peakF ∧ y.regs mFr = peakF ∧
      (∀ j < len, y.mem (dst + j) = x.mem (src + j)) ∧
      (∀ a, ¬(dst ≤ a ∧ a < dst + len) → y.mem a = x.mem a) ∧
      MigFrame (fun c => c == 156 || c == 157 || c == 9 || c == 1) x y := by
  obtain ⟨hex₁, hx₁b⟩ := SingleExec.copy_bdd mTmpA rSrc src hx hxf.le hsrc
  set x₁ := x.set mTmpA src
  obtain ⟨hex₂, hx₂b⟩ := SingleExec.copy_bdd mTmpB rDst dst hx₁b hxf.le
    (by simp [x₁, hrDst_ne, hdst])
  set x₂ := x₁.set mTmpB dst
  obtain ⟨hex₃, hx₃b⟩ := SingleExec.copy_bdd mCur rLen len hx₂b hxf.le
    (by simp [x₂, x₁, hrLen_neA, hrLen_neB, hlen])
  set x₃ := x₂.set mCur len
  have hf₃ : MigFrame _ x x₃ := MigFrame.of_set.set_right.set_right
  have hin : x₃.regs ∘ srcCopyLeft = WordEncoding.encode ((src, dst), len) :=
    (regs_pairSrc
      (regs_pairSrc (regs_reg1_eq mTmpA (by simp [x₃, x₂, x₁]))
        (regs_reg1_eq mTmpB (by simp [x₃, x₂])))
      (regs_reg1_eq mCur (by simp [x₃]))).eq
  obtain ⟨hpre, hv, hc, hfr_cl, hcp, hout⟩ :=
    copyLeftwardProg_spec (w := w) (srcBase := src) (dstBase := dst) (len := len)
      (s₀ := ⟨x.mem, peakF⟩) (fun a _ => hx.mem_fits a) hle hend hfit1
  obtain ⟨y, hex_cl, hyb, hyf, hy_fr, hym, -, -, hf_cl⟩ :=
    execWitness_mig wCopyLeft factor_wCopyLeft_le srcCopyLeft ![] (fun i => Fin.elim0 i)
      tmpCopyLeft_inj srcCopyLeft_ne_tmp tmpCopyLeft_ne_mFr srcCopyLeft_ne_mFr
      ((src, dst), len) hx₃b le_rfl hxf ((hf₃ _ rfl).trans hfr) hin hpre hv hfr_cl
  have hcl_bd := hex_cl.mono (Nat.mul_le_mul_left migFactor ((Nat.add_le_add_right hc 1).trans hC))
    fun _ h => h
  exact ⟨y, fun hrest =>
    (hex₁.seq_eq (hex₂.seq_eq (hex₃.seq_eq (hcl_bd.seq_eq hrest)))).mono (by omega) fun _ h => h,
    hyb, hyf, hy_fr, fun j hj => hym ▸ hcp j hj, fun a ha => hym ▸ hout a ha,
    fun c hc => (hf₃.trans hf_cl) c (by
      simp only [Bool.or_eq_false_iff, List.any_eq_false, List.mem_finRange, true_implies,
        Bool.not_eq_true] at hc ⊢
      exact ⟨hc.1, hc.2, fun i => i.elim0⟩)⟩

theorem migrateCompactBackCode_exec {U V w N_old N_new n base : ℕ}
    {θ_new : QuotHashSeed U N_new} {s_abs : Dictionary.State U} {z₄ : SData rResize}
    (hw : 0 < w) (hn : 1 ≤ n) (hev : EpochValid U n N_old)
    (hNU_new : N_new ≤ U) (hN_new_2n : N_new ≤ 2 * n)
    (hcard : (Dictionary.dom s_abs).card = n)
    (hvals : Dictionary.ValuesBounded V s_abs)
    (hfit_peak : Fits w (base + migratePeakWords U V w N_old n))
    (hpeak_eq : base + migratePeakWords U V w N_old n =
      base + offCompItems U w N_old + offCompItems U w N_new +
        migrateArenaWords U V w N_old N_new n)
    (hz₄b : SingleBounded w z₄)
    (hz₄f_eq : z₄.frontier = base + migratePeakWords U V w N_old n)
    (hz₄_fr_reg : z₄.regs mFr = base + migratePeakWords U V w N_old n)
    (hz₄_nm : z₄.regs mNewMeta = base + offCompItems U w N_old)
    (hz₄_base : z₄.regs mBase = base)
    (hz₄_off : z₄.regs mOffNew = offCompItems U w N_new)
    (hz₄_ar : z₄.regs mArena = base + offCompItems U w N_old + offCompItems U w N_new)
    (hz₄_iwn : z₄.regs mIwNew = compactedItemWords U V w N_new n)
    (hz₄_pf : z₄.regs mPeakFront = base + migratePeakWords U V w N_old n)
    (hhdr_z₄ : RootHeaderValid U V w N_new n n (base + offCompItems U w N_old) z₄.mem)
    (hpar_z₄ : EpochParamsStored U V w N_new (base + offCompItems U w N_old) z₄.mem)
    (hrep_z₄ : ReducedKWise.Rep (base + offCompItems U w N_old + epochHdrWords) w
      (qBits U N_new) (hashB N_new) (totalMicroBits N_new) 3 θ_new z₄.mem)
    (hcpl_z₄ : ∃ s_fix' : Memory.State,
      DictStateInv U V (ghostW w) N_new 0 θ_new s_abs s_fix' ∧
      FixedCoupled (base + offCompItems U w N_old)
        (base + offCompItems U w N_old + offCompItems U w N_new)
        U V w N_new s_fix' ⟨z₄.mem, base + migratePeakWords U V w N_old n⟩) :
    let peakF := base + migratePeakWords U V w N_old n
    ∃ (z : SData rResize) (steps_back : ℕ),
      SingleExec w peakF migrateCompactBackCode z₄ steps_back (· = z) ∧
      steps_back ≤ (1900 * migFactor + 9620) * n ∧
      SingleBounded w z ∧
      z.frontier = base + compactedEpochWords U V w N_new n ∧
      CompactedSplitRep base (base + offCompItems U w N_new) U V w N_new n n θ_new s_abs
        ⟨z.mem, z.frontier⟩ ∧
      compGmAt base U w N_new z.mem =
        compGmAt (base + offCompItems U w N_old) U w N_new z₄.mem ∧
      abiPreserved z₄ z ∧
      (∀ addr < base, z.mem addr = z₄.mem addr) := by
  intro peakF
  obtain ⟨_, hU, hV⟩ := rootHeaderValid_bounds hz₄b hhdr_z₄
  set newMeta := base + offCompItems U w N_old
  set offNew := offCompItems U w N_new
  set iwNew := compactedItemWords U V w N_new n
  set arenaW := migrateArenaWords U V w N_old N_new n
  set arenaB := newMeta + offNew
  have h225_old : 225 ≤ offCompItems U w N_old := le_offCompItems_225 U w N_old
  have h225_new : 225 ≤ offNew := le_offCompItems_225 U w N_new
  have hfit_ar : Fits w (base + offCompItems U w N_old + offNew + arenaW) := hpeak_eq ▸ hfit_peak
  have hiwn_le_aw : iwNew ≤ arenaW := (le_max_right _ _).trans (Nat.le_add_right _ 6)
  -- Leftward copy #1: `[newMeta, newMeta + offNew)` -> `[base, base + offNew)`
  obtain ⟨z₈, hcont_cl1, hz₈b, hz₈f, hz₈_fr, hcp_cl1, hout_cl1, hf₈⟩ :=
    copyLeftStep_exec (C := 1008 * n + 879) mNewMeta mBase mOffNew hz₄b hz₄f_eq hz₄_fr_reg
      hz₄_nm hz₄_base hz₄_off (mReg_ne (by decide)) (mReg_ne (by decide)) (mReg_ne (by decide))
      (Nat.le_add_right _ _) ((Nat.le_add_right arenaB arenaW).trans_eq hpeak_eq.symm) (by fits)
      (by wram_omega [offCompItems_le_linear hw hNU_new hhdr_z₄.fits_U])
  -- Leftward copy #2: `[arenaB, arenaB + iwNew)` -> `[base + offNew, base + offNew + iwNew)`
  obtain ⟨hex_ib, hz₉b⟩ := SingleExec.add_bdd mItemBase mBase mOffNew (base + offNew) hz₈b hz₈f.le
    (by rw [(hf₈ _ rfl).trans hz₄_base, (hf₈ _ rfl).trans hz₄_off]) (by fits)
  set z₉ := z₈.set mItemBase (base + offNew)
  have hf_4_9 : MigFrame _ z₄ z₉ := hf₈.set_right
  obtain ⟨z₁₃, hcont_cl2, hz₁₃b, hz₁₃f, -, hcp_cl2, hout_cl2, hf₁₃⟩ :=
    copyLeftStep_exec (C := 4 * n + 5) (dst := base + offNew) mArena mItemBase mIwNew hz₉b hz₈f
      (by simp [z₉, hz₈_fr]) ((hf_4_9 _ rfl).trans hz₄_ar) (by simp [z₉])
      ((hf_4_9 _ rfl).trans hz₄_iwn) (mReg_ne (by decide)) (mReg_ne (by decide))
      (mReg_ne (by decide)) (by wram_omega)
      ((Nat.add_le_add_left hiwn_le_aw arenaB).trans_eq hpeak_eq.symm) (by fits)
      (by wram_omega [compactedItemWords_le_linear (U := U) (V := V) (w := w) (N := N_new) (n := n)
            hw hU.le hV])
  have hf_4_13 := hf_4_9.trans hf₁₃
  -- Shrink `[frNew, peakF)`
  let frNew := base + offNew + iwNew
  have hfrNew_le : frNew ≤ peakF := by wram_omega
  obtain ⟨hex_c14, hz₁₄b⟩ := SingleExec.add_bdd mCur mItemBase mIwNew frNew hz₁₃b hz₁₃f.le
    (by rw [(hf₁₃ _ rfl).trans (show z₉.regs mItemBase = base + offNew by simp [z₉]),
      (hf_4_13 _ rfl).trans hz₄_iwn])
    (hfit_peak.of_le hfrNew_le)
  set z₁₄ := z₁₃.set mCur frNew
  obtain ⟨hex_c15, hz₁₅b⟩ := SingleExec.sub_bdd mK mPeakFront mCur (peakF - frNew) hz₁₄b hz₁₃f.le
    (by simpa [z₁₄, (hf_4_13 _ rfl).trans hz₄_pf] using hfrNew_le)
    (by simp [z₁₄, (hf_4_13 _ rfl).trans hz₄_pf, peakF, frNew])
  set z₁₅ := z₁₄.set mK (peakF - frNew)
  obtain ⟨hex_sh, hzb, hzf_raw, hz_clear_lt, hf_sh⟩ :=
    exec_shrink hz₁₅b (by fits) hz₁₃f le_rfl hfrNew_le (by simp [z₁₅, peakF, frNew])
  set z : SData _ := shrinkPost () mK mIdx mOne z₁₅
  have hf_all := (hf_4_13.set_right.set_right).trans hf_sh
  have hzf : z.frontier = base + compactedEpochWords U V w N_new n := hzf_raw.trans (by
    rw [compactedEpochWords, ite_eq_right (Nat.ne_of_gt hn)]
    exact Nat.add_assoc _ _ _)
  have hmeta_reloc : ∀ j < offNew, z.mem (base + j) = z₄.mem (newMeta + j) := fun j hj => by
    rw [hz_clear_lt (base + j) ((Nat.add_lt_add_left hj base).trans_le (Nat.le_add_right _ _))]
    exact (hout_cl2 (base + j) (fun h => (Nat.add_lt_add_left hj base).not_ge h.1)).trans
      (hcp_cl1 j hj)
  have hitem_reloc : ∀ j < iwNew, z.mem (base + offNew + j) = z₄.mem (arenaB + j) := fun j hj => by
    rw [hz_clear_lt (base + offNew + j) (Nat.add_lt_add_left hj _)]
    exact (hcp_cl2 j hj).trans (hout_cl1 (arenaB + j) (fun _ => by omega))
  obtain ⟨hsplit_z, hgm_z⟩ := compactedSplitRep_of_reloc (s_src := ⟨z₄.mem, peakF⟩)
    (s_dst := ⟨z.mem, z.frontier⟩) (srcItemBase := arenaB) hw hhdr_z₄ hpar_z₄
    hrep_z₄ hcard hvals hcpl_z₄ hmeta_reloc hitem_reloc
  have hpeak_lin := migratePeakWords_le_linear (V := V) hw hhdr_z₄.fits_U hV hn hev
  have hc_sh_lin : 4 * (peakF - frNew) + 4 ≤ 6056 * n + 3549 := by wram_omega
  have hex_back := hcont_cl1 (hex_ib.seq_eq (hcont_cl2
    (hex_c14.seq_eq (hex_c15.seq_eq (hex_sh.mono hc_sh_lin fun _ h => h)))))
  refine ⟨z, _, hex_back, ?_, hzb, hzf, hsplit_z, hgm_z, hf_all.abi rfl,
    fun addr haddr => by
      rw [hz_clear_lt addr (Nat.lt_add_right _ (Nat.lt_add_right _ haddr))]
      exact (hout_cl2 addr (fun h => (Nat.lt_add_right _ haddr).not_ge h.1)).trans
        (hout_cl1 addr (fun h => haddr.not_ge h.1))⟩
  have hmn := Nat.le_mul_of_pos_right migFactor hn
  have hf1 := one_le_migFactor
  clear * - hn hmn hf1
  simp only [mul_add, add_mul, mul_assoc, Nat.mul_left_comm migFactor]
  omega


end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
